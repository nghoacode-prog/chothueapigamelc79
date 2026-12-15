"""
PAW TX API v2.1 — API phân tích Tài/Xỉu + trang quản trị · ENGINE v71 (Bayes + ensemble cửa sổ)
Chạy:  gunicorn app:app --workers 1 --threads 8 --timeout 60
       (BẮT BUỘC --workers 1: dữ liệu + luồng nạp nằm trong RAM của 1 tiến trình)

API (JSON, mở cho mọi người, bật "bắt buộc key" trong admin nếu muốn bán):
  GET /tx/hu      GET /tx/md5      (/tx/hũ cũng được)
  GET /tx/all                      → cả 2 bàn trong 1 lần gọi
  GET /tx/<bàn>?format=text        → dạng chữ từng dòng
  GET /tx/<bàn>/lich-su?limit=50   → lịch sử dự đoán thật có icon
  Tuỳ chọn: ?compact=1 (nén) · ?v=1 (JSON gọn kiểu cũ) · ?full=1 (JSON đầy đủ kiểu cũ)
Admin: ADMIN_PATH (mặc định /admin)

Biến môi trường:
  ADMIN_PASSWORD hoặc ADMIN_PASSWORD_HASH (werkzeug)   — bắt buộc để vào admin
  SECRET_KEY            — giữ phiên đăng nhập qua restart
  ADMIN_PATH            — đổi đường dẫn admin
  ADMIN_TOTP_SECRET     — bật 2FA (base32, dùng Google Authenticator/Authy)
  API_URL_HU / API_URL_MD5 — nguồn dữ liệu; nhiều mirror cách nhau bằng dấu phẩy
  API_KEY               — key chủ (luôn hợp lệ khi bật "bắt buộc key")
  STORE_FILE            — file lưu (mặc định data.json)
  GIST_TOKEN + GIST_ID  — sao lưu lên GitHub Gist (Render free xoá đĩa mỗi lần deploy)
  POLL_SEC              — nhịp nạp nguồn (mặc định 3 giây)
  ADMIN_ALLOW_IP        — chỉ IP/CIDR này thấy được admin (vd 1.2.3.4,10.0.0.0/8) — IP khác nhận 404
  ADMIN_BIND_IP=1       — gắn phiên admin với IP lúc đăng nhập
  CORS_ORIGIN           — giới hạn domain được gọi API từ trình duyệt (mặc định *)
  ALLOWED_HOSTS         — chỉ nhận request đúng tên miền (vd app.onrender.com)
"""
import os, json, time, hmac, secrets, threading, math, hashlib, base64, struct, ipaddress
from collections import deque
from datetime import datetime, timezone, timedelta
import requests
from flask import Flask, request, session, redirect, abort, Response, g
from werkzeug.middleware.proxy_fix import ProxyFix
from werkzeug.security import check_password_hash

def _urls(name, default):
    v = os.getenv(name, default) or default
    return [u.strip() for u in v.split(",") if u.strip()] or [default]

URLS = {"hu":  _urls("API_URL_HU",  "https://wtx.tele68.com/v1/tx/sessions"),
        "md5": _urls("API_URL_MD5", "https://wtxmd52.tele68.com/v1/txmd5/sessions")}
TEN  = {"hu": "Bàn Hũ", "md5": "Bàn MD5"}
HIEN = {"TAI": "TÀI", "XIU": "XỈU"}
ICON = {"WIN": "✅", "LOSE": "❌"}
VN   = timezone(timedelta(hours=7))
ADMIN_PASSWORD = os.getenv("ADMIN_PASSWORD", "").strip()
ADMIN_HASH     = os.getenv("ADMIN_PASSWORD_HASH", "").strip()
TOTP_SECRET    = os.getenv("ADMIN_TOTP_SECRET", "").replace(" ", "").upper()
API_KEY        = os.getenv("API_KEY", "")
STORE          = os.getenv("STORE_FILE", "data.json")
GIST_TOKEN     = os.getenv("GIST_TOKEN", "")
GIST_ID        = os.getenv("GIST_ID", "")
try:    POLL = max(1.5, min(30.0, float(os.getenv("POLL_SEC", "3") or 3)))
except ValueError: POLL = 3.0
BOOT = time.time()

CAP = 8                 # (giữ để tương thích — engine v71 tự quản hằng số riêng)
MAX_BO_NHO = 1500      # số phiên lưu dồn mỗi bàn (nguồn chỉ trả ~105)
HIST_MAX   = 200

# ═══════════════ ENGINE V71 (Bayes so sánh mô hình + ENSEMBLE cửa sổ + walk-forward) ═══════════════
# Thay toàn bộ engine chuyên gia cũ (V3.1). Port từ web_ab v72, giữ nguyên interface:
#   phan_tich(seq, pts) → {"du_doan","p_tai","do_tin_cay","chuyen_gia","backtest",...}
# Cách phân tích:
#   1. Fit đồng thời MỌI cửa sổ ứng viên (12/16/20/30/45 phiên) và GỘP xác suất theo
#      điểm walk-forward của từng cửa sổ — cửa sổ đang "ăn" nặng phiếu nhất nhưng
#      không loại bỏ cửa sổ khác → cầu đổi nhịp thì chuyển mạch mượt, không giật.
#   2. Trên từng cửa sổ FIT nhiều mô hình cầu thật (tung xu · lệch tần suất · bệt/đảo ·
#      Markov bậc 1/2/3 · theo điểm xúc xắc · chu kỳ lặp · tuổi thọ cầu bệt · cầu 1-1 ·
#      nhịp 2-2/3-3) rồi so sánh bằng marginal likelihood (Bayes, tự phạt mô hình rườm rà).
#   3. Walk-forward tự chấm: backtest chưa hơn đoán bừa một cách rõ ràng → xác suất
#      co về gần 50%, không bịa độ tin cậy.
# Nói thẳng: 3 xúc xắc công bằng thì KHÔNG thuật toán nào đảm bảo >50% dài hạn
# (p thật 48.61% · EV −3.75%/lệnh). Engine maximise tỉ lệ đo được trong pha có cầu.

AB_BUF_MAX     = 160     # tối đa 160 phiên gần nhất được đưa vào phân tích
AB_WIN_DEFAULT = 24
AB_WIN_CANDS   = (12, 16, 20, 30, 45)
AB_WIN_MIN     = 8
_PRIOR_A       = 1.5

REGIME_VN = {"bet": "BỆT", "dao": "ĐẢO 1-1", "nhip": "NHỊP LẶP", "lac": "KHÔNG CÓ CẦU"}


def _bits(seq):
    return [1 if c == "T" else 0 for c in (seq or []) if c in ("T", "X")]


def _runs_of(bits):
    if not bits:
        return []
    runs, cur, c = [], bits[0], 1
    for x in bits[1:]:
        if x == cur:
            c += 1
        else:
            runs.append(c)
            cur, c = x, 1
    runs.append(c)
    return runs


def _lb(a, b):
    return math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b)


def _ml(t, f, a=_PRIOR_A):
    """log marginal likelihood Beta-Bernoulli (t thành công, f thất bại)."""
    return _lb(a + t, a + f) - _lb(a, a)


def _pp(t, f, a=_PRIOR_A):
    return (t + a) / (t + f + 2.0 * a)


def _band(p):
    return 0 if p <= 7 else (1 if p <= 9 else (2 if p <= 11 else (3 if p <= 13 else 4)))


def _markov(w, state_of, k):
    c = {}
    for i in range(k, len(w)):
        cc = c.setdefault(state_of(i), [0, 0])
        cc[w[i]] += 1
    ll = k * math.log(0.5) + sum(_ml(v[1], v[0]) for v in c.values())
    v = c.get(state_of(len(w)), [0, 0])
    return ll, _pp(v[1], v[0])


# tên hiển thị + prior của từng mô hình (tổng prior = 1, tung xu giữ phần lớn)
_MODELS = (("coin", "Tung xu công bằng", 0.36), ("freq", "Lệch tần suất", 0.05),
           ("persist", "Bệt/Đảo", 0.12), ("ord1", "Markov bậc 1", 0.08),
           ("ord2", "Markov bậc 2", 0.06), ("ord3", "Markov bậc 3", 0.03),
           ("pts", "Theo điểm xúc xắc", 0.07),
           ("cycle", "Chu kỳ lặp", 0.08), ("haz", "Tuổi thọ cầu bệt", 0.07),
           ("alt", "Tuổi thọ cầu 1-1", 0.04), ("rl", "Nhịp cầu 2-2 / 3-3 / 1-2-3", 0.04))


def _ages(w):
    """age[i] = độ dài đoạn bệt kết thúc tại w[i-1]; alt[i] = độ dài đoạn đảo 1-1 kết thúc tại w[i-1]."""
    n = len(w)
    age, alt = [0] * (n + 1), [0] * (n + 1)
    for i in range(1, n + 1):
        if i >= 2 and w[i - 1] == w[i - 2]:
            age[i] = age[i - 1] + 1
            alt[i] = 0
        else:
            age[i] = 1
            alt[i] = (alt[i - 1] + 1) if i >= 2 else 0
    return age, alt


def _hazard_fit(w, cap=5):
    """Đo tuổi thọ cầu: theo (cửa đang bệt, tuổi cầu) xem lịch sử gãy ở đâu → xác suất cầu TIẾP TỤC."""
    n = len(w)
    age, _ = _ages(w)
    c = {}
    for i in range(1, n):
        k = (w[i - 1], min(age[i], cap))
        v = c.setdefault(k, [0, 0])           # [khác, giống]
        v[1 if w[i] == w[i - 1] else 0] += 1
    ll = math.log(0.5) + sum(_ml(v[1], v[0]) for v in c.values())
    v = c.get((w[-1], min(age[n], cap)), [0, 0])
    p_same = _pp(v[1], v[0])
    return ll, (p_same if w[-1] == 1 else 1.0 - p_same), p_same, age[n], w[-1]


def _alt_fit(w, cap=5):
    """Tuổi thọ cầu đảo 1-1: đã đảo liên tiếp bao nhiêu nhịp thì thường gãy."""
    n = len(w)
    _, alt = _ages(w)
    c = {}
    for i in range(2, n):
        v = c.setdefault(min(alt[i], cap), [0, 0])      # [giống(gãy đảo), khác(đảo tiếp)]
        v[1 if w[i] != w[i - 1] else 0] += 1
    ll = 2 * math.log(0.5) + sum(_ml(v[1], v[0]) for v in c.values())
    v = c.get(min(alt[n], cap), [0, 0])
    p_diff = _pp(v[1], v[0])
    return ll, (p_diff if w[-1] == 0 else 1.0 - p_diff)


def _rl_fit(w):
    """Nhịp độ dài đoạn: ngữ cảnh = (tuổi đoạn hiện tại, độ dài đoạn TRƯỚC) → cầu 2-2, 3-3, 1-2-1, 1-2-3..."""
    n = len(w)
    age, _ = _ages(w)
    prev = [0] * (n + 1)
    for i in range(1, n + 1):
        if i >= 2 and w[i - 1] == w[i - 2]:
            prev[i] = prev[i - 1]
        else:
            prev[i] = age[i - 1] if i >= 2 else 0
    c = {}
    for i in range(2, n):
        v = c.setdefault((min(age[i], 4), min(prev[i], 4)), [0, 0])
        v[1 if w[i] == w[i - 1] else 0] += 1
    ll = 2 * math.log(0.5) + sum(_ml(v[1], v[0]) for v in c.values())
    v = c.get((min(age[n], 4), min(prev[n], 4)), [0, 0])
    p_same = _pp(v[1], v[0])
    return ll, (p_same if w[-1] == 1 else 1.0 - p_same)


def _fit_window(w, pb=None, adj=None):
    """Fit mọi mô hình trên cửa sổ w → (p_tai_hỗn_hợp, [(key, tên, hậu_nghiệm, p_tai)])."""
    n = len(w)
    if n < 4:
        return 0.5, []
    ll, pr = {}, {}
    ll["coin"], pr["coin"] = n * math.log(0.5), 0.5
    t = sum(w)
    ll["freq"], pr["freq"] = _ml(t, n - t), _pp(t, n - t)
    same = sum(1 for i in range(1, n) if w[i] == w[i - 1])
    diff = (n - 1) - same
    ll["persist"] = math.log(0.5) + _ml(same, diff)
    q = _pp(same, diff)
    pr["persist"] = q if w[-1] == 1 else 1.0 - q
    ll["ord1"], pr["ord1"] = _markov(w, lambda i: w[i - 1], 1)
    if n >= 10:
        ll["ord2"], pr["ord2"] = _markov(w, lambda i: (w[i - 2], w[i - 1]), 2)
    if n >= 36:                            # bậc 3 — chỉ mở khi đủ dữ liệu, Bayes tự phạt nếu vô ích
        ll["ord3"], pr["ord3"] = _markov(w, lambda i: (w[i - 3], w[i - 2], w[i - 1]), 3)
    if pb and len(pb) == n:
        ll["pts"], pr["pts"] = _markov(w, lambda i: pb[i - 1], 1)
    if n >= 8:
        ll["haz"], pr["haz"] = _hazard_fit(w)[:2]
        ll["alt"], pr["alt"] = _alt_fit(w)
    if n >= 10:
        ll["rl"], pr["rl"] = _rl_fit(w)
    # chu kỳ lặp: kết quả giống k phiên trước (k=2..5), chọn k tốt nhất (phạt vì phải chọn k)
    if n >= 10:
        bestc = None
        for kk in (2, 3, 4, 5):
            m_ = sum(1 for i in range(kk, n) if w[i] == w[i - kk])
            lc = _ml(m_, (n - kk) - m_) + kk * math.log(0.5)
            if bestc is None or lc > bestc[0]:
                bestc = (lc, kk, _pp(m_, (n - kk) - m_))
        ll["cycle"] = bestc[0] - math.log(4)
        pr["cycle"] = bestc[2] if w[-bestc[1]] == 1 else 1.0 - bestc[2]
    # TÁCH tần suất khỏi mô hình cầu: mô hình theo ngữ cảnh chỉ được dự đoán phần LỆCH
    # so với tần suất chung, nếu không cửa sổ nào hơi nhiều TÀI là mọi mô hình cùng ra TÀI
    pfreq = pr["freq"]
    for k_ in ("ord1", "ord2", "ord3", "pts"):
        if k_ in pr:
            pr[k_] = max(0.02, min(0.98, pr[k_] - pfreq + 0.5))
    keys = [k for k, _, _ in _MODELS if k in ll]
    pri = {k: pw for k, _, pw in _MODELS}
    mx = max(math.log(pri[k]) + ll[k] for k in keys)
    wts = {k: math.exp(math.log(pri[k]) + ll[k] - mx) * ((adj or {}).get(k, 1.0)) for k in keys}
    z = sum(wts.values())
    names = {k: nm for k, nm, _ in _MODELS}
    comps = [(k, names[k], wts[k] / z, pr[k]) for k in keys]
    p = sum(c[2] * c[3] for c in comps)
    return max(0.02, min(0.98, p)), comps


def _runs_test(w):
    """Wald–Wolfowitz: z<0 → nhiều bệt hơn ngẫu nhiên, z>0 → nhiều đảo hơn."""
    n = len(w)
    n1 = sum(w)
    n0 = n - n1
    if n < 8 or n1 == 0 or n0 == 0:
        return 0.0
    R = len(_runs_of(w))
    mu = 2.0 * n1 * n0 / n + 1.0
    var = (mu - 1.0) * (mu - 2.0) / (n - 1.0)
    return (R - mu) / math.sqrt(var) if var > 0 else 0.0


def _eval_window(b, pbuf, W, span=60, per_model=False):
    """Walk-forward cửa sổ W. Trả (gain, cnt, hit, điểm_ưu_tiên_phiên_mới[, gain từng mô hình])."""
    n = len(b)
    gain, cnt, hit, sd = 0.0, 0, 0, 0.0
    mg = {}
    for t in range(max(W, n - span), n):
        win = b[t - W:t]
        pb = pbuf[t - W:t] if pbuf else None
        p, comps = _fit_window(win, pb)
        pa = p if b[t] == 1 else 1.0 - p
        term = math.log(max(pa, 1e-6) / 0.5)
        dsc = 0.93 ** (n - 1 - t)                      # phiên càng mới càng nặng → bắt cầu đổi nhịp sớm
        gain += term
        sd += dsc * term
        cnt += 1
        if abs(p - 0.5) > 1e-9 and ((p > 0.5) == (b[t] == 1)):
            hit += 1
        if per_model:
            for k, _, _, pm in comps:
                pk = pm if b[t] == 1 else 1.0 - pm
                mg[k] = mg.get(k, 0.0) + dsc * math.log(max(pk, 1e-6) / 0.5)
    return (gain, cnt, hit, sd, mg) if per_model else (gain, cnt, hit, sd)


def _model_adj(b, pbuf, W):
    """Hedge: mô hình nào GẦN ĐÂY đang đoán đúng thì tăng trọng số, đang sai thì hạ — theo từng lúc."""
    n = len(b)
    if n < W + 10:
        return None
    mg = _eval_window(b, pbuf, W, span=24, per_model=True)[4]
    return {k: math.exp(max(-2.0, min(2.0, 0.6 * g))) for k, g in mg.items() if k != "coin"}


def _v71_core(b, pbuf):
    """ENSEMBLE CỬA SỔ: fit mọi cửa sổ ứng viên, gộp xác suất theo điểm walk-forward."""
    n = len(b)
    cand = []
    for Wc in ([Wx for Wx in AB_WIN_CANDS if n >= Wx + 14]
               or [max(AB_WIN_MIN, min(n, AB_WIN_DEFAULT))]):
        g, c, h, sd = _eval_window(b, pbuf, Wc)
        cand.append((Wc, g, c, h, sd))
    W = max(cand, key=lambda x: x[4])[0]
    gain = max(c[1] for c in cand)
    cnt = max(c[2] for c in cand)
    hit = max(cand, key=lambda x: x[4])[3]
    w_sum, p_mix, comps = 0.0, 0.0, []
    for Wc, _g, _c, _h, sd in cand:
        wt = math.exp(max(-2.0, min(2.0, 0.5 * sd)))
        wi = b[-Wc:]
        pbi = pbuf[-Wc:] if pbuf else None
        pi, ci = _fit_window(wi, pbi, _model_adj(b, pbuf, Wc))
        p_mix += wt * pi
        w_sum += wt
        if Wc == W:
            comps = ci
    p_mix = p_mix / w_sum if w_sum else 0.5
    return W, gain, cnt, hit, p_mix, comps


def phan_tich(seq, pts=None):
    """Luôn trả một phía TAI/XIU (giữ nguyên định dạng cũ cho admin/API/HTML).
    ENGINE v71: Bayes so sánh mô hình + ensemble cửa sổ + walk-forward, không random."""
    raw = list(seq or [])
    b = _bits(raw)[-AB_BUF_MAX:]
    n = len(b)
    if n == 0:
        b = [1]
        n = 1
    # điểm xúc xắc thẳng hàng với chuỗi → băng nhóm điểm cho mô hình "Theo điểm xúc xắc"
    rv = None
    try:
        pv = list(pts or [])
        if len(pv) >= len(raw) and raw:
            pv = pv[len(pv) - len(raw):]
            vals = [int(p) if isinstance(p, (int, float)) else None for p in pv]
            vals = vals[len(vals) - n:]
            if all(v is not None for v in vals):
                rv = vals
    except (TypeError, ValueError, IndexError):
        rv = None
    pbuf = [_band(v) for v in rv] if rv else None
    W, gain, cnt, hit, p_mix, comps = _v71_core(b, pbuf)
    w = b[-W:]
    edge_ok = cnt >= 25 and gain >= 1.5
    # hậu nghiệm hỗn hợp, co về 50% khi cửa sổ còn ngắn (ít mẫu thì không được tự tin)
    p_fin = 0.5 + (p_mix - 0.5) * min(1.0, len(w) / 30.0)
    if not edge_ok:                        # backtest chưa hơn đoán bừa → co tỉ lệ về gần 50%
        p_fin = 0.5 + (p_fin - 0.5) * 0.35
    if abs(p_fin - 0.5) < 0.012:           # gần như tung xu: không để thiên hẳn 1 cửa
        p_fin = 0.5 + (0.012 if (w and w[-1] == 0) else -0.012)
    p_fin = max(0.16, min(0.84, p_fin))    # trần tin cậy hiển thị 84%, không phóng đại
    side_bit = 1 if p_fin > 0.5 else 0
    # ── kiểm định thống kê + nhận diện chế độ cầu ──
    z_run = _runs_test(w)
    t1 = sum(w)
    z_freq = (t1 - len(w) / 2.0) / math.sqrt(len(w) / 4.0) if w else 0.0
    zp = 0.0
    if rv:
        v = rv[-W:]
        if len(v) >= 6:
            zp = (sum(v) / len(v) - 10.5) / (2.96 / math.sqrt(len(v)))
    if z_run <= -1.64:
        reg = "bet"
    elif z_run >= 1.64:
        reg = "dao"
    elif edge_ok and comps and max([c[2] for c in comps if c[0] in ("ord1", "ord2", "ord3")] or [0]) > 0.5:
        reg = "nhip"
    else:
        reg = "lac"
    post_struct = 1.0 - next((c[2] for c in comps if c[0] == "coin"), 1.0)
    lvl = "RÕ" if (edge_ok and gain >= 3.0) else ("VỪA" if edge_ok else "YẾU")
    goc = ("bằng chứng cầu: %s (%+.1f nat) · cửa sổ %d phiên · runs z=%+.1f · lệch tần suất z=%+.1f · "
           "điểm z=%+.1f · P(cấu trúc)=%d%% · chế độ cầu %s · walk-forward trúng %d/%d") % (
        lvl, gain, W, z_run, z_freq, zp, int(round(post_struct * 100)), REGIME_VN[reg], hit, cnt)
    ds = [{"ten": c[1], "p_tai": round(100 * c[3], 1), "w": round(100 * c[2], 1)}
          for c in comps if c[0] != "coin"]
    ds.sort(key=lambda a: -a["w"])
    return {"du_doan": "T" if side_bit else "X", "p_tai": round(100 * p_fin, 1),
            "do_tin_cay": round(100 * max(p_fin, 1 - p_fin), 1), "chuyen_gia": ds,
            "backtest": {"dung": int(hit), "tong": int(cnt),
                         "ty_le": round(100 * hit / cnt, 1) if cnt else None},
            "kiem_dinh": {"runs_z": round(z_run, 2), "freq_z": round(z_freq, 2), "point_z": round(zp, 2),
                          "p_struct": round(post_struct, 3), "gain_nat": round(gain, 2),
                          "wf": [int(hit), int(cnt)]},
            "cua_so": W, "che_do_cau": REGIME_VN[reg], "goc": goc}


# ═══════════════ NẠP DỮ LIỆU NGUỒN (nhiều mirror + hạn chót cứng, không bao giờ treo) ═══════════════
_HTTP = requests.Session()
_HTTP.headers.update({"User-Agent": "Mozilla/5.0 (PAW-TX/2)", "Accept": "application/json"})
SONG = {}                      # bàn -> mirror đang sống

def bay_gio():
    return datetime.now(VN).strftime("%H:%M:%S %d/%m/%Y")

def _parse(d):
    rows = d.get("list") if isinstance(d, dict) else d
    got = {}
    for it in rows or []:
        if not isinstance(it, dict):
            continue
        try:
            sid = int(it.get("id") or it.get("phien") or 0)
            if sid <= 0:
                continue
            res = None; point = None; d3 = []
            kq = str(it.get("resultTruyenThong") or it.get("ket_qua") or "").strip().lower().replace("ỉ", "i")
            if kq in ("tai", "t"): res = "TAI"
            elif kq in ("xiu", "x"): res = "XIU"
            raw = it.get("dices")
            if raw is None: raw = it.get("xuc_xac")
            if isinstance(raw, (list, tuple)) and len(raw) >= 3:
                d3 = [int(x) for x in raw[:3]]
                point = sum(d3)
            else:
                for kk in ("point", "tong"):
                    if it.get(kk) is not None:
                        point = int(it[kk]); break
            if res is None and point is not None:
                res = "TAI" if point >= 11 else "XIU"
            if res is None:
                continue
            got[sid] = {"id": sid, "dices": d3, "point": point, "result": res}
        except (TypeError, ValueError, KeyError):
            continue
    return [got[k] for k in sorted(got)]

def _fetch_one(url, han=9.0):
    """GET ở luồng riêng, quá hạn chót là bỏ — nguồn nhỏ giọt không giữ được luồng chính."""
    box = {}
    def work():
        try:
            r = _HTTP.get(url, timeout=(3.5, 6)); r.raise_for_status()
            box["rows"] = _parse(r.json())
        except Exception as e:
            box["err"] = "%s: %s" % (type(e).__name__, str(e)[:90])
    th = threading.Thread(target=work, daemon=True); th.start(); th.join(han)
    if th.is_alive(): return [], "nguồn phản hồi quá %ds" % int(han)
    if "err" in box: return [], box["err"]
    return box.get("rows") or [], ("" if box.get("rows") else "nguồn trả danh sách rỗng")

def doc_nguon(ban):
    t0 = time.time(); ds = URLS[ban]; ok = SONG.get(ban); err = ""
    for u in ([ok] if ok in ds else []) + [x for x in ds if x != ok]:
        if time.time() - t0 > 14: break
        rows, err = _fetch_one(u)
        if rows:
            SONG[ban] = u
            return rows, ""
    return [], err or "không đọc được API nguồn"

# ═══════════════ TRẠNG THÁI + LƯU TRỮ ═══════════════
LOCK = threading.RLock()
def _moi_ban():
    return {"lich_su": [], "cho": None, "moi": None, "bat": True, "loi": "đang tải", "chuoi": [],
            "ok_ts": 0.0, "ms": 0, "n_ok": 0, "n_loi": 0, "mirror": ""}
DATA = {b: _moi_ban() for b in URLS}
CFG = {"yeu_cau_key": False}
KEYS = {}                                   # id -> {id,nhan,tien_to,hash,tao,het_han,rpm,khoa,goi,lan_cuoi,ip_cuoi}
AUDIT = deque(maxlen=120)                   # thao tác admin
NHAT_KY = deque(maxlen=120)                 # đăng nhập
API_LOG = deque(maxlen=200)                 # gọi API
SAN_SANG = {b: threading.Event() for b in URLS}
_dirty = {"file": 0.0, "gist": 0.0}
_gist_state = {"ok": None, "t": 0.0, "msg": ""}

def _doc_gist():
    if not (GIST_TOKEN and GIST_ID): return None
    try:
        r = requests.get("https://api.github.com/gists/" + GIST_ID, headers={"Authorization": "token " + GIST_TOKEN}, timeout=(3, 8))
        raw = (r.json().get("files") or {}).get("paw_tx_v2.json", {}).get("content")
        return json.loads(raw) if raw else None
    except Exception:
        return None

def _nap(store):
    if not isinstance(store, dict): return
    for b, v in store.items():
        if b in DATA and isinstance(v, dict): DATA[b].update(v)
    if isinstance(store.get("_cfg"), dict): CFG.update(store["_cfg"])
    if isinstance(store.get("_keys"), dict): KEYS.update(store["_keys"])
    for x in reversed(store.get("_audit") or []): AUDIT.appendleft(x)
    for x in reversed(store.get("_nhatky") or []): NHAT_KY.appendleft(x)

def _khoi_dong():
    st = None
    try:
        with open(STORE, encoding="utf-8") as f: st = json.load(f)
    except (OSError, ValueError):
        st = _doc_gist()
    _nap(st)
    for b in DATA:
        d = DATA[b]
        d["lich_su"] = [h for h in d.get("lich_su", []) if h.get("trang") in ("WIN", "LOSE")][:HIST_MAX]
        m = d.get("moi")
        if not (isinstance(m, dict) and "xuc_xac" in m and "phien_truoc" in m):
            d["moi"] = None; d["cho"] = None
        else:
            SAN_SANG[b].set()                     # có dự đoán lưu sẵn → API trả ngay cả khi vừa ngủ dậy
        d["loi"] = "đang tải" if not d["moi"] else ""
_khoi_dong()

def luu_sau(gist=True):
    _dirty["file"] = _dirty["file"] or time.time()
    if gist: _dirty["gist"] = _dirty["gist"] or time.time()

def _ghi_ngay():
    with LOCK:
        out = {b: dict(DATA[b]) for b in DATA}
        out["_cfg"] = dict(CFG); out["_keys"] = dict(KEYS)
        out["_audit"] = list(AUDIT); out["_nhatky"] = list(NHAT_KY)
        raw = json.dumps(out, ensure_ascii=False, separators=(",", ":"))
    tmp = STORE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())
    os.replace(tmp, STORE)
    return raw

def _luong_ghi():
    while True:
        time.sleep(2)
        try:
            if _dirty["file"]:
                _dirty["file"] = 0.0
                raw = _ghi_ngay()
                if _dirty["gist"] and GIST_TOKEN and GIST_ID and time.time() - _gist_state["t"] > 60:
                    _dirty["gist"] = 0.0; _gist_state["t"] = time.time()
                    try:
                        r = requests.patch("https://api.github.com/gists/" + GIST_ID,
                                           headers={"Authorization": "token " + GIST_TOKEN, "Accept": "application/vnd.github+json"},
                                           json={"files": {"paw_tx_v2.json": {"content": raw}}}, timeout=(3, 8))
                        _gist_state["ok"] = r.status_code < 300; _gist_state["msg"] = "HTTP %d" % r.status_code
                    except Exception as e:
                        _gist_state["ok"] = False; _gist_state["msg"] = type(e).__name__
        except Exception as e:
            print("LỖI GHI:", type(e).__name__, e, flush=True)

# ═══════════════ CẬP NHẬT 1 BÀN ═══════════════
def cap_nhat(ban):
    t0 = time.time()
    rows, err = doc_nguon(ban)
    ms = int((time.time() - t0) * 1000)
    with LOCK:
        d = DATA[ban]; d["ms"] = ms
        if not rows:
            d["loi"] = err; d["n_loi"] += 1
            return False
        d["loi"] = ""; d["ok_ts"] = time.time(); d["n_ok"] += 1; d["mirror"] = SONG.get(ban, "")
        cuoi = rows[-1]
        if d["moi"] and d["moi"]["phien_truoc"] >= cuoi["id"]:
            SAN_SANG[ban].set()
            return True
        kho = {x[0]: x for x in d.get("chuoi", [])}
        if kho and cuoi["id"] < max(kho) - 500:           # nguồn reset ID → bỏ kho cũ + dự đoán treo
            kho = {}; d["cho"] = None
        for r in rows:
            kho.setdefault(r["id"], [r["id"], "T" if r["result"] == "TAI" else "X", r["point"]])
        d["chuoi"] = [kho[i] for i in sorted(kho)[-MAX_BO_NHO:]]
        cho = d["cho"]
        if cho and cho.get("du_doan"):                       # chấm dự đoán phiên vừa ra
            r = next((r for r in rows if r["id"] == cho["phien"]), None)
            if r and not (d["lich_su"] and d["lich_su"][0]["phien"] == r["id"]):
                d["lich_su"] = ([{"phien": r["id"], "du_doan": cho["du_doan"], "ket_qua": r["result"], "xuc_xac": r["dices"],
                                  "tong": r["point"], "p": cho.get("p"), "trang": "WIN" if cho["du_doan"] == r["result"] else "LOSE",
                                  "t": bay_gio()}] + d["lich_su"])[:HIST_MAX]
        seq = [x[1] for x in d["chuoi"]]; pts = [x[2] for x in d["chuoi"]]
    try:
        pt = phan_tich(seq, pts)                             # tính ngoài khoá → request không bị chặn
    except Exception as e:
        print("LỖI PHÂN TÍCH:", type(e).__name__, e, flush=True)
        t_ = seq.count("T")
        pt = {"du_doan": "T" if t_ * 2 >= len(seq) else "X", "p_tai": 50.0, "do_tin_cay": 50.0, "chuyen_gia": [],
              "backtest": {"dung": 0, "tong": 0, "ty_le": None}}
    dd = {"T": "TAI", "X": "XIU"}[pt["du_doan"]]             # luôn có dự đoán, không nghỉ
    tai = round(100 * seq.count("T") / len(seq), 1)
    with LOCK:
        d = DATA[ban]
        d["cho"] = {"phien": cuoi["id"] + 1, "du_doan": dd, "p": pt["do_tin_cay"]}
        d["moi"] = {"ban": ban, "phien_truoc": cuoi["id"], "xuc_xac": cuoi["dices"], "tong": cuoi["point"], "ket_qua": cuoi["result"],
                    "phien_tiep_theo": cuoi["id"] + 1, "du_doan": dd, "p_tai": pt["p_tai"], "do_tin_cay": pt["do_tin_cay"],
                    "backtest": pt["backtest"], "ti_le": {"tai": tai, "xiu": round(100 - tai, 1), "so_phien": len(seq)},
                    "phan_tich": pt["chuyen_gia"], "trang_thai": "ĐÃ PHÂN TÍCH", "cap_nhat": bay_gio()}
    SAN_SANG[ban].set()
    luu_sau()
    return True

_LUONG = {}
def _vong(ban):
    fails = 0
    while True:
        try:
            if DATA[ban]["bat"]:
                fails = 0 if cap_nhat(ban) else fails + 1
        except Exception as e:                               # vòng nạp KHÔNG BAO GIỜ được chết
            fails += 1; DATA[ban]["loi"] = "lỗi: %s" % type(e).__name__
            print("LỖI VÒNG NẠP", ban, type(e).__name__, e, flush=True)
        time.sleep(POLL if fails < 3 else min(30.0, POLL * fails))

def _giu_song():
    """chó canh: luồng nạp chết thì dựng lại; tự ping chính mình để Render free không ngủ."""
    base = (os.getenv("KEEPALIVE_URL") or os.getenv("RENDER_EXTERNAL_URL") or "").rstrip("/")
    last = time.time()
    while True:
        time.sleep(20)
        try:
            for b in URLS:
                th = _LUONG.get(b)
                if th is None or not th.is_alive(): _bat_luong(b)
            if base and time.time() - last > 540:
                last = time.time(); _HTTP.get(base + "/health", timeout=(3, 8))
        except Exception:
            pass

def _bat_luong(b):
    th = threading.Thread(target=_vong, args=(b,), daemon=True, name="nap-" + b); _LUONG[b] = th; th.start()

_started = {"pid": None}      # luồng không theo qua fork (gunicorn --preload) → nhớ theo PID
def bat_dau():
    with LOCK:
        if _started["pid"] == os.getpid(): return
        _started["pid"] = os.getpid()
    for b in URLS: _bat_luong(b)
    threading.Thread(target=_luong_ghi, daemon=True, name="ghi").start()
    threading.Thread(target=_giu_song, daemon=True, name="giu-song").start()

# ═══════════════ THỐNG KÊ THẬT (không tô vẽ) ═══════════════
def _wilson(w, n, z=1.96):
    if not n: return None
    p = w / n; den = 1 + z * z / n
    c = (p + z * z / (2 * n)) / den; h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [round(100 * max(0, c - h), 1), round(100 * min(1, c + h), 1)]

def _p_don(w, n):
    """P(thắng ≥ w trong n lệnh nếu chỉ đoán mò 50%) — kiểm định nhị thức chính xác một phía."""
    if not n: return None
    return sum(math.comb(n, k) for k in range(w, n + 1)) / 2 ** n

def thong_ke(ls):
    n = len(ls); w = sum(1 for h in ls if h["trang"] == "WIN"); l = n - w
    cur = 0; kind = None
    for h in ls:                                              # ls: mới → cũ
        if kind is None: kind = h["trang"]
        if h["trang"] == kind: cur += 1
        else: break
    mw = ml = run = 0; prev = None
    for h in reversed(ls):
        run = run + 1 if h["trang"] == prev else 1; prev = h["trang"]
        if prev == "WIN": mw = max(mw, run)
        else: ml = max(ml, run)
    chrono = [1 if h["trang"] == "WIN" else 0 for h in reversed(ls)]
    roll = [round(100 * sum(chrono[i - 19:i + 1]) / 20, 1) for i in range(19, len(chrono))]
    p = _p_don(w, n); pl = _p_don(l, n)
    if n < 30: kl = "Mẫu còn ít (%d lệnh) — chưa kết luận được gì." % n
    elif p is not None and p < 0.01 and w * 2 > n: kl = "Có dấu hiệu thắng hơn đoán mò (p=%.3f). Theo dõi thêm: xem nhiều bàn/nhiều lần dễ ra dương tính giả." % p
    elif pl is not None and pl < 0.05 and l * 2 > n: kl = "Đang THUA hơn đoán mò có ý nghĩa thống kê (p=%.3f)." % pl
    else: kl = "Chưa có bằng chứng thắng hơn đoán mò (p=%.2f)." % (p if p is not None else 1)
    return {"n": n, "win": w, "lose": l, "ty_le": round(100 * w / n, 1) if n else None, "ci95": _wilson(w, n),
            "p_value": round(p, 4) if p is not None else None, "ket_luan": kl,
            "chuoi_hien_tai": {"loai": kind, "so": cur}, "chuoi_thang_max": mw, "chuoi_thua_max": ml, "dong": roll[-60:]}


# ═══════════════ GIAO DIỆN: ĐĂNG NHẬP ═══════════════
LOGIN = r"""<!doctype html><html lang="vi"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<meta name="robots" content="noindex,nofollow"><meta name="color-scheme" content="dark light">
<title>Đăng nhập quản trị</title>
<style nonce="__NONCE__">
:root{--bg:#070d1a;--card:rgba(17,28,47,.72);--tx:#e8f0fb;--mu:#8da2bf;--ln:rgba(140,170,215,.18);--ac:#27d3a8;--ac2:#4f8cff;--bad:#ff6b78;--in:#0b1424}
@media(prefers-color-scheme:light){:root{--bg:#eaf1f8;--card:rgba(255,255,255,.82);--tx:#0e1a2e;--mu:#587089;--ln:rgba(40,80,130,.16);--ac:#0e8f74;--ac2:#2c6fe0;--bad:#d4303d;--in:#f4f8fc}}
*{box-sizing:border-box}html,body{height:100%}
body{margin:0;display:grid;place-items:center;padding:20px;background:var(--bg);color:var(--tx);font:15px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;overflow:hidden}
.orb{position:fixed;border-radius:50%;filter:blur(90px);opacity:.55;pointer-events:none;animation:fl 14s ease-in-out infinite alternate}
.o1{width:46vmax;height:46vmax;background:radial-gradient(circle,var(--ac2),transparent 65%);left:-14vmax;top:-16vmax}
.o2{width:40vmax;height:40vmax;background:radial-gradient(circle,var(--ac),transparent 65%);right:-12vmax;bottom:-14vmax;animation-delay:-6s}
@keyframes fl{to{transform:translate(4vmax,3vmax) scale(1.08)}}
.grid{position:fixed;inset:0;pointer-events:none;opacity:.5;background-image:linear-gradient(var(--ln) 1px,transparent 1px),linear-gradient(90deg,var(--ln) 1px,transparent 1px);background-size:44px 44px;-webkit-mask-image:radial-gradient(circle at 50% 40%,#000,transparent 70%);mask-image:radial-gradient(circle at 50% 40%,#000,transparent 70%)}
.card{position:relative;width:100%;max-width:410px;padding:34px 30px 26px;border-radius:26px;background:var(--card);border:1px solid var(--ln);-webkit-backdrop-filter:blur(18px);backdrop-filter:blur(18px);box-shadow:0 30px 80px -20px rgba(0,0,0,.55),inset 0 1px 0 rgba(255,255,255,.06);animation:up .55s cubic-bezier(.2,.8,.2,1) both}
@keyframes up{from{opacity:0;transform:translateY(18px) scale(.985)}}
.logo{width:62px;height:62px;border-radius:19px;display:grid;place-items:center;margin:0 auto 16px;background:linear-gradient(135deg,var(--ac2),var(--ac));box-shadow:0 12px 30px -8px var(--ac)}
h1{margin:0;text-align:center;font-size:23px;letter-spacing:-.2px}
.sub{text-align:center;color:var(--mu);margin:4px 0 22px;font-size:14px}
label{display:block;font-size:12.5px;font-weight:600;color:var(--mu);margin:14px 0 6px;letter-spacing:.3px;text-transform:uppercase}
.f{position:relative}
input{width:100%;font:inherit;color:var(--tx);background:var(--in);border:1.5px solid var(--ln);border-radius:14px;padding:13px 46px 13px 14px;outline:none;transition:border-color .15s,box-shadow .15s}
input:focus{border-color:var(--ac);box-shadow:0 0 0 4px color-mix(in srgb,var(--ac) 22%,transparent)}
input.otp{letter-spacing:7px;text-align:center;font-weight:700;font-size:19px;padding-right:14px}
.eye{position:absolute;right:6px;top:50%;transform:translateY(-50%);width:36px;height:36px;border:0;border-radius:10px;background:transparent;color:var(--mu);cursor:pointer;display:grid;place-items:center}
.eye:hover{color:var(--tx);background:var(--ln)}
.hide{display:none}
.msg{margin:14px 0 0;padding:10px 12px;border-radius:12px;font-size:13.5px;background:color-mix(in srgb,var(--bad) 14%,transparent);border:1px solid color-mix(in srgb,var(--bad) 40%,transparent);color:var(--bad)}
.caps{margin-top:8px;font-size:12.5px;color:#e5a43a}
button.go{width:100%;margin-top:20px;padding:14px;border:0;border-radius:14px;font:inherit;font-weight:700;color:#04201a;cursor:pointer;background:linear-gradient(135deg,var(--ac),#7be8cf);box-shadow:0 12px 28px -10px var(--ac);transition:transform .12s,filter .15s}
button.go:hover{filter:brightness(1.06)}button.go:active{transform:scale(.985)}button.go:disabled{opacity:.55;cursor:not-allowed;filter:grayscale(.4)}
.foot{margin-top:18px;display:flex;justify-content:center;gap:14px;flex-wrap:wrap;color:var(--mu);font-size:12px}
.foot span{display:inline-flex;align-items:center;gap:5px}
.dot{width:6px;height:6px;border-radius:50%;background:var(--ac)}

</style></head><body>
<div class="orb o1"></div><div class="orb o2"></div><div class="grid"></div>
<main class="card">
<div class="logo"><svg width="32" height="32" viewBox="0 0 24 24" fill="none" stroke="#04201a" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3l7.5 3v5.5c0 4.6-3.1 8.2-7.5 9.5-4.4-1.3-7.5-4.9-7.5-9.5V6L12 3z"/><circle cx="9.5" cy="10" r=".9" fill="#04201a"/><circle cx="14.5" cy="10" r=".9" fill="#04201a"/><circle cx="12" cy="13" r=".9" fill="#04201a"/><circle cx="9.5" cy="16" r=".9" fill="#04201a"/><circle cx="14.5" cy="16" r=".9" fill="#04201a"/></svg></div>
<h1>Quản trị Tài Xỉu</h1><p class="sub">Khu vực riêng — chỉ dành cho quản trị viên</p>
<form method="post" id="fm" autocomplete="off">
<input type="hidden" name="csrf" value="__CSRF__">
<label for="mk">Mật khẩu</label>
<div class="f"><input id="mk" type="password" name="mk" required autofocus autocomplete="current-password" placeholder="Nhập mật khẩu quản trị">
<button type="button" class="eye" id="eye" aria-label="Hiện/ẩn mật khẩu"><svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M1 12s4-7 11-7 11 7 11 7-4 7-11 7S1 12 1 12z"/><circle cx="12" cy="12" r="3"/></svg></button></div>
<div class="caps hide" id="caps">⚠ Đang bật Caps Lock</div>
<div id="otpw" class="hide"><label for="otp">Mã xác thực 2 lớp</label>
<div class="f"><input id="otp" class="otp" name="otp" inputmode="numeric" maxlength="7" autocomplete="one-time-code" placeholder="••••••"></div></div>
<div class="msg" id="msg">__LOI__</div>
<button class="go" id="go" type="submit">Đăng nhập</button>
</form>
<div class="foot"><span><i class="dot"></i>Phiên tự hết sau 30 phút</span><span><i class="dot"></i>Sai 5 lần sẽ bị khoá IP</span></div>
</main>
<script nonce="__NONCE__">
(function(){
var $=function(i){return document.getElementById(i)};
var mk=$('mk'),eye=$('eye'),go=$('go'),msg=$('msg'),caps=$('caps');
if('__OTP__'==='1'){$('otpw').classList.remove('hide');$('otp').required=true}
if(!msg.textContent.trim())msg.classList.add('hide');
eye.addEventListener('click',function(){mk.type=mk.type==='password'?'text':'password';mk.focus()});
function cl(e){if(e.getModifierState)caps.classList.toggle('hide',!e.getModifierState('CapsLock'))}
mk.addEventListener('keydown',cl);mk.addEventListener('keyup',cl);
$('fm').addEventListener('submit',function(){go.disabled=true;go.textContent='Đang kiểm tra…'});
var left=parseInt('__KHOA__',10)||0;
if(left>0){go.disabled=true;(function t(){if(left<=0){go.disabled=false;go.textContent='Đăng nhập';msg.classList.add('hide');return}
go.textContent='Khoá '+left+'s';left--;setTimeout(t,1000)})()}
})();
</script></body></html>"""


# ═══════════════ GIAO DIỆN: ADMIN ═══════════════
ADMIN_PAGE = r"""<!doctype html><html lang="vi"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><meta name="robots" content="noindex,nofollow">
<meta name="color-scheme" content="light dark"><title>Quản trị Tài Xỉu</title>
<style nonce="__NONCE__">
:root{--bg:#f1f5f9;--card:#fff;--c2:#f7f9fc;--tx:#0f1b2d;--mu:#667892;--ln:#e2e8f0;--ac:#0e8f74;--ac2:#2c6fe0;--tai:#d6333f;--xiu:#1d6fd6;--ok:#0f9d6a;--bad:#d6333f;--warn:#c98a0b;--sh:0 1px 2px rgba(15,27,45,.05),0 8px 24px -12px rgba(15,27,45,.12)}
[data-t=dark]{--bg:#0a1220;--card:#111c2f;--c2:#0d1727;--tx:#e6eef9;--mu:#8ea3c0;--ln:#1f2f48;--ac:#2fd5ab;--ac2:#5b94ff;--tai:#ff6f7b;--xiu:#6aaeff;--ok:#33d49a;--bad:#ff6f7b;--warn:#f0b73e;--sh:0 1px 2px rgba(0,0,0,.3),0 8px 24px -12px rgba(0,0,0,.5)}
*{box-sizing:border-box}html{scroll-padding-top:120px}
body{margin:0;background:var(--bg);color:var(--tx);font:14.5px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;-webkit-text-size-adjust:100%}
button,input,select{font:inherit;color:inherit}
.top{position:sticky;top:0;z-index:20;display:flex;align-items:center;gap:10px;padding:10px 16px;background:color-mix(in srgb,var(--card) 88%,transparent);-webkit-backdrop-filter:blur(12px);backdrop-filter:blur(12px);border-bottom:1px solid var(--ln)}
.brand{display:flex;align-items:center;gap:9px;font-weight:800;font-size:16px;margin-right:auto}
.lg{width:30px;height:30px;border-radius:10px;display:grid;place-items:center;background:linear-gradient(135deg,var(--ac2),var(--ac))}
.chip{font-size:12px;color:var(--mu);padding:4px 10px;border:1px solid var(--ln);border-radius:99px;background:var(--c2);white-space:nowrap}
.ib{width:36px;height:36px;border-radius:11px;border:1px solid var(--ln);background:var(--c2);cursor:pointer;display:grid;place-items:center;color:var(--mu)}
.ib:hover{color:var(--tx);border-color:var(--ac)}
.tabs{position:sticky;top:57px;z-index:19;display:flex;gap:4px;padding:8px 12px;overflow-x:auto;background:var(--bg);border-bottom:1px solid var(--ln);scrollbar-width:none}
.tabs::-webkit-scrollbar{display:none}
.tabs button{flex:0 0 auto;border:0;background:transparent;padding:8px 14px;border-radius:10px;cursor:pointer;color:var(--mu);font-weight:600;white-space:nowrap}
.tabs button.on{background:var(--card);color:var(--ac);box-shadow:var(--sh)}
main{max-width:1100px;margin:0 auto;padding:16px 14px 70px}
.tab{display:none}.tab.on{display:block;animation:in .25s ease}
@keyframes in{from{opacity:0;transform:translateY(6px)}}
.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(310px,1fr));gap:14px}
.card{background:var(--card);border:1px solid var(--ln);border-radius:20px;padding:16px;box-shadow:var(--sh);min-width:0}
.ch{display:flex;align-items:center;gap:8px;margin-bottom:6px}.ch h2{margin:0;font-size:17px;margin-right:auto}
h3{margin:0 0 10px;font-size:15px}
.pill{font-size:11.5px;font-weight:700;padding:3px 10px;border-radius:99px;border:1px solid;white-space:nowrap}
.pill.ok{color:var(--ok);border-color:color-mix(in srgb,var(--ok) 45%,transparent);background:color-mix(in srgb,var(--ok) 11%,transparent)}
.pill.bad{color:var(--bad);border-color:color-mix(in srgb,var(--bad) 45%,transparent);background:color-mix(in srgb,var(--bad) 11%,transparent)}
.pill.off{color:var(--mu);border-color:var(--ln);background:var(--c2)}
.pill.warn{color:var(--warn);border-color:color-mix(in srgb,var(--warn) 45%,transparent);background:color-mix(in srgb,var(--warn) 11%,transparent)}
.pred{font-size:54px;line-height:1;font-weight:900;text-align:center;letter-spacing:1px;padding:16px 0 8px}
.pred.TAI{color:var(--tai)}.pred.XIU{color:var(--xiu)}.pred.no{color:var(--mu);font-size:26px}
.sub{text-align:center;color:var(--mu);font-size:13px}
.prev{margin:12px 0;padding:10px 12px;border-radius:13px;background:var(--c2);border:1px solid var(--ln);font-size:13.5px;display:flex;flex-wrap:wrap;gap:4px 10px;justify-content:space-between}
.T{color:var(--tai);font-weight:800}.X{color:var(--xiu);font-weight:800}.W{color:var(--ok);font-weight:800}.L{color:var(--bad);font-weight:800}
.kpis{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin:12px 0}
.kpi{background:var(--c2);border:1px solid var(--ln);border-radius:13px;padding:9px 6px;text-align:center}
.kpi b{display:block;font-size:19px;line-height:1.2}.kpi span{font-size:11px;color:var(--mu)}
.vd{font-size:12.5px;color:var(--mu);padding:9px 12px;border-radius:12px;border-left:3px solid var(--warn);background:var(--c2);margin-bottom:10px}
.beads{display:grid;grid-template-columns:repeat(20,1fr);gap:3px;margin:10px 0}
.bd{aspect-ratio:1;border-radius:6px;display:grid;place-items:center;font-size:10px;font-weight:800;color:#fff;background:var(--ok)}
.bd.l{background:var(--bad)}.bd.e{background:var(--ln);color:transparent}
.spark{width:100%;height:64px;display:block;margin:6px 0}
.ex{display:grid;gap:5px;margin:8px 0}
.exr{display:grid;grid-template-columns:minmax(0,1.5fr) 1fr 38px;gap:8px;align-items:center;font-size:12px;color:var(--mu)}
.exr i{display:block;height:6px;border-radius:9px;background:var(--ln);overflow:hidden}.exr i u{display:block;height:100%;background:var(--ac2);border-radius:9px}
.exr span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.btns{display:flex;flex-wrap:wrap;gap:8px;margin-top:12px}
.b{border:1px solid var(--ln);background:var(--c2);padding:8px 13px;border-radius:11px;cursor:pointer;font-weight:600;text-decoration:none;color:var(--tx);display:inline-block}
.b:hover{border-color:var(--ac);color:var(--ac)}.b.pri{background:var(--ac);border-color:var(--ac);color:#04201a}.b.pri:hover{color:#04201a;filter:brightness(1.08)}
.b.dg{color:var(--bad)}.b.dg:hover{border-color:var(--bad);color:var(--bad)}.b:disabled{opacity:.5;cursor:wait}
.tw{overflow:auto;max-height:68vh;border:1px solid var(--ln);border-radius:14px}
table{width:100%;border-collapse:collapse;white-space:nowrap;font-size:13.5px}
th{position:sticky;top:0;background:var(--c2);text-align:left;font-size:11.5px;color:var(--mu);text-transform:uppercase;letter-spacing:.4px}
td,th{padding:8px 11px;border-bottom:1px solid var(--ln)}
tr.w td:first-child{box-shadow:inset 3px 0 var(--ok)}tr.l td:first-child{box-shadow:inset 3px 0 var(--bad)}
tr.w{background:color-mix(in srgb,var(--ok) 6%,transparent)}tr.l{background:color-mix(in srgb,var(--bad) 7%,transparent)}
.bg{font-size:11.5px;font-weight:800;padding:2px 9px;border-radius:7px;color:#fff;background:var(--ok)}.bg.l{background:var(--bad)}
.seg{display:inline-flex;border:1px solid var(--ln);border-radius:12px;overflow:hidden;background:var(--c2)}
.seg button{border:0;background:transparent;padding:7px 14px;cursor:pointer;font-weight:600;color:var(--mu)}.seg button.on{background:var(--ac);color:#04201a}
.bar{display:flex;flex-wrap:wrap;gap:10px;align-items:center;margin-bottom:12px}
.fm{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px;align-items:end}
label.l{display:block;font-size:12px;font-weight:700;color:var(--mu);margin-bottom:4px}
input.i,select.i{width:100%;padding:9px 11px;border-radius:11px;border:1.5px solid var(--ln);background:var(--c2);outline:none}
input.i:focus,select.i:focus{border-color:var(--ac)}
.sw{display:flex;align-items:center;gap:12px;padding:12px 14px;border-radius:14px;background:var(--c2);border:1px solid var(--ln)}
.sw p{margin:0;flex:1;font-size:13px;color:var(--mu)}.sw p b{color:var(--tx);display:block;font-size:14.5px}
.tg{position:relative;width:48px;height:28px;border-radius:99px;border:0;background:var(--ln);cursor:pointer;flex:none;transition:background .2s}
.tg::after{content:"";position:absolute;top:3px;left:3px;width:22px;height:22px;border-radius:50%;background:#fff;transition:transform .2s;box-shadow:0 1px 3px rgba(0,0,0,.3)}
.tg.on{background:var(--ac)}.tg.on::after{transform:translateX(20px)}
.nk{background:color-mix(in srgb,var(--ac) 10%,var(--card));border:1.5px dashed var(--ac);border-radius:14px;padding:12px 14px;margin-top:12px}
.nk code{display:block;word-break:break-all;font-size:15px;font-weight:700;margin:6px 0;user-select:all}
.ls{list-style:none;margin:0;padding:0;display:grid;gap:0;max-height:340px;overflow:auto}
.ls li{padding:8px 4px;border-bottom:1px solid var(--ln);font-size:13px;display:flex;flex-wrap:wrap;gap:2px 10px}.ls li span{color:var(--mu)}
.ck{display:grid;gap:8px}.ck div{display:flex;gap:10px;align-items:flex-start;padding:10px 12px;border-radius:12px;background:var(--c2);border:1px solid var(--ln);font-size:13px}
.ck b{display:block;font-size:13.5px}.ck em{font-style:normal;color:var(--mu)}.ck .ic{font-size:16px;line-height:1.3}
.ep{display:flex;gap:8px;align-items:center;padding:8px 0;border-bottom:1px solid var(--ln);font-size:13px}.ep code{flex:1;word-break:break-all}
.mu{color:var(--mu)}.hide{display:none!important}
#toast{position:fixed;left:50%;bottom:22px;transform:translateX(-50%);display:grid;gap:8px;z-index:50;width:min(92vw,420px)}
#toast div{background:var(--tx);color:var(--bg);padding:11px 15px;border-radius:13px;font-weight:600;box-shadow:0 10px 30px rgba(0,0,0,.3);animation:in .2s}
@media(max-width:560px){.kpis{grid-template-columns:repeat(2,1fr)}.pred{font-size:46px}.chip.h{display:none}main{padding:12px 10px 70px}.beads{grid-template-columns:repeat(10,1fr)}}

/* ═══ AURORA v3 ═══ */
:root{--grad:linear-gradient(135deg,#12b79a 0%,#4f7cff 100%)}
[data-t=dark]{--bg:#070d19;--card:#0f192b;--c2:#0b1423;--ln:#1b2b45;--grad:linear-gradient(135deg,#22d3b0 0%,#6a8dff 100%)}
body{background:radial-gradient(900px 420px at 92% -140px,rgba(79,124,255,.16),transparent 70%) fixed,radial-gradient(760px 380px at -6% -60px,rgba(18,183,154,.15),transparent 70%) fixed,var(--bg)}
.top{box-shadow:0 10px 30px -24px rgba(8,20,45,.6)}
.lg{background:var(--grad);box-shadow:0 8px 18px -8px rgba(79,124,255,.8)}
.tabs button{border-radius:12px;transition:background .2s,color .2s}
.tabs button.on{background:var(--grad);color:#fff;box-shadow:0 10px 20px -12px rgba(79,124,255,.9)}
.card{border-radius:22px;transition:transform .25s,box-shadow .25s}.card:hover{transform:translateY(-2px);box-shadow:0 18px 40px -22px rgba(20,40,90,.45)}
.b.pri{background:var(--grad);border-color:transparent;color:#fff}.b.pri:hover{color:#fff}
.seg button.on{background:var(--grad);color:#fff}
.tg.on{background:var(--grad)}
.sum{grid-column:1/-1;display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px}
.sum div{position:relative;overflow:hidden;background:var(--card);border:1px solid var(--ln);border-radius:18px;padding:12px 14px;box-shadow:var(--sh)}
.sum div::before{content:"";position:absolute;left:0;right:0;top:0;height:3px;background:var(--grad)}
.sum b{display:block;font-size:22px;line-height:1.25;letter-spacing:-.02em}.sum span{font-size:12px;color:var(--mu)}
.gauge{--v:50;--gc:var(--ac2);width:224px;height:224px;margin:12px auto 6px;border-radius:50%;display:grid;place-items:center;
 background:conic-gradient(var(--gc) calc(var(--v)*1%),var(--ln) 0);box-shadow:0 18px 40px -22px var(--gc)}
.gauge.TAI{--gc:var(--tai)}.gauge.XIU{--gc:var(--xiu)}
.gin{width:182px;height:182px;border-radius:50%;background:var(--card);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:2px;box-shadow:inset 0 0 0 1px var(--ln)}
.gin small{color:var(--mu);font-size:12px}
.xx{display:flex;gap:7px}.xx svg{width:30px;height:30px;fill:var(--tx);background:var(--c2);border-radius:8px;border:1px solid var(--ln)}
.pred{font-family:inherit;font-weight:900;padding:6px 0 0;font-size:44px;letter-spacing:.5px}
.kpi{border-radius:14px}.bd{border-radius:7px}
@media(max-width:700px){
 .tabs{position:fixed;top:auto;bottom:0;left:0;right:0;z-index:30;justify-content:space-around;padding:6px 8px calc(6px + env(safe-area-inset-bottom));background:color-mix(in srgb,var(--card) 92%,transparent);-webkit-backdrop-filter:blur(14px);backdrop-filter:blur(14px);border-top:1px solid var(--ln);border-bottom:0}
 .tabs button{padding:9px 10px;font-size:12.5px}
 main{padding-bottom:96px}#toast{bottom:84px}
 .gauge{width:200px;height:200px}.gin{width:162px;height:162px}.pred{font-size:38px}
}
</style></head><body>
<header class="top"><div class="brand"><span class="lg"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="#04201a" stroke-width="2.4" stroke-linecap="round"><path d="M12 3l7.5 3v5.5c0 4.6-3.1 8.2-7.5 9.5-4.4-1.3-7.5-4.9-7.5-9.5V6L12 3z"/></svg></span>Tài Xỉu · quản trị</div>
<span class="chip h" id="clock">—</span><span class="chip" id="live">đang tải…</span>
<button class="ib" id="theme" title="Sáng / tối" aria-label="Đổi giao diện sáng/tối"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M21 12.8A9 9 0 1111.2 3a7 7 0 009.8 9.8z"/></svg></button>
<button class="ib" data-act="thoat" title="Đăng xuất" aria-label="Đăng xuất"><svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M9 21H5a2 2 0 01-2-2V5a2 2 0 012-2h4M16 17l5-5-5-5M21 12H9"/></svg></button></header>
<nav class="tabs" id="tabs"><button data-tab="tq">Tổng quan</button><button data-tab="ls">Lịch sử</button><button data-tab="key">API key</button><button data-tab="nk">Nhật ký</button><button data-tab="ht">Hệ thống</button></nav>
<main>
<section class="tab" id="t-tq"><div class="grid" id="cards"><div class="card mu">Đang tải dữ liệu…</div></div></section>
<section class="tab" id="t-ls"><div class="bar"><div class="seg" id="lsBan"></div><div class="seg" id="lsF"><button data-f="all" class="on">Tất cả</button><button data-f="WIN">Thắng</button><button data-f="LOSE">Thua</button></div><span class="mu" id="lsSum"></span><span style="flex:1"></span><a class="b" id="csv" href="#">Tải CSV</a><button class="b dg" id="lsDel">Xoá lịch sử bàn này</button></div>
<div class="tw"><table><thead><tr><th>Phiên<th>Dự đoán<th>Tin cậy<th>Kết quả<th>Xúc xắc<th>Tổng<th><th>Lúc</tr></thead><tbody id="lsBody"></tbody></table></div></section>
<section class="tab" id="t-key"><div class="grid">
<div class="card"><h3>Key admin (vĩnh viễn)</h3><div id="adm"></div></div>
<div class="card"><h3>Chế độ truy cập API</h3><div class="sw"><p><b id="swT">—</b><span id="swD"></span></p><button class="tg" id="swB" aria-label="Bật/tắt bắt buộc key"></button></div>
<p class="mu" style="margin:10px 2px 0;font-size:12.5px">Khách gọi bằng <code>?key=KEY</code> hoặc header <code>X-API-Key</code>. Tắt = ai có link cũng xem được.</p></div>
<div class="card"><h3>Tạo key mới</h3><div class="fm"><div><label class="l">Tên / ghi chú khách</label><input class="i" id="kN" maxlength="40" placeholder="VD: Nam Telegram"></div>
<div><label class="l">Số ngày (0 = vĩnh viễn)</label><input class="i" id="kD" type="number" min="0" step="1" value="7"></div>
<div><label class="l">Giới hạn lần/phút</label><input class="i" id="kR" type="number" min="1" max="600" value="60"></div>
<div><button class="b pri" id="kGo" style="width:100%">Tạo key</button></div></div>
<div class="nk hide" id="kNew"><b>Key mới — chỉ hiện 1 lần</b><code id="kTok"></code><div class="btns"><button class="b" id="kCp">Sao chép key</button><button class="b" id="kCl">Sao chép link</button></div></div></div></div>
<div class="card" style="margin-top:14px"><h3>Danh sách key (<span id="kCnt">0</span>)</h3><div class="tw"><table><thead><tr><th>Khách<th>Key<th>Hạn<th>Gọi<th>Lần cuối<th>Giới hạn<th>Trạng thái<th></tr></thead><tbody id="kBody"></tbody></table></div></div></section>
<section class="tab" id="t-nk"><div class="grid">
<div class="card"><h3>Đăng nhập admin</h3><ul class="ls" id="nkL"></ul></div>
<div class="card"><h3>Gọi API gần nhất</h3><ul class="ls" id="alL"></ul></div>
<div class="card"><h3>Thao tác quản trị</h3><ul class="ls" id="auL"></ul></div>
<div class="card"><h3>IP đang bị khoá</h3><ul class="ls" id="ipL"></ul></div></div></section>
<section class="tab" id="t-ht"><div class="grid">
<div class="card"><h3>Kiểm tra an toàn</h3><div class="ck" id="ck"></div></div>
<div class="card"><h3>Đường dẫn API</h3><div id="eps"></div><p class="mu" style="font-size:12.5px;margin:8px 0 0"><code>/tx/all</code> lấy cả 2 bàn · <code>/lich-su</code> lịch sử · <code>?compact=1</code> nén · <code>?format=text</code> dạng chữ · <code>?v=1</code> JSON kiểu cũ.</p></div>
<div class="card"><h3>Nguồn dữ liệu</h3><div class="btns" style="margin:0 0 10px"><button class="b" data-test="hu">Thử nguồn Hũ</button><button class="b" data-test="md5">Thử nguồn MD5</button><button class="b" data-act="lay">Nạp lại tất cả</button></div><ul class="ls" id="tst"><li class="mu">Bấm thử để đo từng mirror.</li></ul></div>
<div class="card"><h3>Phiên đăng nhập</h3><p class="mu" style="font-size:13px">Chạy được <b id="up">—</b>. Thu hồi sẽ đăng xuất admin trên MỌI thiết bị (dùng khi nghi lộ mật khẩu).</p><button class="b dg" data-act="huy_phien">Thu hồi mọi phiên</button></div></div></section>
</main><div id="toast"></div>
<script nonce="__NONCE__">
(function(){
var AP="__AP__",CSRF="__CSRF__",S=null,tab=localStorage.getItem('tab')||'tq',hb=localStorage.getItem('hb')||'hu',lf='all',busy=false;
var $=function(s,r){return(r||document).querySelector(s)},$$=function(s,r){return Array.prototype.slice.call((r||document).querySelectorAll(s))};
function esc(s){return String(s==null?'':s).replace(/[&<>"]/g,function(c){return{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]})}
var HIEN={TAI:'TÀI',XIU:'XỈU'};
function toast(m){var d=document.createElement('div');d.textContent=m;$('#toast').appendChild(d);setTimeout(function(){d.remove()},3400)}
function th(t){document.documentElement.setAttribute('data-t',t);localStorage.setItem('th',t)}
th(localStorage.getItem('th')||(matchMedia('(prefers-color-scheme:dark)').matches?'dark':'light'));
$('#theme').addEventListener('click',function(){th(document.documentElement.getAttribute('data-t')==='dark'?'light':'dark')});
function call(b){return fetch(AP+'/api/act',{method:'POST',headers:{'Content-Type':'application/json','X-CSRF':CSRF},body:JSON.stringify(b)}).then(function(r){return r.json().then(function(j){j._st=r.status;return j})}).catch(function(){return{ok:false,tb:'Mất kết nối máy chủ'}})}
function ago(s){if(s==null)return'—';if(s<90)return s+' giây';if(s<5400)return Math.round(s/60)+' phút';return Math.round(s/3600)+' giờ'}
function hh(s){var d=Math.floor(s/86400),h=Math.floor(s%86400/3600),m=Math.floor(s%3600/60);return(d?d+'d ':'')+(h?h+'h ':'')+m+'m'}
function dice(x){return x&&x.length?x.join('·'):'—'}
function spark(a){if(!a||a.length<2)return'<div class="sub">Cần ≥ 21 lệnh để vẽ biểu đồ tỉ lệ thắng (cửa sổ 20)</div>';
 var W=300,H=64,lo=20,hi=80,pts=a.map(function(v,i){var y=H-(Math.min(hi,Math.max(lo,v))-lo)/(hi-lo)*H;return(i/(a.length-1)*W).toFixed(1)+','+y.toFixed(1)}).join(' '),y50=H-(50-lo)/(hi-lo)*H;
 return'<svg class="spark" viewBox="0 0 '+W+' '+H+'" preserveAspectRatio="none"><line x1="0" x2="'+W+'" y1="'+y50+'" y2="'+y50+'" stroke="currentColor" stroke-opacity=".35" stroke-dasharray="4 4"/><polyline fill="none" stroke="#2fd5ab" stroke-width="2.2" stroke-linejoin="round" points="'+pts+'"/></svg><div class="sub">Tỉ lệ thắng 20 lệnh gần nhất · nét đứt = 50% (đoán mò)</div>'}
function die(n){var P={1:[4],2:[0,8],3:[0,4,8],4:[0,2,6,8],5:[0,2,4,6,8],6:[0,2,3,5,6,8]};return'<svg viewBox="0 0 30 30" role="img" aria-label="'+(+n)+'">'+(P[n]||[]).map(function(i){return'<circle cx="'+(7+8*(i%3))+'" cy="'+(7+8*Math.floor(i/3))+'" r="3"/>'}).join('')+'</svg>'}
function card(b,d){var m=d.moi,tk=d.tk,st=d.loi?'bad':(!d.bat?'off':'ok'),stT=!d.bat?'ĐANG TẮT':(d.loi?'LỖI NGUỒN':'ĐANG CHẠY · '+d.ms+'ms');
 var last=d.ls[0],pv='';
 if(m){var lw=last&&last.phien===m.phien_truoc;pv='<div class="prev"><span>Phiên trước <b>#'+m.phien_truoc+'</b> · '+dice(m.xuc_xac)+' = '+(m.tong==null?'—':m.tong)+' · <span class="'+(m.ket_qua==='TAI'?'T':'X')+'">'+HIEN[m.ket_qua]+'</span></span><span>'+(lw?(last.trang==='WIN'?'<span class="W">✅ THẮNG</span>':'<span class="L">❌ THUA</span>'):'<span class="mu">⏳ chưa có dự đoán</span>')+'</span></div>'}
 var beads='';var bl=d.ls.slice(0,40).reverse();for(var i=0;i<40;i++){var h=bl[i-(40-bl.length)];beads+=h?'<div class="bd '+(h.trang==='WIN'?'':'l')+'" title="#'+h.phien+' '+(h.trang==='WIN'?'THẮNG':'THUA')+'">'+(h.du_doan==='TAI'?'T':'X')+'</div>':'<div class="bd e">·</div>'}
 var ex=(d.chuyen_gia||[]).slice(0,6).map(function(e){return'<div class="exr"><span title="'+esc(e.ten)+'">'+esc(e.ten)+'</span><i><u style="width:'+Math.min(100,e.w*2.2)+'%"></u></i><span>'+e.w+'%</span></div>'}).join('');
 var cs=tk.chuoi_hien_tai.loai?(tk.chuoi_hien_tai.so+(tk.chuoi_hien_tai.loai==='WIN'?' thắng':' thua')):'—';
 return'<article class="card"><div class="ch"><h2>'+esc(d.ten)+'</h2><span class="pill '+st+'">'+stT+'</span></div>'+
 (m?'<div class="gauge '+m.du_doan+'" style="--v:'+m.do_tin_cay+'"><div class="gin"><div class="xx">'+(m.xuc_xac||[]).map(die).join('')+'</div><div class="pred '+m.du_doan+'">'+HIEN[m.du_doan]+'</div><small>dự đoán phiên tới</small></div></div><div class="sub">Phiên <b>#'+m.phien_tiep_theo+'</b> · tin cậy '+m.do_tin_cay+'% · P(Tài) '+m.p_tai+'%</div>':'<div class="pred no">Đang chờ dữ liệu…</div><div class="sub">'+esc(d.loi||'')+'</div>')+pv+
 '<div class="kpis"><div class="kpi"><b class="W">'+tk.win+'</b><span>Thắng</span></div><div class="kpi"><b class="L">'+tk.lose+'</b><span>Thua</span></div><div class="kpi"><b>'+(tk.ty_le==null?'—':tk.ty_le+'%')+'</b><span>Tỉ lệ thật</span></div><div class="kpi"><b>'+cs+'</b><span>Chuỗi</span></div></div>'+
 '<div class="vd">'+(tk.ci95?'Khoảng tin cậy 95%: <b>'+tk.ci95[0]+'–'+tk.ci95[1]+'%</b> · ':'')+esc(tk.ket_luan)+'</div>'+
 '<div class="beads">'+beads+'</div>'+spark(tk.dong)+
 (m&&m.backtest&&m.backtest.tong?'<div class="sub" style="margin-top:4px">Backtest nội bộ: '+m.backtest.dung+'/'+m.backtest.tong+' ('+m.backtest.ty_le+'%) · kho '+d.so_phien_kho+' phiên</div>':'')+
 '<h3 style="margin:14px 0 6px;font-size:13px" class="mu">Chuyên gia đang có trọng số cao</h3><div class="ex">'+ex+'</div>'+
 '<div class="btns"><button class="b" data-act="bat" data-ban="'+b+'">'+(d.bat?'Tắt API':'Bật API')+'</button><button class="b" data-act="lay" data-ban="'+b+'">Làm mới</button><a class="b" target="_blank" rel="noopener" href="/tx/'+b+'">Xem JSON</a></div></article>'}
function rTQ(){var bs=Object.keys(S.bans),w=0,l=0,ok=0,now=Date.now()/1000;
 bs.forEach(function(b){var t=S.bans[b].tk;w+=t.win;l+=t.lose;if(!S.bans[b].loi&&S.bans[b].bat)ok++});
 var ka=S.keys.filter(function(k){return!k.khoa&&(!k.het_han||k.het_han>now)}).length,n=w+l;
 var sum='<div class="sum"><div><b>'+ok+'/'+bs.length+'</b><span>Bàn đang chạy</span></div><div><b>'+(n?(100*w/n).toFixed(1)+'%':'—')+'</b><span>Thắng thật · '+w+'/'+l+'</span></div>'+
  '<div><b>'+ka+'</b><span>Key hoạt động</span></div><div><b>'+S.api_log.length+'</b><span>Lượt API gần đây</span></div><div><b>'+hh(S.chay_duoc)+'</b><span>Chạy liên tục</span></div></div>';
 $('#cards').innerHTML=sum+bs.map(function(b){return card(b,S.bans[b])}).join('')}
function rLS(){var bs=Object.keys(S.bans);$('#lsBan').innerHTML=bs.map(function(b){return'<button data-b="'+b+'" class="'+(b===hb?'on':'')+'">'+esc(S.bans[b].ten)+'</button>'}).join('');
 var d=S.bans[hb]||S.bans[bs[0]],rows=d.ls.filter(function(h){return lf==='all'||h.trang===lf});
 $('#lsSum').textContent=rows.length+' dòng · thắng '+d.tk.win+' / thua '+d.tk.lose;$('#csv').href=AP+'/csv/'+hb;
 $('#lsBody').innerHTML=rows.map(function(h){var w=h.trang==='WIN';return'<tr class="'+(w?'w':'l')+'"><td>#'+h.phien+'<td class="'+(h.du_doan==='TAI'?'T':'X')+'">'+HIEN[h.du_doan]+'<td>'+(h.p!=null?h.p+'%':'—')+'<td class="'+(h.ket_qua==='TAI'?'T':'X')+'">'+HIEN[h.ket_qua]+'<td>'+dice(h.xuc_xac)+'<td>'+(h.tong==null?'—':h.tong)+'<td><span class="bg '+(w?'':'l')+'">'+(w?'✅ THẮNG':'❌ THUA')+'</span><td class="mu">'+esc(h.t)}).join('')||'<tr><td colspan="8" class="mu">Chưa có lệnh nào được chấm.</td></tr>'}
function rKey(){var on=!!S.cfg.yeu_cau_key;$('#swB').className='tg'+(on?' on':'');$('#swT').textContent=on?'Bắt buộc key':'Công khai (không cần key)';$('#swD').textContent=on?'Chỉ khách có key hợp lệ mới gọi được /tx/hu, /tx/md5':'Ai mở link cũng thấy dự đoán';
 $('#kCnt').textContent=S.keys.length;
 $('#adm').innerHTML=[['Dự đoán Hũ','/tx/hu'],['Lịch sử Hũ','/tx/hu/lich-su'],['Dự đoán MD5','/tx/md5'],['Lịch sử MD5','/tx/md5/lich-su']].map(function(x){var u=location.origin+x[1]+'?key='+S.key_admin;return'<div class="ep"><code>'+x[0]+'</code><a class="b" target="_blank" rel="noopener" href="'+esc(u)+'">Mở</a><button class="b" data-cp="'+esc(u)+'">Chép link</button></div>'}).join('');var now=Date.now()/1000;
 $('#kBody').innerHTML=S.keys.map(function(k){var hd=k.het_han?(k.het_han<now?'<span class="L">Hết hạn</span>':'còn '+hh(k.het_han-now)):'Vĩnh viễn',stt=k.khoa?'<span class="pill bad">KHOÁ</span>':(k.het_han&&k.het_han<now?'<span class="pill warn">HẾT HẠN</span>':'<span class="pill ok">HOẠT ĐỘNG</span>');
 return'<tr><td><b>'+esc(k.nhan)+'</b><br><span class="mu">'+esc(k.tao)+'</span><td><code>'+esc(k.tien_to)+'••••</code><td>'+hd+'<td>'+k.goi+'<td class="mu">'+esc(k.lan_cuoi||'—')+'<br>'+esc(k.ip_cuoi||'')+'<td>'+k.rpm+'/phút<td>'+stt+'<td><button class="b" data-k="key_khoa" data-id="'+k.id+'">'+(k.khoa?'Mở':'Khoá')+'</button> <button class="b" data-k="key_giahan" data-id="'+k.id+'">+30 ngày</button> <button class="b dg" data-k="key_xoa" data-id="'+k.id+'">Xoá</button>'}).join('')||'<tr><td colspan="8" class="mu">Chưa có key nào.</td></tr>'}
function li(a,f){return a.length?a.map(f).join(''):'<li class="mu">Chưa có.</li>'}
function rNK(){$('#nkL').innerHTML=li(S.nhatky,function(x){var bad=/sai|khoá/.test(x.loai);return'<li><b class="'+(bad?'L':'W')+'">'+esc(x.loai)+'</b><span>'+esc(x.t)+' · '+esc(x.ip)+'</span></li>'});
 $('#alL').innerHTML=li(S.api_log,function(x){return'<li><b class="'+(x.st===200?'W':'L')+'">'+x.st+'</b> /tx/'+esc(x.ban)+'<span>'+esc(x.t)+' · '+esc(x.ip)+' · '+esc(x.key)+'</span></li>'});
 $('#auL').innerHTML=li(S.audit,function(x){return'<li><b>'+esc(x.viec)+'</b> '+esc(x.ct)+'<span>'+esc(x.t)+' · '+esc(x.ip)+'</span></li>'});
 $('#ipL').innerHTML=li(S.bi_khoa,function(x){return'<li><b class="L">'+esc(x.ip)+'</b><span>'+esc(x.loai||'')+' · còn '+x.con+'s · sai '+x.sai+' lần</span><button class="b" data-ip="'+esc(x.ip)+'">Mở khoá</button></li>'})}
function rHT(){var h=S.hethong,L=[];function c(ok,t,d,w){L.push('<div><span class="ic">'+(ok?'✅':(w?'⚠️':'❌'))+'</span><span><b>'+t+'</b><em>'+d+'</em></span></div>')}
 c(h.mk_dai,'Mật khẩu admin','Dài ≥ 12 ký tự hoặc dùng hash (ADMIN_PASSWORD_HASH).',true);c(h.secret_key,'SECRET_KEY','Không có thì mỗi lần restart là bị đăng xuất.',true);
 c(h.totp,'Xác thực 2 lớp (TOTP)','Đặt ADMIN_TOTP_SECRET để bật mã 6 số từ Authenticator.',true);c(h.https,'HTTPS + cookie __Host-','Bật khi chạy trên Render.',true);
 c(h.allow_ip,'Danh sách IP được vào admin','Đặt ADMIN_ALLOW_IP để IP lạ nhận 404 — lớp bảo vệ mạnh nhất nếu IP của bạn cố định.',true);
 c(!h.dang_do,'Phát hiện dò mật khẩu hàng loạt',h.dang_do?'ĐANG BỊ DÒ: ≥60 lần sai/10 phút — đăng nhập tạm bị làm chậm toàn hệ thống.':'Bình thường. Khoá toàn hệ thống khi ≥60 lần sai trong 10 phút.');
 c(h.cors,'Giới hạn CORS',h.cors?'Chỉ domain trong CORS_ORIGIN được gọi API từ trình duyệt.':'Đang mở * — đặt CORS_ORIGIN nếu chỉ web của bạn gọi API.',true);
 c(h.hosts,'Chặn Host giả','Đặt ALLOWED_HOSTS = tên miền của bạn để từ chối Host lạ.',true);
 c(h.gist&&h.gist_ok!==false,'Sao lưu Gist',h.gist?('Lần gần nhất: '+(h.gist_ok==null?'chưa chạy':h.gist_msg)):'Chưa cấu hình GIST_TOKEN + GIST_ID — Render free sẽ MẤT key & lịch sử khi deploy lại.',true);
 Object.keys(h.luong).forEach(function(b){c(h.luong[b],'Luồng nạp '+b.toUpperCase(),h.luong[b]?'Đang chạy, nhịp '+h.poll+'s':'Đã chết — chó canh sẽ dựng lại trong ≤20s.')});
 $('#ck').innerHTML=L.join('');var o=location.origin;
 $('#eps').innerHTML=['/tx/hu','/tx/md5','/tx/all'].map(function(p){return'<div class="ep"><code>'+esc(o+p)+'</code><button class="b" data-cp="'+esc(o+p)+'">Chép</button></div>'}).join('');$('#up').textContent=hh(S.chay_duoc)}
function render(){if(!S)return;$('#clock').textContent=S.bay_gio;var bad=Object.keys(S.bans).filter(function(b){return S.bans[b].loi}).length;
 $('#live').textContent=bad?bad+' bàn lỗi nguồn':'Mọi bàn ổn';$('#live').style.color=bad?'var(--bad)':'var(--ok)';
 ({tq:rTQ,ls:rLS,key:rKey,nk:rNK,ht:rHT})[tab]()}
function show(t){tab=t;localStorage.setItem('tab',t);$$('.tab').forEach(function(e){e.classList.toggle('on',e.id==='t-'+t)});$$('#tabs button').forEach(function(e){e.classList.toggle('on',e.dataset.tab===t)});render();window.scrollTo(0,0)}
function load(){if(busy||document.hidden)return;busy=true;fetch(AP+'/api/state',{cache:'no-store'}).then(function(r){if(r.status===401){location.reload();return null}return r.json()}).then(function(j){if(j){S=j;render()}busy=false}).catch(function(){busy=false;$('#live').textContent='mất kết nối'})}
function cp(t){(navigator.clipboard?navigator.clipboard.writeText(t):Promise.reject()).then(function(){toast('Đã sao chép')}).catch(function(){toast('Trình duyệt chặn sao chép — bôi đen và chép tay')})}
function act(b,btn){if(btn)btn.disabled=true;return call(b).then(function(j){if(btn)btn.disabled=false;if(j.tb)toast(j.tb);if(j.thoat||b.viec==='thoat'){setTimeout(function(){location.href=AP},500)}else if(j._st===403&&!j.ok){setTimeout(function(){location.reload()},900)}busy=false;load();return j})}
document.addEventListener('click',function(e){var t=e.target.closest('button,a');if(!t)return;
 if(t.dataset.tab){show(t.dataset.tab);return}
 if(t.dataset.act){var a=t.dataset.act;if(a==='huy_phien'&&!confirm('Đăng xuất admin trên mọi thiết bị?'))return;act({viec:a,ban:t.dataset.ban},t);return}
 if(t.dataset.b){hb=t.dataset.b;localStorage.setItem('hb',hb);rLS();return}
 if(t.dataset.f){lf=t.dataset.f;$$('#lsF button').forEach(function(x){x.classList.toggle('on',x===t)});rLS();return}
 if(t.dataset.k){var kk=t.dataset.k;if(kk==='key_xoa'&&!confirm('Xoá hẳn key này?'))return;act({viec:kk,id:t.dataset.id,ngay:30},t);return}
 if(t.dataset.ip){act({viec:'mo_khoa_ip',ip:t.dataset.ip},t);return}
 if(t.dataset.cp){cp(t.dataset.cp);return}
 if(t.dataset.test){var b=t.dataset.test;t.disabled=true;$('#tst').innerHTML='<li class="mu">Đang đo…</li>';call({viec:'test_nguon',ban:b}).then(function(j){t.disabled=false;$('#tst').innerHTML=(j.kq||[]).map(function(x){return'<li><b class="'+(x.n?'W':'L')+'">'+(x.n?'OK':'LỖI')+'</b> '+esc(x.url)+'<span>'+x.ms+'ms · '+x.n+' phiên'+(x.moi_nhat?' · mới nhất #'+x.moi_nhat:'')+(x.loi?' · '+esc(x.loi):'')+'</span></li>'}).join('')||'<li class="mu">Không có kết quả</li>'});return}
});
$('#lsDel').addEventListener('click',function(){var d=S&&S.bans[hb];if(d&&confirm('Xoá '+d.ls.length+' dòng lịch sử của '+d.ten+'? Không khôi phục được.'))act({viec:'xoa',ban:hb})});
$('#swB').addEventListener('click',function(){act({viec:'cfg',yeu_cau_key:!S.cfg.yeu_cau_key})});
var link='';
$('#kGo').addEventListener('click',function(){var n=$('#kN').value.trim();if(!n){toast('Nhập tên khách trước');return}
 act({viec:'key_tao',nhan:n,ngay:$('#kD').value,rpm:$('#kR').value},this).then(function(j){if(j&&j.key){$('#kTok').textContent=j.key;link=location.origin+'/tx/hu?key='+j.key;$('#kNew').classList.remove('hide');$('#kN').value=''}})});
$('#kCp').addEventListener('click',function(){cp($('#kTok').textContent)});$('#kCl').addEventListener('click',function(){cp(link)});
setInterval(function(){load()},5000);setInterval(function(){if(S)$('#clock').textContent=new Date().toLocaleTimeString('vi-VN',{timeZone:'Asia/Ho_Chi_Minh'})},1000);
document.addEventListener('visibilitychange',function(){if(!document.hidden)load()});
if(['tq','ls','key','nk','ht'].indexOf(tab)<0)tab='tq';show(tab);load();
})();
</script></body></html>"""


# ═══════════════ FLASK + BẢO MẬT ═══════════════
app = Flask(__name__)
IS_PROD = bool(os.getenv("RENDER"))
AP = "/" + (os.getenv("ADMIN_PATH", "admin").strip("/") or "admin")
app.secret_key = os.getenv("SECRET_KEY") or secrets.token_hex(32)
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1)
app.config.update(SESSION_COOKIE_NAME="__Host-sid" if IS_PROD else "sid", SESSION_COOKIE_HTTPONLY=True,
                  SESSION_COOKIE_SAMESITE="Strict", SESSION_COOKIE_SECURE=IS_PROD,
                  PERMANENT_SESSION_LIFETIME=timedelta(minutes=30), MAX_CONTENT_LENGTH=32 * 1024,
                  JSON_AS_ASCII=False)
if not (ADMIN_PASSWORD or ADMIN_HASH): print("⚠ Chưa đặt ADMIN_PASSWORD hoặc ADMIN_PASSWORD_HASH → không đăng nhập admin được", flush=True)
elif ADMIN_PASSWORD and not ADMIN_HASH and len(ADMIN_PASSWORD) < 12: print("⚠ ADMIN_PASSWORD nên dài ≥ 12 ký tự", flush=True)
if not os.getenv("SECRET_KEY"): print("⚠ Chưa đặt SECRET_KEY → mỗi lần restart sẽ đăng xuất admin", flush=True)

FAIL = {}                      # ip -> [số lần sai, khoá đến]
FAIL_KEY = {}                  # ip -> [số key sai, khoá đến, mốc đầu]  (dò key API)
GLOBAL_FAIL = deque(maxlen=300)  # thời điểm mọi lần đăng nhập sai (mọi IP) → phát hiện dò mật khẩu hàng loạt
SESSION_MAX = 8 * 3600         # phiên admin sống tối đa 8 giờ dù có thao tác liên tục
CORS_ORIGIN = os.getenv("CORS_ORIGIN", "*").strip() or "*"      # "*" hoặc danh sách domain cách nhau dấu phẩy
BIND_IP = os.getenv("ADMIN_BIND_IP", "") == "1"                 # =1: phiên admin gắn với IP đăng nhập
ALLOWED_HOSTS = [h.strip().lower() for h in os.getenv("ALLOWED_HOSTS", "").split(",") if h.strip()]
_ALLOW_NETS = []
for _x in os.getenv("ADMIN_ALLOW_IP", "").split(","):           # danh sách IP/CIDR được vào admin (để trống = ai cũng thử được)
    if _x.strip():
        try: _ALLOW_NETS.append(ipaddress.ip_network(_x.strip(), strict=False))
        except ValueError: print("⚠ ADMIN_ALLOW_IP sai định dạng:", _x, flush=True)
DEM_API = {}                   # ip -> deque thời điểm gọi API
KEY_Q = {}                     # id key -> deque
TOTP_USED = [0]
UA_HASH = lambda: hashlib.sha256((request.headers.get("User-Agent") or "").encode()).hexdigest()[:16]

def _ip(): return request.remote_addr or "?"

def ghi_log(loai, ip_=None):
    NHAT_KY.appendleft({"t": bay_gio(), "ip": ip_ or _ip(), "loai": loai, "ua": (request.headers.get("User-Agent") or "")[:70]})
    luu_sau(gist=False)

def kiem_toan(viec, chi_tiet=""):
    AUDIT.appendleft({"t": bay_gio(), "ip": _ip(), "viec": viec, "ct": str(chi_tiet)[:120]})
    luu_sau()

def ip_duoc_phep(ip_):
    if not _ALLOW_NETS: return True
    try: a = ipaddress.ip_address(ip_)
    except ValueError: return False
    return any(a in n for n in _ALLOW_NETS)

def key_khoa(ip_):
    f = FAIL_KEY.get(ip_)
    return int(f[1] - time.time()) if f and f[1] > time.time() else 0

def sai_key(ip_):
    now_ = time.time(); f = FAIL_KEY.setdefault(ip_, [0, 0.0, now_])
    if now_ - f[2] > 600: f[0] = 0; f[2] = now_
    f[0] += 1
    if f[0] >= 15: f[1] = now_ + 900                                          # dò key quá 15 lần/10 phút → khoá IP 15 phút
    if len(FAIL_KEY) > 2000: FAIL_KEY.clear()

def khoa_toan_he_thong():
    now_ = time.time()
    while GLOBAL_FAIL and now_ - GLOBAL_FAIL[0] > 600: GLOBAL_FAIL.popleft()
    return len(GLOBAL_FAIL) >= 60                                              # ≥60 lần sai/10 phút từ mọi IP = đang bị dò hàng loạt

def khoa_con(ip_):
    f = FAIL.get(ip_)
    return int(f[1] - time.time()) if f and f[1] > time.time() else 0

def sai_mk(ip_):
    GLOBAL_FAIL.append(time.time())
    f = FAIL.setdefault(ip_, [0, 0.0]); f[0] += 1
    if f[0] >= 5: f[1] = time.time() + min(3600, 60 * 2 ** (f[0] - 5))      # khoá luỹ thừa: 1,2,4… phút, tối đa 1 giờ
    if len(FAIL) > 2000:
        for k in [k for k, v in FAIL.items() if v[1] < time.time() and v[0] < 5][:1000]: FAIL.pop(k, None)
    time.sleep(0.8 + (2.0 if len(GLOBAL_FAIL) >= 25 else 0))                  # làm chậm dò mật khẩu, chậm hơn khi bị dò hàng loạt

def kiem_tra_mk(mk):
    if ADMIN_HASH:
        try: return check_password_hash(ADMIN_HASH, mk)
        except Exception: return False
    if not ADMIN_PASSWORD: return False
    return hmac.compare_digest(hashlib.sha256(mk.encode()).digest(), hashlib.sha256(ADMIN_PASSWORD.encode()).digest())

def _totp(secret, counter):
    key = base64.b32decode(secret + "=" * (-len(secret) % 8), casefold=True)
    h = hmac.new(key, struct.pack(">Q", counter), hashlib.sha1).digest()
    o = h[-1] & 15
    return "%06d" % ((struct.unpack(">I", h[o:o + 4])[0] & 0x7fffffff) % 1000000)

def totp_ok(code):
    if not TOTP_SECRET: return True
    code = (code or "").strip().replace(" ", "")
    if not code.isdigit(): return False
    c = int(time.time() // 30)
    try:
        for dc in (-1, 0, 1):
            if hmac.compare_digest(_totp(TOTP_SECRET, c + dc), code) and c + dc > TOTP_USED[0]:
                TOTP_USED[0] = c + dc; return True
    except Exception:
        return False
    return False

def dang_nhap():
    if not session.get("ok"): return False
    if (session.get("ua") != UA_HASH() or session.get("ep") != CFG.get("epoch", 1) or not ip_duoc_phep(_ip())
            or time.time() - session.get("t0", 0) > SESSION_MAX or (BIND_IP and session.get("ip") != _ip())):
        session.clear(); return False                                         # cookie bị lấy sang máy khác / đã thu hồi phiên
    session.permanent = True                                                   # trượt 30 phút không thao tác thì hết phiên
    return True

def cung_nguon():
    o = request.headers.get("Origin") or request.headers.get("Referer") or ""
    return (not o) or o.split("//")[-1].split("/")[0] == request.host

@app.before_request
def _truoc():
    g.nonce = secrets.token_urlsafe(16)
    if _started["pid"] != os.getpid(): bat_dau()
    if request.path != "/health":
        if ALLOWED_HOSTS and request.host.split(":")[0].lower() not in ALLOWED_HOSTS: abort(404)      # chặn Host giả
        if request.path.startswith(AP) and not ip_duoc_phep(_ip()): abort(404)                         # IP lạ không thấy admin tồn tại

@app.after_request
def _header(r):
    r.headers["X-Content-Type-Options"] = "nosniff"
    r.headers["X-Frame-Options"] = "DENY"
    r.headers["Referrer-Policy"] = "same-origin"   # no-referrer khiến trình duyệt gửi Origin: null khi đăng nhập
    r.headers["Permissions-Policy"] = "geolocation=(), camera=(), microphone=(), payment=()"
    r.headers["Cross-Origin-Opener-Policy"] = "same-origin"
    r.headers["X-Robots-Tag"] = "noindex, nofollow"
    if request.path.startswith(AP): r.headers["Cross-Origin-Resource-Policy"] = "same-origin"
    if IS_PROD: r.headers["Strict-Transport-Security"] = "max-age=31536000; includeSubDomains"
    n = g.get("nonce", "")
    r.headers["Content-Security-Policy"] = ("default-src 'none'; style-src 'nonce-%s'; style-src-attr 'unsafe-inline'; script-src 'nonce-%s'; connect-src 'self'; "
                                            "img-src 'self' data:; base-uri 'none'; form-action 'self'; frame-ancestors 'none'" % (n, n))
    if request.path.startswith(AP): r.headers["Cache-Control"] = "no-store"
    return r

@app.errorhandler(404)
@app.errorhandler(405)
@app.errorhandler(413)
def _loi_chung(e): return Response("Không tìm thấy", 404, content_type="text/plain; charset=utf-8")

@app.errorhandler(500)
def _loi500(e): return Response("Lỗi máy chủ", 500, content_type="text/plain; charset=utf-8")

def _cors():
    if CORS_ORIGIN == "*": return "*"
    o = request.headers.get("Origin", "")
    return o if o and o in [x.strip() for x in CORS_ORIGIN.split(",")] else None

def tra_json(obj, ma=200, cors=True, compact=False):
    h = {"Cache-Control": "no-store"}
    c_ = _cors() if cors else None
    if c_: h["Access-Control-Allow-Origin"] = c_
    if cors and CORS_ORIGIN != "*": h["Vary"] = "Origin"
    raw = json.dumps(obj, ensure_ascii=False, indent=None if compact else 2, separators=(",", ":") if compact else None)
    return Response(raw, ma, content_type="application/json; charset=utf-8", headers=h)

# ═══════════════ API CÔNG KHAI  /tx/hu  /tx/md5 ═══════════════
def _chuan_ban(s):
    s = (s or "").strip().lower().replace("ũ", "u").replace(".json", "")
    return s

def _gioi_han_ip(ip_, gioi=240):
    now_ = time.time(); q = DEM_API.setdefault(ip_, deque())
    while q and now_ - q[0] > 60: q.popleft()
    if len(q) >= gioi: return False
    q.append(now_)
    if len(DEM_API) > 5000: DEM_API.clear()
    return True

def _tim_key(tok):
    if not tok: return None
    hh = hashlib.sha256(tok.encode()).hexdigest()
    for k in KEYS.values():
        if hmac.compare_digest(k["hash"], hh): return k
    return None

def key_admin():
    """Key vĩnh viễn của admin. Có SECRET_KEY thì cố định qua mọi lần deploy, không thì lưu trong CFG."""
    sk = os.getenv("SECRET_KEY")
    if sk:
        h = hmac.new(sk.encode(), b"admin-view-key", hashlib.sha256).hexdigest()[:24].upper()
        return "PAW-ADM-" + h
    with LOCK:
        if not CFG.get("key_admin"):
            CFG["key_admin"] = "PAW-ADM-" + secrets.token_hex(12).upper(); luu_sau()
        return CFG["key_admin"]

def kiem_key():
    """None = được vào. Ngược lại trả (thông báo, mã). Cũng trả nhãn key để ghi nhật ký."""
    if not CFG.get("yeu_cau_key"): return None, "công khai"
    tok = (request.headers.get("X-API-Key") or request.args.get("key", "")).strip()
    if API_KEY and tok and hmac.compare_digest(tok.encode(), API_KEY.encode()): return None, "key chủ"
    if tok and hmac.compare_digest(tok.encode(), key_admin().encode()): return None, "key admin"
    k = _tim_key(tok)
    if not tok: return ("Cần key: thêm ?key=KEY của bạn vào link", 401), "—"
    if not k: sai_key(_ip()); return ("Key không đúng", 401), "—"
    if k.get("khoa"): return ("Key đã bị khoá", 403), k["nhan"]
    if k.get("het_han") and k["het_han"] < time.time(): return ("Key đã hết hạn", 403), k["nhan"]
    q = KEY_Q.setdefault(k["id"], deque()); now_ = time.time()
    while q and now_ - q[0] > 60: q.popleft()
    if len(q) >= int(k.get("rpm") or 60): return ("Gọi quá nhanh với key này (giới hạn %s lần/phút)" % (k.get("rpm") or 60), 429), k["nhan"]
    q.append(now_)
    k["lan_cuoi"] = bay_gio(); k["ip_cuoi"] = _ip(); k["goi"] = int(k.get("goi", 0)) + 1
    luu_sau(gist=False)
    return None, k["nhan"]

def _log_api(ban, st, nhan):
    API_LOG.appendleft({"t": bay_gio(), "ip": _ip(), "ban": ban, "st": st, "key": nhan})

def dung_api(ban):
    d = DATA[ban]; m = d["moi"]; ls = d["lich_su"]
    last = ls[0] if ls and ls[0]["phien"] == m["phien_truoc"] else None
    if last:
        thang = last["trang"] == "WIN"
        kq_dd = ("✅ THẮNG" if thang else "❌ THUA"); ic = ICON[last["trang"]]; tt = "THẮNG" if thang else "THUA"
    else:
        kq_dd = "⏳ CHƯA CÓ DỰ ĐOÁN CHO PHIÊN NÀY"; ic = "⏳"; tt = "CHƯA CÓ"
    st = thong_ke(ls)
    out = {"ban": TEN[ban],
           "phien_truoc": m["phien_truoc"],
           "xuc_xac": " ".join(map(str, m["xuc_xac"])) if m["xuc_xac"] else "—",
           "tong": m["tong"],
           "ket_qua": HIEN[m["ket_qua"]],
           "phien_tiep_theo": m["phien_tiep_theo"],
           "du_doan": HIEN[m["du_doan"]],
           "ti_le": "%.1f%%" % m["do_tin_cay"],
           "ket_qua_du_doan": kq_dd,
           "thang_thua": tt,
           "icon": ic,
           "cap_nhat": bay_gio(),
           "thong_ke": {"thang": st["win"], "thua": st["lose"], "ty_le_thang_that": ("%.1f%%" % st["ty_le"]) if st["ty_le"] is not None else "—"}}
    if d["loi"]: out["canh_bao"] = "Nguồn dữ liệu đang lỗi (%s) — đang trả dự đoán gần nhất" % d["loi"]
    return out

def gon(o):
    tk = o["thong_ke"]
    out = {"ban": o["ban"], "phien": o["phien_tiep_theo"], "du_doan": o["du_doan"], "ti_le": o["ti_le"],
           "phien_truoc": "#%s · %s = %s %s" % (o["phien_truoc"], o["xuc_xac"].replace(" ", "-"), o["tong"], o["ket_qua"]),
           "lan_truoc": o["ket_qua_du_doan"],
           "thang_thua": "%s/%s (%s thật)" % (tk["thang"], tk["thua"], tk["ty_le_thang_that"])}
    if "canh_bao" in o: out["canh_bao"] = o["canh_bao"]
    return out

def dang_chu(o):
    return "\n".join(["Phiên trước #%s" % o["phien_truoc"], "Xúc xắc: %s" % o["xuc_xac"], "Kết quả: %s" % o["ket_qua"],
                      "Phiên tiếp theo #%s" % o["phien_tiep_theo"], "Dự đoán: %s" % o["du_doan"], "Tỉ lệ: %s" % o["ti_le"],
                      "Kết quả dự đoán: %s" % o["ket_qua_du_doan"], "Cập nhật: %s" % o["cap_nhat"]])

def _vao_api(ban_raw):
    """chung cho /tx/<ban> và /tx/<ban>/lich-su. Trả (ban, None) hoặc (None, Response)."""
    compact = request.args.get("compact") == "1"
    if not _gioi_han_ip(_ip()):
        return None, tra_json({"loi": "gọi quá nhanh, thử lại sau ít giây"}, 429, compact=compact)
    ban = _chuan_ban(ban_raw)
    if ban not in DATA: return None, tra_json({"loi": "bàn không tồn tại", "ban_hop_le": ["hu", "md5", "all"]}, 404, compact=compact)
    w_ = key_khoa(_ip())
    if w_: return None, tra_json({"loi": "Sai key quá nhiều lần — thử lại sau %d giây" % w_}, 429, compact=compact)
    loi, nhan = kiem_key()
    if loi:
        _log_api(ban, loi[1], nhan); return None, tra_json({"loi": loi[0]}, loi[1], compact=compact)
    d = DATA[ban]
    if not d["bat"]:
        _log_api(ban, 503, nhan); return None, tra_json({"loi": "API bàn này đang tắt"}, 503, compact=compact)
    if not d["moi"]:
        SAN_SANG[ban].wait(8)                                  # vừa khởi động: chờ lượt nạp đầu tiên thay vì trả lỗi ngay
        if not d["moi"]:
            _log_api(ban, 503, nhan)
            return None, tra_json({"ban": TEN[ban], "trang_thai": "ĐANG TẢI DỮ LIỆU", "chi_tiet": d["loi"] or "chờ lượt nạp đầu tiên",
                                   "thong_bao": "Thử lại sau vài giây"}, 503, compact=compact)
    _log_api(ban, 200, nhan)
    return ban, None

def api_v2(ban):
    """JSON mới: lồng nhau, số là số (không phải chuỗi), kèm khối hien_thi cho app chỉ cần in ra."""
    d = DATA[ban]; m = d["moi"]; ls = d["lich_su"]
    last = ls[0] if ls and ls[0]["phien"] == m["phien_truoc"] else None
    st = thong_ke(ls); ck = st["chuoi_hien_tai"]
    xx = list(m["xuc_xac"] or [])
    lan = None
    if last:
        w = last["trang"] == "WIN"
        lan = {"phien": last["phien"], "chon": HIEN[last["du_doan"]], "ket_qua": HIEN[last["ket_qua"]],
               "thang": w, "ket_luan": "THẮNG" if w else "THUA", "icon": ICON[last["trang"]]}
    return {
        "ban": TEN[ban], "ma": ban, "trang_thai": "CU" if d["loi"] else "LIVE",
        "phien_truoc": {"phien": m["phien_truoc"], "xuc_xac": xx, "tong": m["tong"], "ket_qua": HIEN[m["ket_qua"]]},
        "du_doan": {"phien": m["phien_tiep_theo"], "chon": HIEN[m["du_doan"]], "ti_le": m["do_tin_cay"]},
        "lan_truoc": lan,
        "thong_ke": {"thang": st["win"], "thua": st["lose"], "tong": st["n"], "ty_le_thang": st["ty_le"],
                     "chuoi_hien_tai": ("%d %s" % (ck["so"], "thắng" if ck["loai"] == "WIN" else "thua")) if ck["loai"] else None},
        "hien_thi": {
            "du_doan": "%s · %.1f%%" % (HIEN[m["du_doan"]], m["do_tin_cay"]),
            "phien_truoc": "#%s · %s = %s %s" % (m["phien_truoc"], "-".join(map(str, xx)) or "—", m["tong"], HIEN[m["ket_qua"]]),
            "lan_truoc": (lan["icon"] + " " + lan["ket_luan"]) if lan else "⏳ CHƯA CÓ DỰ ĐOÁN CHO PHIÊN NÀY",
            "thang_thua": "%d/%d%s" % (st["win"], st["lose"], (" (%.1f%%)" % st["ty_le"]) if st["ty_le"] is not None else "")},
        "nguon": {"do_tre_ms": d["ms"], "tuoi_giay": int(time.time() - d["ok_ts"]) if d["ok_ts"] else None,
                  **({"canh_bao": "Nguồn đang lỗi (%s) — trả dự đoán gần nhất" % d["loi"]} if d["loi"] else {})},
        "cap_nhat": m["cap_nhat"], "ts": int(time.time())}

@app.get("/tx/all")
def api_all():
    compact = request.args.get("compact") == "1"
    if not _gioi_han_ip(_ip()): return tra_json({"loi": "gọi quá nhanh, thử lại sau ít giây"}, 429, compact=compact)
    w_ = key_khoa(_ip())
    if w_: return tra_json({"loi": "Sai key quá nhiều lần — thử lại sau %d giây" % w_}, 429, compact=compact)
    loi, nhan = kiem_key()
    if loi: _log_api("all", loi[1], nhan); return tra_json({"loi": loi[0]}, loi[1], compact=compact)
    out = {}
    for b, d in DATA.items():
        out[b] = ({"ban": TEN[b], "ma": b, "trang_thai": "TAT"} if not d["bat"] else
                  {"ban": TEN[b], "ma": b, "trang_thai": "DANG_TAI"} if not d["moi"] else api_v2(b))
    _log_api("all", 200, nhan)
    return tra_json({"cap_nhat": bay_gio(), "ts": int(time.time()), "cac_ban": out}, compact=compact)

@app.get("/tx/<ban>")
def api(ban):
    ban, err = _vao_api(ban)
    if err: return err
    compact = request.args.get("compact") == "1"
    if request.args.get("format") == "text":
        return Response(dang_chu(dung_api(ban)), content_type="text/plain; charset=utf-8",
                        headers={"Access-Control-Allow-Origin": _cors() or "null", "Cache-Control": "no-store"})
    if request.args.get("full") == "1": o = dung_api(ban)             # ?full=1 → JSON đầy đủ kiểu cũ (chuỗi hiển thị)
    elif request.args.get("v") == "1": o = gon(dung_api(ban))         # ?v=1  → JSON gọn kiểu cũ (để app cũ không gãy)
    else: o = api_v2(ban)
    return tra_json(o, compact=compact)

@app.get("/tx/<ban>/lich-su")
def api_ls(ban):
    ban, err = _vao_api(ban)
    if err: return err
    try: lim = max(1, min(HIST_MAX, int(request.args.get("limit", 50))))
    except ValueError: lim = 50
    ls = DATA[ban]["lich_su"]; st = thong_ke(ls); compact = request.args.get("compact") == "1"
    if request.args.get("v") == "1":
        return tra_json({"ban": TEN[ban], "cap_nhat": bay_gio(),
                         "thong_ke": {"thang": st["win"], "thua": st["lose"], "ty_le_thang_that": ("%.1f%%" % st["ty_le"]) if st["ty_le"] is not None else "—"},
                         "lich_su": [{"phien": h["phien"], "xuc_xac": " ".join(map(str, h["xuc_xac"])) if h["xuc_xac"] else "—", "tong": h.get("tong"),
                                      "ket_qua": HIEN[h["ket_qua"]], "du_doan": HIEN[h["du_doan"]], "ti_le": ("%.1f%%" % h["p"]) if h.get("p") else None,
                                      "ket_qua_du_doan": ("✅ THẮNG" if h["trang"] == "WIN" else "❌ THUA"), "icon": ICON[h["trang"]]} for h in ls[:lim]]},
                        compact=compact)
    ck = st["chuoi_hien_tai"]
    return tra_json({
        "ban": TEN[ban], "ma": ban, "cap_nhat": bay_gio(), "ts": int(time.time()),
        "thong_ke": {"thang": st["win"], "thua": st["lose"], "tong": st["n"], "ty_le_thang": st["ty_le"], "ci95": st["ci95"],
                     "chuoi_hien_tai": ("%d %s" % (ck["so"], "thắng" if ck["loai"] == "WIN" else "thua")) if ck["loai"] else None,
                     "chuoi_thang_max": st["chuoi_thang_max"], "chuoi_thua_max": st["chuoi_thua_max"]},
        "so_dong": min(lim, len(ls)),
        "lich_su": [{"phien": h["phien"], "xuc_xac": list(h["xuc_xac"] or []), "tong": h.get("tong"), "ket_qua": HIEN[h["ket_qua"]],
                     "du_doan": HIEN[h["du_doan"]], "ti_le": h.get("p"), "thang": h["trang"] == "WIN", "icon": ICON[h["trang"]],
                     "luc": h.get("t", "")} for h in ls[:lim]]}, compact=compact)

@app.get("/health")
def health(): return "ok"

@app.route("/")
def goc():
    return tra_json({"ok": True, "endpoints": ["/tx/hu", "/tx/md5", "/tx/all", "/tx/<ban>/lich-su"],
                     "tuy_chon": {"compact=1": "JSON nén 1 dòng", "format=text": "dạng chữ", "v=1": "JSON gọn kiểu cũ", "full=1": "JSON đầy đủ kiểu cũ", "limit=N": "số dòng lịch sử"}}, compact=True)

# ═══════════════ ADMIN: ĐĂNG NHẬP ═══════════════
def _html(tpl, **kw):
    for k, v in kw.items(): tpl = tpl.replace("__" + k.upper() + "__", str(v))
    return Response(tpl, content_type="text/html; charset=utf-8")

def _esc(s): return (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;"))

@app.route(AP, methods=["GET", "POST"])
def admin():
    ip_ = _ip()
    loi = "" if (ADMIN_PASSWORD or ADMIN_HASH) else "Chưa đặt mật khẩu admin trên máy chủ (biến ADMIN_PASSWORD)."
    if request.method == "POST":
        cho = khoa_con(ip_)
        if khoa_toan_he_thong() and not (_ALLOW_NETS and ip_duoc_phep(ip_)):
            cho = max(cho, 120)                                                # đang bị dò hàng loạt: ai cũng phải đợi (trừ IP trong allowlist)
        if not cung_nguon() or not hmac.compare_digest(str(request.form.get("csrf", "")), str(session.get("lcsrf", "x"))):
            loi = "Phiên đăng nhập không hợp lệ, hãy tải lại trang."
        elif cho:
            loi = "Thử sai quá nhiều — khoá thêm %d giây." % cho; ghi_log("bị khoá")
        elif kiem_tra_mk(request.form.get("mk", "")) and totp_ok(request.form.get("otp", "")):
            FAIL.pop(ip_, None); session.clear()
            session["ok"] = True; session["csrf"] = secrets.token_hex(16); session["ua"] = UA_HASH()
            session["ep"] = CFG.get("epoch", 1); session["t0"] = time.time(); session["ip"] = _ip(); session.permanent = True
            ghi_log("đăng nhập OK")
            return redirect(AP)
        else:
            sai_mk(ip_); ghi_log("sai mật khẩu" + (" / mã 2FA" if TOTP_SECRET else "")); loi = "Sai mật khẩu%s." % (" hoặc mã 2FA" if TOTP_SECRET else "")
    if not dang_nhap():
        session["lcsrf"] = session.get("lcsrf") or secrets.token_hex(16)
        return _html(LOGIN, nonce=g.nonce, csrf=session["lcsrf"], loi=_esc(loi), otp="1" if TOTP_SECRET else "0",
                     khoa=khoa_con(ip_), ap=AP)
    return _html(ADMIN_PAGE, nonce=g.nonce, csrf=session["csrf"], ap=AP)

# ═══════════════ ADMIN: DỮ LIỆU + THAO TÁC ═══════════════
def _key_pub(k):
    return {"id": k["id"], "nhan": k["nhan"], "tien_to": k.get("tien_to", ""), "tao": k.get("tao", ""), "het_han": k.get("het_han", 0),
            "rpm": k.get("rpm", 60), "khoa": bool(k.get("khoa")), "goi": k.get("goi", 0), "lan_cuoi": k.get("lan_cuoi", ""), "ip_cuoi": k.get("ip_cuoi", "")}

def _state():
    now_ = time.time(); bans = {}
    with LOCK:
        for b, d in DATA.items():
            m = d["moi"]; ls = d["lich_su"]
            bans[b] = {"ten": TEN[b], "bat": d["bat"], "loi": d["loi"], "ms": d["ms"], "n_ok": d["n_ok"], "n_loi": d["n_loi"],
                       "tuoi_giay": int(now_ - d["ok_ts"]) if d["ok_ts"] else None, "mirror": d["mirror"], "so_phien_kho": len(d["chuoi"]),
                       "moi": ({k: m[k] for k in ("phien_truoc", "xuc_xac", "tong", "ket_qua", "phien_tiep_theo", "du_doan", "p_tai", "do_tin_cay",
                                                  "backtest", "ti_le", "cap_nhat")} if m else None),
                       "chuyen_gia": (m["phan_tich"][:8] if m else []), "tk": thong_ke(ls),
                       "ls": [{"phien": h["phien"], "du_doan": h["du_doan"], "ket_qua": h["ket_qua"], "xuc_xac": h["xuc_xac"], "tong": h.get("tong"),
                               "p": h.get("p"), "trang": h["trang"], "t": h.get("t", "")} for h in ls[:100]]}
        keys = [_key_pub(k) for k in sorted(KEYS.values(), key=lambda k: k.get("tao", ""), reverse=True)]
        cfg = dict(CFG); audit = list(AUDIT)[:40]; nk = list(NHAT_KY)[:40]; al = list(API_LOG)[:60]
    bi_khoa = [{"ip": ip_, "con": khoa_con(ip_), "sai": f[0], "loai": "đăng nhập"} for ip_, f in FAIL.items() if khoa_con(ip_)] + \
              [{"ip": ip_, "con": key_khoa(ip_), "sai": f[0], "loai": "dò key API"} for ip_, f in FAIL_KEY.items() if key_khoa(ip_)]
    return {"ok": True, "key_admin": key_admin(), "bay_gio": bay_gio(), "chay_duoc": int(now_ - BOOT), "bans": bans, "keys": keys, "cfg": cfg, "audit": audit,
            "nhatky": nk, "api_log": al, "bi_khoa": bi_khoa, "ap": AP,
            "hethong": {"totp": bool(TOTP_SECRET), "hash": bool(ADMIN_HASH), "secret_key": bool(os.getenv("SECRET_KEY")),
                        "mk_dai": bool(ADMIN_HASH) or len(ADMIN_PASSWORD) >= 12, "allow_ip": bool(_ALLOW_NETS), "bind_ip": BIND_IP,
                        "cors": CORS_ORIGIN != "*", "hosts": bool(ALLOWED_HOSTS), "dang_do": khoa_toan_he_thong(), "gist": bool(GIST_TOKEN and GIST_ID), "gist_ok": _gist_state["ok"],
                        "gist_msg": _gist_state["msg"], "api_key_chu": bool(API_KEY), "poll": POLL, "https": IS_PROD, "store": STORE,
                        "luong": {b: bool(_LUONG.get(b) and _LUONG[b].is_alive()) for b in URLS}, "mirrors": {b: URLS[b] for b in URLS}}}

def jr(obj, ma=200):
    return tra_json(obj, ma, cors=False, compact=True)

def _quyen():
    return dang_nhap() and cung_nguon() and hmac.compare_digest(request.headers.get("X-CSRF", ""), str(session.get("csrf", "x")))

@app.get(AP + "/api/state")
def api_state():
    if not dang_nhap(): return jr({"ok": False, "loi": "het_phien"}, 401)
    return jr(_state())

_ALPHA = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
def _tao_token():
    blk = lambda: "".join(secrets.choice(_ALPHA) for _ in range(4))
    return "PAW-%s-%s-%s-%s" % (blk(), blk(), blk(), blk())

@app.post(AP + "/api/act")
def act():
    if not _quyen(): return jr({"ok": False, "loi": "Phiên hết hạn — tải lại trang"}, 403)
    j = request.get_json(silent=True) or {}
    viec = str(j.get("viec") or ""); ban = j.get("ban")
    if viec == "thoat":
        ghi_log("đăng xuất"); session.clear(); return jr({"ok": True})
    if viec == "lay":
        for b in ([ban] if ban in DATA else list(DATA)):
            threading.Thread(target=cap_nhat, args=(b,), daemon=True).start()
        kiem_toan("làm mới nguồn", ban or "tất cả"); return jr({"ok": True, "tb": "Đang nạp lại dữ liệu nguồn…"})
    if viec == "bat" and ban in DATA:
        with LOCK: DATA[ban]["bat"] = not DATA[ban]["bat"]; bat = DATA[ban]["bat"]
        kiem_toan("bật API" if bat else "tắt API", ban); return jr({"ok": True, "tb": "%s: %s" % (TEN[ban], "ĐÃ BẬT" if bat else "ĐÃ TẮT")})
    if viec == "xoa" and ban in DATA:
        with LOCK: n = len(DATA[ban]["lich_su"]); DATA[ban]["lich_su"] = []
        kiem_toan("xoá lịch sử", "%s (%d dòng)" % (ban, n)); return jr({"ok": True, "tb": "Đã xoá %d dòng lịch sử %s" % (n, TEN[ban])})
    if viec == "cfg":
        with LOCK:
            if "yeu_cau_key" in j: CFG["yeu_cau_key"] = bool(j["yeu_cau_key"])
        kiem_toan("bắt buộc key", CFG["yeu_cau_key"])
        return jr({"ok": True, "tb": "API giờ %s" % ("CẦN KEY" if CFG["yeu_cau_key"] else "MỞ CÔNG KHAI")})
    if viec == "key_tao":
        nhan = str(j.get("nhan") or "").strip()[:40]
        if not nhan: return jr({"ok": False, "tb": "Nhập tên/ghi chú khách"}, 400)
        try: ngay = float(j.get("ngay") or 0); rpm = int(j.get("rpm") or 60)
        except (TypeError, ValueError): return jr({"ok": False, "tb": "Số ngày / giới hạn không hợp lệ"}, 400)
        ngay = max(0.0, min(3650.0, ngay)); rpm = max(1, min(600, rpm))
        tok = _tao_token(); kid = secrets.token_hex(4)
        with LOCK:
            KEYS[kid] = {"id": kid, "nhan": nhan, "tien_to": tok[:8], "hash": hashlib.sha256(tok.encode()).hexdigest(), "tao": bay_gio(),
                         "het_han": (time.time() + ngay * 86400) if ngay else 0, "rpm": rpm, "khoa": False, "goi": 0, "lan_cuoi": "", "ip_cuoi": ""}
        kiem_toan("tạo key", "%s · %s ngày · %d/phút" % (nhan, ngay or "vĩnh viễn", rpm))
        return jr({"ok": True, "key": tok, "tb": "Đã tạo key — chỉ hiện MỘT LẦN, hãy sao chép ngay"})
    if viec in ("key_khoa", "key_xoa", "key_giahan"):
        k = KEYS.get(str(j.get("id")))
        if not k: return jr({"ok": False, "tb": "Không thấy key"}, 404)
        with LOCK:
            if viec == "key_khoa": k["khoa"] = not k.get("khoa"); tb = "Đã %s key %s" % ("KHOÁ" if k["khoa"] else "MỞ", k["nhan"])
            elif viec == "key_xoa": KEYS.pop(k["id"], None); tb = "Đã xoá key %s" % k["nhan"]
            else:
                try: them = max(0.0, min(3650.0, float(j.get("ngay") or 0)))
                except (TypeError, ValueError): return jr({"ok": False, "tb": "Số ngày không hợp lệ"}, 400)
                base = max(k.get("het_han") or 0, time.time()) if (k.get("het_han") or them) else 0
                k["het_han"] = base + them * 86400 if them else 0; k["khoa"] = False
                tb = "Đã gia hạn %s thêm %g ngày" % (k["nhan"], them)
        kiem_toan(viec, tb); return jr({"ok": True, "tb": tb})
    if viec == "test_nguon" and ban in DATA:
        kq = []
        for u in URLS[ban]:
            t0 = time.time(); rows, err = _fetch_one(u)
            kq.append({"url": u, "ms": int((time.time() - t0) * 1000), "n": len(rows), "moi_nhat": rows[-1]["id"] if rows else None, "loi": err})
        return jr({"ok": True, "kq": kq})
    if viec == "mo_khoa_ip":
        FAIL.pop(str(j.get("ip")), None); FAIL_KEY.pop(str(j.get("ip")), None); kiem_toan("mở khoá IP", j.get("ip")); return jr({"ok": True, "tb": "Đã mở khoá IP"})
    if viec == "huy_phien":
        with LOCK: CFG["epoch"] = int(CFG.get("epoch", 1)) + 1
        kiem_toan("thu hồi mọi phiên admin"); session.clear(); return jr({"ok": True, "tb": "Đã đăng xuất mọi thiết bị", "thoat": True})
    return jr({"ok": False, "tb": "Thao tác không hợp lệ"}, 400)

@app.get(AP + "/csv/<ban>")
def xuat_csv(ban):
    if not dang_nhap() or ban not in DATA: abort(404)
    ok = lambda v: str(v).replace(",", " ").replace("\n", " ")
    dong = ["phien,du_doan,ket_qua,xuc_xac,tong,ti_le,trang,luc"] + ["%s,%s,%s,%s,%s,%s,%s,%s" % (h["phien"], ok(h["du_doan"]), ok(h["ket_qua"]), "-".join(map(str, h["xuc_xac"])),
                                                              h.get("tong", ""), h.get("p", ""), ok(h["trang"]), ok(h.get("t", ""))) for h in DATA[ban]["lich_su"]]
    return Response("\n".join(dong), content_type="text/csv; charset=utf-8", headers={"Content-Disposition": "attachment; filename=%s.csv" % ban})

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.getenv("PORT", 5000)), threaded=True)

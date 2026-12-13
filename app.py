"""Server API phân tích Tài/Xỉu + trang admin. Chạy: gunicorn app:app --workers 1 --threads 4"""
import os, json, time, hmac, secrets, threading, math, hashlib
from collections import deque
from datetime import datetime, timezone, timedelta
import requests
from flask import Flask, request, session, redirect, render_template_string, abort, Response, g
from werkzeug.middleware.proxy_fix import ProxyFix
from werkzeug.security import check_password_hash

URLS = {"hu": os.getenv("API_URL_HU", "https://wtx.tele68.com/v1/tx/sessions"),
        "md5": os.getenv("API_URL_MD5", "https://wtxmd52.tele68.com/v1/txmd5/sessions")}
TEN = {"hu": "Bàn Hũ", "md5": "Bàn MD5"}
VN = timezone(timedelta(hours=7))
ADMIN_PASSWORD = os.getenv("ADMIN_PASSWORD", "")
STORE = os.getenv("STORE_FILE", "data.json")

CAP = 8
MAX_BO_NHO = 1500      # số phiên lưu dồn mỗi bàn (nguồn chỉ trả ~105)
CUA_SO     = 600       # số phiên gần nhất cho chuyên gia đọc
BUOC_BT    = 150       # số vị trí chấm lại (walk-forward) để học trọng số + backtest
ETA, GIAM  = 0.6, 0.96

def _logit(p):
    p = min(max(p, 0.15), 0.85)          # không chuyên gia nào được tuyên bố chắc quá 85%
    return math.log(p / (1 - p))

def _sig(z):
    return 1 / (1 + math.exp(-z))

def _nhom_diem(p):
    return None if p is None else (0 if p <= 7 else 1 if p <= 10 else 2 if p <= 13 else 3)

def chuyen_gia(seq, pts):
    """Mỗi chuyên gia trả P(phiên tới = TÀI) chỉ dựa trên quá khứ seq (T/X). Luôn có đủ ngay cả khi dữ liệu ngắn."""
    n = len(seq); base = (seq.count("T") + 1) / (n + 2)
    out = {"Nền (tần suất chung)": base}
    for k in (1, 2, 3, 4):
        if n <= k + 1: continue
        ctx = seq[n - k:]
        t = x = 0
        for i in range(k, n):
            if seq[i - k:i] == ctx:
                if seq[i] == "T": t += 1
                else: x += 1
        out["Mẫu %d phiên" % k] = (t + 6 * base) / (t + x + 6)       # kéo về nền khi ít mẫu (Bayes)
    last = seq[-1]; r = 1
    while r < n and seq[n - 1 - r] == last: r += 1
    rc = min(r, 6); cont = tot = 0; run = 1
    for i in range(1, n):
        if min(run, 6) == rc:
            tot += 1; cont += seq[i] == seq[i - 1]
        run = run + 1 if seq[i] == seq[i - 1] else 1
    pc = (cont + 3) / (tot + 6)
    out["Bệt/đảo theo độ dài cầu"] = pc if last == "T" else 1 - pc
    w = seq[-12:]; chuyen = [w[i] != w[i - 1] for i in range(1, len(w))]
    if chuyen:
        pf = (sum(chuyen) + 2) / (len(chuyen) + 4)                      # tỷ lệ đảo chiều gần đây
        out["Nhịp 1-1"] = pf if last == "X" else 1 - pf
    for w_ in (10, 20):
        if n >= w_:
            f = seq[-w_:].count("T") / w_
            out["Hồi về TB %d" % w_] = 0.5 + (0.5 - f) * 0.4
            out["Đà %d" % w_] = 0.5 + (f - 0.5) * 0.4
    g = _nhom_diem(pts[-1]) if pts else None
    if g is not None:
        t = x = 0
        for i in range(1, n):
            if _nhom_diem(pts[i - 1]) == g:
                if seq[i] == "T": t += 1
                else: x += 1
        if t + x:
            out["Điểm xúc xắc trước"] = (t + 8 * base) / (t + x + 8)
    # ── Họ chuyên gia CẦU: đọc chuỗi theo "đợt" (độ dài từng cầu bệt) để thấy cầu gãy/chuyển (1-1 → 1-2 → bệt…)
    runs = []
    for c_ in seq:
        if runs and runs[-1][0] == c_: runs[-1][1] += 1
        else: runs.append([c_, 1])
    cur = min(runs[-1][1], CAP); done = [min(x[1], CAP) for x in runs[:-1]]
    for H, tenH in ((16, "ngắn"), (50, "vừa"), (0, "dài")):
        Lh = done[-H:] if H else done
        if len(Lh) < 4: continue
        p_ = 0.5
        for o in range(0, 4):                                    # bậc 0..3: nhớ 0-3 đợt liền trước làm ngữ cảnh
            if o > len(Lh): break
            ctx = tuple(Lh[len(Lh) - o:]) if o else ()
            risk = cont = 0
            for j in range(o, len(Lh)):
                if o and tuple(Lh[j - o:j]) != ctx: continue
                if Lh[j] >= cur:
                    risk += 1; cont += Lh[j] > cur
            p_ = (cont + 3 * p_) / (risk + 3)                    # xác suất cầu đang chạy còn kéo dài thêm (lùi dần về bậc thấp)
            if o >= 1: out["Cầu %s bậc %d" % (tenH, o)] = p_ if last == "T" else 1 - p_
    for per in (2, 3, 4, 5, 6):                                  # chu kỳ lặp: 1-1 (2), 1-2 (3), 2-2 (4), 2-3 (5), 3-3 (6)
        for w_, tn in ((10, "nhanh"), (30, "chậm")):
            if n > per + w_:
                m_ = sum(seq[i] == seq[i - per] for i in range(n - w_, n)); q_ = (m_ + 2) / (w_ + 4)
                out["Chu kỳ %d %s" % (per, tn)] = q_ if seq[n - per] == "T" else 1 - q_
    return out

def phan_tich(seq, pts=None):
    """Luôn trả một phía TAI/XIU. Trọng số chuyên gia học walk-forward trên chính chuỗi (không nhìn trước tương lai)."""
    seq = [c for c in seq if c in ("T", "X")][-CUA_SO:]
    if not seq: seq = ["T"]
    pts = (pts if pts and len(pts) >= len(seq) else [None] * len(seq))[-len(seq):]
    n = len(seq); loss = {}; dung = tong = 0
    for i in range(max(8, n - BUOC_BT), n):
        ps = chuyen_gia(seq[:i], pts[:i])
        if loss:
            ws = {k: math.exp(-ETA * 20 * (loss.get(k, 0.69) - min(loss.values()))) for k in ps}
            z = sum(ws[k] * _logit(ps[k]) for k in ps) / sum(ws.values())
            tong += 1; dung += (_sig(z) >= 0.5) == (seq[i] == "T")
        for k, p in ps.items():
            y = 1.0 if seq[i] == "T" else 0.0
            l = -(y * math.log(max(p, 1e-6)) + (1 - y) * math.log(max(1 - p, 1e-6)))
            loss[k] = loss.get(k, 0.69) * GIAM + l * (1 - GIAM)
    ps = chuyen_gia(seq, pts)
    ws = {k: math.exp(-ETA * 20 * (loss.get(k, 0.69) - min(loss.values() or [0.69]))) for k in ps}
    tw = sum(ws.values())
    z = sum(ws[k] * _logit(ps[k]) for k in ps) / tw
    p = _sig(z * min(1.0, n / 60))          # dữ liệu càng ngắn càng co về 50%, không phóng đại tin cậy
    if abs(p - 0.5) < 1e-9: p = 0.5 + (0.001 if ps["Nền (tần suất chung)"] >= 0.5 else -0.001)
    ds = [{"ten": k, "p_tai": round(100 * ps[k], 1), "w": round(100 * ws[k] / tw, 1)} for k in ps]
    ds.sort(key=lambda a: -a["w"])
    return {"du_doan": "T" if p >= 0.5 else "X", "p_tai": round(100 * p, 1),
            "do_tin_cay": round(100 * max(p, 1 - p), 1), "chuyen_gia": ds,
            "backtest": {"dung": int(dung), "tong": tong, "ty_le": round(100 * dung / tong, 1) if tong else None}}

def fetch_sessions(url):
    """Đọc lịch sử phiên công khai: [{'id','result','point','dices'}] xếp cũ→mới.
    Mọi lỗi mạng/parse → [] (không bao giờ làm sập vòng cược)."""
    try:
        d = requests.get(url, timeout=8, headers={"User-Agent": "Mozilla/5.0"}).json()
    except Exception as e:
        print("LỖI ĐỌC API:", e)
        return []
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

LOCK = threading.Lock()
DATA = {b: {"lich_su": [], "cho": None, "moi": None, "bat": True, "loi": "đang tải", "chuoi": []} for b in URLS}
try:
    with open(STORE, encoding="utf-8") as f:
        for b, v in json.load(f).items():
            if b in DATA: DATA[b].update(v)
except (OSError, ValueError):
    pass
for _b in DATA:                                   # bỏ dự đoán kiểu cũ (có thể là NGHI) để tính lại bằng engine mới
    if not (DATA[_b].get("moi") or {}).get("backtest"): DATA[_b]["moi"] = None; DATA[_b]["cho"] = None
    DATA[_b]["lich_su"] = [h for h in DATA[_b]["lich_su"] if h.get("trang") in ("WIN", "LOSE")]

def bay_gio():
    return datetime.now(VN).strftime("%H:%M:%S %d/%m/%Y")

def luu():
    with open(STORE + ".tmp", "w", encoding="utf-8") as f:
        json.dump(DATA, f, ensure_ascii=False)
    os.replace(STORE + ".tmp", STORE)

def cap_nhat(ban):
    rows = fetch_sessions(URLS[ban])
    with LOCK:
        d = DATA[ban]
        if not rows:
            d["loi"] = "không đọc được API nguồn"
            return
        d["loi"] = ""
        cuoi = rows[-1]
        if d["moi"] and d["moi"]["phien_truoc"] >= cuoi["id"]:
            return
        # gộp dồn phiên mới vào kho dài hạn (nguồn chỉ trả ~105 phiên)
        kho = {x[0]: x for x in d.get("chuoi", [])}
        if rows and kho and rows[-1]["id"] < max(kho) - 500: kho = {}      # nguồn reset ID
        for r in rows:
            kho.setdefault(r["id"], [r["id"], "T" if r["result"] == "TAI" else "X", r["point"]])
        d["chuoi"] = [kho[i] for i in sorted(kho)[-MAX_BO_NHO:]]
        cho = d["cho"]
        if cho and cho.get("du_doan"):
            r = next((r for r in rows if r["id"] == cho["phien"]), None)
            if r:
                kq = "WIN" if cho["du_doan"] == r["result"] else "LOSE"
                d["lich_su"] = ([{"phien": r["id"], "du_doan": cho["du_doan"],
                                  "ket_qua": r["result"], "xuc_xac": r["dices"], "trang": kq}] + d["lich_su"])[:200]
        seq = [x[1] for x in d["chuoi"]]; pts = [x[2] for x in d["chuoi"]]
        try:
            pt = phan_tich(seq, pts)
        except Exception as e:                                             # lỗi bất ngờ vẫn ra dự đoán, không sập vòng lặp
            print("LỖI PHÂN TÍCH:", type(e).__name__, e)
            t_ = seq.count("T"); pt = {"du_doan": "T" if t_ * 2 >= len(seq) else "X", "p_tai": 50.0, "do_tin_cay": 50.0,
                                       "chuyen_gia": [], "backtest": {"dung": 0, "tong": 0, "ty_le": None}}
        dd = {"T": "TAI", "X": "XIU"}[pt["du_doan"]]                      # luôn có dự đoán, không nghỉ
        d["cho"] = {"phien": cuoi["id"] + 1, "du_doan": dd}
        tai = round(100 * seq.count("T") / len(seq), 1)
        d["moi"] = {
            "ban": ban,
            "phien_truoc": cuoi["id"],
            "ket_qua": "_".join(map(str, cuoi["dices"] + [cuoi["result"]])),
            "phien_tiep_theo": cuoi["id"] + 1,
            "du_doan": dd,
            "p_tai": pt["p_tai"], "do_tin_cay": pt["do_tin_cay"], "backtest": pt["backtest"],
            "ti_le": {"tai": tai, "xiu": round(100 - tai, 1), "so_phien": len(seq)},
            "phan_tich": pt["chuyen_gia"],
            "trang_thai": "ĐÃ PHÂN TÍCH",
            "cap_nhat": bay_gio()}
        luu()

def chay_nen():
    while True:
        for ban in URLS:
            try:
                cap_nhat(ban)
            except Exception as e:
                DATA[ban]["loi"] = "lỗi: %s" % type(e).__name__
        time.sleep(4)

app = Flask(__name__)
IS_PROD = bool(os.getenv("RENDER"))
ADMIN_PATH = "/" + (os.getenv("ADMIN_PATH", "admin").strip("/") or "admin")     # đổi đường dẫn admin bằng biến ADMIN_PATH
ADMIN_HASH = os.getenv("ADMIN_PASSWORD_HASH", "")                                # hash werkzeug, an toàn hơn mật khẩu thường
API_KEY    = os.getenv("API_KEY", "")                                            # đặt để bắt buộc key khi gọi /tx/<bàn>
app.secret_key = os.getenv("SECRET_KEY") or secrets.token_hex(32)
app.wsgi_app = ProxyFix(app.wsgi_app, x_for=1, x_proto=1, x_host=1)               # lấy IP thật sau proxy Render
app.config.update(SESSION_COOKIE_NAME="__Host-sid" if IS_PROD else "sid", SESSION_COOKIE_HTTPONLY=True,
                  SESSION_COOKIE_SAMESITE="Strict", SESSION_COOKIE_SECURE=IS_PROD,
                  PERMANENT_SESSION_LIFETIME=timedelta(minutes=30), MAX_CONTENT_LENGTH=16 * 1024)
if not (ADMIN_PASSWORD or ADMIN_HASH): print("⚠ Chưa đặt ADMIN_PASSWORD hoặc ADMIN_PASSWORD_HASH → không đăng nhập admin được")
elif ADMIN_PASSWORD and not ADMIN_HASH and len(ADMIN_PASSWORD) < 12: print("⚠ ADMIN_PASSWORD nên dài ≥ 12 ký tự")
if not os.getenv("SECRET_KEY"): print("⚠ Chưa đặt SECRET_KEY → mỗi lần restart sẽ đăng xuất admin")

FAIL = {}                      # ip -> [số lần sai, khoá đến]
NHAT_KY = deque(maxlen=40)     # nhật ký đăng nhập gần nhất (RAM)
DEM_API = {}                   # ip -> deque thời điểm gọi API
UA_HASH = lambda: hashlib.sha256((request.headers.get("User-Agent") or "").encode()).hexdigest()[:16]

def ghi_log(loai, ip_):
    NHAT_KY.appendleft({"t": bay_gio(), "ip": ip_, "loai": loai})

def khoa_con(ip_):
    f = FAIL.get(ip_)
    return int(f[1] - time.time()) if f and f[1] > time.time() else 0

def sai_mk(ip_):
    f = FAIL.setdefault(ip_, [0, 0.0]); f[0] += 1
    if f[0] >= 5: f[1] = time.time() + min(3600, 60 * 2 ** (f[0] - 5))      # khoá luỹ thừa: 1,2,4… phút, tối đa 1 giờ
    if len(FAIL) > 2000:
        for k in [k for k, v in FAIL.items() if v[1] < time.time() and v[0] < 5][:1000]: FAIL.pop(k, None)
    time.sleep(0.8)                                                           # làm chậm dò mật khẩu

def kiem_tra_mk(mk):
    if ADMIN_HASH:
        try: return check_password_hash(ADMIN_HASH, mk)
        except Exception: return False
    if not ADMIN_PASSWORD: return False
    return hmac.compare_digest(hashlib.sha256(mk.encode()).digest(), hashlib.sha256(ADMIN_PASSWORD.encode()).digest())

def dang_nhap():
    if not session.get("ok"): return False
    if session.get("ua") != UA_HASH(): session.clear(); return False          # cookie bị lấy sang thiết bị khác
    session.permanent = True                                                   # trượt 30 phút không thao tác thì hết phiên
    return True

def cung_nguon():
    o = request.headers.get("Origin") or request.headers.get("Referer") or ""
    return (not o) or o.split("//")[-1].split("/")[0] == request.host

@app.before_request
def _truoc():
    g.nonce = secrets.token_urlsafe(16)

@app.context_processor
def _ctx():
    return {"nonce": g.get("nonce", ""), "ap": ADMIN_PATH}

@app.after_request
def _header(r):
    r.headers["X-Content-Type-Options"] = "nosniff"
    r.headers["X-Frame-Options"] = "DENY"
    r.headers["Referrer-Policy"] = "no-referrer"
    r.headers["Permissions-Policy"] = "geolocation=(), camera=(), microphone=(), payment=()"
    r.headers["Cross-Origin-Opener-Policy"] = "same-origin"
    if IS_PROD: r.headers["Strict-Transport-Security"] = "max-age=31536000; includeSubDomains"
    n = g.get("nonce", "")
    r.headers["Content-Security-Policy"] = ("default-src 'none'; style-src 'nonce-%s'; script-src 'nonce-%s'; "
        "img-src 'self' data:; base-uri 'none'; form-action 'self'; frame-ancestors 'none'" % (n, n))
    if request.path.startswith(ADMIN_PATH): r.headers["Cache-Control"] = "no-store"
    return r

@app.errorhandler(404)
@app.errorhandler(405)
@app.errorhandler(413)
def _loi_chung(e): return Response("Không tìm thấy", 404, content_type="text/plain; charset=utf-8")

@app.errorhandler(500)
def _loi500(e): return Response("Lỗi máy chủ", 500, content_type="text/plain; charset=utf-8")

def tra_json(obj, ma=200):
    return Response(json.dumps(obj, ensure_ascii=False, indent=2), ma, content_type="application/json; charset=utf-8",
                    headers={"Access-Control-Allow-Origin": "*", "Cache-Control": "no-store"})

@app.get("/tx/<ban>")
def api(ban):
    ip_ = request.remote_addr or "?"; now_ = time.time()
    q = DEM_API.setdefault(ip_, deque())
    while q and now_ - q[0] > 60: q.popleft()
    if len(q) >= 240: return tra_json({"loi": "gọi quá nhanh"}, 429)
    q.append(now_)
    if len(DEM_API) > 5000: DEM_API.clear()
    if API_KEY and not hmac.compare_digest((request.headers.get("X-API-Key") or request.args.get("key", "")).encode(), API_KEY.encode()):
        return tra_json({"loi": "thiếu hoặc sai key"}, 401)
    ban = {"hũ": "hu"}.get(ban, ban)
    if ban not in DATA: return tra_json({"loi": "bàn không tồn tại"}, 404)
    d = DATA[ban]
    if not d["bat"]: return tra_json({"loi": "API đang tắt"}, 503)
    if d["loi"] or not d["moi"]: return tra_json({"loi": d["loi"] or "đang tải"}, 503)
    m = d["moi"]                                   # chỉ trả kết quả, không lộ chi tiết thuật toán
    return tra_json({"ban": m["ban"], "phien_truoc": m["phien_truoc"], "ket_qua": m["ket_qua"],
                     "phien_tiep_theo": m["phien_tiep_theo"], "du_doan": m["du_doan"],
                     "do_tin_cay": m["do_tin_cay"], "cap_nhat": m["cap_nhat"]})

@app.get("/health")
def health():
    return "ok"

CSS = """<!doctype html><meta charset=utf-8><meta name=viewport content="width=device-width,initial-scale=1">
<title>Quản trị Tài Xỉu</title><style nonce="{{nonce}}">
:root{--bg:#e9f0ed;--card:#fff;--tx:#10262a;--mu:#587075;--tai:#c4383f;--xiu:#1f6fb2;--ac:#0f6b5c;--ln:#0f6b5c26}
@media(prefers-color-scheme:dark){:root{--bg:#09181b;--card:#112528;--tx:#e9f1ee;--mu:#93aaad;--tai:#ff7a7f;--xiu:#6cb8f5;--ac:#3cc2a5;--ln:#3cc2a533}}
*{box-sizing:border-box}body{margin:auto;max-width:960px;padding:14px;background:var(--bg);color:var(--tx);font:15px/1.5 system-ui,sans-serif}
header{display:flex;flex-wrap:wrap;gap:8px;align-items:center;border-bottom:3px solid var(--ac);padding-bottom:10px}
header h1{font-size:20px;margin:0 auto 0 0}a{color:var(--ac)}
.g{display:grid;grid-template-columns:repeat(auto-fit,minmax(290px,1fr));gap:14px;margin-top:14px}
section{background:var(--card);border:1px solid var(--ln);border-radius:18px;padding:16px;min-width:0}h2{margin:0}
button,input,.btn{font:inherit;padding:8px 14px;border-radius:10px;border:1px solid var(--ac);background:transparent;color:var(--tx);text-decoration:none}
button{cursor:pointer}form{display:inline}
.call{font-size:44px;font-weight:800;text-align:center;border:2px dashed var(--ln);border-radius:14px;margin:10px 0;padding:8px}
.beads{display:grid;grid-template-columns:repeat(10,1fr);gap:5px;margin:12px 0}
.b{aspect-ratio:1;border-radius:50%;display:grid;place-items:center;color:#fff;font-weight:700;font-size:12px;background:var(--tai)}
.b.XIU{background:var(--xiu)}.t.TAI{color:var(--tai)}.t.XIU{color:var(--xiu)}.t{font-weight:800}
.w{overflow:auto;max-height:70vh}table{width:100%;border-collapse:collapse;white-space:nowrap}td,th{padding:7px;text-align:left;border-bottom:1px solid var(--ln)}
.mu{color:var(--mu)}</style>"""

NAV = """<header><h1>Tài Xỉu · quản trị</h1><a class=btn href={{ap}}>Tổng quan</a><a class=btn href={{ap}}/lich-su>Lịch sử</a>
<form method=post action={{ap}}/act><input type=hidden name=csrf value="{{csrf}}"><button name=viec value=lay>Lấy dữ liệu</button> <button name=viec value=thoat>Thoát</button></form></header>"""

LOGIN = CSS + """<section><h1>Đăng nhập quản trị</h1><p class=mu>{{loi}}</p>
<form method=post><input type=hidden name=csrf value="{{csrf}}"><input type=password name=mk placeholder="Mật khẩu" required autofocus autocomplete=current-password> <button>Đăng nhập</button></form></section>"""

ADMIN = CSS + NAV + """<div class=g>{% for ban,d in data.items() %}{% set ls=d.lich_su %}<section><h2>{{ten[ban]}}</h2>
{% if d.loi %}<p class="t TAI">{{d.loi}}</p>{% endif %}
{% if d.moi %}<div class="call t {{d.moi.du_doan}}">{{d.moi.du_doan}}</div><p>Dự đoán phiên #{{d.moi.phien_tiep_theo}} · xác suất Tài <b>{{d.moi.p_tai}}%</b> · tin cậy <b>{{d.moi.do_tin_cay}}%</b><br>Phiên trước #{{d.moi.phien_truoc}}: {{d.moi.ket_qua}}<br>
<span class=mu>Backtest thật {{d.moi.backtest.ty_le if d.moi.backtest.ty_le is not none else '—'}}% ({{d.moi.backtest.dung}}/{{d.moi.backtest.tong}}) · kho {{d.moi.ti_le.so_phien}} phiên: Tài {{d.moi.ti_le.tai}}%, Xỉu {{d.moi.ti_le.xiu}}%<br>Cập nhật {{d.moi.cap_nhat}}</span></p>
{% endif %}
<div class=beads>{% for h in ls|reverse %}<div class="b {{h.ket_qua}}" title="#{{h.phien}} {{h.trang}}">{{h.ket_qua[0]}}</div>{% endfor %}</div>
<p><a href=/tx/{{ban}}>Xem JSON /tx/{{ban}}</a></p>
<form method=post action={{ap}}/act><input type=hidden name=csrf value="{{csrf}}"><input type=hidden name=ban value={{ban}}><button name=viec value=bat>{{'Tắt API' if d.bat else 'Bật API'}}</button></form></section>{% endfor %}</div>
<section><h2>Nhật ký đăng nhập</h2><p class=mu>{% for n in nhatky[:10] %}{{n.t}} · {{n.ip}} · {{n.loai}}<br>{% else %}Chưa có.{% endfor %}</p></section>
<script nonce="{{nonce}}">setTimeout(()=>location.reload(),15000)</script>"""

LICHSU = CSS + NAV + """<div class=g>{% for ban,d in data.items() %}{% set ls=d.lich_su %}<section><h2>{{ten[ban]}}</h2>
{% set w=ls|selectattr('trang','eq','WIN')|list|length %}{% set l=ls|selectattr('trang','eq','LOSE')|list|length %}
<p>Win {{w}} · Lose {{l}} · Thắng {{ ((100*w/(w+l))|round(1)|string + '%') if w+l else '—' }}</p>
<div class=w><table><tr><th>Phiên<th>Dự đoán<th>Kết quả<th>Xúc xắc<th></tr>{% for h in ls %}<tr><td>#{{h.phien}}<td>{{h.du_doan}}<td class="t {{h.ket_qua}}">{{h.ket_qua}}<td>{{h.xuc_xac|join('-')}}<td>{{h.trang}}</tr>{% else %}<tr><td colspan=5 class=mu>Chưa có phiên nào được chấm.</tr>{% endfor %}</table></div>
<p><a href={{ap}}/csv/{{ban}}>Tải CSV</a></p>
<form method=post action={{ap}}/act data-xn="Xóa lịch sử bàn này?"><input type=hidden name=csrf value="{{csrf}}"><input type=hidden name=ban value={{ban}}><button name=viec value=xoa>Xóa lịch sử</button></form></section>{% endfor %}</div><script nonce="{{nonce}}">document.querySelectorAll("form[data-xn]").forEach(f=>f.addEventListener("submit",e=>{if(!confirm(f.dataset.xn))e.preventDefault()}))</script>"""

@app.get(ADMIN_PATH + "/lich-su")
def lich_su():
    if not dang_nhap(): return redirect(ADMIN_PATH)
    return render_template_string(LICHSU, data=DATA, ten=TEN, csrf=session["csrf"])

@app.get(ADMIN_PATH + "/csv/<ban>")
def xuat_csv(ban):
    if not dang_nhap() or ban not in DATA: abort(404)
    ok = lambda v: str(v).replace(",", " ").replace("\n", " ")
    dong = ["phien,du_doan,ket_qua,xuc_xac,trang"] + ["%s,%s,%s,%s,%s" % (h["phien"], ok(h["du_doan"]), ok(h["ket_qua"]), "-".join(map(str, h["xuc_xac"])), ok(h["trang"])) for h in DATA[ban]["lich_su"]]
    return Response("\n".join(dong), content_type="text/csv; charset=utf-8", headers={"Content-Disposition": "attachment; filename=%s.csv" % ban})

@app.route("/")
def goc():
    return Response("ok", content_type="text/plain")

@app.route(ADMIN_PATH, methods=["GET", "POST"])
def admin():
    ip_ = request.remote_addr or "?"
    loi = "" if (ADMIN_PASSWORD or ADMIN_HASH) else "Chưa đặt mật khẩu admin trên Render."
    if request.method == "POST":
        cho = khoa_con(ip_)
        if not cung_nguon() or not hmac.compare_digest(str(request.form.get("csrf", "")), str(session.get("lcsrf", "x"))):
            loi = "Phiên đăng nhập không hợp lệ, tải lại trang."
        elif cho:
            loi = "Thử sai quá nhiều, khoá thêm %d giây." % cho; ghi_log("bị khoá", ip_)
        elif kiem_tra_mk(request.form.get("mk", "")):
            FAIL.pop(ip_, None); session.clear()
            session["ok"] = True; session["csrf"] = secrets.token_hex(16); session["ua"] = UA_HASH(); session.permanent = True
            ghi_log("đăng nhập OK", ip_)
            return redirect(ADMIN_PATH)
        else:
            sai_mk(ip_); ghi_log("sai mật khẩu", ip_); loi = "Sai mật khẩu."
    if not dang_nhap():
        session["lcsrf"] = session.get("lcsrf") or secrets.token_hex(16)
        return render_template_string(LOGIN, loi=loi, csrf=session["lcsrf"])
    return render_template_string(ADMIN, data=DATA, ten=TEN, csrf=session["csrf"], nhatky=list(NHAT_KY))

@app.post(ADMIN_PATH + "/act")
def act():
    if not dang_nhap() or not cung_nguon() or not hmac.compare_digest(str(request.form.get("csrf", "")), str(session.get("csrf", "x"))): abort(403)
    viec, ban = request.form.get("viec"), request.form.get("ban")
    if viec == "thoat":
        ghi_log("đăng xuất", request.remote_addr or "?"); session.clear()
    elif viec == "lay":
        for b in URLS: cap_nhat(b)
    elif ban in DATA:
        with LOCK:
            if viec == "bat": DATA[ban]["bat"] = not DATA[ban]["bat"]
            if viec == "xoa": DATA[ban]["lich_su"] = []
            luu()
    return redirect(ADMIN_PATH)

threading.Thread(target=chay_nen, daemon=True).start()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.getenv("PORT", 5000)))

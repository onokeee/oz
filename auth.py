# -*- coding: utf-8 -*-
"""LDAP認証クライアント(現在はダミー実装)。

★将来の差し替えポイント★
本番では、ここの authenticate() 内の「社内LDAP-API」ブロックを実リクエストに置き換える。
呼び出し側(app.py)は authenticate() の戻り値の形だけに依存しているので、
この関数の中身を差し替えるだけで本番認証に移行できる。

業務管理アプリ(gyoumu_kanri)の ldap_client.py と同じ形にしてある。違いは次の 2 点だけ:
  - 実リクエストのブロックを _ldap_api_authenticate() として先に書いてあり、環境変数 LDAP_API_URL を設定すると
    そちらが使われる(未設定のあいだはダミーユーザー)。API の仕様が違うときは _ldap_api_authenticate() と _map_role() を直す
  - 後半に OZ 固有の部品(セッション Cookie の署名・アカウントキー・管理者判定・管理者パスワードの保存)がある。
    差し替えるのは前半(authenticate() まわり)だけでよい

戻り値の仕様:
  認証成功 -> dict(username, display_name, role, source)
  認証失敗 -> None
  認証サーバーにつながらない -> AuthServiceError(ログイン画面に出す文言)

環境変数:
  LDAP_API_URL       社内LDAP-API のエンドポイント(本番で設定。空ならダミー認証)
  ADMIN_PASSWORD     固定ローカル管理者(admin)の初期パスワード(省略時 adminpass。管理者画面で変更すると data/admin.json のハッシュが優先)
  OZ_SECRET_KEY      セッション Cookie の署名鍵(未設定なら data/secret.key に生成して使い回す。本番では必ず設定する)
  OZ_SESSION_HOURS   セッションの有効時間(既定 12)
  OZ_ADMIN_IDS       管理者画面に入れる社員ID(カンマ区切り。未設定でダミー認証のときは全員が管理者)
  OZ_ID_PATTERN      社員IDとして受け付ける正規表現(既定 ^[A-Za-z0-9_.@-]{1,64}$)
  OZ_ACCOUNT_SALT    社員IDからアカウントキー(ハッシュ)を作るときのソルト
  OZ_DATA            管理者パスワード・署名鍵などを置くフォルダ(既定 ./data)

匿名性について: 社員IDは本人確認とアカウントの紐付け(ハッシュ化)にだけ使い、ほかの参加者に送る情報
(名簿・チャット・いいね・コメント)には一切含めない。会場での表示名は本人が付けた別名。
authenticate() が返す氏名(display_name)と役割(role)は管理者画面の参加者一覧でだけ使う。
"""
import hashlib
import hmac
import json
import os
import re
import secrets
import threading
import time
from pathlib import Path
from typing import Dict, List, Optional

from itsdangerous import BadSignature, SignatureExpired, URLSafeTimedSerializer

# 役割(gyoumu_kanri では app.models.user の定数。OZ にはユーザーの表が無いのでここで定義する)
ROLE_MANAGER = "manager"  # マネージャー
ROLE_MEMBER = "member"    # メンバー:一般利用

# 社内LDAP-API のエンドポイント。本番で設定する(空のあいだは下のダミーユーザーで認証する)
LDAP_API_URL = os.environ.get("LDAP_API_URL", "").strip()
LDAP_API_TIMEOUT = 5   # 秒(応答が無いときにログイン処理が止まり続けないように)

ADMIN_USER = "admin"
DEFAULT_ADMIN_PASSWORD = "adminpass"
DUMMY_PASSWORD = "password"

# -----------------------------------------------------------------------------
# 固定ローカルアカウント(社内情報連携=LDAPとは独立に常に有効)
# 本番でLDAPに差し替えても残す。初期設定・緊急時用の管理者。
# パスワードは環境変数 ADMIN_PASSWORD で上書き可(本番では必ず設定・変更する)。
# OZ では管理者画面「管理者アカウント」からも変更でき、変更後は data/admin.json のハッシュが優先される(下の LocalAdmin)。
# -----------------------------------------------------------------------------
_LOCAL_ACCOUNTS = {
    ADMIN_USER: {
        "password": os.environ.get("ADMIN_PASSWORD") or os.environ.get("OZ_ADMIN_PASSWORD") or DEFAULT_ADMIN_PASSWORD,
        "display_name": "事務局",
        "role": ROLE_MANAGER,
    },
}

# -----------------------------------------------------------------------------
# ダミーユーザー(本番LDAP導入までの動作確認用)
# パスワードはすべて "password"。本番(LDAP_API_URL を設定)では使われない。
# 展示会は大人数で動作確認するので、ここに無い社員IDも形式が正しければ "password" で入れる(authenticate() を参照)。
# -----------------------------------------------------------------------------
_DUMMY_USERS = {
    "kacho": {
        "password": DUMMY_PASSWORD,
        "display_name": "マネージャー 大輔",
        "role": ROLE_MANAGER,
    },
    "leader": {
        "password": DUMMY_PASSWORD,
        "display_name": "班長 花子",
        "role": ROLE_MEMBER,
    },
    "yamada": {
        "password": DUMMY_PASSWORD,
        "display_name": "山田 一郎",
        "role": ROLE_MEMBER,
    },
    "suzuki": {
        "password": DUMMY_PASSWORD,
        "display_name": "鈴木 二郎",
        "role": ROLE_MEMBER,
    },
    "tanaka": {
        "password": DUMMY_PASSWORD,
        "display_name": "田中 三郎",
        "role": ROLE_MEMBER,
    },
}


class AuthServiceError(Exception):
    """認証サーバー(社内LDAP-API)につながらない・応答がおかしい。メッセージはそのままログイン画面に出す。"""


def authenticate(username, password):
    """ユーザー名とパスワードを検証する。

    ①固定ローカルアカウント(社内情報連携とは独立) → ②社内LDAP-API(LDAP_API_URL が空のあいだはダミー) の順。
    戻り値には source("local"=固定ローカル / "ldap"=社内LDAP)を含める。
    ログイン側(app.py)は source が "local" のとき会場の管理者として扱い、"ldap" のとき参加者として
    氏名(display_name)と役割(role)を管理者画面用に控える。
    本番では LDAP_API_URL を設定する(②が下の _ldap_api_authenticate() の実リクエストになる。①はそのまま残る):

        resp = requests.post(LDAP_API_URL, json={"id": username, "password": password})
        if resp.status_code == 200:
            data = resp.json()
            return {
                "username": username,
                "display_name": data["name"],
                "role": _map_role(data),   # LDAPの属性から役割を決定
                "source": "ldap",
            }
        return None
    """
    username = (username or "").strip()
    password = password or ""

    # ① 固定ローカルアカウント(LDAP差し替え後も常に有効)。管理者画面で変えたパスワードがあればそちらで確認する
    local = _LOCAL_ACCOUNTS.get(username)
    if local and local_admin.verify(password):
        return {
            "username": username,
            "display_name": local["display_name"],
            "role": local["role"],
            "source": "local",
        }

    # ② 社内LDAP-API。本番(LDAP_API_URL あり)は実リクエスト、未設定のあいだはダミー
    if LDAP_API_URL:
        return _ldap_api_authenticate(username, password)
    info = _DUMMY_USERS.get(username)
    if info is None and valid_id(username):
        # ダミーに無い社員IDも "password" で入れる(大人数での動作確認用。本番では使われない)。
        # 氏名は社員IDを伏せた形にして、管理者画面の一覧にも社員IDそのものが出ないようにする
        info = {"password": DUMMY_PASSWORD, "display_name": f"テスト {mask_id(username)}", "role": ROLE_MEMBER}
    if info and password == info["password"]:
        return {
            "username": username,
            "display_name": info["display_name"],
            "role": info["role"],
            "source": "ldap",
        }
    return None


def _ldap_api_authenticate(username, password):
    """社内LDAP-API に問い合わせる(本番)。POST {"id": 社員ID, "password": パスワード} → 200 なら成功、応答 JSON の name が氏名。
    API の仕様(送るキー名・成功の判定・氏名のキー)が違うときは、この関数の中だけを直す。"""
    import requests   # 本番でだけ使う(pip install requests)

    try:
        resp = requests.post(LDAP_API_URL, json={"id": username, "password": password}, timeout=LDAP_API_TIMEOUT)
    except requests.RequestException as exc:
        raise AuthServiceError("認証サーバーに接続できません。管理者に連絡してください。") from exc
    if resp.status_code == 200:
        try:
            data = resp.json()
        except ValueError:
            data = {}
        if not isinstance(data, dict):
            data = {}
        return {
            "username": username,
            "display_name": str(data.get("name") or username),
            "role": _map_role(data),   # LDAPの属性から役割を決定
            "source": "ldap",
        }
    if resp.status_code in (401, 403, 404):
        return None   # ID またはパスワードが違う
    raise AuthServiceError(f"認証サーバーがエラーを返しました(HTTP {resp.status_code})。管理者に連絡してください。")


def _map_role(data):
    """LDAP-API の応答から役割を決める。本番の属性名(例: data["role"]、役職、所属グループ)に合わせて直す。"""
    role = str(data.get("role") or "").strip().lower()
    if role in (ROLE_MANAGER, "admin", "管理者", "マネージャー", "manager"):
        return ROLE_MANAGER
    return ROLE_MEMBER


def mode():
    """いまの認証のしかた(管理者画面・入口の表示用): "ldap"=社内LDAP-API / "dummy"=ダミー"""
    return "ldap" if LDAP_API_URL else "dummy"


# =============================================================================
# ここから下は OZ 固有の部品(差し替え不要)
#   セッション Cookie の署名 / アカウントキー(社員IDのハッシュ) / 管理者判定 / 管理者パスワードの保存 / ログイン失敗の抑制
# =============================================================================
COOKIE_NAME = "oz_session"
DATA_DIR = Path(os.environ.get("OZ_DATA", str(Path(__file__).resolve().parent / "data")))   # auth.py は app.py と同じフォルダ(data/ の親)にある
SESSION_SECONDS = int(float(os.environ.get("OZ_SESSION_HOURS", "12")) * 3600)
ID_PATTERN = re.compile(os.environ.get("OZ_ID_PATTERN", r"^[A-Za-z0-9_.@-]{1,64}$"))
_ACCOUNT_SALT = os.environ.get("OZ_ACCOUNT_SALT", "oz-account")


def valid_id(eid: str) -> bool:
    return bool(eid) and bool(ID_PATTERN.match(eid))


def _load_secret() -> str:
    """セッション Cookie の署名鍵。環境変数 OZ_SECRET_KEY が無ければ data/secret.key に作って使い回す(再起動してもログインが切れない)"""
    env = os.environ.get("OZ_SECRET_KEY")
    if env:
        return env
    path = DATA_DIR / "secret.key"
    try:
        key = path.read_text(encoding="utf-8").strip()
        if len(key) >= 32:
            return key
    except OSError:
        pass
    key = secrets.token_hex(32)
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        path.write_text(key, encoding="utf-8")
        try:
            os.chmod(path, 0o600)
        except OSError:
            pass
        print(f"[oz.auth] OZ_SECRET_KEY が未設定のため署名鍵を {path} に生成しました(本番では環境変数で設定してください)")
    except OSError:
        print("[oz.auth] OZ_SECRET_KEY が未設定で鍵ファイルも書けないため、一時的な署名鍵を使います(再起動で全員ログアウト)")
    return key


_SECRET = _load_secret()
_serializer = URLSafeTimedSerializer(_SECRET, salt="oz-session")


# ----------------------------------------------------------------- セッション
def make_session(employee_id: str) -> str:
    return _serializer.dumps({"eid": employee_id})


def read_session(token: Optional[str]) -> Optional[str]:
    if not token:
        return None
    try:
        data = _serializer.loads(token, max_age=SESSION_SECONDS)
    except (BadSignature, SignatureExpired, ValueError, TypeError):
        return None
    eid = data.get("eid") if isinstance(data, dict) else None
    return eid if isinstance(eid, str) and valid_id(eid) else None


# ----------------------------------------------------------------- アカウントキー・表示
def account_key(employee_id: str) -> str:
    """社員IDから OZ 内部のアカウントキーを作る(他の利用者には見えない)。"""
    return "e-" + hashlib.sha256(f"{_ACCOUNT_SALT}:{employee_id}".encode("utf-8")).hexdigest()[:20]


def mask_id(employee_id: str) -> str:
    if employee_id == ADMIN_USER:
        return "管理者"
    if len(employee_id) <= 2:
        return "*" * len(employee_id)
    return "*" * (len(employee_id) - 2) + employee_id[-2:]


# ----------------------------------------------------------------- 管理者判定
def admin_ids() -> List[str]:
    return [x.strip() for x in os.environ.get("OZ_ADMIN_IDS", "").split(",") if x.strip()]


def is_admin(employee_id: Optional[str]) -> bool:
    """管理者画面に入れるか。固定ローカル管理者は常に可、OZ_ADMIN_IDS にあれば可。
    OZ_ADMIN_IDS が未設定のときは、ダミー認証(開発中)なら全員、本番(LDAP_API_URL あり)なら誰も入れない。"""
    if not employee_id:
        return False
    if employee_id == ADMIN_USER:
        return True
    admins = admin_ids()
    if admins:
        return employee_id in admins
    return not LDAP_API_URL


# ----------------------------------------------------------------- 会場の管理者のパスワード
class LocalAdmin:
    """固定ローカル管理者(admin)のパスワードの保存。

    管理者画面で変更すると data/admin.json に PBKDF2 ハッシュで保存し、以後はそちらで確認する。
    ファイルが無ければ _LOCAL_ACCOUNTS の password(環境変数 ADMIN_PASSWORD、未設定なら adminpass)。
    """
    ITERATIONS = 120_000

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.lock = threading.Lock()
        self.record: Optional[dict] = None
        self._load()

    def _load(self) -> None:
        try:
            d = json.loads(self.path.read_text(encoding="utf-8"))
            self.record = d if isinstance(d, dict) and d.get("hash") and d.get("salt") else None
        except Exception:
            self.record = None

    @property
    def user(self) -> str:
        return ADMIN_USER

    @staticmethod
    def _hash(password: str, salt: str, iterations: int) -> str:
        return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), iterations).hex()

    def verify(self, password: str) -> bool:
        if not password:
            return False
        with self.lock:
            rec = self.record
        if rec:
            return hmac.compare_digest(self._hash(password, rec["salt"], int(rec.get("iterations", self.ITERATIONS))), rec["hash"])
        return hmac.compare_digest(password, _LOCAL_ACCOUNTS[ADMIN_USER]["password"])

    def set_password(self, new: str) -> None:
        new = str(new or "")
        if len(new) < 8:
            raise ValueError("パスワードは 8 文字以上にしてください。")
        salt = secrets.token_hex(16)
        rec = {"salt": salt, "iterations": self.ITERATIONS, "hash": self._hash(new, salt, self.ITERATIONS), "changed_at": time.time()}
        with self.lock:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps(rec), encoding="utf-8")
            os.replace(tmp, self.path)
            self.record = rec

    def is_default(self) -> bool:
        return self.record is None and _LOCAL_ACCOUNTS[ADMIN_USER]["password"] == DEFAULT_ADMIN_PASSWORD

    def info(self) -> dict:
        return {"user": ADMIN_USER, "default_password": self.is_default(), "changed_at": (self.record or {}).get("changed_at"),
                "file": str(self.path)}


local_admin = LocalAdmin(DATA_DIR / "admin.json")


# ----------------------------------------------------------------- ログイン失敗の抑制
class Throttle:
    """ログイン失敗の連続を抑える(キーごとに window 秒間 limit 回まで)。"""

    def __init__(self, limit: int = 5, window: float = 60.0) -> None:
        self.limit = limit
        self.window = window
        self.fails: Dict[str, List[float]] = {}
        self.lock = threading.Lock()

    def allow(self, key: str) -> bool:
        now = time.time()
        with self.lock:
            lst = [t for t in self.fails.get(key, []) if now - t < self.window]
            self.fails[key] = lst
            return len(lst) < self.limit

    def fail(self, key: str) -> None:
        with self.lock:
            self.fails.setdefault(key, []).append(time.time())

    def reset(self, key: str) -> None:
        with self.lock:
            self.fails.pop(key, None)


throttle = Throttle()

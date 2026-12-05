# -*- coding: utf-8 -*-
"""
認証（社員IDログイン）
=====================
本番環境に合わせて書き換えるのは **このファイルだけ** で済むようにしてある。

使う認証方式は環境変数 ``OZ_AUTH`` で選ぶ::

    none    開発用。形式が正しい社員IDなら誰でも入れる（パスワード不要）      ← 既定
    http    社内の LDAP API（HTTP/JSON）に社員IDとパスワードを渡して認証する
    ldap    ldap3 で LDAP サーバーに直接バインドする（pip install ldap3）
    list    OZ_AUTH_USERS="1001:pass1,1002:pass2" の固定リスト（テスト用）
    custom  下の CustomBackend.authenticate() を自分で実装する

http モードの設定（環境変数）::

    OZ_AUTH_URL            認証 API の URL（必須）  例: http://ldap-api.corp.local/api/auth
    OZ_AUTH_METHOD         POST（既定）/ GET
    OZ_AUTH_ID_FIELD       送信する社員IDのフィールド名（既定 employee_id）
    OZ_AUTH_PW_FIELD       送信するパスワードのフィールド名（既定 password）
    OZ_AUTH_EXTRA          固定で一緒に送る JSON（例 {"app":"oz"}）
    OZ_AUTH_HEADERS        追加ヘッダの JSON（例 {"X-Api-Key":"..."}）
    OZ_AUTH_SUCCESS_KEY    応答 JSON のこのキーが真なら成功（既定 ok。空文字なら HTTP 2xx を成功とみなす）
    OZ_AUTH_RESULT_ID_KEY  応答 JSON から正規化済み社員IDを取るキー（任意）
    OZ_AUTH_TIMEOUT        秒（既定 5）
    OZ_AUTH_VERIFY_SSL     1（既定）/ 0

共通の設定::

    OZ_SECRET_KEY      セッション Cookie の署名鍵。未設定なら data/secret.key に生成して使い回す（本番では必ず環境変数で）
    OZ_SESSION_HOURS   セッションの有効時間（既定 12）
    OZ_ADMIN_IDS       管理者権限を与える社員IDをカンマ区切りで（管理者画面・襲来シミュレーション）
    OZ_ID_PATTERN      社員IDとして受け付ける正規表現（既定 ^[A-Za-z0-9_.@-]{1,64}$）
    OZ_ACCOUNT_SALT    社員IDからアカウントキー（ハッシュ）を作るときのソルト

会場の管理者アカウント（LDAP とは別のローカルアカウント）::

    OZ_ADMIN_USER      管理者のログインID（既定 admin）。この ID はどの認証方式でもローカルのパスワードで認証する
    OZ_ADMIN_PASSWORD  初期パスワード（既定 adminpass）。管理者画面で変更すると data/admin.json にハッシュで保存され、以後はそちらが使われる
    OZ_DATA            設定・管理者パスワードなどを置くフォルダ（既定 ./data）

匿名性について：社員IDは本人確認とアカウントの紐付け（ハッシュ化）にだけ使い、
ほかの参加者に送る情報（名簿・チャット・いいね・コメント）には一切含めない。
OZ の中での表示名は本人が付けた別名。
"""
from __future__ import annotations

import hashlib
import hmac
import importlib.util
import json
import os
import re
import secrets
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional

from itsdangerous import BadSignature, SignatureExpired, URLSafeTimedSerializer

COOKIE_NAME = "oz_session"
ADMIN_USER = os.environ.get("OZ_ADMIN_USER", "admin").strip() or "admin"
DEFAULT_ADMIN_PASSWORD = "adminpass"
DATA_DIR = Path(os.environ.get("OZ_DATA", str(Path(__file__).resolve().parent / "data")))   # auth.py は app.py と同じフォルダ（data/ の親）にある
SESSION_SECONDS = int(float(os.environ.get("OZ_SESSION_HOURS", "12")) * 3600)
ID_PATTERN = re.compile(os.environ.get("OZ_ID_PATTERN", r"^[A-Za-z0-9_.@-]{1,64}$"))
_ACCOUNT_SALT = os.environ.get("OZ_ACCOUNT_SALT", "oz-account")
def _load_secret() -> str:
    """セッション Cookie の署名鍵。環境変数 OZ_SECRET_KEY が無ければ data/secret.key に作って使い回す（再起動してもログインが切れない）"""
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
        print(f"[oz.auth] OZ_SECRET_KEY が未設定のため署名鍵を {path} に生成しました（本番では環境変数で設定してください）")
    except OSError:
        print("[oz.auth] OZ_SECRET_KEY が未設定で鍵ファイルも書けないため、一時的な署名鍵を使います（再起動で全員ログアウト）")
    return key


_SECRET = _load_secret()
_serializer = URLSafeTimedSerializer(_SECRET, salt="oz-session")


@dataclass
class AuthResult:
    ok: bool
    employee_id: str = ""
    message: str = ""
    attributes: Dict[str, object] = field(default_factory=dict)  # バックエンドが返した付加情報（表示には使わない）


def valid_id(eid: str) -> bool:
    return bool(eid) and bool(ID_PATTERN.match(eid))


# ----------------------------------------------------------------- バックエンド
class AuthBackend:
    name = "base"
    password_required = True

    def authenticate(self, employee_id: str, password: str) -> AuthResult:  # pragma: no cover - interface
        raise NotImplementedError


class NoneBackend(AuthBackend):
    """開発用：社員IDを入れれば誰でも入れる。"""
    name = "none"
    password_required = False

    def authenticate(self, employee_id: str, password: str) -> AuthResult:
        return AuthResult(True, employee_id)


class ListBackend(AuthBackend):
    """テスト用：OZ_AUTH_USERS="1001:pass1,1002:pass2" """
    name = "list"

    def __init__(self, spec: str) -> None:
        self.users: Dict[str, str] = {}
        for item in spec.split(","):
            if ":" in item:
                k, v = item.split(":", 1)
                self.users[k.strip()] = v.strip()

    def authenticate(self, employee_id: str, password: str) -> AuthResult:
        pw = self.users.get(employee_id)
        if pw is not None and hmac.compare_digest(pw, password):
            return AuthResult(True, employee_id)
        return AuthResult(False, message="社員IDまたはパスワードが正しくありません")


class HttpBackend(AuthBackend):
    """社内 LDAP API（HTTP/JSON）に問い合わせる。"""
    name = "http"

    def __init__(self) -> None:
        self.url = os.environ.get("OZ_AUTH_URL", "")
        if not self.url:
            raise RuntimeError("OZ_AUTH=http には OZ_AUTH_URL が必要です")
        self.method = os.environ.get("OZ_AUTH_METHOD", "POST").upper()
        self.id_field = os.environ.get("OZ_AUTH_ID_FIELD", "employee_id")
        self.pw_field = os.environ.get("OZ_AUTH_PW_FIELD", "password")
        self.success_key = os.environ.get("OZ_AUTH_SUCCESS_KEY", "ok")
        self.result_id_key = os.environ.get("OZ_AUTH_RESULT_ID_KEY", "")
        self.timeout = float(os.environ.get("OZ_AUTH_TIMEOUT", "5"))
        self.headers = json.loads(os.environ.get("OZ_AUTH_HEADERS", "{}") or "{}")
        self.extra = json.loads(os.environ.get("OZ_AUTH_EXTRA", "{}") or "{}")
        self.verify_ssl = os.environ.get("OZ_AUTH_VERIFY_SSL", "1").lower() not in ("0", "false", "no")

    def authenticate(self, employee_id: str, password: str) -> AuthResult:
        payload = {self.id_field: employee_id, self.pw_field: password}
        payload.update(self.extra)
        headers = {"Content-Type": "application/json", "Accept": "application/json"}
        headers.update(self.headers)
        if self.method == "GET":
            sep = "&" if "?" in self.url else "?"
            req = urllib.request.Request(self.url + sep + urllib.parse.urlencode(payload), headers=headers)
        else:
            req = urllib.request.Request(self.url, data=json.dumps(payload).encode("utf-8"), headers=headers, method=self.method)
        ctx = None if self.verify_ssl else ssl._create_unverified_context()
        try:
            with urllib.request.urlopen(req, timeout=self.timeout, context=ctx) as resp:
                raw = resp.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as exc:
            if exc.code in (401, 403):
                return AuthResult(False, message="社員IDまたはパスワードが正しくありません")
            return AuthResult(False, message=f"認証サーバーがエラーを返しました（HTTP {exc.code}）")
        except (urllib.error.URLError, OSError, ValueError):
            return AuthResult(False, message="認証サーバーに接続できません。管理者に連絡してください")
        try:
            body = json.loads(raw) if raw.strip() else {}
        except ValueError:
            body = {}
        if not isinstance(body, dict):
            body = {"result": body}
        if self.success_key and not body.get(self.success_key):
            msg = body.get("message") or body.get("error") or body.get("detail") or "社員IDまたはパスワードが正しくありません"
            return AuthResult(False, message=str(msg))
        eid = str(body.get(self.result_id_key) or employee_id) if self.result_id_key else employee_id
        return AuthResult(True, eid, attributes=body)


class LdapBackend(AuthBackend):
    """LDAP サーバーに直接バインドして認証（pip install ldap3）。
    OZ_LDAP_URL      例: ldaps://ldap.corp.local:636
    OZ_LDAP_USER_DN  例: uid={id},ou=people,dc=corp,dc=local   （Active Directory なら {id}@corp.local でも可）
    """
    name = "ldap"

    def __init__(self) -> None:
        self.url = os.environ.get("OZ_LDAP_URL", "")
        self.user_dn = os.environ.get("OZ_LDAP_USER_DN", "uid={id},ou=people,dc=example,dc=com")
        if not self.url:
            raise RuntimeError("OZ_AUTH=ldap には OZ_LDAP_URL が必要です")
        if importlib.util.find_spec("ldap3") is None:   # 未インストールなら起動時に分かるようにする
            raise RuntimeError("OZ_AUTH=ldap には pip install ldap3 が必要です")

    def authenticate(self, employee_id: str, password: str) -> AuthResult:
        import ldap3
        from ldap3.core.exceptions import LDAPBindError, LDAPException
        if not password:
            return AuthResult(False, message="パスワードを入力してください")
        try:
            server = ldap3.Server(self.url, get_info=ldap3.NONE, connect_timeout=5)
            conn = ldap3.Connection(server, user=self.user_dn.format(id=employee_id), password=password, auto_bind=True)
            conn.unbind()
            return AuthResult(True, employee_id)
        except LDAPBindError:
            return AuthResult(False, message="社員IDまたはパスワードが正しくありません")
        except LDAPException:
            return AuthResult(False, message="認証サーバーに接続できません。管理者に連絡してください")


class CustomBackend(AuthBackend):
    """本番用に自由に実装する場所。OZ_AUTH=custom で有効になる。

    例::

        def authenticate(self, employee_id, password):
            r = requests.post("https://ldap-api.corp.local/v1/login", json={"id": employee_id, "pw": password}, timeout=5)
            if r.status_code == 200 and r.json().get("result") == "success":
                return AuthResult(True, employee_id)
            return AuthResult(False, message="社員IDまたはパスワードが正しくありません")
    """
    name = "custom"

    def authenticate(self, employee_id: str, password: str) -> AuthResult:
        raise NotImplementedError("auth.py の CustomBackend.authenticate() を本番環境に合わせて実装してください")


def get_backend() -> AuthBackend:
    mode = os.environ.get("OZ_AUTH", "none").strip().lower()
    if mode == "http":
        backend: AuthBackend = HttpBackend()
    elif mode == "ldap":
        backend = LdapBackend()
    elif mode == "list":
        backend = ListBackend(os.environ.get("OZ_AUTH_USERS", ""))
    elif mode == "custom":
        backend = CustomBackend()
    else:
        backend = NoneBackend()
    print(f"[oz.auth] 認証モード: {backend.name}" + ("（開発用：誰でも入れます）" if backend.name == "none" else ""))
    return backend


# ----------------------------------------------------------------- セッション／アカウント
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


def account_key(employee_id: str) -> str:
    """社員IDから OZ 内部のアカウントキーを作る（他の利用者には見えない）。"""
    return "e-" + hashlib.sha256(f"{_ACCOUNT_SALT}:{employee_id}".encode("utf-8")).hexdigest()[:20]


def mask_id(employee_id: str) -> str:
    if employee_id == ADMIN_USER:
        return "管理者"
    if len(employee_id) <= 2:
        return "*" * len(employee_id)
    return "*" * (len(employee_id) - 2) + employee_id[-2:]


def admin_ids() -> List[str]:
    return [x.strip() for x in os.environ.get("OZ_ADMIN_IDS", "").split(",") if x.strip()]


def is_admin(employee_id: Optional[str], backend_name: str) -> bool:
    if not employee_id:
        return False
    if employee_id == ADMIN_USER:
        return True
    admins = admin_ids()
    if admins:
        return employee_id in admins
    return backend_name == "none"  # 開発モードで管理者が未設定なら全員管理者


# ----------------------------------------------------------------- 会場の管理者アカウント
class LocalAdmin:
    """会場の管理者（OZ_ADMIN_USER、既定 admin）。LDAP とは無関係に、ローカルのパスワードで認証する。

    パスワードは data/admin.json に PBKDF2 ハッシュで保存する。ファイルが無ければ
    OZ_ADMIN_PASSWORD（未設定なら既定の adminpass）が使われる。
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
        return hmac.compare_digest(password, os.environ.get("OZ_ADMIN_PASSWORD") or DEFAULT_ADMIN_PASSWORD)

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
        return self.record is None and not os.environ.get("OZ_ADMIN_PASSWORD")

    def info(self) -> dict:
        return {"user": ADMIN_USER, "default_password": self.is_default(), "changed_at": (self.record or {}).get("changed_at"),
                "file": str(self.path)}


local_admin = LocalAdmin(DATA_DIR / "admin.json")


class Throttle:
    """ログイン失敗の連続を抑える（キーごとに window 秒間 limit 回まで）。"""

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

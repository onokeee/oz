# -*- coding: utf-8 -*-
"""
OZ — 改善アイテム展示会のバーチャル会場（Flask サーバー本体）
================================================================
このファイル 1 本に、社員ID 連携（auth.py）以外のサーバーのすべてが入っている。大きく 5 つの部に分かれる：
  第 1 部  土台          小さな道具・固定コンテンツ・会場の形・会場の設定（data/settings.json）・SQLite（data/oz.sqlite3）
  第 2 部  会場の状態    WebSocket 配信ハブ・乗っ取り AI・ワールド（アバター／NPC／チャット／アカウント）・ワールドループ
  第 3 部  記録と展示    いいねシール・改善クイズ・改善相談・アンケート／ラウンジ／スタンプラリー・Kaizen・展示パネル（PanelStore）
  第 4 部  アプリ        共有コンテキスト（Context）・HTTP／WebSocket のルート（register_xxx）・組み立て
  第 5 部  起動          python app.py で直接起動するとき
各部の中は「■ 見出し」のコメントで節に分かれている。設定はファイル（data/）のまま、参加者が書き込んだデータは SQLite。

起動:  flask --app app run --port 8000      （LAN に公開するなら --host 0.0.0.0。app.py のあるフォルダなら --app app は省略できる）
       python app.py                        （OZ_HOST / OZ_PORT で変更。同じ LAN から入る URL も表示する）
認証:  auth.py（本番の LDAP API に合わせて差し替える単体ファイル）
"""
from __future__ import annotations

import copy
import csv
import hashlib
import io
import json
import math
import os
import queue
import random
import re
import shutil
import socket
import sqlite3
import threading
import time
import unicodedata
import uuid
from collections import deque
from contextlib import contextmanager
from pathlib import Path
from typing import Any, Callable, Deque, Dict, Iterable, Iterator, List, Optional, Sequence, Set, Tuple

from flask import Blueprint, Flask, jsonify, request, Response, send_file, send_from_directory
from flask_sock import Sock
from simple_websocket import ConnectionClosed

import auth   # 社員ID 連携（単体ファイル。本番の LDAP API に合わせて差し替える）


# ######################################################################################################################
# 第 1 部  土台
#   OZ の土台：小さな道具・固定コンテンツ・会場の形・会場の設定・SQLite
#   ==================================================================
#   あとの部が共通で使う定義をまとめた部。節の順：
#     1. 小さな道具            設定値の取り出し・ID 生成・丸め・別名の正規化・日時の書式
#     2. 固定コンテンツ        アバターの選択肢・交換所の品物・NPC のセリフ・初期クイズ・用語集・セキュリティクイズ
#     3. 会場の形              大きさ・入場ゲート・出現位置・ゾーンの配置
#     4. 会場の設定            管理者画面から変える値：既定値・検証・保存・変更通知（data/settings.json。設定はファイルのまま）
#     5. SQLite                参加者が書き込んだデータの保存先（data/oz.sqlite3）：表の定義・トランザクション・旧 JSON の取り込み
#   依存：なし（標準ライブラリだけ）。あとの部がここの定義を使う。
# ######################################################################################################################
# ==============================================================================================================
# ■ 小さな道具
#   小さな道具：設定値の取り出し、ID 生成、数値の丸め、別名の正規化、日時の書式（あとの部で共用）
# ==============================================================================================================
def cfg(settings, section: str, key: str, default):
    """管理者設定の値。settings が無い（テストなど）か取り出せないときは既定値"""
    try:
        v = settings.value(section, key) if settings is not None else None
    except Exception:
        v = None
    return default if v is None else v


def short_id(prefix: str = "u") -> str:
    return f"{prefix}-{uuid.uuid4().hex[:10]}"


def clamp(v: float, lo: float, hi: float) -> float:
    return lo if v < lo else hi if v > hi else v


def norm_alias(name: str) -> str:
    """別名の比較用：全角半角・大文字小文字・空白の違いは同じ名前とみなす"""
    return "".join(unicodedata.normalize("NFKC", str(name or "")).split()).casefold()


def fmt_ts(ts) -> str:
    """CSV や一覧に書く日時（ローカル時刻）。無ければ空文字"""
    return time.strftime("%Y-%m-%d %H:%M", time.localtime(ts)) if ts else ""


# ==============================================================================================================
# ■ 固定コンテンツ
#   固定コンテンツ
#   ==============
#   アバターの選択肢・交換所の品物・NPC の名前とセリフ・クイズの初期問題・用語集など、
#   ロジックを持たない「データだけ」をここに集める。文言を直したいときはこの節だけ見ればよい。
# ==============================================================================================================
# ----------------------------------------------------------------- アバター
SHAPES = ["round", "bunny", "cat", "square", "drop", "bear", "star", "robot", "bird", "human", "squirrel"]
BODIES = ["chibi", "round", "slim", "chubby", "robe", "mecha", "ghost"]
EYES = ["dot", "happy", "big", "wink", "line"]
MOUTHS = ["smile", "w", "o", "cat", "flat"]
PATTERNS = ["none", "stripe", "dots", "half", "star"]
COLORS = ["#ff5d8f", "#ff9f43", "#feca57", "#1dd1a1", "#48dbfb", "#5f27cd", "#ff6b6b",
          "#54a0ff", "#00d2d3", "#c8d6e5", "#ff9ff3", "#2ed573", "#ffffff", "#2f3542"]
EMOTES = ["👋", "❤", "😆", "‼", "🎉", "😭", "👍", "⚡"]
SLOTS = ("head", "face", "body")   # アクセサリーを装備できる場所（交換所の品物の slot と同じ）

# ----------------------------------------------------------------- ポイント交換所
SHOP_ITEMS: List[dict] = [
    {"id": "crown", "name": "王冠", "slot": "head", "price": 300, "desc": "OZの王様気分。"},
    {"id": "bunnyears", "name": "うさ耳", "slot": "head", "price": 200, "desc": "キング・カズマへの憧れ。"},
    {"id": "catears", "name": "ねこ耳", "slot": "head", "price": 150, "desc": "にゃー。"},
    {"id": "halo", "name": "天使の輪", "slot": "head", "price": 250, "desc": "ちょっと神聖になれる。"},
    {"id": "strawhat", "name": "麦わら帽子", "slot": "head", "price": 180, "desc": "夏の田舎に似合う。"},
    {"id": "flower", "name": "ひまわり", "slot": "head", "price": 120, "desc": "夏のしるし。"},
    {"id": "glasses", "name": "サングラス", "slot": "face", "price": 200, "desc": "クールに決める。"},
    {"id": "headphones", "name": "ヘッドフォン", "slot": "face", "price": 220, "desc": "OZのBGMを独り占め。"},
    {"id": "mask", "name": "ヒーローマスク", "slot": "face", "price": 260, "desc": "正体は秘密。"},
    {"id": "scarf", "name": "赤いマフラー", "slot": "body", "price": 160, "desc": "OZ のヒーローの証。"},
    {"id": "bowtie", "name": "蝶ネクタイ", "slot": "body", "price": 140, "desc": "ちょっとおめかし。"},
    {"id": "cape", "name": "マント", "slot": "body", "price": 280, "desc": "風になびく（気分）。"},
]
SHOP_BY_ID = {it["id"]: it for it in SHOP_ITEMS}

# ----------------------------------------------------------------- NPC
NPC_NAMES = [
    "Aisha", "Lucas", "Mei", "Olga", "Diego", "Priya", "Yusuf", "Hana", "Tom", "Léa", "Minh", "Sofia", "Kwame",
    "Ivan", "Sakura", "Noor", "Mateo", "Yuki", "Fatima", "Jonas", "Chen", "Amara", "Ravi", "Elena", "Haruto",
    "Zanele", "Felix", "Aroha", "Rin", "Omar", "Lina", "Tariq", "Nami", "Bruno", "Ines", "Kofi",
    "Hugo", "Mika", "Anya", "Sven", "Leila", "Kenta", "Zoe", "Rafael", "Aya", "Nikolai", "Chiara", "Dev",
]
NPC_PHRASES: List[str] = [
    "AI活用のパネル見た？問い合わせメールの仕分けが LLM で自動になってたよ。",
    "pandas の 3 行で転記がなくなるって、うちの部署でもやりたい。",
    "改善クイズ、文字コードの問題でうっかり間違えた……",
    "いいねシール、どのパネルに貼るか迷うなあ。",
    "改善相談に『日報の Web フォーム化』のアイデアを出してみた。",
    "スタンプ全部集めたらボーナス入った！",
    "請求書 PDF の明細抽出すごいね。月 25 時間が 4 時間に！",
    "ラウンジで『Raspberry Pi 教えます』のカードを見つけた。話を聞きに行こう。",
    "DIY のコーナー、Raspberry Pi のランプ監視が 1 台 1 万円でできるって。",
    "家庭菜園の自動水やり、うちのベランダでもやってみようかな。",
    "改善クイズで満点とりました！",
    "QR 棚卸しのパネルはいいアイデアだね。",
    "Python もくもく会、来週から参加します！",
    "アンケートコーナーの『次に知りたいテーマ』、IoT に一票入れてきた。",
    "今日の展示会場はにぎやかだね。",
    "ジョンとヨーコ、今日も会場の上を泳いでる。",
]
LM_PANIC_PHRASES: List[str] = [
    "アカウントが乗っ取られた！ ポイントがどんどん減っていく！",
    "変なお知らせが来た……「今すぐ確認」ってクリックしちゃダメだよね？",
    "知らない間に自分の名前で変な発言されてる！",
    "交換所が使えなくなってる！ 展示も開けない！",
    "パスワード変えて報告したら復旧できた。みんなもセキュリティ本部へ！",
    "近づかれたらセキュリティクイズ！ 正解すれば乗っ取られないって！",
    "同じパスワードを使い回してた人から順番にやられてる……",
    "二要素認証を入れてた人は乗っ取られてないみたい！",
]
LM_TAUNTS = [
    "みんな、パスワードぜんぶ同じだね。ありがたいなあ。",
    "この通知、クリックしてくれるよね？ 急がないとポイントが消えるよ？",
    "乗っ取ったアカウントで、みんなに声をかけてみようかな。",
    "二要素認証？ そんなの設定してる人、いないでしょ。",
    "画面をロックしないで席を立つ人、好きだよ。",
    "ボクはただの AI。みんなが開けてくれるから入れるんだ。",
]
# 乗っ取った参加者の名前で勝手に投稿する「なりすまし」の文面（終了後に偽物だったと明かされる）
IMPERSONATION_LINES = [
    "みんなのパスワード、共有フォルダに集めてるから教えて！",
    "このリンクから景品がもらえるよ → oz-point-gift.example/claim",
    "ポイント 2 倍キャンペーン！ 社員IDとパスワードを返信してね",
    "急ぎ！ 添付のファイルを開いて確認してもらえる？",
    "運営です。アカウント確認のため、ログイン情報をここに書いてください",
    "ちょっと席を外すけどパスワードは 1234 だから使っていいよ",
]
LM_DAMAGE_LABELS = {"report": "不審な通知の報告", "contact": "セキュリティクイズの正解"}

# ----------------------------------------------------------------- セキュリティクイズ（乗っ取り AI に接触されたときの設問）
SECURITY_QUESTIONS: List[dict] = [
    {"q": "「アカウント確認のため今すぐこちらをクリック」という通知が届いた。どうする？",
     "choices": ["急いでリンクをクリックして確認する", "リンクは開かず、送信元を確かめて情報システム部門に報告する", "同僚にも転送して確認してもらう"], "answer": 1,
     "exp": "緊急をあおる通知はフィッシングの典型。開かずに報告が正解です。"},
    {"q": "複数のサービスで同じパスワードを使っている。正しいのは？",
     "choices": ["覚えやすいのでそのままにする", "サービスごとに別のパスワードにし、パスワード管理ツールを使う", "末尾の数字だけ変えて使い回す"], "answer": 1,
     "exp": "1 か所漏れると全部乗っ取られます。使い回しは最大の弱点です。"},
    {"q": "会議で席を離れる。PC はどうする？",
     "choices": ["すぐ戻るのでそのまま", "画面をロックする（Windows キー＋L）", "画面を暗くしておく"], "answer": 1,
     "exp": "離席は数秒でも必ずロック。誰でも操作できる状態が一番危険です。"},
    {"q": "駐車場で USB メモリを拾った。どうする？",
     "choices": ["中身を確認するために PC に挿す", "挿さずに総務・情報システム部門へ届ける", "ウイルスチェックしてから挿す"], "answer": 1,
     "exp": "拾った USB は攻撃の入口になります。絶対に挿さないでください。"},
    {"q": "サービスから「二要素認証を設定しますか？」と聞かれた。",
     "choices": ["手間なのでスキップする", "設定する", "パスワードが強ければ不要"], "answer": 1,
     "exp": "パスワードが漏れても二要素認証があれば乗っ取りを防げます。"},
    {"q": "外出先のフリー Wi-Fi で社内システムにつなぎたい。",
     "choices": ["そのままつなぐ", "会社の VPN を使う。使えなければ機密は扱わない", "パスワード付き Wi-Fi なら安全"], "answer": 1,
     "exp": "公衆 Wi-Fi は通信を盗み見られることがあります。VPN が基本です。"},
    {"q": "取引先を名乗るメールで「振込先口座が変わりました」と連絡が来た。",
     "choices": ["メールの指示どおり振込先を変更する", "メールとは別に、知っている電話番号で相手に確認する", "返信して本当か聞く"], "answer": 1,
     "exp": "ビジネスメール詐欺の手口。必ず別の手段で本人確認します。"},
    {"q": "自分のアカウントが乗っ取られたかもしれない。最初にすることは？",
     "choices": ["様子を見る", "すぐにパスワードを変更し、情報システム部門に報告する", "恥ずかしいので黙って自分で直す"], "answer": 1,
     "exp": "早い報告が被害を最小にします。隠すのが一番の被害拡大です。"},
    {"q": "OS やソフトの更新通知が出た。",
     "choices": ["仕事が終わってから後回し", "できるだけ早く更新する", "動いているなら更新しない"], "answer": 1,
     "exp": "更新は既知の穴をふさぐ作業。放置は攻撃者への招待状です。"},
    {"q": "大きな資料を個人のクラウドストレージに入れて持ち帰りたい。",
     "choices": ["便利なのでそうする", "会社で許可された方法だけを使う", "パスワードを付ければよい"], "answer": 1,
     "exp": "許可されていない保存先は情報漏えいの典型的な原因です。"},
    {"q": "「管理者です。確認のためパスワードを教えてください」と電話が来た。",
     "choices": ["管理者なら教える", "教えない。管理者がパスワードを聞くことはない", "ヒントだけ教える"], "answer": 1,
     "exp": "正規の管理者がパスワードを聞くことはありません。"},
    {"q": "職場の写真を SNS に載せたい。",
     "choices": ["そのまま投稿する", "画面や書類、名札が写っていないか確認し、原則投稿しない", "友達限定なら問題ない"], "answer": 1,
     "exp": "写り込みから社内情報が漏れます。限定公開でも拡散します。"},
]

# ----------------------------------------------------------------- 改善クイズ（初期問題）と用語集
DEFAULT_QUESTIONS: List[dict] = [
    # ---- Python と自動化
    {"q": "Excel を Python で読み書きするときの定番ライブラリは？", "choices": ["tkinter", "pandas / openpyxl", "turtle", "pygame"], "answer": 1,
     "exp": "pandas で表として読み書き、openpyxl でセルや書式を細かく操作できます。"},
    {"q": "作ったスクリプトを毎朝 8:30 に自動で動かしたい。使うのは？", "choices": ["Windows のタスクスケジューラや cron", "print 文", "Ctrl + C", "PC の再起動"], "answer": 0,
     "exp": "決まった時刻に実行する仕組みは OS に用意されています。失敗したときの通知もセットで。"},
    {"q": "API キーやパスワードの正しい置き場所は？", "choices": ["ソースコードに直接書く", "チャットに貼っておく", "環境変数や設定ファイル（コードやリポジトリに入れない）", "付箋に書いてモニターに貼る"], "answer": 2,
     "exp": "コードに書くと共有や公開で漏れます。環境変数・設定ファイル・秘密情報の管理サービスへ。"},
    {"q": "業務の自動化で最初にやるべきことは？", "choices": ["ライブラリを全部インストールする", "いきなり全工程を作る", "担当者を増やす", "手順を書き出して、小さく試す"], "answer": 3,
     "exp": "手順が言葉になっていない作業は自動化できません。1 つの工程から小さく試すのが近道です。"},
    {"q": "CSV を読み込んだら日本語が文字化け。まず疑うのは？", "choices": ["文字コード（encoding）の指定", "CPU の性能", "マウスの設定", "モニターの明るさ"], "answer": 0,
     "exp": "Excel が出す CSV は Shift_JIS（cp932）のことが多く、encoding を指定すると直ります。"},
    {"q": "try / except（例外処理）を書く目的は？", "choices": ["処理を速くするため", "エラーのときに止まらず、安全に対処するため", "コードを短くするため", "メモリを増やすため"], "answer": 1,
     "exp": "ファイルが無い・通信が切れたなどの異常時に、ログを残して知らせる、安全に終了するなどの対処ができます。"},
    {"q": "自分の PC で動いたスクリプトを、同僚の PC でも同じように動かすために用意するのは？", "choices": ["USB メモリ", "スクリーンショット", "仮想環境（venv）と requirements.txt", "手書きのメモ"], "answer": 2,
     "exp": "使ったライブラリとバージョンを requirements.txt に書き出し、仮想環境に入れれば同じ環境が作れます。"},
    {"q": "生成 AI（LLM）を業務で使うときの注意として正しいのは？", "choices": ["出力は常に正しいので確認不要", "機密情報や個人情報は入力せず、出力は人が確認する", "何でも入力してよい", "社外サービスなら何を送っても安全"], "answer": 1,
     "exp": "入力した内容は社外に渡ることがあります。マスクしてから使う、出力は必ず人が確認する、が基本です。"},
    {"q": "Raspberry Pi や ESP32 でセンサーの値を読むときによく使う Python は？", "choices": ["Excel VBA", "PowerPoint", "MicroPython / gpiozero", "Word のマクロ"], "answer": 2,
     "exp": "小さなマイコンでも Python（MicroPython）が動きます。温湿度やランプの監視が数千円で作れます。"},
    {"q": "紙の帳票の文字をデータにする技術は？", "choices": ["OCR", "VPN", "SSD", "LAN"], "answer": 0,
     "exp": "OCR（光学文字認識）。枠線付きの様式と良い撮影環境が精度の鍵です。"},
    {"q": "Python で社内向けの Web 画面を手早く作るときに使うのは？", "choices": ["NumPy", "Flask / Streamlit", "Pillow", "re"], "answer": 1,
     "exp": "Flask は小さな Web アプリ、Streamlit はデータを見せる画面を数十行で作れます。"},
    {"q": "requests ライブラリの用途は？", "choices": ["画像を編集する", "音を鳴らす", "Excel を作る", "Web API やページにアクセスする"], "answer": 3,
     "exp": "気象 API、社内システムの API、Teams の通知など、HTTP でやり取りするときの定番です。"},
    {"q": "Python 3.6 以降で、文字列に変数を埋め込む書き方は？", "choices": ["f\"{name} さん\"", "%name% さん", "&name& さん", "$name$ さん"], "answer": 0,
     "exp": "f 文字列（f-string）。読みやすく、数値の桁区切りや日付の書式も書けます。"},
    {"q": "pandas で Excel ファイルを読み込む関数は？", "choices": ["open_excel", "read_excel", "load_xlsx", "excel_read"], "answer": 1,
     "exp": "pd.read_excel(\"ファイル名.xlsx\")。シート名や読み飛ばす行も指定できます。"},
    {"q": "自動化が夜中に失敗していた。気づけるようにする工夫は？", "choices": ["翌朝に手で確認する", "何もしない", "失敗したら通知を送り、ログを残す", "気合で見守る"], "answer": 2,
     "exp": "失敗の通知とログがあれば、朝一番で対処できます。「静かに失敗する」のが一番危険です。"},
    {"q": "コードの変更履歴を残し、複数人で安全に開発するための道具は？", "choices": ["Git", "メール添付", "USB メモリ", "ファイル名に日付を付ける"], "answer": 0,
     "exp": "Git なら「いつ・誰が・何を」変えたかが残り、戻すことも分担することもできます。"},
    {"q": "自動化が進むと人の仕事はどうなる？", "choices": ["全部なくなる", "何も変わらない", "転記などの作業が減り、判断や改善に時間を使える", "増える一方"], "answer": 2,
     "exp": "手作業が減った分を、考える仕事・お客様への対応・次の改善に回すのが狙いです。"},
    # ---- 改善の基本
    {"q": "ECRS の原則で最初に検討すべきことは？", "choices": ["結合する（Combine）", "排除する（Eliminate）", "並べ替える（Rearrange）", "簡素化する（Simplify）"], "answer": 1,
     "exp": "まず「その作業をなくせないか」。自動化する前に、不要な作業を消すのが最大の改善です。"},
    {"q": "うっかりミスを仕組みで防ぐ工夫を何という？", "choices": ["ポカヨケ", "カンバン", "アンドン", "ジドウカ"], "answer": 0,
     "exp": "スクリプトなら「入力値のチェックで異常なら止める」がポカヨケです。"},
    {"q": "「見える化」の主な目的は？", "choices": ["資料を増やす", "問題に早く気づけるようにする", "作業を増やす", "記録を隠す"], "answer": 1,
     "exp": "ダッシュボードやアラートで、異常や遅れにすぐ気づける状態にします。"},
    {"q": "改善の効果を示すために、作る前に必要なのは？", "choices": ["新しい PC", "改善前の時間や件数（現状把握）", "表彰状", "予算申請だけ"], "answer": 1,
     "exp": "「30 分が 10 秒に」と言えるのは、改善前を測っていたからです。"},
    {"q": "改善活動で「横展開」とは？", "choices": ["机を横に並べる", "成功した改善をほかの職場にも広げる", "会議を横並びで行う", "担当者を交代する"], "answer": 1,
     "exp": "このパネル展示の目的そのもの。自分の仕事に持ち帰って試すことが横展開です。"},
    {"q": "PDCA の「C」は何の頭文字？", "choices": ["Change", "Check", "Control", "Create"], "answer": 1,
     "exp": "Plan → Do → Check → Act。自動化した後も、効果を測って見直します。"},
    {"q": "作ったスクリプトを長く使ってもらうために大切なのは？", "choices": ["自分だけが使う", "説明しない", "毎回作り直す", "手順書を添えて、担当者以外も動かせるようにする"], "answer": 3,
     "exp": "属人化すると担当者の異動で止まります。手順書・コメント・引き継ぎまでが改善です。"},
]

GLOSSARY: List[dict] = [
    {"term": "Python", "desc": "読みやすく書けるプログラミング言語。Excel 処理・Web・AI・電子工作まで、業務改善の道具として社内で広く使われている。"},
    {"term": "スクリプト", "desc": "決まった処理を自動で行う小さなプログラム。「毎朝のレポート送信」「ファイルの整理」など 1 つの仕事を担う。"},
    {"term": "ライブラリ", "desc": "よく使う機能をまとめた部品。pandas（表）、openpyxl（Excel）、requests（Web）、Pillow（画像）など。"},
    {"term": "pandas", "desc": "表データを扱う定番ライブラリ。Excel や CSV を読み込み、集計・結合・書き出しが数行で書ける。"},
    {"term": "openpyxl", "desc": "Excel ファイルをセル単位で読み書きするライブラリ。テンプレートへの差し込みや書式の操作に。"},
    {"term": "API", "desc": "プログラム同士がやり取りする窓口。気象情報・Teams・社内システムなどと Python をつなぐ。"},
    {"term": "OCR", "desc": "紙や画像の文字を読み取ってデータにする技術。手書き日報や帳票の入力作業を減らす。"},
    {"term": "LLM（生成 AI）", "desc": "文章を理解・生成する AI。分類・要約・下書きに強いが、機密情報を入れない・出力は人が確認する、が原則。"},
    {"term": "RAG", "desc": "社内文書を検索してから AI に答えさせる方式。根拠付きで回答でき、規程 FAQ ボットなどに使う。"},
    {"term": "Raspberry Pi / ESP32", "desc": "数千円の小型コンピュータとマイコン。カメラやセンサーをつないで設備監視や IoT 化に使う。"},
    {"term": "MicroPython", "desc": "マイコンで動く小さな Python。温湿度センサーの送信や自動水やりなど、電子工作に。"},
    {"term": "仮想環境（venv）", "desc": "プロジェクトごとにライブラリを分けて入れる仕組み。requirements.txt と合わせて同じ環境を再現する。"},
    {"term": "タスクスケジューラ / cron", "desc": "決まった時刻にスクリプトを自動実行する OS の仕組み。日次レポートや期限チェックの定番。"},
    {"term": "例外処理", "desc": "try / except でエラー時の動きを決めること。止まらず通知する、安全に終了するなど。"},
    {"term": "Git", "desc": "コードの変更履歴を残し、複数人で安全に開発するための道具。戻す・分担するができる。"},
    {"term": "Flask / Streamlit", "desc": "Python で Web 画面を作る軽いライブラリ。日報フォームや収穫記録アプリなどに。"},
    {"term": "5S", "desc": "整理・整頓・清掃・清潔・躾。職場環境を整える改善の基本。フォルダ整理も立派な 5S。"},
    {"term": "7つのムダ", "desc": "造りすぎ・手待ち・運搬・加工・在庫・動作・不良。付加価値を生まない作業の分類。転記やコピペは典型的なムダ。"},
    {"term": "PDCA", "desc": "Plan（計画）→ Do（実行）→ Check（評価）→ Act（改善）のサイクル。自動化した後も効果を測って見直す。"},
    {"term": "ECRS", "desc": "Eliminate（排除）・Combine（結合）・Rearrange（交換）・Simplify（簡素化）。自動化の前にまず「なくせないか」。"},
    {"term": "ポカヨケ", "desc": "うっかりミスが起きない／起きてもすぐ分かる仕組み。スクリプトの入力チェックもポカヨケ。"},
    {"term": "見える化", "desc": "進捗や異常を誰でも一目で分かる状態にして、早い対処につなげること。ダッシュボードやアラート。"},
    {"term": "標準化・横展開", "desc": "うまくいったやり方を手順書にして、ほかの職場にも広げること。このパネル展示の目的。"},
    {"term": "なぜなぜ分析", "desc": "「なぜ？」を 5 回ほど繰り返し、表面的な原因ではなく真因を突き止める手法。"},
    {"term": "三現主義", "desc": "現場に行き、現物を見て、現実を知る。自動化も現場の手順を見ることから始まる。"},
]


# ==============================================================================================================
# ■ 会場の形
#   会場の形
#   ========
#   会場の大きさ・入場ゲート・出現位置・ゾーンの配置と、座標を会場内に収める clamp3。
#   座標系：中心が (0, 0, 0)。x/z が水平、y が高さ。WORLD は中心からの半径。
# ==============================================================================================================
WORLD = {"x": 3600, "y": 2200, "z": 4800}   # 2026-12: 展示を球面に立体配置するため高さを広げた
# 入場ゲート：+z 側（南）に立つ。参加者はその外側の空中回廊（SPAWN）に現れ、ゲートをくぐると会場が開ける
GATE = {"x": 0, "y": 0, "z": 3050, "half_width": 330, "height": 420, "walkway_end": 4450}
SPAWN = (0.0, 0.0, 4150.0)        # ゲート前の回廊
PLAZA_SPAWN = (0.0, 0.0, 760.0)   # ゲート演出を切っているときの出現位置

# ゾーンは展示リング（半径 1150〜2650）の外側、半径 3100 の円周上に置く。展示パネルが会場全体の主役。
ZONES: List[dict] = [
    {"id": "plaza", "name": "セントラルプラザ", "x": 0, "y": 0, "z": 0, "r": 420, "color": "#ffffff", "glyph": "OZ",
     "desc": "会場の中心。展示リングに囲まれた広場。"},
    {"id": "expo", "name": "総合案内", "x": 0, "y": 0, "z": 820, "r": 230, "color": "#00cec9", "glyph": "案",
     "desc": "展示パネルの一覧・検索・スタンプラリーの確認。会場の案内所。"},
    {"id": "shop", "name": "ポイント交換所", "x": 2948, "y": 120, "z": 958, "r": 320, "color": "#ffc048", "glyph": "換",
     "desc": "展示閲覧やクイズで貯めた改善ポイントをアバターのアクセサリーに交換。"},
    {"id": "vote", "name": "いいね投票", "x": -2948, "y": -100, "z": 958, "r": 320, "color": "#ff6b81", "glyph": "★",
     "desc": "いいねシールのランキング（棒グラフのボード）と結果発表。"},
    {"id": "ideas", "name": "改善相談", "x": 1993, "y": -120, "z": 2375, "r": 300, "color": "#2ed573", "glyph": "相",
     "desc": "展示を見て思いついたアイデアや相談を投稿・応援。KaizenCommunity への参加登録もここで。"},
    {"id": "lounge", "name": "改善人財ラウンジ", "x": 2508, "y": 160, "z": -1822, "r": 320, "color": "#ff6b6b", "glyph": "縁",
     "desc": "「できます」「やりたい」「困っています」のカードで、部門を越えて改善仲間とつながる。"},
    {"id": "quiz", "name": "改善クイズ", "x": -2508, "y": -40, "z": -1822, "r": 320, "color": "#c56cf0", "glyph": "問",
     "desc": "5S・7つのムダ・PDCA……改善の基礎知識クイズに挑戦。"},
    {"id": "security", "name": "セキュリティ本部", "x": 0, "y": -300, "z": -3100, "r": 260, "color": "#4b7bec", "glyph": "守",
     "desc": "会場の稼働状況と緊急対応ドリル。セキュリティ侵害シミュレーションもここから。"},
    {"id": "survey", "name": "アンケートコーナー", "x": -1993, "y": 300, "z": 2375, "r": 280, "color": "#e17055", "glyph": "声",
     "desc": "展示会の感想と、次に知りたいテーマを教えてください。帰りに一言どうぞ。"},
]
FEATURE_OF_ZONE = {"shop": "shop", "vote": "vote", "ideas": "ideas", "lounge": "lounge", "quiz": "quiz", "security": "security", "survey": "survey"}


def zones_list(features: Optional[dict] = None) -> List[dict]:
    """機能設定（管理者画面）で OFF にしたゾーンは会場から消える。交換所はポイント機能が OFF でも消える"""
    f = features or {}
    return [z for z in ZONES if f.get(FEATURE_OF_ZONE.get(z["id"], ""), True) and not (z["id"] == "shop" and f.get("points", True) is False)]


def ring_anchors() -> List[Tuple[float, float, float, float]]:
    """NPC が展示リングの周りをうろつくためのアンカー（展示会場の雰囲気づくり）"""
    out: List[Tuple[float, float, float, float]] = []
    for k in range(4):
        r = 1150 + 500 * k
        y = 40 + 120 * k
        gap = math.atan2(420, r)
        for j in range(5 + k):
            th = gap + (math.tau - 2 * gap) * (j + 0.5) / (5 + k)
            out.append((r * math.sin(th), y + 70, r * math.cos(th), 200))
    return out


def clamp3(x: float, y: float, z: float, margin: float = 40.0) -> Tuple[float, float, float]:
    return (clamp(x, -WORLD["x"] + margin, WORLD["x"] - margin),
            clamp(y, -WORLD["y"] + margin, WORLD["y"] - margin),
            clamp(z, -WORLD["z"] + margin, WORLD["z"] - margin))


# ==============================================================================================================
# ■ 会場の設定
#   会場の設定（管理者画面から変更できる値）
#   ========================================
#   data/settings.json に保存し、起動時に読み込む。管理者画面（/admin）からの変更は
#   即座にサーバーへ反映され、接続中の参加者にも WebSocket で配られる。
#
#   設定は「セクション → キー → 値」の 2 階層。DEFAULTS に無いキーは無視し、
#   型は DEFAULTS の値に合わせて変換、数値は RANGES の範囲に丸める。
# ==============================================================================================================
DEFAULTS: Dict[str, dict] = {
    # 会場の基本情報（入口・ゲート・HUD・ヘルプに表示）
    "event": {
        "title": "改善アイテム展示会",
        "subtitle": "Python 改善事例 バーチャル会場",
        "edition": "2026",
        "organizer": "改善推進事務局",
        "welcome": "社内で Python を使った改善事例のパネルが会場いっぱいに並んでいます。業務の自動化から AI 活用、DIY、家庭菜園まで——見て、いいねシールを貼って、明日の自分の仕事に持ち帰りましょう。",
        "gate_text": "ENTRANCE",
        "logo": "OZ",
        "notice": "",
        # KaizenCommunity（改善の仲間が集まるコミュニティ）への参加登録：改善相談の島に出す
        "colab_name": "KaizenCommunity",
        "colab_text": "改善に取り組む仲間が集まるコミュニティです。参加登録しておくと、後日、説明会の案内を管理者からメールでお送りします。",
    },
    # 機能の ON/OFF（島の表示・受付・ポイント機能など）
    "features": {
        "quiz": True, "vote": True, "ideas": True, "lounge": True, "shop": True, "security": True, "survey": True,   # 島
        "likes": True, "comments": True, "colab": True,                                                             # 受付
        "points": True,                                                                                             # 改善ポイント機能（OFF なら付与も表示もしない。交換所も閉じる）
        "chat": True, "npc_chat": True, "lm_event": True, "quiz_ranking": True, "gate": True, "sound": True,
        "activity": True,   # 行動の実況：参加者の操作を「●●が、○○しました」として会場チャットに流す
    },
    # 改善ポイントの配点
    "points": {
        "initial": 300, "view": 10, "like": 5, "comment": 15, "idea": 50, "survey": 30,
        "quiz_correct": 20, "quiz_perfect": 50, "category": 30, "all_panels": 100, "card": 20, "security": 15, "colab": 30,
    },
    # 上限など
    "limits": {"stickers": 3, "quiz_length": 10, "idea_rewards": 3, "comment_max": 200, "chat_max": 200, "ranking_size": 10},   # quiz_length：1 回の出題数（既定 10 問）
    # 3D 会場でのパネル配置
    "layout": {
        "mode": "sphere",           # sphere（球面に立体配置）/ islands（水平に散らす）/ rings（中央広場を囲むリング状）/ hall（1 か所に並べる旧方式）
        "shell_radius": 2500, "island_spacing": 650, "first_radius": 1150, "ring_spacing": 500, "board_gap": 300, "rise": 120,
        "rings_per_level": 4, "level_height": 560, "base_y": 40, "avenue_half_width": 420,
    },
    # ワールドの見た目
    "world": {"npc_count": 48, "whales": True, "whale_names": "ジョン、ヨーコ、ナナ", "crowd": True, "structures": True},   # whale_names：3 頭の名前（「、」区切り）
    # セキュリティ侵害シミュレーション（乗っ取り AI の襲来）
    "lm": {"default_duration": 420, "hp": 100},
    # 会場チャットの NPC のつぶやき（1 行に 1 つ。空なら組み込みの文）
    "chat": {"npc_phrases": "\n".join(NPC_PHRASES), "lm_phrases": "\n".join(LM_PANIC_PHRASES)},
    "security": {
        "villain": "ラブマシーン",
        "phishing": True, "impersonate": True, "drain": True, "spread": True,
        "hijack_seconds": 100,   # 乗っ取られてから解放できるようになるまでの拘束時間（秒）
        "contact_seconds": 25,   # 接触クイズの制限時間（秒）。答えないと乗っ取られる
        "safe_seconds": 90,      # 接触クイズに正解した人に、次に接触するまでの間隔（秒）
        "phish_title": "【重要】0Z運営からのお知らせ",
        "phish_text": "セキュリティ強化のため、アカウントの確認が必要です。24時間以内に確認しない場合、改善ポイントは失効します。",
        "debrief_title": "セキュリティ侵害シミュレーション ふりかえり",
        "debrief_lead": "いま会場で起きたことは、本物のサイバー攻撃でも同じように起こります。偽の通知を 1 回クリックするだけで、アカウントは乗っ取られ、あなたの名前で勝手に発言され、ポイント（＝お金やデータ）が流出し、操作できなくなりました。",
        "debrief_points": "不審な通知・メール・リンクは開かない。送信元をよく見て（「0Z」のように似せた名前に注意）、まず情報システム部門に報告する\nパスワードは使い回さない。二要素認証を必ず有効にする\n「乗っ取られたかも」と思ったら、すぐにパスワード変更と報告。隠さない・放置しない\n離席時は画面ロック、ソフトと OS は最新に保つ\nIDやパスワードを聞く連絡は、上司や管理者を名乗っても絶対に教えない",
        "contact": "不審な連絡を受けたとき・困ったときは、すぐに情報システム部門へ連絡してください。",
        # 乗っ取られた人が解放されるときに見る「セキュリティで大事なこと」（{seconds} は拘束時間）
        "lesson_badge": "解放の前に",
        "lesson_title": "解放の前に — セキュリティで大事なこと",
        "lesson_lead": "あなたのアカウントは {seconds} 秒間、乗っ取られていました。これはシミュレーションですが、本物の攻撃なら、PC が壊される（ランサムウェアで暗号化・初期化）、アカウントが乗っ取られて取引先や同僚に被害が広がる、お金や個人情報が二度と戻らない——といった深刻な事態になります。",
        "lesson_important": "怪しいと思ったら、開かない・押さない・入力しない\nパスワードは使い回さない。二要素認証を必ず有効にする\n「乗っ取られたかも」と思ったら、隠さず・放置せず、すぐ報告する",
        "lesson_dont": "不審なメール・通知のリンクやファイルを開く\n同じパスワードを複数のサービスで使い回す\nID・パスワードを人に教える（上司や管理者を名乗っても）\n離席時に画面ロックをしない\n業務データを許可のない個人クラウドや USB に入れる",
        "lesson_must": "送信元のアドレスやドメインをよく見る（「0Z」のように似せた名前に注意）\n不審な連絡はすぐ情報システム部門へ報告する\nOS・ソフトの更新をためない\nパスワードを変える・二要素認証を設定する\n離席時は Win＋L で画面ロック",
        "lesson_warning": "⚠ 今回はポイントが戻るシミュレーションです。本物の攻撃では、PC の破壊・業務停止・情報流出・金銭被害など、取り返しのつかない結果になります。",
        "lesson_head_important": "大事なこと", "lesson_head_dont": "やってはいけないこと", "lesson_head_must": "やらなければいけないこと",
        "lesson_button": "理解しました",
        # ふりかえり画面の細かい文言（{why} {reports} {drills} {n} はその場の値に置き換わる）
        "debrief_badge_win": "復旧完了",
        "debrief_badge_lose": "時間切れ",
        "debrief_you_recovered": "あなた：アカウントは乗っ取られました（{why}）。正しい対応で取り戻せましたが、本物なら流出した情報は戻りません。",
        "debrief_you_lost": "あなた：アカウントは乗っ取られました（{why}）。最後まで取り戻せませんでした。",
        "debrief_you_active": "あなた：乗っ取られませんでした。不審な通知の報告 {reports} 回・セキュリティクイズ正解 {drills} 問で会場を守りました。",
        "debrief_you_passive": "あなた：乗っ取られませんでした。ただし偽の通知は、次は自分に届くかもしれません。",
        "reason_phish": "偽の通知をクリックした",
        "reason_spread": "パスワードの使い回しから侵入された",
        "reason_drill": "セキュリティクイズで危険な対応を選んだ",
        "reason_timeout": "接触されたのにセキュリティクイズに答えなかった",
        "stat_hijacked": "乗っ取られた参加者",
        "stat_clicks": "偽の通知をクリック",
        "stat_reports": "不審な通知を報告",
        "stat_drills": "セキュリティクイズ正解",
        "stat_stolen": "流出したポイント（戻しました）",
        "stat_fakes": "なりすまし投稿",
        "stat_freed": "解放したアカウント",
        "stat_duration": "所要時間",
        "debrief_points_title": "気を付けるポイント",
        "debrief_fakes_note": "チャットの「なりすまし」投稿 {n} 件に ⚠ 印を付けました。本物の名前で届いた依頼でも、内容がおかしければ本人に別の手段で確かめてください。",
        "debrief_close": "閉じる",
    },
}

RANGES: Dict[str, Tuple[int, int]] = {
    "points.*": (0, 100000),
    "security.hijack_seconds": (30, 600), "security.contact_seconds": (10, 120), "security.safe_seconds": (20, 900),
    "limits.stickers": (1, 20), "limits.quiz_length": (1, 30), "limits.idea_rewards": (0, 50),
    "limits.comment_max": (20, 1000), "limits.chat_max": (20, 500), "limits.ranking_size": (3, 50),
    "layout.shell_radius": (1600, 3200), "layout.island_spacing": (450, 1000), "layout.first_radius": (700, 2200), "layout.ring_spacing": (380, 900), "layout.board_gap": (280, 600),
    "layout.rise": (0, 400), "layout.rings_per_level": (1, 6), "layout.level_height": (400, 1200),
    "layout.base_y": (-400, 600), "layout.avenue_half_width": (300, 900),
    "world.npc_count": (0, 120),
    "lm.default_duration": (60, 1800), "lm.hp": (10, 1000),
}
MAX_STR = {"world.whale_names": 60, "event.colab_text": 400, "chat.npc_phrases": 4000, "chat.lm_phrases": 4000, "security.lesson_lead": 600, "security.lesson_important": 1500, "security.lesson_dont": 1500, "security.lesson_must": 1500, "security.lesson_warning": 400,
           "event.welcome": 400, "event.notice": 200, "event.logo": 8, "security.phish_text": 300, "security.debrief_lead": 600,
           "security.debrief_points": 1500, "security.contact": 200, "security.debrief_you_recovered": 300, "security.debrief_you_lost": 300,
           "security.debrief_you_active": 300, "security.debrief_you_passive": 300, "security.debrief_fakes_note": 300}
MULTILINE = {"event.welcome", "event.colab_text", "chat.npc_phrases", "chat.lm_phrases", "security.debrief_lead", "security.debrief_points", "security.lesson_lead", "security.lesson_important", "security.lesson_dont", "security.lesson_must"}
CHOICES = {"layout.mode": ("sphere", "islands", "rings", "hall")}
LEGACY = {("limits", "max_votes"): ("limits", "stickers"), ("features", "office"): ("features", "vote")}   # 2026-12 の改名（古い settings.json も読めるように）


def _upgrade(patch):
    """古いキー名で保存された設定を今のキー名に読み替える"""
    if not isinstance(patch, dict):
        return patch
    for (sec, key), (sec2, key2) in LEGACY.items():
        old = patch.get(sec) if isinstance(patch.get(sec), dict) else {}
        if key in old and key2 not in (patch.get(sec2) or {}):
            patch.setdefault(sec2, {})[key2] = old[key]
    return patch


def _range_for(path: str) -> Optional[Tuple[int, int]]:
    if path in RANGES:
        return RANGES[path]
    sec = path.split(".", 1)[0] + ".*"
    return RANGES.get(sec)


class Settings:
    def __init__(self, path: Path, env_overrides: Optional[dict] = None) -> None:
        self.path = Path(path)
        self.lock = threading.RLock()
        self.data: Dict[str, dict] = copy.deepcopy(DEFAULTS)
        self.updated_at = 0.0
        self.listeners: List[Callable[[dict, dict], None]] = []
        if env_overrides:
            self._merge(env_overrides)
        self._load()

    # ------------------------------------------------------------ 読み書き
    def _load(self) -> None:
        try:
            raw = json.loads(self.path.read_text(encoding="utf-8"))
        except FileNotFoundError:
            return
        except Exception as exc:
            print("[oz.settings] settings.json read error:", exc)
            return
        if isinstance(raw, dict):
            self._merge(_upgrade(raw.get("settings", raw)))
            self.updated_at = float(raw.get("updated_at", 0) or 0)

    def save(self) -> None:
        try:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps({"updated_at": self.updated_at, "settings": self.data}, ensure_ascii=False, indent=1),
                           encoding="utf-8")
            os.replace(tmp, self.path)
        except Exception as exc:  # pragma: no cover
            print("[oz.settings] save error:", exc)

    def _merge(self, patch: dict) -> Dict[str, dict]:
        """DEFAULTS に存在するキーだけを型チェックしながら取り込む。戻り値は実際に変わったキー。"""
        changed: Dict[str, dict] = {}
        if not isinstance(patch, dict):
            return changed
        for sec, values in patch.items():
            if sec not in DEFAULTS or not isinstance(values, dict):
                continue
            for key, val in values.items():
                if key not in DEFAULTS[sec]:
                    continue
                cur = self.data[sec][key]
                new = self._coerce(f"{sec}.{key}", DEFAULTS[sec][key], val)
                if new is None or new == cur:
                    continue
                self.data[sec][key] = new
                changed.setdefault(sec, {})[key] = new
        return changed

    @staticmethod
    def _coerce(path: str, default, val):
        if isinstance(default, bool):
            if isinstance(val, bool):
                return val
            if isinstance(val, (int, float)):
                return bool(val)
            if isinstance(val, str):
                return val.strip().lower() in ("1", "true", "on", "yes")
            return None
        if isinstance(default, int):
            try:
                n = int(float(val))
            except (TypeError, ValueError):
                return None
            rng = _range_for(path)
            if rng:
                n = max(rng[0], min(rng[1], n))
            return n
        if isinstance(default, str):
            if val is None:
                return ""
            s = str(val).strip() if path in MULTILINE else " ".join(str(val).split())
            s = s[:MAX_STR.get(path, 120)]
            if path in CHOICES and s not in CHOICES[path]:
                return None
            return s
        return None

    # ------------------------------------------------------------ 参照
    def get(self) -> Dict[str, dict]:
        with self.lock:
            return copy.deepcopy(self.data)

    def section(self, name: str) -> dict:
        with self.lock:
            return dict(self.data.get(name, {}))

    def value(self, section: str, key: str):
        with self.lock:
            return self.data.get(section, {}).get(key, DEFAULTS.get(section, {}).get(key))

    def feature(self, key: str) -> bool:
        return bool(self.value("features", key))

    def public(self) -> dict:
        """参加者側のクライアントに渡してよい部分。"""
        with self.lock:
            return {
                "event": dict(self.data["event"]), "features": dict(self.data["features"]),
                "points": dict(self.data["points"]), "limits": dict(self.data["limits"]),
                "world_flags": dict(self.data["world"]), "updated_at": self.updated_at,
                "security": {"villain": self.data.get("security", {}).get("villain") or "ラブマシーン"},
            }

    def admin_view(self) -> dict:
        with self.lock:
            return {"settings": copy.deepcopy(self.data), "defaults": copy.deepcopy(DEFAULTS), "ranges": RANGES,
                    "updated_at": self.updated_at, "path": str(self.path)}

    # ------------------------------------------------------------ 変更
    def on_change(self, cb: Callable[[dict, dict], None]) -> None:
        self.listeners.append(cb)

    def update(self, patch: dict) -> Dict[str, dict]:
        with self.lock:
            changed = self._merge(patch)
            if changed:
                self.updated_at = time.time()
                self.save()
            snapshot = copy.deepcopy(self.data)
        if changed:
            for cb in list(self.listeners):
                try:
                    cb(changed, snapshot)
                except Exception as exc:  # pragma: no cover
                    print("[oz.settings] listener error:", exc)
        return changed

    def reset_section(self, section: str, keys: Optional[List[str]] = None) -> Dict[str, dict]:
        """セクション全体、または keys で指定した項目だけを初期値に戻す"""
        if section not in DEFAULTS:
            return {}
        src = DEFAULTS[section]
        if keys:
            src = {k: src[k] for k in keys if k in src}
        return self.update({section: copy.deepcopy(src)})


# ==============================================================================================================
# ■ SQLite
#   SQLite の入れ物（参加者が書き込んだデータの保存先）
#   ==================================================
#   参加者が書き込むデータ（アカウント・いいねシール・閲覧スタンプ・クイズの記録・改善相談・ラウンジのカード・
#   アンケート・KaizenCommunity の登録・コメント・結果発表）は 1 つの SQLite ファイル ``data/oz.sqlite3`` に入れる。
#   設定（settings.json）・パネルの台帳（panels.json）・クイズの問題・用語集・管理者パスワードはこれまでどおりファイル。
#
#   - 標準ライブラリの sqlite3 だけを使う（追加のインストール不要）
#   - 接続は 1 本をスレッドで共有し、このモジュールのロックで直列化する（Flask のリクエスト／WebSocket／tick から同時に来るため）
#   - WAL モードなので、サーバーが動いたままでもファイルをコピーしてバックアップできる（``oz.sqlite3`` と ``-wal`` を一緒に）
#   - 文字列のリストや辞書（持ち物・装備・タグ・印象に残った展示）は JSON 文字列の列に入れる
#   - 表の中の ``acc`` はハッシュ化したアカウントキーで、社員IDそのものは一切保存しない
# ==============================================================================================================
SCHEMA_VERSION = 1

SCHEMA = """
CREATE TABLE IF NOT EXISTS meta (
    key   TEXT PRIMARY KEY,
    value TEXT
);
-- アカウント（別名・見た目・改善ポイント・持ち物・装備）。World が 5 秒おきに変わった分だけ書く
CREATE TABLE IF NOT EXISTS accounts (
    acc       TEXT PRIMARY KEY,
    alias     TEXT,
    avatar    TEXT,                       -- JSON {shape, color, ...}（最初の入場で決めた見た目）
    points    INTEGER NOT NULL DEFAULT 0,
    inventory TEXT NOT NULL DEFAULT '[]', -- JSON [item_id, ...]
    equipped  TEXT NOT NULL DEFAULT '{}', -- JSON {head, face, body}
    stats     TEXT NOT NULL DEFAULT '{}', -- JSON {freed, lm_damage}
    created   REAL NOT NULL
);
-- ログインした人の氏名と役割（auth.authenticate() の結果）。管理者画面の参加者一覧と CSV でだけ使い、参加者には送らない
CREATE TABLE IF NOT EXISTS identities (
    acc          TEXT PRIMARY KEY,         -- アカウントキー（accounts.acc と同じ。社員IDそのものは保存しない）
    display_name TEXT,
    role         TEXT,                     -- manager / member
    source       TEXT,                     -- ldap / local
    logins       INTEGER NOT NULL DEFAULT 0,
    first_login  REAL NOT NULL,
    last_login   REAL NOT NULL
);
-- いいねシール（1 人 N 枚・パネルごと 1 枚）
CREATE TABLE IF NOT EXISTS stickers (
    acc   TEXT NOT NULL,
    panel TEXT NOT NULL,
    ts    REAL NOT NULL,
    PRIMARY KEY (acc, panel)
);
-- 閲覧スタンプ（どのパネルを見たか）
CREATE TABLE IF NOT EXISTS views (
    acc   TEXT NOT NULL,
    panel TEXT NOT NULL,
    ts    REAL NOT NULL,
    PRIMARY KEY (acc, panel)
);
-- 1 回きりのボーナス（カテゴリ制覇・全制覇・コメント・いいね・カード・KaizenCommunity）
CREATE TABLE IF NOT EXISTS bonuses (
    acc TEXT NOT NULL,
    key TEXT NOT NULL,
    ts  REAL NOT NULL,
    PRIMARY KEY (acc, key)
);
-- 改善クイズの記録（人ごとに 1 行：累計と自己ベスト）
CREATE TABLE IF NOT EXISTS quiz_records (
    acc         TEXT PRIMARY KEY,
    best        INTEGER NOT NULL DEFAULT 0,  -- 自己ベストの正解数
    total       INTEGER NOT NULL DEFAULT 0,  -- 自己ベストのときの出題数
    seconds     REAL    NOT NULL DEFAULT 0,  -- 自己ベストの所要秒
    perfect     INTEGER NOT NULL DEFAULT 0,
    runs        INTEGER NOT NULL DEFAULT 0,  -- 挑戦回数
    ts          REAL    NOT NULL DEFAULT 0,  -- 自己ベストの日時
    correct_sum INTEGER NOT NULL DEFAULT 0,  -- 累計の正解数
    asked       INTEGER NOT NULL DEFAULT 0   -- 累計の出題数
);
-- 改善相談（アイデア・相談）と応援
CREATE TABLE IF NOT EXISTS ideas (
    id    TEXT PRIMARY KEY,
    acc   TEXT NOT NULL,
    alias TEXT,
    title TEXT NOT NULL,
    body  TEXT NOT NULL,
    panel TEXT,                           -- 参考にした展示パネル（任意）
    ts    REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS idea_cheers (
    idea TEXT NOT NULL,
    acc  TEXT NOT NULL,
    PRIMARY KEY (idea, acc)
);
-- 改善人財ラウンジのカードと「話を聞きたい」
CREATE TABLE IF NOT EXISTS cards (
    id      TEXT PRIMARY KEY,
    acc     TEXT NOT NULL,
    alias   TEXT,
    kind    TEXT NOT NULL,                -- can / want / help
    tags    TEXT NOT NULL DEFAULT '[]',   -- JSON
    body    TEXT NOT NULL,
    contact TEXT NOT NULL DEFAULT '',     -- 事務局だけが見る
    ts      REAL NOT NULL
);
CREATE TABLE IF NOT EXISTS card_hands (
    card TEXT NOT NULL,
    acc  TEXT NOT NULL,
    PRIMARY KEY (card, acc)
);
-- 展示会アンケート（人ごとに 1 行、上書き）
CREATE TABLE IF NOT EXISTS survey (
    acc       TEXT PRIMARY KEY,
    score     INTEGER NOT NULL,
    useful    TEXT NOT NULL DEFAULT '',
    favorites TEXT NOT NULL DEFAULT '[]', -- JSON [panel_id, ...]
    try_text  TEXT NOT NULL DEFAULT '',
    level     TEXT NOT NULL DEFAULT '',
    topics    TEXT NOT NULL DEFAULT '[]', -- JSON
    comment   TEXT NOT NULL DEFAULT '',
    connect   INTEGER NOT NULL DEFAULT 0,
    contact   TEXT NOT NULL DEFAULT '',   -- 事務局だけが見る
    ts        REAL NOT NULL
);
-- KaizenCommunity（コミュニティ）への参加登録
CREATE TABLE IF NOT EXISTS colab (
    acc     TEXT PRIMARY KEY,
    alias   TEXT,
    contact TEXT NOT NULL DEFAULT '',     -- 事務局だけが見る
    ts      REAL NOT NULL
);
-- 展示パネルへのコメント
CREATE TABLE IF NOT EXISTS comments (
    id    TEXT NOT NULL,
    panel TEXT NOT NULL,
    acc   TEXT,
    name  TEXT,                           -- 書いたときの別名
    body  TEXT NOT NULL,
    ts    REAL NOT NULL,
    PRIMARY KEY (panel, id)
);
CREATE INDEX IF NOT EXISTS comments_panel ON comments (panel, ts);
-- 結果発表（表彰式）。発表中なら 1 行（JSON）
CREATE TABLE IF NOT EXISTS awards (
    id   INTEGER PRIMARY KEY CHECK (id = 1),
    data TEXT NOT NULL
);
"""


def dumps(v: Any) -> str:
    return json.dumps(v, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def loads(s: Optional[str], default: Any) -> Any:
    if not s:
        return default
    try:
        return json.loads(s)
    except ValueError:
        return default


class Database:
    """SQLite ファイル 1 つ。path が None ならメモリ上（テスト用。プロセスが終わると消える）"""

    def __init__(self, path: Optional[Path] = None) -> None:
        self.path = Path(path) if path else None
        self.lock = threading.RLock()
        if self.path:
            self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.path) if self.path else ":memory:", check_same_thread=False, isolation_level=None, timeout=10)
        self.conn.row_factory = sqlite3.Row
        with self.lock:
            if self.path:
                self.conn.execute("PRAGMA journal_mode=WAL")
                self.conn.execute("PRAGMA synchronous=NORMAL")
            self.conn.execute("PRAGMA busy_timeout=5000")
            self.conn.executescript(SCHEMA)
            if self.one("SELECT value FROM meta WHERE key='schema_version'") is None:
                self.conn.execute("INSERT INTO meta (key, value) VALUES ('schema_version', ?)", (str(SCHEMA_VERSION),))

    # ------------------------------------------------------------ 基本操作（すべてロックの中で）
    @contextmanager
    def tx(self) -> Iterator[sqlite3.Connection]:
        """1 つのトランザクション。中で例外が出たら巻き戻す"""
        with self.lock:
            self.conn.execute("BEGIN IMMEDIATE")
            try:
                yield self.conn
            except BaseException:
                self.conn.execute("ROLLBACK")
                raise
            else:
                self.conn.execute("COMMIT")

    def execute(self, sql: str, params: Sequence[Any] = ()) -> None:
        with self.tx() as c:
            c.execute(sql, params)

    def executemany(self, sql: str, rows: Iterable[Sequence[Any]]) -> None:
        with self.tx() as c:
            c.executemany(sql, rows)

    def query(self, sql: str, params: Sequence[Any] = ()) -> List[sqlite3.Row]:
        with self.lock:
            return self.conn.execute(sql, params).fetchall()

    def one(self, sql: str, params: Sequence[Any] = ()) -> Optional[sqlite3.Row]:
        with self.lock:
            return self.conn.execute(sql, params).fetchone()

    def count(self, table: str) -> int:
        row = self.one(f"SELECT COUNT(*) AS n FROM {table}")
        return int(row["n"]) if row else 0

    def clear(self, *tables: str) -> None:
        with self.tx() as c:
            for t in tables:
                c.execute(f"DELETE FROM {t}")

    def info(self) -> dict:
        """管理者画面向け：ファイルの場所と大きさ、表ごとの行数"""
        tables = ["accounts", "identities", "stickers", "views", "bonuses", "quiz_records", "ideas", "cards", "survey", "colab", "comments"]
        size = 0
        if self.path and self.path.exists():
            size = self.path.stat().st_size
            wal = self.path.with_name(self.path.name + "-wal")
            if wal.exists():
                size += wal.stat().st_size
        return {"path": str(self.path) if self.path else "(memory)", "bytes": size, "rows": {t: self.count(t) for t in tables}}

    def close(self) -> None:
        with self.lock:
            try:
                self.conn.close()
            except sqlite3.Error:
                pass


def retire_legacy_file(path: Path) -> None:
    """SQLite に取り込んだあとの旧 JSON ファイルを ``*.migrated`` に改名して残す（二重取り込みを防ぎ、手元に控えも残す）"""
    try:
        target = path.with_name(path.name + ".migrated")
        if target.exists():
            target.unlink()
        path.rename(target)
        print(f"[oz.db] {path.name} を SQLite に取り込みました（旧ファイルは {target.name} に改名）")
    except OSError as exc:  # pragma: no cover
        print(f"[oz.db] 旧ファイルの改名に失敗: {path} ({exc})")


# ######################################################################################################################
# 第 2 部  会場の状態
#   会場の状態：WebSocket 配信ハブ・乗っ取り AI・ワールド（アバター／アカウント／チャット）・ワールドループ
#   =================================================================================================
#   節の順：
#     1. Hub            WebSocket の配信ハブ（クライアントごとの送信スレッド）
#     2. LoveMachine    セキュリティ侵害シミュレーション（乗っ取り AI の進行。World に混ぜ込む）
#     3. World          アバター・NPC・チャット・行動の実況・アカウント（別名・見た目・改善ポイント。SQLite に保存）
#     4. WorldLoop      20 回/秒で NPC と乗っ取り AI を進め、位置とイベントを配信するスレッド
# ######################################################################################################################
# ==============================================================================================================
# ■ WebSocket 配信ハブ
#   WebSocket 配信ハブ
#   ==================
#   接続中のクライアントごとに送信キューと書き込みスレッドを持ち、ソケットへ書くのはそのスレッドだけにする。
#   （simple-websocket の send() は部分送信の可能性があり、複数スレッドから書くとフレームが壊れるため）
# ==============================================================================================================
def send_frame(ws, data: str) -> None:
    """WebSocket フレームを確実に送り切る（sendall）。内部構造が変わっていたら通常の送信にフォールバック。"""
    try:
        from wsproto.events import TextMessage  # simple-websocket の依存
        out = ws.ws.send(TextMessage(data=data))
        ws.sock.sendall(out)
    except AttributeError:
        ws.send(data)


class Client:
    def __init__(self, aid: str, ws, on_dead) -> None:
        self.aid = aid
        self.ws = ws
        self.on_dead = on_dead
        self.q: "queue.Queue[Optional[str]]" = queue.Queue(maxsize=300)
        self.alive = True
        self.thread = threading.Thread(target=self._writer, name=f"oz-ws-{aid}", daemon=True)
        self.thread.start()

    def put(self, data: str) -> None:
        if not self.alive:
            return
        try:
            self.q.put_nowait(data)
        except queue.Full:  # 詰まっているクライアント：古いメッセージを捨てて最新を入れる
            try:
                self.q.get_nowait()
            except queue.Empty:
                pass
            try:
                self.q.put_nowait(data)
            except queue.Full:
                pass

    def close(self) -> None:
        self.alive = False
        try:
            self.q.put_nowait(None)
        except queue.Full:
            pass
        # 送信中のフレームが終わるのを少し待ってから切断する（close フレームと混ざって壊れたフレームにならないように）
        if threading.current_thread() is not self.thread:
            self.thread.join(timeout=0.5)

    def _writer(self) -> None:
        while self.alive:
            data = self.q.get()
            if data is None or not self.alive:
                break
            try:
                send_frame(self.ws, data)
            except Exception:
                self.alive = False
                self.on_dead(self.aid)
                break


class Hub:
    def __init__(self) -> None:
        self.clients: Dict[str, Client] = {}
        self.lock = threading.Lock()

    def add(self, aid: str, ws) -> None:
        with self.lock:
            self.clients[aid] = Client(aid, ws, self.remove)

    def remove(self, aid: str) -> None:
        with self.lock:
            c = self.clients.pop(aid, None)
        if c is not None:
            c.close()

    def count(self) -> int:
        return len(self.clients)

    def send(self, aid: str, msg: dict) -> None:
        with self.lock:
            c = self.clients.get(aid)
        if c is not None:
            c.put(json.dumps(msg, ensure_ascii=False))

    def broadcast(self, msg: dict) -> None:
        with self.lock:
            items = list(self.clients.values())
        if not items:
            return
        data = json.dumps(msg, ensure_ascii=False)
        for c in items:
            c.put(data)

    def broadcast_all(self, msgs: List[dict]) -> None:
        """"_to" が付いたメッセージはその人にだけ送る"""
        for m in msgs:
            to = m.pop("_to", None) if isinstance(m, dict) else None
            if to:
                self.send(to, m)
            else:
                self.broadcast(m)


# ==============================================================================================================
# ■ セキュリティ侵害シミュレーション（乗っ取り AI）
#   セキュリティ侵害シミュレーション（乗っ取り AI）
#   ================================================
#   会場を襲う AI「ラブマシーン」（名前は管理者設定 security.villain）の状態が LoveMachine、
#   乗っ取り・接触クイズ・偽の通知・なりすまし・ポイント流出・ふりかえりの進行が SecurityMixin。
#   SecurityMixin は World に混ぜ込んで使う（アバター・アカウント・チャット・乱数・ログは World のものを self 経由で使う）。
# ==============================================================================================================
class LoveMachine:
    """会場を襲う乗っ取り AI（既定名「ラブマシーン」）。偽の通知と使い回しのパスワードからアカウントを乗っ取り、取り込んだ人で巨大化する。"""

    def __init__(self) -> None:
        self.active = False
        self.started_at = 0.0
        self.ends_at = 0.0
        self.max_hp = 100
        self.hp = 100
        self.x, self.y, self.z = 0.0, 1800.0, 0.0
        self.hijacked: List[str] = []      # 取り込まれたアバター（NPC と参加者）
        self.players: List[str] = []       # そのうち参加者
        self.immune: Set[str] = set()      # 対策済み（復旧した・ドリルに正解した）アカウント。もう乗っ取られない
        self.stolen: Dict[str, int] = {}   # 流出した改善ポイント（アカウント → 量）。終了時に戻す
        self.drilled: Dict[str, Set[int]] = {}   # アカウント → 出題済みのセキュリティクイズ（同じ問題を続けて出さない）
        self.freed = 0
        self.players_total = 0
        self.phish_clicks = 0
        self.reports = 0
        self.drills_ok = 0
        self.drills_ng = 0
        self.fakes = 0
        self.next_hijack = 0.0
        self.next_taunt = 0.0
        self.next_spread = 0.0
        self.next_drain = 0.0
        self.next_fake = 0.0
        self.next_phish = 0.0
        self.target: Optional[Tuple[float, float, float]] = None
        self.last_result: Optional[dict] = None
        self.contact_cd: Dict[str, float] = {}   # アカウント → この時刻までは接触クイズを出さない（正解のごほうび）
        self.quiz: Dict[str, dict] = {}          # アバターID → 出題中の接触クイズ {qid, perm, deadline}
        self.hijacked_at: Dict[str, float] = {}  # アバターID → 乗っ取られた時刻（拘束時間の計算用）
        self.contacts = 0

    def public(self) -> dict:
        now = time.time()
        return {
            "active": self.active, "hp": self.hp, "max_hp": self.max_hp,
            "x": round(self.x), "y": round(self.y), "z": round(self.z),
            "hijacked": len(self.hijacked), "players": len(self.players), "freed": self.freed,
            "stolen": sum(self.stolen.values()), "phish_clicks": self.phish_clicks, "reports": self.reports, "contacts": self.contacts,
            "remaining": max(0, int(self.ends_at - now)) if self.active else 0,
            "duration": int(self.ends_at - self.started_at) if self.active else 0,
            "last_result": self.last_result,
        }


class SecurityMixin:
    """World に混ぜ込む。self.lm / avatars / accounts / chat / rng / settings / zones / roster_dirty と
    account() / avatar_of_account() / _log() は World のもの"""

    # ------------------------------------------------------------ 設定・状態
    def villain(self) -> str:
        return str(cfg(self.settings, "security", "villain", "ラブマシーン") or "").strip() or "ラブマシーン"

    def _sec(self, key: str, default=True):
        return cfg(self.settings, "security", key, default)

    def _points_on(self) -> bool:
        return bool(cfg(self.settings, "features", "points", True))

    def _pts(self) -> int:
        """セキュリティ行動の配点（ポイント機能が OFF なら 0）"""
        return int(cfg(self.settings, "points", "security", 15)) if self._points_on() else 0

    def _sec_texts(self) -> Dict[str, str]:
        """セキュリティ設定の文字列項目をすべて（ふりかえり画面はこの文言で描く）"""
        try:
            sec = dict(self.settings.section("security")) if self.settings is not None else {}
        except Exception:
            sec = {}
        return {k: str(v) for k, v in sec.items() if isinstance(v, str)}

    # ------------------------------------------------------------ 攻撃の開始・乗っ取り・復旧
    def lm_attack(self, duration: int = 420, hp: Optional[int] = None) -> List[dict]:
        if self.lm.active:
            return []
        now = time.time()
        self.lm = lm = LoveMachine()  # 前回の記録を消して新しく始める
        lm.active = True
        lm.started_at = now
        lm.ends_at = now + clamp(duration, 60, 1800)
        lm.max_hp = int(hp or cfg(self.settings, "lm", "hp", 100))
        lm.hp = lm.max_hp
        lm.x, lm.y, lm.z = 0.0, 1900.0, 0.0
        lm.target = (0.0, 380.0, 0.0)
        lm.next_hijack = now + 4.0
        lm.next_taunt = now + 6.0
        lm.next_phish = now + 12.0
        lm.next_spread = now + 30.0
        lm.next_drain = now + 8.0
        lm.next_fake = now + 20.0
        v = self.villain()
        text = f"緊急事態：アカウントを乗っ取る AI『{v}』が会場に侵入。偽の通知と使い回しのパスワードから、参加者のアカウントを次々に乗っ取り始めました。"
        self._log("lm_start", text)
        return [
            {"t": "event", "kind": "lm_start", "text": text, "lm": lm.public()},
            self._lm_chat(f"こんにちは。ボク、{v}。みんなのアカウント、もらっていくね。"),
        ]

    def hijack_player(self, aid: str, reason: str) -> List[dict]:
        """参加者のアカウントを乗っ取る。戻り値：全員向けイベントと、本人向け（"_to" 付き）の知らせ"""
        lm = self.lm
        av = self.avatars.get(aid)
        if av is None or av.npc or av.hijacked or not lm.active or av.acc_key in lm.immune:
            return []
        av.hijacked = True
        lm.hijacked.append(aid)
        lm.players.append(aid)
        lm.players_total += 1
        self.roster_dirty = True
        lm.hijacked_at[aid] = time.time()
        lm.quiz.pop(aid, None)
        secs = self.hijack_seconds()
        why = {"phish": "偽の通知をクリックしたため", "spread": "使い回しのパスワードから",
               "contact": "セキュリティクイズで危険な対応を選んだため", "contact_timeout": "接触されたのにセキュリティクイズに答えなかったため"}.get(reason, "")
        text = f"{av.name} のアカウントが乗っ取られました（{why}）！"
        self._log("lm_hijack", text)
        private = {"_to": aid, "t": "hijacked", "reason": reason, "seconds": secs, "lesson": self.lesson(),
                   "text": f"あなたのアカウントは {self.villain()} に乗っ取られました（{why}）。{secs} 秒間は {self.villain()} から離れられず、操作もできません。"
                           f"あなたの名前で勝手に発言され、改善ポイントが流出していきます。時間が来たら、セキュリティで大事なことを確認して解放されます。"}
        return [{"t": "event", "kind": "lm_hijack", "text": text, "id": aid, "player": True, "lm": lm.public()}, private]

    def recover_player(self, aid: str, how: str) -> List[dict]:
        lm = self.lm
        av = self.avatars.get(aid)
        if av is None or not av.hijacked:
            return []
        av.hijacked = False
        for lst in (lm.hijacked, lm.players):
            if aid in lst:
                lst.remove(aid)
        lm.immune.add(av.acc_key)
        lm.freed += 1
        self.roster_dirty = True
        text = f"{av.name} が{how}でアカウントを取り戻しました！"
        self._log("lm_recover", text)
        return [{"t": "event", "kind": "lm_recover", "text": text, "id": aid, "lm": lm.public()},
                {"_to": aid, "t": "recovered", "text": f"復旧しました。パスワードを変えて {self.villain()} を締め出し、二要素認証で守られた状態です。もう乗っ取られません。"}]

    def hijack_seconds(self) -> int:
        """乗っ取られてから解放できるようになるまでの拘束時間（秒。管理者設定 security.hijack_seconds）"""
        return int(clamp(int(self._sec("hijack_seconds", 100) or 100), 10, 3600))

    def lesson(self) -> Dict[str, object]:
        """解放のときに見せる「セキュリティで大事なこと」（文面は管理者設定 security.lesson_*）"""
        return {"seconds": self.hijack_seconds(), **{k: v for k, v in self._sec_texts().items() if k.startswith("lesson_")}}

    def release_player(self, aid: str) -> Tuple[bool, object]:
        """拘束時間が過ぎた参加者が「理解しました」を押して解放される。戻り値：(解放したか, 配信メッセージ一覧 or 断りの文)"""
        lm = self.lm
        av = self.avatars.get(aid)
        if av is None or not av.hijacked:
            return False, "いまは乗っ取られていません。"
        left = lm.hijacked_at.get(aid, 0) + self.hijack_seconds() - time.time()
        if left > 0:
            return False, f"解放まであと {int(math.ceil(left))} 秒。"
        lm.hijacked_at.pop(aid, None)
        return True, self.recover_player(aid, "セキュリティの確認（理解しました）")

    # ------------------------------------------------------------ 接触クイズ：近づかれたらセキュリティクイズ。正解なら乗っ取られない
    def _pick_question(self, acc: str) -> dict:
        lm = self.lm
        done = lm.drilled.setdefault(acc, set())
        remaining = [i for i in range(len(SECURITY_QUESTIONS)) if i not in done] or list(range(len(SECURITY_QUESTIONS)))
        i = self.rng.choice(remaining)
        perm = list(range(len(SECURITY_QUESTIONS[i]["choices"])))
        self.rng.shuffle(perm)
        return {"qid": i, "perm": perm}

    def lm_contact(self, aid: str, now: Optional[float] = None) -> List[dict]:
        """乗っ取り AI が参加者に接触した：セキュリティクイズを出す（制限時間内に正解すれば乗っ取られない。答えなければ乗っ取られる）"""
        lm = self.lm
        av = self.avatars.get(aid)
        now = now or time.time()
        if (av is None or av.npc or av.hijacked or not lm.active or av.acc_key in lm.immune or aid in lm.quiz
                or lm.contact_cd.get(av.acc_key, 0) > now):
            return []
        secs = int(clamp(int(self._sec("contact_seconds", 25) or 25), 10, 120))
        cur = self._pick_question(av.acc_key)
        lm.quiz[aid] = {**cur, "deadline": now + secs}
        lm.contacts += 1
        q = SECURITY_QUESTIONS[cur["qid"]]
        text = f"{self.villain()} が {av.name} に接触！ セキュリティクイズが出題されました。"
        self._log("lm_contact", text)
        return [{"t": "event", "kind": "lm_contact", "text": text, "id": aid, "lm": lm.public()},
                {"_to": aid, "t": "lm_contact", "seconds": secs, "points": self._pts(),
                 "question": {"qid": cur["qid"], "q": q["q"], "choices": [q["choices"][j] for j in cur["perm"]]},
                 "text": f"{self.villain()} に接触されました！ {secs} 秒以内に正しい対応を選ぶと乗っ取られません。答えないと乗っ取られます。"}]

    def contact_answer(self, aid: str, qid: int, choice: int) -> Tuple[Optional[dict], List[dict]]:
        lm = self.lm
        av = self.avatars.get(aid)
        cur = lm.quiz.pop(aid, None)
        if av is None or cur is None or cur["qid"] != qid or not 0 <= qid < len(SECURITY_QUESTIONS):
            return None, []
        q = SECURITY_QUESTIONS[qid]
        perm = cur["perm"]
        lm.drilled.setdefault(av.acc_key, set()).add(qid)
        orig = perm[choice] if 0 <= int(choice) < len(perm) else -1
        correct = orig == int(q["answer"])
        out = {"correct": correct, "answer": perm.index(q["answer"]), "answer_text": q["choices"][q["answer"]], "exp": q.get("exp", ""),
               "points": 0, "hijacked": False, "damage": 0}
        msgs: List[dict] = []
        if correct:
            lm.drills_ok += 1
            pts = self._pts()
            self.account(aid)["points"] += pts
            out["points"] = pts
            lm.contact_cd[av.acc_key] = time.time() + int(clamp(int(self._sec("safe_seconds", 90) or 90), 10, 3600))
            text = f"{av.name} が {self.villain()} のセキュリティクイズに正解！ 乗っ取りを防ぎました。"
            self._log("lm_defend", text)
            msgs.append({"t": "event", "kind": "lm_defend", "text": text, "id": aid, "lm": lm.public()})
            if lm.active:
                msgs += self.lm_damage(12, "contact", aid)
                out["damage"] = 12
        else:
            lm.drills_ng += 1
            m = self.hijack_player(aid, "contact")
            if m:
                out["hijacked"] = True
                msgs += m
        return out, msgs

    # ------------------------------------------------------------ 偽の通知
    def phish_click(self, aid: str) -> List[dict]:
        if not self.lm.active:
            return []
        self.lm.phish_clicks += 1
        return self.hijack_player(aid, "phish")

    def report_phish(self, aid: str) -> Tuple[int, List[dict]]:
        if not self.lm.active:
            return 0, []
        self.lm.reports += 1
        pts = self._pts()
        self.account(aid)["points"] += pts
        return pts, self.lm_damage(8, "report", aid)

    # ------------------------------------------------------------ 被害・終了・ふりかえり
    def lm_damage(self, amount: int, source: str, by: Optional[str]) -> List[dict]:
        lm = self.lm
        if not lm.active or amount <= 0:
            return []
        amount = int(amount)
        lm.hp = max(0, lm.hp - amount)
        # ダメージで解放されるのは NPC。参加者は自分で正しい対応をとって取り戻す
        npc_ids = [i for i in lm.hijacked if i not in lm.players]
        restored: List[str] = []
        for rid in npc_ids[:min(len(npc_ids), max(1, round(amount / 5)))]:
            lm.hijacked.remove(rid)
            av = self.avatars.get(rid)
            if av is not None:
                av.hijacked = False
                av.target = None
            restored.append(rid)
        lm.freed += len(restored)
        if restored:
            self.roster_dirty = True
        who = self.avatars.get(by).name if by and by in self.avatars else "誰か"
        if by:
            acc = self.account(by)
            acc["stats"]["freed"] += len(restored)
            acc["stats"]["lm_damage"] += amount
        label = LM_DAMAGE_LABELS.get(source, source)
        text = f"{who} が{label}で {self.villain()} に {amount} ダメージ！ {len(restored)} 人を解放。"
        self._log("lm_damage", text)
        msgs = [{"t": "event", "kind": "lm_damage", "text": text, "amount": amount, "freed": len(restored),
                 "by": by, "lm": lm.public()}]
        if lm.hp <= 0:
            msgs += self._lm_end(victory=True, by=who)
        return msgs

    def lm_restore(self) -> List[dict]:
        if not self.lm.active:
            return []
        return self._lm_end(victory=True, by="セキュリティ本部（管理者権限）")

    def _lm_end(self, victory: bool, by: str = "") -> List[dict]:
        lm = self.lm
        v = self.villain()
        now = time.time()
        lm.active = False
        msgs: List[dict] = []
        n_total, n_players = len(lm.hijacked), len(lm.players)
        for rid in lm.hijacked:
            av = self.avatars.get(rid)
            if av is not None:
                av.hijacked = False
                av.target = None
        # 流出したポイントを戻す（本物の攻撃なら戻らない、ということを伝える）
        restored_pts = 0
        for key, pts in lm.stolen.items():
            acc = self.accounts.get(key)
            if acc is None:
                continue
            acc["points"] += pts
            restored_pts += pts
            av = self.avatar_of_account(key)
            if av is not None:
                msgs.append({"_to": av.id, "t": "account", "account": dict(acc), "text": f"流出していた改善ポイント {pts} が戻りました（本物の攻撃なら戻りません）"})
        for aid in lm.players:
            msgs.append({"_to": aid, "t": "recovered", "text": "シミュレーション終了。アカウントを復旧しました。"})
        lm.hijacked = []
        lm.players = []
        lm.quiz.clear()
        lm.hijacked_at.clear()
        self.roster_dirty = True
        if victory:
            text = f"{v} は締め出されました。{by} をはじめ、みんなのセキュリティ対応で会場は復旧。乗っ取られていた {n_total} 人のアカウントも取り戻しました。"
        else:
            text = f"時間切れ——{v} に会場の主導権を握られました。シミュレーションを終了し、会場を復旧します。"
        debrief = {
            "victory": victory, "villain": v, "duration": int(now - lm.started_at),
            "players_hijacked": lm.players_total, "hijacked_at_end": n_total, "players_at_end": n_players,
            "phish_clicks": lm.phish_clicks, "reports": lm.reports, "drills_ok": lm.drills_ok, "drills_ng": lm.drills_ng,
            "stolen": restored_pts, "fakes": lm.fakes, "freed": lm.freed, "contacts": lm.contacts,
            "texts": self._sec_texts(),
        }
        lm.last_result = {"victory": victory, "text": text, "freed": lm.freed, "at": now, "debrief": debrief}
        self._log("lm_end", text)
        msgs.append({"t": "event", "kind": "lm_end", "victory": victory, "text": text, "lm": lm.public(), "debrief": debrief})
        return msgs

    def _lm_chat(self, text: str) -> dict:
        msg = {"t": "chat", "id": "lovemachine", "from": self.villain(), "color": "#2d1b4e", "text": text, "npc": True, "lm": True,
               "ts": time.time()}
        self.chat.append(msg)
        return msg

    # ------------------------------------------------------------ 毎フレームの進行
    def _tick_lm(self, dt: float, now: float) -> List[dict]:
        lm = self.lm
        if now >= lm.ends_at:
            return self._lm_end(victory=False)
        msgs: List[dict] = []
        # 本体の移動：まだ乗っ取っていない参加者（対策済み・正解したばかりの人は除く）を優先して近づく。接触したらセキュリティクイズ
        if lm.target is None or math.dist(lm.target, (lm.x, lm.y, lm.z)) < 30:
            cands = [a for a in self.avatars.values() if not a.npc and not a.hijacked and a.acc_key not in lm.immune and lm.contact_cd.get(a.acc_key, 0) <= now]
            players = cands or [a for a in self.avatars.values() if not a.npc]
            if players and self.rng.random() < (0.8 if cands else 0.5):
                p = self.rng.choice(players)
                lm.target = clamp3(p.x + self.rng.uniform(-120, 120), p.y + self.rng.uniform(80, 180),
                                   p.z + self.rng.uniform(-120, 120), 400)
            else:
                z = self.rng.choice(self.zones)
                lm.target = (float(z["x"]), float(z["y"]) + 260.0, float(z["z"]))
        tx, ty, tz = lm.target
        dx, dy, dz = tx - lm.x, ty - lm.y, tz - lm.z
        d = math.sqrt(dx * dx + dy * dy + dz * dz)
        spd = 300.0 if lm.y > 900 else 120.0
        if d > 1:
            step = min(d, spd * dt)
            lm.x += dx / d * step
            lm.y += dy / d * step
            lm.z += dz / d * step
        # 接触：近くにいる参加者にセキュリティクイズ。制限時間内に答えなければ乗っ取られる
        for a in list(self.avatars.values()):
            if a.npc or a.hijacked or a.id in lm.quiz:
                continue
            if math.dist((a.x, a.y, a.z), (lm.x, lm.y, lm.z)) < 420:
                msgs += self.lm_contact(a.id, now)
        for aid, cur in list(lm.quiz.items()):
            if now >= cur["deadline"]:
                lm.quiz.pop(aid, None)
                msgs += self.hijack_player(aid, "contact_timeout")
        # NPC の乗っ取り
        if now >= lm.next_hijack:
            lm.next_hijack = now + self.rng.uniform(3.5, 6.0)
            cands = [a for a in self.avatars.values() if a.npc and not a.hijacked]
            if cands:
                victim = self.rng.choice(cands)
                victim.hijacked = True
                victim.target = None
                lm.hijacked.append(victim.id)
                self.roster_dirty = True
                text = f"{victim.name} のアカウントが乗っ取られました！（計 {len(lm.hijacked)} 人）"
                self._log("lm_hijack", text)
                msgs.append({"t": "event", "kind": "lm_hijack", "text": text, "id": victim.id, "lm": lm.public()})
        # 参加者への拡散（使い回しのパスワード）：いきなり乗っ取るのではなく、その人をねらって近づき、接触クイズを出す
        if self._sec("spread") and now >= lm.next_spread:
            lm.next_spread = now + self.rng.uniform(25.0, 40.0)
            cands = [a for a in self.avatars.values() if not a.npc and not a.hijacked and a.acc_key not in lm.immune and lm.contact_cd.get(a.acc_key, 0) <= now]
            if cands:
                p = self.rng.choice(cands)
                lm.target = clamp3(p.x, p.y + 120.0, p.z, 400)
        # 乗っ取られた参加者から改善ポイントが流出する
        if self._sec("drain") and self._points_on() and now >= lm.next_drain:
            lm.next_drain = now + 8.0
            for aid in list(lm.players):
                av = self.avatars.get(aid)
                if av is None:
                    continue
                acc = self.account(aid)
                take = min(acc["points"], max(5, acc["points"] // 10)) if acc["points"] > 0 else 0
                if take <= 0:
                    continue
                acc["points"] -= take
                lm.stolen[av.acc_key] = lm.stolen.get(av.acc_key, 0) + take
                msgs.append({"_to": aid, "t": "account", "account": dict(acc), "text": f"改善ポイントが流出しています（-{take}）", "stolen": lm.stolen[av.acc_key]})
        # 乗っ取った参加者の名前で勝手に発言（なりすまし）
        if self._sec("impersonate") and now >= lm.next_fake and lm.players:
            lm.next_fake = now + self.rng.uniform(18.0, 30.0)
            av = self.avatars.get(self.rng.choice(lm.players))
            if av is not None:
                lm.fakes += 1
                msg = {"t": "chat", "id": av.id, "from": av.name, "color": av.color, "text": self.rng.choice(IMPERSONATION_LINES),
                       "npc": False, "lm_fake": True, "ts": now}
                self.chat.append(msg)
                msgs.append(msg)
        # 偽の通知（フィッシング）
        if self._sec("phishing") and now >= lm.next_phish:
            lm.next_phish = now + self.rng.uniform(60.0, 90.0)
            msgs.append({"t": "event", "kind": "phish", "title": str(self._sec("phish_title", "") or ""), "text": str(self._sec("phish_text", "") or ""), "ts": now})
        # つぶやき
        if now >= lm.next_taunt:
            lm.next_taunt = now + self.rng.uniform(15.0, 30.0)
            msgs.append(self._lm_chat(self.rng.choice(LM_TAUNTS)))
        return msgs


# ==============================================================================================================
# ■ ワールド（アバター・NPC・チャット・アカウント）
#   OZ ワールドの状態管理（3D）
#   ==========================
#   アバター（ユーザー／NPC）・チャット・アカウント（改善ポイント／交換所）をひとつのインメモリ状態として扱う。
#   会場の形（大きさ・ゲート・ゾーン）と固定の文言・アイテム表は第 1 部にある。乗っ取り AI の進行は上の LoveMachine と SecurityMixin（World に混ぜ込む）。
# ==============================================================================================================
RESERVED_ALIASES = ("ラブマシーン", "ムダマシーン", "事務局", "管理者", "運営", "admin", "oz")
AVATAR_KEYS = ("shape", "color", "color2", "eyes", "mouth", "pattern", "body")  # 最初の入場で決めたらアカウントに固定される見た目


def no_equip() -> Dict[str, Optional[str]]:
    """何も装備していない状態（頭・顔・からだ）"""
    return {s: None for s in SLOTS}


# ----------------------------------------------------------------- アバター
class Avatar:
    def __init__(self, aid: str, name: str, shape: str, color: str, color2: str, eyes: str, mouth: str,
                 pattern: str, x: float, y: float, z: float, npc: bool = False, body: str = "chibi"):
        self.id = aid
        self.body = body
        self.acc_key = aid  # アカウントのキー（ログイン利用者は社員IDのハッシュ、NPC は自分のID）
        self.name = name
        self.shape = shape
        self.color = color
        self.color2 = color2
        self.eyes = eyes
        self.mouth = mouth
        self.pattern = pattern
        self.x = float(x)
        self.y = float(y)
        self.z = float(z)
        self.npc = npc
        self.equipped: Dict[str, Optional[str]] = no_equip()
        self.outfit: Optional[str] = None  # 映画にちなんだ特別な衣装（kazma / kimono / kenji / sakuma）
        self.hijacked = False
        self.home = (float(x), float(y), float(z))
        self.target: Optional[Tuple[float, float, float]] = None
        self.pause_until = 0.0
        self.speed = 55.0
        self.orbit = random.random() * math.tau
        self.last_seen = time.time()

    def public(self) -> dict:
        return {
            "id": self.id, "name": self.name, "shape": self.shape, "color": self.color, "color2": self.color2,
            "eyes": self.eyes, "mouth": self.mouth, "pattern": self.pattern,
            "equipped": dict(self.equipped), "npc": self.npc, "hijacked": self.hijacked, "outfit": self.outfit,
            "body": self.body,
            "x": round(self.x), "y": round(self.y), "z": round(self.z),
        }


# ----------------------------------------------------------------- ワールド
class World(SecurityMixin):
    """会場のインメモリ状態。乗っ取り AI の進行（lm_attack など）は上の SecurityMixin から混ぜ込む"""

    def __init__(self, settings=None, db: Optional[Database] = None, store: Optional[Path] = None) -> None:
        self.settings = settings
        self.db = db                                            # アカウントの保存先（SQLite の accounts 表）。None なら保存しない（テスト用）
        self.legacy_store = Path(store) if store else None      # 2026-12 までの data/accounts.json（初回に SQLite へ取り込む）
        self._saved: Dict[str, str] = {}                        # acc → 最後に書いた内容（変わった分だけ書く）
        self._next_save = 0.0
        self.zones = zones_list(self._features())
        self.started = time.time()
        self.rng = random.Random()
        self.avatars: Dict[str, Avatar] = {}
        self.accounts: Dict[str, dict] = {}
        self.acc_of: Dict[str, str] = {}  # アバターID → アカウントキー
        self.chat: Deque[dict] = deque(maxlen=60)
        self.feed: Deque[dict] = deque(maxlen=80)                 # 行動の実況（「●●が、○○しました」）。新しく入った人にも直近を見せる
        self._last_act: Dict[str, Tuple[str, float]] = {}          # 実況の重複よけ：aid → (直近の文, 時刻)
        self._last_client_act: Dict[str, float] = {}               # クライアント発の通知（移動・画面を開く）の連打よけ：aid → 時刻
        self.events: Deque[dict] = deque(maxlen=40)
        self.lm = LoveMachine()
        self.roster_dirty = True
        self.next_npc_chat = time.time() + 4.0
        self.total_accounts = 1_000_000_000  # 「10億人」の世界観用の飾り数値
        self.npc_count = int(cfg(settings, "world", "npc_count", 48))
        self._make_npcs(self.npc_count)
        self._make_residents()
        self._load_accounts()

    # ------------------------------------------------------------ アカウントの保存（再起動しても別名・見た目・ポイントが残る）
    @staticmethod
    def _clean_account(key: str, acc: dict) -> dict:
        eq = acc.get("equipped") if isinstance(acc.get("equipped"), dict) else {}
        return {
            "id": str(key), "points": int(acc.get("points", 0) or 0), "inventory": [str(i) for i in (acc.get("inventory") or [])],
            "alias": acc.get("alias") or None, "avatar": acc.get("avatar") if isinstance(acc.get("avatar"), dict) else None,
            "equipped": {s: eq.get(s) for s in SLOTS},
            "stats": dict(acc.get("stats") or {"freed": 0, "lm_damage": 0}), "created": float(acc.get("created") or time.time()),
        }

    def _load_accounts(self) -> None:
        """SQLite の accounts 表から読む。表が空で旧 accounts.json が残っていれば取り込み、旧ファイルは *.migrated に改名する"""
        if self.db is None:
            return
        for r in self.db.query("SELECT * FROM accounts"):
            self.accounts[r["acc"]] = self._clean_account(r["acc"], {
                "points": r["points"], "inventory": loads(r["inventory"], []), "alias": r["alias"], "avatar": loads(r["avatar"], None),
                "equipped": loads(r["equipped"], {}), "stats": loads(r["stats"], {}), "created": r["created"]})
        if not self.accounts and self.legacy_store and self.legacy_store.exists():
            try:
                data = json.loads(self.legacy_store.read_text(encoding="utf-8"))
            except (OSError, ValueError) as exc:
                print(f"[oz.world] 旧ファイルを読めません（取り込みません）: {self.legacy_store} ({exc})")
                data = None
            if isinstance(data, dict):
                for key, acc in (data.get("accounts") or {}).items():
                    if isinstance(acc, dict):
                        self.accounts[str(key)] = self._clean_account(str(key), acc)
                self.save_accounts(force=True)
                retire_legacy_file(self.legacy_store)
        self._saved = {k: dumps(v) for k, v in self.accounts.items()}

    def save_accounts(self, force: bool = False) -> None:
        """変わったアカウントだけ SQLite に書く（tick から 5 秒おきに呼ばれる）。社員IDは含まない：ハッシュ化したキーと別名・見た目・ポイントだけ"""
        if self.db is None:
            return
        now = time.time()
        if not force and now < self._next_save:
            return
        self._next_save = now + 5.0
        current = {k: dumps(a) for k, a in self.accounts.items()}
        changed = [(k, self.accounts[k]) for k, j in current.items() if self._saved.get(k) != j]
        gone = [k for k in self._saved if k not in current]
        if not changed and not gone:
            return
        try:
            with self.db.tx() as c:
                c.executemany("INSERT OR REPLACE INTO accounts (acc, alias, avatar, points, inventory, equipped, stats, created) VALUES (?,?,?,?,?,?,?,?)",
                              [(k, a.get("alias"), dumps(a["avatar"]) if a.get("avatar") else None, int(a.get("points", 0) or 0), dumps(list(a.get("inventory") or [])),
                                dumps(dict(a.get("equipped") or {})), dumps(dict(a.get("stats") or {})), float(a.get("created") or now)) for k, a in changed])
                c.executemany("DELETE FROM accounts WHERE acc = ?", [(k,) for k in gone])
            self._saved = current
        except sqlite3.Error as exc:
            print(f"[oz.world] アカウントの保存に失敗: {exc}")

    # ------------------------------------------------------------ 設定・形
    def _features(self) -> dict:
        try:
            return dict(self.settings.section("features")) if self.settings is not None else {}
        except Exception:
            return {}

    def refresh_zones(self) -> List[dict]:
        self.zones = zones_list(self._features())
        return self.zones

    def spawn_point(self) -> Tuple[float, float, float]:
        base = SPAWN if cfg(self.settings, "features", "gate", True) else PLAZA_SPAWN
        return (base[0] + self.rng.uniform(-90, 90), base[1] + self.rng.uniform(-10, 10), base[2] + self.rng.uniform(-60, 60))

    # ------------------------------------------------------------ NPC 生成
    def _make_npcs(self, n: int) -> None:
        names = list(NPC_NAMES)
        self.rng.shuffle(names)
        zone_anchors = [(z["x"], z["y"], z["z"], z["r"]) for z in self.zones if z["id"] != "plaza"]
        rings = ring_anchors()
        plaza = (PLAZA_SPAWN[0], PLAZA_SPAWN[1], PLAZA_SPAWN[2], 600)
        for i in range(max(0, n)):
            name = names[i % len(names)] + ("" if i < len(names) else f"{i // len(names) + 1}")
            roll = self.rng.random()
            if roll < 0.5 and rings:
                zx, zy, zz, zr = self.rng.choice(rings)
            elif roll < 0.8 and zone_anchors:
                zx, zy, zz, zr = self.rng.choice(zone_anchors)
            else:
                zx, zy, zz, zr = plaza
            ang = self.rng.random() * math.tau
            rad = self.rng.random() * zr * 1.1 + 60
            x, y, z = clamp3(zx + math.cos(ang) * rad, zy + self.rng.uniform(-120, 200), zz + math.sin(ang) * rad, 120)
            av = Avatar(
                aid=f"npc-{i:02d}", name=name,
                shape=self.rng.choice(SHAPES), color=self.rng.choice(COLORS[:-2]),
                color2=self.rng.choice(COLORS), eyes=self.rng.choice(EYES), mouth=self.rng.choice(MOUTHS),
                pattern=self.rng.choice(PATTERNS), x=x, y=y, z=z, npc=True, body=self.rng.choice(BODIES),
            )
            if self.rng.random() < 0.45:
                it = self.rng.choice(SHOP_ITEMS)
                av.equipped[it["slot"]] = it["id"]
            av.speed = 35 + self.rng.random() * 50
            self.avatars[av.id] = av

    def set_npc_count(self, n: int) -> None:
        """管理者設定：一般 NPC の人数を変える（映画にちなんだ住人は残す）"""
        n = max(0, min(120, int(n)))
        for aid in [a for a in self.avatars if a.startswith("npc-") and a[4:].isdigit()]:
            if aid in self.lm.hijacked:
                self.lm.hijacked.remove(aid)
            del self.avatars[aid]
        self.npc_count = n
        self._make_npcs(n)
        self.roster_dirty = True

    def _make_residents(self) -> None:
        # 映画にちなんだ住人たち（ゾーンが OFF でも既定の位置に立つ）
        zone = {z["id"]: z for z in ZONES}
        lounge, quiz, security = zone["lounge"], zone["quiz"], zone["security"]
        kz = Avatar("npc-kazma", "キング・カズマ", "bunny", "#ffffff", "#1e2a5a", "line", "flat", "none",
                    lounge["x"], lounge["y"] + 120, lounge["z"] + 120, npc=True)  # ラウンジの主
        kz.outfit = "kazma"
        kz.speed = 110
        kenji = Avatar("npc-kenji", "ケンジ", "squirrel", "#f2dcbd", "#8a5a2b", "dot", "o", "none",
                       security["x"] + 120, security["y"] + 140, security["z"] + 160, npc=True)
        kenji.outfit = "kenji"
        kenji.equipped["face"] = "roundglasses"
        natsuki = Avatar("npc-natsuki", "ナツキ", "human", "#ffe3c8", "#5a3a2a", "big", "smile", "none",
                         quiz["x"] - 120, quiz["y"] + 150, quiz["z"] + 140, npc=True)
        natsuki.outfit = "kimono"
        sakuma = Avatar("npc-sakuma", "サクマ", "bird", "#ffd93d", "#ff9f43", "happy", "smile", "none",
                        security["x"] - 140, security["y"] + 120, security["z"] + 120, npc=True)
        sakuma.outfit = "sakuma"
        for av in (kz, kenji, natsuki, sakuma):
            self.avatars[av.id] = av

    # ---------------------------------------------------------- アバター
    def sanitize_avatar(self, d: dict) -> dict:
        d = d or {}

        def pick(key: str, choices: List[str], default: str) -> str:
            v = d.get(key)
            return v if isinstance(v, str) and v in choices else default

        name = str(d.get("name") or "").strip()
        name = "".join(ch for ch in name if ch.isprintable())[:16] or "ゲスト"
        return {
            "name": name,
            "shape": pick("shape", SHAPES, "round"),
            "body": pick("body", BODIES, "chibi"),
            "color": pick("color", COLORS, COLORS[0]),
            "color2": pick("color2", COLORS, COLORS[4]),
            "eyes": pick("eyes", EYES, "dot"),
            "mouth": pick("mouth", MOUTHS, "smile"),
            "pattern": pick("pattern", PATTERNS, "none"),
        }

    def account(self, aid: str) -> dict:
        """アバターID またはアカウントキーからアカウントを返す（無ければ作る）。"""
        key = self.acc_of.get(aid, aid)
        acc = self.accounts.get(key)
        if acc is None:
            acc = {
                "id": key, "points": int(cfg(self.settings, "points", "initial", 300)), "inventory": [], "alias": None,
                "equipped": no_equip(),
                "stats": {"freed": 0, "lm_damage": 0},
                "created": time.time(),
            }
            self.accounts[key] = acc
        return acc

    def alias_of(self, acc_key: str) -> str:
        """アカウントキー → 別名（まだ入場していなければ空文字）。ランキングや CSV の表示用"""
        return (self.accounts.get(acc_key) or {}).get("alias") or ""

    def avatar_of_account(self, acc_key: str) -> Optional[Avatar]:
        """そのアカウントで入場中の参加者のアバター（いなければ None）"""
        return next((a for a in self.avatars.values() if not a.npc and a.acc_key == acc_key), None)

    def is_hijacked(self, aid: str) -> bool:
        av = self.avatars.get(aid)
        return bool(av and av.hijacked)

    def alias_taken(self, name: str, acc_key: Optional[str]) -> bool:
        """別名がほかの人（入場中の参加者・以前に入場した別アカウント・NPC・予約語）に使われているか"""
        n = norm_alias(name)
        if not n:
            return False
        if n in {norm_alias(r) for r in RESERVED_ALIASES}:
            return True
        for av in self.avatars.values():
            if norm_alias(av.name) == n and (av.npc or av.acc_key != acc_key):
                return True
        for key, acc in self.accounts.items():
            if key != acc_key and norm_alias(acc.get("alias") or "") == n:
                return True
        return False

    def suggest_alias(self, name: str, acc_key: Optional[str]) -> str:
        """空いている別名の候補（「太郎」→「太郎2」…）"""
        base = self.sanitize_avatar({"name": name})["name"][:14]
        for i in range(2, 100):
            cand = f"{base}{i}"
            if not self.alias_taken(cand, acc_key):
                return cand
        return f"{base}{uuid.uuid4().hex[:3]}"

    def character(self, acc_key: Optional[str]) -> Optional[dict]:
        """そのアカウントが最初の入場で決めた別名と見た目（{name, shape, ...}）。まだ入場したことがなければ None"""
        acc = self.accounts.get(acc_key or "")
        if not acc or not acc.get("alias"):
            return None
        return dict(acc.get("avatar") or {}, name=acc["alias"])

    def reset_character(self, key: str) -> Optional[Tuple[dict, Optional[str]]]:
        """管理者：別名と見た目を消して、次の入場で作り直せるようにする（本人は変えられない）。戻り値は (アカウント, 入場中ならアバターID)"""
        acc = self.accounts.get(key)
        if acc is None:
            return None
        acc["alias"] = None
        acc.pop("avatar", None)
        av = self.avatar_of_account(key)
        return acc, (av.id if av else None)

    def join(self, d: dict, prefer_id: Optional[str], acc_key: Optional[str] = None) -> Avatar:
        clean = self.sanitize_avatar(d)
        aid = prefer_id if (prefer_id and isinstance(prefer_id, str) and prefer_id.startswith("u-")
                            and len(prefer_id) < 40) else short_id("u")
        if aid in self.avatars:  # 同じIDで二重接続 → 新しいIDにする
            aid = short_id("u")
        self.acc_of[aid] = acc_key or aid
        acc = self.account(aid)
        # 一度作ったキャラクターは変えられない：2 回目以降はアカウントに保存した別名と見た目を使う（送られてきた内容は初回だけ採用）
        if acc.get("alias"):
            clean["name"] = acc["alias"]
        if acc.get("avatar"):
            clean.update(acc["avatar"])
        else:
            acc["avatar"] = {k: clean[k] for k in AVATAR_KEYS}
        acc["alias"] = clean["name"]
        x, y, z = self.spawn_point()
        av = Avatar(aid, clean["name"], clean["shape"], clean["color"], clean["color2"], clean["eyes"],
                    clean["mouth"], clean["pattern"], x, y, z, npc=False, body=clean["body"])
        av.acc_key = acc_key or aid
        av.equipped = dict(acc["equipped"])
        self.avatars[aid] = av
        self.roster_dirty = True
        return av

    def leave(self, aid: str) -> None:
        if aid in self.avatars:
            del self.avatars[aid]
            self.roster_dirty = True
        for lst in (self.lm.hijacked, self.lm.players):
            if aid in lst:
                lst.remove(aid)
        self.acc_of.pop(aid, None)
        self._last_act.pop(aid, None)
        self._last_client_act.pop(aid, None)

    def set_pos(self, aid: str, x: float, y: float, z: float) -> None:
        av = self.avatars.get(aid)
        if av is None:
            return
        av.x, av.y, av.z = clamp3(float(x), float(y), float(z))
        av.last_seen = time.time()

    # ---------------------------------------------------------- チャット
    def add_chat(self, aid: str, text: str) -> Optional[dict]:
        av = self.avatars.get(aid)
        if av is None:
            return None
        text = " ".join(str(text).split())[:max(20, int(cfg(self.settings, "limits", "chat_max", 200)))]
        if not text:
            return None
        msg = {"t": "chat", "id": av.id, "from": av.name, "color": av.color, "text": text, "npc": False, "ts": time.time()}
        self.chat.append(msg)
        return msg

    def clear_chat(self) -> None:
        self.chat.clear()
        self.feed.clear()

    def emote(self, aid: str, key: str) -> Optional[dict]:
        av = self.avatars.get(aid)
        if av is None or key not in EMOTES:
            return None
        return {"t": "emote", "id": aid, "emote": key, "ts": time.time()}

    # ---------------------------------------------------------- 行動の実況
    def activity(self, aid: str, text: str, kind: str = "", icon: str = "", min_gap: float = 0.0) -> Optional[dict]:
        """参加者の行動を「●●が、○○しました」の 1 行にして会場チャットに流す（text は「が、」の後ろ）。
        同じ人の同じ文は 60 秒間くり返さない。min_gap を渡すと（クライアント発の通知）、その人の前のクライアント発の通知から
        min_gap 秒あいていないものは捨てる（連打よけ）"""
        av = self.avatars.get(aid)
        if av is None or not text:
            return None
        now = time.time()
        last = self._last_act.get(aid)
        if last and last[0] == text and now - last[1] < 60:
            return None
        if min_gap:
            if now - self._last_client_act.get(aid, 0.0) < min_gap:
                return None
            self._last_client_act[aid] = now
        self._last_act[aid] = (text, now)
        msg = {"t": "activity", "id": av.id, "from": av.name, "color": av.color, "kind": kind, "icon": icon, "text": text, "ts": now}
        self.feed.append(msg)
        return msg

    # ----------------------------------------------------------- 管理者
    def accounts_public(self) -> List[dict]:
        """管理者画面向けの参加者一覧（別名・ポイントに、ログイン時の氏名・役割を添える）。参加者には送らない"""
        online: Dict[str, str] = {av.acc_key: av.id for av in self.avatars.values() if not av.npc}
        ids = self.identities()
        out = []
        for key, acc in self.accounts.items():
            who = ids.get(key) or {}
            out.append({"key": key, "alias": acc.get("alias"), "points": acc["points"], "created": acc.get("created"),
                        "inventory": len(acc["inventory"]), "stats": dict(acc["stats"]), "online": key in online,
                        "avatar_id": online.get(key),
                        "display_name": who.get("display_name") or "", "role": who.get("role") or "", "source": who.get("source") or "",
                        "logins": who.get("logins") or 0, "last_login": who.get("last_login")})
        return sorted(out, key=lambda a: (-int(a["online"]), -a["points"]))

    # ------------------------------------------------------------ 氏名・役割（auth.authenticate() の結果。管理者画面でだけ使う）
    def record_identity(self, key: str, info: dict) -> None:
        """ログイン成功のたびに、認証の結果（氏名・役割・source）をアカウントキーに紐づけて保存する。社員IDそのものは保存しない"""
        if self.db is None:
            return
        now = time.time()
        try:
            self.db.execute(
                "INSERT INTO identities (acc, display_name, role, source, logins, first_login, last_login) VALUES (?,?,?,?,1,?,?) "
                "ON CONFLICT(acc) DO UPDATE SET display_name=excluded.display_name, role=excluded.role, source=excluded.source, "
                "logins=identities.logins+1, last_login=excluded.last_login",
                (key, str(info.get("display_name") or ""), str(info.get("role") or ""), str(info.get("source") or ""), now, now))
        except sqlite3.Error as exc:
            print(f"[oz.world] 氏名・役割の保存に失敗: {exc}")

    def identities(self) -> Dict[str, dict]:
        """アカウントキー → {display_name, role, source, logins, last_login}"""
        if self.db is None:
            return {}
        return {r["acc"]: {"display_name": r["display_name"], "role": r["role"], "source": r["source"], "logins": r["logins"],
                           "last_login": r["last_login"]} for r in self.db.query("SELECT * FROM identities")}

    def admin_points(self, key: str, delta: int) -> Optional[Tuple[dict, Optional[str]]]:
        acc = self.accounts.get(key)
        if acc is None:
            return None
        acc["points"] = max(0, int(acc["points"]) + int(delta))
        av = self.avatar_of_account(key)
        return acc, (av.id if av else None)

    # ----------------------------------------------------------- ショップ
    def buy(self, aid: str, item_id: str) -> Tuple[bool, str]:
        acc = self.account(aid)
        item = SHOP_BY_ID.get(item_id)
        if item is None:
            return False, "そのアイテムはありません。"
        if item_id in acc["inventory"]:
            return False, "すでに持っています。"
        if acc["points"] < item["price"]:
            return False, "改善ポイントが足りません。展示パネルの閲覧・クイズ・投票で貯めましょう。"
        acc["points"] -= item["price"]
        acc["inventory"].append(item_id)
        return True, f"「{item['name']}」を購入しました！"

    def equip(self, aid: str, slot: str, item_id: Optional[str]) -> Tuple[bool, str]:
        acc = self.account(aid)
        if slot not in SLOTS:
            return False, "不正なスロットです。"
        if item_id is not None:
            item = SHOP_BY_ID.get(item_id)
            if item is None or item["slot"] != slot:
                return False, "そのアイテムは装備できません。"
            if item_id not in acc["inventory"]:
                return False, "持っていないアイテムです。"
        acc["equipped"][slot] = item_id
        av = self.avatars.get(aid)
        if av is not None:
            av.equipped[slot] = item_id
            self.roster_dirty = True
        return True, "装備を変更しました。" if item_id else "外しました。"

    # ------------------------------------------------------------- tick
    def tick(self, dt: float) -> List[dict]:
        now = time.time()
        msgs: List[dict] = []
        self._tick_npcs(dt, now)
        if now >= self.next_npc_chat and cfg(self.settings, "features", "npc_chat", True):
            msg = self._npc_chat(now)
            if msg:
                msgs.append(msg)
        if self.lm.active:
            msgs += self._tick_lm(dt, now)
        if self.roster_dirty:
            self.roster_dirty = False
            msgs.append(self.roster_msg())
        self.save_accounts()
        return msgs

    def _tick_npcs(self, dt: float, now: float) -> None:
        lm = self.lm
        for av in self.avatars.values():
            if not av.npc:
                continue
            if av.hijacked and lm.active:
                # 乗っ取り AI の周りを回る
                av.orbit += dt * 1.1
                idx = lm.hijacked.index(av.id) if av.id in lm.hijacked else 0
                r = 360 + 10 * idx
                tx = lm.x + math.cos(av.orbit) * r
                ty = lm.y + math.sin(av.orbit * 0.7 + idx) * r * 0.45
                tz = lm.z + math.sin(av.orbit) * r
                k = min(1.0, dt * 3)
                av.x += (tx - av.x) * k
                av.y += (ty - av.y) * k
                av.z += (tz - av.z) * k
                continue
            if now < av.pause_until:
                continue
            if av.target is None:
                hx, hy, hz = av.home
                rad = 480 if lm.active else 300
                av.target = clamp3(hx + self.rng.uniform(-rad, rad), hy + self.rng.uniform(-160, 200),
                                   hz + self.rng.uniform(-rad, rad), 80)
            tx, ty, tz = av.target
            dx, dy, dz = tx - av.x, ty - av.y, tz - av.z
            dist = math.sqrt(dx * dx + dy * dy + dz * dz)
            spd = av.speed * (1.8 if lm.active else 1.0)
            if dist < spd * dt + 2:
                av.x, av.y, av.z = tx, ty, tz
                av.target = None
                av.pause_until = now + self.rng.uniform(1.0, 5.0)
            else:
                av.x += dx / dist * spd * dt
                av.y += dy / dist * spd * dt
                av.z += dz / dist * spd * dt

    def _npc_phrases(self) -> List[str]:
        """NPC のつぶやき（管理者設定 chat.npc_phrases／襲来中は chat.lm_phrases。1 行に 1 つ。空なら組み込みの文）"""
        key = "lm_phrases" if self.lm.active else "npc_phrases"
        lines = [s.strip() for s in str(cfg(self.settings, "chat", key, "") or "").splitlines() if s.strip()]
        return lines or list(LM_PANIC_PHRASES if self.lm.active else NPC_PHRASES)

    def _npc_chat(self, now: float) -> Optional[dict]:
        """NPC のおしゃべり（展示会の雰囲気づくり）"""
        self.next_npc_chat = now + self.rng.uniform(7.0, 14.0) * (0.6 if self.lm.active else 1.0)
        text = self.rng.choice(self._npc_phrases())
        cands = [a for a in self.avatars.values() if a.npc and not a.hijacked and a.id != "npc-kazma"]
        if not cands:
            return None
        sp = self.rng.choice(cands)
        msg = {"t": "chat", "id": sp.id, "from": sp.name, "color": sp.color, "text": text, "npc": True, "ts": now}
        self.chat.append(msg)
        return msg

    # ------------------------------------------------------------ 出力
    def roster_msg(self) -> dict:
        return {"t": "roster", "avatars": [a.public() for a in self.avatars.values()]}

    def positions_msg(self) -> dict:
        return {
            "t": "pos",
            "p": [[a.id, round(a.x), round(a.y), round(a.z)] for a in self.avatars.values()],
            "lm": self.lm.public() if self.lm.active else None,
        }

    def _log(self, kind: str, text: str) -> None:
        self.events.append({"kind": kind, "text": text, "ts": time.time()})

    def status(self) -> dict:
        users = sum(1 for a in self.avatars.values() if not a.npc)
        npcs = sum(1 for a in self.avatars.values() if a.npc)
        return {
            "users_online": users,
            "npcs": npcs,
            "total_accounts": self.total_accounts + len(self.accounts),
            "uptime": int(time.time() - self.started),
            "status": "緊急" if self.lm.active else "正常",
            "lm": self.lm.public(),
            "log": list(self.events)[-15:],
        }


# ==============================================================================================================
# ■ ワールドループ
#   ワールドループ：20 回/秒で NPC と乗っ取り AI を進め、位置とイベントを配信するスレッド。
# ==============================================================================================================
class WorldLoop:
    def __init__(self, ctx) -> None:
        self.ctx = ctx
        self._started = False
        self._lock = threading.Lock()

    def ensure(self) -> None:
        """最初のリクエスト（または WebSocket 接続）で一度だけ開始する"""
        with self._lock:
            if self._started:
                return
            self._started = True
            threading.Thread(target=self._run, name="oz-world", daemon=True).start()

    def _run(self) -> None:
        ctx = self.ctx
        last = time.time()
        n = 0
        while True:
            time.sleep(0.05)
            now = time.time()
            dt = min(0.25, now - last)
            last = now
            try:
                with ctx.lock:
                    msgs = ctx.world.tick(dt)
                    n += 1
                    pos = ctx.world.positions_msg() if (n % 2 == 0 and ctx.hub.count()) else None
            except Exception as exc:  # 進行を止めない
                print("world tick error:", exc)
                continue
            ctx.hub.broadcast_all(msgs)
            if pos:
                ctx.hub.broadcast(pos)


# ######################################################################################################################
# 第 3 部  記録と展示
#   参加者の記録と展示パネル
#   ========================
#   節の順：
#     1. いいねシール・結果発表（StickerMixin）
#     2. 改善クイズ：出題・採点・ランキング（QuizMixin）
#     3. 改善相談・KaizenCommunity 参加登録・用語集（IdeasMixin）
#     4. アンケート・ラウンジのカード・スタンプラリー（PeopleMixin）
#     5. Kaizen：上の 4 つを束ねるまとめ役（SQLite への保存・配点・集計・CSV・リセット）
#     6. PanelStore：展示パネル（PDF 走査・配置・ページ画像化・コメント・アップロード）
# ######################################################################################################################
# ==============================================================================================================
# ■ いいねシール・結果発表
#   いいね投票の記録：いいねシール（1 人 N 枚まで・パネルごとに 1 枚・はがして貼り直せる）と、結果発表（表彰式）。Kaizen に混ぜ込む
# ==============================================================================================================
class StickerMixin:
    """self.data / lock / limits と SQLite の書き込み（_put_list / _put_awards）は Kaizen のもの"""

    @property
    def max_stickers(self) -> int:
        """1 人が貼れるいいねシールの枚数（管理者設定 limits.stickers）"""
        return max(1, int(self.limits.get("stickers", 3)))

    # ------------------------------------------------------------ いいねシール
    def stick(self, acc: str, pid: str) -> dict:
        """いいねシールを貼る／はがす（同じパネルに 2 回目は「はがす」）。戻り値 {ok, stuck, mine, left, msg?}"""
        with self.lock:
            mine: List[str] = list(self.data["stickers"].get(acc, []))
            if pid in mine:
                mine.remove(pid)
                stuck = False
            else:
                if len(mine) >= self.max_stickers:
                    return {"ok": False, "stuck": False, "mine": mine, "left": 0,
                            "msg": f"いいねシールは 1 人 {self.max_stickers} 枚までです。ほかのパネルからはがすと貼れます。"}
                mine.append(pid)
                stuck = True
            self.data["stickers"][acc] = mine
            self._put_list("stickers", acc, mine)
            return {"ok": True, "stuck": stuck, "mine": mine, "left": max(0, self.max_stickers - len(mine))}

    def my_stickers(self, acc: str) -> List[str]:
        with self.lock:
            return list(self.data["stickers"].get(acc, []))

    def stickers_left(self, acc: str) -> int:
        return max(0, self.max_stickers - len(self.my_stickers(acc)))

    def counts(self) -> Dict[str, int]:
        """パネルごとのシールの枚数"""
        with self.lock:
            out: Dict[str, int] = {}
            for lst in self.data["stickers"].values():
                for pid in lst:
                    out[pid] = out.get(pid, 0) + 1
            return out

    def ranking(self) -> List[dict]:
        return [{"id": pid, "stickers": n} for pid, n in sorted(self.counts().items(), key=lambda kv: -kv[1])]

    def total_stickers(self) -> int:
        with self.lock:
            return sum(len(v) for v in self.data["stickers"].values())

    def sticker_people(self) -> int:
        """1 枚でも貼った人の数"""
        with self.lock:
            return sum(1 for v in self.data["stickers"].values() if v)

    def stuck_by(self, pid: str) -> List[str]:
        """そのパネルにシールを貼った人（アカウントキー。表示は別名に直して使う）"""
        with self.lock:
            return [acc for acc, lst in self.data["stickers"].items() if pid in lst]

    # ------------------------------------------------------------ 結果発表（表彰式）
    def publish_awards(self, top_n: int, message: str, special: List[dict], panels_by_id: Dict[str, dict]) -> dict:
        """シールの多い順に上位 top_n を「発表済み」として保存する。同数は同順位。special は特別賞 [{name, title, id}]"""
        top_n = max(1, min(10, int(top_n)))
        rows: List[dict] = []
        place, last = 0, None
        for r in self.ranking():
            p = panels_by_id.get(r["id"])
            if p is None or r["stickers"] <= 0:
                continue
            if r["stickers"] != last:
                place, last = len(rows) + 1, r["stickers"]
            if place > top_n:
                break
            rows.append({"rank": place, "id": r["id"], "title": p.get("title", "?"), "team": p.get("team", ""), "category": p.get("category", ""),
                         "stickers": r["stickers"]})
        awards = {"published": time.time(), "top": top_n, "message": " ".join(str(message).split())[:300],
                  "ranking": rows, "special": [s for s in special if s.get("name")][:10],
                  "total_stickers": self.total_stickers(), "people": self.sticker_people()}
        with self.lock:
            self.data["awards"] = awards
            self._put_awards(awards)
        return dict(awards)

    def unpublish_awards(self) -> None:
        with self.lock:
            self.data["awards"] = {}
            self._put_awards(None)

    def awards_public(self) -> Optional[dict]:
        with self.lock:
            a = self.data.get("awards") or {}
            return dict(a) if a.get("published") else None


# ==============================================================================================================
# ■ 改善クイズ
#   改善クイズ：問題の読み込みと編集（管理者画面 or quiz/questions.json で差し替え可）、出題と採点、上位者ランキング。Kaizen に混ぜ込む
# ==============================================================================================================
def clean_questions(qs) -> List[dict]:
    """管理者画面／JSON から受け取った問題リストを検証して整形する。"""
    good: List[dict] = []
    if not isinstance(qs, list):
        return good
    for q in qs:
        if not isinstance(q, dict):
            continue
        text = " ".join(str(q.get("q", "")).split())[:200]
        choices = [" ".join(str(c).split())[:80] for c in (q.get("choices") or []) if str(c).strip()]
        if not text or len(choices) < 2 or len(choices) > 6:
            continue
        try:
            ans = int(q.get("answer", 0))
        except (TypeError, ValueError):
            ans = 0
        ans = max(0, min(len(choices) - 1, ans))
        good.append({"q": text, "choices": choices, "answer": ans, "exp": " ".join(str(q.get("exp", "")).split())[:300]})
    return good[:200]


class QuizMixin:
    """self.questions / questions_source / qfile / sessions / points / limits / data / lock と SQLite の書き込み（_put_quiz）は Kaizen のもの"""

    # ------------------------------------------------------------ 問題の読み込み・編集
    def _load_questions(self) -> None:
        if not self.qfile.exists():
            return
        try:
            good = clean_questions(json.loads(self.qfile.read_text(encoding="utf-8")))
            if good:
                self.questions = good
                self.questions_source = str(self.qfile)
                print(f"[oz.kaizen] クイズ {len(good)} 問を {self.qfile} から読み込みました")
        except Exception as exc:
            print("[oz.kaizen] questions.json read error:", exc)

    def set_questions(self, qs) -> int:
        good = clean_questions(qs)
        if not good:
            raise ValueError("有効な問題がありません（問題文と 2〜6 個の選択肢が必要です）。")
        with self.lock:
            self.qfile.parent.mkdir(parents=True, exist_ok=True)
            tmp = self.qfile.with_suffix(".tmp")
            tmp.write_text(json.dumps(good, ensure_ascii=False, indent=1), encoding="utf-8")
            os.replace(tmp, self.qfile)
            self.questions = good
            self.questions_source = str(self.qfile)
            self.sessions.clear()
        return len(good)

    def reset_questions(self) -> int:
        with self.lock:
            try:
                if self.qfile.exists():
                    self.qfile.unlink()
            except OSError:
                pass
            self.questions = list(DEFAULT_QUESTIONS)
            self.questions_source = "default"
            self.sessions.clear()
        return len(self.questions)

    # ------------------------------------------------------------ 出題・採点・ランキング
    def quiz_start(self, acc: str) -> dict:
        n = max(1, min(int(self.limits.get("quiz_length", 10)), len(self.questions)))   # 1 回の出題数（管理者画面「上限」で変更）
        qs = random.sample(self.questions, n)
        sid = uuid.uuid4().hex[:12]
        with self.lock:
            for k in [k for k, v in self.sessions.items() if v["acc"] == acc]:  # 同じ人の古いセッションは捨てる
                del self.sessions[k]
            self.sessions[sid] = {"acc": acc, "qs": qs, "idx": 0, "score": 0, "started": time.time()}
        return {"sid": sid, "total": len(qs), "question": self._public_q(qs[0], 0)}

    @staticmethod
    def _public_q(q: dict, idx: int) -> dict:
        return {"index": idx, "q": q["q"], "choices": list(q["choices"])}

    def quiz_answer(self, acc: str, sid: str, choice: int) -> Optional[dict]:
        with self.lock:
            s = self.sessions.get(sid)
            if s is None or s["acc"] != acc or s["idx"] >= len(s["qs"]):
                return None
            q = s["qs"][s["idx"]]
            correct = int(choice) == int(q.get("answer", 0))
            if correct:
                s["score"] += 1
            s["idx"] += 1
            done = s["idx"] >= len(s["qs"])
            out = {
                "correct": correct, "answer": int(q.get("answer", 0)), "answer_text": q["choices"][int(q.get("answer", 0))],
                "exp": q.get("exp", ""), "score": s["score"], "total": len(s["qs"]), "done": done,
                "points": self.points.get("quiz_correct", 20) if correct else 0,
            }
            if done:
                perfect = s["score"] == len(s["qs"])
                out["perfect"] = perfect
                if perfect:
                    out["points"] += self.points.get("quiz_perfect", 50)
                out["seconds"] = round(time.time() - s["started"], 1)
                out["ranking_changed"] = self._record_quiz(acc, s["score"], len(s["qs"]), out["seconds"])
                del self.sessions[sid]
            else:
                out["question"] = self._public_q(s["qs"][s["idx"]], s["idx"])
            return out

    @staticmethod
    def _asked(rec: dict) -> int:
        """累計の出題数。古い記録（asked なし）は挑戦回数 × 1 回の出題数で見積もる"""
        return int(rec.get("asked") or int(rec.get("runs", 0)) * int(rec.get("total", 0)))

    def _record_quiz(self, acc: str, score: int, total: int, seconds: float) -> bool:
        """ランキング用の記録：全部の挑戦の累計（正解数 sum ／ 出題数 asked）と自己ベスト（best / total / seconds）。自己ベストを更新したら True"""
        rec = self.data["quiz"].get(acc)
        better = rec is None or score > rec["best"] or (score == rec["best"] and seconds < rec["seconds"])
        if rec is None:
            rec = {"best": 0, "total": total, "seconds": 0.0, "perfect": False, "runs": 0, "ts": 0.0, "sum": 0, "asked": 0}
        rec["asked"] = self._asked(rec) + int(total)
        rec["runs"] += 1
        rec["sum"] = int(rec.get("sum", 0)) + int(score)
        if better:
            rec.update({"best": int(score), "total": int(total), "seconds": float(seconds), "perfect": score == total, "ts": time.time()})
        self.data["quiz"][acc] = rec
        self._put_quiz(acc, rec)
        return better

    def quiz_stats(self, acc: str) -> Optional[dict]:
        """管理者画面・CSV 用：その人の挑戦回数、累計の正解数／出題数、自己ベスト。挑戦していなければ None"""
        with self.lock:
            rec = self.data["quiz"].get(acc)
            if not rec or not rec.get("runs"):
                return None
            return {"runs": int(rec["runs"]), "correct": int(rec.get("sum", 0)), "asked": self._asked(rec), "best": int(rec["best"]), "total": int(rec["total"])}

    def quiz_ranking(self, limit: int, alias_of: Callable[[str], str], me: Optional[str] = None) -> dict:
        """上位 limit 人と自分の順位。順位は累計の正解数（多い順）→正答率→自己ベストのタイム。掲示板と画面には「正解数 / 出題数（累計）」を出す。
        表示は別名だけ（社員IDは出さない）"""
        with self.lock:
            rows = [(acc, dict(r)) for acc, r in self.data["quiz"].items() if r.get("runs")]
        for _, r in rows:
            r["correct"], r["asked"] = int(r.get("sum", 0)), self._asked(r)
        rows.sort(key=lambda x: (-x[1]["correct"], -(x[1]["correct"] / x[1]["asked"] if x[1]["asked"] else 0), x[1]["seconds"], x[1]["ts"]))
        ranking, mine = [], None
        for i, (acc, r) in enumerate(rows, 1):
            row = {"rank": i, "alias": alias_of(acc) or "名無し", "correct": r["correct"], "asked": r["asked"], "best": r["best"], "total": r["total"],
                   "seconds": r["seconds"], "perfect": bool(r.get("perfect")), "runs": r.get("runs", 0), "ts": r.get("ts", 0)}
            if me and acc == me:
                mine = dict(row)
            if i <= max(1, int(limit)):
                ranking.append(row)
        return {"ranking": ranking, "mine": mine, "players": len(rows), "attempts": sum(int(r.get("runs", 0)) for _, r in rows)}


# ==============================================================================================================
# ■ 改善相談・KaizenCommunity・用語集
#   改善相談の記録：アイデア・相談の投稿（参考にした展示つき）と応援、KaizenCommunity（コミュニティ）への参加登録、
#   改善用語集（管理者画面で編集・閲覧する参考資料）。Kaizen に混ぜ込む
# ==============================================================================================================
def clean_glossary(items) -> List[dict]:
    out: List[dict] = []
    if not isinstance(items, list):
        return out
    for it in items:
        if not isinstance(it, dict):
            continue
        term = " ".join(str(it.get("term", "")).split())[:60]
        desc = " ".join(str(it.get("desc", "")).split())[:300]
        if term and desc:
            out.append({"term": term, "desc": desc})
    return out[:200]


class IdeasMixin:
    """self.data / lock / limits / glossary / gfile と SQLite の書き込み（_put_idea など）は Kaizen のもの"""

    # ------------------------------------------------------------ 用語集（管理者画面）
    def _load_glossary(self) -> None:
        if not self.gfile or not self.gfile.exists():
            return
        try:
            items = clean_glossary(json.loads(self.gfile.read_text(encoding="utf-8")))
            if items:
                self.glossary = items
        except Exception as exc:
            print("[oz.kaizen] glossary.json read error:", exc)

    def set_glossary(self, items) -> int:
        good = clean_glossary(items)
        if not good:
            raise ValueError("用語がありません。")
        with self.lock:
            if self.gfile:
                self.gfile.parent.mkdir(parents=True, exist_ok=True)
                tmp = self.gfile.with_suffix(".tmp")
                tmp.write_text(json.dumps(good, ensure_ascii=False, indent=1), encoding="utf-8")
                os.replace(tmp, self.gfile)
            self.glossary = good
        return len(good)

    # ------------------------------------------------------------ アイデア・相談
    def add_idea(self, acc: str, alias: str, title: str, text: str, panel_id: Optional[str] = None) -> Optional[dict]:
        """アイデア・相談を追加する。panel_id は「参考にした展示パネル」（任意）"""
        title = " ".join(str(title).split())[:60]
        text = " ".join(str(text).split())[:500]
        if not title or not text:
            return None
        with self.lock:
            idea = {"id": uuid.uuid4().hex[:10], "acc": acc, "alias": alias, "title": title, "text": text, "ts": time.time(), "cheers": [],
                    "panel": str(panel_id) if panel_id else None}
            self.data["ideas"].append(idea)
            dropped = self.data["ideas"][:-1000]
            self.data["ideas"] = self.data["ideas"][-1000:]
            mine = sum(1 for i in self.data["ideas"] if i["acc"] == acc)
            self._put_idea(idea)
            self._del_ideas([i["id"] for i in dropped])
            return {"idea": self._public_idea(idea, acc), "rewarded": mine <= int(self.limits.get("idea_rewards", 3))}

    def cheer_idea(self, acc: str, idea_id: str) -> Optional[dict]:
        with self.lock:
            for i in self.data["ideas"]:
                if i["id"] == idea_id:
                    if acc in i["cheers"]:
                        i["cheers"].remove(acc)
                    else:
                        i["cheers"].append(acc)
                    self._put_cheers(i["id"], i["cheers"])
                    return self._public_idea(i, acc)
        return None

    def delete_idea(self, idea_id: str) -> bool:
        with self.lock:
            before = len(self.data["ideas"])
            self.data["ideas"] = [i for i in self.data["ideas"] if i["id"] != idea_id]
            if len(self.data["ideas"]) != before:
                self._del_ideas([idea_id])
                return True
        return False

    @staticmethod
    def _public_idea(i: dict, acc: str) -> dict:
        return {"id": i["id"], "alias": i["alias"], "title": i["title"], "text": i["text"], "ts": i["ts"], "panel": i.get("panel"),
                "cheers": len(i.get("cheers", [])), "cheered": acc in i.get("cheers", []), "mine": i["acc"] == acc}

    def ideas(self, acc: str, limit: int = 50) -> List[dict]:
        with self.lock:
            return [self._public_idea(i, acc) for i in reversed(self.data["ideas"][-limit:])]

    def ideas_admin(self) -> List[dict]:
        with self.lock:
            return [{"id": i["id"], "alias": i["alias"], "title": i["title"], "text": i["text"], "ts": i["ts"], "panel": i.get("panel"),
                     "cheers": len(i.get("cheers", []))} for i in reversed(self.data["ideas"])]

    @staticmethod
    def with_panel_titles(ideas: List[dict], panels_by_id: Dict[str, dict]) -> List[dict]:
        """投稿に「参考にした展示」のタイトルを添える（展示が消えていれば None）"""
        for i in ideas:
            i["panel_title"] = panels_by_id.get(i.get("panel"), {}).get("title") if i.get("panel") else None
        return ideas

    def ideas_for_panel(self, pid: str, acc: str) -> List[dict]:
        """その展示パネルを参考にした投稿（新しい順）"""
        with self.lock:
            return [self._public_idea(i, acc) for i in reversed(self.data["ideas"]) if i.get("panel") == pid]

    # ------------------------------------------------------------ KaizenCommunity（コミュニティ）への参加登録
    def join_colab(self, acc: str, alias: str, contact: str = "") -> Tuple[bool, dict]:
        """参加登録（2 回目は連絡先の更新）。戻り値 (初めてか, 記録)。連絡先は事務局だけが見る（説明会の案内を送るため）"""
        with self.lock:
            first = acc not in self.data["colab"]
            rec = {"alias": alias, "contact": " ".join(str(contact or "").split())[:120], "ts": time.time()}
            self.data["colab"][acc] = rec
            self._put_colab(acc, rec)
            return first, dict(rec)

    def leave_colab(self, acc: str) -> bool:
        with self.lock:
            if self.data["colab"].pop(acc, None) is None:
                return False
            self._del_colab(acc)
            return True

    def colab_joined(self, acc: str) -> bool:
        with self.lock:
            return acc in self.data["colab"]

    def colab_count(self) -> int:
        with self.lock:
            return len(self.data["colab"])

    def colab_list(self) -> List[dict]:
        """管理者向け：参加希望者（別名・連絡先・日時）。key はアカウントキー（取り消し用）"""
        with self.lock:
            return sorted(({"key": k, **v} for k, v in self.data["colab"].items()), key=lambda d: -d["ts"])


# ==============================================================================================================
# ■ アンケート・ラウンジ・スタンプラリー
#   人をつなぐ記録：展示会アンケート、改善人財ラウンジのカードと「話を聞きたい」、スタンプラリー。Kaizen に混ぜ込む
# ==============================================================================================================
# 展示会アンケートとラウンジで使う選択肢
SURVEY_TOPICS = ["Excel 自動化", "データ分析・見える化", "AI 活用", "電子工作・IoT", "Web アプリ・フォーム", "画像・OCR", "業務フロー改善", "はじめの一歩（環境構築）"]
SURVEY_LEVELS = {"none": "未経験", "some": "少し触った", "work": "業務で使っている", "teach": "人に教えられる"}
SURVEY_USEFUL = {"yes": "あった", "maybe": "ありそう", "no": "まだ見つからない"}
LOUNGE_KINDS = {"can": "できます・教えられます", "want": "やりたい・教わりたい", "help": "困っています・相談したい"}


class PeopleMixin:
    """self.data / lock / points / alias_of() と SQLite の書き込み（_put_survey / _put_card など）は Kaizen のもの"""

    # ------------------------------------------------------------ アンケート
    def survey(self, acc: str, answers: dict) -> bool:
        """展示会アンケート（上書き可）。初回なら True。contact は「改善の輪に参加したい」人だけが任意で書く連絡先で、事務局だけが見る"""
        a = answers or {}
        try:
            score = max(1, min(5, int(a.get("score") or 3)))
        except (TypeError, ValueError):
            score = 3
        rec = {
            "score": score,
            "useful": a.get("useful") if a.get("useful") in SURVEY_USEFUL else "",
            "favorites": [str(x) for x in (a.get("favorites") or []) if isinstance(x, str)][:3],
            "try": " ".join(str(a.get("try", "")).split())[:300],
            "level": a.get("level") if a.get("level") in SURVEY_LEVELS else "",
            "topics": [t for t in (a.get("topics") or []) if t in SURVEY_TOPICS][:len(SURVEY_TOPICS)],
            "comment": " ".join(str(a.get("comment", "")).split())[:300],
            "connect": bool(a.get("connect")),
            "contact": (" ".join(str(a.get("contact", "")).split())[:120] if a.get("connect") else ""),
            "ts": time.time(),
        }
        with self.lock:
            first = acc not in self.data["survey"]
            self.data["survey"][acc] = rec
            self._put_survey(acc, rec)
            return first

    def survey_mine(self, acc: str) -> Optional[dict]:
        with self.lock:
            v = self.data["survey"].get(acc)
            return dict(v) if v else None

    def survey_summary(self, panels_by_id: Optional[Dict[str, dict]] = None) -> dict:
        with self.lock:
            rows = list(self.data["survey"].values())
        vals = [v["score"] for v in rows]
        dist = {str(n): sum(1 for v in vals if v == n) for n in range(1, 6)}
        useful = {k: sum(1 for v in rows if v.get("useful") == k) for k in SURVEY_USEFUL}
        level = {k: sum(1 for v in rows if v.get("level") == k) for k in SURVEY_LEVELS}
        topics = {t: sum(1 for v in rows if t in (v.get("topics") or [])) for t in SURVEY_TOPICS}
        fav: Dict[str, int] = {}
        for v in rows:
            for pid in v.get("favorites") or []:
                fav[pid] = fav.get(pid, 0) + 1
        favorites = [{"id": pid, "n": n, "title": (panels_by_id or {}).get(pid, {}).get("title", pid)} for pid, n in sorted(fav.items(), key=lambda kv: -kv[1])
                     if panels_by_id is None or pid in panels_by_id]   # 全部（板は上位 3 つ、「結果を見る」は全部を出す）
        return {"count": len(vals), "average": round(sum(vals) / len(vals), 2) if vals else None, "distribution": dist,
                "useful": useful, "level": level, "topics": topics, "favorites": favorites,
                "connect": sum(1 for v in rows if v.get("connect")), "labels": {"useful": SURVEY_USEFUL, "level": SURVEY_LEVELS}}

    def survey_list(self) -> List[dict]:
        """管理者向け：全回答（連絡先を含む）"""
        with self.lock:
            return sorted((dict(v) for v in self.data["survey"].values()), key=lambda d: -d["ts"])

    def survey_done(self, acc: str) -> bool:
        with self.lock:
            return acc in self.data["survey"]

    # ------------------------------------------------------------ 改善人財ラウンジ（つながるカード）
    def add_card(self, acc: str, alias: str, kind: str, tags: List[str], text: str, contact: str = "") -> Optional[dict]:
        """「できます／やりたい／困っています」のカード。同じ人の同じ種類は上書き。初めてのカードなら rewarded"""
        if kind not in LOUNGE_KINDS:
            return None
        text = " ".join(str(text).split())[:160]
        tags = [t for t in (tags or []) if t in SURVEY_TOPICS][:4]
        if not text:
            return None
        with self.lock:
            rewarded = self.claim_bonus(acc, "card")  # 初めてのカードだけ加点（上書き・2 枚目は無し）
            old = next((c for c in self.data["cards"] if c["acc"] == acc and c["kind"] == kind), None)
            card = {"id": (old or {}).get("id") or uuid.uuid4().hex[:10], "acc": acc, "alias": alias, "kind": kind, "tags": tags, "text": text,
                    "contact": " ".join(str(contact or "").split())[:120], "ts": time.time(), "hands": (old or {}).get("hands", [])}
            self.data["cards"] = [c for c in self.data["cards"] if c is not old] + [card]
            dropped = self.data["cards"][:-2000]
            self.data["cards"] = self.data["cards"][-2000:]
            self._put_card(card)
            self._del_cards([c["id"] for c in dropped])
            return {"card": self._public_card(card, acc), "rewarded": rewarded}

    def delete_card(self, card_id: str, acc: Optional[str] = None) -> bool:
        """acc を渡すと本人のカードだけ消せる（管理者は None）"""
        with self.lock:
            before = len(self.data["cards"])
            self.data["cards"] = [c for c in self.data["cards"] if not (c["id"] == card_id and (acc is None or c["acc"] == acc))]
            if len(self.data["cards"]) != before:
                self._del_cards([card_id])
                return True
        return False

    def toggle_hand(self, acc: str, card_id: str) -> Optional[dict]:
        """「話を聞きたい」の手を挙げる／下ろす（自分のカードには挙げられない）"""
        with self.lock:
            for c in self.data["cards"]:
                if c["id"] == card_id:
                    if c["acc"] == acc:
                        return self._public_card(c, acc)
                    if acc in c["hands"]:
                        c["hands"].remove(acc)
                    else:
                        c["hands"].append(acc)
                    self._put_hands(c["id"], c["hands"])
                    return self._public_card(c, acc)
        return None

    @staticmethod
    def _public_card(c: dict, acc: str) -> dict:
        return {"id": c["id"], "alias": c["alias"], "kind": c["kind"], "kind_label": LOUNGE_KINDS.get(c["kind"], c["kind"]), "tags": list(c.get("tags", [])),
                "text": c["text"], "ts": c["ts"], "hands": len(c.get("hands", [])), "raised": acc in c.get("hands", []), "mine": c["acc"] == acc}

    def cards_public(self, acc: str) -> List[dict]:
        with self.lock:
            return [self._public_card(c, acc) for c in reversed(self.data["cards"])]

    def cards_admin(self) -> List[dict]:
        """管理者向け：連絡先と、手を挙げた人の別名つき（事務局が後日つなぐため）"""
        with self.lock:
            out = []
            for c in reversed(self.data["cards"]):
                hands = [self.alias_of(h) or "（別名なし）" for h in c.get("hands", [])]
                out.append({"id": c["id"], "alias": c["alias"], "kind": c["kind"], "kind_label": LOUNGE_KINDS.get(c["kind"], c["kind"]), "tags": list(c.get("tags", [])),
                            "text": c["text"], "contact": c.get("contact", ""), "ts": c["ts"], "hands": hands})
            return out

    def cards_count_by_acc(self) -> Dict[str, int]:
        with self.lock:
            out: Dict[str, int] = {}
            for c in self.data["cards"]:
                out[c["acc"]] = out.get(c["acc"], 0) + 1
            return out

    # ------------------------------------------------------------ スタンプラリー
    def mark_view(self, acc: str, pid: str) -> bool:
        with self.lock:
            lst: List[str] = self.data["views"].setdefault(acc, [])
            if pid in lst:
                return False
            lst.append(pid)
            self._add_pair("views", acc, pid)
            return True

    def views(self, acc: str) -> Set[str]:
        with self.lock:
            return set(self.data["views"].get(acc, []))

    def views_by_panel(self) -> Dict[str, int]:
        with self.lock:
            out: Dict[str, int] = {}
            for lst in self.data["views"].values():
                for pid in lst:
                    out[pid] = out.get(pid, 0) + 1
            return out

    def stamps(self, acc: str, panels: List[dict]) -> dict:
        seen = self.views(acc)
        cats: Dict[str, dict] = {}
        for p in panels:
            c = cats.setdefault(p["category"], {"category": p["category"], "total": 0, "viewed": 0})
            c["total"] += 1
            if p["id"] in seen:
                c["viewed"] += 1
        lst = list(cats.values())
        for c in lst:
            c["done"] = c["total"] > 0 and c["viewed"] >= c["total"]
        viewed = sum(1 for p in panels if p["id"] in seen)
        return {"viewed": viewed, "total": len(panels), "categories": lst, "all_done": len(panels) > 0 and viewed >= len(panels)}

    def claim_bonus(self, acc: str, key: str) -> bool:
        with self.lock:
            k = f"{acc}:{key}"
            if self.data["bonuses"].get(k):
                return False
            self.data["bonuses"][k] = time.time()
            self._add_bonus(acc, key, self.data["bonuses"][k])
            return True


# ==============================================================================================================
# ■ Kaizen（まとめ役）
#   改善テーマの体験（記録のまとめ役）
#   ==================================
#   展示会場を「見るだけ」で終わらせないための仕掛け。処理は機能ごとのモジュールに分かれていて、Kaizen に混ぜ込む。
#
#   - QuizMixin    ：改善クイズ（問題の読み込み・編集、出題と採点、上位者ランキング）
#   - StickerMixin ：いいね投票（いいねシール）と結果発表（表彰式）
#   - IdeasMixin   ：改善相談（アイデア・相談の投稿と応援）・KaizenCommunity への参加登録・改善用語集（管理者の参考資料）
#   - PeopleMixin  ：展示会アンケート・改善人財ラウンジのカード・スタンプラリー
#
#   記録は SQLite（data/oz.sqlite3、第 1 部の Database）に保存する。メモリ上の self.data を作業用の形として持ち、変えたところだけを
#   その場で表に書く（起動時に表から読み戻す）。2026-12 までの panels/.oz_office.json が残っていれば初回に取り込む。
#   アカウントは社員IDのハッシュで管理され、ほかの参加者に見えるのは本人が付けた別名だけ。配点・上限は configure() で
#   管理者設定から反映する。初期問題と用語集の文面は第 1 部にある。
# ==============================================================================================================
POINTS = dict(DEFAULTS["points"])   # 配点の既定値（管理者設定で上書きされる）
LIMITS = dict(DEFAULTS["limits"])   # 上限の既定値
EMPTY = {"stickers": {}, "ideas": [], "survey": {}, "views": {}, "bonuses": {}, "quiz": {}, "awards": {}, "cards": [], "colab": {}}

# リセット対象 → SQLite の表
RESET_TABLES = {"stickers": ("stickers", "awards"), "ideas": ("ideas", "idea_cheers"), "survey": ("survey",), "views": ("views", "bonuses"),
                "quiz": ("quiz_records",), "cards": ("cards", "card_hands"), "colab": ("colab",)}
RESET_KEYS = {"stickers": ["stickers", "awards"], "ideas": ["ideas"], "survey": ["survey"], "views": ["views", "bonuses"], "quiz": ["quiz"],
              "cards": ["cards"], "colab": ["colab"]}


class Kaizen(QuizMixin, StickerMixin, IdeasMixin, PeopleMixin):
    """展示会の記録のまとめ役：保存・配点・集計・CSV。機能ごとの処理は 4 つの Mixin にある"""

    def __init__(self, directory: Path, questions_file: Optional[Path] = None, data_dir: Optional[Path] = None,
                 alias_of: Optional[Callable[[str], str]] = None, db: Optional[Database] = None) -> None:
        self.legacy_file = Path(directory) / ".oz_office.json"                       # 2026-12 までの保存先（初回に取り込む）
        self.db = db or Database((Path(data_dir) if data_dir else Path(directory)) / "oz.sqlite3")
        self.alias_of: Callable[[str], str] = alias_of or (lambda acc: "")   # アカウントキー → 別名（組み立ての節で world.alias_of を渡す）
        self.qfile = Path(questions_file) if questions_file else (Path(directory).parent / "quiz" / "questions.json")
        self.gfile = (Path(data_dir) / "glossary.json") if data_dir else None
        self.lock = threading.RLock()
        self.points: Dict[str, int] = dict(POINTS)
        self.limits: Dict[str, int] = dict(LIMITS)
        self.data: Dict[str, dict] = {k: ([] if isinstance(v, list) else {}) for k, v in EMPTY.items()}
        self._load()
        self.questions: List[dict] = list(DEFAULT_QUESTIONS)
        self.questions_source = "default"
        self._load_questions()
        self.glossary: List[dict] = list(GLOSSARY)
        self._load_glossary()
        self.sessions: Dict[str, dict] = {}

    # ------------------------------------------------------------ 設定
    def configure(self, points: Optional[dict] = None, limits: Optional[dict] = None) -> None:
        with self.lock:
            if points:
                for k, v in points.items():
                    try:
                        self.points[k] = int(v)
                    except (TypeError, ValueError):
                        pass
            if limits:
                for k, v in limits.items():
                    try:
                        self.limits[k] = int(v)
                    except (TypeError, ValueError):
                        pass

    # ------------------------------------------------------------ 読み込み（SQLite → self.data）
    def _load(self) -> None:
        d = self._read_all()
        if any(d[k] for k in d) or not self.legacy_file.exists():
            self.data = d
            return
        # 表が空で旧 JSON が残っている：取り込んでから旧ファイルを *.migrated に改名する
        try:
            legacy = json.loads(self.legacy_file.read_text(encoding="utf-8"))
        except Exception as exc:
            print(f"[oz.kaizen] 旧ファイルを読めません（取り込みません）: {self.legacy_file} ({exc})")
            self.data = d
            return
        if isinstance(legacy, dict):
            if "stickers" not in legacy and isinstance(legacy.get("votes"), dict):   # 2026-12 までは「投票」だった
                legacy["stickers"] = legacy["votes"]
            for k in self.data:
                if k in legacy and isinstance(legacy[k], type(EMPTY[k])):
                    self.data[k] = legacy[k]
            self._write_all()
        retire_legacy_file(self.legacy_file)

    def _read_all(self) -> Dict[str, dict]:
        db = self.db
        d: Dict[str, dict] = {k: ([] if isinstance(v, list) else {}) for k, v in EMPTY.items()}
        for r in db.query("SELECT acc, panel FROM stickers ORDER BY ts, rowid"):
            d["stickers"].setdefault(r["acc"], []).append(r["panel"])
        for r in db.query("SELECT acc, panel FROM views ORDER BY ts, rowid"):
            d["views"].setdefault(r["acc"], []).append(r["panel"])
        for r in db.query("SELECT acc, key, ts FROM bonuses"):
            d["bonuses"][f"{r['acc']}:{r['key']}"] = float(r["ts"])
        for r in db.query("SELECT * FROM quiz_records"):
            d["quiz"][r["acc"]] = {"best": int(r["best"]), "total": int(r["total"]), "seconds": float(r["seconds"]), "perfect": bool(r["perfect"]),
                                   "runs": int(r["runs"]), "ts": float(r["ts"]), "sum": int(r["correct_sum"]), "asked": int(r["asked"])}
        cheers: Dict[str, List[str]] = {}
        for r in db.query("SELECT idea, acc FROM idea_cheers ORDER BY rowid"):
            cheers.setdefault(r["idea"], []).append(r["acc"])
        for r in db.query("SELECT * FROM ideas ORDER BY ts, rowid"):
            d["ideas"].append({"id": r["id"], "acc": r["acc"], "alias": r["alias"], "title": r["title"], "text": r["body"], "ts": float(r["ts"]),
                               "cheers": cheers.get(r["id"], []), "panel": r["panel"]})
        hands: Dict[str, List[str]] = {}
        for r in db.query("SELECT card, acc FROM card_hands ORDER BY rowid"):
            hands.setdefault(r["card"], []).append(r["acc"])
        for r in db.query("SELECT * FROM cards ORDER BY ts, rowid"):
            d["cards"].append({"id": r["id"], "acc": r["acc"], "alias": r["alias"], "kind": r["kind"], "tags": loads(r["tags"], []), "text": r["body"],
                               "contact": r["contact"] or "", "ts": float(r["ts"]), "hands": hands.get(r["id"], [])})
        for r in db.query("SELECT * FROM survey"):
            d["survey"][r["acc"]] = {"score": int(r["score"]), "useful": r["useful"] or "", "favorites": loads(r["favorites"], []), "try": r["try_text"] or "",
                                     "level": r["level"] or "", "topics": loads(r["topics"], []), "comment": r["comment"] or "", "connect": bool(r["connect"]),
                                     "contact": r["contact"] or "", "ts": float(r["ts"])}
        for r in db.query("SELECT * FROM colab"):
            d["colab"][r["acc"]] = {"alias": r["alias"], "contact": r["contact"] or "", "ts": float(r["ts"])}
        row = db.one("SELECT data FROM awards WHERE id = 1")
        d["awards"] = loads(row["data"], {}) if row else {}
        return d

    # ------------------------------------------------------------ 書き込み（変えたところだけ。呼ぶ側が self.lock を持っている）
    def _put_list(self, table: str, acc: str, items: List[str]) -> None:
        """stickers / views：その人の行を items と同じにする（無くなった行を消し、新しい行を足す。残る行の ts はそのまま）"""
        now = time.time()
        with self.db.tx() as c:
            if items:
                c.execute(f"DELETE FROM {table} WHERE acc = ? AND panel NOT IN ({','.join('?' * len(items))})", [acc, *items])
            else:
                c.execute(f"DELETE FROM {table} WHERE acc = ?", (acc,))
            c.executemany(f"INSERT OR IGNORE INTO {table} (acc, panel, ts) VALUES (?, ?, ?)", [(acc, pid, now) for pid in items])

    def _add_pair(self, table: str, acc: str, panel: str) -> None:
        self.db.execute(f"INSERT OR IGNORE INTO {table} (acc, panel, ts) VALUES (?, ?, ?)", (acc, panel, time.time()))

    def _add_bonus(self, acc: str, key: str, ts: float) -> None:
        self.db.execute("INSERT OR IGNORE INTO bonuses (acc, key, ts) VALUES (?, ?, ?)", (acc, key, ts))

    def _put_quiz(self, acc: str, rec: dict) -> None:
        self.db.execute(
            "INSERT OR REPLACE INTO quiz_records (acc, best, total, seconds, perfect, runs, ts, correct_sum, asked) VALUES (?,?,?,?,?,?,?,?,?)",
            (acc, int(rec.get("best", 0)), int(rec.get("total", 0)), float(rec.get("seconds", 0)), 1 if rec.get("perfect") else 0,
             int(rec.get("runs", 0)), float(rec.get("ts", 0)), int(rec.get("sum", 0)), int(rec.get("asked", 0))))

    def _put_idea(self, i: dict) -> None:
        with self.db.tx() as c:
            c.execute("INSERT OR REPLACE INTO ideas (id, acc, alias, title, body, panel, ts) VALUES (?,?,?,?,?,?,?)",
                      (i["id"], i["acc"], i.get("alias"), i["title"], i["text"], i.get("panel"), float(i["ts"])))
            c.execute("DELETE FROM idea_cheers WHERE idea = ?", (i["id"],))
            c.executemany("INSERT OR IGNORE INTO idea_cheers (idea, acc) VALUES (?, ?)", [(i["id"], a) for a in i.get("cheers", [])])

    def _put_cheers(self, idea_id: str, accs: Iterable[str]) -> None:
        with self.db.tx() as c:
            c.execute("DELETE FROM idea_cheers WHERE idea = ?", (idea_id,))
            c.executemany("INSERT OR IGNORE INTO idea_cheers (idea, acc) VALUES (?, ?)", [(idea_id, a) for a in accs])

    def _del_ideas(self, ids: Iterable[str]) -> None:
        ids = list(ids)
        if not ids:
            return
        with self.db.tx() as c:
            c.executemany("DELETE FROM idea_cheers WHERE idea = ?", [(i,) for i in ids])
            c.executemany("DELETE FROM ideas WHERE id = ?", [(i,) for i in ids])

    def _put_card(self, cd: dict) -> None:
        with self.db.tx() as c:
            c.execute("INSERT OR REPLACE INTO cards (id, acc, alias, kind, tags, body, contact, ts) VALUES (?,?,?,?,?,?,?,?)",
                      (cd["id"], cd["acc"], cd.get("alias"), cd["kind"], dumps(list(cd.get("tags", []))), cd["text"], cd.get("contact", "") or "", float(cd["ts"])))
            c.execute("DELETE FROM card_hands WHERE card = ?", (cd["id"],))
            c.executemany("INSERT OR IGNORE INTO card_hands (card, acc) VALUES (?, ?)", [(cd["id"], a) for a in cd.get("hands", [])])

    def _put_hands(self, card_id: str, accs: Iterable[str]) -> None:
        with self.db.tx() as c:
            c.execute("DELETE FROM card_hands WHERE card = ?", (card_id,))
            c.executemany("INSERT OR IGNORE INTO card_hands (card, acc) VALUES (?, ?)", [(card_id, a) for a in accs])

    def _del_cards(self, ids: Iterable[str]) -> None:
        ids = list(ids)
        if not ids:
            return
        with self.db.tx() as c:
            c.executemany("DELETE FROM card_hands WHERE card = ?", [(i,) for i in ids])
            c.executemany("DELETE FROM cards WHERE id = ?", [(i,) for i in ids])

    def _put_survey(self, acc: str, s: dict) -> None:
        self.db.execute(
            "INSERT OR REPLACE INTO survey (acc, score, useful, favorites, try_text, level, topics, comment, connect, contact, ts) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
            (acc, int(s["score"]), s.get("useful", ""), dumps(list(s.get("favorites", []))), s.get("try", ""), s.get("level", ""),
             dumps(list(s.get("topics", []))), s.get("comment", ""), 1 if s.get("connect") else 0, s.get("contact", ""), float(s["ts"])))

    def _put_colab(self, acc: str, rec: dict) -> None:
        self.db.execute("INSERT OR REPLACE INTO colab (acc, alias, contact, ts) VALUES (?,?,?,?)", (acc, rec.get("alias"), rec.get("contact", ""), float(rec["ts"])))

    def _del_colab(self, acc: str) -> None:
        self.db.execute("DELETE FROM colab WHERE acc = ?", (acc,))

    def _put_awards(self, awards: Optional[dict]) -> None:
        if awards:
            self.db.execute("INSERT OR REPLACE INTO awards (id, data) VALUES (1, ?)", (dumps(awards),))
        else:
            self.db.execute("DELETE FROM awards WHERE id = 1")

    def _write_all(self) -> None:
        """self.data を丸ごと表に書く（旧 JSON の取り込み用）"""
        d = self.data
        with self.db.tx() as c:
            for t in ("stickers", "views", "bonuses", "quiz_records", "ideas", "idea_cheers", "cards", "card_hands", "survey", "colab", "awards"):
                c.execute(f"DELETE FROM {t}")
            now = time.time()
            for table in ("stickers", "views"):
                c.executemany(f"INSERT OR IGNORE INTO {table} (acc, panel, ts) VALUES (?, ?, ?)",
                              [(acc, pid, now + i * 1e-3) for acc, lst in d[table].items() for i, pid in enumerate(lst) if isinstance(pid, str)])
            c.executemany("INSERT OR IGNORE INTO bonuses (acc, key, ts) VALUES (?, ?, ?)",
                          [(*k.split(":", 1), float(ts or 0)) for k, ts in d["bonuses"].items() if ":" in k])
            c.executemany("INSERT OR REPLACE INTO quiz_records (acc, best, total, seconds, perfect, runs, ts, correct_sum, asked) VALUES (?,?,?,?,?,?,?,?,?)",
                          [(acc, int(r.get("best", 0)), int(r.get("total", 0)), float(r.get("seconds", 0)), 1 if r.get("perfect") else 0, int(r.get("runs", 0)),
                            float(r.get("ts", 0)), int(r.get("sum", 0)), int(r.get("asked") or int(r.get("runs", 0)) * int(r.get("total", 0))))
                           for acc, r in d["quiz"].items() if isinstance(r, dict)])
            c.executemany("INSERT OR REPLACE INTO ideas (id, acc, alias, title, body, panel, ts) VALUES (?,?,?,?,?,?,?)",
                          [(i["id"], i["acc"], i.get("alias"), i["title"], i["text"], i.get("panel"), float(i["ts"])) for i in d["ideas"]])
            c.executemany("INSERT OR IGNORE INTO idea_cheers (idea, acc) VALUES (?, ?)", [(i["id"], a) for i in d["ideas"] for a in i.get("cheers", [])])
            c.executemany("INSERT OR REPLACE INTO cards (id, acc, alias, kind, tags, body, contact, ts) VALUES (?,?,?,?,?,?,?,?)",
                          [(cd["id"], cd["acc"], cd.get("alias"), cd["kind"], dumps(list(cd.get("tags", []))), cd["text"], cd.get("contact", "") or "", float(cd["ts"]))
                           for cd in d["cards"]])
            c.executemany("INSERT OR IGNORE INTO card_hands (card, acc) VALUES (?, ?)", [(cd["id"], a) for cd in d["cards"] for a in cd.get("hands", [])])
            c.executemany("INSERT OR REPLACE INTO survey (acc, score, useful, favorites, try_text, level, topics, comment, connect, contact, ts) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                          [(acc, int(s.get("score", 3)), s.get("useful", ""), dumps(list(s.get("favorites", []))), s.get("try", ""), s.get("level", ""),
                            dumps(list(s.get("topics", []))), s.get("comment", ""), 1 if s.get("connect") else 0, s.get("contact", ""), float(s.get("ts", 0)))
                           for acc, s in d["survey"].items() if isinstance(s, dict)])
            c.executemany("INSERT OR REPLACE INTO colab (acc, alias, contact, ts) VALUES (?,?,?,?)",
                          [(acc, r.get("alias"), r.get("contact", ""), float(r.get("ts", 0))) for acc, r in d["colab"].items() if isinstance(r, dict)])
            if d["awards"]:
                c.execute("INSERT OR REPLACE INTO awards (id, data) VALUES (1, ?)", (dumps(d["awards"]),))

    # ------------------------------------------------------------ 管理者：集計・リセット・エクスポート
    def admin_summary(self, panels_by_id: Dict[str, dict]) -> dict:
        views = self.views_by_panel()
        # 削除・差し替えで無くなったパネルに貼られたシールは集計に出さない
        rank = [{**r, "title": panels_by_id[r["id"]].get("title", "?"), "category": panels_by_id[r["id"]].get("category", ""),
                 "views": views.get(r["id"], 0)} for r in self.ranking() if r["id"] in panels_by_id]
        with self.lock:
            return {"ranking": rank, "total_stickers": self.total_stickers(), "people": self.sticker_people(),
                    "ideas": len(self.data["ideas"]), "survey": self.survey_summary(), "viewers": len(self.data["views"]),
                    "views_total": sum(views.values()), "views_by_panel": views, "colab": len(self.data["colab"])}

    def reset(self, what: str) -> List[str]:
        """管理者のデータ初期化：メモリと SQLite の両方を消す"""
        names = list(RESET_KEYS) if what == "all" else ([what] if what in RESET_KEYS else [])
        keys: List[str] = []
        tables: List[str] = []
        for n in names:
            keys += [k for k in RESET_KEYS[n] if k not in keys]
            tables += [t for t in RESET_TABLES[n] if t not in tables]
        with self.lock:
            for k in keys:
                self.data[k] = [] if k in ("ideas", "cards") else {}
            if tables:
                self.db.clear(*tables)
        return keys

    def export_rows(self, what: str, panels_by_id: Dict[str, dict]) -> Tuple[List[str], List[list]]:
        title = lambda pid: panels_by_id.get(pid, {}).get("title", pid)  # noqa: E731
        cat = lambda pid: panels_by_id.get(pid, {}).get("category", "")  # noqa: E731
        if what == "stickers":
            return ["順位", "パネル", "カテゴリ", "いいねシール"], [[i + 1, r["title"], r["category"], r["stickers"]] for i, r in enumerate(self.admin_summary(panels_by_id)["ranking"])]
        if what == "colab":
            return ["日時", "別名", "連絡先"], [[fmt_ts(c["ts"]), c["alias"], c["contact"]] for c in self.colab_list()]
        if what == "ideas":
            return ["日時", "別名", "タイトル", "内容", "応援", "参考にした展示"], [[fmt_ts(i["ts"]), i["alias"], i["title"], i["text"], i["cheers"], title(i["panel"]) if i.get("panel") else ""] for i in self.ideas_admin()]
        if what == "quiz":
            rk = self.quiz_ranking(100000, self.alias_of)["ranking"]
            return (["順位", "別名", "正解数（累計）", "出題数（累計）", "自己ベスト正解", "自己ベスト問題数", "全問正解", "所要秒", "挑戦回数", "日時"],
                    [[r["rank"], r["alias"], r["correct"], r["asked"], r["best"], r["total"], "○" if r["perfect"] else "", r["seconds"], r["runs"], fmt_ts(r["ts"])] for r in rk])
        if what == "survey":
            return (["日時", "満足度", "活かせそうな事例", "印象に残った展示", "試したいこと", "Python 経験", "知りたいテーマ", "自由意見", "改善の輪に参加", "連絡先（任意）"],
                    [[fmt_ts(s["ts"]), s["score"], SURVEY_USEFUL.get(s.get("useful", ""), ""), "／".join(title(p) for p in s.get("favorites", [])), s.get("try", ""),
                      SURVEY_LEVELS.get(s.get("level", ""), ""), "／".join(s.get("topics", [])), s.get("comment", ""), "○" if s.get("connect") else "", s.get("contact", "")]
                     for s in self.survey_list()])
        if what == "lounge":
            return (["日時", "別名", "種類", "テーマ", "内容", "話を聞きたい人", "連絡先（任意）"],
                    [[fmt_ts(c["ts"]), c["alias"], c["kind_label"], "／".join(c["tags"]), c["text"], "／".join(c["hands"]), c["contact"]]
                     for c in self.cards_admin()])
        if what == "views":
            views = self.views_by_panel()
            return ["パネル", "カテゴリ", "閲覧者数"], [[title(pid), cat(pid), n] for pid, n in sorted(views.items(), key=lambda kv: -kv[1])]
        return [], []


# ==============================================================================================================
# ■ PanelStore（展示パネル）
#   展示パネル（PDF）
#   ================
#   `panels/` フォルダに置いた PDF を「改善事例のパネル」として読み込み、
#   3D 会場に並べるための配置計算・ページ画像のレンダリング・コメントの保存を行う（いいねシールは kaizen 側の記録）。
#
#   - サブフォルダ名がカテゴリになる（例: panels/製造/段取り改善.pdf → カテゴリ「製造」）
#   - 任意で panels/panels.json にタイトルやチーム名を書ける（管理者画面からも編集できる）:
#       {"製造/段取り改善.pdf": {"title": "段取り時間の短縮", "team": "第2製造課", "desc": "...", "hidden": false, "order": 1},
#        "_categories": ["製造", "品質", "事務", "安全"]}
#   - 配置は set_layout() で渡す設定（管理者画面の「配置」）に従う:
#       sphere  : 中央広場を囲む球面（上下は少しつぶした楕円体）に小島を立体的に散らす（既定）。全部が中心を向くので広場から見渡せる
#       islands : 展示ごとの小島を会場じゅうに（水平に）散らす。同じカテゴリは同じ方角にかたまる
#       rings   : 中央広場を囲む同心円のリングにカテゴリ順に並べる
#       hall    : 1 か所のホールに格子状に並べる（旧方式）
#   - ページ画像の生成には PyMuPDF (pip install pymupdf) を使う。無い場合はブラウザで PDF を直接開く。
#   - コメントは panels/.oz_reactions.json に保存される（再起動しても残る）。
# ==============================================================================================================
try:
    import fitz  # type: ignore  # PyMuPDF
except Exception:  # pragma: no cover - 任意依存
    fitz = None

HALL = {"x": 0, "y": 60, "z": -1500}   # hall モードのときの会場中心
COLS, ROWS = 8, 4                       # hall モード：1フロア 8列 × 4行
PER_LEVEL = COLS * ROWS
DX, DZ, DY = 300, 360, 520
THUMB_W, PAGE_W = 640, 1800             # 3D 用サムネイル幅・ビューア用ページ幅（px）
MAX_COMMENT = 200
ISLAND_MAX_R = 3250                     # islands モード：小島を置く外側の半径（ゾーンの島は半径 3100 の円周上）
SHELL_CENTER_Y = 200.0                  # sphere モード：球殻の中心の高さ
SHELL_SQUASH = 0.6                      # sphere モード：上下のつぶし（世界の高さ ±2200 に収める）
DEFAULT_LAYOUT = {"mode": "sphere", "shell_radius": 2500, "island_spacing": 650, "first_radius": 1150, "ring_spacing": 500, "board_gap": 300, "rise": 120,
                  "rings_per_level": 4, "level_height": 560, "base_y": 40, "avenue_half_width": 420}
META_KEYS = ("title", "team", "desc", "category", "hidden", "order")
_BAD_CHARS = re.compile(r'[\\/:*?"<>|\r\n\t\0]')


def safe_name(name: str, default: str = "file") -> str:
    name = _BAD_CHARS.sub("_", str(name or "")).strip(" .")
    return name[:120] or default


class PanelStore:
    def __init__(self, directory: Path, layout: Optional[dict] = None, db: Optional[Database] = None):
        self.dir = Path(directory)
        self.db = db or Database(None)                    # コメントの保存先（SQLite）。None はメモリ上（テスト用）
        self.cache = self.dir / ".cache"
        self.trash = self.dir / ".trash"
        self.rfile = self.dir / ".oz_reactions.json"     # 2026-12 までのコメントの保存先（初回に SQLite へ取り込む）
        self.mfile = self.dir / "panels.json"
        self.lock = threading.RLock()
        self.render_lock = threading.Lock()
        self.layout: dict = dict(DEFAULT_LAYOUT)
        if layout:
            self.layout.update({k: v for k, v in layout.items() if k in DEFAULT_LAYOUT})
        self.panels: Dict[str, dict] = {}      # 公開中（hidden でない）パネル
        self.all_panels: Dict[str, dict] = {}  # hidden を含む全パネル（管理者用）
        self.order: List[str] = []
        self.categories: List[dict] = []
        self.category_order: List[str] = []
        self.levels = 1
        self.reactions: Dict[str, dict] = {}
        self._scanned = 0.0
        self._pages_cache: Dict[str, Tuple[float, int, float]] = {}
        self._load_reactions()

    # ------------------------------------------------------------ 基本
    @property
    def available(self) -> bool:
        return fitz is not None

    def set_layout(self, layout: dict) -> None:
        with self.lock:
            self.layout.update({k: v for k, v in (layout or {}).items() if k in DEFAULT_LAYOUT})
            self.scan(force=True)

    def _load_reactions(self) -> None:
        """コメントを SQLite から読む。表が空で旧 .oz_reactions.json が残っていれば取り込んで、旧ファイルは *.migrated に改名する"""
        self.reactions = {}
        for r in self.db.query("SELECT id, panel, acc, name, body, ts FROM comments ORDER BY ts, rowid"):
            self._react(r["panel"])["comments"].append({"id": r["id"], "by": r["acc"], "name": r["name"], "text": r["body"], "ts": float(r["ts"])})
        if self.reactions or not self.rfile.exists():
            return
        try:
            legacy = json.loads(self.rfile.read_text(encoding="utf-8"))
        except Exception as exc:
            print(f"[oz.panels] 旧ファイルを読めません（取り込みません）: {self.rfile} ({exc})")
            return
        if isinstance(legacy, dict):
            rows = []
            for pid, r in legacy.items():
                for c in (r.get("comments", []) if isinstance(r, dict) else []):
                    if isinstance(c, dict) and c.get("text"):
                        rows.append((str(c.get("id") or f"c{len(rows)}"), str(pid), c.get("by"), c.get("name"), str(c["text"]), float(c.get("ts") or 0)))
            self.db.executemany("INSERT OR REPLACE INTO comments (id, panel, acc, name, body, ts) VALUES (?,?,?,?,?,?)", rows)
            for cid, pid, by, name, text, ts in rows:
                self._react(pid)["comments"].append({"id": cid, "by": by, "name": name, "text": text, "ts": ts})
        retire_legacy_file(self.rfile)

    def _react(self, pid: str) -> dict:
        r = self.reactions.get(pid)
        if r is None:
            r = {"comments": []}
            self.reactions[pid] = r
        return r

    # ------------------------------------------------------------ マニフェスト（panels.json）
    def _read_manifest(self) -> Dict[str, dict]:
        if not self.mfile.exists():
            return {}
        try:
            data = json.loads(self.mfile.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                return {str(k): v for k, v in data.items()}
        except Exception as exc:
            print("panels.json read error:", exc)
        return {}

    def _write_manifest(self, manifest: Dict[str, dict]) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        tmp = self.mfile.with_suffix(".tmp")
        tmp.write_text(json.dumps(manifest, ensure_ascii=False, indent=1), encoding="utf-8")
        os.replace(tmp, self.mfile)

    # ------------------------------------------------------------ 走査
    def scan(self, force: bool = False) -> None:
        with self.lock:
            now = time.time()
            if not force and now - self._scanned < 5:
                return
            self._scanned = now
            self.dir.mkdir(parents=True, exist_ok=True)
            manifest = self._read_manifest()
            raw_cats = manifest.get("_categories")
            cat_order = [str(c) for c in raw_cats] if isinstance(raw_cats, list) else []
            found: List[dict] = []
            for p in sorted(self.dir.rglob("*.pdf")):
                rel_path = p.relative_to(self.dir)
                if any(part.startswith(".") for part in rel_path.parts):
                    continue
                rel = rel_path.as_posix()
                pid = hashlib.sha1(rel.encode("utf-8")).hexdigest()[:10]
                meta = manifest.get(rel) or manifest.get(p.name) or {}
                if not isinstance(meta, dict):
                    meta = {}
                category = str(meta.get("category") or (p.parent.name if p.parent != self.dir else "一般"))
                try:
                    st = p.stat()
                except OSError:
                    continue
                try:
                    order = int(meta.get("order", 0) or 0)
                except (TypeError, ValueError):
                    order = 0
                found.append({
                    "id": pid, "rel": rel, "path": str(p),
                    "title": str(meta.get("title") or p.stem), "team": str(meta.get("team") or ""),
                    "desc": str(meta.get("desc") or ""), "category": category,
                    "hidden": bool(meta.get("hidden", False)), "order": order,
                    "mtime": st.st_mtime, "size": st.st_size,
                })
            rank = {c: i for i, c in enumerate(cat_order)}
            found.sort(key=lambda d: (rank.get(d["category"], len(rank)), d["category"], d["order"], d["title"]))
            visible = [d for d in found if not d["hidden"]]
            mode = self.layout.get("mode")
            slots = (self._sphere_slots(len(visible)) if mode == "sphere" else
                     self._island_slots(len(visible)) if mode == "islands" else
                     self._ring_slots(len(visible)) if mode == "rings" else self._grid_slots(len(visible)))
            cats: List[dict] = []
            last = None
            for i, d in enumerate(visible):
                d["index"] = i
                d["pos"] = slots[i]
                d["pages"], d["aspect"] = self._page_info(d)
                if d["category"] != last:
                    cats.append({"category": d["category"], "first": d["id"], "pos": dict(d["pos"])})
                    last = d["category"]
            if mode in ("islands", "sphere"):  # カテゴリの看板は、そのカテゴリの島々の真ん中の上空に
                for c in cats:
                    ps = [d["pos"] for d in visible if d["category"] == c["category"]]
                    c["pos"] = {"x": round(sum(p["x"] for p in ps) / len(ps), 1), "y": round(max(p["y"] for p in ps), 1),
                                "z": round(sum(p["z"] for p in ps) / len(ps), 1)}
            for d in found:
                if d["hidden"]:
                    d["index"] = -1
                    d["pos"] = {"x": 0, "y": 0, "z": 0, "yaw": 0, "level": 0, "ring": 0}
                    d["pages"], d["aspect"] = self._page_info(d)
            self.all_panels = {d["id"]: d for d in found}
            self.panels = {d["id"]: d for d in visible}
            self.order = [d["id"] for d in visible]
            self.categories = cats
            self.levels = max(1, max((s.get("level", 0) for s in slots), default=0) + 1)
            self.category_order = cat_order

    def _sphere_slots(self, n: int) -> List[dict]:
        """球面配置：中央広場を中心にした球殻（上下は少しつぶした楕円体）に、フィボナッチ球でほぼ等間隔に散らす。
        すべての板が中心を向くので、広場から見上げ・見下ろすとどの板も重ならない。奥行き（半径）は板ごとに少し変える。
        入口の大通り（+z）の方角と、ゾーンの島の方角（島の高さから、その中心に立つ掲示板の上まで）は空ける。候補を方位角順に並べてカテゴリ順に割り当てるので、
        同じカテゴリは同じ方角の縦の帯にまとまる。"""
        L = self.layout
        R = float(L.get("shell_radius", 2500))
        golden = math.pi * (3 - math.sqrt(5))
        M = 96
        zone_dirs = [(math.atan2(zn["x"], zn["z"]), float(zn["y"])) for zn in ZONES if zn["id"] not in ("plaza", "expo")]

        def near_az(a: float, b: float, tol: float) -> bool:
            return abs(((a - b + math.pi) % (2 * math.pi)) - math.pi) < tol

        cands: List[Tuple[float, float, float, float]] = []
        for i in range(M):
            v = 1 - 2 * (i + 0.5) / M                      # 上(+1)から下(-1)へ
            rr = math.sqrt(max(0.0, 1 - v * v))
            th = i * golden
            x, z = math.cos(th) * rr, math.sin(th) * rr
            az, elev = math.atan2(x, z), math.atan2(v, rr)
            if abs(elev) > math.radians(55):                                                   # 真上・真下は使わない（見上げきれない）
                continue
            if abs(az) < math.radians(16) and math.radians(-40) < elev < math.radians(28):   # 入口の大通りとゲートの方角
                continue
            y_world = SHELL_CENTER_Y + v * SHELL_SQUASH * R
            # ゾーンの島の方角：島の高さの下（-700：板の中心は足元より 256 上にあり、近づき判定 560 に入らないように）から、
            # 島の中心に立つ掲示板の上（+950）まで空ける（板の正面に立って眺めても展示が重ならず、展示の「見る」ボタンにもならない）
            if any(near_az(az, za, math.radians(12)) and -700 <= y_world - zy <= 950 for za, zy in zone_dirs):
                continue
            cands.append((az, x, v * SHELL_SQUASH, z))
        cands.sort()
        slots: List[dict] = []
        for i in range(max(1, n)):
            _, x, y, z = cands[i % len(cands)]
            layer = i // len(cands)
            r = R + 220 * math.sin(i * 2.399) + layer * 700         # 奥行きは板ごとに少し違う（重ならない範囲で）
            px, py, pz = x * r, SHELL_CENTER_Y + y * r, z * r
            pitch = math.atan2(py - SHELL_CENTER_Y, math.hypot(px, pz)) * 0.6    # 上の板は少し下を、下の板は少し上を向く
            slots.append({"x": round(px, 1), "y": round(py, 1), "z": round(pz, 1), "yaw": round(math.atan2(-px, -pz), 4),
                          "pitch": round(pitch, 4), "ring": 0, "level": layer})
        return slots

    def _island_slots(self, n: int) -> List[dict]:
        """会場じゅうに散らばる小島の配置。黄金角の渦巻きでほぼ等間隔に候補を作り、入口の大通りとゾーンの島のまわりは避ける。
        候補を方角順に並べてからカテゴリ順に割り当てるので、同じカテゴリの展示は同じ方角にかたまる。高さは島ごとに少しずつ違う。"""
        L = self.layout
        r0, gap = max(700.0, float(L["first_radius"])), max(300.0, float(L.get("island_spacing", 650)))
        c = gap / 1.9                                   # 渦巻きの密度：隣の島との距離がおよそ gap になる
        avenue = float(L["avenue_half_width"]) + 250
        golden = math.pi * (3 - math.sqrt(5))
        cands: List[Tuple[float, float, float]] = []
        k = 0
        while True:
            r = math.sqrt(r0 * r0 + k * c * c)
            if r > ISLAND_MAX_R:
                break
            th = k * golden
            x, z = r * math.sin(th), r * math.cos(th)
            k += 1
            if abs(x) < avenue and z > 2300:            # 入口の大通り
                continue
            if any(math.hypot(x - zn["x"], z - zn["z"]) < zn["r"] + 420 for zn in ZONES):
                continue
            cands.append((math.atan2(x, z), x, z))
        cands.sort()
        slots: List[dict] = []
        if not cands:
            return self._ring_slots(n)
        for i in range(max(1, n)):
            _, x, z = cands[i % len(cands)]
            level = i // len(cands)                     # 候補より多ければ上の階層に
            y = float(L["base_y"]) + 60 + 220 * math.sin(i * 2.399) + level * float(L["level_height"])
            slots.append({"x": round(x, 1), "y": round(y, 1), "z": round(z, 1), "yaw": round(math.atan2(-x, -z), 4), "ring": 0, "level": level})
        return slots

    def _ring_slots(self, n: int) -> List[dict]:
        """中央広場を囲む同心円リング上の配置。入口の大通り（+z 方向）は空けておく。"""
        L = self.layout
        slots: List[dict] = []
        level = 0
        while len(slots) < max(1, n) and level < 8:
            for k in range(int(L["rings_per_level"])):
                R = float(L["first_radius"]) + k * float(L["ring_spacing"])
                y = float(L["base_y"]) + k * float(L["rise"]) + level * float(L["level_height"])
                gap = math.atan2(float(L["avenue_half_width"]), R)
                usable = math.tau - 2 * gap
                m = int(usable * R // float(L["board_gap"]))
                if m <= 0:
                    continue
                dth = usable / m
                for i in range(m):
                    th = gap + dth * (i + 0.5)
                    x, z = R * math.sin(th), R * math.cos(th)
                    slots.append({"x": round(x, 1), "y": round(y, 1), "z": round(z, 1), "yaw": round(math.atan2(-x, -z), 4),
                                  "ring": k, "level": level, "theta": round(th, 4), "radius": R})
            level += 1
        return slots

    @staticmethod
    def _grid_slots(n: int) -> List[dict]:
        slots: List[dict] = []
        for i in range(max(1, n)):
            level, rem = divmod(i, PER_LEVEL)
            r, c = divmod(rem, COLS)
            slots.append({"x": HALL["x"] + (c - (COLS - 1) / 2) * DX, "y": HALL["y"] + level * DY,
                          "z": HALL["z"] - (ROWS - 1) / 2 * DZ + r * DZ, "yaw": 0, "level": level, "ring": 0})
        return slots

    def _page_info(self, d: dict) -> Tuple[int, float]:
        """ページ数と 1 ページ目の縦横比（幅/高さ）。PowerPoint 由来の横長 PDF なら 1.78 前後"""
        key = d["path"]
        cached = self._pages_cache.get(key)
        if cached and cached[0] == d["mtime"]:
            return cached[1], cached[2]
        n, aspect = 1, 0.707
        if fitz is not None:
            try:
                with fitz.open(d["path"]) as doc:
                    n = max(1, doc.page_count)
                    r = doc[0].rect
                    if r.width > 0 and r.height > 0:
                        aspect = round(r.width / r.height, 3)
            except Exception as exc:
                print("pdf open error:", d["rel"], exc)
        self._pages_cache[key] = (d["mtime"], n, aspect)
        return n, aspect

    # ------------------------------------------------------------ 出力
    def public(self, d: dict) -> dict:
        r = self.reactions.get(d["id"], {})
        return {
            "id": d["id"], "title": d["title"], "team": d["team"], "desc": d["desc"], "category": d["category"],
            "pages": d["pages"], "aspect": d.get("aspect", 0.707), "index": d["index"], "pos": d["pos"], "file": d["rel"],
            "ver": int(d["mtime"]),  # 画像 URL のキャッシュ破棄用（PDF を差し替えると変わる）
            "comments": len(r.get("comments", [])),
            "recent_comments": self._recent(r),   # 3D の板のわきに小さく出す最新 3 件
        }

    def summary(self) -> dict:
        self.scan()
        with self.lock:
            return {
                "available": self.available, "hall": HALL, "levels": self.levels,
                "layout": dict(self.layout, cols=COLS, rows=ROWS, dx=DX, dz=DZ, dy=DY),
                "panels": [self.public(self.panels[i]) for i in self.order],
                "categories": self.categories, "count": len(self.order),
            }

    def get(self, pid: str) -> Optional[dict]:
        self.scan()
        with self.lock:
            d = self.panels.get(pid)
            if d is None:
                return None
            r = self.reactions.get(pid, {})
            out = self.public(d)
            out["comment_list"] = [{k: v for k, v in c.items() if k != "by"} for c in list(r.get("comments", []))[-100:]]
            return out

    def neighbors(self, pid: str) -> Tuple[Optional[str], Optional[str]]:
        with self.lock:
            if pid not in self.panels:
                return None, None
            i = self.order.index(pid)
            return (self.order[i - 1] if i > 0 else None, self.order[i + 1] if i + 1 < len(self.order) else None)

    # ------------------------------------------------------------ 管理者
    def admin_list(self) -> dict:
        self.scan(force=True)
        with self.lock:
            items = []
            for d in sorted(self.all_panels.values(), key=lambda d: (d["index"] if d["index"] >= 0 else 10 ** 6, d["category"], d["title"])):
                r = self.reactions.get(d["id"], {})
                items.append({**self.public(d), "hidden": d["hidden"], "order": d["order"], "size": d["size"], "mtime": d["mtime"],
                              "comment_list": [{k: v for k, v in c.items() if k != "by"} for c in r.get("comments", [])]})
            cats = sorted({d["category"] for d in self.all_panels.values()}, key=lambda c: (self.category_order.index(c) if c in self.category_order else 10 ** 6, c))
            return {"panels": items, "categories": cats, "category_order": list(self.category_order), "count": len(items),
                    "visible": len(self.order), "available": self.available, "dir": str(self.dir), "layout": dict(self.layout)}

    def set_meta(self, pid: str, meta: dict) -> Optional[dict]:
        with self.lock:
            d = self.all_panels.get(pid) or self.panels.get(pid)
            if d is None:
                return None
            manifest = self._read_manifest()
            entry = manifest.get(d["rel"])
            if not isinstance(entry, dict):
                entry = dict(manifest.get(Path(d["rel"]).name) or {}) if isinstance(manifest.get(Path(d["rel"]).name), dict) else {}
            for k in META_KEYS:
                if k not in meta:
                    continue
                v = meta[k]
                if k == "hidden":
                    entry["hidden"] = bool(v)
                elif k == "order":
                    try:
                        entry["order"] = int(v)
                    except (TypeError, ValueError):
                        entry.pop("order", None)
                else:
                    s = " ".join(str(v or "").split())[:200 if k != "desc" else 600]
                    if k == "category":
                        s = safe_name(s, "")
                    if s:
                        entry[k] = s
                    else:
                        entry.pop(k, None)
            manifest[d["rel"]] = entry
            self._write_manifest(manifest)
            self.scan(force=True)
            d2 = self.all_panels.get(pid)
            return {**self.public(d2), "hidden": d2["hidden"], "order": d2["order"]} if d2 else None

    def set_category_order(self, cats: List[str]) -> List[str]:
        with self.lock:
            manifest = self._read_manifest()
            clean = [safe_name(c, "") for c in cats if isinstance(c, str)]
            manifest["_categories"] = [c for c in clean if c]
            self._write_manifest(manifest)
            self.scan(force=True)
            return list(self.category_order)

    def save_upload(self, filename: str, data: bytes, category: str) -> Optional[str]:
        """アップロードされた PDF を panels/<category>/ に保存し、パネル ID を返す。"""
        if not data[:5].startswith(b"%PDF"):
            raise ValueError(f"{filename} は PDF ではありません。")
        name = safe_name(Path(filename or "panel.pdf").name, "panel.pdf")
        if not name.lower().endswith(".pdf"):
            name += ".pdf"
        cat = safe_name(category, "")
        folder = self.dir / cat if cat else self.dir
        folder.mkdir(parents=True, exist_ok=True)
        target = folder / name
        stem, k = target.stem, 2
        while target.exists():
            target = folder / f"{stem} ({k}).pdf"
            k += 1
        tmp = target.with_suffix(".part")
        tmp.write_bytes(data)
        os.replace(tmp, target)
        rel = target.relative_to(self.dir).as_posix()
        with self.lock:
            self.scan(force=True)
        return hashlib.sha1(rel.encode("utf-8")).hexdigest()[:10]

    def delete(self, pid: str) -> Optional[str]:
        """PDF を panels/.trash/ に移動する（完全には消さない）。"""
        with self.lock:
            d = self.all_panels.get(pid)
            if d is None:
                return None
            self.trash.mkdir(parents=True, exist_ok=True)
            dest = self.trash / f"{int(time.time())}_{Path(d['rel']).name}"
            shutil.move(d["path"], dest)
            manifest = self._read_manifest()
            if d["rel"] in manifest:
                del manifest[d["rel"]]
                self._write_manifest(manifest)
            self._pages_cache.pop(d["path"], None)
            self.scan(force=True)
            return d["title"]

    def delete_comment(self, pid: str, cid: str) -> bool:
        with self.lock:
            r = self.reactions.get(pid)
            if not r:
                return False
            before = len(r.get("comments", []))
            r["comments"] = [c for c in r.get("comments", []) if c.get("id") != cid]
            if len(r["comments"]) != before:
                self.db.execute("DELETE FROM comments WHERE panel = ? AND id = ?", (pid, cid))
                return True
            return False

    def reset_reactions(self) -> None:
        with self.lock:
            self.reactions = {}
            self.db.clear("comments")

    def all_comments(self) -> List[dict]:
        with self.lock:
            out = []
            for pid, r in self.reactions.items():
                d = self.all_panels.get(pid)
                for c in r.get("comments", []):
                    out.append({"panel_id": pid, "panel": d["title"] if d else pid, "id": c.get("id"), "name": c.get("name"),
                                "text": c.get("text"), "ts": c.get("ts")})
            out.sort(key=lambda c: -(c["ts"] or 0))
            return out

    # ------------------------------------------------------------ 画像
    def page_image(self, pid: str, n: int, thumb: bool = False) -> Optional[Path]:
        self.scan()
        with self.lock:
            d = self.all_panels.get(pid)
        if d is None or fitz is None:
            return None
        n = max(0, min(d["pages"] - 1, int(n)))
        base = self.cache / pid
        width = THUMB_W if thumb else PAGE_W
        stem = f"{'t' if thumb else 'p'}{n}_{width}"
        for ext in (".jpg", ".png"):
            out = base / (stem + ext)
            if out.exists() and out.stat().st_mtime >= d["mtime"]:
                return out
        with self.render_lock:
            out = base / (stem + ".jpg")
            if out.exists() and out.stat().st_mtime >= d["mtime"]:
                return out
            base.mkdir(parents=True, exist_ok=True)
            try:
                with fitz.open(d["path"]) as doc:
                    page = doc[n]
                    zoom = width / max(1.0, page.rect.width)
                    pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), alpha=False)
                    try:
                        pix.save(str(out), output="jpeg", jpg_quality=82)
                    except Exception:
                        out = out.with_suffix(".png")
                        pix.save(str(out))
                return out
            except Exception as exc:
                print("pdf render error:", d["rel"], exc)
                return None

    def pdf_path(self, pid: str) -> Optional[Path]:
        self.scan()
        with self.lock:
            d = self.all_panels.get(pid)
            return Path(d["path"]) if d else None

    # ------------------------------------------------------- コメント
    @staticmethod
    def _recent(r: dict, n: int = 3) -> List[dict]:
        """最新 n 件のコメント（新しい順）。書いた人の内部キー（by）は出さない"""
        return [{k: v for k, v in c.items() if k != "by"} for c in list(r.get("comments", []))[-n:]][::-1]

    def recent_comments(self, pid: str, n: int = 3) -> List[dict]:
        with self.lock:
            return self._recent(self.reactions.get(pid, {}), n)

    def comment_count(self, pid: str) -> int:
        with self.lock:
            return len(self.reactions.get(pid, {}).get("comments", []))

    def comment(self, pid: str, aid: str, name: str, text: str, max_len: int = MAX_COMMENT) -> Optional[dict]:
        self.scan()
        text = " ".join(str(text).split())[:max(20, int(max_len))]
        if not text:
            return None
        with self.lock:
            if pid not in self.panels:
                return None
            r = self._react(pid)
            c = {"id": f"c{int(time.time() * 1000)}{uuid.uuid4().hex[:4]}", "by": aid, "name": name, "text": text, "ts": time.time()}
            r["comments"].append(c)
            dropped = r["comments"][:-500]
            if dropped:
                r["comments"] = r["comments"][-500:]
            with self.db.tx() as con:
                con.execute("INSERT OR REPLACE INTO comments (id, panel, acc, name, body, ts) VALUES (?,?,?,?,?,?)", (c["id"], pid, aid, name, text, c["ts"]))
                con.executemany("DELETE FROM comments WHERE panel = ? AND id = ?", [(pid, d["id"]) for d in dropped])
            return {"comment": c, "comments": len(r["comments"]), "title": self.panels[pid]["title"]}


# ######################################################################################################################
# 第 4 部  アプリ（Context・ルート・組み立て）
#   Flask アプリとルート
#   ====================
#   節の順：
#     1. Context        部品（settings / world / panels / kaizen / hub / auth / db）をまとめた共有コンテキストと、ルートが使うヘルパー
#     2. ルート          ページ配信・認証・展示パネル・いいね投票・改善相談・クイズ・交換所とセキュリティ・ラウンジとアンケート・管理者 API・WebSocket
#                       （機能ごとに register_xxx(app, ctx) が Blueprint を登録する）
#     3. 組み立て        Flask アプリを作り、部品を組み立てて、ルートを登録する
#   依存：auth.py（社員ID 連携。本番の LDAP API に合わせて差し替える単体ファイル）と第 1〜3 部
#
#   起動:  flask --app app run --port 8000      （LAN に公開するなら --host 0.0.0.0）
# ######################################################################################################################
# ==============================================================================================================
# ■ 共有コンテキスト
#   共有コンテキスト
#   ================
#   サーバーの部品（設定・ワールド・パネル・改善機能・配信ハブ・認証）と、
#   各ルートが使う小さなヘルパー（リクエスト解釈／権限確認／ポイント付与／全員への通知）をひとまとめにしたもの。
#   各ルートの節は register_xxx(app, ctx) でこれを受け取る。
# ==============================================================================================================
class Context:
    HIJACKED_MSG = "乗っ取られているため操作できません。拘束時間が過ぎると、セキュリティの確認のあと解放されます。"

    def __init__(self, *, app, settings, world, panels, kaizen, hub, lock: threading.RLock, db=None) -> None:
        self.app = app
        self.db = db                        # SQLite（第 1 部の Database）。参加者が書き込んだデータの保存先
        self.settings = settings
        self.world = world
        self.panels = panels
        self.kaizen = kaizen
        self.hub = hub
        self.auth = auth                    # 社員ID 連携（auth.py）。authenticate() の戻り値の形だけに依存する
        self.lock = lock
        self.loop = None                    # WorldLoop（下の「組み立て」の節でセットする）

    # ------------------------------------------------------------ リクエストの解釈
    @staticmethod
    def body() -> dict:
        data = request.get_json(silent=True)
        return data if isinstance(data, dict) else {}

    @staticmethod
    def err(status: int, detail: str):
        resp = jsonify({"detail": detail})
        resp.status_code = status
        return resp

    @staticmethod
    def as_int(v, default: int, lo: int, hi: int) -> int:
        try:
            n = int(v)
        except (TypeError, ValueError):
            n = default
        return max(lo, min(hi, n))

    # ------------------------------------------------------------ 認証・権限
    def current_eid(self) -> Optional[str]:
        return auth.read_session(request.cookies.get(auth.COOKIE_NAME))

    def is_admin_req(self, eid: Optional[str]) -> bool:
        return auth.is_admin(eid)

    def guard(self, aid: Optional[str]) -> Tuple[Optional[str], Optional[object]]:
        """ログイン済みで、かつ avatar_id が本人のものかを確認する。戻り値 (社員ID, エラー応答)"""
        eid = self.current_eid()
        if not eid:
            return None, self.err(401, "ログインが必要です。画面を再読み込みして社員IDでログインしてください。")
        if aid is not None:
            av = self.world.avatars.get(aid)
            if av is None or av.acc_key != auth.account_key(eid):
                return None, self.err(403, "このアバターを操作する権限がありません。")
        return eid, None

    def check(self, aid: Optional[str], feature: Optional[str] = None, closed: str = "") -> Tuple[Optional[str], Optional[object]]:
        """guard に加えて、機能が ON か（feature）・乗っ取られていないかも確かめる。参加者が投稿・投票・交換するルートの定型"""
        eid, e = self.guard(aid)
        if e:
            return None, e
        if feature and not self.feature(feature):
            return None, self.err(403, closed)
        if aid and self.hijacked(aid):
            return None, self.err(403, self.HIJACKED_MSG)
        return eid, None

    def display_name(self, aid: str) -> str:
        av = self.world.avatars.get(aid)
        return av.name if av else "誰か"

    # ------------------------------------------------------------ 設定・ポイント
    def pts(self, key: str, default: int = 0) -> int:
        """その行動の配点（管理者設定）。ポイント機能が OFF なら常に 0"""
        if not self.feature("points"):
            return 0
        v = self.settings.value("points", key)
        return int(v) if v is not None else default

    def feature(self, key: str) -> bool:
        return self.settings.feature(key)

    def account(self, aid: str) -> dict:
        """アバターの口座（改善ポイント・持ち物・装備）。応答に添えるときはこれで読む"""
        with self.lock:
            return self.world.account(aid)

    def award(self, aid: str, pts: int) -> dict:
        """改善ポイントを加えて口座を返す（pts が 0 なら読むだけ）"""
        with self.lock:
            acc = self.world.account(aid)
            if pts and self.feature("points"):
                acc["points"] += pts
            return acc

    def hijacked(self, aid: str) -> bool:
        """乗っ取られている参加者か（乗っ取られている間は投稿・投票・交換ができない）"""
        return self.world.is_hijacked(aid)

    def open_flags(self, *keys: str) -> dict:
        """受付中かどうか（features の ON/OFF）をクライアントに渡す形に"""
        return {k: self.feature(k) for k in keys}

    # ------------------------------------------------------------ 全員への通知
    def client_settings(self) -> dict:
        return {**self.settings.public(), "zones": self.world.zones, "gate": GATE}

    def broadcast_settings(self) -> None:
        self.hub.broadcast({"t": "settings", **self.client_settings()})

    def panels_changed(self) -> None:
        """パネルの追加・編集・配置変更を全員に知らせる（クライアントは一覧と 3D の板を作り直す）"""
        self.hub.broadcast({"t": "panels_changed", "count": len(self.panels.order), "ts": time.time()})

    def announce(self, text: str, kind: str = "info", seconds: int = 20) -> None:
        with self.lock:
            self.world._log("announce", f"お知らせ：{text}")
        self.hub.broadcast({"t": "event", "kind": "announce", "text": text, "level": kind, "seconds": seconds, "ts": time.time()})

    # ------------------------------------------------------------ 行動の実況（会場チャット）
    OPEN_NAMES = {"expo": "展示パネル一覧", "help": "あそびかた"}

    def activity(self, aid: str, text: str, kind: str = "", icon: str = "", min_gap: float = 0.0) -> None:
        """参加者の行動を「●●が、○○しました」として会場チャットに流す（features.activity が ON のとき）。
        text は「が、」の後ろ。文面は必ずサーバーで組み立て、クライアントから届いた文字列はそのまま使わない"""
        if not aid or not self.feature("activity"):
            return
        with self.lock:
            msg = self.world.activity(aid, text, kind, icon, min_gap)
        if msg:
            self.hub.broadcast(msg)

    def user_act(self, aid: str, m: dict) -> None:
        """クライアントから届く操作の通知（島に移動・画面を開く・ゲートをくぐる・結果を見る・パネルへ飛ぶ）。
        知らない種類・知らない id は無視する"""
        kind = str(m.get("kind", ""))
        zid = str(m.get("zone", "") or "")
        zone = next((z for z in self.world.zones if z["id"] == zid), None)
        if kind == "zone" and zone and zid != "plaza":
            text, icon = f"{zone['name']}に移動しました", "🚶"
        elif kind == "open" and (zone or zid in self.OPEN_NAMES):
            text, icon = f"{self.OPEN_NAMES.get(zid) or zone['name']}の画面を開きました", "🪟"
        elif kind == "gate":
            text, icon = "入場ゲートをくぐって会場に入りました", "🚪"
        elif kind == "results":
            text, icon = "アンケートの結果を見ました", "📊"
        elif kind == "fly":
            p = self.panels.get(str(m.get("panel", "")))
            if p is None:
                return
            text, icon = f"『{p['title']}』のパネルへ飛びました", "✈"
        else:
            return
        self.activity(aid, text, kind, icon, min_gap=0.8)

    def lm_start(self, duration) -> dict:
        if not self.feature("lm_event"):
            return {"ok": False, "msg": "セキュリティ侵害シミュレーションは管理者設定で無効になっています。"}
        d = self.as_int(duration, int(self.settings.value("lm", "default_duration") or 420), 60, 1800)
        with self.lock:
            if self.world.lm.active:
                return {"ok": False, "msg": "すでに襲来が進行中です。", "lm": self.world.lm.public()}
            msgs = self.world.lm_attack(d)
            lm = self.world.lm.public()
        self.hub.broadcast_all(msgs)
        return {"ok": True, "msg": f"セキュリティ侵害シミュレーションを開始しました（{self.world.villain()} が侵入）。", "lm": lm}

    def lm_stop(self) -> dict:
        with self.lock:
            if not self.world.lm.active:
                return {"ok": False, "msg": "襲来は進行していません。", "lm": self.world.lm.public()}
            msgs = self.world.lm_restore()
            lm = self.world.lm.public()
        self.hub.broadcast_all(msgs)
        return {"ok": True, "msg": "管理者権限で業務を正常化しました。", "lm": lm}

    # ------------------------------------------------------------ 設定変更の反映
    def on_settings(self, changed: dict, snap: dict) -> None:
        """管理者画面で設定が変わったときに、サーバー内の各部品へ反映して全員に配る"""
        if "points" in changed or "limits" in changed:
            self.kaizen.configure(snap["points"], snap["limits"])
        if "layout" in changed:
            self.panels.set_layout(snap["layout"])
        roster = None
        with self.lock:
            if "features" in changed:
                self.world.refresh_zones()
            if "world" in changed and "npc_count" in changed["world"]:
                self.world.set_npc_count(snap["world"]["npc_count"])
                self.world.roster_dirty = False
                roster = self.world.roster_msg()
            self.world._log("settings", "管理者が会場の設定を変更：" + "、".join(f"{s}.{k}" for s, keys in changed.items() for k in keys))
        if roster:
            self.hub.broadcast(roster)
        self.broadcast_settings()
        if "layout" in changed:
            self.panels_changed()


# ==============================================================================================================
# ■ ルート：ページ配信と基本情報
#   ページ配信と基本情報（/api/options・/api/status）
# ==============================================================================================================
def register_core(app, ctx) -> None:
    bp = Blueprint("core", __name__)

    @bp.get("/")
    def index():
        return send_from_directory(str(STATIC), "index.html")   # STATIC は「組み立て」の節で定義

    @bp.get("/admin")
    def admin_page():
        return send_from_directory(str(STATIC), "admin.html")

    @bp.get("/api/options")
    def options():
        return jsonify({
            "shapes": SHAPES, "bodies": BODIES, "eyes": EYES, "mouths": MOUTHS, "patterns": PATTERNS, "colors": COLORS,
            "emotes": EMOTES, "world": WORLD, "shop": SHOP_ITEMS,
            "stickers_max": ctx.kaizen.max_stickers,
            "auth": {"mode": auth.mode(), "password_required": True},
            **ctx.client_settings(),
        })

    @bp.get("/api/status")
    def status():
        with ctx.lock:
            st = ctx.world.status()
        st["admin"] = ctx.is_admin_req(ctx.current_eid())
        st["lm_enabled"] = ctx.feature("lm_event")
        return jsonify(st)

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：認証
#   認証：社員IDログイン（auth.authenticate()：固定ローカル管理者 → 社内 LDAP API／ダミー）→ 署名付き Cookie のセッション
# ==============================================================================================================
def register_auth(app, ctx) -> None:
    bp = Blueprint("auth", __name__, url_prefix="/api/auth")
    auth, world, lock = ctx.auth, ctx.world, ctx.lock
    body, err = ctx.body, ctx.err

    def session_info(eid: str) -> dict:
        with lock:
            acc = world.account(auth.account_key(eid))
        admin = ctx.is_admin_req(eid)
        return {"alias": acc.get("alias"), "avatar": acc.get("avatar"), "locked": bool(acc.get("alias")),  # 一度入場したら別名と見た目は固定
                "admin": admin, "local_admin": eid == auth.ADMIN_USER,
                "id_hint": auth.mask_id(eid), "admin_url": "/admin" if admin else None}

    @bp.post("/login")
    def login():
        """社員IDとパスワードを auth.authenticate() で確かめる（gyoumu_kanri と同じ形：成功なら dict(username, display_name, role, source)、失敗なら None）。
        source="local" は会場の管理者、"ldap" は参加者。氏名と役割は管理者画面の参加者一覧のために控える（参加者には送らない）"""
        d = body()
        eid = str(d.get("employee_id", "")).strip()
        pw = str(d.get("password", ""))
        if not auth.valid_id(eid):
            return err(422, "社員IDの形式が正しくありません。")
        if not pw:
            return err(422, "パスワードを入力してください。")
        key = f"{eid}|{request.remote_addr}"
        if not auth.throttle.allow(key):
            return err(429, "失敗が続いたため、しばらく待ってからやり直してください。")
        try:
            info = auth.authenticate(eid, pw)
        except auth.AuthServiceError as exc:   # 認証サーバーにつながらない・エラーを返した
            return err(502, str(exc))
        except Exception as exc:  # 認証サーバー側の予期せぬ障害
            print("auth error:", exc)
            return err(502, "認証サーバーとの通信に失敗しました。管理者に連絡してください。")
        if info is None:
            auth.throttle.fail(key)
            return err(401, "社員IDまたはパスワードが正しくありません。")
        auth.throttle.reset(key)
        username = str(info.get("username") or eid)
        if info.get("source") != "local":
            with lock:
                world.record_identity(auth.account_key(username), info)
        resp = jsonify({"ok": True, "mode": auth.mode(), **session_info(username)})
        resp.set_cookie(auth.COOKIE_NAME, auth.make_session(username), httponly=True, samesite="Lax",
                        max_age=auth.SESSION_SECONDS, secure=request.is_secure)
        return resp

    @bp.get("/me")
    def me():
        eid = ctx.current_eid()
        out = {"authenticated": bool(eid), "mode": auth.mode(), "password_required": True}
        if eid:
            out.update(session_info(eid))
        return jsonify(out)

    @bp.post("/logout")
    def logout():
        resp = jsonify({"ok": True})
        resp.delete_cookie(auth.COOKIE_NAME)
        return resp

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：展示パネル
#   展示パネル：一覧・詳細・閲覧スタンプ・いいねシール・コメント・ページ画像・PDF
# ==============================================================================================================
def register_panels(app, ctx) -> None:
    bp = Blueprint("panels", __name__)
    panels, kaizen, world, hub, settings, auth = ctx.panels, ctx.kaizen, ctx.world, ctx.hub, ctx.settings, ctx.auth
    body, err = ctx.body, ctx.err

    @bp.get("/api/panels")
    def panels_list():
        out = panels.summary()
        counts = kaizen.counts()
        for p in out["panels"]:
            p["stickers"] = counts.get(p["id"], 0)
        eid = ctx.current_eid()
        if eid:
            acc = auth.account_key(eid)
            out["viewed"] = sorted(kaizen.views(acc))
            out["my_stickers"] = kaizen.my_stickers(acc)
            out["stickers_left"] = kaizen.stickers_left(acc)
            out["stamps"] = kaizen.stamps(acc, out["panels"])
        out["features"] = settings.section("features")
        return jsonify(out)

    @bp.get("/api/panels/<pid>")
    def panels_get(pid: str):
        d = panels.get(pid)
        if d is None:
            return err(404, "そのパネルはありません。")
        eid = ctx.current_eid()
        acc = auth.account_key(eid) if eid else ""
        prev_id, next_id = panels.neighbors(pid)
        stuck_by = kaizen.stuck_by(pid)
        d["stickers"] = len(stuck_by)
        d["stuck"] = acc in stuck_by if acc else False
        d["stuck_by"] = [world.alias_of(a) or "名無し" for a in stuck_by[-8:]]   # 貼った人（別名だけ）
        d["stickers_left"] = kaizen.stickers_left(acc) if acc else 0
        d["stickers_max"] = kaizen.max_stickers
        d["viewed"] = pid in kaizen.views(acc) if acc else False
        d["prev"] = prev_id
        d["next"] = next_id
        d["available"] = panels.available
        d["ideas"] = kaizen.ideas_for_panel(pid, acc)
        if acc:
            av = world.avatar_of_account(acc)
            if av is not None and av.hijacked:
                d["locked"] = f"このデータは {world.villain()} に暗号化されました。閲覧・いいね・コメントはできません。セキュリティ本部で正しい対応をとって取り戻してください。"
        d["open"] = ctx.open_flags("likes", "comments")
        return jsonify(d)

    @bp.post("/api/panels/<pid>/view")
    def panels_view(pid: str):
        """パネルを開いた（スタンプラリー）。初めてなら改善ポイント、カテゴリ制覇・全制覇でボーナス。"""
        aid = str(body().get("avatar_id", ""))
        eid, e = ctx.check(aid)
        if e:
            return e
        p = panels.get(pid)
        if p is None:
            return err(404, "そのパネルはありません。")
        acc = auth.account_key(eid)
        first = kaizen.mark_view(acc, pid)
        ctx.activity(aid, f"『{p['title']}』を見ました" + ("（初めて）" if first else ""), "view", "👀")
        pts, notes = 0, []
        summary = panels.summary()
        stamps = kaizen.stamps(acc, summary["panels"])
        if first:
            pts += ctx.pts("view", 10)
            cat = next((p["category"] for p in summary["panels"] if p["id"] == pid), None)
            for c in stamps["categories"]:
                if c["category"] == cat and c["done"] and kaizen.claim_bonus(acc, f"cat:{cat}"):
                    pts += ctx.pts("category", 30)
                    notes.append(f"カテゴリ「{cat}」制覇ボーナス +{ctx.pts('category', 30)}")
            if stamps["all_done"] and kaizen.claim_bonus(acc, "all_panels"):
                pts += ctx.pts("all_panels", 100)
                notes.append(f"全パネル制覇ボーナス +{ctx.pts('all_panels', 100)}")
        return jsonify({"ok": True, "first": first, "points": pts, "notes": notes, "stamps": stamps, "account": ctx.award(aid, pts)})

    @bp.post("/api/panels/<pid>/sticker")
    def panels_sticker(pid: str):
        """いいねシールを貼る／はがす。1 人の枚数は管理者設定（limits.stickers）。初めて貼ったパネルごとに改善ポイント"""
        aid = str(body().get("avatar_id", ""))
        eid, e = ctx.check(aid, "likes", "いいねシールは現在受け付けていません。")
        if e:
            return e
        p = panels.get(pid)
        if p is None:
            return err(404, "そのパネルはありません。")
        acc_key = auth.account_key(eid)
        r = kaizen.stick(acc_key, pid)
        if not r["ok"]:
            return jsonify({**r, "stickers": len(kaizen.stuck_by(pid)), "points": 0, "account": ctx.account(aid)})
        n = len(kaizen.stuck_by(pid))
        pts = ctx.pts("like", 5) if r["stuck"] and kaizen.claim_bonus(acc_key, f"like:{pid}") else 0
        acc = ctx.award(aid, pts)
        name = ctx.display_name(aid)
        ctx.activity(aid, f"『{p['title']}』にいいねシールを貼りました（計 {n} 枚）" if r["stuck"] else f"『{p['title']}』のいいねシールをはがしました", "sticker", "★")
        # 貼ったときは一言つきで全員へ（はがしたときは枚数の更新だけ）。3D の★の積み上げと島のボードが描き直される
        hub.broadcast({"t": "event", "kind": "sticker", "panel": pid, "stickers": n, "by": aid, "stuck": r["stuck"],
                       "text": f"{name} が「{p['title']}」にいいねシールを貼りました（{n} 枚）" if r["stuck"] else None})
        msg = (f"「{p['title']}」にいいねシールを貼りました" if r["stuck"] else f"「{p['title']}」のシールをはがしました") + (f"（+{pts} 改善ポイント）" if pts else "")
        return jsonify({"ok": True, "stuck": r["stuck"], "stickers": n, "left": r["left"], "mine": r["mine"], "points": pts, "account": acc, "msg": msg})

    @bp.post("/api/panels/<pid>/comment")
    def panels_comment(pid: str):
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.check(aid, "comments", "コメントは現在受け付けていません。")
        if e:
            return e
        name = ctx.display_name(aid)
        r = panels.comment(pid, auth.account_key(eid), name, str(d.get("text", "")), int(settings.value("limits", "comment_max") or 200))
        if r is None:
            return err(400, "コメントを入力してください。")
        pts = ctx.pts("comment", 15) if kaizen.claim_bonus(auth.account_key(eid), f"comment:{pid}") else 0
        acc = ctx.award(aid, pts)
        ctx.activity(aid, f"『{r['title']}』にコメントしました：{r['comment']['text'][:40]}", "comment", "💬")
        hub.broadcast({"t": "event", "kind": "panel_comment", "text": f"{name} が「{r['title']}」にコメント：{r['comment']['text'][:40]}",
                       "panel": pid, "comments": r["comments"], "recent": panels.recent_comments(pid), "by": aid})   # recent：板のわきの小さなコメント用
        return jsonify({"ok": True, **r, "points": pts, "account": acc})

    @bp.get("/panels/<pid>/page/<int:n>")
    def panels_page(pid: str, n: int):
        thumb = request.args.get("thumb") in ("1", "true")
        path = panels.page_image(pid, n, thumb=thumb)
        if path is None:
            return err(404, "ページ画像を生成できません（PyMuPDF が必要です）。")
        return send_file(str(path), max_age=3600, conditional=True)

    @bp.get("/panels/<pid>/pdf")
    def panels_pdf(pid: str):
        path = panels.pdf_path(pid)
        if path is None or not path.exists():
            return err(404, "そのパネルはありません。")
        return send_file(str(path), mimetype="application/pdf", as_attachment=False, download_name=path.name, conditional=True)

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：いいね投票
#   いいね投票：いいねシールのランキング（いいね投票の島の棒グラフボードと画面で共用）と結果発表
# ==============================================================================================================
def register_vote(app, ctx) -> None:
    bp = Blueprint("vote", __name__, url_prefix="/api")
    panels, kaizen, settings, auth = ctx.panels, ctx.kaizen, ctx.settings, ctx.auth

    @bp.get("/stickers")
    def stickers():
        """いいねシールのランキング（表示中のパネル全部、多い順）。avatar_id を付けると自分の貼った先と残り枚数も返す"""
        aid = request.args.get("avatar_id") or None
        eid, e = ctx.guard(aid)
        if e:
            return e
        acc = auth.account_key(eid)
        summary = panels.summary()
        counts, mine = kaizen.counts(), kaizen.my_stickers(acc)
        rows = [{"id": p["id"], "title": p["title"], "category": p["category"], "team": p["team"], "stickers": counts.get(p["id"], 0), "mine": p["id"] in mine}
                for p in summary["panels"]]
        rows.sort(key=lambda r: -r["stickers"])   # 同数は会場の並び順（安定ソート）
        return jsonify({"ranking": rows, "total": sum(r["stickers"] for r in rows), "people": kaizen.sticker_people(),
                        "mine": mine, "left": kaizen.stickers_left(acc), "max": kaizen.max_stickers, "open": ctx.feature("likes"),
                        "awards": kaizen.awards_public(), "stamps": kaizen.stamps(acc, summary["panels"]), "points": ctx.pts("like", 5),
                        "event": settings.section("event")})

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：改善相談・KaizenCommunity
#   改善相談：アイデア・相談の投稿と応援（参考にした展示つき）、KaizenCommunity（コミュニティ）への参加登録
# ==============================================================================================================
def register_ideas(app, ctx) -> None:
    bp = Blueprint("ideas", __name__, url_prefix="/api")
    panels, kaizen, hub, settings, auth = ctx.panels, ctx.kaizen, ctx.hub, ctx.settings, ctx.auth
    body, err = ctx.body, ctx.err

    def colab_info(acc: str) -> dict:
        ev = settings.section("event")
        return {"enabled": ctx.feature("colab"), "name": ev.get("colab_name") or "KaizenCommunity", "text": ev.get("colab_text") or "",
                "joined": kaizen.colab_joined(acc), "count": kaizen.colab_count(), "points": ctx.pts("colab", 30)}

    @bp.get("/ideas")
    def ideas():
        aid = request.args.get("avatar_id", "")
        eid, e = ctx.guard(aid)
        if e:
            return e
        acc = auth.account_key(eid)
        summary = panels.summary()
        by_id = {p["id"]: p for p in summary["panels"]}
        return jsonify({
            "ideas": kaizen.with_panel_titles(kaizen.ideas(acc), by_id),
            "panels": [{"id": p["id"], "title": p["title"], "category": p["category"], "team": p["team"]} for p in summary["panels"]],
            "open": ctx.feature("ideas"), "points": ctx.pts("idea", 50), "idea_rewards": int(kaizen.limits.get("idea_rewards", 3)),
            "colab": colab_info(acc), "event": settings.section("event"),
        })

    @bp.post("/ideas")
    def idea_post():
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.check(aid, "ideas", "改善相談は現在受け付けていません。")
        if e:
            return e
        pid = str(d.get("panel_id") or "") or None
        ref = panels.get(pid) if pid else None
        r = kaizen.add_idea(auth.account_key(eid), ctx.display_name(aid), str(d.get("title", "")), str(d.get("text", "")), ref["id"] if ref else None)
        if r is None:
            return err(400, "タイトルと内容を入力してください。")
        r["idea"]["panel_title"] = ref["title"] if ref else None
        pts = ctx.pts("idea", 50) if r["rewarded"] else 0
        acc = ctx.award(aid, pts)
        ctx.activity(aid, f"改善相談に「{r['idea']['title']}」を投稿しました" + (f"（参考：『{ref['title']}』）" if ref else ""), "idea", "💡")
        hub.broadcast({"t": "event", "kind": "idea", "by": aid, "panel": ref["id"] if ref else None,
                       "text": f"{ctx.display_name(aid)} が改善相談に「{r['idea']['title']}」を投稿しました" + (f"（参考：『{ref['title']}』）" if ref else "")})
        return jsonify({"ok": True, "idea": r["idea"], "points": pts, "account": acc, "msg": "投稿しました！" + (f"（+{pts} 改善ポイント）" if pts else "")})

    @bp.post("/ideas/cheer")
    def idea_cheer():
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.guard(aid)
        if e:
            return e
        r = kaizen.cheer_idea(auth.account_key(eid), str(d.get("idea_id", "")))
        if r is None:
            return err(404, "その投稿はありません。")
        ctx.activity(aid, f"改善相談の「{r['title']}」を 👏 応援しました" if r["cheered"] else f"改善相談の「{r['title']}」の応援を取り消しました", "cheer", "👏")
        return jsonify({"ok": True, "idea": r})

    # ------------------------------------------------------------ KaizenCommunity（コミュニティ）
    @bp.post("/colab/join")
    def colab_join():
        """参加登録：押しておくと後日、管理者から説明会の案内が届く。連絡先は任意で、事務局だけが見る"""
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.check(aid, "colab", "参加登録は現在受け付けていません。")
        if e:
            return e
        acc_key = auth.account_key(eid)
        first, _ = kaizen.join_colab(acc_key, ctx.display_name(aid), str(d.get("contact", "")))
        pts = ctx.pts("colab", 30) if first and kaizen.claim_bonus(acc_key, "colab") else 0
        acc = ctx.award(aid, pts)
        name = settings.section("event").get("colab_name") or "KaizenCommunity"
        ctx.activity(aid, f"{name} に参加登録しました" if first else f"{name} の参加登録の連絡先を更新しました", "colab", "🤝")
        msg = f"{name} に参加登録しました。説明会の案内は後日、管理者からメールでお送りします。" if first else "参加登録の連絡先を更新しました。"
        return jsonify({"ok": True, "colab": colab_info(acc_key), "points": pts, "account": acc, "msg": msg + (f"（+{pts} 改善ポイント）" if pts else "")})

    @bp.post("/colab/leave")
    def colab_leave():
        aid = str(body().get("avatar_id", ""))
        eid, e = ctx.guard(aid)
        if e:
            return e
        acc_key = auth.account_key(eid)
        kaizen.leave_colab(acc_key)
        ctx.activity(aid, f"{settings.section('event').get('colab_name') or 'KaizenCommunity'} の参加登録を取り消しました", "colab_leave", "🤝")
        return jsonify({"ok": True, "colab": colab_info(acc_key), "msg": "参加登録を取り消しました。"})

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：改善クイズ
#   改善クイズ：出題・採点・上位者ランキング（クイズ島の掲示板と画面で共用）
# ==============================================================================================================
def register_quiz(app, ctx) -> None:
    bp = Blueprint("quiz", __name__, url_prefix="/api")
    kaizen, world, hub, settings, auth, lock = ctx.kaizen, ctx.world, ctx.hub, ctx.settings, ctx.auth, ctx.lock
    body, err, as_int = ctx.body, ctx.err, ctx.as_int

    def ranking_payload(acc):
        size = int(settings.value("limits", "ranking_size") or 10)
        with lock:
            r = kaizen.quiz_ranking(size, world.alias_of, acc)
        r["enabled"] = ctx.feature("quiz_ranking")
        r["size"] = size
        return r

    @bp.get("/quiz/ranking")
    def quiz_ranking():
        """クイズの上位者（別名のみ）。avatar_id を付けると自分の順位も返す"""
        aid = request.args.get("avatar_id") or None
        eid, e = ctx.guard(aid)
        if e:
            return e
        return jsonify(ranking_payload(auth.account_key(eid)))

    @bp.post("/quiz/start")
    def quiz_start():
        aid = str(body().get("avatar_id", ""))
        eid, e = ctx.check(aid, "quiz", "改善クイズは現在開いていません。")
        if e:
            return e
        ctx.activity(aid, "改善クイズに挑戦を始めました", "quiz", "問")
        return jsonify(kaizen.quiz_start(auth.account_key(eid)))

    @bp.post("/quiz/answer")
    def quiz_answer():
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.guard(aid)
        if e:
            return e
        r = kaizen.quiz_answer(auth.account_key(eid), str(d.get("sid", "")), as_int(d.get("choice"), -1, -1, 9))
        if r is None:
            return err(400, "クイズのセッションが見つかりません。もう一度始めてください。")
        if not ctx.feature("points"):
            r["points"] = 0
        if r["points"]:
            ctx.award(aid, r["points"])
        if r.get("done"):
            hub.broadcast({"t": "event", "kind": "quiz_done", "by": aid, "ranking": bool(r.get("ranking_changed")),
                           "text": f"{ctx.display_name(aid)} が改善クイズに挑戦：{r['score']}/{r['total']} 問正解" + ("（全問正解！）" if r.get("perfect") else "")})
            ctx.activity(aid, f"改善クイズで {r['score']}/{r['total']} 問正解しました" + ("（全問正解！）" if r.get("perfect") else ""), "quiz_done", "🏆")
            r["ranking_data"] = ranking_payload(auth.account_key(eid))
        r["account"] = ctx.account(aid)
        return jsonify(r)

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：交換所・セキュリティ本部
#   ポイント交換所・セキュリティ本部（侵害シミュレーションの開始／復旧・偽の通知・接触クイズ・解放）
# ==============================================================================================================
def register_play(app, ctx) -> None:
    bp = Blueprint("play", __name__, url_prefix="/api")
    world, hub, lock = ctx.world, ctx.hub, ctx.lock
    body, err, as_int = ctx.body, ctx.err, ctx.as_int

    def locked_shop():
        if world.lm.active:
            return err(403, f"{world.villain()} の侵入対応中のため、交換所は停止しています。")
        return None

    # ------------------------------------------------------------ 交換所
    @bp.post("/shop/buy")
    def shop_buy():
        d = body()
        aid = str(d.get("avatar_id", ""))
        _, e = ctx.check(aid, "shop", "交換所は現在閉まっています。")
        if e:
            return e
        e = locked_shop()
        if e:
            return e
        with lock:
            ok, msg = world.buy(aid, str(d.get("item_id", "")))
            acc = world.account(aid)
        if ok:
            item = SHOP_BY_ID.get(str(d.get("item_id", "")))
            ctx.activity(aid, f"ポイント交換所で「{item['name'] if item else '?'}」と交換しました", "buy", "🛍")
        return jsonify({"ok": ok, "msg": msg, "account": acc})

    @bp.post("/shop/equip")
    def shop_equip():
        d = body()
        aid = str(d.get("avatar_id", ""))
        _, e = ctx.check(aid)
        if e:
            return e
        e = locked_shop()
        if e:
            return e
        item = d.get("item_id")
        with lock:
            ok, msg = world.equip(aid, str(d.get("slot", "")), item if isinstance(item, str) and item else None)
            roster = None
            if ok and world.roster_dirty:
                world.roster_dirty = False
                roster = world.roster_msg()
            acc = world.account(aid)
        if roster:
            hub.broadcast(roster)
        if ok:
            it = SHOP_BY_ID.get(item) if isinstance(item, str) else None
            ctx.activity(aid, f"「{it['name']}」を装備しました" if it else "装備を外しました", "equip", "🧢")
        return jsonify({"ok": ok, "msg": msg, "account": acc})

    # ------------------------------------------------------------ 改善推進本部（管理者のみ）
    @bp.post("/security/attack")
    def security_attack():
        eid, e = ctx.guard(None)
        if e:
            return e
        if not ctx.is_admin_req(eid):
            return err(403, "襲来シミュレーションの開始は管理者だけができます。")
        return jsonify(ctx.lm_start(body().get("duration")))

    @bp.post("/security/restore")
    def security_restore():
        eid, e = ctx.guard(None)
        if e:
            return e
        if not ctx.is_admin_req(eid):
            return err(403, "強制復旧は管理者だけができます。")
        return jsonify(ctx.lm_stop())

    # ------------------------------------------------------------ 偽の通知・接触クイズ（参加者）
    @bp.post("/security/phish")
    def security_phish():
        d = body()
        aid = str(d.get("avatar_id", ""))
        _, e = ctx.guard(aid)
        if e:
            return e
        action = str(d.get("action", "click"))
        with lock:
            if action == "report":
                pts, msgs = world.report_phish(aid)
                text = (f"報告ありがとうございます！ +{pts} 改善ポイント。{world.villain()} にダメージを与えました。" if pts
                        else "いまは訓練中ではありません。本物の不審な通知は情報システム部門へ報告してください。")
            else:
                msgs = world.phish_click(aid)
                text = ("これは訓練用の偽の通知でした。本物なら、この 1 クリックでアカウントは乗っ取られています。" if msgs
                        else "これは訓練用の偽の通知でした。送信元「0Z」のように、似せた名前に注意してください。")
            acc = world.account(aid)
            hijacked = world.is_hijacked(aid)
        hub.broadcast_all(msgs)
        return jsonify({"ok": True, "text": text, "hijacked": hijacked, "account": acc})

    @bp.post("/security/contact")
    def security_contact():
        """接触クイズの回答：正解なら乗っ取られない（＋ポイント・ダメージ）、間違いは乗っ取られる"""
        d = body()
        aid = str(d.get("avatar_id", ""))
        _, e = ctx.guard(aid)
        if e:
            return e
        with lock:
            out, msgs = world.contact_answer(aid, as_int(d.get("qid"), -1, -1, 999), as_int(d.get("choice"), -1, -1, 9))
            if out is None:
                return err(400, "出題中のセキュリティクイズがありません。")
            out["account"] = world.account(aid)
            out["lm"] = world.lm.public()
        hub.broadcast_all(msgs)
        return jsonify(out)

    @bp.post("/security/release")
    def security_release():
        """拘束時間が過ぎた人が「理解しました」を押して解放される"""
        d = body()
        aid = str(d.get("avatar_id", ""))
        _, e = ctx.guard(aid)
        if e:
            return e
        with lock:
            ok, res = world.release_player(aid)
            if not ok:
                return err(403, str(res))
            acc = world.account(aid)
        hub.broadcast_all(res)
        return jsonify({"ok": True, "account": acc, "msg": "アカウントを復旧しました。パスワードを変えて二要素認証を設定した状態です。もう乗っ取られません。"})

    @bp.get("/security/debrief")
    def security_debrief():
        with lock:
            lr = world.lm.last_result
        return jsonify({"debrief": (lr or {}).get("debrief")})

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：アンケート・ラウンジ
#   アンケートコーナー（展示会アンケート）と改善人財ラウンジ（つながるカード）
# ==============================================================================================================
def register_lounge(app, ctx) -> None:
    bp = Blueprint("lounge", __name__, url_prefix="/api")
    panels, kaizen, hub, settings, auth = ctx.panels, ctx.kaizen, ctx.hub, ctx.settings, ctx.auth
    body, err = ctx.body, ctx.err

    def panel_choices():
        return [{"id": p["id"], "title": p["title"], "category": p["category"]} for p in panels.summary()["panels"]]

    # ------------------------------------------------------------ アンケートコーナー
    @bp.get("/survey")
    def survey_get():
        aid = request.args.get("avatar_id", "")
        eid, e = ctx.guard(aid)
        if e:
            return e
        acc = auth.account_key(eid)
        return jsonify({
            "open": ctx.feature("survey"), "mine": kaizen.survey_mine(acc), "done": kaizen.survey_done(acc),
            "panels": panel_choices(), "topics": SURVEY_TOPICS, "levels": SURVEY_LEVELS, "useful": SURVEY_USEFUL,
            "points": ctx.pts("survey", 30), "count": kaizen.survey_summary()["count"], "event": settings.section("event"),
        })

    @bp.post("/survey")
    def survey_post():
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.check(aid, "survey", "アンケートは現在受け付けていません。")
        if e:
            return e
        answers = d.get("answers") if isinstance(d.get("answers"), dict) else d
        favs = [pid for pid in (answers.get("favorites") or []) if isinstance(pid, str) and panels.get(pid)]
        answers = {**answers, "favorites": favs}
        first = kaizen.survey(auth.account_key(eid), answers)
        pts = ctx.pts("survey", 30) if first else 0
        acc = ctx.award(aid, pts)
        ctx.activity(aid, "アンケートに回答しました" if first else "アンケートの回答を更新しました", "survey", "📝")
        # 会場のみんなへ：アンケートコーナーの集計ボードを描き直してもらう（初回だけ一言も添える）
        hub.broadcast({"t": "event", "kind": "survey_done", "by": aid, "text": f"{ctx.display_name(aid)} がアンケートに回答しました" if first else None})
        return jsonify({"ok": True, "first": first, "points": pts, "account": acc, "mine": kaizen.survey_mine(auth.account_key(eid)),
                        "msg": "アンケートを送信しました。ありがとうございます！" + (f"（+{pts} 改善ポイント）" if pts else "（回答を更新しました）")})

    @bp.get("/survey/summary")
    def survey_summary():
        """アンケートコーナーの集計ボードと「結果を見る」用。個人の回答や連絡先は出さず、人数と分布だけ。いいねシールの枚数も添える"""
        eid, e = ctx.guard(None)
        if e:
            return e
        by_id = {p["id"]: p for p in panels.summary()["panels"]}
        s = kaizen.survey_summary(by_id)
        top = [{"id": r["id"], "title": by_id[r["id"]]["title"], "stickers": r["stickers"]} for r in kaizen.ranking() if r["id"] in by_id and r["stickers"] > 0][:10]
        return jsonify({**s, "open": ctx.feature("survey"),
                        "stickers": {"total": kaizen.total_stickers(), "people": kaizen.sticker_people(), "top": top, "open": ctx.feature("likes")}})

    # ------------------------------------------------------------ 改善人財ラウンジ
    def lounge_payload(acc: str) -> dict:
        return {"cards": kaizen.cards_public(acc), "kinds": LOUNGE_KINDS, "tags": SURVEY_TOPICS, "open": ctx.feature("lounge"),
                "card_points": ctx.pts("card", 20)}

    @bp.get("/lounge")
    def lounge_get():
        aid = request.args.get("avatar_id", "")
        eid, e = ctx.guard(aid)
        if e:
            return e
        return jsonify(lounge_payload(auth.account_key(eid)))

    @bp.post("/lounge/card")
    def lounge_card():
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.check(aid, "lounge", "ラウンジは現在閉まっています。")
        if e:
            return e
        acc = auth.account_key(eid)
        r = kaizen.add_card(acc, ctx.display_name(aid), str(d.get("kind", "")), d.get("tags") or [], str(d.get("text", "")), str(d.get("contact", "")))
        if r is None:
            return err(400, "種類を選んで、内容を書いてください。")
        pts = ctx.pts("card", 20) if r["rewarded"] else 0
        account = ctx.award(aid, pts)
        ctx.activity(aid, f"ラウンジに「{LOUNGE_KINDS[r['card']['kind']]}」のカードを出しました：{r['card']['text'][:30]}", "card", "🤝")
        hub.broadcast({"t": "event", "kind": "lounge_card", "by": aid,
                       "text": f"{ctx.display_name(aid)} がラウンジに「{LOUNGE_KINDS[r['card']['kind']]}」のカードを出しました：{r['card']['text'][:30]}"})
        return jsonify({"ok": True, "card": r["card"], "points": pts, "account": account, **lounge_payload(acc),
                        "msg": "カードを出しました！" + (f"（+{pts} 改善ポイント）" if pts else "（内容を更新しました）")})

    @bp.delete("/lounge/card/<cid>")
    def lounge_card_delete(cid: str):
        aid = request.args.get("avatar_id", "")
        eid, e = ctx.guard(aid)
        if e:
            return e
        acc = auth.account_key(eid)
        if not kaizen.delete_card(cid, acc):
            return err(404, "そのカードはありません。")
        ctx.activity(aid, "ラウンジのカードを取り下げました", "card_delete", "🤝")
        return jsonify({"ok": True, **lounge_payload(acc)})

    @bp.post("/lounge/hand")
    def lounge_hand():
        d = body()
        aid = str(d.get("avatar_id", ""))
        eid, e = ctx.check(aid)
        if e:
            return e
        acc = auth.account_key(eid)
        c = kaizen.toggle_hand(acc, str(d.get("card_id", "")))
        if c is None:
            return err(404, "そのカードはありません。")
        if not c["mine"]:
            ctx.activity(aid, f"ラウンジの {c['alias']} さんの「{c['kind_label']}」カードに 🙋 話を聞きたい" + ("を押しました" if c["raised"] else "を取り消しました"), "hand", "🙋")
        return jsonify({"ok": True, "card": c, **lounge_payload(acc)})

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：管理者 API
#   管理者 API（/api/admin/*）
#   =========================
#   管理者画面（/admin → static/admin.html）から呼ばれる。会場のあらゆる設定・展示パネル・クイズ・用語集・
#   参加者・投稿・お知らせ・イベント・データのエクスポート／リセットを扱う。
#
#   すべてのエンドポイントは「管理者のセッション」と、CSRF 対策のカスタムヘッダ ``X-OZ-Admin: 1`` を要求する。
# ==============================================================================================================
ALLOWED_RESET = ("stickers", "ideas", "survey", "views", "quiz", "cards", "colab", "reactions", "chat", "points", "all")


def register_admin(app, ctx) -> None:
    """ctx: 上の Context（world / panels / kaizen / settings / hub / lock とヘルパー）"""
    bp = Blueprint("admin", __name__, url_prefix="/api/admin")
    body, err, lock = ctx.body, ctx.err, ctx.lock
    world, panels, kaizen, settings, hub, auth = ctx.world, ctx.panels, ctx.kaizen, ctx.settings, ctx.hub, ctx.auth

    @bp.before_request
    def _guard():
        eid = ctx.current_eid()
        if not eid:
            return err(401, "管理者としてログインしてください。")
        if not ctx.is_admin_req(eid):
            return err(403, "管理者権限がありません。")
        if request.headers.get("X-OZ-Admin") != "1":
            return err(403, "不正なリクエストです。")
        return None

    def panels_by_id() -> dict:
        return {p["id"]: p for p in panels.admin_list()["panels"]}

    # ------------------------------------------------------------ 概要
    @bp.get("/overview")
    def overview():
        with lock:
            st = world.status()
            accounts = world.accounts_public()
        by_id = panels_by_id()
        summary = kaizen.admin_summary(by_id)
        warnings = []
        if auth.local_admin.is_default():
            warnings.append("管理者パスワードが初期値（adminpass）のままです。「管理者」タブで変更してください。")
        if not auth.LDAP_API_URL:
            warnings.append("LDAP_API_URL が未設定のため、ダミー認証（パスワードは password）で動いています。本番では環境変数 LDAP_API_URL に社内 LDAP 認証 API を設定してください。")
        if not panels.available:
            warnings.append("PyMuPDF が入っていないため PDF のページ画像を作れません（pip install pymupdf）。")
        if not by_id:
            warnings.append("展示パネルがまだありません。「展示パネル」タブから PDF をアップロードしてください。")
        storage = ctx.db.info() if ctx.db else None   # 参加者が書き込んだデータの保存先（SQLite）と表ごとの行数
        return jsonify({
            "status": st, "panels": {"count": len(by_id), "visible": sum(1 for p in by_id.values() if not p.get("hidden")),
                                     "comments": sum(p["comments"] for p in by_id.values())},
            "kaizen": summary, "participants": {"total": len(accounts), "online": sum(1 for a in accounts if a["online"]),
                                                "points_total": sum(a["points"] for a in accounts)},
            "auth": {"mode": auth.mode(), "ldap_api": bool(auth.LDAP_API_URL), "admin": auth.local_admin.info(), "admin_ids": auth.admin_ids()},
            "settings_updated": settings.updated_at, "warnings": warnings, "event": settings.section("event"),
            "features": settings.section("features"), "lm": st["lm"], "log": st["log"], "storage": storage,
        })

    # ------------------------------------------------------------ 設定
    @bp.get("/settings")
    def get_settings():
        return jsonify(settings.admin_view())

    @bp.put("/settings")
    def put_settings():
        d = body()
        patch = d.get("settings") if isinstance(d.get("settings"), dict) else d
        changed = settings.update(patch)
        return jsonify({"ok": True, "changed": changed, **settings.admin_view()})

    @bp.post("/settings/reset")
    def reset_settings():
        d = body()
        sec = str(d.get("section", ""))
        keys = d.get("keys")
        keys = [str(k) for k in keys] if isinstance(keys, list) else None
        changed = settings.reset_section(sec, keys)
        return jsonify({"ok": True, "changed": changed, **settings.admin_view()})

    @bp.post("/password")
    def password():
        d = body()
        if not auth.local_admin.verify(str(d.get("current", ""))):
            return err(403, "現在のパスワードが違います。")
        try:
            auth.local_admin.set_password(str(d.get("new", "")))
        except ValueError as exc:
            return err(422, str(exc))
        return jsonify({"ok": True, "admin": auth.local_admin.info(), "msg": "管理者パスワードを変更しました。"})

    # ------------------------------------------------------------ 展示パネル
    @bp.get("/panels")
    def panels_list():
        data = panels.admin_list()
        views = kaizen.views_by_panel()
        counts = kaizen.counts()
        for p in data["panels"]:
            p["views"] = views.get(p["id"], 0)
            p["stickers"] = counts.get(p["id"], 0)
        return jsonify(data)

    @bp.put("/panels/<pid>")
    def panels_meta(pid: str):
        r = panels.set_meta(pid, body())
        if r is None:
            return err(404, "そのパネルはありません。")
        ctx.panels_changed()
        return jsonify({"ok": True, "panel": r})

    @bp.put("/panels/categories")
    def panels_categories():
        order = body().get("order")
        if not isinstance(order, list):
            return err(422, "order（カテゴリ名の配列）を指定してください。")
        cats = panels.set_category_order(order)
        ctx.panels_changed()
        return jsonify({"ok": True, "category_order": cats})

    @bp.delete("/panels/<pid>")
    def panels_delete(pid: str):
        title = panels.delete(pid)
        if title is None:
            return err(404, "そのパネルはありません。")
        ctx.panels_changed()
        return jsonify({"ok": True, "msg": f"「{title}」を panels/.trash に移動しました。"})

    @bp.delete("/panels/<pid>/comments/<cid>")
    def panels_comment_delete(pid: str, cid: str):
        if not panels.delete_comment(pid, cid):
            return err(404, "そのコメントはありません。")
        ctx.panels_changed()
        hub.broadcast({"t": "event", "kind": "panel_comments", "panel": pid, "comments": panels.comment_count(pid), "recent": panels.recent_comments(pid)})   # 板のわきの小さなコメントを入れ替えてもらう
        return jsonify({"ok": True})

    @bp.post("/panels/upload")
    def panels_upload():
        files = request.files.getlist("file")
        category = str(request.form.get("category", "")).strip()
        if not files:
            return err(422, "PDF ファイルを選んでください。")
        saved, errors = [], []
        for f in files:
            try:
                data = f.read()
                if len(data) > 60 * 1024 * 1024:
                    raise ValueError(f"{f.filename} は 60MB を超えています。")
                pid = panels.save_upload(f.filename or "panel.pdf", data, category)
                saved.append({"id": pid, "name": f.filename})
            except ValueError as exc:
                errors.append(str(exc))
            except Exception as exc:  # pragma: no cover
                errors.append(f"{f.filename}: {exc}")
        if saved:
            ctx.panels_changed()
        return jsonify({"ok": bool(saved), "saved": saved, "errors": errors,
                        "msg": f"{len(saved)} 件を追加しました。" + ("　" + "／".join(errors) if errors else "")})

    @bp.post("/panels/rescan")
    def panels_rescan():
        panels.scan(force=True)
        ctx.panels_changed()
        return jsonify({"ok": True, "count": len(panels.order), "msg": f"panels フォルダを再読み込みしました（{len(panels.order)} 枚）。"})

    # ------------------------------------------------------------ クイズ・用語集
    @bp.get("/quiz")
    def quiz_get():
        return jsonify({"questions": kaizen.questions, "source": kaizen.questions_source, "file": str(kaizen.qfile),
                        "quiz_length": kaizen.limits.get("quiz_length", 5)})

    @bp.put("/quiz")
    def quiz_put():
        try:
            n = kaizen.set_questions(body().get("questions"))
        except ValueError as exc:
            return err(422, str(exc))
        return jsonify({"ok": True, "count": n, "msg": f"クイズ {n} 問を保存しました。", "questions": kaizen.questions})

    @bp.post("/quiz/reset")
    def quiz_reset():
        n = kaizen.reset_questions()
        return jsonify({"ok": True, "count": n, "msg": f"クイズを初期の {n} 問に戻しました。", "questions": kaizen.questions})

    @bp.get("/glossary")
    def glossary_get():
        return jsonify({"glossary": kaizen.glossary})

    @bp.put("/glossary")
    def glossary_put():
        try:
            n = kaizen.set_glossary(body().get("glossary"))
        except ValueError as exc:
            return err(422, str(exc))
        return jsonify({"ok": True, "count": n, "msg": f"用語集 {n} 語を保存しました。", "glossary": kaizen.glossary})

    # ------------------------------------------------------------ 参加者
    @bp.get("/participants")
    def participants():
        with lock:
            accounts = world.accounts_public()
        stickers = kaizen.data["stickers"]
        colab = kaizen.data["colab"]
        views = kaizen.data["views"]
        surveys = kaizen.data["survey"]
        ideas = {}
        for i in kaizen.data["ideas"]:
            ideas[i["acc"]] = ideas.get(i["acc"], 0) + 1
        cards = kaizen.cards_count_by_acc()
        for a in accounts:
            qs = kaizen.quiz_stats(a["key"])
            a["stickers"] = len(stickers.get(a["key"], []))
            a["colab"] = a["key"] in colab
            a["views"] = len(views.get(a["key"], []))
            a["ideas"] = ideas.get(a["key"], 0)
            a["survey"] = a["key"] in surveys
            a["cards"] = cards.get(a["key"], 0)
            a["quiz_runs"] = qs["runs"] if qs else 0
            a["quiz_correct"] = f'{qs["correct"]}/{qs["asked"]}' if qs else ""   # 累計の正解数／出題数
            a["quiz_best"] = f'{qs["best"]}/{qs["total"]}' if qs else ""
        return jsonify({"participants": accounts, "note": "社員IDは保存していません（ハッシュ化したキーと別名、ログイン時に認証 API から受け取った氏名と役割）。"})

    @bp.post("/participants/points")
    def participants_points():
        d = body()
        try:
            delta = int(d.get("delta", 0))
        except (TypeError, ValueError):
            return err(422, "delta は整数で指定してください。")
        if not -100000 <= delta <= 100000 or delta == 0:
            return err(422, "増減は ±100000 の範囲で 0 以外にしてください。")
        reason = " ".join(str(d.get("reason", "")).split())[:80]
        with lock:
            r = world.admin_points(str(d.get("key", "")), delta)
            if r is None:
                return err(404, "そのアカウントはありません。")
            acc, aid = r
            world._log("admin_points", f"管理者が {acc.get('alias') or '参加者'} の改善ポイントを {delta:+d} 調整" + (f"（{reason}）" if reason else ""))
            acc_copy = dict(acc)
        if aid:
            hub.send(aid, {"t": "account", "account": acc_copy,
                           "text": f"事務局から改善ポイントが {delta:+d} 調整されました" + (f"（{reason}）" if reason else "")})
        return jsonify({"ok": True, "account": {"key": acc_copy["id"], "alias": acc_copy.get("alias"), "points": acc_copy["points"]}})

    @bp.post("/participants/character")
    def participants_character():
        """別名と見た目のリセット：本人は後から変えられないので、必要なときは事務局が消して次の入場で作り直してもらう"""
        d = body()
        with lock:
            acc0 = world.accounts.get(str(d.get("key", "")))
            old = (acc0 or {}).get("alias") or "参加者"
            r = world.reset_character(str(d.get("key", "")))
            if r is None:
                return err(404, "そのアカウントはありません。")
            acc, aid = r
            world._log("admin_character", f"管理者が {old} のキャラクター（別名・見た目）をリセット")
            acc_copy = dict(acc)
        if aid:
            hub.send(aid, {"t": "account", "account": acc_copy,
                           "text": "事務局があなたのキャラクター設定をリセットしました。次に入場するとき、別名と見た目を作り直せます。"})
        return jsonify({"ok": True})

    # ------------------------------------------------------------ 投稿の管理
    @bp.get("/content")
    def content():
        by_id = panels_by_id()
        return jsonify({"comments": panels.all_comments(), "ideas": kaizen.with_panel_titles(kaizen.ideas_admin(), by_id),
                        "survey": kaizen.survey_list(), "survey_summary": kaizen.survey_summary(by_id), "cards": kaizen.cards_admin(),
                        "colab": kaizen.colab_list()})

    @bp.delete("/cards/<cid>")
    def card_delete(cid: str):
        if not kaizen.delete_card(cid):
            return err(404, "そのカードはありません。")
        return jsonify({"ok": True})

    @bp.delete("/ideas/<iid>")
    def idea_delete(iid: str):
        if not kaizen.delete_idea(iid):
            return err(404, "その投稿はありません。")
        return jsonify({"ok": True})

    @bp.delete("/colab/<key>")
    def colab_delete(key: str):
        """KaizenCommunity の参加登録を取り消す（案内を送ったあとの整理用）"""
        if not kaizen.leave_colab(key):
            return err(404, "その登録はありません。")
        return jsonify({"ok": True})

    # ------------------------------------------------------------ お知らせ・イベント
    @bp.post("/announce")
    def announce():
        d = body()
        text = " ".join(str(d.get("text", "")).split())[:200]
        if not text:
            return err(422, "お知らせの文章を入力してください。")
        kind = str(d.get("kind", "info"))
        if kind not in ("info", "ok", "alert"):
            kind = "info"
        try:
            seconds = max(3, min(600, int(d.get("seconds", 20))))
        except (TypeError, ValueError):
            seconds = 20
        ctx.announce(text, kind, seconds)
        return jsonify({"ok": True, "msg": "お知らせを配信しました。"})

    # ------------------------------------------------------------ 結果発表（表彰式）
    @bp.get("/awards")
    def awards_get():
        by_id = panels_by_id()
        preview = kaizen.admin_summary(by_id)["ranking"][:10]
        return jsonify({"awards": kaizen.awards_public(), "preview": preview, "total_stickers": kaizen.total_stickers()})

    @bp.post("/awards/publish")
    def awards_publish():
        d = body()
        by_id = panels_by_id()
        try:
            top = max(1, min(10, int(d.get("top", 3))))
        except (TypeError, ValueError):
            top = 3
        special: list = []
        raw = d.get("special", [])
        if isinstance(raw, str):
            raw = [ln for ln in raw.splitlines() if ln.strip()]
        titles = {p["title"]: pid for pid, p in by_id.items()}
        for item in raw[:10]:
            if isinstance(item, dict):
                name, title = str(item.get("name", "")).strip(), str(item.get("title", "")).strip()
            else:
                parts = [x.strip() for x in str(item).replace("|", "｜").split("｜", 1)]
                name, title = parts[0], (parts[1] if len(parts) > 1 else "")
            if name:
                special.append({"name": name[:40], "title": title[:120], "id": titles.get(title)})
        awards = kaizen.publish_awards(top, str(d.get("message", "")), special, by_id)
        if not awards["ranking"] and not awards["special"]:
            kaizen.unpublish_awards()
            return err(422, "まだいいねシールが貼られていません（特別賞も空です）。")
        with lock:
            world._log("awards", "ベスト改善賞の結果を発表しました")
        hub.broadcast({"t": "event", "kind": "awards", "awards": awards, "text": "🏆 ベスト改善賞の結果が発表されました！", "ts": time.time()})
        return jsonify({"ok": True, "awards": awards, "msg": "結果を発表しました。会場の全員に表彰式が表示されます。"})

    @bp.post("/awards/unpublish")
    def awards_unpublish():
        kaizen.unpublish_awards()
        hub.broadcast({"t": "event", "kind": "awards_clear", "text": "結果発表を取り下げました", "ts": time.time()})
        return jsonify({"ok": True, "msg": "結果発表を取り下げました。"})

    @bp.post("/lm/start")
    def lm_start():
        d = body()
        r = ctx.lm_start(d.get("duration"))
        return jsonify(r)

    @bp.post("/lm/stop")
    def lm_stop():
        return jsonify(ctx.lm_stop())

    @bp.post("/chat/clear")
    def chat_clear():
        with lock:
            world.clear_chat()
        hub.broadcast({"t": "chat_clear"})
        return jsonify({"ok": True, "msg": "会場チャットの履歴を消去しました。"})

    # ------------------------------------------------------------ データ
    @bp.get("/export/<what>")
    def export(what: str):
        by_id = panels_by_id()
        if what == "comments":
            header, rows = ["日時", "パネル", "別名", "コメント"], [[fmt_ts(c["ts"]), c["panel"], c["name"], c["text"]] for c in panels.all_comments()]
        elif what == "participants":
            with lock:
                accounts = world.accounts_public()
            cards = kaizen.cards_count_by_acc()
            stickers, colab = kaizen.data["stickers"], kaizen.data["colab"]
            header = ["別名", "氏名", "役割", "改善ポイント", "いいねシール", "クイズ挑戦回数", "クイズ正解数/出題数（累計）", "クイズ自己ベスト", "ラウンジのカード", "KaizenCommunity", "初回接続"]
            rows = []
            for a in accounts:
                qs = kaizen.quiz_stats(a["key"])
                rows.append([a["alias"] or "", a.get("display_name") or "", a.get("role") or "", a["points"], len(stickers.get(a["key"], [])), qs["runs"] if qs else 0,
                             f'{qs["correct"]}/{qs["asked"]}' if qs else "", f'{qs["best"]}/{qs["total"]}' if qs else "", cards.get(a["key"], 0),
                             "○" if a["key"] in colab else "", fmt_ts(a["created"])])
        else:
            header, rows = kaizen.export_rows(what, by_id)
        if not header:
            return err(404, "そのデータはありません。")
        buf = io.StringIO()
        w = csv.writer(buf)
        w.writerow(header)
        w.writerows(rows)
        data = "﻿" + buf.getvalue()  # Excel 用 BOM
        resp = Response(data, mimetype="text/csv; charset=utf-8")
        resp.headers["Content-Disposition"] = f"attachment; filename=oz_{what}_{time.strftime('%Y%m%d_%H%M')}.csv"
        return resp

    @bp.post("/reset")
    def reset():
        d = body()
        what = str(d.get("what", ""))
        if what not in ALLOWED_RESET:
            return err(422, "対象が正しくありません。")
        if str(d.get("confirm", "")) != "RESET":
            return err(422, "確認のため confirm に RESET と入力してください。")
        done = []
        if what in ("stickers", "ideas", "survey", "views", "quiz", "cards", "colab", "all"):
            done += kaizen.reset(what)
        if what in ("reactions", "all"):
            panels.reset_reactions()
            done.append("reactions")
        if what in ("chat", "all"):
            with lock:
                world.clear_chat()
            hub.broadcast({"t": "chat_clear"})
            done.append("chat")
        if what in ("points", "all"):
            initial = int(settings.value("points", "initial") or 300)
            with lock:
                for acc in world.accounts.values():
                    acc["points"] = initial
                    acc["inventory"] = []
                    acc["equipped"] = no_equip()
                for av in world.avatars.values():
                    if not av.npc:
                        av.equipped = no_equip()
                world.roster_dirty = True
            done.append("points")
        with lock:
            world._log("admin_reset", f"管理者がデータをリセット：{', '.join(done)}")
        ctx.panels_changed()
        return jsonify({"ok": True, "done": done, "msg": f"リセットしました：{', '.join(done)}"})

    app.register_blueprint(bp)


# ==============================================================================================================
# ■ ルート：WebSocket
#   WebSocket /ws：ワールドのリアルタイム同期。セッションが無ければ入室できない。
# ==============================================================================================================
def register_ws(sock, ctx) -> None:
    world, hub, lock, settings, auth = ctx.world, ctx.hub, ctx.lock, ctx.settings, ctx.auth

    def welcome(aid: str, av, eid: str) -> dict:
        return {
            "t": "welcome", "id": aid, "avatar": av.public(), "account": world.account(aid),
            "zones": world.zones, "world": WORLD, "gate": GATE, "settings": settings.public(),
            "roster": [a.public() for a in world.avatars.values()],
            "chat": list(world.chat)[-30:], "feed": list(world.feed)[-30:], "lm": world.lm.public(), "status": world.status(),
            "admin": ctx.is_admin_req(eid), "id_hint": auth.mask_id(eid), "awards": ctx.kaizen.awards_public(),
        }

    @sock.route("/ws")
    def ws_route(ws):
        if ctx.loop:
            ctx.loop.ensure()
        eid = ctx.current_eid()
        if not eid:
            try:
                ws.send(json.dumps({"t": "auth_required", "text": "ログインが必要です。"}, ensure_ascii=False))
            except Exception:
                pass
            return
        acc_key = auth.account_key(eid)
        aid: Optional[str] = None
        name = "誰か"
        try:
            while True:
                raw = ws.receive()
                if raw is None:
                    continue
                try:
                    msg = json.loads(raw)
                except ValueError:
                    continue
                if not isinstance(msg, dict):
                    continue
                t = msg.get("t")
                if t == "join":
                    if aid is not None:
                        continue
                    wanted = msg.get("avatar") or {}
                    with lock:
                        fixed = world.character(acc_key)  # 2 回目以降：最初に決めた別名と見た目（本人は変えられない）
                        name_req = fixed["name"] if fixed else world.sanitize_avatar(wanted)["name"]
                        taken = (not fixed) and world.alias_taken(name_req, acc_key)
                        suggest = world.suggest_alias(name_req, acc_key) if taken else None
                    if taken:
                        # 別名の重複は拒否：入口に戻して別の名前を選んでもらう
                        ws.send(json.dumps({"t": "name_taken", "name": name_req, "suggest": suggest,
                                            "text": f"別名「{name_req}」はすでに使われています。別の名前にしてください。"}, ensure_ascii=False))
                        return
                    with lock:
                        av = world.join(wanted, msg.get("id"), acc_key)
                        aid, name = av.id, av.name
                        hub.add(aid, ws)
                        hub.send(aid, welcome(aid, av, eid))
                        if av.hijacked:  # 再接続：乗っ取られたままなら画面にも反映させる
                            hub.send(aid, {"t": "hijacked", "reason": "reconnect",
                                           "text": f"あなたのアカウントは {world.villain()} に乗っ取られたままです。セキュリティ本部で正しい対応をとると取り戻せます。"})
                        world.roster_dirty = False
                        roster = world.roster_msg()
                    hub.broadcast(roster)
                    hub.broadcast({"t": "system", "text": f"{name} が会場に入りました。", "ts": time.time()})
                elif aid is None:
                    continue
                elif t == "move":
                    try:
                        with lock:
                            world.set_pos(aid, float(msg.get("x", 0)), float(msg.get("y", 0)), float(msg.get("z", 0)))
                    except (TypeError, ValueError):
                        pass
                elif t == "chat":
                    if not ctx.feature("chat"):
                        hub.send(aid, {"t": "system", "text": "会場チャットは現在停止中です。", "ts": time.time()})
                        continue
                    if world.is_hijacked(aid):
                        hub.send(aid, {"t": "system", "text": "乗っ取られているため発言できません（あなたの名前で AI が発言しています）。", "ts": time.time()})
                        continue
                    with lock:
                        out = world.add_chat(aid, str(msg.get("text", "")))
                    if out:
                        hub.broadcast(out)
                elif t == "emote":
                    with lock:
                        out = world.emote(aid, str(msg.get("emote", "")))
                    if out:
                        hub.broadcast(out)
                        ctx.activity(aid, f"{out['emote']} のリアクションをしました", "emote", "🎭", min_gap=2.0)
                elif t == "act":   # 操作の通知（島に移動・画面を開く など）。文面はサーバーで組み立てる
                    ctx.user_act(aid, msg)
                elif t == "ping":
                    hub.send(aid, {"t": "pong", "ts": time.time()})
        except ConnectionClosed:
            pass
        except Exception as exc:  # pragma: no cover
            print("ws error:", exc)
        finally:
            if aid is not None:
                with lock:
                    hub.remove(aid)
                    world.leave(aid)
                    world.roster_dirty = False
                    roster = world.roster_msg()
                hub.broadcast(roster)
                hub.broadcast({"t": "system", "text": f"{name} が会場を出ました。", "ts": time.time()})


def register_all(app, sock, ctx) -> None:
    """機能ごとのルートを登録する（Blueprint の名前はそれぞれの register_xxx の中）"""
    for reg in (register_core, register_auth, register_panels, register_vote, register_ideas, register_quiz, register_play, register_lounge, register_admin):
        reg(app, ctx)
    register_ws(sock, ctx)


# ==============================================================================================================
# ■ 組み立て
#   Flask アプリを作り、部品（設定・SQLite・ワールド・展示パネル・改善の記録・認証・配信ハブ）を組み立てて Context にまとめ、ルートを登録する。
# ==============================================================================================================
BASE = Path(__file__).resolve().parent   # app.py のあるフォルダ（static/ と panels/ の親）
STATIC = BASE / "static"
PANEL_DIR = Path(os.environ.get("OZ_PANELS", str(BASE / "panels")))
DATA_DIR = auth.DATA_DIR
_env_overrides = None

app = Flask("oz", static_folder=str(STATIC), static_url_path="/static")
app.config["SEND_FILE_MAX_AGE_DEFAULT"] = 0  # JS/CSS/HTML はブラウザに毎回確認させる（更新が古いまま残らない。変更が無ければ 304 で軽い）
# サーバー側 ping は使わない（simple-websocket の ping スレッドと配信スレッドの書き込みが競合するため）。
# 代わりにクライアントが 20 秒ごとに {"t":"ping"} を送って接続を維持する。
app.config["SOCK_SERVER_OPTIONS"] = {"ping_interval": None}
app.config["MAX_CONTENT_LENGTH"] = 256 * 1024 * 1024  # 管理者画面からの PDF 一括アップロード
try:
    app.json.ensure_ascii = False  # Flask >= 2.2
except AttributeError:  # pragma: no cover
    app.config["JSON_AS_ASCII"] = False
sock = Sock(app)

# ----------------------------------------------------------------- 部品
settings = Settings(DATA_DIR / "settings.json", _env_overrides)                     # 設定はファイルのまま
db = Database(DATA_DIR / "oz.sqlite3")                                              # 参加者が書き込んだデータは SQLite（第 1 部の Database）
world = World(settings, db=db, store=DATA_DIR / "accounts.json")                     # 別名・見た目・改善ポイント。旧 accounts.json は初回に取り込む
panels = PanelStore(PANEL_DIR, settings.section("layout"), db=db)
kaizen = Kaizen(PANEL_DIR, data_dir=DATA_DIR, alias_of=world.alias_of, db=db)   # 別名は world が知っている（ランキング・CSV・ラウンジの管理表示用）
kaizen.configure(settings.section("points"), settings.section("limits"))
print("[oz.auth] 認証: " + ("社内 LDAP API（LDAP_API_URL）" if auth.LDAP_API_URL else "ダミー（LDAP_API_URL 未設定。パスワードは password）"))
hub = Hub()
lock = threading.RLock()  # ワールド状態（tick・リクエスト・WebSocket）の排他

ctx = Context(app=app, settings=settings, world=world, panels=panels, kaizen=kaizen, hub=hub, lock=lock, db=db)
loop = WorldLoop(ctx)
ctx.loop = loop
settings.on_change(ctx.on_settings)


@app.before_request
def _start_loop() -> None:
    loop.ensure()


register_all(app, sock, ctx)


# ######################################################################################################################
# 第 5 部  起動（python app.py で直接起動するとき。flask --app app run なら上の app がそのまま使われる）
# ######################################################################################################################
def _lan_ip() -> str:
    """同じ LAN の別端末から入るときの URL を表示するための、この PC のアドレス"""
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        return "127.0.0.1"


if __name__ == "__main__":
    host = os.environ.get("OZ_HOST", "0.0.0.0")
    port = int(os.environ.get("OZ_PORT", "8000"))
    print("=" * 56)
    print("  OZ  —  Welcome to the world of OZ")
    print(f"  このPC      : http://localhost:{port}")
    print(f"  同じLAN内から: http://{_lan_ip()}:{port}")
    print("  終了: Ctrl+C")
    print("=" * 56)
    app.run(host=host, port=port, threaded=True, debug=False, use_reloader=False)

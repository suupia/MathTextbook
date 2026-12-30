#!/usr/bin/env python3
"""MathTextbook static site builder (Typst v0.15+ native HTML + MathML -> dist/).

Zero third-party Python dependencies.
"""

from __future__ import annotations

import html
from html.parser import HTMLParser
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIST = ROOT / "dist"

SECTIONS = [
    # 第1章 集合論
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.1",
        "title": "集合と論理の復習",
        "src": "book/src/vol1/ch01/sec01.typ",
        "notes": "notes/vol1/ch01/sec01.md",
        "out": "vol1/ch01/sec01.html",
        "description": "論理・量化子・集合演算・写像・像と逆像・単射/全射/全単射と逆写像（8 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.2",
        "title": "well-defined と自然な対象",
        "src": "book/src/vol1/ch01/sec02.typ",
        "notes": "notes/vol1/ch01/sec02.md",
        "out": "vol1/ch01/sec02.html",
        "description": "同値関係・商集合の普遍性・写像の標準分解・カリー化と自然性（4 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.3",
        "title": "選択公理とツォルンの補題",
        "src": "book/src/vol1/ch01/sec03.typ",
        "notes": "notes/vol1/ch01/sec03.md",
        "out": "vol1/ch01/sec03.html",
        "description": "選択公理と切断・半順序と鎖・ツォルンの補題・ハウスドルフの極大原理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.4",
        "title": "集合の濃度",
        "src": "book/src/vol1/ch01/sec04.typ",
        "notes": "notes/vol1/ch01/sec04.md",
        "out": "vol1/ch01/sec04.html",
        "description": "対等関係・ベルンシュタインの定理・カントールの定理・ℕ×ℕ の可算性（4 証明）。",
    },
    # 第2章 群の基本
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.1",
        "title": "群の定義",
        "src": "book/src/vol1/ch02/sec01.typ",
        "notes": "notes/vol1/ch02/sec01.md",
        "out": "vol1/ch02/sec01.html",
        "description": "群の公理・単位元と逆元の一意性・簡約律・逆元規則・左公理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.2",
        "title": "環・体の定義",
        "src": "book/src/vol1/ch02/sec02.typ",
        "notes": "notes/vol1/ch02/sec02.md",
        "out": "vol1/ch02/sec02.html",
        "description": "環・可換環・整域・体・符号規則・単元群 Rˣ・体は整域（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.3",
        "title": "部分群と生成元",
        "src": "book/src/vol1/ch02/sec03.typ",
        "notes": "notes/vol1/ch02/sec03.md",
        "out": "vol1/ch02/sec03.html",
        "description": "1 ステップ判定条件・部分群族の共通部分・生成部分群と最小性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.4",
        "title": "元の位数",
        "src": "book/src/vol1/ch02/sec04.typ",
        "notes": "notes/vol1/ch02/sec04.md",
        "out": "vol1/ch02/sec04.html",
        "description": "指数法則・元の位数の整除性・巡回群の可換性と逆元の位数（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.5",
        "title": "準同型と同型",
        "src": "book/src/vol1/ch02/sec05.typ",
        "notes": "notes/vol1/ch02/sec05.md",
        "out": "vol1/ch02/sec05.html",
        "description": "単位元/逆元/冪の保存・核と像の部分群性・単射判定・逆同型（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.6",
        "title": "同値関係と剰余類",
        "src": "book/src/vol1/ch02/sec06.typ",
        "notes": "notes/vol1/ch02/sec06.md",
        "out": "vol1/ch02/sec06.html",
        "description": "左右剰余類による類別・対等性・ラグランジュの定理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.7",
        "title": "両側剰余類",
        "src": "book/src/vol1/ch02/sec07.typ",
        "notes": "notes/vol1/ch02/sec07.md",
        "out": "vol1/ch02/sec07.html",
        "description": "両側剰余類 HxK の類別・左 K 剰余類の分解公式（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.8",
        "title": "正規部分群と剰余群",
        "src": "book/src/vol1/ch02/sec08.typ",
        "notes": "notes/vol1/ch02/sec08.md",
        "out": "vol1/ch02/sec08.html",
        "description": "正規部分群の同値条件・剰余群 G/N と核・指数 2 の正規性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.9",
        "title": "群の直積",
        "src": "book/src/vol1/ch02/sec09.typ",
        "notes": "notes/vol1/ch02/sec09.md",
        "out": "vol1/ch02/sec09.html",
        "description": "外部直積の普遍性・内部直積の同型定理・互いに素な位数の積（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.10",
        "title": "準同型定理",
        "src": "book/src/vol1/ch02/sec10.typ",
        "notes": "notes/vol1/ch02/sec10.md",
        "out": "vol1/ch02/sec10.html",
        "description": "剰余群の普遍性・第 1 / 第 2 / 第 3 準同型定理（3 証明）。",
    },
    # 第3章 群を学ぶ理由
    {
        "vol": "第1巻 群論入門",
        "chapter": "第3章 群を学ぶ理由",
        "code": "3.1",
        "title": "3 次方程式と 4 次方程式の解法",
        "src": "book/src/vol1/ch03/sec01.typ",
        "notes": "notes/vol1/ch03/sec01.md",
        "out": "vol1/ch03/sec01.html",
        "description": "カルダノの恒等式とフェラーリの 4 次分解恒等式（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第3章 群を学ぶ理由",
        "code": "3.2",
        "title": "なぜ群を学ぶのか",
        "src": "book/src/vol1/ch03/sec02.typ",
        "notes": "notes/vol1/ch03/sec02.md",
        "out": "vol1/ch03/sec02.html",
        "description": "対称群 Perm(X) の群構造とケイリーの定理（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第3章 群を学ぶ理由",
        "code": "3.3",
        "title": "群の性質と構造",
        "src": "book/src/vol1/ch03/sec03.typ",
        "notes": "notes/vol1/ch03/sec03.md",
        "out": "vol1/ch03/sec03.html",
        "description": "内部自己同型群 Inn(G) ≅ G/Z(G) と単純群の準同型二分法（2 証明）。",
    },
    # 第4章 群論の基本定理
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.1",
        "title": "群の作用と軌道・安定化群定理",
        "src": "book/src/vol1/ch04/sec01.typ",
        "notes": "notes/vol1/ch04/sec01.md",
        "out": "vol1/ch04/sec01.html",
        "description": "群作用と置換表現の対応・軌道安定化群定理・共役作用と類等式（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.2",
        "title": "対称群の共役類と巡回置換",
        "src": "book/src/vol1/ch04/sec02.typ",
        "notes": "notes/vol1/ch04/sec02.md",
        "out": "vol1/ch04/sec02.html",
        "description": "互いに素な置換の可換性と互換・3 巡回置換の共役公式（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.3",
        "title": "交換子群と可解群",
        "src": "book/src/vol1/ch04/sec03.typ",
        "notes": "notes/vol1/ch04/sec03.md",
        "out": "vol1/ch04/sec03.html",
        "description": "交換子群の正規性・アーベル化の普遍性・可解群の基本定理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.4",
        "title": "p 群とその構造",
        "src": "book/src/vol1/ch04/sec04.typ",
        "notes": "notes/vol1/ch04/sec04.md",
        "out": "vol1/ch04/sec04.html",
        "description": "p 群の不動点合同式・中心の非自明性・位数 p² の可換性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.5",
        "title": "シローの定理",
        "src": "book/src/vol1/ch04/sec05.typ",
        "notes": "notes/vol1/ch04/sec05.md",
        "out": "vol1/ch04/sec05.html",
        "description": "シローの第 1・第 2・第 3 定理の完全証明と位数 15, 30, 56 への応用（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.6",
        "title": "生成元と関係式",
        "src": "book/src/vol1/ch04/sec06.typ",
        "notes": "notes/vol1/ch04/sec06.md",
        "out": "vol1/ch04/sec06.html",
        "description": "自由群の普遍性・群の表示の普遍性・二面体群 Dₙ（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.7",
        "title": "位数 12 の群の分類",
        "src": "book/src/vol1/ch04/sec07.typ",
        "notes": "notes/vol1/ch04/sec07.md",
        "out": "vol1/ch04/sec07.html",
        "description": "半直積の構成・シロー正規性二分法・位数 12 の全 5 群分類（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.8",
        "title": "有限アーベル群の基本定理",
        "src": "book/src/vol1/ch04/sec08.typ",
        "notes": "notes/vol1/ch04/sec08.md",
        "out": "vol1/ch04/sec08.html",
        "description": "主成分分解・互いに素な位数の積・最大位数元の整除性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.9",
        "title": "交代群 Aₙ の単純性",
        "src": "book/src/vol1/ch04/sec09.typ",
        "notes": "notes/vol1/ch04/sec09.md",
        "out": "vol1/ch04/sec09.html",
        "description": "3 巡回置換による生成と共役類サイズ判定による A₅ の単純性（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.10",
        "title": "正多面体群と SO(3) の有限部分群",
        "src": "book/src/vol1/ch04/sec10.typ",
        "notes": "notes/vol1/ch04/sec10.md",
        "out": "vol1/ch04/sec10.html",
        "description": "極方程式の 5 型完全分類と 5 つのプラトン立体の回転群（2 証明）。",
    },
]


def find_tool(name: str) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    candidates: list[Path] = []
    local_app = os.environ.get("LOCALAPPDATA")
    if local_app:
        candidates.append(Path(local_app) / "Microsoft" / "WinGet" / "Links" / f"{name}.exe")
        candidates.append(Path(local_app) / "Microsoft" / "WinGet" / "Links" / name)
    home = Path.home()
    candidates.extend([
        home / ".local" / "bin" / f"{name}.exe",
        home / ".local" / "bin" / name,
    ])
    for c in candidates:
        if c.is_file():
            return str(c)
    return None


def chapter_out_path(sec_out: str) -> str:
    parent = str(Path(sec_out).parent).replace("\\", "/")
    return f"{parent}/index.html"


CHAPTER_META: dict[str, dict[str, object]] = {
    "第1章 集合論": {
        "summary": "論理・写像・同値関係と商集合・選択公理・濃度を厳密に整理し、代数学・ガロア理論・圏論で共通して使う言語と Lean 4 の基礎論を固めます。",
        "proofs": 19,
        "goals": [
            "量化子の操作・集合演算・像と逆像・全単射と逆写像の同値性を自在に扱えるようになる。",
            "同値関係と商集合の普遍性を理解し、well-defined 性・写像の標準分解を使いこなせるようになる。",
            "選択公理・ツォルンの補題・ハウスドルフの極大原理の役割と Lean 4 での扱いを把握する。",
            "対等関係・ベルンシュタインの定理・カントールの定理により無限集合の濃度を議論できるようになる。",
        ],
    },
    "第2章 群の基本": {
        "summary": "群・環・体の公理から始め、部分群・位数・準同型・剰余類とラグランジュの定理・正規部分群・直積・3 つの準同型定理までを系統的に築き上げます。",
        "proofs": 29,
        "goals": [
            "群・環・体・整域の公理と基本性質（単位元/逆元の一意性、簡約律、単元群）を正確に証明できる。",
            "部分群の判定条件・生成部分群・元の位数・巡回群の構造を理解する。",
            "準同型写像の核と像・剰余類分解・ラグランジュの定理・両側剰余類を計算と証明の両面で扱える。",
            "正規部分群・剰余群・直積の普遍性と、第 1〜第 3 準同型定理を具体的な群に適用できる。",
        ],
    },
    "第3章 群を学ぶ理由": {
        "summary": "3 次・4 次方程式の代数的解法を振り返り、「なぜ群や対称性を導入するのか」という歴史的・構造的動機をケイリーの定理と単純群の視点から解き明かします。",
        "proofs": 6,
        "goals": [
            "カルダノの解法・フェラーリの解法と分解方程式の背後にある置換の対称性を理解する。",
            "ケイリーの定理により、あらゆる抽象群を置換群の部分群として具体的に実現できることを学ぶ。",
            "内部自己同型群 Inn(G) ≅ G/Z(G) と単純群の準同型二分法を通して群の構造解析へ接続する。",
        ],
    },
    "第4章 群論の基本定理": {
        "summary": "群作用・軌道安定化群定理から共役類・可解群・p 群・シローの定理・生成元と関係式を経て、位数 12 の群の分類・有限アーベル群・A₅ の単純性・正多面体群まで完走します。",
        "proofs": 26,
        "goals": [
            "群作用と置換表現の対応、軌道–安定化群定理、類等式を強力な数え上げ道具として使いこなせる。",
            "交換子群と可解群、p 群の中心の非自明性、シローの第 1〜第 3 定理を完全証明まで追える。",
            "自由群と表示・半直積を用いて位数 12 の群を全 5 種類に完全分類し、有限アーベル群の構造を理解する。",
            "交代群 A₅ の単純性と正多面体群の分類を通して、第 2 巻のガロア理論（5 次方程式の不可解性）への橋を架ける。",
        ],
    },
}


# ---------------------------------------------------------------------------
# Minimal pure-Python LaTeX -> native MathML converter (for notes/**/*.md)
# ---------------------------------------------------------------------------

_BB_MAP = {
    "N": "ℕ",
    "Z": "ℤ",
    "Q": "ℚ",
    "R": "ℝ",
    "C": "ℂ",
    "F": "𝔽",
    "P": "ℙ",
    "H": "ℍ",
}

_TEX_OPS = {
    "ker", "det", "gcd", "lcm", "dim", "deg", "ord", "hom", "Hom",
    "Im", "im", "Ker", "Aut", "Inn", "Gal", "Sym", "Perm", "Alt",
    "sin", "cos", "tan", "log", "exp", "max", "min", "lim", "sup", "inf", "mod",
}

_TEX_SYMBOLS: dict[str, tuple[str, str]] = {
    # Greek uppercase
    "Alpha": ("mi", "Α"), "Beta": ("mi", "Β"), "Gamma": ("mi", "Γ"), "Delta": ("mi", "Δ"),
    "Theta": ("mi", "Θ"), "Lambda": ("mi", "Λ"), "Xi": ("mi", "Ξ"), "Pi": ("mi", "Π"),
    "Sigma": ("mi", "Σ"), "Phi": ("mi", "Φ"), "Psi": ("mi", "Ψ"), "Omega": ("mi", "Ω"),
    # Greek lowercase
    "alpha": ("mi", "α"), "beta": ("mi", "β"), "gamma": ("mi", "γ"), "delta": ("mi", "δ"),
    "epsilon": ("mi", "ε"), "varepsilon": ("mi", "ε"), "zeta": ("mi", "ζ"), "eta": ("mi", "η"),
    "theta": ("mi", "θ"), "iota": ("mi", "ι"), "kappa": ("mi", "κ"), "lambda": ("mi", "λ"),
    "mu": ("mi", "μ"), "nu": ("mi", "ν"), "xi": ("mi", "ξ"), "pi": ("mi", "π"),
    "rho": ("mi", "ρ"), "sigma": ("mi", "σ"), "tau": ("mi", "τ"), "phi": ("mi", "φ"),
    "varphi": ("mi", "φ"), "chi": ("mi", "χ"), "psi": ("mi", "ψ"), "omega": ("mi", "ω"),
    # Set / logic / order / group operators
    "in": ("mo", "∈"), "notin": ("mo", "∉"), "ni": ("mo", "∋"),
    "subset": ("mo", "⊂"), "subseteq": ("mo", "⊆"), "supset": ("mo", "⊃"), "supseteq": ("mo", "⊇"),
    "subsetneq": ("mo", "⊊"), "supsetneq": ("mo", "⊋"),
    "cup": ("mo", "∪"), "cap": ("mo", "∩"), "bigcup": ("mo", "⋃"), "bigcap": ("mo", "⋂"),
    "sqcup": ("mo", "⊔"), "bigsqcup": ("mo", "⨆"), "setminus": ("mo", "∖"),
    "emptyset": ("mi", "∅"), "varnothing": ("mi", "∅"),
    "forall": ("mo", "∀"), "exists": ("mo", "∃"), "neg": ("mo", "¬"),
    "land": ("mo", "∧"), "lor": ("mo", "∨"),
    "times": ("mo", "×"), "cdot": ("mo", "⋅"), "circ": ("mo", "∘"), "pm": ("mo", "±"), "mp": ("mo", "∓"),
    "div": ("mo", "÷"), "oplus": ("mo", "⊕"), "otimes": ("mo", "⊗"),
    "rtimes": ("mo", "⋊"), "ltimes": ("mo", "⋉"),
    "sum": ("mo", "∑"), "prod": ("mo", "∏"),
    "mid": ("mo", "∣"), "nmid": ("mo", "∤"), "parallel": ("mo", "∥"),
    "neq": ("mo", "≠"), "ne": ("mo", "≠"), "leq": ("mo", "≤"), "le": ("mo", "≤"),
    "geq": ("mo", "≥"), "ge": ("mo", "≥"), "equiv": ("mo", "≡"), "sim": ("mo", "∼"),
    "simeq": ("mo", "≃"), "cong": ("mo", "≅"), "approx": ("mo", "≈"),
    "triangleleft": ("mo", "⊲"), "trianglelefteq": ("mo", "⊴"),
    "triangleright": ("mo", "⊳"), "trianglerighteq": ("mo", "⊵"),
    "to": ("mo", "→"), "rightarrow": ("mo", "→"), "leftarrow": ("mo", "←"),
    "mapsto": ("mo", "↦"), "hookrightarrow": ("mo", "↪"), "twoheadrightarrow": ("mo", "↠"),
    "implies": ("mo", "⟹"), "Longrightarrow": ("mo", "⟹"), "Longleftarrow": ("mo", "⟸"),
    "iff": ("mo", "⟺"), "Longleftrightarrow": ("mo", "⟺"), "leftrightarrow": ("mo", "↔"),
    "longrightarrow": ("mo", "⟶"),
    "cdots": ("mo", "⋯"), "ldots": ("mo", "…"), "dots": ("mo", "…"), "vdots": ("mo", "⋮"),
    "langle": ("mo", "⟨"), "rangle": ("mo", "⟩"),
    "infty": ("mi", "∞"), "prime": ("mo", "′"),
    "quad": ("mspace", "1em"), "qquad": ("mspace", "2em"),
    "{": ("mo", "{"), "}": ("mo", "}"), ",": ("mspace", "0.18em"), ";": ("mspace", "0.28em"),
    ":": ("mspace", "0.22em"), "!": ("mspace", "-0.12em"), " ": ("mspace", "0.25em"),
}

_NOT_MAP = {
    "cong": "≇",
    "equiv": "≢",
    "in": "∉",
    "mid": "∤",
    "sim": "≁",
    "simeq": "≄",
    "subset": "⊄",
    "subseteq": "⊈",
    "supset": "⊅",
    "supseteq": "⊉",
    "=": "≠",
}


class _TexParser:
    def __init__(self, src: str) -> None:
        self.s = src
        self.n = len(src)
        self.i = 0

    def _skip_ws(self) -> None:
        while self.i < self.n and self.s[self.i].isspace():
            self.i += 1

    def _read_cmd(self) -> str:
        # assumes self.s[self.i] == '\\'
        self.i += 1
        if self.i >= self.n:
            return ""
        ch = self.s[self.i]
        if ch.isalpha():
            start = self.i
            while self.i < self.n and self.s[self.i].isalpha():
                self.i += 1
            return self.s[start:self.i]
        self.i += 1
        return ch

    def _read_raw_group(self) -> str:
        self._skip_ws()
        if self.i < self.n and self.s[self.i] == "{":
            self.i += 1
            depth = 1
            start = self.i
            while self.i < self.n and depth > 0:
                if self.s[self.i] == "\\" and self.i + 1 < self.n:
                    self.i += 2
                    continue
                if self.s[self.i] == "{":
                    depth += 1
                elif self.s[self.i] == "}":
                    depth -= 1
                self.i += 1
            return self.s[start : self.i - 1]
        if self.i < self.n and self.s[self.i] == "\\":
            return "\\" + self._read_cmd()
        if self.i < self.n:
            ch = self.s[self.i]
            self.i += 1
            return ch
        return ""

    def _wrap_row(self, nodes: list[str]) -> str:
        if not nodes:
            return "<mrow/>"
        if len(nodes) == 1:
            return nodes[0]
        return f"<mrow>{''.join(nodes)}</mrow>"

    def parse_expr(self, stop_at_brace: bool = False) -> str:
        nodes: list[str] = []
        while self.i < self.n:
            self._skip_ws()
            if self.i >= self.n:
                break
            ch = self.s[self.i]
            if stop_at_brace and ch == "}":
                self.i += 1
                break
            if ch in ("^", "_"):
                # Stray script without explicit base
                node = self._attach_scripts("<mrow/>")
                nodes.append(node)
                continue
            atom = self.parse_atom()
            if atom is None:
                continue
            nodes.append(self._attach_scripts(atom))
        return self._wrap_row(nodes)

    def _attach_scripts(self, base: str) -> str:
        sub: str | None = None
        sup: str | None = None
        while True:
            self._skip_ws()
            if self.i >= self.n:
                break
            ch = self.s[self.i]
            if ch == "_" and sub is None:
                self.i += 1
                arg = self.parse_atom()
                sub = arg if arg is not None else "<mrow/>"
            elif ch == "^" and sup is None:
                self.i += 1
                arg = self.parse_atom()
                sup = arg if arg is not None else "<mrow/>"
            else:
                break
        if sub is not None and sup is not None:
            return f"<msubsup>{base}{sub}{sup}</msubsup>"
        if sub is not None:
            return f"<msub>{base}{sub}</msub>"
        if sup is not None:
            return f"<msup>{base}{sup}</msup>"
        return base

    def parse_atom(self) -> str | None:
        self._skip_ws()
        if self.i >= self.n:
            return None
        ch = self.s[self.i]
        if ch == "{":
            self.i += 1
            return self.parse_expr(stop_at_brace=True)
        if ch == "}":
            self.i += 1
            return None
        if ch == "\\":
            cmd = self._read_cmd()
            if not cmd:
                return None
            if cmd in ("left", "right"):
                return self.parse_atom()
            if cmd == "frac":
                num = self.parse_atom() or "<mrow/>"
                den = self.parse_atom() or "<mrow/>"
                return f"<mfrac>{num}{den}</mfrac>"
            if cmd == "binom":
                top = self.parse_atom() or "<mrow/>"
                bot = self.parse_atom() or "<mrow/>"
                return f'<mrow><mo>(</mo><mfrac linethickness="0">{top}{bot}</mfrac><mo>)</mo></mrow>'
            if cmd == "stackrel":
                top = self.parse_atom() or "<mrow/>"
                base = self.parse_atom() or "<mrow/>"
                return f"<mover>{base}{top}</mover>"
            if cmd == "sqrt":
                rad = self.parse_atom() or "<mrow/>"
                return f"<msqrt>{rad}</msqrt>"
            if cmd in ("overline", "bar"):
                inner = self.parse_atom() or "<mrow/>"
                return f"<mover>{inner}<mo>&#x203E;</mo></mover>"
            if cmd == "tilde":
                inner = self.parse_atom() or "<mrow/>"
                return f"<mover>{inner}<mo>~</mo></mover>"
            if cmd == "hat":
                inner = self.parse_atom() or "<mrow/>"
                return f"<mover>{inner}<mo>^</mo></mover>"
            if cmd == "xrightarrow":
                label = self.parse_atom() or "<mrow/>"
                return f"<mover><mo>⟶</mo>{label}</mover>"
            if cmd == "pmod":
                arg = self.parse_atom() or "<mrow/>"
                return (
                    '<mrow><mspace width="0.5em"/><mo>(</mo>'
                    '<mi mathvariant="normal">mod</mi><mspace width="0.25em"/>'
                    f"{arg}<mo>)</mo></mrow>"
                )
            if cmd in ("mathrm", "operatorname"):
                raw = self._read_raw_group()
                return f'<mi mathvariant="normal">{html.escape(raw)}</mi>'
            if cmd == "text":
                raw = self._read_raw_group()
                return f"<mtext>{html.escape(raw)}</mtext>"
            if cmd == "mathbb":
                raw = self._read_raw_group()
                mapped = "".join(_BB_MAP.get(c, c) for c in raw)
                return f"<mi>{html.escape(mapped)}</mi>"
            if cmd == "mathbf":
                raw = self._read_raw_group()
                return f'<mi mathvariant="bold">{html.escape(raw)}</mi>'
            if cmd == "mathcal":
                raw = self._read_raw_group()
                return f'<mi mathvariant="script">{html.escape(raw)}</mi>'
            if cmd == "not":
                self._skip_ws()
                if self.i < self.n and self.s[self.i] == "\\":
                    nxt = self._read_cmd()
                    if nxt in _NOT_MAP:
                        return f"<mo>{_NOT_MAP[nxt]}</mo>"
                    sym = _TEX_SYMBOLS.get(nxt)
                    if sym and sym[0] == "mo":
                        return f"<mo>{sym[1]}&#x0338;</mo>"
                elif self.i < self.n:
                    nxt_ch = self.s[self.i]
                    self.i += 1
                    if nxt_ch in _NOT_MAP:
                        return f"<mo>{_NOT_MAP[nxt_ch]}</mo>"
                    return f"<mo>{html.escape(nxt_ch)}&#x0338;</mo>"
                return "<mo>&#x0338;</mo>"
            if cmd in _TEX_OPS:
                return f'<mi mathvariant="normal">{html.escape(cmd)}</mi>'
            if cmd in _TEX_SYMBOLS:
                tag, val = _TEX_SYMBOLS[cmd]
                if tag == "mspace":
                    return f'<mspace width="{val}"/>'
                return f"<{tag}>{html.escape(val)}</{tag}>"
            return f'<mi mathvariant="normal">{html.escape(cmd)}</mi>'
        if ch.isdigit():
            start = self.i
            while self.i < self.n and self.s[self.i].isdigit():
                self.i += 1
            return f"<mn>{self.s[start:self.i]}</mn>"
        if ch.isalpha() or ch in _BB_MAP.values():
            self.i += 1
            if ch in _BB_MAP.values():
                return f"<mi>{html.escape(ch)}</mi>"
            return f"<mi>{html.escape(ch)}</mi>"
        self.i += 1
        return f"<mo>{html.escape(ch)}</mo>"


def tex_to_mathml(tex: str, display: bool = False) -> str:
    body = _TexParser(tex.strip()).parse_expr()
    disp = ' display="block"' if display else ""
    return f'<math xmlns="http://www.w3.org/1998/Math/MathML"{disp}>{body}</math>'


def inline_md(text: str) -> str:
    placeholders: list[str] = []

    def stash(fragment: str) -> str:
        token = f"\x00PH{len(placeholders)}\x00"
        placeholders.append(fragment)
        return token

    # 1. Protect inline code spans first so `$` inside code is untouched
    work = re.sub(r"`([^`]+)`", lambda m: stash(f"<code>{html.escape(m.group(1))}</code>"), text)
    # 2. Convert display math $$...$$ then inline math $...$
    work = re.sub(
        r"\$\$(.+?)\$\$",
        lambda m: stash(tex_to_mathml(m.group(1), display=True)),
        work,
    )
    work = re.sub(
        r"(?<!\\)\$(?!\$)([^$\n]+?)(?<!\\)\$",
        lambda m: stash(tex_to_mathml(m.group(1), display=False)),
        work,
    )
    # 3. Escape remaining prose and apply emphasis
    work = html.escape(work)
    work = work.replace(r"\$", "$")
    work = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", work)
    # 4. Restore stashed HTML/MathML fragments
    for idx, frag in enumerate(placeholders):
        work = work.replace(f"\x00PH{idx}\x00", frag)
    return work


def render_markdown(md_text: str) -> str:
    lines = md_text.splitlines()
    html_parts: list[str] = []
    in_ul = False
    in_math_block = False
    math_buf: list[str] = []

    def close_ul() -> None:
        nonlocal in_ul
        if in_ul:
            html_parts.append("</ul>")
            in_ul = False

    for raw in lines:
        line = raw.rstrip()
        stripped = line.strip()
        if in_math_block:
            if stripped.endswith("$$"):
                tail = stripped[:-2].strip()
                if tail:
                    math_buf.append(tail)
                html_parts.append(f'<div class="math-block">{tex_to_mathml(" ".join(math_buf), display=True)}</div>')
                in_math_block = False
                math_buf = []
            else:
                math_buf.append(stripped)
            continue
        if stripped.startswith("$$"):
            close_ul()
            if stripped.endswith("$$") and len(stripped) > 4:
                html_parts.append(f'<div class="math-block">{tex_to_mathml(stripped[2:-2], display=True)}</div>')
            else:
                in_math_block = True
                head = stripped[2:].strip()
                math_buf = [head] if head else []
            continue
        if not stripped:
            close_ul()
            continue
        if line.startswith("### "):
            close_ul()
            html_parts.append(f"<h4>{inline_md(line[4:])}</h4>")
        elif line.startswith("## "):
            close_ul()
            html_parts.append(f"<h3>{inline_md(line[3:])}</h3>")
        elif line.startswith("# "):
            close_ul()
            continue
        elif line.startswith("- [ ] "):
            if not in_ul:
                html_parts.append('<ul class="notes-checklist">')
                in_ul = True
            html_parts.append(f"<li>☐ {inline_md(line[6:])}</li>")
        elif line.startswith("- [x] ") or line.startswith("- [X] "):
            if not in_ul:
                html_parts.append('<ul class="notes-checklist">')
                in_ul = True
            html_parts.append(f"<li>☑ {inline_md(line[6:])}</li>")
        elif line.startswith("- "):
            if not in_ul:
                html_parts.append("<ul>")
                in_ul = True
            html_parts.append(f"<li>{inline_md(line[2:])}</li>")
        else:
            close_ul()
            html_parts.append(f"<p>{inline_md(line)}</p>")

    if in_math_block and math_buf:
        html_parts.append(f'<div class="math-block">{tex_to_mathml(" ".join(math_buf), display=True)}</div>')
    close_ul()
    return "\n".join(html_parts)


_DISPLAY_MATH_RE = re.compile(r'<math\b[^>]*\bdisplay="block"[^>]*>.*?</math>', re.DOTALL)


def wrap_display_math(html_str: str) -> str:
    return _DISPLAY_MATH_RE.sub(lambda m: f'<div class="math-block">{m.group(0)}</div>', html_str)


def extract_body(typst_html: str) -> str:
    m = re.search(r"<body[^>]*>(.*)</body>", typst_html, re.DOTALL | re.IGNORECASE)
    return m.group(1).strip() if m else typst_html.strip()


def extract_toc(body_html: str) -> list[tuple[str, str]]:
    toc: list[tuple[str, str]] = []
    for idx, m in enumerate(re.finditer(r"<h[23]([^>]*)>(.*?)</h[23]>", body_html, re.DOTALL), 1):
        attrs, inner = m.group(1), m.group(2)
        plain = re.sub(r"<[^>]+>", "", inner).strip()
        idm = re.search(r'id="([^"]+)"', attrs)
        hid = idm.group(1) if idm else f"sec-h-{idx}"
        toc.append((hid, plain))
    return toc


def ensure_h2_ids(body_html: str) -> str:
    counter = 0

    def repl(m: re.Match[str]) -> str:
        nonlocal counter
        counter += 1
        tag, attrs, inner = m.group(1), m.group(2), m.group(3)
        if 'id="' in attrs:
            return m.group(0)
        return f'<{tag}{attrs} id="sec-h-{counter}">{inner}</{tag}>'

    return re.sub(r"<(h[23])([^>]*)>(.*?)</\1>", repl, body_html, flags=re.DOTALL)


def group_by_chapter() -> list[tuple[str, list[dict[str, str]]]]:
    groups: list[tuple[str, list[dict[str, str]]]] = []
    for s in SECTIONS:
        if not groups or groups[-1][0] != s["chapter"]:
            groups.append((s["chapter"], [s]))
        else:
            groups[-1][1].append(s)
    return groups


# ---------------------------------------------------------------------------
# Automatic Cross-Reference Registry & Lossless HTML Text-Node Autolinker
# ---------------------------------------------------------------------------

BLOCK_KIND_LABELS = {
    "def-box": "定義",
    "thm-box": "定理",
    "prop-box": "命題",
    "lemma-box": "補題",
    "cor-box": "系",
    "example-box": "例",
    "remark-box": "注意",
    "exercise-box": "演習",
    "diagram-box": "図",
}

_XREF_RE = re.compile(
    r"(?:(?P<kind>定義|定理|命題|補題|系|例|注意|演習|図)\s*(?P<num>[0-9]+\.[0-9]+\.[0-9]+'?))"
    r"|(?:(?:第\s*)?(?P<sec>[0-9]+\.[0-9]+)\s*節)"
)


def _extract_typst_calls(text: str, macro_names: tuple[str, ...]) -> list[tuple[str, str]]:
    results: list[tuple[str, str]] = []
    pat = re.compile(r"#(" + "|".join(re.escape(m) for m in macro_names) + r")\s*\(")
    for m in pat.finditer(text):
        macro = m.group(1)
        i = m.end()
        depth = 1
        in_str = False
        while i < len(text) and depth > 0:
            ch = text[i]
            if in_str:
                if ch == "\\":
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
            i += 1
        if depth == 0:
            results.append((macro, text[m.end() : i - 1]))
    return results


def _get_named_str(args: str, key: str) -> str | None:
    m = re.search(rf'\b{re.escape(key)}\s*:\s*"([^"]*)"', args)
    return m.group(1) if m else None


def build_reference_registries() -> tuple[dict[tuple[str, str], dict[str, str]], dict[str, dict[str, str]]]:
    block_reg: dict[tuple[str, str], dict[str, str]] = {}
    section_reg: dict[str, dict[str, str]] = {}
    macros = tuple(BLOCK_KIND_LABELS.keys())
    for s in SECTIONS:
        section_reg[s["code"]] = {"out": s["out"], "title": s["title"]}
        src_path = ROOT / s["src"]
        if not src_path.is_file():
            continue
        txt = src_path.read_text(encoding="utf-8")
        for macro, args in _extract_typst_calls(txt, macros):
            lbl = BLOCK_KIND_LABELS[macro]
            num = _get_named_str(args, "num")
            bid = _get_named_str(args, "id")
            title = _get_named_str(args, "title") or ""
            if num and bid:
                block_reg[(lbl, num)] = {"id": bid, "out": s["out"], "title": title}
    return block_reg, section_reg


class _XrefLinker(HTMLParser):
    VOID_TAGS = {
        "area", "base", "br", "col", "embed", "hr", "img", "input",
        "link", "meta", "param", "source", "track", "wbr",
    }
    SKIP_TAGS = {"a", "code", "pre", "math", "script", "style", "h1", "h2", "h3", "summary"}
    SKIP_CLASSES = {"math-box__header", "proof4__header", "doc-hero", "study-notes__header"}

    def __init__(
        self,
        current_out: str,
        root_prefix: str,
        block_reg: dict[tuple[str, str], dict[str, str]],
        section_reg: dict[str, dict[str, str]],
    ) -> None:
        super().__init__(convert_charrefs=False)
        self.current_out = current_out
        self.root_prefix = root_prefix
        self.block_reg = block_reg
        self.section_reg = section_reg
        self.stack: list[tuple[str, bool, str | None]] = []
        self.out: list[str] = []

    def _in_skip(self) -> bool:
        return any(item[1] for item in self.stack)

    def _current_box_id(self) -> str | None:
        for _, _, bid in reversed(self.stack):
            if bid:
                return bid
        return None

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        raw = self.get_starttag_text()
        self.out.append(raw if raw is not None else f"<{tag}/>")

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        raw = self.get_starttag_text()
        self.out.append(raw if raw is not None else f"<{tag}>")
        t = tag.lower()
        if t in self.VOID_TAGS:
            return
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        cls_tokens = set(attr_map.get("class", "").split())
        is_skip = (t in self.SKIP_TAGS) or bool(cls_tokens & self.SKIP_CLASSES)
        box_id = attr_map.get("id") if (t == "section" and "math-box" in cls_tokens and attr_map.get("id")) else None
        self.stack.append((t, is_skip, box_id))

    def handle_endtag(self, tag: str) -> None:
        self.out.append(f"</{tag}>")
        t = tag.lower()
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i][0] == t:
                del self.stack[i:]
                break

    def handle_entityref(self, name: str) -> None:
        self.out.append(f"&{name};")

    def handle_charref(self, name: str) -> None:
        self.out.append(f"&#{name};")

    def handle_comment(self, data: str) -> None:
        self.out.append(f"<!--{data}-->")

    def handle_decl(self, decl: str) -> None:
        self.out.append(f"<!{decl}>")

    def handle_data(self, data: str) -> None:
        if self._in_skip() or not data:
            self.out.append(data)
            return
        cur_box_id = self._current_box_id()
        pos = 0
        parts: list[str] = []
        for m in _XREF_RE.finditer(data):
            parts.append(data[pos : m.start()])
            matched = m.group(0)
            kind = m.group("kind")
            num = m.group("num")
            sec = m.group("sec")
            if kind and num:
                info = self.block_reg.get((kind, num))
                if info and info["id"] != cur_box_id:
                    target_id = info["id"]
                    if info["out"] == self.current_out:
                        href = f"#{target_id}"
                    else:
                        href = f"{self.root_prefix}{info['out']}#{target_id}"
                    label = f"{kind} {num}"
                    tip = f"{label}：{info['title']}" if info["title"] else label
                    parts.append(
                        f'<a class="xref" href="{html.escape(href, quote=True)}" '
                        f'data-xref-target="{html.escape(target_id, quote=True)}" '
                        f'data-xref-label="{html.escape(label, quote=True)}" '
                        f'title="{html.escape(tip, quote=True)}">{matched}</a>'
                    )
                else:
                    parts.append(matched)
            elif sec:
                sinfo = self.section_reg.get(sec)
                if sinfo and sinfo["out"] != self.current_out:
                    href = f"{self.root_prefix}{sinfo['out']}"
                    label = f"{sec} 節"
                    tip = f"{sec} {sinfo['title']}"
                    parts.append(
                        f'<a class="xref" href="{html.escape(href, quote=True)}" '
                        f'data-xref-label="{html.escape(label, quote=True)}" '
                        f'title="{html.escape(tip, quote=True)}">{matched}</a>'
                    )
                else:
                    parts.append(matched)
            else:
                parts.append(matched)
            pos = m.end()
        if pos == 0:
            self.out.append(data)
        else:
            parts.append(data[pos:])
            self.out.append("".join(parts))

    def get_html(self) -> str:
        return "".join(self.out)


def autolink_references(
    body_html: str,
    current_out: str,
    root_prefix: str,
    block_reg: dict[tuple[str, str], dict[str, str]],
    section_reg: dict[str, dict[str, str]],
) -> str:
    linker = _XrefLinker(current_out, root_prefix, block_reg, section_reg)
    linker.feed(body_html)
    linker.close()
    return linker.get_html()


def build_sidebar(active_out: str | None, root_prefix: str, toc: list[tuple[str, str]]) -> str:
    home_cls = "nav-link active" if active_out is None else "nav-link"
    nav_sections = [
        f'<div><ul class="nav-list"><li><a class="{home_cls}" href="{root_prefix}index.html">ホーム / 目次</a></li></ul></div>'
    ]
    for chap, secs in group_by_chapter():
        ch_out = chapter_out_path(secs[0]["out"])
        ch_cls = "nav-group-link active" if active_out == ch_out else "nav-group-link"
        items = "".join(
            f'<li><a class="nav-link {"active" if active_out == s["out"] else ""}" '
            f'href="{root_prefix}{s["out"]}">{html.escape(s["code"])} {html.escape(s["title"])}</a></li>'
            for s in secs
        )
        nav_sections.append(
            f'<div><div class="nav-group-title">'
            f'<a class="{ch_cls}" href="{root_prefix}{ch_out}">{html.escape(chap)}</a>'
            f'</div><ul class="nav-list">{items}</ul></div>'
        )
    toc_html = ""
    if toc:
        toc_items = "".join(
            f'<li><a class="nav-link" href="#{html.escape(hid)}">{html.escape(title)}</a></li>'
            for hid, title in toc
        )
        toc_html = f"""
        <div class="nav-toc">
          <div class="nav-group-title">この節の構成</div>
          <ul class="nav-list">{toc_items}</ul>
        </div>
        """
    return f"""
    <aside class="sidebar" id="sidebar">
      <a class="brand" href="{root_prefix}index.html">
        <span class="brand-title">MathTextbook</span>
        <span class="brand-sub">代数学・ガロア理論 × Lean 4</span>
      </a>
      {"".join(nav_sections)}
      {toc_html}
    </aside>
    """


PAGE_SCRIPT = """
<script>
(() => {
  const root = document.documentElement;
  const saved = localStorage.getItem('mtb-theme');
  if (saved) {
    root.setAttribute('data-theme', saved);
  } else if (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches) {
    root.setAttribute('data-theme', 'dark');
  }
  const themeBtn = document.getElementById('btn-theme');
  if (themeBtn) {
    const syncLabel = () => {
      themeBtn.textContent = root.getAttribute('data-theme') === 'dark' ? '☀ ライト' : '🌙 ダーク';
    };
    syncLabel();
    themeBtn.addEventListener('click', () => {
      const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
      root.setAttribute('data-theme', next);
      localStorage.setItem('mtb-theme', next);
      syncLabel();
    });
  }
  document.querySelectorAll('[data-proof-toggle]').forEach(btn => {
    btn.addEventListener('click', () => {
      const mode = btn.getAttribute('data-proof-toggle');
      const all = document.querySelectorAll('details.proof-layer');
      if (mode === 'close') {
        all.forEach(d => { d.open = false; });
      } else {
        all.forEach(d => { d.open = d.classList.contains('proof-layer--' + mode); });
      }
    });
  });
  const rootPrefix = document.body.getAttribute('data-root-prefix') || '';
  document.querySelectorAll('details.diagram-fold[data-diagram-file]').forEach(det => {
    const hint = det.querySelector('.diagram-fold__hint');
    const syncHint = () => {
      if (!hint) return;
      hint.textContent = det.open ? 'タップして閉じる' : 'タップして図を表示';
    };
    det.addEventListener('toggle', async () => {
      syncHint();
      if (!det.open || det.dataset.loaded === '1' || det.dataset.loading === '1') return;
      const file = det.getAttribute('data-diagram-file');
      const canvas = det.querySelector('.diagram-fold__canvas');
      if (!file || !canvas) return;
      const url = rootPrefix + 'assets/diagrams/' + file;
      det.dataset.loading = '1';
      try {
        const resp = await fetch(url);
        if (!resp.ok) throw new Error('HTTP ' + resp.status);
        const svgText = await resp.text();
        const doc = new DOMParser().parseFromString(svgText, 'image/svg+xml');
        const svgEl = doc.documentElement;
        if (!svgEl || svgEl.tagName.toLowerCase() !== 'svg') throw new Error('Invalid SVG');
        svgEl.classList.add('diagram-svg');
        canvas.replaceChildren(document.importNode(svgEl, true));
        det.dataset.loaded = '1';
      } catch (_err) {
        const img = document.createElement('img');
        img.src = url;
        img.alt = (det.querySelector('.diagram-fold__title')?.textContent || '図解').trim();
        img.loading = 'lazy';
        img.className = 'diagram-img';
        canvas.replaceChildren(img);
        det.dataset.loaded = '1';
      } finally {
        det.dataset.loading = '0';
      }
    });
  });

  // Cross-reference jump stack & one-tap return bar with proof-layer restoration
  const STACK_KEY = 'mtb-ref-stack';
  const RESTORE_KEY = 'mtb-ref-restore';
  const returnBar = document.getElementById('return-bar');
  const backBtn = document.getElementById('return-bar-back');
  const backText = document.getElementById('return-bar-text');
  const backCount = document.getElementById('return-bar-count');
  const closeBtn = document.getElementById('return-bar-close');

  const readJSON = (key, fallback) => {
    try {
      const raw = sessionStorage.getItem(key);
      return raw ? JSON.parse(raw) : fallback;
    } catch (_e) {
      return fallback;
    }
  };
  const writeJSON = (key, val) => {
    try {
      sessionStorage.setItem(key, JSON.stringify(val));
    } catch (_e) {}
  };
  const removeKey = (key) => {
    try {
      sessionStorage.removeItem(key);
    } catch (_e) {}
  };

  const getStack = () => {
    const arr = readJSON(STACK_KEY, []);
    return Array.isArray(arr) ? arr : [];
  };

  const flashElement = (el) => {
    if (!el) return;
    el.classList.remove('xref-flash');
    void el.offsetWidth;
    el.classList.add('xref-flash');
  };

  const describeOrigin = (el) => {
    const proof = el.closest('.proof4');
    if (proof) {
      const header = proof.querySelector('.proof4__header span');
      const base = header ? header.textContent.replace(/^証明：/, '').trim() : '証明';
      const layer = el.closest('details.proof-layer');
      if (layer) {
        const badge = layer.querySelector('.layer-badge');
        const lbl = badge ? badge.textContent.trim() : '';
        return lbl ? base + '（' + lbl + '）' : base;
      }
      return base;
    }
    const box = el.closest('.math-box');
    if (box) {
      const kind = box.querySelector('.math-box__kind');
      const base = kind ? kind.textContent.trim() : '本文';
      const exerFold = el.closest('details.exer-fold');
      if (exerFold) {
        const sum = exerFold.querySelector('summary');
        const s = sum ? sum.textContent.replace(/を表示$/, '').trim() : '';
        return s ? base + '（' + s + '）' : base;
      }
      return base;
    }
    if (el.closest('#study-notes')) return '学習メモ';
    const h1 = document.querySelector('h1.doc-title');
    return h1 ? h1.textContent.trim() : '元の場所';
  };

  const captureSnapshot = (link) => {
    const anchorEl = link.closest('.proof4[id], .math-box[id], .diagram-fold[id], #study-notes');
    const anchorId = anchorEl ? anchorEl.id : '';
    let proofLayerClass = '';
    const layer = link.closest('details.proof-layer');
    if (layer) {
      const found = Array.from(layer.classList).find(c => c.startsWith('proof-layer--lv'));
      if (found) proofLayerClass = found;
    }
    const detailsPath = [];
    if (anchorEl) {
      const allDetails = Array.from(anchorEl.querySelectorAll('details'));
      let cur = link.closest('details');
      while (cur && anchorEl.contains(cur)) {
        const idx = allDetails.indexOf(cur);
        if (idx >= 0) detailsPath.unshift(idx);
        cur = cur.parentElement ? cur.parentElement.closest('details') : null;
      }
    }
    let refIndex = -1;
    if (anchorEl) {
      const links = Array.from(anchorEl.querySelectorAll('a.xref'));
      refIndex = links.indexOf(link);
    }
    return {
      url: location.pathname + location.search,
      scrollY: window.scrollY || 0,
      anchorId,
      proofLayerClass,
      detailsPath,
      refIndex,
      label: describeOrigin(link),
    };
  };

  const restoreSnapshot = (snap) => {
    if (!snap) return;
    const anchorEl = snap.anchorId ? document.getElementById(snap.anchorId) : null;
    if (anchorEl) {
      if (anchorEl.tagName.toLowerCase() === 'details') anchorEl.open = true;
      if (Array.isArray(snap.detailsPath)) {
        const allDetails = Array.from(anchorEl.querySelectorAll('details'));
        snap.detailsPath.forEach(idx => {
          if (allDetails[idx]) allDetails[idx].open = true;
        });
      }
      if (snap.proofLayerClass) {
        const lyr = anchorEl.querySelector('details.' + snap.proofLayerClass);
        if (lyr) lyr.open = true;
      }
    }
    requestAnimationFrame(() => {
      let target = null;
      if (anchorEl && typeof snap.refIndex === 'number' && snap.refIndex >= 0) {
        const links = anchorEl.querySelectorAll('a.xref');
        if (links[snap.refIndex]) target = links[snap.refIndex];
      }
      if (target) {
        target.scrollIntoView({ behavior: 'smooth', block: 'center' });
        flashElement(target);
      } else if (anchorEl) {
        anchorEl.scrollIntoView({ behavior: 'smooth', block: 'start' });
        flashElement(anchorEl);
      } else if (typeof snap.scrollY === 'number') {
        window.scrollTo({ top: snap.scrollY, behavior: 'smooth' });
      }
    });
  };

  const renderReturnBar = () => {
    if (!returnBar || !backText) return;
    const stack = getStack();
    if (stack.length === 0) {
      returnBar.hidden = true;
      return;
    }
    const top = stack[stack.length - 1];
    backText.textContent = '戻る：' + (top.label || '元の場所');
    if (backCount) {
      if (stack.length >= 2) {
        backCount.textContent = String(stack.length);
        backCount.hidden = false;
      } else {
        backCount.hidden = true;
      }
    }
    returnBar.hidden = false;
  };

  document.addEventListener('click', (e) => {
    const link = e.target.closest('a.xref');
    if (!link) return;
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || e.button !== 0) return;
    const snap = captureSnapshot(link);
    const stack = getStack();
    stack.push(snap);
    if (stack.length > 20) stack.shift();
    writeJSON(STACK_KEY, stack);

    const href = link.getAttribute('href') || '';
    if (href.startsWith('#')) {
      const target = document.getElementById(href.slice(1));
      if (target) {
        e.preventDefault();
        if (target.tagName.toLowerCase() === 'details') target.open = true;
        target.scrollIntoView({ behavior: 'smooth', block: 'start' });
        flashElement(target);
        renderReturnBar();
        if (history.replaceState) {
          history.replaceState(null, '', href);
        }
      }
    }
  });

  if (backBtn) {
    backBtn.addEventListener('click', () => {
      const stack = getStack();
      if (stack.length === 0) {
        renderReturnBar();
        return;
      }
      const entry = stack.pop();
      writeJSON(STACK_KEY, stack);
      const here = location.pathname + location.search;
      if (entry.url === here) {
        restoreSnapshot(entry);
        renderReturnBar();
      } else {
        writeJSON(RESTORE_KEY, entry);
        location.assign(entry.url);
      }
    });
  }

  if (closeBtn) {
    closeBtn.addEventListener('click', () => {
      removeKey(STACK_KEY);
      removeKey(RESTORE_KEY);
      renderReturnBar();
    });
  }

  // On page load: restore prior proof position if returning, or flash hash target
  const pendingRestore = readJSON(RESTORE_KEY, null);
  if (pendingRestore) {
    removeKey(RESTORE_KEY);
    restoreSnapshot(pendingRestore);
  } else if (location.hash && location.hash.length > 1) {
    const hashTarget = document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (hashTarget) {
      if (hashTarget.tagName.toLowerCase() === 'details') hashTarget.open = true;
      requestAnimationFrame(() => flashElement(hashTarget));
    }
  }
  renderReturnBar();
})();
</script>
"""


def wrap_page(
    title: str,
    breadcrumbs_html: str,
    main_html: str,
    active_out: str | None,
    root_prefix: str,
    toc: list[tuple[str, str]],
    show_proof_controls: bool,
) -> str:
    controls = ""
    if show_proof_controls:
        controls = """
        <button class="btn" type="button" data-proof-toggle="lv0">Lv.0 簡易</button>
        <button class="btn" type="button" data-proof-toggle="lv1">Lv.1 標準</button>
        <button class="btn" type="button" data-proof-toggle="lv2">Lv.2 詳細</button>
        <button class="btn" type="button" data-proof-toggle="lv3">Lv.3 Lean 4</button>
        <button class="btn" type="button" data-proof-toggle="close">閉じる</button>
        """
    sidebar = build_sidebar(active_out, root_prefix, toc)
    return f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>{html.escape(title)} — MathTextbook</title>
  <link rel="stylesheet" href="{root_prefix}assets/style.css">
</head>
<body data-root-prefix="{root_prefix}">
  <div class="layout">
    {sidebar}
    <div class="main-wrap">
      <header class="topbar">
        <div class="breadcrumbs">{breadcrumbs_html}</div>
        <div class="toolbar">
          {controls}
          <button class="btn" id="btn-theme" type="button">🌙 ダーク</button>
        </div>
      </header>
      <main class="content">
        {main_html}
      </main>
      <footer class="site-footer">
        Built with Typst (Native HTML + MathML) &amp; Lean 4 · <code>suupia/MathTextbook</code>
      </footer>
    </div>
  </div>
  <div class="return-bar" id="return-bar" hidden role="region" aria-label="元の場所へ戻る">
    <button class="return-bar__back" id="return-bar-back" type="button">
      <span aria-hidden="true">↩</span>
      <span class="return-bar__text" id="return-bar-text">戻る</span>
      <span class="return-bar__count" id="return-bar-count" hidden></span>
    </button>
    <button class="return-bar__close" id="return-bar-close" type="button" aria-label="帰還バーを閉じる">×</button>
  </div>
  {PAGE_SCRIPT}
</body>
</html>
"""


def compile_typst_html(typst_bin: str, src_rel: str) -> str:
    src_path = ROOT / src_rel
    proc = subprocess.run(
        [typst_bin, "compile", "--root", str(ROOT), "--features", "html", "--format", "html", str(src_path), "-"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"typst compile failed for {src_rel}")
    return proc.stdout


def build_chapter_pages() -> None:
    groups = group_by_chapter()
    for gi, (chap, secs) in enumerate(groups):
        ch_out = chapter_out_path(secs[0]["out"])
        out_path = DIST / ch_out
        depth = len(Path(ch_out).parts) - 1
        root_prefix = "../" * depth
        meta = CHAPTER_META.get(chap, {})
        summary = str(meta.get("summary", ""))
        proofs = meta.get("proofs", 0)
        goals = list(meta.get("goals", []))

        cards = "".join(
            f"""
            <a class="card" href="{root_prefix}{s['out']}">
              <div class="card__kicker">{html.escape(s['vol'])} · {html.escape(s['chapter'])}</div>
              <div class="card__title">{html.escape(s['code'])} {html.escape(s['title'])}</div>
              <p class="card__desc">{html.escape(s['description'])}</p>
            </a>
            """
            for s in secs
        )
        goals_html = ""
        if goals:
            li = "".join(f"<li>{html.escape(str(g))}</li>" for g in goals)
            goals_html = f"<h2>この章の到達目標</h2><ul>{li}</ul>"

        nav_links: list[str] = []
        if gi > 0:
            prev_chap, prev_secs = groups[gi - 1]
            prev_out = chapter_out_path(prev_secs[0]["out"])
            nav_links.append(
                f'<a class="section-nav__prev" href="{root_prefix}{prev_out}">'
                f'<span class="section-nav__label">← 前の章</span>'
                f'<span class="section-nav__title">{html.escape(prev_chap)}</span>'
                f"</a>"
            )
        if gi + 1 < len(groups):
            next_chap, next_secs = groups[gi + 1]
            next_out = chapter_out_path(next_secs[0]["out"])
            nav_links.append(
                f'<a class="section-nav__next" href="{root_prefix}{next_out}">'
                f'<span class="section-nav__label">次の章 →</span>'
                f'<span class="section-nav__title">{html.escape(next_chap)}</span>'
                f"</a>"
            )
        nav_html = (
            f'<nav class="section-nav" aria-label="章ナビゲーション">{"".join(nav_links)}</nav>'
            if nav_links
            else ""
        )

        main_html = f"""
        <header class="doc-hero">
          <div class="doc-kicker">{html.escape(secs[0]['vol'])}</div>
          <h1 class="doc-title">{html.escape(chap)}</h1>
          <p class="doc-summary">{html.escape(summary)}</p>
          <div class="doc-badges">
            <span class="badge">全 {len(secs)} 節</span>
            <span class="badge badge--lean">Lean 4 Verified ({proofs} 証明)</span>
            <span class="badge">図解 SVG ({len(secs)} 点・遅延読み込み)</span>
          </div>
        </header>

        {goals_html}

        <h2>この章の節一覧</h2>
        <div class="card-grid">{cards}</div>

        {nav_html}
        <p style="margin-top:1.5rem;text-align:center;">
          <a href="{root_prefix}index.html">← ホーム / 全章の目次に戻る</a>
        </p>
        """
        breadcrumbs = (
            f'<a href="{root_prefix}index.html">ホーム</a> / '
            f'<strong>{html.escape(chap)}</strong>'
        )
        page = wrap_page(
            title=chap,
            breadcrumbs_html=breadcrumbs,
            main_html=main_html,
            active_out=ch_out,
            root_prefix=root_prefix,
            toc=[],
            show_proof_controls=False,
        )
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(page, encoding="utf-8")


def build_index() -> None:
    chapter_blocks = []
    roadmap_items = []
    for chap, secs in group_by_chapter():
        ch_out = chapter_out_path(secs[0]["out"])
        proofs = CHAPTER_META.get(chap, {}).get("proofs", 0)
        cards = "".join(
            f"""
            <a class="card" href="{s['out']}">
              <div class="card__kicker">{html.escape(s['vol'])} · {html.escape(s['chapter'])}</div>
              <div class="card__title">{html.escape(s['code'])} {html.escape(s['title'])}</div>
              <p class="card__desc">{html.escape(s['description'])}</p>
            </a>
            """
            for s in secs
        )
        chapter_blocks.append(
            f'<h2><a class="chapter-heading-link" href="{ch_out}">{html.escape(chap)}</a></h2>'
            f'<div class="card-grid">{cards}</div>'
        )
        code_range = f"{secs[0]['code']}〜{secs[-1]['code']}"
        roadmap_items.append(
            f'<li>第1巻 <a href="{ch_out}"><strong>{html.escape(chap)}（{code_range}）</strong></a>'
            f'（公開中 · {proofs} 証明）</li>'
        )

    main_html = f"""
    <header class="doc-hero">
      <div class="doc-kicker">Interactive Algebra &amp; Galois Theory</div>
      <h1 class="doc-title">MathTextbook</h1>
      <p class="doc-summary">
        Typst v0.15+ ネイティブ HTML/MathML と Lean 4 形式証明を組み合わせた、4 層証明付きの代数学・ガロア理論 Web 教科書です。
      </p>
      <div class="doc-badges">
        <span class="badge">Typst v0.15+ MathML</span>
        <span class="badge badge--lean">Lean 4 Verified (80/80 · Zero sorry)</span>
        <span class="badge">第1巻 全4章 完結 (27 節)</span>
        <span class="badge">SVG 図解 27 点</span>
      </div>
    </header>

    {"".join(chapter_blocks)}

    <h2>この教科書の読み方（4 層証明）</h2>
    <p>各定理・命題の直後には、理解度や目的に応じて開閉できる 4 層の証明ブロックを配置しています。</p>
    <ul>
      <li><strong>Lv.0 簡易証明</strong>：証明の要点・コアとなるアイデアを最短で掴みます。</li>
      <li><strong>Lv.1 標準証明</strong>：大学教科書レベルの簡潔で再現しやすい証明です。</li>
      <li><strong>Lv.2 詳細証明</strong>：論理変形・排中律・選択公理の使用箇所まで省略ゼロで展開します。</li>
      <li><strong>Lv.3 Lean 4 形式証明</strong>：<code>lean/</code> ディレクトリで <code>lake build</code> 検証済みのソースコードを自動埋め込みしています。</li>
    </ul>

    <h2>ロードマップ</h2>
    <ul>
      {"".join(roadmap_items)}
      <li>第2巻：環と体・ガロア理論（予定）</li>
    </ul>
    """
    page = wrap_page(
        title="ホーム / 目次",
        breadcrumbs_html="<strong>ホーム</strong>",
        main_html=main_html,
        active_out=None,
        root_prefix="",
        toc=[],
        show_proof_controls=False,
    )
    (DIST / "index.html").write_text(page, encoding="utf-8")


def main() -> int:
    typst_bin = find_tool("typst")
    if not typst_bin:
        print("ERROR: typst binary not found. Please install Typst v0.15+.", file=sys.stderr)
        return 1

    if DIST.exists():
        shutil.rmtree(DIST)
    (DIST / "assets").mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "book" / "assets" / "style.css", DIST / "assets" / "style.css")
    diagrams_src = ROOT / "book" / "assets" / "diagrams"
    if diagrams_src.is_dir():
        shutil.copytree(diagrams_src, DIST / "assets" / "diagrams")

    block_reg, section_reg = build_reference_registries()

    for idx, s in enumerate(SECTIONS):
        print(f"Building {s['src']} -> dist/{s['out']} ...")
        raw_html = compile_typst_html(typst_bin, s["src"])
        body_html = ensure_h2_ids(extract_body(raw_html))
        toc = extract_toc(body_html)

        depth = len(Path(s["out"]).parts) - 1
        root_prefix = "../" * depth
        body_html = autolink_references(body_html, s["out"], root_prefix, block_reg, section_reg)
        body_html = wrap_display_math(body_html)

        notes_path = ROOT / s["notes"]
        if notes_path.is_file():
            notes_rendered = render_markdown(notes_path.read_text(encoding="utf-8"))
            notes_rendered = autolink_references(notes_rendered, s["out"], root_prefix, block_reg, section_reg)
            toc.append(("study-notes", "学習メモ"))
            body_html += f"""
            <section class="study-notes" id="study-notes">
              <div class="study-notes__header">
                <h2 class="study-notes__title">学習メモ</h2>
                <span class="study-notes__path">{html.escape(s['notes'])}</span>
              </div>
              {notes_rendered}
            </section>
            """

        nav_links: list[str] = []
        if idx > 0:
            prev_s = SECTIONS[idx - 1]
            nav_links.append(
                f'<a class="section-nav__prev" href="{root_prefix}{prev_s["out"]}">'
                f'<span class="section-nav__label">← 前の節</span>'
                f'<span class="section-nav__title">{html.escape(prev_s["code"])} {html.escape(prev_s["title"])}</span>'
                f"</a>"
            )
        if idx + 1 < len(SECTIONS):
            next_s = SECTIONS[idx + 1]
            nav_links.append(
                f'<a class="section-nav__next" href="{root_prefix}{next_s["out"]}">'
                f'<span class="section-nav__label">次の節 →</span>'
                f'<span class="section-nav__title">{html.escape(next_s["code"])} {html.escape(next_s["title"])}</span>'
                f"</a>"
            )
        if nav_links:
            body_html += f'<nav class="section-nav" aria-label="節ナビゲーション">{"".join(nav_links)}</nav>'

        out_path = DIST / s["out"]
        out_path.parent.mkdir(parents=True, exist_ok=True)
        ch_out = chapter_out_path(s["out"])
        breadcrumbs = (
            f'<a href="{root_prefix}index.html">ホーム</a> / '
            f'<a href="{root_prefix}{ch_out}">{html.escape(s["chapter"])}</a> / '
            f'<strong>{html.escape(s["code"])} {html.escape(s["title"])}</strong>'
        )
        page = wrap_page(
            title=f"{s['code']} {s['title']}",
            breadcrumbs_html=breadcrumbs,
            main_html=body_html,
            active_out=s["out"],
            root_prefix=root_prefix,
            toc=toc,
            show_proof_controls=True,
        )
        out_path.write_text(page, encoding="utf-8")

    build_chapter_pages()
    build_index()
    print(f"Build complete: {DIST}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

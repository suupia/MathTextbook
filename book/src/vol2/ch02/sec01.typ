#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch02_Sec01_ModuleDef.lean"

#section-header(
  kicker: "第2巻 第2章 環上の加群",
  title: "2.1 環上の加群・部分加群と準同型",
  summary: "ベクトル空間のスカラー体を一般の環 R に置き換えた「R-加群」を定義します。群論・環論・線形代数を統一する視点のもと、加群の基本則と第 1 準同型定理を Lean 4 で形式証明します。",
  badges: (
    "Lean 4 Verified",
    "R-加群",
    "第 1 準同型定理",
  ),
)

== 2.1.1 R-加群・部分加群・準同型

#def-box(
  id: "v2-c02-s01-def-module",
  num: "2.1.1",
  title: "左 R-加群と準同型",
)[
  単位元つき環 $R$ とアーベル群 $(M, +)$ にスカラー倍 $R times M -> M, (r, m) |-> r dot.op m$ が与えられ、次の 4 公理を満たすとき $M$ を*左 $R$-加群*という。
  1. $r dot.op (m_1 + m_2) = r dot.op m_1 + r dot.op m_2$
  2. $(r + s) dot.op m = r dot.op m + s dot.op m$
  3. $(r s) dot.op m = r dot.op (s dot.op m)$
  4. $1 dot.op m = m$

  $R$ が体のとき、$R$-加群は*ベクトル空間*に他ならない。2 つの $R$-加群 $M, N$ 間の写像 $f : M -> N$ が加法とスカラー倍を保つとき、$f$ を*$R$-加群準同型*（$R$-線形写像）という。
]

#prop-box(
  id: "v2-c02-s01-prop-module-basic",
  num: "2.1.2",
  title: "R-加群の基本則",
)[
  任意の $r in R, m in M$ に対し、次が成り立つ。
  1. $0_R dot.op m = 0_M$
  2. $r dot.op 0_M = 0_M$
  3. $(-r) dot.op m = -(r dot.op m)$
]

#proof4(
  id: "v2-c02-s01-prop-module-basic",
  title: "命題 2.1.2（加群の基本則）",
  intuition: [
    分配律を使って $x + x = x + 0$ の形を作り、アーベル群の簡約律で $x = 0$ を引き出す（第1巻 2.2 節の環の符号規則と全く同じ論法）。
  ],
  standard: [
    1. $0 dot.op m + 0 dot.op m = (0 + 0) dot.op m = 0 dot.op m = 0 dot.op m + 0_M$ より簡約して $0 dot.op m = 0_M$。
    2. $r dot.op 0 + r dot.op 0 = r dot.op (0 + 0) = r dot.op 0 = r dot.op 0 + 0_M$ より $r dot.op 0 = 0_M$。
    3. $r dot.op m + (-r) dot.op m = (r + (-r)) dot.op m = 0 dot.op m = 0_M$ より逆元の一意性から $(-r) dot.op m = -(r dot.op m)$。
  ],
  detailed: [
    Lean 4 証明では補題 `mod_add_left_cancel` と `mod_neg_unique` だけを用いて全 3 式を 2 行ずつで閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s01-prop-module-basic",
)

#example-box(
  id: "v2-c02-s01-ex-modules",
  num: "2.1.2'",
  title: "さまざまな R-加群",
)[
  - *$ZZ$-加群 = アーベル群*：任意のアーベル群 $A$ は整数倍 $n dot.op a$ によって一意に $ZZ$-加群になる。
  - *$K[x]$-加群 = 線形変換付きベクトル空間*：$K$-ベクトル空間 $V$ に線形変換 $T : V -> V$ を指定すると、$x dot.op v := T(v)$ により $K[x]$-加群になる（第2.5 節でジョルダン標準形へ直結）。
  - *イデアルと剰余環*：$R$ の左イデアル $I$ や剰余環 $R\/I$ は自然な左 $R$-加群である。
]

== 2.1.2 剰余加群と第 1 準同型定理

#thm-box(
  id: "v2-c02-s01-thm-module-first-iso",
  num: "2.1.3",
  title: "加群の第 1 準同型定理",
)[
  $R$-加群準同型 $f : M -> N$ に対し、核 $ker(f)$ は $M$ の部分加群、像 $op("Im")(f)$ は $N$ の部分加群であり、自然な $R$-加群同型
  $ M \/ ker(f) tilde.equiv op("Im")(f) $
  が存在する。
]

#proof4(
  id: "v2-c02-s01-thm-module-first-iso",
  title: "定理 2.1.3（加群の第 1 準同型定理）",
  intuition: [
    第1巻 2.10 節（群）・第2巻 1.2 節（環）と同じ普遍性であり、スカラー倍についても $f(r dot.op m) = r dot.op f(m)$ がそのまま商加群へ降りる。
  ],
  standard: [
    部分加群 $N subset.eq M$ による商 $M\/N$ において、$a - b in N ==> r a - r b = r(a - b) in N$ よりスカラー倍が well-defined に定まり、$M\/N$ は $R$-加群となる。$f$ に対して $g(m + ker f) := f(m)$ を定めると well-defined な $R$-線形写像であり、$g(m + ker f) = 0 <==> m in ker f$ から単射、定義から全射である。
  ],
  detailed: [
    Lean 4 では `submodSetoid N` による商 `QuotMod N` 上に `Module R` インスタンスを与え、`ImgSubmod f` への `LinearMap` として存在・単射性・全射性を形式証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s01-thm-module-first-iso",
)

#example-box(
  id: "v2-c02-s01-ex-mod-iso",
  num: "2.1.3'",
  title: "加群の第 1 準同型定理の具体例",
)[
  線形写像 $f : RR^3 -> RR$, $(x, y, z) |-> x + y + z$ は全射であり、核は平面 $H = {x + y + z = 0}$。よって $RR^3\/H tilde.equiv RR$。また $ZZ$-加群の射 $ZZ -> ZZ\/n ZZ$ も $ZZ\/n ZZ tilde.equiv ZZ\/(n)$ を与える。
]

#diagram-box(
  id: "v2-c02-s01-fig-module-iso",
  num: "2.1.1",
  title: "加群の第 1 準同型定理と統一的視点",
  file: "v2-c02-s01-fig-module-iso.svg",
  caption: [群・環・加群のすべてに共通する第 1 準同型定理の可換図式。$ker f$ を潰して像へ同型写像を誘導する。],
)

== 発展コラム

#column-box(
  id: "v2-c02-s01-col-galois",
  kind: "galois",
  title: "拡大体 L は K-ベクトル空間",
)[
  体の拡大 $L\/K$ が与えられたとき、$L$ を $K$-加群（すなわち $K$-ベクトル空間）とみなしたときの次元を*拡大次数* $[L : K] := dim_K L$ という。さらにガロア群 $op("Gal")(L\/K)$ は $L$ 上の $K$-線形変換として作用する（*ガロア表現*の出発点）。
]

#column-box(
  id: "v2-c02-s01-col-category",
  kind: "category",
  title: "アーベル圏 R-Mod",
)[
  左 $R$-加群と $R$-線形写像の圏 $bold("R-Mod")$ は、すべての射に核と余核が存在し $op("coim")(f) tilde.equiv op("im")(f)$ が成り立つ*アーベル圏*（abelian category）の代表例である。これがホモロジー代数（第3巻第6章）の標準舞台となる。
]

== 演習問題

#exercise-box(
  id: "v2-c02-s01-exer-z-mod",
  num: "2.1.1",
  title: "ℤ-加群とアーベル群の同値性",
  problem: [
    任意のアーベル群 $(A, +)$ 上の $ZZ$-加群構造はただ 1 通りに定まることを示せ。
  ],
  hint: [
    $1 dot.op a = a$ と加法性 $(r + s) dot.op a = r dot.op a + s dot.op a$ から帰納的に一意性が決まる。
  ],
  solution: [
    $1 dot.op a = a$, $0 dot.op a = 0$ より正の整数 $n$ に対し $n dot.op a = a + dots.c + a$（$n$ 個）、負の整数 $-n$ に対し $(-n) dot.op a = -(n dot.op a)$ と一意に決定される。これらが公理 (1)〜(4) を満たすことも帰納法から確かめられる。
  ],
)

#exercise-box(
  id: "v2-c02-s01-exer-inj-ker",
  num: "2.1.2",
  title: "線形写像の単射判定",
  problem: [
    $R$-加群準同型 $f : M -> N$ について、$f$ が単射 $<==> ker(f) = {0}$ を示せ。
  ],
  hint: [
    $f(a) = f(b)$ を $f(a - b) = 0$ に書き換える。
  ],
  solution: [
    定理 1.1.4 と同様：$f$ 単射なら $f(a) = 0 = f(0) ==> a = 0$。逆に $ker f = {0}$ なら $f(a) = f(b) ==> f(a - b) = 0 ==> a - b = 0 ==> a = b$。
  ],
)

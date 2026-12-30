#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec01_RingHomIdeal.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.1 環の定義・準同型・部分環とイデアル",
  summary: "第1巻で学んだ群論を土台に、加法と乗法の 2 演算が調和する「環」を改めて掘り下げます。環準同型と核、そして商環を成立させる鍵概念「イデアル」を定義し、単射判定と単項イデアルの最小性を Lean 4 で形式証明します。",
  badges: (
    "Lean 4 Verified",
    "環準同型・核",
    "イデアル",
  ),
)

== 1.1.1 環・部分環・環準同型

#def-box(
  id: "v2-c01-s01-def-ring-hom",
  num: "1.1.1",
  title: "単位元つき環と環準同型",
)[
  集合 $R$ が加法 $+$ に関してアーベル群、乗法 $dot$ に関してモノイド（結合律と単位元 $1$ を持つ）であり、両側の分配律
  $ a (b + c) = a b + a c, quad (a + b) c = a c + b c $
  を満たすとき、$R$ を*環*（ring）という（第1巻 2.2 節）。

  2 つの環 $R, S$ の間の写像 $phi : R -> S$ が次を満たすとき、$phi$ を*環準同型*（ring homomorphism）という。
  1. $phi(1_R) = 1_S$, $phi(0_R) = 0_S$
  2. $phi(a + b) = phi(a) + phi(b)$
  3. $phi(a b) = phi(a) phi(b)$
]

#def-box(
  id: "v2-c01-s01-def-ideal",
  num: "1.1.2",
  title: "両側イデアルと核",
)[
  環 $R$ の部分集合 $I subset.eq R$ が次の 3 条件を満たすとき、$I$ を $R$ の*両側イデアル*（可換環では単に*イデアル*）という。
  1. $0 in I$ であり、加法・逆元で閉じている（$(I, +)$ が $(R, +)$ の部分群）。
  2. 任意の $r in R, a in I$ に対し $r a in I$（左吸収律）。
  3. 任意の $r in R, a in I$ に対し $a r in I$（右吸収律）。

  環準同型 $phi : R -> S$ に対し、$ker(phi) := {x in R mid(bar) phi(x) = 0}$ を $phi$ の*核*という。
]

#prop-box(
  id: "v2-c01-s01-prop-ringhom-basic",
  num: "1.1.3",
  title: "環準同型の基本保存則と核のイデアル性",
)[
  環準同型 $phi : R -> S$ について、任意の $a, b in R$ に対し次が成り立つ。
  1. $phi(-a) = -phi(a)$ および $phi(a - b) = phi(a) - phi(b)$。
  2. 核 $ker(phi)$ は $R$ の両側イデアルである。
]

#proof4(
  id: "v2-c01-s01-prop-ringhom-basic",
  title: "命題 1.1.3（環準同型の基本保存則）",
  intuition: [
    加法については群準同型そのものだから負元・差を保つ。乗法については $phi(r a) = phi(r) dot 0 = 0$ となるため、核は左右どちらから $R$ の元を掛けても吸収される。
  ],
  standard: [
    1. $phi(a) + phi(-a) = phi(a + (-a)) = phi(0) = 0$ より加法逆元の一意性から $phi(-a) = -phi(a)$。差についても $phi(a - b) = phi(a) + phi(-b) = phi(a) - phi(b)$。
    2. $phi(0) = 0$ より $0 in ker(phi)$。和・負元で閉じることは加法準同型性から明らか。さらに $a in ker(phi), r in R$ なら
    $
      phi(r a) = phi(r) phi(a) = phi(r) dot 0 = 0, quad phi(a r) = phi(a) phi(r) = 0 dot phi(r) = 0.
    $
    よって $r a, a r in ker(phi)$ となり、$ker(phi)$ は両側イデアルである。
  ],
  detailed: [
    Lean 4 証明では、`prop_ringhom_map_neg` が $phi(-a) = 0 + phi(-a) = (-phi(a) + phi(a)) + phi(-a) = -phi(a)$ と加法群の公理のみで導出され、`ker` 構造体のフィールドとして `prop_ring_mul_zero` と `prop_ring_zero_mul`（第1巻 2.2 節）を呼び出している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s01-prop-ringhom-basic",
)

== 1.1.2 単射判定と単項イデアル

#thm-box(
  id: "v2-c01-s01-thm-ringhom-inj-ker",
  num: "1.1.4",
  title: "環準同型の単射判定",
)[
  環準同型 $phi : R -> S$ について、次は同値である。
  1. $phi$ は単射である。
  2. $ker(phi) = {0}$。
]

#proof4(
  id: "v2-c01-s01-thm-ringhom-inj-ker",
  title: "定理 1.1.4（環準同型の単射判定）",
  intuition: [
    $phi(a) = phi(b)$ は $phi(a - b) = 0$ と同じ。だから $0$ へ潰れる元が $0$ しかなければ $a - b = 0$、すなわち $a = b$ が従う。
  ],
  standard: [
    (1 $==>$ 2) $a in ker(phi)$ なら $phi(a) = 0 = phi(0)$ であり、単射性から $a = 0$。

    (2 $==>$ 1) $phi(a) = phi(b)$ とすると、命題 1.1.3 より $phi(a - b) = phi(a) - phi(b) = 0$ なので $a - b in ker(phi) = {0}$。よって $a - b = 0$ すなわち $a = b$。
  ],
  detailed: [
    Lean 4 では `a = (a - b) + b = 0 + b = b` を結合律・逆元公理・零元公理のみで直接書き換えて閉じている。この論法は環の乗法可換性を一切仮定せず、非可換環に対してもそのまま成立する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s01-thm-ringhom-inj-ker",
)

#example-box(
  id: "v2-c01-s01-ex-ringhom-inj",
  num: "1.1.4'",
  title: "環準同型の核と単射判定の具体例",
)[
  - *単射の例*：包含写像 $iota : ZZ arrow.r.hook QQ$ や複素数体への埋め込み $RR arrow.r.hook CC$ は核が ${0}$ なので単射。また多項式環への定数埋め込み $R arrow.r.hook R[x]$ も単射である。
  - *非単射の例*：剰余写像 $pi : ZZ -> ZZ \/ n ZZ$（$n >= 2$）の核は $n ZZ eq.not {0}$ なので単射ではない。
  - *体からの準同型*：体 $K$ から零環でない環 $S$ への環準同型は常に単射になる（核は $1$ を含まないイデアルなので ${0}$ のみ；第3章 3.1 節）。
]

#prop-box(
  id: "v2-c01-s01-prop-principal-ideal",
  num: "1.1.5",
  title: "単項イデアルの最小性",
)[
  可換環 $R$ の元 $a in R$ に対し、$(a) := {r a mid(bar) r in R}$ は $a$ を含む最小のイデアルである。すなわち任意のイデアル $I subset.eq R$ に対して、
  $ a in I <==> (a) subset.eq I. $
]

#proof4(
  id: "v2-c01-s01-prop-principal-ideal",
  title: "命題 1.1.5（単項イデアルの最小性）",
  intuition: [
    $a$ を含むイデアルは吸収律により $r a$ を全部含まざるを得ず、逆に $(a)$ 自身は $1 dot a = a$ を含む最小の受け皿である。
  ],
  standard: [
    ($==>$) $a in I$ なら任意の $r in R$ に対し吸収律から $r a in I$ ゆえ $(a) subset.eq I$。

    ($<==$) $1 in R$ より $a = 1 dot a in (a) subset.eq I$。
  ],
  detailed: [
    可換環において `principalIdeal a` がイデアルであることを確認する際、`mul_right_mem` だけは `(r * a) * s = r * (s * a) = (r * s) * a` と可換律 `CommRing.mul_comm` を 1 回使用する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s01-prop-principal-ideal",
)

#example-box(
  id: "v2-c01-s01-ex-principal-ideal",
  num: "1.1.5'",
  title: "単項イデアルと非単項イデアル",
)[
  - *整数環 $ZZ$*：偶数全体 $2 ZZ = (2)$ は単項イデアル。実は $ZZ$ のすべてのイデアルは単項イデアル（PID）。
  - *2 変数多項式環 $QQ[x, y]$*：原点で消える多項式全体 $(x, y) = {f x + g y mid(bar) f, g in QQ[x, y]}$ は単一の元では生成できない（非単項イデアル）。
]

#diagram-box(
  id: "v2-c01-s01-fig-ring-ideal",
  num: "1.1.1",
  title: "環準同型と核イデアルの構造",
  file: "v2-c01-s01-fig-ring-ideal.svg",
  caption: [環準同型 $phi : R -> S$ は核 $ker(phi)$ を $0_S$ へ潰し、吸収律により $r dot ker(phi) subset.eq ker(phi)$ を満たす。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s01-col-galois",
  kind: "galois",
  title: "ガロア理論と環準同型",
)[
  第4章で登場するガロア群 $op("Gal")(L\/K)$ は、拡大体 $L$ から $L$ 自身への環自己同型であって $K$ 上恒等であるものの全体である。体の準同型は常に単射であるから、自己準同型のうち全射なものを選ぶだけで群構造が現れる。
]

#column-box(
  id: "v2-c01-s01-col-category",
  kind: "category",
  title: "環の圏 Ring と始対象 ℤ",
)[
  単位元つき環と環準同型は圏 $bold("Ring")$（可換環は充満部分圏 $bold("CRing")$）をなす。整数環 $ZZ$ から任意の環 $R$ へは $n |-> n dot 1_R$ という環準同型が*ただ 1 つ*存在し、$ZZ$ は $bold("Ring")$ の*始対象*である。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s01-exer-z-pid",
  num: "1.1.1",
  title: "ℤ のイデアルはすべて単項",
  problem: [
    整数環 $ZZ$ の任意のイデアル $I$ はある非負整数 $d >= 0$ を用いて $I = (d)$ と書けることを示せ。
  ],
  hint: [
    $I = {0}$ なら $d = 0$。そうでなければ $I$ に含まれる最小の正整数を $d$ とし、除法の原理を使う。
  ],
  solution: [
    $I eq.not {0}$ のとき、$I$ の正の元全体は空でなく（$-a in I$）、最小の正の元 $d in I$ を取れる。任意の $a in I$ を $a = d q + r$（$0 <= r < d$）と割ると $r = a - d q in I$ となり、最小性から $r = 0$。よって $a in (d)$ となり $I = (d)$。
  ],
)

#exercise-box(
  id: "v2-c01-s01-exer-zero-ring",
  num: "1.1.2",
  title: "1 = 0 ならば零環",
  problem: [
    環 $R$ において $1 = 0$ が成り立てば、$R = {0}$（零環）であることを示せ。また、体や整域の公理に $1 eq.not 0$ を課す理由を述べよ。
  ],
  hint: [
    任意の $r in R$ について $r = r dot 1$ を計算する。
  ],
  solution: [
    任意の $r in R$ に対し $r = r dot 1 = r dot 0 = 0$ となるので $R = {0}$。零環を排除しておかないと、「素イデアル全体 $R$」や「整域の商体」などの分類定理に例外が生じてしまう。
  ],
)

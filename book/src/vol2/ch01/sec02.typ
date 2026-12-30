#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec02_QuotientCRT.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.2 剰余環・準同型定理・中国剰余定理",
  summary: "イデアル I で環 R を割った剰余環 R/I を構成し、その普遍性と環の第 1 準同型定理、そして整数論から多項式環まで幅広く活躍する中国剰余定理（CRT）を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "剰余環",
    "中国剰余定理",
  ),
)

== 1.2.1 剰余環の構成と普遍性

#def-box(
  id: "v2-c01-s02-def-quot-ring",
  num: "1.2.1",
  title: "剰余環 R/I",
)[
  環 $R$ の両側イデアル $I$ に対し、同値関係 $a ~ b <==> a - b in I$ による商集合を $R\/I$ と記す。代表元 $a + I, b + I$ に対して
  $ (a + I) + (b + I) := (a + b) + I, quad (a + I)(b + I) := (a b) + I $
  と定めると well-defined になり、$R\/I$ は単位元 $1 + I$ を持つ環（*剰余環*）となる。
]

#thm-box(
  id: "v2-c01-s02-thm-quotient-ring",
  num: "1.2.2",
  title: "剰余環の環構造と普遍性",
)[
  $I$ を環 $R$ の両側イデアル、$pi : R -> R\/I$ を自然な商射影とする。任意の環準同型 $f : R -> S$ が $I subset.eq ker(f)$ を満たすならば、
  $ g compose pi = f $
  を満たす環準同型 $g : R\/I -> S$ が*ただ 1 つ*存在する。
]

#proof4(
  id: "v2-c01-s02-thm-quotient-ring",
  title: "定理 1.2.2（剰余環の環構造と普遍性）",
  intuition: [
    $I$ の元をすべて $0$ とみなすのが $R\/I$ である。$f$ がすでに $I$ の元を全部 $0$ に送っているなら、代表元の違いは $f$ の値に全く影響しないため、$g(a + I) := f(a)$ がそのまま一意な環準同型になる。
  ],
  standard: [
    *乗法の well-defined 性*：$a_1 - a_2 in I, b_1 - b_2 in I$ のとき
    $ a_1 b_1 - a_2 b_2 = (a_1 - a_2) b_1 + a_2 (b_1 - b_2) in I $
    （右吸収律と左吸収律の両方を使用）。よって積は代表元によらず定まり、環公理は $R$ の公理から直接遺伝する。

    *普遍性*：$a - b in I$ ならば $f(a) - f(b) = f(a - b) = 0$ より $f(a) = f(b)$。したがって `Quotient.lift` により $g(a + I) := f(a)$ が well-defined に定まり、環準同型となる。一意性は $pi$ の全射性より直ちに従う。
  ],
  detailed: [
    Lean 4 では `idealSetoid I` による商型 `QuotRing I` 上に `Ring` インスタンスを構成し、`quotLift` と `Quotient.inductionOn` によって存在と一意性の双方を完全に証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s02-thm-quotient-ring",
)

#example-box(
  id: "v2-c01-s02-ex-quot-ring",
  num: "1.2.2'",
  title: "剰余環の典型例：ℤ/nℤ と ℝ[x]/(x²+1)",
)[
  - *剰余類環 $ZZ\/n ZZ$*：$R = ZZ$, $I = (n)$ とおくと $n$ で割った余りの計算体系が得られる。
  - *複素数体の構成*：$f : RR[x] -> CC$, $p(x) |-> p(i)$ は $f(x^2 + 1) = 0$ を満たすため、普遍性より $RR[x]\/(x^2 + 1) -> CC$ が一意に誘導され、実は同型となる。
]

== 1.2.2 環の第 1 準同型定理と中国剰余定理

#thm-box(
  id: "v2-c01-s02-thm-first-iso-ring",
  num: "1.2.3",
  title: "環の第 1 準同型定理",
)[
  環準同型 $f : R -> S$ に対し、自然な環同型
  $ overline(f) : R \/ ker(f) tilde.equiv op("Im")(f) $
  が存在する。
]

#proof4(
  id: "v2-c01-s02-thm-first-iso-ring",
  title: "定理 1.2.3（環の第 1 準同型定理）",
  intuition: [
    第1巻 2.10 節（群の第 1 準同型定理）の環版である。$ker(f)$ で割れば「同じ値へ行く元同士」がちょうど同一視されるため、像の上への全単射準同型になる。
  ],
  standard: [
    終域を像部分環 $op("Im")(f)$ に制限した環準同型 $f_0 : R -> op("Im")(f)$ に定理 1.2.2 を適用すると、環準同型 $overline(f) : R\/ker(f) -> op("Im")(f)$ が得られる。$overline(f)(a + ker f) = overline(f)(b + ker f)$ は $f(a) = f(b)$ すなわち $a - b in ker(f)$ と同値なので単射。全射性は $op("Im")(f)$ の定義そのものである。
  ],
  detailed: [
    Lean 4 証明では部分環 `ImgSubring f` に `Ring` インスタンスを与え、`quotLift (ker f) fImg` の単射性を `Quotient.inductionOn₂` と `Quotient.sound` で直接示している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s02-thm-first-iso-ring",
)

#example-box(
  id: "v2-c01-s02-ex-first-iso-ring",
  num: "1.2.3'",
  title: "ガウス整数環の商と複素数体",
)[
  代入準同型 $RR[x] -> CC, p(x) |-> p(i)$ は全射で核は $(x^2 + 1)$ だから $RR[x]\/(x^2 + 1) tilde.equiv CC$。同様に $ZZ[x] -> ZZ[i], p(x) |-> p(i)$ より $ZZ[x]\/(x^2 + 1) tilde.equiv ZZ[i]$（ガウス整数環）。
]

#thm-box(
  id: "v2-c01-s02-thm-crt-ring",
  num: "1.2.4",
  title: "中国剰余定理（CRT）",
)[
  環 $R$ の 2 つの両側イデアル $I, J$ が $I + J = R$（すなわち $u + v = 1$ を満たす $u in I, v in J$ が存在）を満たすならば、自然な環準同型
  $
    R \/ (I inter J) tilde.equiv R\/I times R\/J, quad x + (I inter J) |-> (x + I, x + J)
  $
  は同型である。
]

#proof4(
  id: "v2-c01-s02-thm-crt-ring",
  title: "定理 1.2.4（中国剰余定理）",
  intuition: [
    $u in I, v in J$ で $u + v = 1$ なら、$v$ は $mod I$ で $1$・$mod J$ で $0$ になり、$u$ は逆に $mod I$ で $0$・$mod J$ で $1$ になる。だから $x = a v + b u$ と置けば、$mod I$ で $a$・$mod J$ で $b$ を同時に実現できる！
  ],
  standard: [
    対角写像 $d : R -> R\/I times R\/J, r |-> (r + I, r + J)$ は環準同型であり、核は $I inter J$。したがって定理 1.2.2 から単射準同型 $g : R\/(I inter J) arrow.r.hook R\/I times R\/J$ が誘導される。

    *全射性*：任意の $(a + I, b + J)$ に対し $x := a v + b u$ とおくと、
    $ x - a = a(v - 1) + b u = (-a) u + b u in I, $
    $ x - b = a v + b(u - 1) = a v + (-b) v in J. $
    よって $g(x + (I inter J)) = (a + I, b + J)$。
  ],
  detailed: [
    Lean 4 証明では環の可換性を一切仮定せず、$u, v$ が両側イデアルに属することから `(-a) * u + b * u ∈ I` および `a * v + (-b) * v ∈ J` を厳密に計算している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s02-thm-crt-ring",
)

#example-box(
  id: "v2-c01-s02-ex-crt-ring",
  num: "1.2.4'",
  title: "中国剰余定理の具体例：整数と多項式",
)[
  - *整数*：$I = (2), J = (3)$ は $(-1) dot 2 + 1 dot 3 = 1$ より互いに素。$ZZ\/6 ZZ tilde.equiv ZZ\/2 ZZ times ZZ\/3 ZZ$。
  - *多項式*：$K$ が体のとき、$a eq.not b in K$ に対し $(x - a)$ と $(x - b)$ は互いに素（$1/(b-a) dot ((x-a) - (x-b)) = 1$）。よって $K[x]\/((x-a)(x-b)) tilde.equiv K times K$（ラグランジュ補間の代数的正体）。
]

#diagram-box(
  id: "v2-c01-s02-fig-ring-crt",
  num: "1.2.1",
  title: "環の第 1 準同型定理と中国剰余定理",
  file: "v2-c01-s02-fig-ring-crt.svg",
  caption: [左：環準同型 $f : R -> S$ の標準分解 $R\/ker f tilde.equiv op("Im") f$。右：$I + J = R$ のときの中国剰余定理 $R\/(I inter J) tilde.equiv R\/I times R\/J$。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s02-col-galois",
  kind: "galois",
  title: "CRT と円分体・最小多項式の分解",
)[
  ガロア拡大 $L = K(alpha)$ と別の体 $M$ について、$L ⊗_K M tilde.equiv M[x]\/(f(x))$ を $f$ の $M$ 上の既約因子分解 $f = f_1 dots.c f_r$ で中国剰余定理分解すると、拡大体の合成や素イデアルの分解（第3巻の分解群・惰性群）が一気に見通せる。
]

#column-box(
  id: "v2-c01-s02-col-category",
  kind: "category",
  title: "商環は余等化子",
)[
  定理 1.2.2 の普遍性は、$R\/I$ が $bold("Ring")$ における商対象であることを表す。また直積環 $R_1 times R_2$ は $bold("Ring")$ の圏論的積であり、CRT は互いに素なイデアルに対して「交わりによる商」と「直積」が一致することを述べている。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s02-exer-crt-calc",
  num: "1.2.1",
  title: "連立合同式を CRT で解く",
  problem: [
    $x equiv 2 (mod 3)$ かつ $x equiv 3 (mod 5)$ を満たす整数 $x$ を $mod 15$ で求めよ。
  ],
  hint: [
    $6 + (-5) = 1$（$6 in (3), -5 in (5)$）を使う。
  ],
  solution: [
    $u = 6 in (3), v = -5 in (5)$ とすると $u + v = 1$。公式 $x = a v + b u = 2(-5) + 3(6) = 8$。確かに $8 equiv 2 (mod 3)$, $8 equiv 3 (mod 5)$ である。
  ],
)

#exercise-box(
  id: "v2-c01-s02-exer-rx-c",
  num: "1.2.2",
  title: "ℝ[x]/(x²+1) ≅ ℂ の証明",
  problem: [
    環の第 1 準同型定理を用いて $RR[x]\/(x^2 + 1) tilde.equiv CC$ を示せ。
  ],
  hint: [
    $f : RR[x] -> CC$, $p(x) |-> p(i)$ の全射性と核の計算（$x^2 + 1$ による除法）を行う。
  ],
  solution: [
    $f(a + b x) = a + b i$ より全射。明らかに $(x^2+1) subset.eq ker(f)$。逆に $p in ker(f)$ を $p = (x^2+1)q + (a + b x)$ と割ると $0 = p(i) = a + b i$ より $a = b = 0$ となり $p in (x^2+1)$。よって $ker(f) = (x^2+1)$、定理 1.2.3 より同型。
  ],
)

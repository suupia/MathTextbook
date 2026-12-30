#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch03_Sec01_CubicQuartic.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第3章 群を学ぶ理由",
  title: "3.1 3 次方程式と 4 次方程式の解法",
  summary: "カルダノの 3 次方程式の公式とフェラーリの 4 次方程式の解法を、任意の可換環上の代数的恒等式として厳密に導き、5 次方程式で何が起きるのかへの伏線を張ります。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (2/2)", "第3章 3.1"),
)

「なぜ群を学ぶのか？」という問いへの最も劇的な答えは、16 世紀から 19 世紀にかけて数学者たちが格闘した*代数方程式のべき根解法*の歴史にある。本節ではまず、3 次・4 次方程式が実際にどのように解けるかを手を動かして確認する。

== 3.1.1 3 次方程式とカルダノの恒等式

一般の 3 次方程式 $X^3 + a X^2 + b X + c = 0$（標数 $eq.not 3$）は、平行移動 $X = x - a\/3$ によって 2 次の項を消去した*還元形*
$ x^3 + p x + q = 0 $
に帰着できる。

#thm-box(
  id: "v1-c03-s01-thm-vieta-depressed",
  num: "3.1.1",
  title: "カルダノの恒等式と 3 次方程式の解",
)[
  任意の可換環 $R$ と $u, v in R$ に対して、次が成り立つ。
  1. $(u + v)^3 = (u^3 + v^3) + 3 u v (u + v)$。
  2. とくに $u^3 + v^3 = -q$ かつ $3 u v = -p$ を満たせば、$x = u + v$ は $x^3 + p x + q = 0$ の解である。
]

#proof4(
  id: "v1-c03-s01-thm-vieta-depressed",
  title: "定理 3.1.1（カルダノの恒等式）",
  intuition: [
    $(u + v)^3$ を展開して真ん中の 2 項を $3 u v (u + v)$ で括るだけで、$x = u + v$ が $x^3 - 3 u v x - (u^3 + v^3) = 0$ の解になることがひと目で分かる。
  ],
  standard: [
    (1) 可換環 $R$ において展開すると
    $ (u + v)^3 = u^3 + 3 u^2 v + 3 u v^2 + v^3 = (u^3 + v^3) + 3 u v (u + v). $
    (2) $u^3 + v^3 = -q$ と $3 u v = -p$ を (1) に代入すると、
    $ (u + v)^3 + p (u + v) + q = (-q - p(u + v)) + p(u + v) + q = 0. $
  ],
  detailed: [
    Lean 4 では `RingSec.CommRing` の公理のみ（`ring` タクティクなし）を用いて、`left_distrib`, `right_distrib`, `mul_comm`, `mul_assoc`, `ac_rfl` から 8 個の単項式を `u³, v³, u²v, uv²` に揃えて厳密に証明している。なお $u^3, v^3$ は「和が $-q$、積が $-(p\/3)^3$」なので 2 次方程式 $t^2 + q t - (p\/3)^3 = 0$ の解として平方根と立方根だけで求められる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c03-s01-thm-vieta-depressed",
  lean-note: [
    可換環上で証明してあるため、$RR$ や $CC$ だけでなく任意の体（標数 $eq.not 2, 3$）や多項式環上でもそのまま適用できる。
  ],
)

#example-box(
  id: "v1-c03-s01-ex-cardano",
  num: "3.1.1'",
  title: "カルダノの公式の具体例：x³ + 6x - 20 = 0",
)[
  $p = 6$, $q = -20$ であるから、$u^3 + v^3 = 20$, $u v = -p\/3 = -2$（よって $u^3 v^3 = -8$）となる $u^3, v^3$ を探す。2 次方程式 $t^2 - 20 t - 8 = 0$ の解は
  $
    t = 10 plus.minus sqrt(108) = 10 plus.minus 6 sqrt(3) = (1 plus.minus sqrt(3))^3.
  $
  ゆえに $u = 1 + sqrt(3)$, $v = 1 - sqrt(3)$ ととれ、実数解
  $ x = u + v = (1 + sqrt(3)) + (1 - sqrt(3)) = 2 $
  が得られる（実際 $2^3 + 6 dot 2 - 20 = 0$）。
]

== 3.1.2 4 次方程式とフェラーリの分解

4 次方程式 $X^4 + a X^3 + b X^2 + c X + d = 0$ も平行移動 $X = x - a\/4$ によって
$ x^4 + p x^2 + q x + r = 0 $
の形（3 次の項なし）に直せる。

#thm-box(
  id: "v1-c03-s01-thm-ferrari-resolvent",
  num: "3.1.2",
  title: "フェラーリの 4 次分解恒等式",
)[
  任意の可換環 $R$ と $p, q, r, t, x in R$ に対して、次が成り立つ。
  $ (x^2 + t)^2 - ((2 t - p) x^2 - q x + (t^2 - r)) = x^4 + p x^2 + q x + r. $
  したがって $2 t - p$ が非零で、右辺第 2 項（$x$ の 2 次式）の判別式 $q^2 - 4(2 t - p)(t^2 - r) = 0$（*3 次分解方程式*）を満たす $t$ を選べば、左辺は「2 乗引く 2 乗」となり、2 つの 2 次方程式に因数分解できる。
]

#proof4(
  id: "v1-c03-s01-thm-ferrari-resolvent",
  title: "定理 3.1.2（フェラーリの恒等式）",
  intuition: [
    $x^4 + p x^2 + q x + r = 0$ の左辺を $(x^2 + t)^2 = (2 t - p) x^2 - q x + (t^2 - r)$ と移項し、パラメータ $t$ を調節して右辺を完全平方式 $(alpha x + beta)^2$ に仕立てる！
  ],
  standard: [
    左辺を展開すると、
    $
      (x^4 + 2 t x^2 + t^2) - (2 t x^2 - p x^2 - q x + t^2 - r) = x^4 + p x^2 + q x + r.
    $
    右辺の 2 次式 $(2 t - p) x^2 - q x + (t^2 - r)$ が完全平方式 $(alpha x + beta)^2$ になる条件は判別式 $D = q^2 - 4(2 t - p)(t^2 - r) = 0$（$t$ の 3 次方程式）。これは定理 3.1.1 で解けるため、
    $
      (x^2 + t)^2 - (alpha x + beta)^2 & = (x^2 + t - alpha x - beta)(x^2 + t + alpha x + beta) \
      & = 0
    $
    として 2 つの 2 次方程式に分解される。
  ],
  detailed: [
    Lean 4 では `thm_ferrari_identity` として、`RingSec.CommRing` の公理だけから $2 t x^2$ と $t^2$ の相殺を `add_neg_cancel` で厳密に検証している。なお $t = p\/2$ かつ $q = 0$ のときは元の式が複 2 次式 $x^4 + p x^2 + r = 0$ であり、$y = x^2$ とおけば直接解ける。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c03-s01-thm-ferrari-resolvent",
)

#example-box(
  id: "v1-c03-s01-ex-ferrari",
  num: "3.1.2'",
  title: "フェラーリの解法の具体例：x⁴ + 2x² - 8x + 5 = 0",
)[
  $p = 2, q = -8, r = 5$ とおく。3 次分解方程式は
  $ (-8)^2 - 4(2 t - 2)(t^2 - 5) = 0 <==> (t - 1)(t^2 - 5) = 8. $
  これに $t = 3$ を代入すると $(3 - 1)(9 - 5) = 2 times 4 = 8$ となり成立する。したがって定理 3.1.2 より
  $ (x^2 + 3)^2 = 4 x^2 + 8 x + 4 = (2 x + 2)^2 $
  を得る。移項して因数分解すると
  $ (x^2 - 2 x + 1)(x^2 + 2 x + 5) = 0 $
  となり、解 $x = 1$（重解）, $-1 plus.minus 2 i$ が求まる。
]

#diagram-box(
  id: "v1-c03-s01-fig-resolvent",
  num: "3.1.1",
  title: "4 次方程式の正規列と対称性の低減",
  file: "v1-c03-s01-fig-resolvent.svg",
  caption: [4 次方程式の解法は対称群 S₄ の正規列 S₄ ▷ A₄ ▷ V₄ ▷ {e} に沿ってべき根を順次添加していく構造を持つ。],
)

== 発展コラム

#column-box(
  id: "v1-c03-s01-col-galois",
  kind: "galois",
  title: "なぜ 3 次分解方程式が現れたのか？",
)[
  フェラーリの解法で 4 次方程式の解 $alpha_1, alpha_2, alpha_3, alpha_4$ から $y_1 = alpha_1 alpha_2 + alpha_3 alpha_4$, $y_2 = alpha_1 alpha_3 + alpha_2 alpha_4$, $y_3 = alpha_1 alpha_4 + alpha_2 alpha_3$ を作ると、$S_4$ でこれら 3 個を入れ替えたときの*固定部分群*はクラインの四元群 $V_4$ であり、商群 $S_4 \/ V_4 tilde.equiv S_3$ だからこそ「*3 次*」方程式に落ちたのである！
]

#column-box(
  id: "v1-c03-s01-col-category",
  kind: "category",
  title: "多項式恒等式の普遍性（自由可換環）",
)[
  定理 3.1.1 と 3.1.2 の等式は、$ZZ[p, q, r, t, x]$ という*自由可換環*（多項式環）の中で 1 度成り立てば、任意の可換環 $R$ への評価準同型 $ZZ[p, q, r, t, x] -> R$ によってすべての環で同時に成り立つ。
]

== 演習問題

#exercise-box(
  id: "v1-c03-s01-exer-depress",
  num: "3.1.1",
  title: "一般の 3 次式の還元",
  problem: [
    $X^3 + 3 X^2 + 9 X + 9 = 0$ を $X = x - 1$ で還元形に直し、カルダノの公式で実数解を 1 つ求めよ。
  ],
  hint: [
    $X = x - 1$ を代入して $x^3 + 6 x + 2 = 0$ を得る。
  ],
  solution: [
    $X = x - 1$ を代入すると $(x - 1)^3 + 3(x - 1)^2 + 9(x - 1) + 9 = x^3 + 6 x + 2 = 0$。$p = 6, q = 2$ より $u^3 + v^3 = -2, u^3 v^3 = -8$。$t^2 + 2 t - 8 = (t + 4)(t - 2) = 0$ から $u^3 = 2, v^3 = -4$。よって $x = root(3, 2) - root(3, 4)$、したがって $X = -1 + root(3, 2) - root(3, 4)$。
  ],
)

#exercise-box(
  id: "v1-c03-s01-exer-biquadratic",
  num: "3.1.2",
  title: "4 次式の 2 乗の差への分解",
  problem: [
    定理 3.1.2 を用いて、$x^4 + 4$（ソフィー・ジェルマンの恒等式）を 2 つの 2 次式の積に分解せよ。
  ],
  hint: [
    $p = 0, q = 0, r = 4$ で $t = 2$ を代入せよ。
  ],
  solution: [
    $t = 2$ を代入すると
    $
      x^4 + 4 & = (x^2 + 2)^2 - 4 x^2 \
              & = (x^2 + 2)^2 - (2 x)^2 \
              & = (x^2 - 2 x + 2)(x^2 + 2 x + 2).
    $
  ],
)

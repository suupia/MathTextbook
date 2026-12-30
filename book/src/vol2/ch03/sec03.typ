#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch03_Sec03_SeparablePrimitive.lean"

#section-header(
  kicker: "第2巻 第3章 体論の基本",
  title: "3.3 分離拡大と原始元定理",
  summary: "多項式が重根を持たない条件を形式的微分（1.3 節）で特徴づけ、無限体上で有限分離拡大がいつも単拡大 K(θ) で表せる「原始元定理」の核心メカニズムを Lean 4 で形式証明します。",
  badges: (
    "Lean 4 Verified",
    "重根判定・分離拡大",
    "原始元定理",
  ),
)

== 3.3.1 重根判定と分離拡大

#def-box(
  id: "v2-c03-s03-def-separable",
  num: "3.3.1",
  title: "分離多項式と分離拡大",
)[
  体 $K$ 上の既約多項式 $f(x) in K[x]$ が代数閉包 $overline(K)$ において*重根を持たない*とき、$f$ を*分離多項式*という。代数的拡大 $L\/K$ のすべての元 $alpha in L$ の最小多項式が分離的であるとき、$L\/K$ を*分離拡大*という。
]

#thm-box(
  id: "v2-c03-s03-thm-double-root-deriv",
  num: "3.3.2",
  title: "形式的微分による重根判定",
)[
  体 $K$ 上の多項式 $f(x) = (x - a) q(x)$ について、
  $ a "が" f "の重根（" q(a) = 0 "）" <==> f'(a) = 0. $
]

#proof4(
  id: "v2-c03-s03-thm-double-root-deriv",
  title: "定理 3.3.2（重根判定）",
  intuition: [
    積の法則 $f'(x) = 1 dot q(x) + (x - a) q'(x)$ に $x = a$ を入れると第 2 項が消えて $f'(a) = q(a)$ だけが残る！
  ],
  standard: [
    命題 1.3.5（ライプニッツ律）より $f'(x) = (x - a)' q(x) + (x - a) q'(x) = q(x) + (x - a) q'(x)$。$x = a$ を代入すると $f'(a) = q(a)$。よって $f'(a) = 0 <==> q(a) = 0$。
  ],
  detailed: [
    Lean 4 証明では 1.3 節の `prop_eval_deriv_mul` を直接呼び出して 6 行で完全証明している。既約多項式 $f$ では $f' = 0$ でない限り $gcd(f, f') = 1$ となるため、*標数 $0$ の体上のすべての代数拡大は自動的に分離拡大*である！
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s03-thm-double-root-deriv",
)

#example-box(
  id: "v2-c03-s03-ex-separable",
  num: "3.3.2'",
  title: "分離多項式と非分離多項式の例",
)[
  - *標数 $0$*：$f(x) = x^n - a$（$a eq.not 0$）は $f'(x) = n x^(n-1)$ の根が $0$ のみなので $f(0) = -a eq.not 0$ より常に分離的。
  - *標数 $p$ の非分離例*：$K = FF_p (t)$（有理関数体）上の $f(x) = x^p - t$ は既約だが $f'(x) = p x^(p-1) = 0$。実際 $overline(K)$ に根 $alpha$ を取ると $x^p - t = (x - alpha)^p$ となり $p$ 重根を持つ！
]

== 3.3.2 原始元定理（単拡大定理）

#thm-box(
  id: "v2-c03-s03-thm-primitive-element",
  num: "3.3.3",
  title: "原始元定理（有限分離拡大は単拡大）",
)[
  $L\/K$ を有限次分離拡大とする。このときある元 $theta in L$（*原始元*）が存在して $L = K(theta)$ と書ける。
]

#proof4(
  id: "v2-c03-s03-thm-primitive-element",
  title: "定理 3.3.3（原始元定理）",
  intuition: [
    有限体なら $L^times$ が巡回群（3.5 節）だから生成元 $theta$ を取るだけ。無限体なら $L = K(alpha, beta)$ のときに「悪いスカラー $c = (alpha_i - alpha)\/(beta - beta_j)$」が有限個しかないので、それらを避けて $theta = alpha + c beta$ と置けば $K(theta) = K(alpha, beta)$ になる！
  ],
  standard: [
    帰納法により $L = K(alpha, beta)$（$alpha, beta$ は分離的）を示せばよい。$K$ が有限なら 3.5 節より $L^times$ は巡回群。$K$ が無限のとき、$alpha, beta$ の最小多項式 $f, g$ の $overline(K)$ 内の根をそれぞれ $alpha = alpha_1, dots, alpha_m$ と $beta = beta_1, dots, beta_n$ とする。$j >= 2$ で $beta_j eq.not beta$（分離性）なので、禁止値
    $ c_(i j) = (alpha_i - alpha)/(beta - beta_j) quad (j >= 2) $
    は有限個。無限体 $K$ からこれらを避けた $c$ を選び $theta := alpha + c beta$ とおく。すると $f(theta - c x)$ と $g(x)$ の $K(theta)$ 上の最大公約式は唯一の共通根 $beta$ ゆえ $(x - beta)$ となり、$beta in K(theta)$、よって $alpha = theta - c beta in K(theta)$。
  ],
  detailed: [
    Lean 4 スニペットでは、無限体での有限禁止リスト回避 `thm_infinite_avoids_finite` と、
    $
      c eq.not (alpha_i - alpha)(beta - beta_j)^(-1) ==> alpha + c beta eq.not alpha_i + c beta_j
    $
    の厳密計算 `thm_primitive_sep_cond` を形式証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s03-thm-primitive-element",
)

#example-box(
  id: "v2-c03-s03-ex-primitive",
  num: "3.3.3'",
  title: "ℚ(√2, √3) = ℚ(√2 + √3) の具体計算",
)[
  $alpha = sqrt(2), beta = sqrt(3)$ とし $c = 1$ を選ぶと $theta = sqrt(2) + sqrt(3)$。4 通りの共役値 $plus.minus sqrt(2) plus.minus sqrt(3)$ はすべて相異なる！　実際
  $ theta^3 = 11 sqrt(2) + 9 sqrt(3) = 9 theta + 2 sqrt(2) $
  より $sqrt(2) = (theta^3 - 9 theta)\/2 in QQ(theta)$、さらに $sqrt(3) = theta - sqrt(2) in QQ(theta)$。よって $QQ(sqrt(2), sqrt(3)) = QQ(sqrt(2) + sqrt(3))$。
]

#diagram-box(
  id: "v2-c03-s03-fig-primitive",
  num: "3.3.1",
  title: "原始元定理：禁止直線（有限個）を回避する",
  file: "v2-c03-s03-fig-primitive.svg",
  caption: [$theta = alpha + c beta$ が他の共役値 $alpha_i + c beta_j$ と衝突する $c$ は有限個だけなので、無限体から安全な $c$ を選べる。],
)

== 発展コラム

#column-box(
  id: "v2-c03-s03-col-galois",
  kind: "galois",
  title: "原始元定理がガロア理論を単純化する",
)[
  有限次ガロア拡大 $L\/K$ は分離的なので原始元 $theta$ を持ち $L = K(theta)$ と書ける。したがって、$sigma in op("Gal")(L\/K)$ は*ただ 1 つの元 $theta$ の行き先 $sigma(theta)$*（$theta$ の最小多項式の根）だけで完全に決定される！
]

#column-box(
  id: "v2-c03-s03-col-category",
  kind: "category",
  title: "無限体上の多項式の恒等式",
)[
  無限体 $K$ 上では、「多項式としての零 $f = 0$」と「関数としての零 $forall a in K, f(a) = 0$」が一致する。一方、有限体 $FF_p$ では $x^p - x$ が関数としては恒等的に $0$ だが多項式としては非零である。
]

== 演習問題

#exercise-box(
  id: "v2-c03-s03-exer-prim-calc",
  num: "3.3.1",
  title: "ℚ(√2, √3) = ℚ(√2 + √3) の確認",
  problem: [
    $theta = sqrt(2) + sqrt(3)$ とおくとき、$theta$ の $QQ$ 上の最小多項式を求め、$sqrt(2), sqrt(3) in QQ(theta)$ であることを確認せよ。
  ],
  hint: [
    $theta^2 = 5 + 2 sqrt(6)$ から $2 sqrt(6)$ を孤立させて 2 乗する。
  ],
  solution: [
    $(theta^2 - 5)^2 = 24 ==> theta^4 - 10 theta^2 + 1 = 0$。また $1\/theta = sqrt(3) - sqrt(2)$ より $sqrt(3) = (theta + 1\/theta)\/2 in QQ(theta)$、$sqrt(2) = (theta - 1\/theta)\/2 in QQ(theta)$。$[QQ(sqrt(2), sqrt(3)):QQ] = 4$ だから $x^4 - 10 x^2 + 1$ が最小多項式。
  ],
)

#exercise-box(
  id: "v2-c03-s03-exer-charp-insep",
  num: "3.3.2",
  title: "xᵖ - t の重根",
  problem: [
    標数 $p$ の体 $K = FF_p (t)$ 上の多項式 $f(x) = x^p - t$ が、拡大体 $K(alpha)$（$alpha^p = t$）において $(x - alpha)^p$ と分解することを確かめよ。
  ],
  hint: [
    フロベニウス恒等式 $(x - alpha)^p = x^p - alpha^p$（3.5 節）を使う。
  ],
  solution: [
    標数 $p$ では $(x - alpha)^p = x^p + (-alpha)^p = x^p - alpha^p = x^p - t$（$p = 2$ でも $-1 = 1$ より成立）。よって $alpha$ は $p$ 重根。
  ],
)

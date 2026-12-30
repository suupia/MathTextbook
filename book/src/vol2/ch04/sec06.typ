#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch04_Sec06_KummerArtinSchreier.lean"

#section-header(
  kicker: "第2巻 第4章 ガロア理論",
  title: "4.6 クンマー理論とアルティン–シュライアー理論",
  summary: "1 の n 乗根を含む体上では「すべての巡回拡大は n 乗根を足す拡大（クンマー拡大）」であり、標数 p では「すべての p 次巡回拡大は xᵖ - x = a の根を足す拡大（アルティン–シュライアー拡大）」であることを学びます。",
  badges: (
    "Lean 4 Verified",
    "クンマー理論",
    "アルティン–シュライアー理論",
  ),
)

== 4.6.1 クンマー理論（べき根拡大の分類）

#thm-box(
  id: "v2-c04-s06-thm-kummer",
  num: "4.6.1",
  title: "クンマー拡大と巡回拡大の完全分類",
)[
  $K$ を 1 の原始 $n$ 乗根 $zeta_n$ を含む体（$op("char")(K) ∤ n$）とする。
  1. 任意の $a in K^times$ に対し、$L = K(root(n, a))$ はガロア拡大であり、
  $
    chi : op("Gal")(L\/K) arrow.r.hook mu_n, quad sigma |-> sigma(alpha)/alpha quad (alpha = root(n, a))
  $
  は*単射群準同型*である。とくに $op("Gal")(L\/K)$ は $n$ の約数を位数に持つ*巡回群*。
  2. 逆に $L\/K$ が次数 $n$ の巡回ガロア拡大ならば、ある $a in K^times$ が存在して $L = K(root(n, a))$ と書ける。
]

#proof4(
  id: "v2-c04-s06-thm-kummer",
  title: "定理 4.6.1（クンマー理論）",
  intuition: [
    (1) $sigma(alpha)$ も $a$ の $n$ 乗根だから、比 $sigma(alpha)\/alpha$ は 1 の $n$ 乗根 $zeta_n^k in K$ に入る。これが $K$ にあるので $sigma$ が素通りでき、群準同型になる！
    (2) $zeta_n in K$ は $N_(L\/K)(zeta_n) = zeta_n^n = 1$ を満たすので、*ヒルベルトの定理 90（定理 4.5.2）*から $zeta_n = alpha\/sigma(alpha)$ となる $alpha in L^times$ が取れ、すると $alpha^n in K^times$ かつ $L = K(alpha)$！
  ],
  standard: [
    (1) $mu_n subset.eq K$ より $L = K(alpha)$ は $x^n - a$ の最小分解体（かつ分離的）ゆえガロア拡大。$(sigma(alpha)\/alpha)^n = sigma(a)\/a = 1$ より $chi(sigma) in mu_n subset.eq K$。$sigma, tau in G$ に対し $chi(tau) in K$ を $sigma$ が固定するため、
    $
      chi(sigma tau) = (sigma(tau(alpha)))/alpha = sigma(tau(alpha)/alpha) dot sigma(alpha)/alpha = chi(tau) chi(sigma) = chi(sigma) chi(tau).
    $
    単射性は $chi(sigma) = 1 ==> sigma(alpha) = alpha ==> sigma = op("id")$。

    (2) $G = chevron.l sigma chevron.r tilde.equiv C_n$ のとき $N(zeta_n^(-1)) = zeta_n^(-n) = 1$。定理 4.5.2 より $sigma(alpha) = zeta_n alpha$ となる $alpha in L^times$ が存在。すると $sigma(alpha^n) = zeta_n^n alpha^n = alpha^n$ より $a := alpha^n in K^times$。また $sigma^k(alpha) = zeta_n^k alpha$ がすべて異なるため $[K(alpha) : K] = n$、よって $L = K(alpha)$。
  ],
  detailed: [
    Lean 4 証明 `thm_kummer_cocycle` では、`χ(στ) = χ(σ) · χ(τ)` の厳密な乗法的コサイクル等式を一般の体上で完全検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s06-thm-kummer",
)

#example-box(
  id: "v2-c04-s06-ex-kummer",
  num: "4.6.1'",
  title: "クンマー拡大の典型例：ℚ(ω, ∛2)/ℚ(ω)",
)[
  $K = QQ(omega)$ は $mu_3 = {1, omega, omega^2}$ を含む。$L = K(root(3, 2))$ は次数 3 の巡回クンマー拡大であり、生成元 $sigma$ は $sigma(root(3, 2)) = omega root(3, 2)$ を与える（指標 $chi(sigma) = omega$）。
]

== 4.6.2 アルティン–シュライアー理論（標数 p）

#thm-box(
  id: "v2-c04-s06-thm-artin-schreier",
  num: "4.6.2",
  title: "アルティン–シュライアー拡大（標数 p の p 次巡回拡大）",
)[
  $K$ を素数標数 $p > 0$ の体とする。
  1. $a in K$ と $alpha^p - alpha = a$ の根 $alpha$ について、$L = K(alpha)$ はガロア拡大であり、
  $
    psi : op("Gal")(L\/K) arrow.r.hook ZZ\/p ZZ, quad sigma |-> sigma(alpha) - alpha
  $
  は*単射群準同型*である。
  2. 逆に $L\/K$ が次数 $p$ の巡回ガロア拡大ならば、ある $a in K$ が存在して $L = K(alpha)$（$alpha^p - alpha = a$）と書ける。
]

#proof4(
  id: "v2-c04-s06-thm-artin-schreier",
  title: "定理 4.6.2（アルティン–シュライアー理論）",
  intuition: [
    $x^p - x - a$ の微分は $-1 eq.not 0$ だからつねに分離的！　しかも 1 つの根 $alpha$ に対し全 $p$ 個の根が $alpha, alpha + 1, dots, alpha + (p-1)$ と*等差数列*で並ぶ。これがクンマー理論（等比数列 $zeta^k alpha$）の完全な加法版双対である！
  ],
  standard: [
    (1) $f(x) = x^p - x - a$ は $f'(x) = -1 eq.not 0$ より分離的。さらにフロベニウス恒等式（定理 3.5.1）より $(alpha + k)^p - (alpha + k) = alpha^p - alpha + (k^p - k) = a$（$k in FF_p$）なので全根が $L = K(alpha)$ に属しガロア拡大。よって $sigma(alpha) - alpha in FF_p subset.eq K$ が $psi(sigma tau) = psi(sigma) + psi(tau)$ を満たす単射準同型になる。

    (2) $G = chevron.l sigma chevron.r tilde.equiv C_p$ のとき $op("Tr")_(L\/K)(-1) = -p = 0$。定理 4.5.2（加法版）より $sigma(alpha) - alpha = 1$ となる $alpha in L$ が取れ、$sigma(alpha^p - alpha) = (alpha + 1)^p - (alpha + 1) = alpha^p - alpha$ より $a := alpha^p - alpha in K$、$L = K(alpha)$。
  ],
  detailed: [
    Lean 4 証明 `thm_artin_schreier_cocycle` では、`ψ(στ) = ψ(σ) + ψ(τ)` の厳密な加法的コサイクル等式を完全検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s06-thm-artin-schreier",
)

#example-box(
  id: "v2-c04-s06-ex-artin-schreier",
  num: "4.6.2'",
  title: "𝔽₄ = 𝔽₂(α)（α² - α = 1）はアルティン–シュライアー拡大",
)[
  標数 $2$ の $FF_2$ 上で $f(x) = x^2 - x - 1 = x^2 + x + 1$ は既約であり、根を $alpha$ とすると他の根は $alpha + 1$。フロベニウス自己同型 $F$ は $F(alpha) = alpha + 1$、すなわち $psi(F) = 1 in FF_2$ となり、$op("Gal")(FF_4\/FF_2) tilde.equiv ZZ\/2 ZZ$ を与える！
]

#diagram-box(
  id: "v2-c04-s06-fig-kummer-as",
  num: "4.6.1",
  title: "クンマー理論（乗法版）とアルティン–シュライアー理論（加法版）の双対",
  file: "v2-c04-s06-fig-kummer-as.svg",
  caption: [標数 $∤ n$ の等比共役 $zeta_n^k alpha$ と標数 $p$ の等差共役 $alpha + k$ が、ヒルベルトの定理 90 を挟んで見事な双対をなす。],
)

== 発展コラム

#column-box(
  id: "v2-c04-s06-col-galois",
  kind: "galois",
  title: "標数 p の可換 p べき拡大（第3巻へ）",
)[
  $p$ 次拡大の次は $p^2, p^3, dots$ 次巡回拡大！　標数 $p$ でこれらを分類するには、第3巻 7.3–7.4 節の*ヴィット環* $W_n (K)$ を使った*アルティン–シュライアー–ヴィット理論*が登場する。
]

#column-box(
  id: "v2-c04-s06-col-category",
  kind: "category",
  title: "ポントリャーギン双対とクンマー完全列",
)[
  指数 $n$ のアーベル拡大全体は $K^times \/ (K^times)^n$ と双対になる。これは群コホモロジーにおけるクンマー短完全列 $1 -> mu_n -> overline(K)^times arrow.r^(x |-> x^n) overline(K)^times -> 1$ の長完全系列（第3巻 6.5・6.9 節）から一撃で得られる！
]

== 演習問題

#exercise-box(
  id: "v2-c04-s06-exer-kummer-biquad",
  num: "4.6.1",
  title: "双 2 次拡大 ℚ(√2, √3)/ℚ とクンマー理論",
  problem: [
    $n = 2$ のクンマー理論（$-1 in QQ$ より $mu_2 = {plus.minus 1} subset.eq QQ$）の観点から、$QQ(sqrt(2), sqrt(3))\/QQ$ が $QQ^times \/ (QQ^times)^2$ のどの部分群に対応するか答えよ。
  ],
  hint: [
    平方根が $QQ(sqrt(2), sqrt(3))$ に入る有理数類の代表元をすべて挙げる。
  ],
  solution: [
    ${1, 2, 3, 6} mod (QQ^times)^2$（位数 $4$ の $C_2 times C_2$ に同型な部分群）。3 つの非自明元 $2, 3, 6$ がちょうど 3 つの 2 次部分体 $QQ(sqrt(2)), QQ(sqrt(3)), QQ(sqrt(6))$ に対応する。
  ],
)

#exercise-box(
  id: "v2-c04-s06-exer-as-f8",
  num: "4.6.2",
  title: "𝔽₈/𝔽₂ におけるアルティン–シュライアー写像",
  problem: [
    $p = 3$ の標数で $f(x) = x^3 - x - 1 in FF_3 [x]$ が既約であり、その分解体 $FF_(27)\/FF_3$ がアルティン–シュライアー拡大であることを確認せよ。
  ],
  hint: [
    $f(0), f(1), f(2)$ を $mod 3$ で代入して根がないことを見る。
  ],
  solution: [
    $f(0) = -1, f(1) = -1, f(2) = 8 - 2 - 1 = 5 equiv 2 (mod 3)$ で根なしゆえ既約。1 根 $alpha$ を取ると全 3 根は $alpha, alpha + 1, alpha + 2$ であり、フロベニウス $F(alpha) = alpha^3 = alpha + 1$ より $psi(F) = 1 in ZZ\/3 ZZ$。
  ],
)

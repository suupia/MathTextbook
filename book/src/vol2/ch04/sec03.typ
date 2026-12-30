#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch04_Sec03_NaturalIrratCyclotomic.lean"

#section-header(
  kicker: "第2巻 第4章 ガロア理論",
  title: "4.3 ガロア拡大の推進定理と円分体",
  summary: "2 つの体拡大 L/K と M/K を合成する「推進定理（Natural Irrationalities）」と、1 の n 乗根を添加する「円分体 K(ζₙ)/K」を扱います。円分体のガロア群は (ℤ/nℤ)ˣ の部分群となり、つねにアーベル群です。",
  badges: (
    "Lean 4 Verified",
    "推進定理",
    "円分体 K(ζₙ)",
  ),
)

== 4.3.1 ガロア拡大の推進定理

#thm-box(
  id: "v2-c04-s03-thm-natural-irrat",
  num: "4.3.1",
  title: "ガロア拡大の推進定理",
)[
  共通の代数閉包内で $L\/K$ を有限次ガロア拡大、$M\/K$ を任意の拡大とする。このとき合成体 $L M\/M$ も有限次ガロア拡大であり、制限写像
  $
    op("res") : op("Gal")(L M \/ M) -> op("Gal")(L \/ L inter M), quad sigma |-> sigma|_L
  $
  は群の*同型*である。とくに $[L M : M] = [L : L inter M]$。
]

#proof4(
  id: "v2-c04-s03-thm-natural-irrat",
  title: "定理 4.3.1（推進定理）",
  intuition: [
    $sigma in op("Gal")(L M\/M)$ は $M$ 上恒等だから、合成体 $L M$ での振る舞いは $L$ 上への制限 $sigma|_L$ だけで完全に決まる（単射）。さらに $sigma|_L$ で止まるのはちょうど $L inter M$ の元である！
  ],
  standard: [
    $L$ は $K$ 上のある分離多項式 $f$ の最小分解体なので、$L M$ は $M$ 上の $f$ の最小分解体となりガロア拡大。$sigma |-> sigma|_L$ は $op("Gal")(L M\/M) -> op("Gal")(L\/K)$ の準同型で、$sigma|_L = op("id")_L$ なら $L$ と $M$ の両方を固定するから $sigma = op("id")_(L M)$（単射）。その像 $H$ の固定体 $L^H$ は $L$ の元で $M$ を固定する全自己同型に固定される元、すなわち $L inter M$ であり、基本定理より $H = op("Gal")(L\/L inter M)$。
  ],
  detailed: [
    Lean 4 証明 `thm_natural_irrat_injective` では、第1巻 2.5 節の `prop_hom_injective_iff_ker_trivial` を直接使って制限写像の単射性を 3 行で閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s03-thm-natural-irrat",
)

#example-box(
  id: "v2-c04-s03-ex-natural-irrat",
  num: "4.3.1'",
  title: "推進定理による拡大次数の決定",
)[
  $L = QQ(root(3, 2), omega)$（次数 6）、$M = QQ(omega)$（次数 2）のとき $L inter M = QQ(omega)$ なので $[L M : M] = [L : QQ(omega)] = 3$。
  また $L_1 = QQ(sqrt(2)), L_2 = QQ(sqrt(3))$ のとき $L_1 inter L_2 = QQ$ なので
  $
    op("Gal")(QQ(sqrt(2), sqrt(3))\/QQ(sqrt(3))) tilde.equiv op("Gal")(QQ(sqrt(2))\/QQ) tilde.equiv C_2
  $
  （第1巻 2.9 節の直積分解！）。
]

== 4.3.2 円分体 K(ζₙ)/K

#thm-box(
  id: "v2-c04-s03-thm-cyclotomic-gal",
  num: "4.3.2",
  title: "円分体のガロア群は (ℤ/nℤ)ˣ の部分群",
)[
  $zeta_n$ を 1 の原始 $n$ 乗根とする（$op("char")(K) ∤ n$）。このとき円分拡大 $K(zeta_n)\/K$ は有限次ガロア拡大であり、
  $
    chi : op("Gal")(K(zeta_n)\/K) arrow.r.hook (ZZ\/n ZZ)^times, quad sigma(zeta_n) = zeta_n^(chi(sigma))
  $
  は*単射群準同型*である。とくに $op("Gal")(K(zeta_n)\/K)$ はつねに*アーベル群*である。
]

#proof4(
  id: "v2-c04-s03-thm-cyclotomic-gal",
  title: "定理 4.3.2（円分体のガロア群）",
  intuition: [
    $sigma$ は $zeta_n$ を別の原始 $n$ 乗根 $zeta_n^a$（$gcd(a, n) = 1$）へ送るほかない。$sigma$ を 2 回合成すれば指数が掛け算されるから $chi(sigma tau) = chi(sigma) chi(tau)$ になり、しかも $(ZZ\/n ZZ)^times$ は可換群だから部分群もすべて可換！
  ],
  standard: [
    $K(zeta_n)$ は $x^n - 1$ の最小分解体であり、$(x^n - 1)' = n x^(n-1)$ より分離的ゆえガロア拡大。任意の $sigma in op("Gal")(K(zeta_n)\/K)$ に対し $sigma(zeta_n)$ も原始 $n$ 乗根だから $sigma(zeta_n) = zeta_n^a$（$gcd(a, n) = 1$）が一意（$mod n$）に決まる。合成について
    $ (sigma tau)(zeta_n) = sigma(zeta_n^b) = (sigma(zeta_n))^b = zeta_n^(a b) $
    より $chi$ は準同型。$chi(sigma) = 1$ なら $sigma(zeta_n) = zeta_n$ より $sigma = op("id")$（単射）。$(ZZ\/n ZZ)^times$ が可換ゆえ $op("Gal")(K(zeta_n)\/K)$ もアーベル群。
  ],
  detailed: [
    Lean 4 証明 `thm_cyclotomic_galois_abelian` では、可換群への単射準同型を持つ群が必ず可換であることを `hχ_inj` と `χ.map_mul` で 3 行で証明している。さらに $K = QQ$ のときは円分多項式 $Phi_n (x)$ の既約性により $chi$ は全単射となり、$op("Gal")(QQ(zeta_n)\/QQ) tilde.equiv (ZZ\/n ZZ)^times$（位数 $phi(n)$）となる！
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s03-thm-cyclotomic-gal",
)

#example-box(
  id: "v2-c04-s03-ex-cyclotomic",
  num: "4.3.2'",
  title: "ℚ(ζ₅) の実部分体と ℚ(ζ₈)",
)[
  - *$QQ(zeta_5)\/QQ$*：$op("Gal") tilde.equiv (ZZ\/5 ZZ)^times tilde.equiv C_4$（巡回群）。唯一の指数 2 部分群 ${plus.minus 1}$ に対応する固定体は $QQ(zeta_5 + zeta_5^(-1)) = QQ(sqrt(5))$（正五角形の作図が可能である根拠！）。
  - *$QQ(zeta_8)\/QQ$*：$op("Gal") tilde.equiv (ZZ\/8 ZZ)^times tilde.equiv C_2 times C_2$（非巡回アーベル群）。3 つの 2 次部分体 $QQ(i), QQ(sqrt(2)), QQ(sqrt(-2))$ を持つ。
]

#diagram-box(
  id: "v2-c04-s03-fig-natural-irrat",
  num: "4.3.1",
  title: "推進定理の平行四辺形と円分体 ℚ(ζ₅)",
  file: "v2-c04-s03-fig-natural-irrat.svg",
  caption: [左：推進定理 $op("Gal")(L M\/M) tilde.equiv op("Gal")(L\/L inter M)$ のダイヤモンド図式。右：$QQ(zeta_5)$ のガロア群 $C_4$ と中間体 $QQ(sqrt(5))$。],
)

== 発展コラム

#column-box(
  id: "v2-c04-s03-col-galois",
  kind: "galois",
  title: "クロネッカー–ウェーバーの定理",
)[
  $QQ$ 上の有限次*アーベル拡大*（ガロア群が可換である拡大）は、例外なくある円分体 $QQ(zeta_n)$ の部分体になる！　これは類体論（20 世紀代数的整数論の金字塔）の最も美しい出発点である。
]

#column-box(
  id: "v2-c04-s03-col-category",
  kind: "category",
  title: "べき根拡大に 1 の n 乗根を足す役割",
)[
  第4.7 節でガロアの可解性定理を示す際、まず円分体 $K(zeta_n)$ を推進定理で底体に追加してから、クンマー理論（4.6 節）を適用する。円分体のガロア群が可換（＝可解）だからこそ、全体の可解性が全く壊れない！
]

== 演習問題

#exercise-box(
  id: "v2-c04-s03-exer-cos-72",
  num: "4.3.1",
  title: "cos(2π/5) を求める",
  problem: [
    $eta = zeta_5 + zeta_5^(-1) = 2 cos(2 pi \/ 5)$ が満たす 2 次方程式を導き、$cos(2 pi \/ 5) = (sqrt(5) - 1)\/4$ を示せ。
  ],
  hint: [
    $zeta_5^2 + zeta_5 + 1 + zeta_5^(-1) + zeta_5^(-2) = 0$ を $eta$ で書き換える。
  ],
  solution: [
    $eta^2 = zeta_5^2 + 2 + zeta_5^(-2)$ だから $eta^2 + eta - 1 = 0$。$cos(2 pi \/ 5) > 0$ より $eta = (-1 + sqrt(5))\/2$、よって $cos(2 pi \/ 5) = (sqrt(5) - 1)\/4$。
  ],
)

#exercise-box(
  id: "v2-c04-s03-exer-z8-sub",
  num: "4.3.2",
  title: "ℚ(ζ₈) の 3 つの 2 次部分体",
  problem: [
    $zeta_8 = e^(2 pi i \/ 8) = (1 + i)\/sqrt(2)$ に対し、$zeta_8^2$, $zeta_8 + zeta_8^(-1)$, $zeta_8 - zeta_8^(-1)$ を計算して $QQ(zeta_8)$ の 3 つの 2 次部分体を特定せよ。
  ],
  hint: [
    $zeta_8^4 = -1$ とオイラーの公式を使う。
  ],
  solution: [
    $zeta_8^2 = i$、$zeta_8 + zeta_8^(-1) = 2 cos(pi\/4) = sqrt(2)$、$zeta_8 - zeta_8^(-1) = 2 i sin(pi\/4) = sqrt(-2)$。よって 3 つの 2 次部分体は $QQ(i)$, $QQ(sqrt(2))$, $QQ(sqrt(-2))$ である。
  ],
)

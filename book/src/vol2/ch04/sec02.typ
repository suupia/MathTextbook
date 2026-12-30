#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch04_Sec02_SymDiscCubicQuartic.lean"

#section-header(
  kicker: "第2巻 第4章 ガロア理論",
  title: "4.2 対称式・判別式と 3 次・4 次多項式のガロア群",
  summary: "具体的な多項式のガロア群を計算する最強の道具が「差積 Δ と判別式 D = Δ²」です。互換が Δ の符号を反転させ D を保つ性質を形式証明し、既約 3 次・4 次多項式のガロア群を決定します。",
  badges: (
    "Lean 4 Verified",
    "判別式 D = Δ²",
    "3 次・4 次ガロア群",
  ),
)

== 4.2.1 差積 Δ と判別式 D = Δ²

#def-box(
  id: "v2-c04-s02-def-disc",
  num: "4.2.1",
  title: "差積と判別式",
)[
  モニック $n$ 次多項式 $f(x) = product_(i=1)^n (x - alpha_i)$ の*差積*と*判別式*をそれぞれ
  $
    Delta := product_(1 <= i < j <= n) (alpha_i - alpha_j), quad D := Delta^2 = product_(1 <= i < j <= n) (alpha_i - alpha_j)^2
  $
  と定義する。対称式の基本定理により $D$ は $f$ の係数の多項式として表される（例：$x^3 + p x + q$ では $D = -4 p^3 - 27 q^2$）。
]

#thm-box(
  id: "v2-c04-s02-thm-disc-action",
  num: "4.2.2",
  title: "差積への符号作用と交代群判定",
)[
  分離多項式 $f(x) in K[x]$（標数 $eq.not 2$）のガロア群 $G subset.eq S_n$ について、任意の $sigma in G$ に対し
  $ sigma(Delta) = op("sgn")(sigma) Delta, quad sigma(D) = D. $
  したがって、
  $
    G subset.eq A_n & <==> Delta in K \
                    & <==> D in (K^times)^2.
  $
]

#proof4(
  id: "v2-c04-s02-thm-disc-action",
  title: "定理 4.2.2（差積と判別式の不変性）",
  intuition: [
    互換は $Delta$ の符号を反転し、$A_n$ の元（偶置換）は符号を保つ。だから「すべての $sigma in G$ が $Delta$ を固定する」＝「$Delta$ が基礎体 $K$ にある」＝「$G subset.eq A_n$」が一発でわかる！
  ],
  standard: [
    $f$ は分離的だから $Delta eq.not 0$。また標数 $eq.not 2$ ゆえ $Delta eq.not -Delta$。互換は $(alpha_i - alpha_j)$ を $-(alpha_i - alpha_j)$ に変えて他の因子ペアを置換するため $sigma(Delta) = op("sgn")(sigma) Delta$。よってガロアの基本定理（定理 4.1.4）より：
    $
      Delta in K & <==> forall sigma in G, sigma(Delta) = Delta \
                 & <==> forall sigma in G, op("sgn")(sigma) = 1 \
                 & <==> G subset.eq A_n.
    $
    さらに $D = Delta^2$ より $Delta in K <==> D in (K^times)^2$。
  ],
  detailed: [
    Lean 4 では 3 根の場合の互換作用 `thm_disc3_swap_invariance`（`delta3 b a c = -delta3 a b c`, `disc3 b a c = disc3 a b c`）と 3 巡回置換の不変性 `thm_delta3_cycle_fixed`（`delta3 b c a = delta3 a b c`）を一般の可換環上で完全証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s02-thm-disc-action",
)

#example-box(
  id: "v2-c04-s02-ex-disc-calc",
  num: "4.2.2'",
  title: "判別式で √D の二次拡大を見抜く",
)[
  $f(x) = x^3 + p x + q$ の判別式は $D = -4 p^3 - 27 q^2$。たとえば $x^3 - 2$（$p=0, q=-2$）では $D = -27(-2)^2 = -108 = -3 dot 6^2$。$-3$ は $QQ$ で平方数でないため $Delta in.not QQ$、よってガロア群は $A_3$ には収まらない。
]

== 4.2.2 既約 3 次・4 次多項式のガロア群

#thm-box(
  id: "v2-c04-s02-thm-cubic-galois",
  num: "4.2.3",
  title: "既約 3 次分離多項式のガロア群二分法",
)[
  体 $K$（標数 $eq.not 2$）上の既約 3 次分離多項式 $f(x) in K[x]$ のガロア群 $G$ は次のちょうど 2 通りに分かれる。
  1. $D in (K^times)^2$ のとき：$G tilde.equiv A_3 tilde.equiv C_3$（位数 $3$）。
  2. $D in.not (K^times)^2$ のとき：$G tilde.equiv S_3$（位数 $6$）。
]

#proof4(
  id: "v2-c04-s02-thm-cubic-galois",
  title: "定理 4.2.3（3 次多項式のガロア群）",
  intuition: [
    $f$ が既約なので $1$ 根を添加した時点で拡大次数が $3$。よって $3 divides |G|$ かつ $|G| divides |S_3| = 6$。すると $|G|$ は $3$ か $6$ の二択しかなく、定理 4.2.2 の判別式テストで即座に決まる！
  ],
  standard: [
    根の 1 つ $alpha$ について $[K(alpha) : K] = 3$ だから、塔の公式より $3 divides [L : K] = |G|$。また $G subset.eq S_3$ より $|G| divides 6$。したがって $|G| in {3, 6}$。定理 4.2.2 により
    $
      D in (K^times)^2 & <==> G subset.eq A_3 \
                       & <==> |G| = 3
    $
    （$G tilde.equiv C_3$）、そうでなければ $|G| = 6$（$G tilde.equiv S_3$）。
  ],
  detailed: [
    Lean 4 証明 `thm_cubic_galois_dichotomy` では $3 divides |G|$ かつ $|G| divides 6$ から $|G| = 3 or |G| = 6$ となる数論的二分法を完全に検証している。4 次既約多項式でも同様に、3 次分解方程式（第1巻 3.1 節）の既約性と判別式 $D$ によって $S_4, A_4, D_4, V_4, C_4$ の全 5 群が完全判定できる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s02-thm-cubic-galois",
)

#example-box(
  id: "v2-c04-s02-ex-cubic-examples",
  num: "4.2.3'",
  title: "x³ - 2 と x³ - 3x + 1 のガロア群",
)[
  - *$x^3 - 2 in QQ[x]$*：$D = -108 in.not (QQ^times)^2$ より $op("Gal")(x^3 - 2\/QQ) tilde.equiv S_3$。
  - *$x^3 - 3 x + 1 in QQ[x]$*：$plus.minus 1$ が根でないので既約。判別式は $D = -4(-3)^3 - 27(1)^2 = 108 - 27 = 81 = 9^2 in (QQ^times)^2$！　よって $op("Gal")(x^3 - 3 x + 1\/QQ) tilde.equiv C_3$。
]

#diagram-box(
  id: "v2-c04-s02-fig-cubic-quartic",
  num: "4.2.1",
  title: "既約 3 次・4 次多項式のガロア群判定フロー",
  file: "v2-c04-s02-fig-cubic-quartic.svg",
  caption: [判別式 $D$ が平方数かどうかで $A_n$ 内か外かを判定。4 次ではさらに 3 次分解方程式を使って 5 群を識別する。],
)

== 発展コラム

#column-box(
  id: "v2-c04-s02-col-galois",
  kind: "galois",
  title: "4 次多項式のガロア群（全 5 群）",
)[
  既約 4 次多項式 $f$ のガロア群は $S_4$ の推移的部分群である $S_4, A_4, D_4, V_4, C_4$ のいずれか。これは第1巻 3.1 節のフェラーリの分解方程式（3 次式）が $QQ$ 上可約か既約か、そして $D$ が平方数かどうかの組み合わせで完全に分類される！
]

#column-box(
  id: "v2-c04-s02-col-category",
  kind: "category",
  title: "2・3・4 次体のパラメータ化（第3巻へ）",
)[
  第3巻 7.7 節では、本節の判別式・分解方程式を整数環上へ持ち上げて「2 次・3 次・4 次体の族」を幾何学的にパラメータ化する現代整数論（バルガヴァの仕事など）を眺める。
]

== 演習問題

#exercise-box(
  id: "v2-c04-s02-exer-x3-3x-1",
  num: "4.2.1",
  title: "x³ - 3x + 1 のガロア群",
  problem: [
    $f(x) = x^3 - 3 x + 1 in QQ[x]$ が既約であることを示し、そのガロア群を決定せよ。
  ],
  hint: [
    有理根定理で候補を $plus.minus 1$ に絞り、判別式 $D = -4 p^3 - 27 q^2$ を計算する。
  ],
  solution: [
    $f(1) = -1 eq.not 0$, $f(-1) = 3 eq.not 0$ より既約。$D = -4(-3)^3 - 27 dot 1^2 = 81 = 9^2 in (QQ^times)^2$。定理 4.2.3 よりガロア群は $A_3 tilde.equiv C_3$。
  ],
)

#exercise-box(
  id: "v2-c04-s02-exer-x3-x-1",
  num: "4.2.2",
  title: "x³ + x + 1 のガロア群",
  problem: [
    $f(x) = x^3 + x + 1 in QQ[x]$ のガロア群を $QQ$ 上と $FF_2$ 上の両方で求めよ。
  ],
  hint: [
    $QQ$ 上は判別式 $D = -4 - 27 = -31$。$FF_2$ 上は有限体の定理 3.5.2 を使う。
  ],
  solution: [
    $QQ$ 上：$f(plus.minus 1) eq.not 0$ より既約。$D = -31 in.not (QQ^times)^2$ よりガロア群は $S_3$。
    $FF_2$ 上：演習 3.1.1 より既約で分解体は $FF_8$、定理 3.5.2 よりガロア群は $C_3$！
  ],
)

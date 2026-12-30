#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch04_Sec05_TraceNormH90.lean"

#section-header(
  kicker: "第2巻 第4章 ガロア理論",
  title: "4.5 トレース・ノルム・正規底とヒルベルトの定理 90",
  summary: "ガロア群の作用で共役をすべて足したものが「トレース」、掛けたものが「ノルム」です。巡回拡大において N(α) = 1 を α = β / σ(β) に解きほぐす「ヒルベルトの定理 90」は、クンマー理論と群のコホモロジー（第3巻）への入口です。",
  badges: (
    "Lean 4 Verified",
    "トレース・ノルム",
    "ヒルベルトの定理 90",
  ),
)

== 4.5.1 トレース・ノルム・正規底

#prop-box(
  id: "v2-c04-s05-prop-trace-norm",
  num: "4.5.1",
  title: "トレースの線形性とノルムの乗法性",
)[
  有限次ガロア拡大 $L\/K$（ガロア群 $G = op("Gal")(L\/K)$）に対し、
  $
    op("Tr")_(L\/K)(x) := sum_(sigma in G) sigma(x), quad N_(L\/K)(x) := product_(sigma in G) sigma(x)
  $
  はどちらも $K$ に値をとり、次を満たす。
  1. $op("Tr")(a + b) = op("Tr")(a) + op("Tr")(b)$、$op("Tr")(k a) = k op("Tr")(a)$（$k in K$）。
  2. $N(a b) = N(a) N(b)$、$N(k) = k^([L:K])$（$k in K$）。
  3. （*正規底定理*）ある元 $alpha in L$ が存在し、共役全体 ${sigma(alpha) mid(bar) sigma in G}$ が $L\/K$ の基底をなす。
]

#proof4(
  id: "v2-c04-s05-prop-trace-norm",
  title: "命題 4.5.1（トレース・ノルム）",
  intuition: [
    $tau in G$ を施しても $G$ の元の並びが入れ替わるだけなので、和も積も完全に不変＝固定体 $K$ に落ちる。加法性と乗法性は $sigma$ が環準同型だから項ごと・因子ごとに分解するだけで従う。
  ],
  standard: [
    任意の $tau in G$ に対し $tau(sum_(sigma) sigma(x)) = sum_(sigma) (tau sigma)(x) = sum_(sigma') sigma'(x)$ より $op("Tr")(x) in L^G = K$。積も同様。
    1. $
        op("Tr")(a + b) = sum sigma(a + b) = sum (sigma(a) + sigma(b)) = op("Tr")(a) + op("Tr")(b).
      $
    2. $N(a b) = product sigma(a b) = product sigma(a) sigma(b) = N(a) N(b)$。
  ],
  detailed: [
    Lean 4 では `rsum_add` / `rprod_mul` のリスト帰納法を用いて `prop_trace_add_norm_mul` を完全証明している。また、正規底定理はデデキントの指標の独立性と加群構造（第2章）を使って導かれる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s05-prop-trace-norm",
)

#example-box(
  id: "v2-c04-s05-ex-trace-norm",
  num: "4.5.1'",
  title: "ℂ/ℝ と ℚ(√d)/ℚ のトレース・ノルム",
)[
  - *$CC\/RR$*：$op("Tr")(a + b i) = 2 a$（実部の 2 倍）、$N(a + b i) = a^2 + b^2$（絶対値の 2 乗）。
  - *$QQ(sqrt(d))\/QQ$*：$op("Tr")(a + b sqrt(d)) = 2 a$、$N(a + b sqrt(d)) = a^2 - d b^2$。
]

== 4.5.2 ヒルベルトの定理 90

#thm-box(
  id: "v2-c04-s05-thm-hilbert90",
  num: "4.5.2",
  title: "ヒルベルトの定理 90",
)[
  $L\/K$ をガロア群 $G = chevron.l sigma chevron.r tilde.equiv C_n$ の巡回ガロア拡大とする。
  1. （*乗法版*）$alpha in L^times$ について、
  $
    N_(L\/K)(alpha) = 1 <==> exists beta in L^times, quad alpha = beta / sigma(beta).
  $
  2. （*加法版*）$alpha in L$ について、
  $
    op("Tr")_(L\/K)(alpha) = 0 <==> exists beta in L, quad alpha = beta - sigma(beta).
  $
]

#proof4(
  id: "v2-c04-s05-thm-hilbert90",
  title: "定理 4.5.2（ヒルベルトの定理 90）",
  intuition: [
    ($<==$) は $sigma(beta)$ が全部約分・相殺して消えるから自明。($==>$) はポアンカレ級数
    $
      beta = gamma + alpha sigma(gamma) + alpha sigma(alpha) sigma^2(gamma) + dots.c + alpha sigma(alpha) dots.c sigma^(n-2)(alpha) sigma^(n-1)(gamma)
    $
    を作る。すると $alpha sigma(beta)$ はちょうど 1 項ずつズレて、最後の項だけ $N(alpha) sigma^n(gamma) = 1 dot gamma = gamma$ に戻って $beta$ と完全一致する！
  ],
  standard: [
    ($<==$) $N(beta\/sigma(beta)) = N(beta)\/N(sigma(beta)) = N(beta)\/N(beta) = 1$。

    ($==>$) 指標の独立性（デデキントの補題）より、ポアンカレ級数 $beta = sum_(i=0)^(n-1) c_i sigma^i(gamma)$（$c_0 = 1$, $c_(i+1) = c_i sigma^i(alpha)$）が $0$ にならない $gamma in L$ が存在する。$sigma$ を施して $alpha$ を掛けると $c_n = N(alpha) = 1$ と $sigma^n = op("id")$ より
    $
      alpha sigma(beta) = sum_(i=0)^(n-2) c_(i+1) sigma^(i+1)(gamma) + N(alpha) sigma^n(gamma) = beta.
    $
    よって $alpha = beta\/sigma(beta)$。加法版も $op("Tr")(gamma) = 1$ なる $gamma$ で同様に示せる。
  ],
  detailed: [
    Lean 4 では次数 2 の完全検証 `thm_hilbert90_deg2`（$beta = gamma + alpha sigma(gamma)$）および次数 3 の完全検証 `thm_hilbert90_deg3`（$beta = gamma + alpha sigma(gamma) + alpha sigma(alpha) sigma^2(gamma)$）を形式証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s05-thm-hilbert90",
)

#example-box(
  id: "v2-c04-s05-ex-h90-pythagoras",
  num: "4.5.2'",
  title: "ヒルベルトの定理 90 でピタゴラス数を導く！",
)[
  $L = QQ(i)$, $K = QQ$, $sigma =$ 複素共役とする。有理数解 $x^2 + y^2 = 1$ は $alpha = x + y i$ に対する $N(alpha) = x^2 + y^2 = 1$ そのもの！
  定理 4.5.2 を $gamma = 1$（または $t in QQ$）に適用すると $beta = u + v i in QQ(i)^times$ が存在して
  $
    x + y i = (u + v i)/(u - v i) = (u^2 - v^2)/(u^2 + v^2) + (2 u v)/(u^2 + v^2) i.
  $
  これはまさに*原始ピタゴラス数のパラメーター表示*である！
]

#diagram-box(
  id: "v2-c04-s05-fig-h90",
  num: "4.5.1",
  title: "ヒルベルトの定理 90 の項ズレ（テレスコーピング）",
  file: "v2-c04-s05-fig-h90.svg",
  caption: [$beta$ に $sigma$ を施して $alpha$ を掛けると各項が 1 つ右へスライドし、末尾の $N(alpha) sigma^n(gamma)$ が先頭の $gamma$ へ戻る。],
)

== 発展コラム

#column-box(
  id: "v2-c04-s05-col-galois",
  kind: "galois",
  title: "群コホモロジー H¹(G, Lˣ) = 1（第3巻へ）",
)[
  ヒルベルトの定理 90 は、第3巻 6.8–6.9 節の*ガロアコホモロジー*の言葉ではたった 1 行、*$H^1(op("Gal")(L\/K), L^times) = {1}$* と書かれる。これは一般の有限次ガロア拡大（非巡回でも！）に対して成り立つ不朽の定理である。
]

#column-box(
  id: "v2-c04-s05-col-category",
  kind: "category",
  title: "クンマー理論・アルティン–シュライアー理論への鍵",
)[
  次の 4.6 節では、巡回拡大 $L\/K$（次数 $n$）で $mu_n subset.eq K$ のときに $N(zeta) = zeta^n = 1$ へ定理 4.5.2（乗法版）を、標数 $p$ の $C_p$ 拡大では $op("Tr")(1) = p = 0$ へ定理 4.5.2（加法版）を適用して、すべての巡回拡大を完全に分類する！
]

== 演習問題

#exercise-box(
  id: "v2-c04-s05-exer-pyth",
  num: "4.5.1",
  title: "円周上の有理点のパラメーター表示",
  problem: [
    $alpha = 3\/5 + (4\/5) i in QQ(i)$（$N(alpha) = 1$）に対し、ヒルベルトの定理 90 の構成 $beta = 1 + alpha$ を計算し、$alpha = beta\/overline(beta)$ を確かめよ。
  ],
  hint: [
    $beta = (1 + 3\/5) + (4\/5) i = (8 + 4 i)\/5$ を計算し、比 $beta\/overline(beta)$ を約分する。
  ],
  solution: [
    $beta = (4\/5)(2 + i)$。よって $beta\/overline(beta) = (2 + i)\/(2 - i) = (2 + i)^2\/5 = (3 + 4 i)\/5 = alpha$。見事にピタゴラスの組 $(3, 4, 5)$ を生む $(u, v) = (2, 1)$ が復元される！
  ],
)

#exercise-box(
  id: "v2-c04-s05-exer-tr-norm-const",
  num: "4.5.2",
  title: "基礎体の元に対するトレースとノルム",
  problem: [
    $n$ 次ガロア拡大 $L\/K$ と $k in K$ に対し、$op("Tr")_(L\/K)(k) = n k$ および $N_(L\/K)(k) = k^n$ を示せ。
  ],
  hint: [
    すべての $sigma in op("Gal")(L\/K)$ で $sigma(k) = k$ であり、$|G| = n$。
  ],
  solution: [
    $op("Tr")(k) = sum_(sigma in G) k = |G| k = n k$、$N(k) = product_(sigma in G) k = k^(|G|) = k^n$。
  ],
)

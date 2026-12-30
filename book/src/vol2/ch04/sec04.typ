#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch04_Sec04_Constructibility.lean"

#section-header(
  kicker: "第2巻 第4章 ガロア理論",
  title: "4.4 定規とコンパスによる作図問題",
  summary: "古代ギリシャ以来 2000 年以上未解決だった「立方体倍積問題」「角の三等分問題」が、体の拡大次数の塔の公式ただ 1 行であっけなく解決します。さらに正 n 角形の作図可能条件（ガウス–ヴァンツェル）も展望します。",
  badges: (
    "Lean 4 Verified",
    "作図可能性",
    "三大作図問題の解決",
  ),
)

== 4.4.1 作図可能な数の次数は 2 の冪

#thm-box(
  id: "v2-c04-s04-thm-constructible-deg",
  num: "4.4.1",
  title: "作図可能な数の拡大次数は 2 の冪",
)[
  複素数 $alpha in CC$ が有理点 $0, 1$ から出発して定規とコンパスのみを有限回使って作図できるならば、$alpha$ は $QQ$ 上代数的であり、その次数 $[QQ(alpha) : QQ]$ は必ず $2^m$（$m >= 0$）の形である。
]

#proof4(
  id: "v2-c04-s04-thm-constructible-deg",
  title: "定理 4.4.1（作図可能な数の次数）",
  intuition: [
    定規で引けるのは「1 次方程式」、コンパスで引けるのは「2 次方程式」。だから 2 つの図形の交点は常に高々 2 次拡大でしか新しい数を生まない！　有限回繰り返せば塔の公式で全体次数は $2^m$ になり、その部分体の次数は $2^m$ の約数＝やはり 2 の冪になる。
  ],
  standard: [
    作図の 1 ステップ（直線×直線、直線×円、円×円）で新たに得られる交点の座標は、それまでの座標の加減乗除と高々 1 回の平方根で書けるため、体拡大の次数は $1$ または $2$。塔の公式（定理 3.1.3）による帰納法から、最終体の拡大次数 $N = [L : QQ]$ は $2^k$ の形。$alpha in L$ なので $[QQ(alpha) : QQ] divides 2^k$ であり、$2^k$ の正の約数はすべて $2^m$ の形である。
  ],
  detailed: [
    Lean 4 では帰納的述語 `IsPow2` に対して、塔の 1 ステップ保存 `thm_tower_step_pow2` と「$2$ 冪の約数は $2$ 冪」`thm_divisor_of_pow2_is_pow2` を完全に形式証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s04-thm-constructible-deg",
)

#example-box(
  id: "v2-c04-s04-ex-constructible-pentagon",
  num: "4.4.1'",
  title: "作図可能な正五角形と正十七角形",
)[
  - *正五角形*：$[QQ(zeta_5) : QQ] = phi(5) = 4 = 2^2$、したがって $cos(2 pi \/ 5)$ の次数は $2$（演習 4.3.1 の $(sqrt(5) - 1)\/4$）であり作図可能！
  - *正十七角形（ガウス 1796）*：$17$ はフェルマー素数 $2^(2^2) + 1$ なので $phi(17) = 16 = 2^4$。ガロア群 $C_(16)$ が長さ 4 の 2 次部分群鎖を持つため、平方根 4 回で作図可能！
]

== 4.4.2 立方体倍積問題・角の三等分問題の不可能性

#cor-box(
  id: "v2-c04-s04-cor-impossible-constructions",
  num: "4.4.2",
  title: "立方体倍積・角の三等分は作図不能",
)[
  次の 2 つの作図は定規とコンパスのみでは不可能である。
  1. *立方体倍積問題*：体積 $2$ の立方体の一辺 $root(3, 2)$ の作図。
  2. *角の三等分問題*：$60^circle$ の 3 等分角 $20^circle$（すなわち $cos 20^circle$）の作図。
]

#proof4(
  id: "v2-c04-s04-cor-impossible-constructions",
  title: "系 4.4.2（三大作図問題の不可能性）",
  intuition: [
    $root(3, 2)$ も $2 cos 20^circle$ も $QQ$ 上既約な 3 次方程式の根なので、拡大次数は $3$。ところが $3$ は $2$ の冪を割り切らない！
  ],
  standard: [
    1. $root(3, 2)$ の最小多項式は $x^3 - 2$（アイゼンシュタイン判定法で既約）ゆえ $[QQ(root(3, 2)) : QQ] = 3$。
    2. 3 倍角の公式 $cos 3 theta = 4 cos^3 theta - 3 cos theta$ に $theta = 20^circle$ を代入し $alpha = 2 cos 20^circle$ とおくと、$alpha^3 - 3 alpha - 1 = 0$。$plus.minus 1$ が根でないため $QQ$ 上既約ゆえ $[QQ(alpha) : QQ] = 3$。

    どちらも $3$ が $2$ 冪でないことから定理 4.4.1 に矛盾し、作図不能である。
  ],
  detailed: [
    Lean 4 証明 `cor_three_not_pow2` と `cor_deg3_not_constructible` により、「$3$ はいかなる $2$ の冪も割らない」ことが完全に検証されている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s04-cor-impossible-constructions",
)

#example-box(
  id: "v2-c04-s04-ex-nonagon",
  num: "4.4.2'",
  title: "正七角形・正九角形も作図不能",
)[
  - *正七角形*：$phi(7) = 6$ ゆえ $[QQ(cos(2 pi\/7)) : QQ] = 3$（2 冪でない）ので作図不能。
  - *正九角形*：$phi(9) = 6$ ゆえ $40^circle$ の作図が不能（これは $120^circle$ の三等分不能性とも同値）。
]

#diagram-box(
  id: "v2-c04-s04-fig-constructible",
  num: "4.4.1",
  title: "作図可能な数の 2 次拡大塔と次数 3 の不可能性",
  file: "v2-c04-s04-fig-constructible.svg",
  caption: [作図の 1 手ごとに拡大次数が 2 倍ずつ増えるため $[QQ(alpha):QQ] = 2^m$。一方 $root(3, 2)$ と $cos 20^circle$ は次数 $3$ のため塔に入れない。],
)

== 発展コラム

#column-box(
  id: "v2-c04-s04-col-galois",
  kind: "galois",
  title: "ガウス–ヴァンツェルの定理（正 n 角形）",
)[
  正 $n$ 角形が作図可能であることの必要十分条件は、$n = 2^a p_1 p_2 dots.c p_r$（$p_i$ は相異なる*フェルマー素数* $F_k = 2^(2^k) + 1$）と書けることである。既知のフェルマー素数は $3, 5, 17, 257, 65537$ の 5 個だけ！
]

#column-box(
  id: "v2-c04-s04-col-category",
  kind: "category",
  title: "円積問題と超越数（リンデマン 1882）",
)[
  三大作図問題の残り 1 つ「円積問題」（面積 $pi$ の正方形＝$sqrt(pi)$ の作図）は、$pi$ が代数的数ですらない（*超越数*である）ことから定理 4.4.1 により作図不能である。
]

== 演習問題

#exercise-box(
  id: "v2-c04-s04-exer-cos20",
  num: "4.4.1",
  title: "60° の三等分不能性の確認",
  problem: [
    $alpha = 2 cos 20^circle$ が $x^3 - 3 x - 1 = 0$ を満たし、$QQ$ 上既約であることを示せ。
  ],
  hint: [
    $cos 60^circle = 1\/2$ と 3 倍角公式 $cos 3 theta = 4 cos^3 theta - 3 cos theta$ を使う。
  ],
  solution: [
    $1\/2 = 4 (alpha\/2)^3 - 3 (alpha\/2) = (alpha^3 - 3 alpha)\/2$ より $alpha^3 - 3 alpha - 1 = 0$。有理根候補 $plus.minus 1$ に対し $f(1) = -3 eq.not 0$, $f(-1) = 1 eq.not 0$ より既約。
  ],
)

#exercise-box(
  id: "v2-c04-s04-exer-fermat-n",
  num: "4.4.2",
  title: "正 n 角形の作図可否（n ≤ 12）",
  problem: [
    $n = 3, 4, 5, 6, 7, 8, 9, 10, 11, 12$ のそれぞれについて、$phi(n)$ が 2 の冪かどうか調べ、正 $n$ 角形の作図可否を判定せよ。
  ],
  hint: [
    $phi(n)$ の値を一覧にして 2 の冪（1, 2, 4, 8, ...）を選ぶ。
  ],
  solution: [
    - 作図可能：$n = 3 (phi=2), 4 (2), 5 (4), 6 (2), 8 (4), 10 (4), 12 (4)$。
    - 作図不能：$n = 7 (phi=6), 9 (6), 11 (10)$。
  ],
)

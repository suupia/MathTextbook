#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec02_SymmetricConj.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.2 対称群の共役類と巡回置換",
  summary: "互いに素な置換の可換性を示し、共役が互換・3 巡回置換の「中身を写し替える」という美しい変換公式を証明して、Sₙ の共役類を巡回型で分類します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (2/2)", "第4章 4.2"),
)

前節で一般の群の共役作用を定義した。対称群 $S_n$ では共役が驚くほど簡単な幾何的意味――*ラベルの付け替え*――を持つ。

== 4.2.1 互いに素な置換の可換性

置換 $sigma in op("Perm")(X)$ の*台（サポート）*を
$ op("supp")(sigma) = { x in X mid(bar) sigma(x) eq.not x } $
と定める。2 つの置換 $sigma, tau$ が $op("supp")(sigma) inter op("supp")(tau) = diameter$ を満たすとき、*互いに素*であるという。

#thm-box(
  id: "v1-c04-s02-prop-disjoint-comm",
  num: "4.2.1",
  title: "互いに素な置換の可換性",
)[
  集合 $X$ 上の置換 $sigma, tau in op("Perm")(X)$ が互いに素（$op("supp")(sigma) inter op("supp")(tau) = diameter$）ならば、両者は可換である：
  $ sigma tau = tau sigma. $
]

#proof4(
  id: "v1-c04-s02-prop-disjoint-comm",
  title: "命題 4.2.1（互いに素な置換は可換）",
  intuition: [
    $sigma$ と $tau$ は別々の「部屋」の住人しか動かさない。したがってどちらの順に入れ替えても結果は同じになる。
  ],
  standard: [
    任意の $x in X$ に対して $sigma(tau(x)) = tau(sigma(x))$ を示せばよい。
    - $sigma(x) = x$ かつ $tau(x) = x$ のとき：両辺とも $x$。
    - $sigma(x) = x$ かつ $tau(x) eq.not x$ のとき：$tau$ の単射性より $tau(tau(x)) eq.not tau(x)$ だから $tau(x) in op("supp")(tau)$。互いに素であることから $tau(x) in.not op("supp")(sigma)$ すなわち $sigma(tau(x)) = tau(x) = tau(sigma(x))$。
    - $sigma(x) eq.not x$ のとき：同様に $sigma(x) in op("supp")(sigma)$ なので $tau(x) = x$ かつ $tau(sigma(x)) = sigma(x) = sigma(tau(x))$。
  ],
  detailed: [
    Lean 4 では `Classical.em (σ.val x = x)` と `Classical.em (τ.val x = x)` で場合分けし、`σ.property.1`（単射性）から $x in op("supp")(sigma) ==> sigma(x) in op("supp")(sigma)$ を示して閉じる。有限集合に限らず無限集合 $X$ 上でも成り立つ。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s02-prop-disjoint-comm",
)

#example-box(
  id: "v1-c04-s02-ex-disjoint",
  num: "4.2.1'",
  title: "S₅ での可換な巡回置換と非可換な例",
)[
  $(1 thin 2)$ と $(3 thin 4 thin 5)$ は台 ${1, 2}$ と ${3, 4, 5}$ が互いに素なので $(1 thin 2)(3 thin 4 thin 5) = (3 thin 4 thin 5)(1 thin 2)$。一方 $(1 thin 2)$ と $(2 thin 3)$ は $2$ を共有し、
  $
    (1 thin 2)(2 thin 3) = (1 thin 2 thin 3) eq.not (1 thin 3 thin 2) = (2 thin 3)(1 thin 2).
  $
]

== 4.2.2 共役による互換・巡回置換の変換公式

#thm-box(
  id: "v1-c04-s02-thm-conj-swap-cycle",
  num: "4.2.2",
  title: "互換・3 巡回置換の共役公式",
)[
  任意の置換 $sigma in op("Perm")(X)$ に対して、次が成り立つ。
  1. 互換 $(a thin b)$ に対し、$sigma (a thin b) sigma^(-1) = (sigma(a) thin sigma(b))$。
  2. 相異なる $a, b, c in X$ の 3 巡回置換 $(a thin b thin c)$ に対し、
    $
      sigma (a thin b thin c) sigma^(-1) = (sigma(a) thin sigma(b) thin sigma(c)).
    $
  一般に、長さ $l$ の巡回置換 $(a_1 thin a_2 thin dots.c thin a_l)$ の共役は $(sigma(a_1) thin sigma(a_2) thin dots.c thin sigma(a_l))$ であり、$S_n$ の 2 つの元が共役であることと、*互いに素な巡回置換の積に分解したときの巡回型（各長さの個数）が一致すること*は同値である。
]

#proof4(
  id: "v1-c04-s02-thm-conj-swap-cycle",
  title: "定理 4.2.2（共役による巡回置換の変換）",
  intuition: [
    $sigma$ で「元の名前 $a_i$ を $sigma(a_i)$ にリネーム」したいなら、先に $sigma^(-1)$ で旧名に戻し、巡回置換を適用してから、最後に $sigma$ で新名へ直せばよい。
  ],
  standard: [
    (1) 任意の $x in X$ で両辺の値を比較する。
    - $x = sigma(a)$ のとき：左辺 $= sigma((a thin b)(a)) = sigma(b) =$ 右辺。
    - $x = sigma(b)$ のとき：左辺 $= sigma((a thin b)(b)) = sigma(a) =$ 右辺。
    - $x in.not {sigma(a), sigma(b)}$ のとき：$sigma^(-1)(x) in.not {a, b}$ なので $(a thin b)$ は固定し、左辺 $= sigma(sigma^(-1)(x)) = x =$ 右辺。

    (2) $x = sigma(a), sigma(b), sigma(c)$ およびそれ以外で全く同様に $sigma(a) mapsto sigma(b) mapsto sigma(c) mapsto sigma(a)$ と他を固定することが確かめられる。一般の $l$ 巡回置換も帰納的（あるいは各 $x = sigma(a_i)$ での評価）に全く同じ。
  ],
  detailed: [
    Lean 4 では `thm_conj_swap` と `thm_conj_cycle3` として、`inv_gmul` と `gmul_inv` から得た `hinv_l` / `hinv_r` を使い、`x = σ a`, `x = σ b`, `x = σ c`, それ以外の分岐で厳密に `Perm.ext` を閉じている。`a = b` の退化ケースも互換については自動で処理されている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s02-thm-conj-swap-cycle",
)

#example-box(
  id: "v1-c04-s02-ex-s4-conj",
  num: "4.2.2'",
  title: "S₄ の全 5 共役類と類等式",
)[
  $n = 4$ の分割は $1+1+1+1, 2+1+1, 2+2, 3+1, 4$ の 5 通りであるから、定理 4.2.2 より $S_4$（位数 $24$）の共役類は次の 5 種類。
  - $e$：1 個
  - 互換 $(1 thin 2)$ 型：$binom(4, 2) = 6$ 個
  - 2 つの互いに素な互換 $(1 thin 2)(3 thin 4)$ 型：$3$ 個
  - 3 巡回置換 $(1 thin 2 thin 3)$ 型：$4 times 2 = 8$ 個
  - 4 巡回置換 $(1 thin 2 thin 3 thin 4)$ 型：$3! = 6$ 個

  合計は $1 + 6 + 3 + 8 + 6 = 24$。このうち偶置換は $1 + 3 + 8 = 12 = |A_4|$ 個で、$A_4$ の中では 3 巡回置換の 8 個がさらに $4 + 4$ に分裂する。
]

#diagram-box(
  id: "v1-c04-s02-fig-cycle-conj",
  num: "4.2.1",
  title: "巡回置換の共役公式と S₄ の共役類",
  file: "v1-c04-s02-fig-cycle-conj.svg",
  caption: [置換の共役は巡回表示のラベル貼り替えになるため、Sₙ の共役類は n の分割（ヤング図形）と 1 対 1 に対応する。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s02-col-galois",
  kind: "galois",
  title: "共役類と交代群 A₅ の単純性への布石",
)[
  定理 4.2.2 により、正規部分群 $N ⊴ S_n$ は必ずいくつかの共役類の和集合（しかも $e$ を含む）でなければならず、したがって $|N|$ は共役類のサイズの和として書けなければならない。この「共役類の和で位数を作る」議論が、4.9 節の *$A_5$ の単純性*（そして 5 次方程式の解の公式の不在！）の決定打となる。
]

#column-box(
  id: "v1-c04-s02-col-category",
  kind: "category",
  title: "内部自己同型と自然分割",
)[
  対称群 $S_n$ の共役類の個数が整数 $n$ の分割数 $p(n)$ に一致する事実は、表現論における「$S_n$ の既約表現の個数 $= p(n)$」の土台であり、ヤング図形を通じた組合せ論と圏論的表現論を結ぶ入口である。
]

== 演習問題

#exercise-box(
  id: "v1-c04-s02-exer-compute-conj",
  num: "4.2.1",
  title: "共役の高速計算",
  problem: [
    $sigma = (1 thin 3 thin 2)(4 thin 5) in S_5$, $tau = (1 thin 2 thin 4) in S_5$ のとき、定理 4.2.2 を用いて $sigma tau sigma^(-1)$ を求めよ。
  ],
  hint: [
    $sigma(1), sigma(2), sigma(4)$ をそれぞれ計算する。
  ],
  solution: [
    $sigma(1) = 3, sigma(2) = 1, sigma(4) = 5$ であるから、定理 4.2.2 より $sigma (1 thin 2 thin 4) sigma^(-1) = (3 thin 1 thin 5) = (1 thin 5 thin 3)$。
  ],
)

#exercise-box(
  id: "v1-c04-s02-exer-s5-conj",
  num: "4.2.2",
  title: "S₅ の共役類のサイズ",
  problem: [
    $S_5$（位数 $120$）の共役類を巡回型で列挙し、各類の要素数の和が $120$ になることを確かめよ。
  ],
  hint: [
    $5$ の分割は 7 通りある。
  ],
  solution: [
    - $(1,1,1,1,1)$：$1$
    - $(2,1,1,1)$：$binom(5, 2) = 10$
    - $(2,2,1)$：$frac(1, 2) binom(5, 2) binom(3, 2) = 15$
    - $(3,1,1)$：$binom(5, 3) times 2 = 20$
    - $(3,2)$：$binom(5, 3) times 2 times 1 = 20$
    - $(4,1)$：$binom(5, 4) times 3! = 30$
    - $(5)$：$4! = 24$

    和は $1 + 10 + 15 + 20 + 20 + 30 + 24 = 120$。
  ],
)

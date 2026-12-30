#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec01_GroupDef.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.1 群の定義",
  summary: "集合の上の 2 項演算に「結合律・単位元・逆元」の 3 公理を課して定義される「群」。単位元と逆元の一意性、簡約律、積の逆元の法則、そして左公理のみからの群の構成を 4 層証明で学びます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.1"),
)

第 1 章 1.1 のコラムで見たように、集合 $X$ の全単射全体 $S(X)$ は「合成で閉じている・結合律・恒等写像・逆写像」という 4 つの性質を満たしていた。この抽象的な構造だけを抜き出したものが*群（group）*である。

== 2.1.1 群の公理と具体例

#def-box(
  id: "v1-c02-s01-def-group",
  num: "2.1.1",
  title: "群・アーベル群（可換群）",
)[
  集合 $G$ とその上の 2 項演算 $G times G -> G, (a, b) |-> a b$ の組 $(G, dot)$ が次の 3 公理を満たすとき、$G$ を*群*（group）という。
  1. *結合律*：$forall a, b, c in G, (a b) c = a (b c)$。
  2. *単位元の存在*：$exists e in G, forall a in G, e a = a = a e$。
  3. *逆元の存在*：$forall a in G, exists b in G, b a = e = a b$（この $b$ を $a^(-1)$ と記す）。

  さらに $forall a, b in G, a b = b a$ を満たすとき、$G$ を*アーベル群*（abelian group）または*可換群*という。有限集合である群を*有限群*といい、その元の個数 $|G|$ を群の*位数*（order）という。
]

#example-box(
  id: "v1-c02-s01-ex-groups",
  num: "2.1.2",
  title: "群の代表的な例",
)[
  - *加法群*：$(ZZ, +)$, $(QQ, +)$, $(RR, +)$, $(CC, +)$, $(ZZ \/ n ZZ, +)$（すべてアーベル群）。
  - *乗法群*：$(QQ^(times), dot)$, $(RR^(times), dot)$, $(CC^(times), dot)$。
  - *一般線形群*：$op("GL")_n (RR) = { A in M_n (RR) mid(|) det A eq.not 0 }$（$n >= 2$ では非可換）。
  - *対称群*：$S_n = S({1, 2, dots, n})$（$n >= 3$ では非可換、位数 $n!$）。
  - *自明な群*：${e}$（位数 1）。
]

== 2.1.2 基本性質：一意性・簡約律・逆元の法則

#prop-box(
  id: "v1-c02-s01-prop-unit-inv-unique",
  num: "2.1.3",
  title: "単位元・逆元の一意性と簡約律",
)[
  群 $G$ において次が成り立つ。
  1. *単位元の一意性*：すべての $a in G$ に対し $e' a = a$ を満たす $e' in G$ は $e' = e$ である。
  2. *逆元の一意性*：$a b = e$ を満たす $b in G$ は $b = a^(-1)$ である。
  3. *簡約律*：$a b = a c ==> b = c$（左簡約律）および $b a = c a ==> b = c$（右簡約律）。
]

#proof4(
  id: "v1-c02-s01-prop-unit-inv-unique",
  title: "命題 2.1.3（一意性と簡約律）",
  intuition: [
    $e' = e' e = e$。逆元は $b = (a^(-1) a) b = a^(-1) (a b) = a^(-1)$。簡約律は両辺に $a^(-1)$ を掛けるだけである。
  ],
  standard: [
    (1) $e' = e' e = e$。
    (2) $b = e b = (a^(-1) a) b = a^(-1) (a b) = a^(-1) e = a^(-1)$。
    (3) $a b = a c$ の両辺に左から $a^(-1)$ を掛けると $b = (a^(-1) a) b = a^(-1)(a b) = a^(-1)(a c) = (a^(-1) a) c = c$。右簡約律も右から $a^(-1)$ を掛けて同様に示す。
  ],
  detailed: [
    1. `prop_one_unique`：`gmul_one e'` で $e' = e' e$ と書き換え、仮定 $h e : e' e = e$ を適用する。
    2. `prop_inv_unique`：`one_gmul`, `inv_gmul`, `gmul_assoc`, 仮定 `h`, `gmul_one` を順に `calc` で連結する。
    3. `prop_mul_left_cancel` / `prop_mul_right_cancel`：それぞれ左／右から `a⁻¹` を掛け、結合律・逆元公理・単位元公理を適用する。すべて構成的であり排中律は使わない。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s01-prop-unit-inv-unique",
  lean-note: [
    以降のすべての章で、簡約律と逆元の一意性が最も頻繁に呼び出される基本補題になる。
  ],
)

#prop-box(
  id: "v1-c02-s01-prop-inv-rules",
  num: "2.1.4",
  title: "逆元の計算規則（靴下の法則）",
)[
  群 $G$ の任意の元 $a, b in G$ に対して、次が成り立つ。
  1. $(a^(-1))^(-1) = a$
  2. $(a b)^(-1) = b^(-1) a^(-1)$（順序が反転する）
  3. $e^(-1) = e$
]

#proof4(
  id: "v1-c02-s01-prop-inv-rules",
  title: "命題 2.1.4（逆元の計算規則）",
  intuition: [
    「靴下を履いてから靴を履く」操作を元に戻すには、「まず靴を脱いでから靴下を脱ぐ」必要がある。それぞれ掛けて $e$ になることを確かめ、逆元の一意性を使えば一瞬である。
  ],
  standard: [
    (1) $a^(-1) a = e$ と逆元の一意性より $(a^(-1))^(-1) = a$。
    (2) $(a b)(b^(-1) a^(-1)) = a (b b^(-1)) a^(-1) = a e a^(-1) = a a^(-1) = e$。よって逆元の一意性より $(a b)^(-1) = b^(-1) a^(-1)$。
    (3) $e e = e$ と逆元の一意性より $e^(-1) = e$。
  ],
  detailed: [
    1. `prop_inv_inv`：`prop_inv_unique (inv_gmul a)` の対称形。
    2. `prop_inv_mul_rev`：`prop_inv_unique` に帰着させ、`gmul_assoc`, `gmul_inv`, `one_gmul` を順に適用する。非可換群では一般に $(a b)^(-1) eq.not a^(-1) b^(-1)$ である点に注意。
    3. `prop_inv_one`：`prop_inv_unique (gmul_one e)` の対称形。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s01-prop-inv-rules",
)

#example-box(
  id: "v1-c02-s01-ex-inv-rules",
  num: "2.1.4'",
  title: "非可換群での逆元規則（S₃ と GL₂(ℝ)）",
)[
  対称群 $S_3$ において $a = (1 2)$, $b = (1 2 3)$ とすると（合成は右から左）：
  - $a b = (1 2)(1 2 3) = (2 3)$ なので $(a b)^(-1) = (2 3)$。
  - $b^(-1) a^(-1) = (1 3 2)(1 2) = (2 3)$ となり $(a b)^(-1) = b^(-1) a^(-1)$ が一致する。
  - 一方 $a^(-1) b^(-1) = (1 2)(1 3 2) = (1 3) eq.not (2 3)$ であり、非可換群では順序が反転する。

  同様に $op("GL")_2 (RR)$ でも $(A B)^(-1) = B^(-1) A^(-1)$ が成り立ち、一般には $A^(-1) B^(-1)$ と一致しない。
]

== 2.1.3 最小公理：左公理だけで群になる

#prop-box(
  id: "v1-c02-s01-prop-left-axioms",
  num: "2.1.5",
  title: "左公理からの群の公理の導出",
)[
  集合 $G$ 上の結合的な 2 項演算と元 $e in G$、および各元 $a$ に対する元 $a^(-1) in G$ が、
  $ forall a in G, e a = a quad "かつ" quad forall a in G, a^(-1) a = e $
  （左単位元と左逆元）のみを満たすならば、右逆元律 $a a^(-1) = e$ と右単位元律 $a e = a$ も自動的に成り立つ。
]

#proof4(
  id: "v1-c02-s01-prop-left-axioms",
  title: "命題 2.1.5（左公理からの群）",
  intuition: [
    まず左逆元が右逆元でもあることを、$(a^(-1))^(-1) a^(-1) = e$ を左から差し込んで示す。すると $a e = a (a^(-1) a) = (a a^(-1)) a = e a = a$ と右単位元も従う。
  ],
  standard: [
    任意の $a in G$ に対し、左逆元律を $a^(-1)$ にも適用すると $(a^(-1))^(-1) a^(-1) = e$。よって
    $
      a a^(-1) & = e (a a^(-1))
                 = ((a^(-1))^(-1) a^(-1))(a a^(-1)) \
               & = (a^(-1))^(-1) ((a^(-1) a) a^(-1))
                 = (a^(-1))^(-1) (e a^(-1))
                 = (a^(-1))^(-1) a^(-1) = e.
    $
    次に、これを用いて
    $ a e = a (a^(-1) a) = (a a^(-1)) a = e a = a $
    を得る。
  ],
  detailed: [
    1. 仮定は `hassoc`, `hone_mul`, `hinv_mul` の 3 つのみ（右側の等式を一切仮定しない）。
    2. `hmul_inv` の `calc` では `hinv_mul (inv a)` で左に `inv (inv a) * inv a` を出現させ、結合律で中央の `inv a * a` をまとめて `one` に潰し、`hone_mul` と `hinv_mul (inv a)` で `one` を得る。
    3. `hmul_one` は `a = a * one` の `one` を `inv a * a` に展開し、結合律と `hmul_inv` と `hone_mul` で `a` に戻す。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s01-prop-left-axioms",
  lean-note: [
    ただし「左単位元と右逆元」という*左右が食い違う*公理の組からは群は従わない（演習 2.1.2）。
  ],
)

#diagram-box(
  id: "v1-c02-s01-fig-s3-cayley",
  num: "2.1.1",
  title: "正三角形の対称群 S₃ とケイリーグラフ",
  file: "v1-c02-s01-fig-s3-cayley.svg",
  caption: [回転 σ と鏡映 τ による正三角形の対称性と、その乗積構造を表す S₃ ≅ D₃ のケイリーグラフ。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s01-col-galois",
  kind: "galois",
  title: "対称性そのものを数学的対象にする",
)[
  ガロアの革新は、「方程式の解の数値を計算する」のをいったん脇に置き、「*解の置換のうち、すべての有理係数関係式を保つものたちの群*」を調べた点にある。群の公理は、まさに「対称操作の合成・何もしない操作・元に戻す操作」という 3 つの性質を最小限の形で結晶化したものである。
]

#column-box(
  id: "v1-c02-s01-col-category",
  kind: "category",
  title: "対象が 1 つだけの圏としての群",
)[
  圏論の視点では、群 $G$ は「*対象がただ 1 つしかなく、すべての射が同型射であるような圏*」と完全に同一視できる。対象の自己射の集合が $G$、射の合成が群の演算、恒等射が単位元 $e$、逆射が逆元 $a^(-1)$ である。結合律と単位元律はそのまま圏の公理になる。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s01-exer-square-one",
  num: "2.1.1",
  title: "すべての元が a² = e を満たす群はアーベル群",
  problem: [
    群 $G$ のすべての元 $a in G$ が $a^2 = e$ を満たすならば、$G$ はアーベル群であることを示せ。
  ],
  hint: [
    $a^2 = e$ は $a = a^(-1)$ を意味する。これを $(a b)^(-1) = b^(-1) a^(-1)$ に適用せよ。
  ],
  solution: [
    任意の $x in G$ について $x x = e$ なので逆元の一意性より $x^(-1) = x$。よって任意の $a, b in G$ に対し、
    $ a b = (a b)^(-1) = b^(-1) a^(-1) = b a. $
    したがって $G$ はアーベル群である。
  ],
)

#exercise-box(
  id: "v1-c02-s01-exer-mixed-axioms",
  num: "2.1.2",
  title: "左単位元と右逆元では群にならない例",
  problem: [
    集合 $G = {a, b}$（$a eq.not b$）上に $x * y := y$（常に右の元を返す演算）を定める。この演算が結合的であり、左単位元と右逆元を持つが、群ではないことを確かめよ。
  ],
  hint: [
    $e = a$ とし、すべての元の右逆元を $a$ にしてみよ。
  ],
  solution: [
    - 結合律：$(x * y) * z = z = x * (y * z)$。
    - 左単位元：$e = a$ とすると $a * y = y$。
    - 右逆元：任意の $x$ に対し $x * a = a = e$。
    しかし $a * b = b eq.not a = b * a$ であり、右単位元も左逆元も存在しないため群ではない。
  ],
)

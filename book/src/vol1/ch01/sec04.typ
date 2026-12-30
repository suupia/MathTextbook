#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch01_Sec04_Cardinality.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第1章 集合論",
  title: "1.4 集合の濃度",
  summary: "無限集合の「大きさ」を全単射と単射によって比較する濃度の理論。ベルンシュタインの定理（Knaster–Tarski の不動点証明）、カントールの対角線論法、および ℕ × ℕ の可算性を 4 層証明で完結させます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (4/4)", "第1章 完結"),
)

有限集合の要素の個数は「数えること」で比較できるが、無限集合では「$NN$ の中に偶数という真部分集合があり、しかも $NN$ と同じ大きさに見える」といった現象が起きる。カントールは、*全単射が存在するかどうか*で集合の大きさを比較することにより、無限の中にも厳密な大小の階層（可算無限 $aleph_0$、連続体濃度 $frak(c) = 2^(aleph_0)$、さらに無限に続くべき集合の塔）があることを明らかにした。

== 1.4.1 集合の濃度と対等性

#def-box(
  id: "v1-c01-s04-def-cardinality",
  num: "1.4.1",
  title: "対等関係・濃度の大小・可算集合",
)[
  集合 $X, Y$ について次のように定義する。
  - *対等（濃度が等しい）*：$X tilde.equiv Y$（または $|X| = |Y|$）とは、全単射 $f : X -> Y$ が存在すること。
  - *濃度の大小*：$|X| <= |Y|$ とは、単射 $f : X -> Y$ が存在すること。$|X| < |Y|$ とは、$|X| <= |Y|$ かつ $|X| eq.not |Y|$ であること。
  - *可算集合（countable）*：$|X| <= |NN|$ を満たす集合（とくに $|X| = |NN|$ のとき*可算無限*という）。可算でない集合を*非可算*（uncountable）という。
]

#prop-box(
  id: "v1-c01-s04-prop-card-equiv-preorder",
  num: "1.4.2",
  title: "対等関係の同値性と濃度の前順序性",
)[
  任意の集合 $X, Y, Z$ に対して、次が成り立つ。
  1. 対等関係 $tilde.equiv$ は反射律・対称律・推移律を満たす（すなわち同値関係のように振る舞う）。
  2. 濃度の大小関係 $<=$ は反射律・推移律を満たす（前順序である）。
]

#proof4(
  id: "v1-c01-s04-prop-card-equiv-preorder",
  title: "命題 1.4.2（対等性と濃度の大小の基本性質）",
  intuition: [
    「同じ大きさ」であることは、恒等写像・逆写像・合成写像がすべて全単射になることから従い、「以下である」ことも恒等写像と合成が単射を保つことから従う。
  ],
  standard: [
    (1) 反射律は恒等写像 $op("id")_X$、対称律は全単射 $f : X -> Y$ の逆写像 $f^(-1) : Y -> X$（定理 1.1.15）、推移律は 2 つの全単射の合成 $g compose f$（定理 1.1.14 (3)）から直ちに従う。

    (2) 反射律は $op("id")_X$ の単射性、推移律は 2 つの単射の合成の単射性（定理 1.1.14 (1)）から従う。
  ],
  detailed: [
    1. `prop_equipotent_refl`：`id` が単射かつ全射であることを直接示す。
    2. `prop_equipotent_symm`：`f` の全単射性から定理 1.1.15（`thm_bijective_iff_exists_inverse`）で両側逆写像 `g` を取り出し、左右の逆律を入れ替えて再び定理 1.1.15 を適用して `g` の全単射性を得る。
    3. `prop_equipotent_trans`：定理 1.1.14 (3)（`thm_bijective_comp`）をそのまま適用する。
    4. `prop_cardLe_refl` と `prop_cardLe_trans`：`id` と `thm_injective_comp` をそのまま適用する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s04-prop-card-equiv-preorder",
  lean-note: [
    「$X tilde.equiv Y$」を通常の集合上の同値関係として書けないのは、集合全体が集合ではない（ラッセルのパラドックス）ためである。Lean 4 では宇宙多相 `Type u`, `Type v`, `Type w` のあいだの `Prop` として定式化できる。
  ],
)

#example-box(
  id: "v1-c01-s04-ex-hilbert-hotel",
  num: "1.4.3",
  title: "ヒルベルトのホテル（無限集合の特徴）",
)[
  $NN = {0, 1, 2, dots}$ と偶数の集合 $2 NN = {0, 2, 4, dots}$ は、$2 NN subset NN$ でありながら、写像 $n |-> 2n$ が全単射を与えるため $|2 NN| = |NN|$ である。有限集合では決して起きないこの現象こそが無限集合の本質である。
]

== 1.4.2 ベルンシュタインの定理

濃度の大小関係 $|X| <= |Y|$ が「反対称律」（$|X| <= |Y|$ かつ $|Y| <= |X| ==> |X| = |Y|$）を満たすかどうかは非自明である。2 つの単射 $f : X -> Y$ と $g : Y -> X$ をうまく切り貼りして 1 つの全単射 $h : X -> Y$ を作るのが、次の大定理である。

#thm-box(
  id: "v1-c01-s04-thm-cantor-bernstein",
  num: "1.4.4",
  title: "ベルンシュタインの定理（Cantor–Schröder–Bernstein）",
)[
  任意の集合 $X, Y$ に対して、$|X| <= |Y|$ かつ $|Y| <= |X|$ ならば $|X| = |Y|$ である。すなわち、単射 $f : X -> Y$ と単射 $g : Y -> X$ が存在すれば、全単射 $h : X -> Y$ が存在する。
]

#proof4(
  id: "v1-c01-s04-thm-cantor-bernstein",
  title: "定理 1.4.4（ベルンシュタインの定理）",
  intuition: [
    $X$ をうまく $A$ と $X without A$ に分け、「$A$ 上では $f$ を使い、$X without A$ 上では $g^(-1)$ を使う」だけで全単射にしたい。それが成り立つ条件は「$X without A = g(Y without f(A))$」、すなわち $A = X without g(Y without f(A))$ である。右辺の写像 $F(S) = X without g(Y without f(S))$ は包含関係に関して単調なので、Knaster–Tarski の定理により必ず不動点 $A = F(A)$ が存在する！
  ],
  standard: [
    $X$ のべき集合上の作用素 $F : cal(P)(X) -> cal(P)(X)$ を
    $ F(S) := X without g(Y without f(S)) $
    で定める。$S subset.eq T$ なら $f(S) subset.eq f(T)$、よって $Y without f(T) subset.eq Y without f(S)$、したがって $g(Y without f(T)) subset.eq g(Y without f(S))$、補集合をとって $F(S) subset.eq F(T)$ となる（$F$ は単調）。

    ここで $A := union.big { S subset.eq X mid(|) S subset.eq F(S) }$ とおく。任意の $S subset.eq F(S)$ に対し $S subset.eq A$ より $S subset.eq F(S) subset.eq F(A)$ なので、合併をとって $A subset.eq F(A)$。単調性をもう一度適用して $F(A) subset.eq F(F(A))$ が得られるため、$F(A)$ 自身も合併の対象に含まれ $F(A) subset.eq A$。ゆえに *$A = F(A)$* である。

    よって $X without A = g(Y without f(A))$ であり、$g$ は単射なので $x in X without A$ に対し $g(y) = x$ なる $y in Y without f(A)$ がただ 1 つ存在する（これを $g^(-1)(x)$ と書く）。そこで $h : X -> Y$ を
    $ h(x) := cases(f(x) & (x in A), g^(-1)(x) & (x in.not A)) $
    と定めると：
    - $A$ 上で $f$ は $A -> f(A)$ の全単射、
    - $X without A$ 上で $g^(-1)$ は $X without A -> Y without f(A)$ の全単射、
    - しかも $f(A)$ と $Y without f(A)$ は $Y$ の分割になっている。
    したがって $h : X -> Y$ は全単射である。
  ],
  detailed: [
    1. *単調性 `hmono`*：`S ⊆ T` かつ `x ∈ F S` を仮定し、`x ∉ F T` すなわち `∃ y, (∀ a ∈ T, f a ≠ y) ∧ g y = x` から矛盾を導く。`a ∈ S` なら `a ∈ T` なので条件を満たし、`x ∈ F S` に矛盾する。
    2. *不動点 `A = F A`*：`A x := ∃ S, S ⊆ F S ∧ S x` と定義する。
      - `A ⊆ F A`：`x ∈ S ⊆ F S` なら `S ⊆ A` と単調性から `x ∈ F A`。
      - `F A ⊆ A`：`A ⊆ F A` に単調性を適用すると `F A ⊆ F (F A)` なので、証人として `S := F A` を選べばよい。
    3. *写像 `h` の定義*：`Classical.propDecidable (A x)` による分岐で、`A x` なら `f x`、`¬ A x` なら `hFA_sub_A` の対偶から得た `y ∈ Y \ f(A)`（`g y = x`）を `Classical.choose` で返す。
    4. *単射性*：`x₁, x₂` がともに `A` 内なら `f` の単射性、ともに `A` 外なら `x₁ = g (h x₁) = g (h x₂) = x₂`、片方のみ `A` 内なら `f(A)` と `Y \ f(A)` の交わりが空であることに矛盾する。
    5. *全射性*：任意の `y ∈ Y` に対し `y ∈ f(A)` か否かで場合分けする。前者なら `f(a) = y` なる `a ∈ A` がそのまま原像。後者なら `g(y) ∈ g(Y \ f(A)) = X \ A` なので `¬ A (g y)` が成り立ち、`g (h (g y)) = g y` から `g` の単射性で `h (g y) = y` を得る。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s04-thm-cantor-bernstein",
  lean-note: [
    「無限のピンポン鎖を追いかけて偶数番目・奇数番目に分ける」古典的証明と比べて、Knaster–Tarski の不動点による証明は場合分けが極めて少なく、形式証明と抜群に相性がよい。
  ],
)

#example-box(
  id: "v1-c01-s04-ex-bernstein",
  num: "1.4.4'",
  title: "ベルンシュタインの定理の具体例：(0, 1) ≃ [0, 1]",
)[
  開区間 $(0, 1)$ と閉区間 $[0, 1]$ の間に直接全単射の式を書き下すのは少し面倒だが、包含写像 $f : (0, 1) -> [0, 1], f(x) = x$ と縮小写像 $g : [0, 1] -> (0, 1), g(x) = (x + 1)\/4$ はどちらも明らかに単射である。したがってベルンシュタインの定理より、全単射を具体的に構成せずとも $|(0, 1)| = |[0, 1]|$ が直ちに従う（演習 1.4.3 参照）。
]

== 1.4.3 カントールの定理と可算性・非可算性

#thm-box(
  id: "v1-c01-s04-thm-cantor",
  num: "1.4.5",
  title: "カントールの定理",
)[
  任意の集合 $X$ に対して、そのべき集合 $cal(P)(X)$ への全射 $f : X -> cal(P)(X)$ は存在しない。また単射 $x |-> {x}$ が存在するため、常に
  $ |X| < |cal(P)(X)| $
  が成り立つ。
]

#proof4(
  id: "v1-c01-s04-thm-cantor",
  title: "定理 1.4.5（カントールの定理）",
  intuition: [
    もしすべての部分集合を $X$ の各元に 1 つずつ番号づけできたなら、「自分の番号を含まない番号たち」というひねくれた部分集合 $D$ を考えるだけで、どの番号にも当てはまらない矛盾が生じる（対角線論法）。
  ],
  standard: [
    全射 $f : X -> cal(P)(X)$ が存在すると仮定し、部分集合
    $ D := { x in X mid(|) x in.not f(x) } in cal(P)(X) $
    を定義する。全射性より $f(d) = D$ なる $d in X$ が存在する。すると
    $
      d in D & <==> d in f(d) \
             & <==> d in.not f(d) \
             & <==> d in.not D
    $
    となり矛盾する。よって全射は存在せず、とくに全単射も存在しない。

    一方、写像 $x |-> {x}$ は単射（${x_1} = {x_2} ==> x_1 = x_2$）なので $|X| <= |cal(P)(X)|$ であり、以上より $|X| < |cal(P)(X)|$ である。
  ],
  detailed: [
    1. `hsurj : Surjective f` を仮定し、`D : Set X := fun x => ¬ f x x` を定義する。
    2. `hsurj D` から `d : X` と `hd : f d = D` を得る。
    3. `hd` で書き換えることにより命題の同値 `hiff : f d d ↔ ¬ f d d` が得られる。
    4. `hiff.mp` と `hiff.mpr` を組み合わせれば排中律を一切使わずに `False`（矛盾）を導ける！
    5. 単射 `x ↦ (fun y => y = x)` の単射性は `h : (fun y => y = x₁) = (fun y => y = x₂)` に `congrFun h x₁` を適用して `(x₁ = x₁) = (x₁ = x₂)` を得、`rfl` を `Eq.mp` で移せば `x₁ = x₂` が得られる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s04-thm-cantor",
  lean-note: [
    カントールの定理は排中律すら使わない、たった 6 行の完全な構成的証明である！
  ],
)

#example-box(
  id: "v1-c01-s04-ex-cantor",
  num: "1.4.5'",
  title: "カントールの定理の具体例：有限集合と ℕ",
)[
  - *有限集合*：$X = {1, 2, 3}$ のとき $|X| = 3 < 8 = 2^3 = |cal(P)(X)|$。たとえば $f(1) = {1, 2}, f(2) = {1}, f(3) = {1, 2, 3}$ に対する対角線集合は $D = { x in X mid(|) x in.not f(x) } = {2}$ であり、確かにどの $f(i)$ にも一致しない。
  - *自然数集合*：$X = NN$ に適用すると $|NN| < |cal(P)(NN)| = |RR|$ となり、実数全体の集合 $RR$ が非可算であることが直ちに従う。
]

#lean-note-box(
  id: "v1-c01-s04-lean-universe",
  title: "Lean 4 の宇宙階層とラッセルのパラドックス回避",
)[
  ZFC では「すべての集合からなる集合」を許すとカントールの定理と矛盾する（ラッセルのパラドックス）。Lean 4 では型に階層（宇宙）`Type 0 : Type 1 : Type 2 : ...` を設けており、本節の `Set X := X → Prop` は `X : Type u` に対して*同じ宇宙 `Type u`*に棲む。それにもかかわらず `thm_cantor_no_surjection` が示す通り `X` から `Set X` への全射は存在しない。これは Lean 4 の宇宙整合性と「述語の全体は元の型より真に大きい」という数学的事実の見事な一致である。
]

#prop-box(
  id: "v1-c01-s04-prop-nat-prod-countable",
  num: "1.4.6",
  title: "直積 ℕ × ℕ は可算無限である",
)[
  自然数の直積集合 $NN times NN$ は $NN$ と対等である（すなわち $|NN times NN| = |NN| = aleph_0$）。
]

#proof4(
  id: "v1-c01-s04-prop-nat-prod-countable",
  title: "命題 1.4.6（ℕ × ℕ の可算性）",
  intuition: [
    格子点 $(x, y) in NN times NN$ を、和 $s = x + y$ が一定な斜めの対角線ごとに順番に数えていけば、すべての格子点を重複も漏れもなく 1 列に並べられる（カントールの対関数）。
  ],
  standard: [
    三角数を $T(k) := 0 + 1 + dots + k = k(k+1)\/2$ とし、写像 $p : NN times NN -> NN$ を
    $ p(x, y) := T(x + y) + y $
    で定める。和 $s = x + y$ のとき $0 <= y <= s$ なので、$T(s) <= p(x, y) <= T(s) + s < T(s + 1)$ が成り立つ。

    よって異なる対角線 $s_1 < s_2$ 上の点どうしは $p(x_1, y_1) < T(s_1 + 1) <= T(s_2) <= p(x_2, y_2)$ となって値が重ならない。同じ対角線上（$x_1 + y_1 = x_2 + y_2$）なら $p(x_1, y_1) = p(x_2, y_2)$ から $y_1 = y_2$、さらに $x_1 = x_2$ が定まり、$p$ は単射。

    また $n = 0$ は $p(0, 0) = 0$、$p(x, y) = k$ のときは $x > 0$ なら $p(x - 1, y + 1) = k + 1$、$x = 0$ なら $p(y + 1, 0) = T(y + 1) = T(y) + (y + 1) = k + 1$ となるため、帰納法により $p$ は全射。したがって $p$ は全単射である。
  ],
  detailed: [
    1. `tri 0 = 0`, `tri (k + 1) = tri k + (k + 1)` を再帰定義し、単調性 `tri_mono` と `tri_lt_next : tri k + k < tri (k + 1)` を示す。
    2. *単射性*：`(x₁, y₁)` と `(x₂, y₂)` が `cantorPair (x₁, y₁) = cantorPair (x₂, y₂)` を満たすとする。`Nat.lt_trichotomy (x₁ + y₁) (x₂ + y₂)` で 3 通りに分け、大小が異なる 2 ケースはいずれも `tri_lt_next` と `tri_mono` による狭義不等号で矛盾させる。よって `x₁ + y₁ = x₂ + y₂` が従い、`Nat.add_left_cancel` で `y₁ = y₂`、`Nat.add_right_cancel` で `x₁ = x₂` を得る。
    3. *全射性*：`n` に関する数学的帰納法で示す。`n = 0` の証人は `(0, 0)`。帰納段階 `n = k + 1` では `cantorPair (x, y) = k` なる `(x, y)` をとり、`x = 0` なら `(y + 1, 0)`、`x = x' + 1` なら `(x', y + 1)` を証人にとれば `omega` で等式が即座に閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s04-prop-nat-prod-countable",
  lean-note: [
    ベルンシュタインの定理を使わず、カントールの対関数を直接全単射として構成しているため、計算可能で選択公理も排中律も一切不要な完全構成的証明である！
  ],
)

#remark-box(
  id: "v1-c01-s04-rem-rat-and-real",
  num: "1.4.7",
  title: "有理数は可算、実数は非可算",
)[
  命題 1.4.6 とベルンシュタインの定理（定理 1.4.4）を組み合わせると、有理数全体の集合 $QQ$ が可算無限（$|QQ| = |NN| = aleph_0$）であることが直ちに従う（既約分数表示 $QQ arrow.hook ZZ times NN tilde.equiv NN$ と $NN arrow.hook QQ$）。一方、カントールの定理（定理 1.4.5）および 2 進展開により実数全体の集合 $RR$ は $|RR| = |cal(P)(NN)| = 2^(aleph_0) > aleph_0$ を満たし、*非可算*である。
]

#diagram-box(
  id: "v1-c01-s04-fig-cantor-diag",
  num: "1.4.1",
  title: "ℕ×ℕ の対角線列挙とカントールの対角線論法",
  file: "v1-c01-s04-fig-cantor-diag.svg",
  caption: [左：対角線沿いのジグザグ走査で ℕ×ℕ を 1 列に並べられる。右：べき集合のどの列挙に対しても、対角成分を反転した部分集合 D は必ずリストから漏れる。],
)

== 発展コラム

#column-box(
  id: "v1-c01-s04-col-galois",
  kind: "galois",
  title: "代数的数の可算性と超越数の存在",
)[
  整数係数多項式全体 $ZZ[x]$ は次数ごとに $ZZ^(n+1)$ と対応し、命題 1.4.6 の繰り返しで可算無限になる。各非零多項式は有限個の根しか持たないため、*代数的数全体* $overline(QQ) subset CC$ も可算無限である。ところが $|RR| > aleph_0$ なので、差集合 $RR without overline(QQ)$（*超越数*全体の集合）は非可算無限に存在する！ガロア理論で $QQ$ 上の有限次拡大体を調べることは、この可算な世界 $overline(QQ)$ の豊かな対称性を解き明かす旅でもある。
]

#column-box(
  id: "v1-c01-s04-col-category",
  kind: "category",
  title: "ローヴェアの不動点定理としてのカントールの定理",
)[
  カントールの定理の証明をよく見ると、「$d in f(d) <==> not (d in f(d))$」という否定写像 $not : {0, 1} -> {0, 1}$ が*不動点を持たない*という事実しか使っていない！圏論における*ローヴェアの不動点定理*（Lawvere's Fixed-Point Theorem）は、直積を持つ圏で点全射 $X -> Y^X$ が存在すれば任意の自己射 $t : Y -> Y$ が不動点を持つことを主張する。その対偶として、カントールの定理・ラッセルのパラドックス・ゲーデルの不完全性定理・停止問題の決定不能性がすべて*たった 1 つの統一原理*から導かれる。
]

== 演習問題

#exercise-box(
  id: "v1-c01-s04-exer-pow-tower",
  num: "1.4.1",
  title: "無限に続く濃度の塔",
  problem: [
    「最大濃度の集合（あらゆる集合以上の濃度を持つ集合）は存在しない」ことを、カントールの定理を用いて証明せよ。
  ],
  hint: [
    仮に最大濃度の集合 $U$ が存在したら、べき集合 $cal(P)(U)$ と $U$ の濃度を比較してみよ。
  ],
  solution: [
    仮に任意の集合 $X$ に対して $|X| <= |U|$ を満たす集合 $U$ が存在するとする。とくに $X = cal(P)(U)$ をとると $|cal(P)(U)| <= |U|$ である。一方、カントールの定理より $|U| < |cal(P)(U)|$ であるから、$|U| <= |cal(P)(U)|$ かつ $|cal(P)(U)| <= |U|$ よりベルンシュタインの定理で $|U| = |cal(P)(U)|$ となり矛盾する。
  ],
)

#exercise-box(
  id: "v1-c01-s04-exer-countable-rat",
  num: "1.4.2",
  title: "有理数集合 ℚ の可算性",
  problem: [
    $|ZZ| = |NN|$ および $|NN times NN| = |NN|$（命題 1.4.6）を認めて、$|QQ| = |NN|$ であることをベルンシュタインの定理から示せ。
  ],
  hint: [
    包含写像 $NN arrow.hook QQ$ と、既約分数表示 $q = a\/b$（$a in ZZ, b in NN_(>= 1)$）による単射 $QQ arrow.hook ZZ times NN$ を作れ。
  ],
  solution: [
    まず包含写像 $n |-> n$ は単射なので $|NN| <= |QQ|$。次に各 $q in QQ$ に対し、一意な既約分数表示 $q = a\/b$（$a in ZZ$, $b in NN_(>= 1)$, $gcd(|a|, b) = 1$）を対応させる写像 $q |-> (a, b)$ は $QQ -> ZZ times NN$ への単射である。さらに $|ZZ| = |NN|$ と命題 1.4.6 より $|ZZ times NN| = |NN times NN| = |NN|$ となるため $|QQ| <= |NN|$。ベルンシュタインの定理（定理 1.4.4）より $|QQ| = |NN|$。
  ],
)

#exercise-box(
  id: "v1-c01-s04-exer-interval-bernstein",
  num: "1.4.3",
  title: "開区間 (0, 1) と閉区間 [0, 1] の対等性",
  problem: [
    ベルンシュタインの定理を用いて、開区間 $(0, 1)$ と閉区間 $[0, 1]$ が対等であることを示せ。
  ],
  hint: [
    包含写像 $(0, 1) arrow.hook [0, 1]$ は自明な単射。逆向きには $x |-> (x + 1)\/4$ のような一次関数で $[0, 1]$ を $(0, 1)$ の中に押し込めばよい。
  ],
  solution: [
    $f : (0, 1) -> [0, 1]$ を包含写像 $f(x) = x$ とすれば単射である。また $g : [0, 1] -> (0, 1)$ を $g(x) = (x + 1)\/4$ と定めると、$0 <= x <= 1 ==> 1\/4 <= g(x) <= 1\/2$ より値は確かに $(0, 1)$ に入り、単調増加なので単射である。よって $|(0, 1)| <= |[0, 1]|$ かつ $|[0, 1]| <= |(0, 1)|$ であり、ベルンシュタインの定理より $|(0, 1)| = |[0, 1]|$。
  ],
)

#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch01_Sec01_SetsLogic.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第1章 集合論",
  title: "1.1 集合と論理の復習",
  summary: "代数学・ガロア理論のすべての議論の土台となる論理・量化子・集合演算・写像・単射/全射/全単射と逆写像を、厳密かつ直観的に整理します。本節のすべての定理・命題には、4 層証明（発想 → 標準 → 徹底詳細 → Lean 4 形式証明）が付随します。",
  badges: (
    "Typst 0.15 Native MathML",
    "Lean 4 Verified (8/8)",
    "全 11 ブロック規格",
  ),
)

本節の目的は、これから群・環・体・ガロア理論を学ぶための「共通言語」を確実に揃えることである。とくに重要なのは、単なる記号の暗記ではなく、*$forall$（すべての）と $exists$（存在する）の順序*、*逆像 $f^(-1)(B)$ が演算を保つという事実*、そして*全単射と両側逆写像の同値性*の 3 点である。これらは第 2 章で群を定義した瞬間、対称群や準同型定理としてそのまま花開く。

== 1.1.1 論理と命題

#def-box(
  id: "v1-c01-s01-def-logic",
  num: "1.1.1",
  title: "命題・論理結合子・量化子",
)[
  真（true）か偽（false）のいずれか一方が客観的に定まる主張を*命題*（proposition）という。命題 $P, Q$ に対して、基本的な論理結合子を次のように定義する。

  - *否定* $not P$：「$P$ でない」
  - *連言（かつ）* $P and Q$：「$P$ かつ $Q$」
  - *選言（または）* $P or Q$：「$P$ または $Q$（両方真であることも許す包含的選言）」
  - *含意（ならば）* $P ==> Q$：「$P$ が偽、または $Q$ が真」と同値な主張（$P$ が偽のとき $P ==> Q$ は*常に真*とする）
  - *同値* $P <==> Q$：$(P ==> Q) and (Q ==> P)$

  変数 $x$ を含む条件（述語）$P(x)$ と、議論の領域となる集合 $X$ に対して、次の 2 つの量化子を用いる。

  - *全称命題* $forall x in X, P(x)$：「すべての $x in X$ に対して $P(x)$ が成り立つ」
  - *存在命題* $exists x in X, P(x)$：「$P(x)$ を満たす $x in X$ が少なくとも 1 つ存在する」
]

#remark-box(
  id: "v1-c01-s01-rem-quantifier-order",
  num: "1.1.2",
  title: "量化子の順序と空集合上の全称命題",
)[
  $forall$ と $exists$ の順序は入れ替えてはいけない。たとえば $X = ZZ$ として $P(x, y)$ を「$y > x$」とすると、

  - $forall x in ZZ, exists y in ZZ, y > x$ は*真*（$y = x + 1$ を選べばよい）が、
  - $exists y in ZZ, forall x in ZZ, y > x$ は*偽*（最大の整数は存在しない）。

  また、領域 $X = emptyset$ が空であるとき、$forall x in emptyset, P(x)$ は「反例 $x in emptyset$ が存在しない」ため常に*真*（vacuously true）であり、$exists x in emptyset, P(x)$ は常に*偽*である。
]

#prop-box(
  id: "v1-c01-s01-prop-contraposition",
  num: "1.1.3",
  title: "対偶の同値性",
)[
  任意の命題 $P, Q$ に対して、元の命題とその対偶は論理的に同値である。
  $ (P ==> Q) <==> (not Q ==> not P) $
]

#proof4(
  id: "v1-c01-s01-prop-contraposition",
  title: "命題 1.1.3（対偶の同値性）",
  intuition: [
    「$P$ が成り立てば必ず $Q$ が成り立つ」ことと、「$Q$ が成り立たないなら $P$ が成り立つはずがない」ことは、どちらも「$P$ が真かつ $Q$ が偽」という唯一のNGケースを排除しているだけである。
  ],
  standard: [
    ($==>$) $P ==> Q$ と $not Q$ を仮定する。もし $P$ が成り立てば $P ==> Q$ より $Q$ が得られ、$not Q$ に矛盾する。よって $not P$ である。

    ($<==$) $not Q ==> not P$ と $P$ を仮定する。背理法により $not Q$ を仮定すると、$not Q ==> not P$ より $not P$ が得られ、$P$ に矛盾する。したがって $Q$ が成り立つ。
  ],
  detailed: [
    1. *左から右（$==>$）*：$h_(P Q) : P ==> Q$ を仮定する。$not Q ==> not P$ を示すため $h_(not Q) : not Q$ を仮定し、さらに $not P$（すなわち $P ==> bot$）を示すため $h_P : P$ を仮定する。$h_(P Q)$ を $h_P$ に適用すると $Q$ が得られ、これと $h_(not Q)$ から矛盾 $bot$ を得る。この向きは直観主義論理でも成り立ち、排中律を使わない。
    2. *右から左（$<==$）*：$h_(not Q not P) : not Q ==> not P$ を仮定する。$P ==> Q$ を示すため $h_P : P$ を仮定する。目標は $Q$ である。ここで*背理法（排中律と同値）*を用いる：$not Q$ を仮定すると $h_(not Q not P)$ より $not P$ が得られ、$h_P$ と合わせて矛盾 $bot$ が導かれる。したがって $not (not Q)$ となり、二重否定除去（古典論理）により $Q$ を結論する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-prop-contraposition",
  lean-note: [
    右から左の向きでは `Classical.byContradiction`（古典論理）が明示的に使われている点に注目。左から右の向きは構成的（直観主義的）に証明できる。
  ],
)

#prop-box(
  id: "v1-c01-s01-prop-demorgan-logic",
  num: "1.1.4",
  title: "量化子の否定（論理のド・モルガンの法則）",
)[
  任意の集合 $X$ と $X$ 上の述語 $P(x)$ に対して、次が成り立つ。
  1. $not (forall x in X, P(x)) <==> (exists x in X, not P(x))$
  2. $not (exists x in X, P(x)) <==> (forall x in X, not P(x))$
]

#proof4(
  id: "v1-c01-s01-prop-demorgan-logic",
  title: "命題 1.1.4（量化子の否定）",
  intuition: [
    「全員が条件を満たす」を崩すには反例が 1 人いれば十分であり、「条件を満たす人がいる」を否定するには全員が条件を満たさないことを言えばよい。
  ],
  standard: [
    (1) ($<==$) $not P(x)$ なる $x in X$ が存在すれば、$forall x in X, P(x)$ と両立しない。($==>$) もし $not P(x)$ なる $x$ が存在しなければ、すべての $x in X$ に対して $not not P(x)$、すなわち $P(x)$ が成り立ち、仮定に矛盾する。

    (2) ($==>$) $x in X$ を任意にとる。もし $P(x)$ なら $exists x in X, P(x)$ が成り立ち矛盾する。よって $not P(x)$。($<==$) すべての $x$ で $not P(x)$ ならば、$P(x)$ を満たす $x$ は存在し得ない。
  ],
  detailed: [
    1. *(1) 左から右*：$h : not (forall x, P(x))$ を仮定する。目標 $exists x, not P(x)$ を背理法で示すため、$h_("ne") : not (exists x, not P(x))$ を仮定する。$h$ に矛盾させるため $forall x, P(x)$ を示す。任意の $x$ をとり、再び背理法で $h_("np") : not P(x)$ を仮定すると、対 $(x, h_("np"))$ が $exists x, not P(x)$ の証拠となり $h_("ne")$ に矛盾する。こうして $forall x, P(x)$ が得られ、$h$ と矛盾する。ここで `Classical.byContradiction` を 2 回用いている。
    2. *(1) 右から左*：証人 $x$ と $h_("np") : not P(x)$ が与えられ、さらに $h_("all") : forall x, P(x)$ を仮定する。$h_("all")$ に $x$ を代入した $P(x)$ と $h_("np")$ から矛盾が出る。
    3. *(2) 両方向*：左から右は $h : not (exists x, P(x))$ のもとで任意の $x$ と $P(x)$ から証人を作って矛盾させる。右から左は $h_("all") : forall x, not P(x)$ を証人 $x$ に適用し $P(x)$ と矛盾させる。*(2) は両方向とも排中律を使わず構成的に成り立つ。*
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-prop-demorgan-logic",
  lean-note: [
    `(2)` は古典論理を一切使わず構成的に証明でき、`(1)` の左から右の向きのみ `Classical.byContradiction` を要する。
  ],
)

== 1.1.2 集合の基本概念と演算

#def-box(
  id: "v1-c01-s01-def-set-ops",
  num: "1.1.5",
  title: "部分集合・外延性・集合演算",
)[
  集合 $X$ の部分集合 $A, B, C subset.eq X$ に対して、基本的な関係と演算を次のように定める。なお本教科書では、*$A subset.eq B$ は等号 $A = B$ を許し、$A subset B$ は等号 $A = B$ を含まない真部分集合（$A subset.eq B$ かつ $A eq.not B$）*を表すものとする。

  - *包含関係*：$A subset.eq B <==> forall x in X, (x in A ==> x in B)$
  - *真部分集合*：$A subset B <==> (A subset.eq B and A eq.not B)$
  - *集合の相等（外延性）*：$A = B <==> (A subset.eq B and B subset.eq A)$、すなわち $forall x in X, (x in A <==> x in B)$
  - *和集合*：$A union B = { x in X mid(|) x in A or x in B }$
  - *共通部分*：$A inter B = { x in X mid(|) x in A and x in B }$
  - *補集合*：$A^c = { x in X mid(|) x in.not A }$
  - *差集合*：$A without B = { x in X mid(|) x in A and x in.not B } = A inter B^c$

  また 2 つの集合 $X, Y$ の*直積集合*を $X times Y = { (x, y) mid(|) x in X, y in Y }$ と定める。
]

#lean-note-box(
  id: "v1-c01-s01-lean-zfc-vs-type",
  title: "Lean 4 の型理論と ZFC 集合論・Mathlib での実装の違い",
)[
  通常の数学（ZFC 集合論）では「すべてが集合」であり、$x in A$ は集合同士の 2 項関係である。一方 *Lean 4（依存型理論）*では、まず型 `X : Type u` が存在し、その部分集合を「`X` 上の述語」すなわち
  #raw("def Set (X : Type u) : Type u := X → Prop", lang: "lean", block: true)
  として定義する（これは Mathlib と同じ設計である）。この見方では：

  - $x in A$ は単に命題 `A x` を意味し、$A subset.eq B$ は `∀ x, A x → B x` となる。
  - $A union B$、$A inter B$、$A^c$ はそのまま論理演算 `∨`、`∧`、`¬` に対応する。
  - 集合の相等（外延性）は関数外延性 `funext` と命題外延性 `propext` の組み合わせから直ちに定理 `Set.ext` として導かれる。
  - *注意*：Lean 4 では「異なる型 `X` と `Y` の元のあいだで $x in A$ を問う」ことは型エラーになる。本リポジトリの Lean プロジェクトでは、高速ビルドと透明性を優先し、Mathlib を使わずにこの最小限の `Set` を自前定義している。
]

#prop-box(
  id: "v1-c01-s01-prop-distributive",
  num: "1.1.6",
  title: "集合演算の分配律",
)[
  集合 $X$ の任意の部分集合 $A, B, C subset.eq X$ に対して、次が成り立つ。
  1. $A inter (B union C) = (A inter B) union (A inter C)$
  2. $A union (B inter C) = (A union B) inter (A union C)$
]

#proof4(
  id: "v1-c01-s01-prop-distributive",
  title: "命題 1.1.6（集合演算の分配律）",
  intuition: [
    「かつ（$and$）」と「または（$or$）」は互いに分配する。集合の外延性によって任意の元 $x$ に関する所属条件を比べれば、そのまま論理の分配律に落ちる。
  ],
  standard: [
    (1) 任意の $x in X$ に対して、
    $
      x in A inter (B union C) & <==> x in A and (x in B or x in C) \
                               & <==> (x in A and x in B) or (x in A and x in C) \
                               & <==> x in (A inter B) union (A inter C).
    $
    (2) 同様にして、
    $
      x in A union (B inter C) & <==> x in A or (x in B and x in C) \
                               & <==> (x in A or x in B) and (x in A or x in C) \
                               & <==> x in (A union B) inter (A union C).
    $
  ],
  detailed: [
    集合の等式を示すため外延性 `Set.ext` を適用し、任意の $x in X$ を固定する。

    1. *(1) 左から右*：$x in A$ かつ（$x in B$ または $x in C$）を仮定する。選言について場合分けを行う。$x in B$ なら $x in A inter B$ より右辺に属する。$x in C$ なら $x in A inter C$ より右辺に属する。
    2. *(1) 右から左*：$x in A inter B$ なら $x in A$ かつ $x in B subset.eq B union C$。$x in A inter C$ なら $x in A$ かつ $x in C subset.eq B union C$。いずれの場合も左辺に属する。
    3. *(2) 左から右*：$x in A$ なら $x in A union B$ かつ $x in A union C$。$x in B inter C$ なら $x in B subset.eq A union B$ かつ $x in C subset.eq A union C$。
    4. *(2) 右から左*：$(x in A or x in B)$ かつ $(x in A or x in C)$ を 4 通りの組み合わせで場合分けする。少なくとも一方で $x in A$ が成り立つ 3 ケースでは $x in A subset.eq A union (B inter C)$ であり、残る 1 ケース $(x in B and x in C)$ でも $x in B inter C subset.eq A union (B inter C)$ となる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-prop-distributive",
  lean-note: [
    両式とも排中律を一切使わず、`rcases` による直感的な場合分けだけで構成的に証明できる。
  ],
)

#thm-box(
  id: "v1-c01-s01-thm-demorgan-set",
  num: "1.1.7",
  title: "集合のド・モルガンの法則",
)[
  集合 $X$ の任意の部分集合 $A, B subset.eq X$ に対して、次が成り立つ。
  1. $(A union B)^c = A^c inter B^c$
  2. $(A inter B)^c = A^c union B^c$
]

#proof4(
  id: "v1-c01-s01-thm-demorgan-set",
  title: "定理 1.1.7（集合のド・モルガンの法則）",
  intuition: [
    「$A$ と $B$ のどちらにも入っていない」とは「$A$ に入っておらず、かつ $B$ にも入っていない」こと。一方「両方同時には入っていない」とは「$A$ に入っていないか、$B$ に入っていないかの少なくとも一方」である。
  ],
  standard: [
    (1) 任意の $x in X$ に対して、
    $
      x in (A union B)^c & <==> not (x in A or x in B) \
                         & <==> (x in.not A and x in.not B) \
                         & <==> x in A^c inter B^c.
    $
    (2) 同様にして、
    $
      x in (A inter B)^c & <==> not (x in A and x in B) \
                         & <==> (x in.not A or x in.not B) \
                         & <==> x in A^c union B^c.
    $
  ],
  detailed: [
    外延性 `Set.ext` により、任意の $x in X$ を固定する。

    1. *(1) 左から右*：$h : not (A(x) or B(x))$ を仮定する。もし $A(x)$ なら $A(x) or B(x)$ が従い $h$ に矛盾するため $not A(x)$。同様に $B(x)$ からも $h$ に矛盾するため $not B(x)$。よって $x in A^c inter B^c$。
    2. *(1) 右から左*：$not A(x)$ と $not B(x)$ を仮定し、さらに $A(x) or B(x)$ を仮定して場合分けする。どちらの場合も即座に矛盾する。
    3. *(2) 左から右*：$h : not (A(x) and B(x))$ を仮定する。ここで*排中律* `Classical.em (A x)` を適用する。$A(x)$ が成り立つなら、もし $B(x)$ なら $A(x) and B(x)$ で $h$ に矛盾するため $not B(x)$、すなわち右の選言肢が得られる。$not A(x)$ が成り立つなら、そのまま左の選言肢が得られる。
    4. *(2) 右から左*：$not A(x) or not B(x)$ と $A(x) and B(x)$ を仮定して場合分けすれば、いずれの場合も矛盾する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-thm-demorgan-set",
  lean-note: [
    `(1)` は完全に構成的であるのに対し、`(2)` の左から右の向きは `Classical.em (A x)`（排中律）に依存する。これは Lean 4 で証明して初めて鮮明に意識できる古典論理と直観主義論理の境界である。
  ],
)

== 1.1.3 写像・像・逆像

#def-box(
  id: "v1-c01-s01-def-map",
  num: "1.1.8",
  title: "写像・合成・恒等写像・像と逆像",
)[
  集合 $X$ の各元 $x$ に対し集合 $Y$ の元 $f(x)$ をただ 1 つ対応させる規則を、$X$ から $Y$ への*写像*（map）といい、$f : X -> Y$ と書く。

  - *恒等写像*：$op("id")_X : X -> X$ を $op("id")_X (x) = x$ で定める。
  - *合成写像*：$f : X -> Y$ と $g : Y -> Z$ に対し、$g compose f : X -> Z$ を $(g compose f)(x) = g(f(x))$ で定める。
  - *像*：$A subset.eq X$ に対し、$f(A) = { y in Y mid(|) exists x in A, f(x) = y } subset.eq Y$。
  - *逆像*：$B subset.eq Y$ に対し、$f^(-1)(B) = { x in X mid(|) f(x) in B } subset.eq X$。（※ 逆写像が存在しなくても常に定義される。）
]

#prop-box(
  id: "v1-c01-s01-prop-comp-assoc",
  num: "1.1.9",
  title: "写像の合成の結合律と単位元律",
)[
  写像 $f : X -> Y$, $g : Y -> Z$, $h : Z -> W$ に対して、次が成り立つ。
  1. $(h compose g) compose f = h compose (g compose f)$（結合律）
  2. $f compose op("id")_X = f$ および $op("id")_Y compose f = f$（単位元律）
]

#proof4(
  id: "v1-c01-s01-prop-comp-assoc",
  title: "命題 1.1.9（合成の結合律・単位元律）",
  intuition: [
    合成をカッコでどう括っても、「まず $f$、次に $g$、最後に $h$ を順に適用する」という手順そのものは全く同じである。恒等写像は何もしない操作なので合成しても変わらない。
  ],
  standard: [
    任意の $x in X$ に対して、
    $
      ((h compose g) compose f)(x) = (h compose g)(f(x)) = h(g(f(x))) = h((g compose f)(x)) = (h compose (g compose f))(x).
    $
    単位元律も $(f compose op("id")_X)(x) = f(x) = (op("id")_Y compose f)(x)$ より明らか。
  ],
  detailed: [
    写像の等しさは、定義域の任意の元 $x in X$ での値が一致すること（関数外延性）で定まる。
    1. 左辺を定義に従って展開すると `((h ∘ g) ∘ f) x = (h ∘ g) (f x) = h (g (f x))`。右辺を展開すると `(h ∘ (g ∘ f)) x = h ((g ∘ f) x) = h (g (f x))`。両者は定義的に（definitional equality で）完全に一致する。
    2. 同様に `(f ∘ id) x = f (id x) = f x` および `(id ∘ f) x = id (f x) = f x` も定義的等号である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-prop-comp-assoc",
  lean-note: [
    Lean 4 では関数の定義的等号（β 簡約と η 簡約）により、3 つの定理すべてがたった 1 語 `rfl` で証明完了する！
  ],
)

#prop-box(
  id: "v1-c01-s01-prop-preimage-ops",
  num: "1.1.10",
  title: "逆像は集合演算を保つ",
)[
  写像 $f : X -> Y$ と任意の部分集合 $B, B_1, B_2 subset.eq Y$ に対して、次が成り立つ。
  1. $f^(-1)(B_1 union B_2) = f^(-1)(B_1) union f^(-1)(B_2)$
  2. $f^(-1)(B_1 inter B_2) = f^(-1)(B_1) inter f^(-1)(B_2)$
  3. $f^(-1)(B^c) = (f^(-1)(B))^c$
]

#proof4(
  id: "v1-c01-s01-prop-preimage-ops",
  title: "命題 1.1.10（逆像の演算保存性）",
  intuition: [
    元 $x$ が逆像に属するかは「行き先 $f(x)$ が元の集合に属するか」だけで決まる。存在量化子 $exists$ を一切含まないため、和・共通部分・補集合のすべてがそのまま素通りする。
  ],
  standard: [
    任意の $x in X$ に対して、
    1.
    $
      x in f^(-1)(B_1 union B_2) & <==> f(x) in B_1 union B_2 \
                                 & <==> (f(x) in B_1 or f(x) in B_2) \
                                 & <==> x in f^(-1)(B_1) union f^(-1)(B_2).
    $
    2.
    $
      x in f^(-1)(B_1 inter B_2) & <==> f(x) in B_1 inter B_2 \
                                 & <==> (f(x) in B_1 and f(x) in B_2) \
                                 & <==> x in f^(-1)(B_1) inter f^(-1)(B_2).
    $
    3.
    $
      x in f^(-1)(B^c) & <==> f(x) in B^c \
                       & <==> not (f(x) in B) \
                       & <==> x in (f^(-1)(B))^c.
    $
  ],
  detailed: [
    `Set.preimage f B` の定義は `fun x => B (f x)` である。したがって任意の $x in X$ を固定すると：
    - (1) 左辺は `(B₁ (f x)) ∨ (B₂ (f x))`、右辺も `(B₁ (f x)) ∨ (B₂ (f x))` に簡約され、両者は定義的に同一の命題である。
    - (2) 左辺・右辺ともに `(B₁ (f x)) ∧ (B₂ (f x))` に簡約される。
    - (3) 左辺・右辺ともに `¬ (B (f x))` に簡約される。
    いずれも `Set.ext` の後は `Iff.rfl` 一発で閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-prop-preimage-ops",
  lean-note: [
    逆像が `Iff.rfl` で閉じるのに対し、順像 `image` は内部に `∃` を含むため、$f(A_1 inter A_2) = f(A_1) inter f(A_2)$ や $f(A^c) = f(A)^c$ は一般には成り立たない。
  ],
)

#example-box(
  id: "v1-c01-s01-ex-image-inter-fail",
  num: "1.1.11",
  title: "像は共通部分を必ずしも保たない（反例）",
)[
  $f : RR -> RR$ を $f(x) = x^2$ とし、$A_1 = {1}$, $A_2 = {-1}$ とおく。このとき
  $
    f(A_1 inter A_2) = f(emptyset) = emptyset, quad f(A_1) inter f(A_2) = {1} inter {1} = {1}
  $
  であり、$f(A_1 inter A_2) subset f(A_1) inter f(A_2)$ となる（等号が一般に成り立つためには $f$ の単射性が必要である → 演習 1.1.1）。
]

== 1.1.4 単射・全射・全単射と逆写像

#def-box(
  id: "v1-c01-s01-def-inj-surj-bij",
  num: "1.1.12",
  title: "単射・全射・全単射",
)[
  写像 $f : X -> Y$ について次のように定義する。

  - *単射*（injective）：$forall x_1, x_2 in X, (f(x_1) = f(x_2) ==> x_1 = x_2)$（対偶：$x_1 eq.not x_2 ==> f(x_1) eq.not f(x_2)$）。
  - *全射*（surjective）：$forall y in Y, exists x in X, f(x) = y$。
  - *全単射*（bijective）：単射かつ全射であること。
]

#example-box(
  id: "v1-c01-s01-ex-maps",
  num: "1.1.13",
  title: "単射・全射・全単射の具体例",
)[
  - $f : RR -> RR$, $f(x) = e^x$：単射だが全射ではない（負の数が像にない）。
  - $g : RR -> RR$, $g(x) = x^3 - x$：全射だが単射ではない（$g(-1) = g(0) = g(1) = 0$）。
  - $h : RR -> RR$, $h(x) = 2x + 1$：全単射（逆写像は $h^(-1)(y) = (y - 1) \/ 2$）。
  - 有限集合 $X$ から自分自身への写像 $f : X -> X$ では、「単射 $<==>$ 全射 $<==>$ 全単射」が成り立つ（鳩の巣原理）。一方、無限集合 $NN$ 上のシフト写像 $n |-> n + 1$ は単射だが全射ではない。
]

#thm-box(
  id: "v1-c01-s01-thm-comp-inj-surj",
  num: "1.1.14",
  title: "合成写像と単射性・全射性・全単射性",
)[
  写像 $f : X -> Y$ と $g : Y -> Z$ に対して、次が成り立つ。
  1. $f, g$ がともに単射ならば、$g compose f$ も単射である。
  2. $f, g$ がともに全射ならば、$g compose f$ も全射である。
  3. $f, g$ がともに全単射ならば、$g compose f$ も全単射である。
  4. $g compose f$ が単射ならば、$f$ は単射である。
  5. $g compose f$ が全射ならば、$g$ は全射である。
]

#proof4(
  id: "v1-c01-s01-thm-comp-inj-surj",
  title: "定理 1.1.14（合成と単射・全射・全単射）",
  intuition: [
    2 段階の対応 $X ->^f Y ->^g Z$ で情報が潰れなければ全体も潰れない（1）。逆に全体で情報が潰れていなければ、少なくとも*最初の一歩 $f$* は潰れていない（4）。同様に、全体が隅々まで届いているなら、少なくとも*最後の一歩 $g$* は隅々まで届いている（5）。
  ],
  standard: [
    (1) $g(f(x_1)) = g(f(x_2))$ とすると、$g$ の単射性から $f(x_1) = f(x_2)$、さらに $f$ の単射性から $x_1 = x_2$。

    (2) 任意の $z in Z$ に対し、$g$ の全射性より $g(y) = z$ なる $y in Y$ があり、$f$ の全射性より $f(x) = y$ なる $x in X$ がある。よって $(g compose f)(x) = z$。

    (3) (1) と (2) の組み合わせから直ちに従う。

    (4) $f(x_1) = f(x_2)$ ならば両辺に $g$ を適用して $g(f(x_1)) = g(f(x_2))$ となる。$g compose f$ の単射性より $x_1 = x_2$。

    (5) 任意の $z in Z$ に対し、$g compose f$ の全射性より $g(f(x)) = z$ なる $x in X$ がある。$y = f(x) in Y$ とおけば $g(y) = z$。
  ],
  detailed: [
    1. *(1)*：`x₁, x₂ : X` および `h : g (f x₁) = g (f x₂)` を仮定する。`hg` を `f x₁, f x₂` に適用して `f x₁ = f x₂` を得、さらに `hf` を `x₁, x₂` に適用して `x₁ = x₂` を得る。
    2. *(2)*：`z : Z` を任意にとる。`hg z` を分解して `y : Y` と `hy : g y = z` を得、`hf y` を分解して `x : X` と `hx : f x = y` を得る。`x` を証人とし、`g (f x) = g y = z` を示す。
    3. *(3)*：`Bijective` の定義は `Injective ∧ Surjective` なので、`(1)` と `(2)` の結果を対にするだけでよい。
    4. *(4)*：`x₁, x₂ : X` および `hfx : f x₁ = f x₂` を仮定する。等式の合同性 `congrArg g hfx` から `g (f x₁) = g (f x₂)` が従う。これに `h : Injective (g ∘ f)` を適用して `x₁ = x₂` を得る。
    5. *(5)*：`z : Z` を任意にとる。`h z` を分解して `x : X` と `hx : g (f x) = z` を得る。証人として `f x : Y` を選べば目標 `g (f x) = z` はまさに `hx` である。
    なお本定理の 5 つの主張はいずれも排中律・選択公理を一切使わず構成的に証明できる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-thm-comp-inj-surj",
  lean-note: [
    5 つの定理すべてが古典論理を使わない完全な構成的証明になっている。特に `(4)` の `congrArg g hfx` と `(5)` の証人 `f x` は簡潔そのもの。
  ],
)

#example-box(
  id: "v1-c01-s01-ex-comp-inj-surj",
  num: "1.1.14'",
  title: "合成の単射性・全射性の具体例",
)[
  - *単射どうしの合成*：$f : RR -> RR_(>0), f(x) = e^x$ と $g : RR_(>0) -> RR_(>0), g(y) = y^2$ はともに単射なので、$(g compose f)(x) = e^(2x)$ も単射である。
  - *定理 (4)・(5) の確認*：$f : NN -> ZZ, f(n) = n$ と $g : ZZ -> ZZ, g(m) = |m|$ とすると、$(g compose f)(n) = n$ は単射である。実際 $f$ は単射だが、$g$ は単射でない（$g(-1) = g(1) = 1$）。
  - 同様に $f : RR -> RR, f(x) = x^2$ と $g : RR -> RR_(>= 0), g(y) = y$ は $(g compose f)(x) = x^2$ が全射なので $g$ は全射だが、$f$ は全射でない。
]

#thm-box(
  id: "v1-c01-s01-thm-bij-iff-inv",
  num: "1.1.15",
  title: "全単射と逆写像の存在・一意性",
)[
  写像 $f : X -> Y$ が全単射であるための必要十分条件は、次を満たす写像 $g : Y -> X$（両側逆写像）が存在することである。
  $ forall x in X, g(f(x)) = x quad and quad forall y in Y, f(g(y)) = y. $
  さらに、このような $g$ は存在すれば*ただ 1 つ*に定まる（これを $f^(-1)$ と記す）。
]

#proof4(
  id: "v1-c01-s01-thm-bij-iff-inv",
  title: "定理 1.1.15（全単射と逆写像）",
  intuition: [
    すべての $y in Y$ に対して $f(x) = y$ を満たす $x in X$ が「少なくとも 1 つ（全射）」かつ「たかだか 1 つ（単射）」あれば、$y |-> x$ という逆向きの対応がただ 1 つ定まり、往復すれば必ず元に戻る。
  ],
  standard: [
    ($==>$) 任意の $y in Y$ に対し、全射性より $f(x) = y$ となる $x in X$ が存在し、単射性よりその $x$ はただ 1 つに定まる。この $x$ を $g(y)$ と定義する。定義より直ちに $f(g(y)) = y$。また任意の $x in X$ について $f(g(f(x))) = f(x)$ なので、$f$ の単射性から $g(f(x)) = x$。

    ($<==$) $g compose f = op("id")_X$ と $f compose g = op("id")_Y$ を満たす $g$ が存在するとする。定理 1.1.14 の (4)・(5) と、$op("id")_X, op("id")_Y$ が全単射であることから、$f$ は単射かつ全射、すなわち全単射である。

    *一意性*：$g_1, g_2$ がともに両側逆写像なら、任意の $y in Y$ に対し
    $ g_1(y) = g_2(f(g_1(y))) = g_2(y) $
    であるから $g_1 = g_2$。
  ],
  detailed: [
    1. *左から右（$==>$）*：`hinj : Injective f` と `hsurj : Surjective f` を仮定する。各 $y in Y$ に対し `hsurj y` は命題 `∃ x, f x = y` である。Lean 4（型理論）では命題 `Prop` の存在からデータ `X` を直接取り出すことができないため、`Classical.choose (hsurj y)` を用いて関数 `g : Y → X` を構成する（一般選択公理の局所適用；なおこの場合は一意性が保証されているため、集合論の立場では選択公理不要の「一意選択」で定まる）。
      - 右逆律 `f (g y) = y` はまさに `Classical.choose_spec (hsurj y)` である。
      - 左逆律 `g (f x) = x` は、`hinj` により `f (g (f x)) = f x` を示せば十分であり、これは `y = f x` に対する右逆律そのものである。
    2. *右から左（$<==$）*：両側逆写像 `g` が与えられたとする。
      - 単射性：`f x₁ = f x₂` ならば `x₁ = g (f x₁) = g (f x₂) = x₂`。
      - 全射性：任意の `y : Y` に対し `g y` を証人にとれば `f (g y) = y`。
    3. *一意性*：任意の `y : Y` に対して、`g₂` の左逆律より `g₁ y = g₂ (f (g₁ y))`、次に `g₁` の右逆律より `g₂ (f (g₁ y)) = g₂ y`。関数外延性 `funext` により `g₁ = g₂` を得る。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s01-thm-bij-iff-inv",
  lean-note: [
    `Classical.choose` が登場する唯一の箇所である！ZFC では「存在かつ一意」なら選択公理なしで関数を作れるが、Lean 4 では `Prop` から `Type` へ戻るための標準的イディオムとして `Classical.choose` を使う。
  ],
)

#example-box(
  id: "v1-c01-s01-ex-bij-inv",
  num: "1.1.15'",
  title: "全単射と両側逆写像の具体例",
)[
  - $f : RR -> RR_(>0), f(x) = e^x$ に対し $g : RR_(>0) -> RR, g(y) = log y$ をとると、$g(f(x)) = log(e^x) = x$ かつ $f(g(y)) = e^(log y) = y$ なので、$f$ は全単射であり一意な逆写像 $f^(-1) = log$ を持つ。
  - 一方 $h : RR -> RR_(>= 0), h(x) = x^2$ に対して $s : RR_(>= 0) -> RR, s(y) = sqrt(y)$ は右逆律 $h(s(y)) = y$ のみを満たすが、$s(h(-2)) = 2 eq.not -2$ のため左逆律は成り立たない。よって $h$ は全射だが単射ではなく、両側逆写像を持たない。
]

#diagram-box(
  id: "v1-c01-s01-fig-maps",
  num: "1.1.1",
  title: "単射・全射・全単射の矢線図",
  file: "v1-c01-s01-fig-maps.svg",
  caption: [写像の 3 つの基本性質（単射・全射・全単射）を有限集合の矢線図で比較したもの。全単射のときのみ逆向きの矢印が逆写像 $f^(-1)$ を定める。],
)

== 発展コラム

#column-box(
  id: "v1-c01-s01-col-galois",
  kind: "galois",
  title: "全単射の合成と逆写像が「群」と「ガロア群」を生む",
)[
  集合 $X$ から自分自身への全単射全体の集合を $S(X) = { f : X -> X mid(|) f "は全単射" }$ と書こう。本節で証明した 3 つの事実を並べると、驚くべき構造が現れる。

  1. *演算で閉じている*：$f, g in S(X)$ なら $g compose f in S(X)$（定理 1.1.14 (3)）。
  2. *結合律*：$(h compose g) compose f = h compose (g compose f)$（命題 1.1.9 (1)）。
  3. *単位元*：$op("id")_X in S(X)$ が単位元として働く（命題 1.1.9 (2)）。
  4. *逆元*：$f in S(X)$ には一意な逆写像 $f^(-1) in S(X)$ が存在する（定理 1.1.15）。

  これこそが第 2 章で学ぶ*群（group）*の公理そのものである！とくに $X = {1, 2, dots, n}$ のときの $S(X)$ は*対称群* $S_n$ であり、さらに代数方程式の解の集合に作用しつつ*体の演算を保つ*全単射だけを集めたものが、本シリーズの到達点である*ガロア群* $op("Gal")(L\/K)$ である。
]

#column-box(
  id: "v1-c01-s01-col-category",
  kind: "category",
  title: "集合の圏 Set とモノ射・エピ射・同型射",
)[
  すべての集合を対象（object）、写像を射（morphism）、写像の合成と恒等写像を合成と恒等射としてみなすと、*集合の圏 $bold("Set")$* が得られる（命題 1.1.9 がまさに圏の公理の検証になっている）。

  圏論では、元を直接見ずに*射の合成だけ*で概念を定義する。射 $f : X -> Y$ について：
  - *モノ射（monomorphism / 左簡約可能）*：任意の $h_1, h_2 : Z -> X$ に対し $f compose h_1 = f compose h_2 ==> h_1 = h_2$。
  - *エピ射（epimorphism / 右簡約可能）*：任意の $k_1, k_2 : Y -> Z$ に対し $k_1 compose f = k_2 compose f ==> k_1 = k_2$。
  - *同型射（isomorphism）*：$g compose f = op("id")_X$ かつ $f compose g = op("id")_Y$ なる $g : Y -> X$ が存在する。

  $bold("Set")$ においては、それぞれ「単射」「全射」「全単射」と*完全に一致する*（定理 1.1.15 と演習 1.1.3）。しかし一般の圏（たとえば環の圏 $bold("Ring")$）では「エピ射だが全射ではない」例（包含写像 $ZZ arrow.hook QQ$）が存在する。この違いを知っておくと、後の準同型や普遍性の理解が一段深まる。
]

== 演習問題

#exercise-box(
  id: "v1-c01-s01-exer-image-cap",
  num: "1.1.1",
  title: "像と共通部分・単射性の特徴づけ",
  problem: [
    写像 $f : X -> Y$ に対して、次を示せ。
    1. 任意の $A_1, A_2 subset.eq X$ について $f(A_1 inter A_2) subset.eq f(A_1) inter f(A_2)$ が成り立つ。
    2. 任意の $A_1, A_2 subset.eq X$ について等号 $f(A_1 inter A_2) = f(A_1) inter f(A_2)$ が成り立つための必要十分条件は、$f$ が単射であることである。
  ],
  hint: [
    (2) の ($<==$) では $y in f(A_1) inter f(A_2)$ に対して $f(x_1) = y = f(x_2)$ となる $x_1 in A_1, x_2 in A_2$ をとり、単射性を使う。($==>$) では $A_1 = {x_1}, A_2 = {x_2}$ を代入せよ。
  ],
  solution: [
    1. $y in f(A_1 inter A_2)$ とすると、$f(x) = y$ なる $x in A_1 inter A_2$ が存在する。$x in A_1$ かつ $x in A_2$ なので $y in f(A_1)$ かつ $y in f(A_2)$、すなわち $y in f(A_1) inter f(A_2)$。
    2. ($<==$) $f$ を単射とし、$y in f(A_1) inter f(A_2)$ とする。すると $x_1 in A_1, x_2 in A_2$ が存在して $f(x_1) = y = f(x_2)$。単射性より $x_1 = x_2 in A_1 inter A_2$ であるから $y = f(x_1) in f(A_1 inter A_2)$。

      ($==>$) $f(x_1) = f(x_2) = y$ とし、$A_1 = {x_1}, A_2 = {x_2}$ とおく。$y in f(A_1) inter f(A_2) = f(A_1 inter A_2)$ なので $A_1 inter A_2 eq.not emptyset$、したがって $x_1 = x_2$。
  ],
)

#exercise-box(
  id: "v1-c01-s01-exer-comp-counterexample",
  num: "1.1.2",
  title: "合成の単射性・全射性の逆が成り立たない例",
  problem: [
    定理 1.1.14 (4)・(5) において、
    1. $g compose f$ が単射であっても、$g$ は単射とは限らないことを例で示せ。
    2. $g compose f$ が全射であっても、$f$ は全射とは限らないことを例で示せ。
  ],
  hint: [
    要素数 1 の集合 ${0}$ と要素数 2 の集合 ${0, 1}$ を使うと、最も単純で明快な反例が作れる。
  ],
  solution: [
    $X = {0}$, $Y = {0, 1}$, $Z = {0}$ とおき、$f : X -> Y$ を $f(0) = 0$、$g : Y -> Z$ を $g(0) = g(1) = 0$ と定める。このとき $g compose f = op("id")_{{0}}$ は全単射（特に単射かつ全射）である。
    1. $g(0) = g(1)$ なので $g$ は単射ではない。
    2. $1 in Y$ は $f$ の像に含まれないので $f$ は全射ではない。
  ],
)

#exercise-box(
  id: "v1-c01-s01-exer-mono-epi",
  num: "1.1.3",
  title: "Set におけるモノ射・エピ射",
  problem: [
    写像 $f : X -> Y$ について、次を示せ。
    1. $f$ が単射 $<==>$ 任意の集合 $Z$ と写像 $h_1, h_2 : Z -> X$ に対し $f compose h_1 = f compose h_2 ==> h_1 = h_2$。
    2. $f$ が全射 $<==>$ 任意の集合 $Z$ と写像 $k_1, k_2 : Y -> Z$ に対し $k_1 compose f = k_2 compose f ==> k_1 = k_2$。
  ],
  hint: [
    (1) の ($<==$) では一点集合 $Z = {star}$ を使え。(2) の ($<==$) では $Z = {0, 1}$ を用い、$f(X)$ 上で $1$・外で $0$ をとる指示関数と定数関数 $1$ を比べよ。
  ],
  solution: [
    1. ($==>$) 任意の $z in Z$ に対し $f(h_1(z)) = f(h_2(z))$ なので、$f$ の単射性より $h_1(z) = h_2(z)$。よって $h_1 = h_2$。

      ($<==$) $f(x_1) = f(x_2)$ とする。$Z = {star}$ とし $h_1(star) = x_1, h_2(star) = x_2$ とおくと $f compose h_1 = f compose h_2$。仮定より $h_1 = h_2$、したがって $x_1 = x_2$。
    2. ($==>$) 任意の $y in Y$ に対し、全射性より $f(x) = y$ なる $x in X$ が存在。よって $k_1(y) = k_1(f(x)) = k_2(f(x)) = k_2(y)$。

      ($<==$) $Z = {0, 1}$ とし、$k_1(y) = 1$（定数写像）、$k_2(y) = 1$（$y in f(X)$ のとき）かつ $k_2(y) = 0$（$y in.not f(X)$ のとき）とおく。任意の $x in X$ に対し $k_1(f(x)) = 1 = k_2(f(x))$ なので $k_1 compose f = k_2 compose f$。仮定より $k_1 = k_2$、したがってすべての $y in Y$ について $y in f(X)$ が成り立ち、$f$ は全射である。
  ],
)

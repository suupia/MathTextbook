#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch01_Sec03_AxiomOfChoice.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第1章 集合論",
  title: "1.3 選択公理とツォルンの補題",
  summary: "無限個の空でない集合から元を同時に選ぶ「選択公理」と、その最も強力な同値命題である「ツォルンの補題」、そして「ハウスドルフの極大原理」を、Lean 4 で完全形式化した Lewin の証明とともに学びます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第1章 1.3"),
)

有限個の集合なら、それぞれの元を 1 つずつ選べばよい。しかし*非可算無限個*の集合から同時に代表元を選ぶ操作は、ZFC 集合論の他の公理からは証明できない。それが*選択公理*（Axiom of Choice）であり、代数学では*ツォルンの補題*（Zorn's Lemma）という形で「極大イデアルの存在」「ベクトル空間の基底の存在」「代数閉包の存在」を支える大黒柱となる。

== 1.3.1 選択公理と全射の切断

#def-box(
  id: "v1-c01-s03-def-ac",
  num: "1.3.1",
  title: "選択公理（Axiom of Choice）",
)[
  添字集合 $I$ で添字づけられた集合族 ${ X_i }_(i in I)$ がすべての $i in I$ について $X_i eq.not emptyset$ を満たすならば、直積集合 $product_(i in I) X_i$ は空でない。すなわち、各 $i in I$ に $x_i in X_i$ を割り当てる*選択関数* $s : I -> union.big_(i in I) X_i$（$forall i in I, s(i) in X_i$）が存在する。
]

#prop-box(
  id: "v1-c01-s03-prop-surj-right-inv",
  num: "1.3.2",
  title: "全射と右逆写像（切断）の存在・選択公理",
)[
  1. 写像 $f : X -> Y$ が全射であるための必要十分条件は、$f compose s = op("id")_Y$ を満たす写像 $s : Y -> X$（*右逆写像*／*切断* section）が存在することである（ただし $==>$ の向きに選択公理を用いる）。
  2. 添字づけられた空でない型（集合）の族 $F : I -> op("Type")$ に対し、選択関数 $s : forall i in I, F(i)$ が存在する。
]

#proof4(
  id: "v1-c01-s03-prop-surj-right-inv",
  title: "命題 1.3.2（全射と右逆写像）",
  intuition: [
    各 $y in Y$ に対する逆像（ファイバー）$f^(-1)({y})$ は全射性から空でない。その中から 1 つずつ元 $s(y)$ を選ぶ作業そのものが選択公理である。
  ],
  standard: [
    (1) ($==>$) $f$ を全射とする。各 $y in Y$ に対し $f^(-1)({y}) eq.not emptyset$ なので、選択公理により各 $y$ から $s(y) in f^(-1)({y})$ を選ぶことができる。すると $f(s(y)) = y$ であり $f compose s = op("id")_Y$。

    ($<==$) $f compose s = op("id")_Y$ なる $s$ が存在すれば、任意の $y in Y$ に対し $x = s(y)$ とおけば $f(x) = y$ となるため $f$ は全射である。

    (2) 集合族の選択公理そのものである。
  ],
  detailed: [
    1. *(1) $==>$*：`hsurj : Surjective f` すなわち `∀ y, ∃ x, f x = y` を仮定する。Lean 4 では `s := fun y => Classical.choose (hsurj y)` で右逆写像を定義でき、等式 `f (s y) = y` は `Classical.choose_spec (hsurj y)` そのものである。
    2. *(1) $<==$*：右逆写像 `s` と `hs : ∀ y, f (s y) = y` が与えられれば、任意の `y` に対して証人 `s y` と証拠 `hs y` を返すだけ。この向きは選択公理を一切使わない。
    3. *(2)*：`h : ∀ i, Nonempty (F i)` に対して `Classical.choice (h i) : F i` を各 `i` に適用することで `∀ i, F i` の元を構成する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s03-prop-surj-right-inv",
  lean-note: [
    Lean 4 における選択公理の公理的基盤は `Classical.choice : ∀ {α : Sort u}, Nonempty α → α` であり、`Classical.choose` と `Classical.em`（Diaconescu の定理経由）はどちらもこの公理から導かれる。
  ],
)

#lean-note-box(
  id: "v1-c01-s03-lean-choice",
  title: "Lean 4 における選択公理：Classical.choice の位置づけ",
)[
  ZFC では「選択公理 AC」と「排中律」は独立な階層に置かれるが、Lean 4 の依存型理論では
  #raw(
    "axiom Classical.choice {α : Sort u} : Nonempty α → α",
    lang: "lean",
    block: true,
  )
  が 3 つの標準公理（`propext`, `Quot.sound`, `Classical.choice`）の 1 つとして組み込まれている。実は型理論において `Classical.choice`（と `propext`, `Quot.sound`）を認めると排中律 `Classical.em` も自動的に導かれる（Diaconescu の定理）。本節の `#proof4` でも `Classical.choose` / `Classical.em` を用いた箇所がひと目で分かるようになっている。
]

== 1.3.2 半順序集合・鎖・極大元

#def-box(
  id: "v1-c01-s03-def-poset-chain",
  num: "1.3.3",
  title: "半順序集合・鎖・上界・極大元",
)[
  集合 $P$ 上の 2 項関係 $<=$ が次の 3 条件を満たすとき、$(P, <=)$ を*半順序集合*（partially ordered set / poset）という。
  1. *反射律*：$forall x in P, x <= x$
  2. *反対称律*：$forall x, y in P, (x <= y and y <= x ==> x = y)$
  3. *推移律*：$forall x, y, z in P, (x <= y and y <= z ==> x <= z)$

  また $P$ の部分集合 $C subset.eq P$ と元 $u, m in P$ について次のように定義する。
  - *鎖（chain / 全順序部分集合）*：$forall x, y in C, (x <= y or y <= x)$。
  - *上界（upper bound）*：$u$ が $C$ の上界とは、$forall x in C, x <= u$ が成り立つこと。
  - *極大元（maximal element）*：$m$ が $P$ の極大元とは、$forall x in P, (m <= x ==> x = m)$ が成り立つこと。
  - *帰納的半順序集合*：$P$ のすべての鎖 $C$ が $P$ 内に上界を持つとき、$P$ は*帰納的*（inductive）であるという（とくに空鎖 $emptyset$ にも上界が要請されるため、$P eq.not emptyset$ である）。
]

#example-box(
  id: "v1-c01-s03-ex-poset-max",
  num: "1.3.4",
  title: "半順序集合と極大元の例",
)[
  - 集合 $X$ のべき集合 $cal(P)(X)$ は包含関係 $subset.eq$ について半順序集合になり、任意の鎖 $cal(C)$ は和集合 $union.big_(A in cal(C)) A$ を上界に持つ（極大元は $X$）。
  - $P = {2, 3, 4, 5, 6}$ を整除関係 $a divides b$ で順序づけると、極大元は $4, 5, 6$ の 3 つ存在する（最大元は存在しない）。
]

#remark-box(
  id: "v1-c01-s03-rem-max-vs-greatest",
  num: "1.3.5",
  title: "極大元と最大元の違い",
)[
  *最大元*（greatest element）$M$ は「すべての $x in P$ に対し $x <= M$」を満たす（存在すれば一意）。一方*極大元* $m$ は「$m$ より真に大きい元が存在しない」ことを言うだけであり、比較不能な別の極大元が複数あってもよい。
]

== 1.3.3 ツォルンの補題と極大鎖の存在

#thm-box(
  id: "v1-c01-s03-thm-zorn",
  num: "1.3.6",
  title: "ツォルンの補題（Zorn's Lemma）",
)[
  空でない半順序集合 $(P, <=)$ において、すべての鎖が $P$ 内に上界を持つ（帰納的である）ならば、$P$ には少なくとも 1 つの*極大元*が存在する。
]

#proof4(
  id: "v1-c01-s03-thm-zorn",
  title: "定理 1.3.6（ツォルンの補題）",
  intuition: [
    もし極大元が 1 つもなければ、どんな鎖に対しても「そのすべての元より*真に大きい*元」を選び出す関数 `succ` が作れる（選択公理）。すると `succ` によって下から整列に積み上げた「良い集合」を全部集めて合併すると、それ自体が最大の「良い集合」$M$ になる。ところが $M$ の上にさらにもう 1 個 $u = op("succ")(M)$ を乗せても「良い集合」のままなので $u in M$ となり、$u < u$ という矛盾が起きる。
  ],
  standard: [
    背理法により、$P$ に極大元が存在しないと仮定する。すると各鎖 $C subset.eq P$ に対し上界 $u$ が存在し、極大元でないことから $u < v$ なる $v$ が存在する。よって選択公理により、すべての鎖 $C$ に狭義の上界 $op("succ")(C)$（$forall x in C, x < op("succ")(C)$）を割り当てる関数が定まる。

    部分集合 $A subset.eq P$ が *good（適合的）* であるとは、(a) $A$ が整列集合（任意の空でない部分集合が最小元を持つ全順序集合）であり、(b) すべての $x in A$ に対し $x = op("succ")({ y in A mid(|) y < x })$ が成り立つことをいう。

    1. *比較可能性*：2 つの good 集合 $A, B$ があれば、一方は他方の始切片（下方に閉じた部分集合）になる。実際、共通の始切片 $D = { x in A inter B mid(|) A_(< x) = B_(< x) }$ をとる。もし $A without D$ と $B without D$ がともに空でなければ、それぞれの最小元 $a, b$ は $A_(< a) = D = B_(< b)$ を満たすため $a = op("succ")(D) = b$ となり $a in D$ に矛盾する。
    2. *合併 $M$ も good*：すべての good 集合の合併 $M = union.big_(A "good") A$ をとると、(1) より各 good 集合 $A$ は $M$ の始切片になる。これより $M$ が鎖かつ整列で、各 $x in M$ について $M_(< x) = A_(< x)$（$x in A$）が成り立つため、$M$ 自身も good である。
    3. *矛盾*：$u = op("succ")(M)$ とおくと、$forall x in M, x < u$（とくに $u in.not M$）。ここで $M' = M union {u}$ を考えると $M'$ もまた good になる。したがって $u in M' subset.eq M$ となり、$u in.not M$ に矛盾する。
  ],
  detailed: [
    本証明は Jonathan Lewin（1991）による、超限帰納法や順序数を表に出さない極めて簡明な証明である。

    1. *狭義上界関数 `succ` の構成*：鎖 $C$ に対し `hchain C hC` で上界 `u` を得、`¬ ∃ m, IsMaximal le m` から `v > u` を取り、推移律より `∀ x ∈ C, x < v` を得る。`Classical.choose` によって `succ : Set P → P` を定義する（鎖でない集合には空鎖の上界 `x0` を返す）。
    2. *始切片と比較可能性*：`InitSeg A B` を「$A subset.eq B$ かつ $a in A, b in B, b < a ==> b in A$」と定義する。2 つの good 集合 $A, B$ に対し $D = { x in A inter B mid(|) {z in A mid(|) z < x} = {z in B mid(|) z < x} }$ とおく。
      - $D$ は $A$ と $B$ 双方の始切片である（$z < b < a$ の推移律による）。
      - $A without D = emptyset$ なら $A subset.eq D subset.eq B$ で `InitSeg A B` が従う。$B without D = emptyset$ も同様。
      - 両方非空なら整列性より最小元 $a in A without D$ と $b in B without D$ が存在する。$z in A$ で $z < a$ なら最小性より $z in D$、逆に $z in D$ なら始切片性より $a < z$ はあり得ず（また $a eq.not z$ なので）$z < a$。よって $A_(< a) = D$、同様に $B_(< b) = D$。したがって $a = op("succ")(D) = b$ となり $a in D$ が導かれ矛盾する。
    3. *最大 good 集合 $M$*：$M = union.big_(A "good") A$ とおく。比較可能性より各 good 集合 $A$ について `InitSeg A M` が従い、$M$ の整列性（非空 $S subset.eq M$ の元 $s$ を含む good $A$ をとり、$S inter A$ の最小元が $S$ 全体の最小元になる）と適合性 $x = op("succ")(M_(< x))$ がすべて直接検証できる。
    4. *拡張 $M' = M union {u}$*：$u = op("succ")(M)$ は $M$ のすべての元より真に大きい。よって $M'$ の任意の非空部分集合は $S inter M eq.not emptyset$ ならその最小元を、そうでなければ $u$ を最小元に持つ。さらに $x in M$ の下切片は変わらず、$u$ の下切片はまさに $M$ なので $M'$ も good。よって $u in M$ が得られ $u < u$ に矛盾する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s03-thm-zorn",
  lean-note: [
    順序数や超限再帰を一切定義せずに、Lean 4 のコアだけでツォルンの補題を約 220 行で完全証明している。`sorry` は一切ない。
  ],
)

#example-box(
  id: "v1-c01-s03-ex-zorn-apps",
  num: "1.3.6'",
  title: "ツォルンの補題の適用例：極大イデアルと基底",
)[
  - *ベクトル空間の基底の存在*：$V$ の 1 次独立な部分集合全体の族 $cal(L)$ を包含関係で順序づける。$emptyset in cal(L)$ であり、鎖 $cal(K) subset.eq cal(L)$ の合併 $U = union.big_(S in cal(K)) S$ も（1 次関係は有限個の元しか使わないので）1 次独立。ツォルンの補題より極大元 $B in cal(L)$ が存在し、これが $V$ の基底になる。
  - *有限半順序での確認*：$P = {emptyset, {1}, {2}, {1, 2}}$ を $subset.eq$ で順序づけると、ハウスドルフの極大原理（系 1.3.7）が保証する極大鎖は $emptyset subset {1} subset {1, 2}$ および $emptyset subset {2} subset {1, 2}$ の 2 つである。
]

#cor-box(
  id: "v1-c01-s03-cor-max-chain",
  num: "1.3.7",
  title: "ハウスドルフの極大原理（極大鎖の存在）",
)[
  任意の半順序集合 $(P, <=)$ には、包含関係に関して極大な鎖 $C subset.eq P$ が存在する（すなわち、$C subset.eq C'$ なる任意の鎖 $C'$ について $C' = C$）。
]

#proof4(
  id: "v1-c01-s03-cor-max-chain",
  title: "系 1.3.7（ハウスドルフの極大原理）",
  intuition: [
    「鎖全体の集合」を包含関係で並べると、鎖の鎖（入れ子の鎖たち）の合併は再び鎖になるため、ツォルンの補題をそのまま適用できる。
  ],
  standard: [
    $cal(C)$ を $P$ のすべての鎖からなる集合族とし、包含関係 $subset.eq$ によって半順序集合とみなす。空集合は鎖なので $emptyset in cal(C)$ であり、また $cal(C)$ 内の任意の鎖 $cal(K)$ に対して合併 $U = union.big_(C in cal(K)) C$ をとると、$x, y in U$ に対し $x in C_1, y in C_2$（$C_1, C_2 in cal(K)$）が存在する。$cal(K)$ が鎖なので $C_1 subset.eq C_2$ または $C_2 subset.eq C_1$ であり、いずれにせよ $x, y$ は同じ鎖に属し比較可能。よって $U$ も鎖で $cal(K)$ の上界となる。ツォルンの補題より $cal(C)$ に極大元 $M$ が存在する。
  ],
  detailed: [
    1. 型 `Ch := { C : Set P // IsChain le C }` と関係 `subRel C₁ C₂ := Set.subset C₁.val C₂.val` を定義する。反射・反対称（`Subtype.ext` と `Set.ext`）・推移の各公理は直ちに従う。
    2. 鎖の族 `K : Set Ch` に対し、`Uset x := ∃ C : Ch, K C ∧ C.val x` を構成し、`Uset` が `IsChain le` であることを `hK` による場合分けで示す。
    3. `thm_zorn_lemma subRel hsubPO hsubChain` を適用して極大鎖 `M : Ch` を得る。任意の鎖 `C'` で `M.val ⊆ C'` ならば極大性により `⟨C', hC'⟩ = M`、したがって `C' = M.val` が得られる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s03-cor-max-chain",
  lean-note: [
    ツォルンの補題の最も典型的で美しい「包含関係で並べた部分構造の合併が上界になる」パターンである。極大イデアルの存在証明も全く同じ型で進む。
  ],
)

#diagram-box(
  id: "v1-c01-s03-fig-zorn",
  num: "1.3.1",
  title: "半順序集合の鎖・上界・極大元",
  file: "v1-c01-s03-fig-zorn.svg",
  caption: [任意の空でない全順序鎖 C が上界を持てば、半順序集合には極大元が存在する（極大元は一意である必要はない）。],
)

== 発展コラム

#column-box(
  id: "v1-c01-s03-col-galois",
  kind: "galois",
  title: "代数学とガロア理論を支えるツォルンの補題",
)[
  系 1.3.7 と全く同じ「条件を満たす部分構造を包含関係で並べ、鎖の合併をとり、ツォルンの補題を適用する」という論法は、代数学の決定的な場面で繰り返し現れる。
  - *ベクトル空間の基底の存在*（一次独立な部分集合の全体）
  - *クルルの定理*（零環でない可換環における極大イデアルの存在）
  - *代数閉包の存在*（体 $K$ の代数拡大の全体）
  - *ガロア理論の無限次拡大*（有限次で成立する議論を極大元へ拡張する際）
]

#column-box(
  id: "v1-c01-s03-col-category",
  kind: "category",
  title: "圏論で見た選択公理：すべてのエピ射が分裂する圏",
)[
  命題 1.3.2 (1) と 1.1 節の演習 1.1.3 を合わせると、選択公理は集合の圏 $bold("Set")$ の言葉で次のように極めて簡潔に言い換えられる。
  $
    "選択公理 AC" <==> "Set におけるすべてのエピ射は右逆射（切断）を持つ（分裂エピ射である）"
  $
  トポス理論（集合の圏を一般化した圏の理論）では、この性質を圏の内部における「選択公理」そのものの定義として採用する。
]

== 演習問題

#exercise-box(
  id: "v1-c01-s03-exer-zorn-below",
  num: "1.3.1",
  title: "与えられた元の上にある極大元の存在",
  problem: [
    帰納的半順序集合 $(P, <=)$ と任意の元 $a in P$ に対して、$a <= m$ を満たす極大元 $m in P$ が存在することを、ツォルンの補題から導け。
  ],
  hint: [
    部分集合 $Q = { x in P mid(|) a <= x }$ に同じ半順序を制限し、$Q$ が帰納的であることを確かめよ。
  ],
  solution: [
    $Q = { x in P mid(|) a <= x }$ とおく。$a in Q$ なので $Q$ は空でない。$Q$ の任意の空でない鎖 $C$ は $P$ の鎖でもあり、$P$ が帰納的なので上界 $u in P$ を持つ。$c in C$ を 1 つとれば $a <= c <= u$ なので $u in Q$。また空鎖の上界には $a in Q$ をとれる。よって $Q$ も帰納的であり、ツォルンの補題より $Q$ に極大元 $m$ が存在する。$a <= m$ であり、もし $x in P$ が $m <= x$ を満たせば推移律より $a <= x$ すなわち $x in Q$ となるため、$Q$ での極大性より $x = m$。したがって $m$ は $P$ でも極大元である。
  ],
)

#exercise-box(
  id: "v1-c01-s03-exer-maximal-ideal",
  num: "1.3.2",
  title: "極大イデアル存在の枠組み（なぜ 1 ∉ I が重要か）",
  problem: [
    単位元 $1 eq.not 0$ を持つ可換環 $R$ の真のイデアル（$1 in.not I$ を満たすイデアル）全体 $cal(S)$ を包含関係で順序づける。$cal(S)$ の任意の空でない鎖 $cal(C)$ の合併 $U = union.big_(I in cal(C)) I$ が再び $cal(S)$ に属する（すなわち $1 in.not U$ かつイデアルである）理由を述べよ。
  ],
  hint: [
    「$1 in U$」と仮定すると $1 in I$ なる $I in cal(C)$ が存在してしまう。また $x, y in U$ については $cal(C)$ が鎖であることを使う。
  ],
  solution: [
    1. もし $1 in U$ ならば、ある $I in cal(C)$ で $1 in I$ となり $I$ が真のイデアルであることに矛盾する。よって $1 in.not U$。
    2. $x, y in U$ とすると $x in I_1, y in I_2$ なる $I_1, I_2 in cal(C)$ がある。$cal(C)$ は鎖なので $I_1 subset.eq I_2$ または $I_2 subset.eq I_1$。たとえば $I_1 subset.eq I_2$ なら $x, y in I_2$ となり $x + y in I_2 subset.eq U$。また任意の $r in R$ と $x in I_1$ について $r x in I_1 subset.eq U$。よって $U$ も真のイデアルであり $cal(S)$ に属する。
    以上からツォルンの補題により極大元（極大イデアル）が存在する。
  ],
)

#exercise-box(
  id: "v1-c01-s03-exer-wo-min",
  num: "1.3.3",
  title: "ツォルンの補題の仮定が落ちるとどうなるか",
  problem: [
    半順序集合 $(ZZ, <=)$（通常の大小関係）が極大元を持たないことを確認し、ツォルンの補題のどの仮定が破れているか答えよ。
  ],
  hint: [
    $ZZ$ 自身が一つの鎖になっている。
  ],
  solution: [
    任意の $n in ZZ$ に対して $n < n + 1$ なので、$ZZ$ には極大元が存在しない。これは鎖 $C = ZZ$ が $ZZ$ 内に上界を持たない（帰納的ではない）ためである。
  ],
)

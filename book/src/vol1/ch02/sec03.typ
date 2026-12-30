#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec03_Subgroup.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.3 部分群と生成元",
  summary: "群の中に閉じている小さな群「部分群」を定義し、1 ステップ判定条件、任意個数の共通部分、そして部分集合 S が生成する最小の部分群 ⟨S⟩ のガロア接続を 4 層証明で確立します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.3"),
)

大きな群 $G$ を理解する最初の武器は、その中に棲む部分群（subgroup）たちを調べ上げることである。

== 2.3.1 部分群の定義と判定条件

#def-box(
  id: "v1-c02-s03-def-subgroup",
  num: "2.3.1",
  title: "部分群",
)[
  群 $G$ の部分集合 $H subset.eq G$ が次の 3 条件を満たすとき、$H$ を $G$ の*部分群*（subgroup）といい、$H <= G$ と書く。
  1. $e in H$
  2. $a, b in H ==> a b in H$（演算で閉じている）
  3. $a in H ==> a^(-1) in H$（逆元で閉じている）
]

#prop-box(
  id: "v1-c02-s03-prop-subgroup-criterion",
  num: "2.3.2",
  title: "部分群の 1 ステップ判定条件",
)[
  群 $G$ の部分集合 $S subset.eq G$ が部分群であるための必要十分条件は、
  $ S eq.not emptyset quad "かつ" quad forall a, b in S, a b^(-1) in S $
  が成り立つことである。
]

#proof4(
  id: "v1-c02-s03-prop-subgroup-criterion",
  title: "命題 2.3.2（1 ステップ判定条件）",
  intuition: [
    $x_0 in S$ を使えば $e = x_0 x_0^(-1) in S$、すると $a^(-1) = e a^(-1) in S$、さらに $a b = a (b^(-1))^(-1) in S$ と 3 公理すべてが一気に湧き出てくる。
  ],
  standard: [
    ($<==$) $S$ が部分群なら $e in S$ なので空でなく、$a, b in S$ なら $b^(-1) in S$ より $a b^(-1) in S$。

    ($==>$) $x_0 in S$ を 1 つとる。
    - $e = x_0 x_0^(-1) in S$。
    - $a in S$ なら $a^(-1) = e a^(-1) in S$。
    - $a, b in S$ なら $b^(-1) in S$ なので $a b = a (b^(-1))^(-1) in S$。
    よって $S$ は部分群である。
  ],
  detailed: [
    1. `hone`：`hsub x0 x0 hx0 hx0` に `gmul_inv` を適用して `S e` を得る。
    2. `hinv`：`hsub e a hone ha` に `one_gmul` を適用して `S a⁻¹` を得る。
    3. `hmul`：`hsub a b⁻¹ ha (hinv hb)` に `prop_inv_inv` を適用して `S (a * b)` を得る。
    逆向きは `⟨e, H.one_mem⟩` と `H.mul_mem ha (H.inv_mem hb)`。完全に構成的である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s03-prop-subgroup-criterion",
)

#example-box(
  id: "v1-c02-s03-ex-subgroups",
  num: "2.3.2'",
  title: "部分群の具体例と非例",
)[
  - *部分群の例*：$n ZZ <= (ZZ, +)$（$n in NN$）、特殊線形群 $op("SL")_n (RR) = { A in op("GL")_n (RR) mid(|) det A = 1 } <= op("GL")_n (RR)$、交代群 $A_n <= S_n$。
  - *部分群でない例*：自然数全体 $NN subset (ZZ, +)$ は和で閉じているが逆元で閉じない。奇数全体の集合は単位元 $0$ を含まず和でも閉じない。
]

== 2.3.2 共通部分と生成部分群

#prop-box(
  id: "v1-c02-s03-prop-subgroup-inter",
  num: "2.3.3",
  title: "部分群族の共通部分は部分群",
)[
  任意の添字集合 $I$ で添字づけられた部分群の族 ${ H_i }_(i in I)$（各 $H_i <= G$）に対して、その共通部分 $H = inter.big_(i in I) H_i$ もまた $G$ の部分群である。
]

#proof4(
  id: "v1-c02-s03-prop-subgroup-inter",
  title: "命題 2.3.3（部分群族の共通部分）",
  intuition: [
    どの $H_i$ にも単位元・積・逆元が入っているので、共通部分でも 3 条件すべてが同時に成り立つ。
  ],
  standard: [
    - すべての $i in I$ で $e in H_i$ なので $e in H$。
    - $a, b in H$ なら各 $i$ で $a, b in H_i$、よって $a b in H_i$ だから $a b in H$。
    - $a in H$ なら各 $i$ で $a in H_i$、よって $a^(-1) in H_i$ だから $a^(-1) in H$。
  ],
  detailed: [
    `subgroupInter F` の台集合を `fun x => ∀ i : I, (F i).carrier x` と定める。`one_mem`, `mul_mem`, `inv_mem` のいずれも、任意の `i : I` に対して `(F i)` の対応するフィールドを適用するだけで閉じる（空の添字集合 $I = emptyset$ のときは $G$ 全体になりやはり部分群である）。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s03-prop-subgroup-inter",
)

#thm-box(
  id: "v1-c02-s03-thm-generated-subgroup",
  num: "2.3.4",
  title: "生成部分群と最小性（ガロア接続）",
)[
  群 $G$ の任意の部分集合 $S subset.eq G$ に対して、$S$ を含むすべての部分群の共通部分
  $ chevron.l S chevron.r := inter.big_(H <= G, S subset.eq H) H $
  は $S$ を含む*最小の部分群*である。すなわち、任意の部分群 $H <= G$ に対して
  $ chevron.l S chevron.r subset.eq H <==> S subset.eq H $
  が成り立つ。
]

#proof4(
  id: "v1-c02-s03-thm-generated-subgroup",
  title: "定理 2.3.4（生成部分群の最小性）",
  intuition: [
    「$S$ を含む部分群を全部集めて共通部分をとる」と、命題 2.3.3 から部分群になり、定義そのものから $S$ を含む任意の部分群 $H$ より必ず小さい。
  ],
  standard: [
    $G$ 自身が $S$ を含む部分群なので、共通部分をとる族は空でない。命題 2.3.3 より $chevron.l S chevron.r$ は部分群である。また各 $x in S$ は $S subset.eq H$ なるすべての $H$ に属するため $S subset.eq chevron.l S chevron.r$。

    最小性の同値について：($==>$) $S subset.eq chevron.l S chevron.r subset.eq H$。($<==$) $S subset.eq H$ なる部分群 $H$ は共通部分の対象そのものなので $chevron.l S chevron.r subset.eq H$。
  ],
  detailed: [
    Lean 4 では `Subgroup.closure S` の台集合を直接 `fun x => ∀ H : Subgroup G, Set.subset S H.carrier → H.carrier x` と定義する（インプレディカティブ構成）。
    - 部分群公理：`H.one_mem`, `H.mul_mem`, `H.inv_mem` を各 `H` に適用。
    - `thm_subset_closure`：`hSH _ hx` そのもの。
    - `thm_closure_le_iff`：左から右は `thm_subset_closure` との推移性、右から左は `hx H hSH` の 1 語である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s03-thm-generated-subgroup",
  lean-note: [
    `S ⊆ ⟨S⟩` と `⟨S⟩ ≤ H ↔ S ⊆ H` の組は、忘却関手 $U : bold("SubGrp")(G) -> cal(P)(G)$ と生成作用素 $chevron.l - chevron.r$ のあいだの*ガロア接続*（順序集合上の随伴）になっている。
  ],
)

#example-box(
  id: "v1-c02-s03-ex-generated",
  num: "2.3.4'",
  title: "生成部分群 ⟨S⟩ の具体例",
)[
  - *$(ZZ, +)$ における生成*：$chevron.l 6, 10 chevron.r$ は $6 a + 10 b$ の形の整数全体であり、ユークリッドの互除法から $gcd(6, 10) = 2$ より $chevron.l 6, 10 chevron.r = 2 ZZ$。
  - *対称群 $S_3$ の生成*：$sigma = (1 2 3)$, $tau = (1 2)$ とすると、
    $
      chevron.l sigma, tau chevron.r = {e, sigma, sigma^2, tau, tau sigma, tau sigma^2} = S_3
    $
    となる（2 元で 6 元すべてを生成）。
]

#diagram-box(
  id: "v1-c02-s03-fig-s3-lattice",
  num: "2.3.1",
  title: "対称群 S₃ の部分群束（ハッセ図）",
  file: "v1-c02-s03-fig-s3-lattice.svg",
  caption: [位数 6 の対称群 S₃ のすべての部分群と包含関係。A₃ は指数 2 の正規部分群、位数 2 の 3 つの部分群は互いに共役である。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s03-col-galois",
  kind: "galois",
  title: "部分群の束と中間体の束",
)[
  ガロア理論の基本定理は、ガロア拡大 $L\/K$ の「中間体全体」とガロア群 $op("Gal")(L\/K)$ の「部分群全体」のあいだに、包含関係を逆にする 1 対 1 対応があることを述べる。その対応の根底にあるのが、本節で見た「共通部分による閉じ方」と「生成（最小の上界）」の双対的な束構造である。
]

#column-box(
  id: "v1-c02-s03-col-category",
  kind: "category",
  title: "閉包作用素とガロア接続",
)[
  定理 2.3.4 の同値 $chevron.l S chevron.r subset.eq H <==> S subset.eq H$ は、部分集合の圏（包含による前順序）と部分群の圏の間の*随伴関手*の最も身近な例である。同じ構造は線形空間の張る部分空間 $op("span")(S)$、イデアル生成 $(S)$、位相空間の閉包 $overline(S)$ にもそのまま現れる。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s03-exer-union-two",
  num: "2.3.1",
  title: "2 つの部分群の和集合が部分群になる条件",
  problem: [
    群 $G$ の部分群 $H, K <= G$ に対して、和集合 $H union K$ が部分群であるための必要十分条件が「$H subset.eq K$ または $K subset.eq H$」であることを示せ。
  ],
  hint: [
    ($==>$) で背理法を使い、$h in H without K$ と $k in K without H$ をとって $h k in H union K$ を考えよ。
  ],
  solution: [
    ($<==$) どちらかが他方に含まれるなら $H union K$ は大きい方そのものなので部分群である。

    ($==>$) もし $H ⊈ K$ かつ $K ⊈ H$ なら、$h in H without K$ と $k in K without H$ が存在する。$H union K$ は部分群なので $h k in H union K$。もし $h k in H$ なら $k = h^(-1)(h k) in H$ となり矛盾。もし $h k in K$ なら $h = (h k) k^(-1) in K$ となり矛盾。よって $H subset.eq K$ または $K subset.eq H$ である。
  ],
)

#exercise-box(
  id: "v1-c02-s03-exer-center",
  num: "2.3.2",
  title: "群の中心 Z(G) は部分群",
  problem: [
    $Z(G) := { z in G mid(|) forall g in G, z g = g z }$（群 $G$ の*中心*）が $G$ の部分群であることを示せ。
  ],
  hint: [
    単位元・積・逆元を順に確認する。逆元では $z g = g z$ の両側から $z^(-1)$ を掛ける。
  ],
  solution: [
    1. 任意の $g$ に対し $e g = g = g e$ なので $e in Z(G)$。
    2. $z_1, z_2 in Z(G)$ なら $(z_1 z_2) g = z_1 (z_2 g) = z_1 (g z_2) = (z_1 g) z_2 = g (z_1 z_2)$。
    3. $z in Z(G)$ なら $z g = g z$ の左右から $z^(-1)$ を掛けて $g z^(-1) = z^(-1) g$、よって $z^(-1) in Z(G)$。
  ],
)

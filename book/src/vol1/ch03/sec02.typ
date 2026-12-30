#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch03_Sec02_WhyGroups.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第3章 群を学ぶ理由",
  title: "3.2 なぜ群を学ぶか",
  summary: "ラグランジュ・ルフィニ・アーベル・ガロアが「方程式の解の入れ替え」の中に発見した対称群 S(X)。そして、実はすべての抽象群が対称群の部分群として実現できることを述べる「ケーリーの定理」を 4 層証明で学びます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (2/2)", "第3章 3.2"),
)

3 次方程式や 4 次方程式の解法では「解どうしを入れ替えても係数（基本対称式）が変わらない」という*対称性*が裏で働いていた。解の入れ替え全体は*置換群（対称群）*をなす。そして驚くべきことに、どんな抽象群も必ずある置換群の中にそっくり埋め込める。

== 3.2.1 対称群（全単射の群）

#thm-box(
  id: "v1-c03-s02-thm-perm-group",
  num: "3.2.1",
  title: "全単射の集合 S(X) は群をなす",
)[
  任意の集合 $X$ に対して、$X$ から自分自身への全単射全体の集合 $S(X) := { f : X -> X mid(|) f "は全単射" }$ は、写像の合成を演算・恒等写像 $op("id")_X$ を単位元・逆写像 $f^(-1)$ を逆元として*群*をなす。とくに $X = {1, 2, dots, n}$ のとき $S_n$ と記し、*対称群*という。
]

#proof4(
  id: "v1-c03-s02-thm-perm-group",
  title: "定理 3.2.1（対称群の構成）",
  intuition: [
    第 1 章 1.1 で既に「全単射の合成は全単射」「結合律」「恒等写像」「両側逆写像の存在」を証明済みなので、並べるだけでそのまま群の公理が完成する。
  ],
  standard: [
    - *閉性*：定理 1.1.14 (3) より $sigma, tau in S(X)$ なら $sigma compose tau in S(X)$。
    - *結合律・単位元律*：命題 1.1.9 より成立。
    - *逆元*：定理 1.1.15 より各 $sigma in S(X)$ には両側逆写像 $sigma^(-1)$ が存在し、それ自身も全単射なので $S(X)$ に属する。
  ],
  detailed: [
    `Perm X` を部分型 `{ f : X → X // Bijective f }` とし、結合律と左右の単位元律はいずれも `rfl` で閉じる。逆元は `Classical.choose` により取り出し、`Perm.ext` と `choose_spec` で `inv_mul` と `mul_inv` を検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c03-s02-thm-perm-group",
)

#example-box(
  id: "v1-c03-s02-ex-cubic-disc",
  num: "3.2.1'",
  title: "3 次方程式の解の置換と差積 Δ",
)[
  3 次方程式の 3 つの解 $alpha_1, alpha_2, alpha_3$ に対し、差積
  $ Delta := (alpha_1 - alpha_2)(alpha_1 - alpha_3)(alpha_2 - alpha_3) $
  を考える。$S_3$ の互換（例：$(1 2)$）を施すと $Delta |-> -Delta$ と符号が反転し、3 巡回置換（例：$(1 2 3)$）を施すと $Delta |-> +Delta$ と不変である。したがって $Delta^2$（*判別式*）は $S_3$ 全体で不変であり係数だけで書ける。これこそ $A_3 ⊴ S_3$ が 3 次方程式の解法に平方根（$Delta = sqrt(D)$）を出現させる理由である。
]

== 3.2.2 ケーリーの定理

#thm-box(
  id: "v1-c03-s02-thm-cayley",
  num: "3.2.2",
  title: "ケーリーの定理（Cayley's Theorem）",
)[
  任意の群 $G$ は、対称群 $S(G)$ の部分群に同型である。すなわち、単射群準同型 $phi : G -> S(G)$ が存在する。とくに位数 $n$ の有限群はすべて $S_n$ の部分群に埋め込める。
]

#proof4(
  id: "v1-c03-s02-thm-cayley",
  title: "定理 3.2.2（ケーリーの定理）",
  intuition: [
    各元 $g in G$ に「左から $g$ を掛ける操作」$L_g : x |-> g x$ を対応させると、$L_g$ は逆操作 $L_(g^(-1))$ を持つので全単射（$S(G)$ の元）であり、$L_(a b) = L_a compose L_b$ かつ $L_g = op("id") ==> g = L_g (e) = e$ から単射準同型になる！
  ],
  standard: [
    各 $g in G$ に対し $L_g : G -> G, L_g(x) := g x$ を定める。$L_(g^(-1))$ が両側逆写像なので $L_g in S(G)$。写像 $phi : G -> S(G), g |-> L_g$ は、任意の $a, b, x in G$ に対し
    $ L_(a b)(x) = (a b) x = a (b x) = (L_a compose L_b)(x) $
    より群準同型である。また $g in ker(phi)$ なら $L_g = op("id")_G$、$x = e$ を代入して $g = g e = L_g(e) = e$。命題 2.5.3 (2) より $phi$ は単射であり、第 1 準同型定理から $G tilde.equiv op("Im")(phi) <= S(G)$ を得る。
  ],
  detailed: [
    `leftRegularPerm g` が全単射であることを `thm_bijective_iff_exists_inverse` と `g⁻¹ * ·` で検証し、`φ.map_mul` を結合律 `gmul_assoc` で示す。単射性は `prop_hom_injective_iff_ker_trivial` により `g = g * e = e` で 2 行で閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c03-s02-thm-cayley",
  lean-note: [
    抽象的な群論の公理が、元を並べ替える「対称群の部分群」という具体的な概念と完全に同じ広がりを持つことが保証される！
  ],
)

#example-box(
  id: "v1-c03-s02-ex-cayley",
  num: "3.2.2'",
  title: "ケーリーの定理の具体例：ℤ/3ℤ ↪ S₃ と V₄ ↪ S₄",
)[
  - *$(ZZ \/ 3 ZZ, +)$*：元を ${0, 1, 2}$ と番号づけると、$+1$ の左移動は $0 |-> 1 |-> 2 |-> 0$ すなわち $(0 1 2)$、$+2$ は $(0 2 1)$ となり、$ZZ \/ 3 ZZ$ は $S_3$ の部分群 $A_3 = {e, (0 1 2), (0 2 1)}$ として実現される。
  - *クラインの四元群 $V_4 = {e, a, b, c}$*：元を ${1, 2, 3, 4}$ に対応させると、$L_a = (1 2)(3 4)$, $L_b = (1 3)(2 4)$, $L_c = (1 4)(2 3)$ となり、$S_4$ の正規部分群 $V_4 ⊴ S_4$ として実現される。
]

#diagram-box(
  id: "v1-c03-s02-fig-cayley-embed",
  num: "3.2.1",
  title: "ケイリーの定理：G ↪ S(G)",
  file: "v1-c03-s02-fig-cayley-embed.svg",
  caption: [任意の抽象群 $G$ は左移動写像 $g mapsto L_g$ によって、自分自身の上の置換群 $S(G)$ へ単射準同型で埋め込める。],
)

== 発展コラム

#column-box(
  id: "v1-c03-s02-col-galois",
  kind: "galois",
  title: "歴史的逆転：対称群から抽象群へ",
)[
  歴史上、最初に現れたのは $S_n$（方程式の解の置換）であり、その後にケイリー（1854 年）らが「結合律・単位元・逆元」という抽象的な群の公理を抽出した。ケーリーの定理は、その抽象化によって*何も失われず、むしろ見通しが圧倒的に良くなった*ことを保証する定理である。
]

#column-box(
  id: "v1-c03-s02-col-category",
  kind: "category",
  title: "米田の補題の 1 対象版としてのケーリーの定理",
)[
  群 $G$ を 1 対象の圏とみなしたとき、$G$ の各元を「左から合成する関手 $op("Hom")(-, *)$ 上の自己同型」に送る対応がまさに米田埋め込み（Yoneda embedding）である。つまりケーリーの定理は、圏論の最重要定理*米田の補題*の特別な場合にほかならない！
]

== 演習問題

#exercise-box(
  id: "v1-c03-s02-exer-right-regular",
  num: "3.2.1",
  title: "右移動はなぜ逆元を挟むのか",
  problem: [
    $R_g(x) := x g^(-1)$ と定めるとき、$g |-> R_g$ が群準同型 $G -> S(G)$ になることを示せ（$x |-> x g$ ではどうなるか？）。
  ],
  hint: [
    $R_(a b)(x) = x (a b)^(-1) = x b^(-1) a^(-1)$ を $R_a (R_b (x))$ と比べよ。
  ],
  solution: [
    $ R_(a b)(x) & = x (a b)^(-1) = (x b^(-1)) a^(-1) \
               & = R_a (R_b (x)) = (R_a compose R_b)(x) $ より準同型。一方 $x |-> x g$ とすると $(x a) b = x (a b)$ となり積の順序が逆（反準同型）になってしまう。
  ],
)

#exercise-box(
  id: "v1-c03-s02-exer-smaller-embed",
  num: "3.2.2",
  title: "より小さい対称群への埋め込み",
  problem: [
    $S_3$ は位数 $6$ だが $S_6$ よりずっと小さい $S_3$ 自身に埋め込める。一般に対称群 $S_n$ 以外の例として、正 4 角形の対称群 $D_4$（位数 8）が $S_4$ に埋め込める理由を説明せよ。
  ],
  hint: [
    $D_4$ の各対称操作が「4 つの頂点の入れ替え」を引き起こす。
  ],
  solution: [
    正方形の 4 頂点のラベルを ${1, 2, 3, 4}$ とすると、$D_4$ の各合同変換は 4 頂点の置換を与える準同型 $D_4 -> S_4$ を定める。すべての頂点を固定する正方形の合同変換は恒等変換のみなので核は自明であり、$D_4 arrow.hook S_4$ が得られる。
  ],
)

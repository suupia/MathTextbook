#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch03_Sec03_GroupProperties.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第3章 群を学ぶ理由",
  title: "3.3 群のどのような性質を調べるか",
  summary: "第 4 章の群論の本編へ進むための見取り図。「中心と内部自己同型群 Inn(G) ≅ G/Z(G)」、そして群の「素数」にあたる単純群の準同型二分法を 4 層証明で学びます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (2/2)", "第3章 完結"),
)

ある群 $G$ を理解するとき、数学者は次の 4 つの指標をまず調べる：
1. *位数と元の位数分布*（$|G|$, 各元の位数、$p$ 群か？）
2. *可換性の度合い*（中心 $Z(G)$、内部自己同型群 $op("Inn")(G)$、交換子群 $[G, G]$）
3. *分解可能性*（正規部分群があるか？ 単純群か？ 可解群か？）
4. *作用と表現*（集合 $X$ やベクトル空間への準同型 $G -> S(X)$, $G -> op("GL")(V)$）

== 3.3.1 中心と内部自己同型群

#def-box(
  id: "v1-c03-s03-def-aut-inn-center",
  num: "3.3.1",
  title: "自己同型群 Aut(G)・中心 Z(G)・内部自己同型群 Inn(G)",
)[
  群 $G$ から自分自身への群同型全体 $op("Aut")(G)$ は、写像の合成に関して群をなす（*自己同型群*）。各 $g in G$ に対し共役写像 $op("Ad")_g : x |-> g x g^(-1)$ は $op("Aut")(G)$ の元であり、写像 $op("Ad") : G -> op("Aut")(G)$ は群準同型になる。その像 $op("Inn")(G) := op("Im")(op("Ad"))$ を*内部自己同型群*という。
]

#prop-box(
  id: "v1-c03-s03-prop-inner-aut",
  num: "3.3.2",
  title: "Inn(G) ≅ G/Z(G)",
)[
  任意の群 $G$ に対して、$ker(op("Ad")) = Z(G)$ が成り立ち、第 1 準同型定理から
  $ G \/ Z(G) tilde.equiv op("Inn")(G) $
  である。
]

#proof4(
  id: "v1-c03-s03-prop-inner-aut",
  title: "命題 3.3.2（Inn(G) ≅ G/Z(G)）",
  intuition: [
    共役 $x |-> g x g^(-1)$ が「何もしない（恒等写像）」となる条件 $g x g^(-1) = x$ は、$g x = x g$ すなわち $g in Z(G)$ そのもの！したがって中心で割れば内部自己同型群に一致する。
  ],
  standard: [
    $
      z in ker(op("Ad")) & <==> forall g in G, z g z^(-1) = g \
                         & <==> forall g in G, z g = g z \
                         & <==> z in Z(G).
    $
    よって $ker(op("Ad")) = Z(G)$。第 1 準同型定理（定理 2.10.1 (2)）を $op("Ad") : G -> op("Aut")(G)$ に適用すると、$G \/ Z(G) tilde.equiv op("Im")(op("Ad")) = op("Inn")(G)$ が得られる。
  ],
  detailed: [
    `Aut G` に群インスタンスを与え、`conjAut g` が自己同型であること、`conjHom` が準同型であることを検証した上で、`prop_conjHom_ker_eq_center` と `thm_first_iso (conjHom G)` を呼ぶだけで完結する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c03-s03-prop-inner-aut",
)

#example-box(
  id: "v1-c03-s03-ex-inner-aut",
  num: "3.3.2'",
  title: "Inn(G) ≅ G/Z(G) の具体例：S₃ と Q₈",
)[
  - *$S_3$*：中心は $Z(S_3) = {e}$ なので $op("Inn")(S_3) tilde.equiv S_3 \/ {e} tilde.equiv S_3$（実は $op("Aut")(S_3) = op("Inn")(S_3) tilde.equiv S_3$）。
  - *四元数群 $Q_8 = {plus.minus 1, plus.minus i, plus.minus j, plus.minus k}$*：中心は $Z(Q_8) = {1, -1}$ なので
    $
      op("Inn")(Q_8) tilde.equiv Q_8 \/ {plus.minus 1} tilde.equiv ZZ \/ 2 ZZ times ZZ \/ 2 ZZ
    $
    （クラインの四元群）。
]

== 3.3.2 単純群：群の「素数」

#def-box(
  id: "v1-c03-s03-def-simple",
  num: "3.3.3",
  title: "単純群（Simple Group）",
)[
  非自明な群 $G eq.not {e}$ の正規部分群が ${e}$ と $G$ 自身だけであるとき、$G$ を*単純群*（simple group）という。
]

#thm-box(
  id: "v1-c03-s03-thm-simple-hom-dichotomy",
  num: "3.3.4",
  title: "単純群からの準同型の二分法",
)[
  $G$ が単純群ならば、任意の群 $H$ と任意の群準同型 $phi : G -> H$ について、
  - $phi$ は自明な準同型（$forall x in G, phi(x) = e_H$）であるか、
  - $phi$ は単射である
  のいずれか一方が必ず成り立つ。
]

#proof4(
  id: "v1-c03-s03-thm-simple-hom-dichotomy",
  title: "定理 3.3.4（単純群の準同型二分法）",
  intuition: [
    $ker(phi)$ は常に $G$ の正規部分群なので、単純群では $ker(phi) = G$（自明な準同型）か $ker(phi) = {e}$（単射）の 2 択しかない。
  ],
  standard: [
    定理 2.8.3 (3) より $ker(phi) ⊴ G$。$G$ は単純群なので $ker(phi) = {e}$ または $ker(phi) = G$。前者のとき命題 2.5.3 (2) より $phi$ は単射、後者のときすべての $x in G$ で $phi(x) = e_H$ である。
  ],
  detailed: [
    `hS.2 φ.ker (thm_ker_isNormal φ)` で 2 通りに場合分けし、`inl` 側には `prop_hom_injective_iff_ker_trivial` を適用、`inr` 側は定義そのままで `Or.inl hall` となる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c03-s03-thm-simple-hom-dichotomy",
)

#example-box(
  id: "v1-c03-s03-ex-simple",
  num: "3.3.4'",
  title: "単純群と非単純群の具体例",
)[
  - *可換な単純群*：素数 $p$ に対する巡回群 $ZZ \/ p ZZ$（ラグランジュの定理より部分群が ${0}$ と全体のみ）。
  - *最小の非可換単純群*：交代群 $A_5$（位数 $60$、4.9 節で証明！）。たとえば $A_5$ から位数 $60$ 未満の任意の群（$S_4$ など）への準同型は、単射になり得ないため定理 3.3.4 より必ず自明な準同型になる。
  - *非単純群*：$S_3$ は非自明な正規部分群 $A_3$ を持ち、実際 $op("sgn") : S_3 -> {plus.minus 1}$ は自明でも単射でもない。
]

#diagram-box(
  id: "v1-c03-s03-fig-inn-simple",
  num: "3.3.1",
  title: "Inn(G) ≅ G/Z(G) と単純群の準同型二分法",
  file: "v1-c03-s03-fig-inn-simple.svg",
  caption: [左：共役作用 c : G → Aut(G) に第 1 準同型定理を適用すると Inn(G) ≅ G/Z(G)。右：単純群を始域とする準同型は単射か自明写像の二択しかない。],
)

== 発展コラム

#column-box(
  id: "v1-c03-s03-col-galois",
  kind: "galois",
  title: "可換な単純群だけで組めるか？それがガロアの問い",
)[
  すべての有限群は、単純群を「正規部分群と商群」で積み上げて作られている（ジョルダン・ヘルダーの定理）。その構成要素に*非可換な単純群 $A_5$* が混ざってしまうことこそが、5 次方程式がべき根で解けない真の理由である。
]

#column-box(
  id: "v1-c03-s03-col-category",
  kind: "category",
  title: "共役作用の関手性（内部自己同型）",
)[
  $op("Ad") : G -> op("Aut")(G)$ は、$G$ が自分自身に共役によって作用する姿である。第 4 章 4.1 節では、これを一般の集合 $X$ への作用 $G -> S(X)$ に広げ、シローの定理や正多面体群の分類へと一気に駆け上がる。
]

== 演習問題

#exercise-box(
  id: "v1-c03-s03-exer-inn-trivial",
  num: "3.3.1",
  title: "Inn(G) が自明になる条件",
  problem: [
    $op("Inn")(G) = {op("id")_G}$ であるための必要十分条件が「$G$ がアーベル群であること」であることを示せ。
  ],
  hint: [
    命題 3.3.2 より $G \/ Z(G) tilde.equiv op("Inn")(G)$。
  ],
  solution: [
    $
      op("Inn")(G) text("が自明") & <==> G \/ Z(G) text("が自明") \
                                  & <==> Z(G) = G \
                                  & <==> forall g, x in G, g x = x g,
    $
    すなわち $G$ がアーベル群であること。
  ],
)

#exercise-box(
  id: "v1-c03-s03-exer-simple-hom-a5",
  num: "3.3.2",
  title: "A₅ から S₄ への準同型はすべて自明",
  problem: [
    $A_5$ が位数 60 の単純群であることを認めて、群準同型 $phi : A_5 -> S_4$ は自明な準同型（$phi(x) = e$）に限ることを示せ。
  ],
  hint: [
    定理 3.3.4 と $|A_5| = 60 > 24 = |S_4|$ を使う。
  ],
  solution: [
    定理 3.3.4 より $phi$ は自明か単射である。もし単射なら $|A_5| <= |S_4|$ となるが、$60 > 24$ なので矛盾。したがって $phi$ は自明な準同型のみである。
  ],
)

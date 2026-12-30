#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec05_Homomorphism.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.5 準同型と同型",
  summary: "群の構造を保つ写像「群準同型」と、同じ群構造を見分ける「群同型」。単位元・逆元・冪の保存、核 ker と像 Im の部分群性、単射判定条件、同型の逆写像と合成を 4 層証明で学びます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.5"),
)

集合のあいだの関係が写像だったように、群のあいだの関係は演算を保つ写像、すなわち*準同型*（homomorphism）である。

== 2.5.1 群準同型と基本保存則

#def-box(
  id: "v1-c02-s05-def-hom-iso",
  num: "2.5.1",
  title: "群準同型・核・像・群同型",
)[
  群 $G, H$ のあいだの写像 $phi : G -> H$ が
  $ forall a, b in G, quad phi(a b) = phi(a) phi(b) $
  を満たすとき、$phi$ を*群準同型*（group homomorphism）という。
  - *核（kernel）*：$ker(phi) := { x in G mid(|) phi(x) = e_H } subset.eq G$。
  - *像（image）*：$op("Im")(phi) := { phi(x) mid(|) x in G } subset.eq H$。
  - *群同型（isomorphism）*：全単射である群準同型。同型が存在するとき $G tilde.equiv H$ と書く。
]

#example-box(
  id: "v1-c02-s05-ex-homs",
  num: "2.5.1'",
  title: "群準同型の具体例（核と像）",
)[
  - *指数写像*：$exp : (RR, +) -> (RR^(times), dot)$ は $exp(x + y) = exp(x) exp(y)$ より準同型。$ker(exp) = {0}$ より単射、像は $RR_(>0)$ なので $(RR, +) tilde.equiv (RR_(>0), dot)$（同型）。
  - *剰余写像*：$pi_m : (ZZ, +) -> (ZZ \/ m ZZ, +), n |-> [n]_m$ は全射準同型で、$ker(pi_m) = m ZZ$。
  - *絶対値*：$|\cdot| : (CC^(times), dot) -> (RR_(>0), dot)$ は全射準同型で、$ker(|\cdot|) = S^1$（単位円周）。
]

#prop-box(
  id: "v1-c02-s05-prop-hom-unit-inv",
  num: "2.5.2",
  title: "単位元・逆元・冪の保存",
)[
  群準同型 $phi : G -> H$ に対して、次が自動的に成り立つ。
  1. $phi(e_G) = e_H$
  2. $forall a in G, phi(a^(-1)) = phi(a)^(-1)$
  3. $forall a in G, forall n in NN, phi(a^n) = phi(a)^n$
]

#proof4(
  id: "v1-c02-s05-prop-hom-unit-inv",
  title: "命題 2.5.2（単位元・逆元・冪の保存）",
  intuition: [
    演算を保つ条件 $phi(a b) = phi(a) phi(b)$ を 1 つ仮定するだけで、$phi(e) phi(e) = phi(e) e$ から単位元が、$phi(a) phi(a^(-1)) = e$ から逆元が自動で保存される。
  ],
  standard: [
    (1) $phi(e_G) phi(e_G) = phi(e_G e_G) = phi(e_G) = phi(e_G) e_H$。左簡約律（命題 2.1.3 (3)）より $phi(e_G) = e_H$。
    (2) $phi(a) phi(a^(-1)) = phi(a a^(-1)) = phi(e_G) = e_H$。逆元の一意性より $phi(a^(-1)) = phi(a)^(-1)$。
    (3) $n = 0$ は (1) そのもの。$n = k + 1$ なら $phi(a^(k+1)) = phi(a^k a) = phi(a^k) phi(a) = phi(a)^k phi(a) = phi(a)^(k+1)$。
  ],
  detailed: [
    `prop_hom_map_one`、`prop_hom_map_inv`、`prop_hom_map_npow` の 3 定理とも、2.1 節の基本補題（`prop_mul_left_cancel`, `prop_inv_unique`）を 1 回ずつ呼ぶだけの簡潔な構成的証明である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s05-prop-hom-unit-inv",
)

== 2.5.2 核・像と単射判定

#prop-box(
  id: "v1-c02-s05-prop-ker-im-subgroup",
  num: "2.5.3",
  title: "核と像の部分群性・単射性の判定",
)[
  群準同型 $phi : G -> H$ に対して、次が成り立つ。
  1. $ker(phi)$ は $G$ の部分群であり、$op("Im")(phi)$ は $H$ の部分群である。
  2. $phi$ が単射であるための必要十分条件は $ker(phi) = {e_G}$ である。
]

#proof4(
  id: "v1-c02-s05-prop-ker-im-subgroup",
  title: "命題 2.5.3（核・像と単射判定）",
  intuition: [
    一般の写像で単射を示すには $phi(x) = phi(y) ==> x = y$ と 2 元を比べる必要があるが、群準同型なら「$phi(x) = e$ となる元は $e$ だけか」の 1 元チェックで済む！
  ],
  standard: [
    (1) $phi(e) = e$ より $e in ker(phi)$。$a, b in ker(phi)$ なら $phi(a b) = phi(a) phi(b) = e e = e$、$phi(a^(-1)) = phi(a)^(-1) = e^(-1) = e$ なので $ker(phi) <= G$。像 $op("Im")(phi) <= H$ も命題 2.5.2 から同様に確かめられる。

    (2) ($==>$) $x in ker(phi)$ なら $phi(x) = e_H = phi(e_G)$。単射性より $x = e_G$。

    ($<==$) $phi(x) = phi(y)$ とする。すると $phi(x^(-1) y) = phi(x)^(-1) phi(y) = e_H$ より $x^(-1) y in ker(phi) = {e_G}$。したがって $x^(-1) y = e_G$、両辺に左から $x$ を掛けて $x = y$ を得る。
  ],
  detailed: [
    Lean 4 では `GroupHom.ker` と `GroupHom.im` を `Subgroup` 構造体として直接定義している。`prop_hom_injective_iff_ker_trivial` では、`x⁻¹ * y ∈ ker` を `rw [φ.map_mul, prop_hom_map_inv, hxy, inv_gmul]` で示し、最後に `x = x * (x⁻¹ * y) = y` で閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s05-prop-ker-im-subgroup",
)

== 2.5.3 同型の合成と逆同型

#prop-box(
  id: "v1-c02-s05-prop-iso-inv-comp",
  num: "2.5.4",
  title: "群同型の合成と逆写像の準同型性",
)[
  1. 群同型 $phi : G -> H$ と $psi : H -> K$ の合成 $psi compose phi : G -> K$ も群同型である。
  2. 群同型 $phi : G -> H$ の逆写像 $phi^(-1) : H -> G$ もまた群同型である。
]

#proof4(
  id: "v1-c02-s05-prop-iso-inv-comp",
  title: "命題 2.5.4（同型の合成と逆同型）",
  intuition: [
    全単射の合成は全単射、逆写像も全単射であることは第 1 章で済んでいる。あとは逆写像 $g$ が演算を保つことを $phi(g(y_1 y_2)) = y_1 y_2 = phi(g(y_1) g(y_2))$ から $phi$ の単射性で導くだけである。
  ],
  standard: [
    (1) $psi compose phi$ は準同型かつ全単射（定理 1.1.14 (3)）なので群同型。
    (2) $phi$ の両側逆写像を $g : H -> G$ とする（定理 1.1.15）。任意の $y_1, y_2 in H$ に対し
    $
      phi(g(y_1 y_2)) = y_1 y_2 = phi(g(y_1)) phi(g(y_2)) = phi(g(y_1) g(y_2)).
    $
    $phi$ は単射なので $g(y_1 y_2) = g(y_1) g(y_2)$。よって $g$ は準同型かつ全単射、すなわち群同型である。
  ],
  detailed: [
    `prop_iso_comp` では Lean の暗黙引数解決を明確にするため `@thm_bijective_comp G H K φ.toFun ψ.toFun hφ hψ` を用いる。`prop_iso_exists_inv_hom` では `thm_bijective_iff_exists_inverse` から `g` を取得し、`map_mul` を `hiso.1`（単射性）で閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s05-prop-iso-inv-comp",
)

#example-box(
  id: "v1-c02-s05-ex-iso-vs-noniso",
  num: "2.5.4'",
  title: "同型な群の例と同型でない群の例",
)[
  - *同型*：写像
    $
      f : (ZZ \/ 4 ZZ, +) -> chevron.l i chevron.r = {1, i, -1, -i} subset CC^(times), quad [k] |-> i^k
    $
    は全単射な群準同型なので $ZZ \/ 4 ZZ tilde.equiv chevron.l i chevron.r$。
  - *非同型*：$(QQ, +)$ と $(QQ^(times), dot)$ は同型でない（$(QQ^(times), dot)$ には位数 2 の元 $-1$ があるが、$(QQ, +)$ には $x + x = 0$ を満たす非零元が存在しない）。
]

#diagram-box(
  id: "v1-c02-s05-fig-hom-ker-im",
  num: "2.5.1",
  title: "群準同型の核・剰余類ファイバー・像",
  file: "v1-c02-s05-fig-hom-ker-im.svg",
  caption: [準同型 φ : G → H によって単位元へ潰れる部分が核 ker(φ)。各元の逆像（ファイバー）は ker(φ) の剰余類になり、像 Im(φ) は H の部分群をなす。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s05-col-galois",
  kind: "galois",
  title: "対称群への準同型と自己同型群 Aut(G)",
)[
  $G$ から自分自身への群同型全体 $op("Aut")(G)$ は、命題 2.5.4 より合成に関して群をなす。また指数写像 $exp : (RR, +) -> (RR_(>0), dot)$ や行列式 $det : op("GL")_n (RR) -> RR^(times)$、符号 $op("sgn") : S_n -> {plus.minus 1}$ はすべて典型的な群準同型であり、とくに $ker(op("sgn")) = A_n$（交代群）は 5 次方程式の不解性に直結する！
]

#column-box(
  id: "v1-c02-s05-col-category",
  kind: "category",
  title: "群の圏 Grp",
)[
  群を対象、群準同型を射とすると、*群の圏 $bold("Grp")$* ができる。命題 2.5.4 (2) が示しているのは、「$bold("Grp")$ における同型射は、まさに基礎集合において全単射である準同型と一致する」という重要な事実である。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s05-exer-det-ker",
  num: "2.5.1",
  title: "行列式準同型の核と像",
  problem: [
    $det : op("GL")_n (RR) -> RR^(times)$ が群準同型であることを確認し、その核と像を求めよ。
  ],
  hint: [
    $det(A B) = det(A) det(B)$ を使う。
  ],
  solution: [
    $det(A B) = det(A) det(B)$ より $det$ は群準同型。核は $ker(det) = { A in op("GL")_n (RR) mid(|) det A = 1 } = op("SL")_n (RR)$（特殊線形群）。任意の $c in RR^(times)$ に対し対角行列 $op("diag")(c, 1, dots, 1)$ の行列式は $c$ なので像は $RR^(times)$ 全体である。
  ],
)

#exercise-box(
  id: "v1-c02-s05-exer-abelian-inv",
  num: "2.5.2",
  title: "x ↦ x⁻¹ が準同型になる条件",
  problem: [
    群 $G$ において、写像 $phi : G -> G, phi(x) = x^(-1)$ が群準同型であるための必要十分条件が「$G$ がアーベル群であること」であることを示せ。
  ],
  hint: [
    $(a b)^(-1) = b^(-1) a^(-1)$ と $a^(-1) b^(-1)$ を比べる。
  ],
  solution: [
    $
      phi text("が準同型") & <==> forall a, b, (a b)^(-1) = a^(-1) b^(-1) \
                           & <==> forall a, b, b^(-1) a^(-1) = a^(-1) b^(-1).
    $
    両辺の逆元をとれば $a b = b a$ と同値である。
  ],
)

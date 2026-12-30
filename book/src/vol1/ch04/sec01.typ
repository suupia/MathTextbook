#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec01_GroupAction.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.1 群の作用と軌道・安定化群定理",
  summary: "群を集合の「対称性の変換群」として具体的に動かす枠組み（群作用）を定式化し、軌道・安定化群定理と類等式の基礎を確立します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第4章 4.1"),
)

第2章・第3章で群の公理と準同型を学んだ。ここから先は、群を「何かの対象（集合・図形・多項式の根・群自身）に作用させて」その内部構造を丸裸にする強力な道具――*群の作用*――を導入する。

== 4.1.1 群作用と準同型 $G -> S(X)$ の対応

#def-box(
  id: "v1-c04-s01-def-action",
  num: "4.1.1",
  title: "群の集合への（左）作用",
)[
  群 $G$ と集合 $X$ が与えられたとき、写像 $G times X -> X$, $(g, x) mapsto g dot.op x$ が次を満たすとき、これを $G$ の $X$ への*（左）作用*という。
  1. $forall x in X$, $e dot.op x = x$.
  2. $forall g_1, g_2 in G, forall x in X$, $(g_1 g_2) dot.op x = g_1 dot.op (g_2 dot.op x)$.
]

#thm-box(
  id: "v1-c04-s01-prop-action-equiv-hom",
  num: "4.1.2",
  title: "群作用と置換表現の 1 対 1 対応",
)[
  群 $G$ の集合 $X$ への左作用の全体と、群準同型 $phi : G -> S(X)$（ここで $S(X) = op("Perm")(X)$ は $X$ の全単射全体が成す群）の全体との間には、自然な*全単射*が存在する。
  具体的には、作用 $dot.op$ に対して $phi(g)(x) = g dot.op x$ を対応させる。
]

#proof4(
  id: "v1-c04-s01-prop-action-equiv-hom",
  title: "命題 4.1.2（作用と準同型の対応）",
  intuition: [
    「各 $g in G$ が $X$ をどう動かすか」をひとまとめにして関数 $phi(g) : X -> X$ と見なせば、結合則は写像の合成と一致し、逆元 $g^(-1)$ が逆写像を与える。
  ],
  standard: [
    作用が与えられたとき、$g in G$ ごとに $L_g (x) = g dot.op x$ とおくと、$L_(g^(-1)) (L_g (x)) = (g^(-1) g) dot.op x = e dot.op x = x$ および $L_g (L_(g^(-1)) (x)) = x$ より $L_g in S(X)$。また $L_(a b)(x) = (a b) dot.op x = a dot.op (b dot.op x) = (L_a compose L_b)(x)$ なので $g mapsto L_g$ は群準同型 $G -> S(X)$ である。

    逆に準同型 $phi : G -> S(X)$ が与えられれば $g dot.op x := phi(g)(x)$ と定める。$phi(e) = op("id")_X$ より単位元公理、$phi(a b) = phi(a) compose phi(b)$ より結合公理が成り立つ。この 2 つの対応は互いに逆である。
  ],
  detailed: [
    `actionToHom` が `Perm X` に値を取ることは `thm_bijective_iff_exists_inverse` により `fun x => act.smul g⁻¹ x` を両側逆写像として構成して示す。逆向き `homToAction` は `prop_hom_map_one` と `φ.map_mul` を適用するだけで閉じる。合成が恒等写像になることは、`cases act`（構造体の分解）および `GroupHom.ext` / `Perm.ext` の関数外延性から即座に得られる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s01-prop-action-equiv-hom",
)

#example-box(
  id: "v1-c04-s01-ex-d4-square",
  num: "4.1.2'",
  title: "正方形の対称群 D₄ の頂点への作用",
)[
  二面体群 $D_4 = chevron.l r, s mid(bar) r^4 = s^2 = e, s r s = r^(-1) chevron.r$（位数 $8$）は正方形の 4 頂点 $X = {1, 2, 3, 4}$ に自然に作用する。定理 4.1.2 による準同型 $phi : D_4 -> S_4$ は $r mapsto (1 thin 2 thin 3 thin 4)$, $s mapsto (1 thin 4)(2 thin 3)$ で定まり、単射であるため $D_4$ は $S_4$ の位数 $8$ の部分群として実現される。
]

== 4.1.2 軌道・安定化群定理

#def-box(
  id: "v1-c04-s01-def-orbit-stab",
  num: "4.1.3",
  title: "軌道・安定化群・不動点",
)[
  群 $G$ が集合 $X$ に作用するとき、$x in X$ に対して次を定める。
  - *軌道*：$G dot.op x = { g dot.op x mid(bar) g in G } subset.eq X$。
  - *安定化群*：$G_x = { g in G mid(bar) g dot.op x = x } lt.eq G$。
  - *不動点集合*：$X^G = { x in X mid(bar) forall g in G, g dot.op x = x }$。
]

#thm-box(
  id: "v1-c04-s01-thm-orbit-stabilizer",
  num: "4.1.4",
  title: "軌道・安定化群定理",
)[
  群 $G$ が集合 $X$ に作用するとき、任意の $x in X$ に対して左剰余類集合 $G \/ G_x$ と軌道 $G dot.op x$ の間には全単射が存在する：
  $ G \/ G_x tilde.equiv G dot.op x. $
  とくに $G$ が有限群ならば
  $ |G| = |G dot.op x| dot.op |G_x| $
  であり、軌道の大きさ $|G dot.op x|$ は $|G|$ を割り切る。
]

#proof4(
  id: "v1-c04-s01-thm-orbit-stabilizer",
  title: "定理 4.1.4（軌道・安定化群定理）",
  intuition: [
    $x$ を同じ点 $y = g dot.op x$ へ送る元 $g$ たちは、まさに $G_x$ の左剰余類 $g G_x$ 1 つ分ずつにまとまる。したがって「行先の個数 = 剰余類の個数」になる。
  ],
  standard: [
    写像 $f : G \/ G_x -> G dot.op x$ を $f(g G_x) = g dot.op x$ で定める。

    *Well-defined 性*：
    $
      g_1 G_x = g_2 G_x & <==> g_1^(-1) g_2 in G_x \
                        & <==> (g_1^(-1) g_2) dot.op x = x \
                        & <==> g_1 dot.op x = g_2 dot.op x.
    $

    *単射性*：上の同値を右から左へたどれば、$g_1 dot.op x = g_2 dot.op x ==> g_1 G_x = g_2 G_x$。

    *全射性*：任意の $y in G dot.op x$ は定義より $y = g dot.op x$ と書けるので $f(g G_x) = y$。

    有限群の等式 $|G| = |G dot.op x| dot.op |G_x|$ はラグランジュの定理（$|G| = [G : G_x] |G_x|$）から直ちに従う。
  ],
  detailed: [
    Lean 4 では `Quotient.lift` で左剰余類商集合からの写像 `f` を構成し、`Quotient.inductionOn₂` で単射性を検証する。有限版 `thm_orbit_stabilizer_finite` では全単射の推移律 `prop_equipotent_trans` と既証の `thm_lagrange` を組み合わせて $n = k m$ と $m divides n$ を同時に導く。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s01-thm-orbit-stabilizer",
)

#example-box(
  id: "v1-c04-s01-ex-cube-rot",
  num: "4.1.4'",
  title: "立方体の回転群の位数（= 24）",
)[
  立方体の回転群 $O$ が 6 個の面 $F$ に作用する。どの面も他の面へ移せるので軌道は 1 つ（$|O dot.op f| = 6$）。ある 1 つの面を固定する回転はその面の中心を通る軸のまわりの $0 degree, 90 degree, 180 degree, 270 degree$ 回転の 4 個なので $|O_f| = 4$。定理 4.1.4 より
  $ |O| = 6 times 4 = 24. $
  同じ計算を頂点（$8 times 3 = 24$）や辺（$12 times 2 = 24$）で行っても同じ値が得られる。
]

== 4.1.3 共役作用と類等式の基礎

群 $G$ は自分自身に*共役作用* $(g, x) mapsto g x g^(-1)$ で作用する。このとき $x$ の安定化群を*中心化群* $C_G (x)$、軌道を*共役類* $op("Cl")(x)$、不動点集合を*中心* $Z(G)$ と呼ぶ。

#thm-box(
  id: "v1-c04-s01-thm-class-equation",
  num: "4.1.5",
  title: "中心化群・中心の特徴付けと類等式",
)[
  群 $G$ の共役作用 $(g, x) mapsto g x g^(-1)$ について次が成り立つ。
  1. $g in C_G (x) <==> g x = x g$。
  2. $x$ が共役作用の不動点であることと $x in Z(G)$（すべての $g in G$ と可換）は同値。
  3. 共役類と剰余類集合の間に全単射 $G \/ C_G (x) tilde.equiv op("Cl")(x)$ がある。

  とくに $G$ が有限群のとき、$Z(G)$ に属さない各共役類の代表元を $x_1, dots, x_r$ とすると、*類等式*
  $ |G| = |Z(G)| + sum_(i=1)^r [G : C_G (x_i)] $
  が成り立つ。
]

#proof4(
  id: "v1-c04-s01-thm-class-equation",
  title: "定理 4.1.5（共役作用と類等式）",
  intuition: [
    $G$ を共役類に分割すると、要素数 $1$ の共役類がちょうど中心 $Z(G)$ の元であり、残りの共役類の要素数はそれぞれ $[G : C_G (x_i)]$（$> 1$ かつ $|G|$ の約数）になる。
  ],
  standard: [
    (1) $g x g^(-1) = x$ の右から $g$ を掛ければ $g x = x g$、逆に $g x = x g$ の右から $g^(-1)$ を掛ければ $g x g^(-1) = x$。

    (2) $x$ が不動点であることは「すべての $g in G$ が $C_G (x)$ に属する」ことと同値であり、(1) により「すべての $g$ と $x$ が可換」に一致する。

    (3) 軌道・安定化群定理（定理 4.1.4）を共役作用に適用する。有限群では軌道が $G$ を互いに素に分割するため、1 元軌道（$= Z(G)$）と 2 元以上の軌道の要素数を足し合わせれば類等式が得られる。
  ],
  detailed: [
    Lean 4 では (1)–(3) を `thm_conj_stab_iff_comm`, `thm_conj_fixed_iff_center`, `thm_conj_class_equipotent` として証明し、有限版の類等式による剰余計算は 4.4 節の `thm_pgroup_fixed_mod`（$p$ 群の不動点合同式）で一般的な強帰納法として完全に形式化している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s01-thm-class-equation",
)

#example-box(
  id: "v1-c04-s01-ex-s3-class",
  num: "4.1.5'",
  title: "S₃ の共役類と類等式",
)[
  $S_3$（位数 $6$）の共役類は次の 3 つに分かれる。
  - ${e}$：大きさ $1$（中心 $Z(S_3) = {e}$）
  - ${(1 thin 2), (1 thin 3), (2 thin 3)}$：大きさ $3$（$C_(S_3)((1 thin 2)) = {e, (1 thin 2)}$、指数 $6\/2 = 3$）
  - ${(1 thin 2 thin 3), (1 thin 3 thin 2)}$：大きさ $2$（$C_(S_3)((1 thin 2 thin 3)) = A_3$、指数 $6\/3 = 2$）

  したがって類等式は $6 = 1 + 2 + 3$ とぴったり一致する。
]

#diagram-box(
  id: "v1-c04-s01-fig-orbit-stab",
  num: "4.1.1",
  title: "軌道分解と軌道–安定化群定理",
  file: "v1-c04-s01-fig-orbit-stab.svg",
  caption: [群作用により集合 X は互いに素な軌道に分割され、各軌道 G·x は左剰余類集合 G/Gₓ と自然に対応する。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s01-col-galois",
  kind: "galois",
  title: "ガロア群の多項式の根への作用",
)[
  体拡大 $L \/ K$ が既約多項式 $f(X) in K[X]$ の分解体であるとき、ガロア群 $op("Gal")(L\/K)$ は $f$ の根の集合に*推移的*に作用する。軌道・安定化群定理により $|op("Gal")(L\/K)|$ は根の個数 $deg(f)$ で割り切れ、さらにその作用が忠実であることから $op("Gal")(L\/K)$ は対称群 $S_n$ の部分群として捉えられる。
]

#column-box(
  id: "v1-c04-s01-col-category",
  kind: "category",
  title: "関手としての群作用（G-集合の圏）",
)[
  群 $G$ を対象が 1 つだけの圏 $bold("B") G$（射は $G$ の元、合成は群の積）と見なすと、$G$ の集合への左作用とはまさに共変関手 $F : bold("B") G -> bold("Set")$ のことに他ならない。自然変換は $G$-同変写像に対応する。
]

== 演習問題

#exercise-box(
  id: "v1-c04-s01-exer-reg-action",
  num: "4.1.1",
  title: "左正則作用の軌道と安定化群",
  problem: [
    群 $G$ が自分自身に左掛け算 $(g, x) mapsto g x$ で作用するとき、任意の $x in G$ の軌道 $G dot.op x$ と安定化群 $G_x$ を求めよ。
  ],
  hint: [
    $g x = x$ の両辺に右から $x^(-1)$ を掛ける。
  ],
  solution: [
    $g x = x <==> g = e$ より $G_x = {e}$。また任意の $y in G$ に対し $(y x^(-1)) x = y$ なので軌道は $G dot.op x = G$ 全体（推移的作用）。
  ],
)

#exercise-box(
  id: "v1-c04-s01-exer-d4-class",
  num: "4.1.2",
  title: "D₄ の類等式",
  problem: [
    二面体群 $D_4 = chevron.l r, s mid(bar) r^4 = s^2 = e, s r s = r^(-1) chevron.r$ の共役類をすべて求め、類等式 $8 = |Z(D_4)| + sum [D_4 : C_(D_4)(x_i)]$ を書き下せ。
  ],
  hint: [
    $s r s^(-1) = r^(-1)$ と $r s r^(-1) = r^2 s$ を使って各元の共役類を計算する。
  ],
  solution: [
    共役類は ${e}$, ${r^2}$, ${r, r^3}$, ${s, r^2 s}$, ${r s, r^3 s}$ の 5 つ。中心は $Z(D_4) = {e, r^2}$（位数 $2$）であり、類等式は $8 = 2 + 2 + 2 + 2$ である。
  ],
)

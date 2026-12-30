#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec09_DirectProduct.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.9 群の直積",
  summary: "小さな群を組み合わせて大きな群を作る「直積」。外部直積の普遍性、内部直積の同型定理（H ∩ K = {e}, HK = G, H, K ◁ G ⇒ G ≅ H × K）、および互いに素な位数の積の位数を 4 層証明で学びます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.9"),
)

剰余群が群を「割る」操作だとすれば、*直積*（direct product）は 2 つの群を「掛ける」操作である。

== 2.9.1 外部直積と普遍性

#def-box(
  id: "v1-c02-s09-def-direct-prod",
  num: "2.9.1",
  title: "群の直積と射影",
)[
  群 $G, H$ の直積集合 $G times H$ に、成分ごとの演算 $(g_1, h_1)(g_2, h_2) := (g_1 g_2, h_1 h_2)$ を入れると、単位元 $(e_G, e_H)$・逆元 $(g, h)^(-1) = (g^(-1), h^(-1))$ を持つ群になる。これを $G$ と $H$ の*（外部）直積群*という。また $p_1 : G times H -> G, (g, h) |-> g$ と $p_2 : G times H -> H, (g, h) |-> h$ を*射影準同型*という。
]

#thm-box(
  id: "v1-c02-s09-thm-direct-prod-universal",
  num: "2.9.2",
  title: "直積群の普遍性",
)[
  任意の群 $K$ と群準同型 $phi : K -> G$, $psi : K -> H$ に対して、
  $ p_1 compose chi = phi quad "かつ" quad p_2 compose chi = psi $
  を満たす群準同型 $chi : K -> G times H$ が*ただ 1 つ*存在する。
]

#proof4(
  id: "v1-c02-s09-thm-direct-prod-universal",
  title: "定理 2.9.2（直積群の普遍性）",
  intuition: [
    $K$ から $G times H$ への写像の条件は第 1 成分と第 2 成分に完全に分解されるため、$chi(k) = (phi(k), psi(k))$ の一択である。
  ],
  standard: [
    *存在*：$chi(k) := (phi(k), psi(k))$ と定めると、
    $
      chi(a b) & = (phi(a b), psi(a b)) \
               & = (phi(a) phi(b), psi(a) psi(b)) \
               & = chi(a) chi(b)
    $
    より群準同型であり、定義より $p_1 compose chi = phi, p_2 compose chi = psi$。
    *一意性*：$chi'$ も同じ 2 式を満たすなら、任意の $k in K$ について第 1 成分が $phi(k)$、第 2 成分が $psi(k)$ に一致するため $chi'(k) = chi(k)$。
  ],
  detailed: [
    Lean 4 では `GroupHom.ext` と `Prod.ext` により一意性を `congrFun (congrArg GroupHom.toFun h1) k` と `h2` で直接閉じる。存在側の2等式はどちらも定義的等号 `rfl` である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s09-thm-direct-prod-universal",
)

#example-box(
  id: "v1-c02-s09-ex-direct-prod-univ",
  num: "2.9.2'",
  title: "直積群の普遍性の具体例",
)[
  2 つの剰余準同型 $phi : ZZ -> ZZ \/ 2 ZZ, n |-> [n]_2$ と $psi : ZZ -> ZZ \/ 3 ZZ, n |-> [n]_3$ を与えると、普遍性により一意な準同型
  $ chi : ZZ -> ZZ \/ 2 ZZ times ZZ \/ 3 ZZ, quad n |-> ([n]_2, [n]_3) $
  が定まる。その核は $2 ZZ inter 3 ZZ = 6 ZZ$ であり、第 1 準同型定理（2.10 節）から $ZZ \/ 6 ZZ tilde.equiv ZZ \/ 2 ZZ times ZZ \/ 3 ZZ$（中国剰余定理）が直ちに従う。
]

== 2.9.2 内部直積の判定定理

#thm-box(
  id: "v1-c02-s09-thm-internal-direct-prod",
  num: "2.9.3",
  title: "内部直積の同型定理",
)[
  群 $G$ の 2 つの部分群 $H, K <= G$ が
  1. $H ⊴ G$ かつ $K ⊴ G$、
  2. $H inter K = {e}$、
  3. $G = H K$（すなわち $forall g in G, exists h in H, exists k in K, g = h k$）
  を満たすならば、$H$ と $K$ の元は互いに可換（$h k = k h$）であり、写像
  $ phi : H times K -> G, quad (h, k) |-> h k $
  は群同型である。
]

#proof4(
  id: "v1-c02-s09-thm-internal-direct-prod",
  title: "定理 2.9.3（内部直積）",
  intuition: [
    交換子 $[h, k] = h k h^(-1) k^(-1)$ は $H$ の正規性から $H$ に入り、$K$ の正規性から $K$ に入る。よって $H inter K = {e}$ から $h k = k h$ が従い、すると積写像 $(h, k) |-> h k$ が準同型・単射・全射のすべてを満たす！
  ],
  standard: [
    *可換性*：任意の $h in H, k in K$ に対し $c = h k h^(-1) k^(-1)$ を考える。$H ⊴ G$ より $k h^(-1) k^(-1) in H$ なので $c = h (k h^(-1) k^(-1)) in H$。同様に $K ⊴ G$ より $h k h^(-1) in K$ なので $c = (h k h^(-1)) k^(-1) in K$。よって $c in H inter K = {e}$ すなわち $h k = k h$。

    *準同型*：$h_2$ と $k_1$ の可換性より、
    $
      phi((h_1, k_1)(h_2, k_2)) & = h_1 h_2 k_1 k_2 \
                                & = h_1 k_1 h_2 k_2 \
                                & = phi(h_1, k_1) phi(h_2, k_2).
    $

    *単射・全射*：$h k = e$ なら $h = k^(-1) in H inter K = {e}$ より $h = e, k = e$ となり $ker(phi) = {(e, e)}$。全射性は条件 (3) そのものである。
  ],
  detailed: [
    Lean 4 証明では、`hcomm` を示した後で `φ : GroupHom (H.Elem × K.Elem) G` を構成し、`prop_hom_injective_iff_ker_trivial` によって単射性を核の自明性に帰着している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s09-thm-internal-direct-prod",
)

#example-box(
  id: "v1-c02-s09-ex-internal-direct-prod",
  num: "2.9.3'",
  title: "内部直積の具体例：ℤ/6ℤ と ℝ^×",
)[
  - *$(ZZ \/ 6 ZZ, +)$*：$H = {[0], [3]} tilde.equiv ZZ \/ 2 ZZ$, $K = {[0], [2], [4]} tilde.equiv ZZ \/ 3 ZZ$ はどちらも正規で $H inter K = {[0]}$、$H + K = ZZ \/ 6 ZZ$。よって $ZZ \/ 6 ZZ tilde.equiv H times K tilde.equiv ZZ \/ 2 ZZ times ZZ \/ 3 ZZ$。
  - *$(RR^(times), dot)$*：$H = {1, -1}$, $K = RR_(>0)$ とおくと $H inter K = {1}$, $H K = RR^(times)$ であり、$RR^(times) tilde.equiv {plus.minus 1} times RR_(>0)$。
  - *非例（$S_3$）*：$H = A_3$ は正規だが $K = {e, (1 2)}$ は正規でないため、$S_3$ は $H times K$ に同型ではない（実際 $S_3$ は非可換）。
]

== 2.9.3 直積の元の位数

#prop-box(
  id: "v1-c02-s09-prop-direct-prod-order",
  num: "2.9.4",
  title: "直積の元の冪と位数",
)[
  1. $(a, b)^k = (a^k, b^k)$（任意の $k in NN$）。
  2. $op("ord")(a) = m$, $op("ord")(b) = n$, $gcd(m, n) = 1$ ならば、$op("ord")(a, b) = m n$ である。
]

#proof4(
  id: "v1-c02-s09-prop-direct-prod-order",
  title: "命題 2.9.4（直積の元の位数）",
  intuition: [
    $(a^k, b^k) = (e, e)$ となるのは「$m divides k$ かつ $n divides k$」、すなわち $op("lcm")(m, n) divides k$ のとき。$gcd(m, n) = 1$ なら $op("lcm")(m, n) = m n$ である。
  ],
  standard: [
    (1) $k$ に関する単純な帰納法。
    (2) $(a, b)^(m n) = (a^(m n), b^(m n)) = (e, e)$。また $(a, b)^k = (e, e)$（$k > 0$）ならば定理 2.4.3 より $m divides k$ かつ $n divides k$。$gcd(m, n) = 1$ より $m n divides k$、よって $m n <= k$。したがって最小の正整数は $m n$。
  ],
  detailed: [
    Lean 4 では `Nat.Coprime.mul_dvd_of_dvd_of_dvd` を使って `m ∣ k` と `n ∣ k` から `m * n ∣ k` を導き、`Nat.le_of_dvd` と `Nat.not_lt_of_ge` で最小性を示している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s09-prop-direct-prod-order",
  lean-note: [
    とくに $gcd(m, n) = 1$ のとき $ZZ \/ m ZZ times ZZ \/ n ZZ tilde.equiv ZZ \/ m n ZZ$（中国剰余定理）が直ちに従う！
  ],
)

#diagram-box(
  id: "v1-c02-s09-fig-direct-prod",
  num: "2.9.1",
  title: "直積群の普遍性と ℤ/2ℤ × ℤ/3ℤ ≅ ℤ/6ℤ",
  file: "v1-c02-s09-fig-direct-prod.svg",
  caption: [左：直積群 G×H は群の圏における積の普遍性を満たす。右：gcd(2, 3) = 1 なので ([1]₂, [1]₃) を繰り返すと 2×3 格子全体を 1 周する。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s09-col-galois",
  kind: "galois",
  title: "合成体のガロア群と直積",
)[
  体 $K$ 上の 2 つのガロア拡大 $L_1, L_2$ が $L_1 inter L_2 = K$ を満たすとき、その合成体 $L_1 L_2$ のガロア群は直積に分解する：
  $
    op("Gal")(L_1 L_2 \/ K) tilde.equiv op("Gal")(L_1 \/ K) times op("Gal")(L_2 \/ K).
  $
  たとえば $QQ(sqrt(2), sqrt(3)) \/ QQ$ のガロア群は $ZZ \/ 2 ZZ times ZZ \/ 2 ZZ$（クラインの四元群）である！
]

#column-box(
  id: "v1-c02-s09-col-category",
  kind: "category",
  title: "Grp における圏論的積",
)[
  定理 2.9.2 は、直積群 $G times H$ がまさに群の圏 $bold("Grp")$ における*圏論的積（product）*であることを述べている。この定義は集合の圏 $bold("Set")$ や環の圏 $bold("Ring")$ の直積と全く同じ普遍性である。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s09-exer-z2xz2",
  num: "2.9.1",
  title: "ℤ/2ℤ × ℤ/2ℤ は巡回群ではない",
  problem: [
    $ZZ \/ 2 ZZ times ZZ \/ 2 ZZ$ と $ZZ \/ 4 ZZ$ がどちらも位数 4 であるが、同型でないことを示せ。
  ],
  hint: [
    各元の位数を数えて比べよ。
  ],
  solution: [
    $ZZ \/ 4 ZZ$ には位数 4 の元 $1$ が存在するが、$ZZ \/ 2 ZZ times ZZ \/ 2 ZZ$ ではすべての元 $(a, b)$ が $2(a, b) = (0, 0)$ を満たすため位数 4 の元が存在しない。群同型は元の位数を保つので、両者は同型ではない。
  ],
)

#exercise-box(
  id: "v1-c02-s09-exer-crt",
  num: "2.9.2",
  title: "中国剰余定理の群論版",
  problem: [
    $gcd(m, n) = 1$ のとき、$ZZ \/ m ZZ times ZZ \/ n ZZ$ が巡回群（したがって $ZZ \/ m n ZZ$ に同型）であることを、命題 2.9.4 から示せ。
  ],
  hint: [
    元 $([1]_m, [1]_n)$ の位数を計算せよ。
  ],
  solution: [
    $[1]_m in ZZ \/ m ZZ$ は位数 $m$、$[1]_n in ZZ \/ n ZZ$ は位数 $n$ を持つ。$gcd(m, n) = 1$ なので命題 2.9.4 (2) より $([1]_m, [1]_n)$ の位数は $m n = |ZZ \/ m ZZ times ZZ \/ n ZZ|$。したがって $ZZ \/ m ZZ times ZZ \/ n ZZ$ は位数 $m n$ の巡回群であり、$ZZ \/ m n ZZ$ に同型である。
  ],
)

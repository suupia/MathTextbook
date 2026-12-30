#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec07_Order12.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.7 位数 12 の群の分類",
  summary: "直積を非可換な「ねじれた積」へ一般化する半直積 N ⋊_φ H を構成し、シローの定理による正規性二分法を用いて位数 12 の全 5 群を分類します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (2/2)", "第4章 4.7"),
)

シローの定理と半直積を組み合わせると、小さな位数の有限群をすべて完全に分類できるようになる。本節では、非アーベルな最小の豊かな例である*位数 $12 = 2^2 times 3$ の群*を丸ごと分類する。

== 4.7.1 半直積 $N ⋊_phi H$ の構成

#thm-box(
  id: "v1-c04-s07-thm-semidirect-product",
  num: "4.7.1",
  title: "半直積の構成と基本性質",
)[
  2 つの群 $N, H$ と群準同型 $phi : H -> op("Aut")(N)$ が与えられたとき、直積集合 $N times H$ に演算
  $ (n_1, h_1)(n_2, h_2) := (n_1 dot.op phi(h_1)(n_2), h_1 h_2) $
  を入れると群になる（これを*半直積* $N ⋊_phi H$ という）。さらに次が成り立つ。
  1. 射影 $op("pr")_2 : N ⋊_phi H -> H, (n, h) |-> h$ は全射群準同型で、その核 $N times {e} tilde.equiv N$ は正規部分群。
  2. $H$ による $N$ への共役作用は $phi$ に一致する：$(e, h)(n, e)(e, h)^(-1) = (phi(h)(n), e)$。
]

#proof4(
  id: "v1-c04-s07-thm-semidirect-product",
  title: "定理 4.7.1（半直積）",
  intuition: [
    $H$ が $N$ に自己同型として「ねじって」作用しながら乗法を定義したものが半直積である。$phi$ が自明準同型（常に恒等写像）なら普通の直積 $N times H$ に戻る。
  ],
  standard: [
    *結合律*：
    $
      ((n_1, h_1)(n_2, h_2))(n_3, h_3) & = (n_1 phi(h_1)(n_2) phi(h_1 h_2)(n_3), h_1 h_2 h_3) \
      & = (n_1 phi(h_1)(n_2 phi(h_2)(n_3)), h_1 h_2 h_3) \
      & = (n_1, h_1)((n_2, h_2)(n_3, h_3)).
    $
    *単位元*は $(e, e)$、*逆元*は $(n, h)^(-1) = (phi(h^(-1))(n^(-1)), h^(-1))$。

    (1) $op("pr")_2$ の準同型性は第 2 成分の定義そのまま、全射性は $h |-> (e, h)$ から明らか。核は正規なので $N times {e} ⊴ N ⋊_phi H$。

    (2) 直接計算すると $(e, h)(n, e)(e, h^(-1)) = (phi(h)(n), h)(e, h^(-1)) = (phi(h)(n), e)$。
  ],
  detailed: [
    Lean 4 では `structure AutAction H N` として自己同型作用を定め、`semidirectGroup φ` が全群公理を満たすこと、および `thm_semidirect_normal_and_proj` で核の正規性・全射性・共役作用の公式を完全に形式証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s07-thm-semidirect-product",
)

#example-box(
  id: "v1-c04-s07-ex-d4-s3-semi",
  num: "4.7.1'",
  title: "二面体群 Dₙ と対称群 Sₙ の半直積表示",
)[
  $N = C_n = chevron.l r chevron.r$, $H = C_2 = chevron.l s chevron.r$ とし、$phi(s)(r) = r^(-1)$ と定めると、$C_n ⋊_phi C_2 tilde.equiv D_n$ となる。とくに対称群 $S_3 tilde.equiv C_3 ⋊ C_2$ であり、一般の $n >= 2$ でも $S_n tilde.equiv A_n ⋊ C_2$ が成り立つ。
]

== 4.7.2 位数 12 の群のシロー二分法と全 5 群の分類

#thm-box(
  id: "v1-c04-s07-thm-order12-sylow",
  num: "4.7.2",
  title: "位数 12 の群のシロー部分群の正規性",
)[
  位数 $12 = 2^2 times 3$ の任意の群 $G$ において、次の少なくとも一方が成り立つ。
  1. シロー $3$ 部分群 $P$（位数 $3$）が正規である（$n_3 = 1$）。
  2. シロー $2$ 部分群 $Q$（位数 $4$）が正規である（$n_2 = 1$）。
]

#proof4(
  id: "v1-c04-s07-thm-order12-sylow",
  title: "定理 4.7.2（位数 12 のシロー二分法）",
  intuition: [
    $n_3$ は $1$ か $4$。もし $n_3 = 4$ なら、位数 $3$ の元が $4 times 2 = 8$ 個も場所を占領してしまうので、残りは $12 - 8 = 4$ 個しかない。それがそのまま唯一のシロー $2$ 部分群 $Q$ になり、共役で不変（正規）になる！
  ],
  standard: [
    シローの第 3 定理により $n_3 divides 4$ かつ $n_3 equiv 1 (mod 3)$ なので $n_3 in {1, 4}$。

    $n_3 = 1$ ならシロー $3$ 部分群 $P$ は正規（(1) が成立）。

    $n_3 = 4$ なら相異なる 4 個のシロー $3$ 部分群 $P_1, P_2, P_3, P_4$ の交わりはどれも ${e}$ であり（位数が素数 $3$ なので）、それぞれ非単位元を 2 個ずつ持つため、位数 $3$ の元はちょうど $4 times 2 = 8$ 個存在する。シロー $2$ 部分群 $Q$（位数 $4$）は位数 $3$ の元を含みえないから、$Q$ は残りの $12 - 8 = 4$ 個の元と完全に一致する。元の位数は共役で保たれるため $Q ⊴ G$（(2) が成立）。
  ],
  detailed: [
    Lean 4 では `thm_order12_normal_sylow_count` と `thm_order12_sylow_dichotomy` として、鳩の巣原理（`Fin 8 → Fin c3` の非単射性）を含めて一切の外部ライブラリなしで完全に形式証明している。$P$ が正規でないとき $[G : N_G (P)] = 4$ を導き、4 個の共役 $P_i$ から 8 個の位数 3 の元を埋め込み、$Q = {x mid(bar) op("ord")(x) eq.not 3} ⊴ G$ を閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s07-thm-order12-sylow",
)

#example-box(
  id: "v1-c04-s07-ex-order12-table",
  num: "4.7.2'",
  title: "位数 12 の全 5 群の完全分類表",
)[
  定理 4.7.2 の 2 ケースから、$G$ は $C_3 ⋊_phi Q$ または $Q ⋊_psi C_3$（$Q in {C_4, C_2 times C_2}$）と表され、同型類を数え上げるとちょうど次の *5 種類*に尽くされる。

  #table(
    columns: 4,
    [*群*], [*構造（半直積）*], [*可換か*], [*シロー正規性*],
    [$C_(12)$], [$C_3 times C_4$], [可換], [$P ⊴ G, Q ⊴ G$],
    [$C_6 times C_2$], [$C_3 times (C_2 times C_2)$], [可換], [$P ⊴ G, Q ⊴ G$],
    [$D_6$],
    [$C_3 ⋊ (C_2 times C_2)$],
    [非可換],
    [$P ⊴ G$ ($n_3 = 1, n_2 = 3$)],

    [$op("Dic")_3$（双巡回群）],
    [$C_3 ⋊ C_4$（非自明）],
    [非可換],
    [$P ⊴ G$ ($n_3 = 1, n_2 = 3$)],

    [$A_4$],
    [$(C_2 times C_2) ⋊ C_3$],
    [非可換],
    [$Q ⊴ G$ ($n_3 = 4, n_2 = 1$)],
  )
]

#diagram-box(
  id: "v1-c04-s07-fig-order12-tree",
  num: "4.7.1",
  title: "位数 12 の群の完全分類決定木",
  file: "v1-c04-s07-fig-order12-tree.svg",
  caption: [シロー 3 部分群の個数 n₃ ∈ {1, 4} と半直積の構造によって、位数 12 の群は同型を除きちょうど 5 種類に分類される。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s07-col-galois",
  kind: "galois",
  title: "拡大体のガロア群と半直積",
)[
  中間体 $K subset M subset L$ について $M\/K$ がガロア拡大（$N = op("Gal")(L\/M) ⊴ G$）のとき、もし $H = op("Gal")(M\/K)$ の持ち上げ（分裂）が存在すれば、$G$ は半直積 $N ⋊ H$ になる。たとえば $QQ(root(3, 2), omega)\/QQ$ のガロア群は $C_3 ⋊ C_2 tilde.equiv S_3$ である。
]

#column-box(
  id: "v1-c04-s07-col-category",
  kind: "category",
  title: "分裂短完全列と半直積",
)[
  短完全列 $1 -> N -> G -> H -> 1$ に対し右逆準同型（切断）$s : H -> G$ が存在することと、$G$ が半直積 $N ⋊_phi H$ に同型になることは同値である（*分裂補題の非可換版*）。
]

== 演習問題

#exercise-box(
  id: "v1-c04-s07-exer-dic3",
  num: "4.7.1",
  title: "双巡回群 Dic₃ と D₆ の区別",
  problem: [
    $D_6$ と双巡回群
    $
      op("Dic")_3 = chevron.l a, b mid(bar) a^6 = e, b^2 = a^3, b a b^(-1) = a^(-1) chevron.r
    $
    が互いに同型でないことを、位数 $2$ の元の個数を比較して示せ。
  ],
  hint: [
    $D_6$ の鏡映はすべて位数 $2$。一方 $op("Dic")_3$ では $b$ の形の元はすべて $b^2 = a^3 eq.not e$（位数 $4$）。
  ],
  solution: [
    $D_6$ には鏡映 6 個と $r^3$ の計 7 個の位数 $2$ の元がある。一方 $op("Dic")_3$ では
    $
      (a^k b)^2 & = a^k (b a^k b^(-1)) b^2 \
                & = a^k a^(-k) a^3 = a^3 eq.not e
    $
    より $a^k b$ の形はすべて位数 $4$、$chevron.l a chevron.r tilde.equiv C_6$ には位数 $2$ の元が $a^3$ の 1 個しかない。よって $D_6 ≇ op("Dic")_3$。
  ],
)

#exercise-box(
  id: "v1-c04-s07-exer-order20",
  num: "4.7.2",
  title: "位数 20 の群の正規シロー 5 部分群",
  problem: [
    位数 $20 = 2^2 times 5$ の群 $G$ は常に正規なシロー $5$ 部分群を持つ（したがって $C_5 ⋊ Q$ 型）ことを示せ。
  ],
  hint: [
    シローの第 3 定理で $n_5 divides 4$ かつ $n_5 equiv 1 (mod 5)$ を使う。
  ],
  solution: [
    $n_5 divides 4$ より $n_5 in {1, 2, 4}$。さらに $n_5 equiv 1 (mod 5)$ より $n_5 = 1$。したがってシロー $5$ 部分群は常に正規である。
  ],
)

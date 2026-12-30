#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec08_NormalQuotient.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.8 正規部分群と剰余群",
  summary: "左剰余類集合 G/N に群演算を well-defined に定義できる条件「正規部分群」。同値条件、剰余群の構成と射影準同型の核、指数 2 の部分群の正規性を 4 層証明で確立します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.8"),
)

第 1 章 1.2 で学んだ「well-definedness」が最も劇的な形で現れるのが、剰余類集合 $G \/ N$ に群の演算を入れる瞬間である。

== 2.8.1 正規部分群と同値条件

#def-box(
  id: "v1-c02-s08-def-normal",
  num: "2.8.1",
  title: "正規部分群",
)[
  群 $G$ の部分群 $N <= G$ が
  $ forall g in G, forall x in N, quad g x g^(-1) in N $
  （任意の共役で閉じていること）を満たすとき、$N$ を $G$ の*正規部分群*（normal subgroup）といい、$N ⊴ G$ と書く。
]

#prop-box(
  id: "v1-c02-s08-prop-normal-equiv",
  num: "2.8.2",
  title: "正規部分群の同値条件と積の well-definedness",
)[
  群 $G$ の部分群 $N <= G$ に対して、次が成り立つ。
  1. $N ⊴ G <==> forall g in G, g N = N g$（左剰余類と右剰余類が一致する）。
  2. $N ⊴ G$ のとき、$a_1 N = a_2 N$ かつ $b_1 N = b_2 N$ ならば $(a_1 b_1) N = (a_2 b_2) N$ である。
]

#proof4(
  id: "v1-c02-s08-prop-normal-equiv",
  title: "命題 2.8.2（正規部分群の同値条件）",
  intuition: [
    $g N g^(-1) = N$ は $g N = N g$ と同値。そして $(a_1 b_1)^(-1)(a_2 b_2)$ を $b_1^(-1)(a_1^(-1) a_2) b_1 dot (b_1^(-1) b_2)$ と書き換えれば、共役で閉じる条件から積の well-definedness が一瞬で出る。
  ],
  standard: [
    (1) ($==>$) $x in g N$ なら $g^(-1) x in N$、正規性より $x g^(-1) = g (g^(-1) x) g^(-1) in N$ すなわち $x in N g$。逆向きも $g^(-1)$ による正規性から $x g^(-1) in N ==> g^(-1) x = g^(-1)(x g^(-1)) g in N$。

    ($<==$) $x in N$ なら $g x in g N = N g$ なので $g x g^(-1) in N$。

    (2) $a_1^(-1) a_2 in N$ かつ $b_1^(-1) b_2 in N$ とする。すると
    $
      (a_1 b_1)^(-1)(a_2 b_2) = (b_1^(-1) (a_1^(-1) a_2) b_1)(b_1^(-1) b_2) in N
    $
    （第 1 因子は正規性より $N$ に属し、第 2 因子も $N$ に属する）。よって $(a_1 b_1) N = (a_2 b_2) N$。
  ],
  detailed: [
    `prop_normal_iff_cosets_eq` と `prop_normal_mul_compat` に分けて証明している。とくに `(b₁⁻¹)⁻¹ = b₁` の書き換えを使って `hN b₁⁻¹ (a₁⁻¹ * a₂) ha` の形に正確に合わせている点がポイントである。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s08-prop-normal-equiv",
)

#example-box(
  id: "v1-c02-s08-ex-normal-vs-not",
  num: "2.8.2'",
  title: "正規部分群の例とそうでない例",
)[
  - *正規部分群の例*：アーベル群の任意の部分群、$op("SL")_n (RR) ⊴ op("GL")_n (RR)$（$det$ の核）、$A_n ⊴ S_n$（$op("sgn")$ の核）。
  - *正規でない例*：$S_3$ における $H = {e, (1 2)}$ は $(1 3)(1 2)(1 3)^(-1) = (2 3) in.not H$ のため正規ではない。
]

== 2.8.2 剰余群と自然な射影

#thm-box(
  id: "v1-c02-s08-thm-quotient-group",
  num: "2.8.3",
  title: "剰余群 G/N と核の正規性",
)[
  1. $N ⊴ G$ のとき、$G \/ N$ は $(a N)(b N) := (a b) N$ を演算、$e N = N$ を単位元、$(a N)^(-1) = a^(-1) N$ を逆元とする群をなす（*剰余群* quotient group）。
  2. 自然な射影 $pi : G -> G \/ N, a |-> a N$ は全射群準同型であり、$ker(pi) = N$ を満たす。
  3. 逆に、任意の群準同型 $phi : G -> H$ の核 $ker(phi)$ は常に $G$ の正規部分群である。
]

#proof4(
  id: "v1-c02-s08-thm-quotient-group",
  title: "定理 2.8.3（剰余群の構成と核の正規性）",
  intuition: [
    積と逆元が well-defined であることさえ示せば、結合律・単位元・逆元の公理は代表元のレベルでの群の公理からそのまま降ってくる。また準同型の核は $phi(g x g^(-1)) = phi(g) e phi(g)^(-1) = e$ から必ず正規である。
  ],
  standard: [
    (1) 積の well-definedness は命題 2.8.2 (2)。逆元については
    $
      a^(-1) b in N & ==> b^(-1) a in N \
                    & ==> a b^(-1) = b (b^(-1) a) b^(-1) in N
    $
    より well-defined。結合律・単位元律・逆元律は代表元で計算すれば即成立。
    (2) $pi(a b) = (a b) N = (a N)(b N) = pi(a) pi(b)$ より準同型、全射は明らか。また
    $
      x in ker(pi) & <==> x N = e N \
                   & <==> x in N.
    $
    (3) $x in ker(phi)$ なら $phi(g x g^(-1)) = phi(g) phi(x) phi(g)^(-1) = phi(g) e phi(g)^(-1) = e$ より $g x g^(-1) in ker(phi)$。
  ],
  detailed: [
    Lean 4 では `quotientGroup N hN` において `Quotient.lift₂` と `Quotient.lift` で積・逆元を定義し、5 つの群公理を `Quotient.inductionOn₃` / `Quotient.inductionOn` と `congrArg` で代表元の公理へ落とす。`thm_quotient_mk_ker` で `ker π = N`、`thm_ker_isNormal` で任意の準同型の核の正規性を検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s08-thm-quotient-group",
  lean-note: [
    (2) と (3) を合わせると、「正規部分群とは、まさに何らかの群準同型の核として現れる部分群のことである」という極めて美しい特徴づけが得られる。
  ],
)

#example-box(
  id: "v1-c02-s08-ex-quotient-group",
  num: "2.8.3'",
  title: "剰余群の具体例：ℤ/4ℤ と S₃/A₃",
)[
  - *$(ZZ, +) \/ 4 ZZ$*：元は $[0], [1], [2], [3]$ の 4 個で、演算は $[a] + [b] = [a + b]$（mod 4）。たとえば $[3] + [2] = [1]$、$[1]$ の逆元は $[3]$。
  - *$S_3 \/ A_3$*：$A_3 = {e, (1 2 3), (1 3 2)}$ は指数 2 の正規部分群なので、剰余群 $S_3 \/ A_3$ は「偶置換 $A_3$」と「奇置換 $(1 2) A_3$」の 2 元からなり、$(1 2) A_3 dot (1 2) A_3 = e A_3 = A_3$ より $ZZ \/ 2 ZZ$ に同型である。
]

== 2.8.3 指数 2 の部分群は必ず正規

#prop-box(
  id: "v1-c02-s08-prop-index-two-normal",
  num: "2.8.4",
  title: "指数 2 の部分群は正規である",
)[
  群 $G$ の部分群 $H <= G$ の指数が 2 である（すなわち $G = H ⊔ g_0 H$ となる $g_0 in G without H$ が存在する）ならば、$H$ は $G$ の正規部分群である。
]

#proof4(
  id: "v1-c02-s08-prop-index-two-normal",
  title: "命題 2.8.4（指数 2 の部分群の正規性）",
  intuition: [
    剰余類が「$H$」と「$H$ 以外の残り全部」の 2 つしかないため、左剰余類 $g H$ も右剰余類 $H g$ も $g in H$ なら $H$、$g in.not H$ なら「$G without H$」にならざるを得ず、自動的に一致する！
  ],
  standard: [
    $g in G, x in H$ とする。$g in H$ なら $g x g^(-1) in H$ は明らか。$g in.not H$ のとき、$g in g_0 H$。もし $g x g^(-1) in.not H$ なら $g x g^(-1) in g_0 H$ である。すると $g_0^(-1) g in H$ と $g_0^(-1) g x g^(-1) in H$ から $x g^(-1) = (g_0^(-1) g)^(-1)(g_0^(-1) g x g^(-1)) in H$、よって $g^(-1) = x^(-1)(x g^(-1)) in H$ となる。しかしこれと $g^(-1) g_0 = (g_0^(-1) g)^(-1) in H$ から $g_0 = g(g^(-1) g_0) in H$ が従い、$g_0 in.not H$ に矛盾する。ゆえに $g x g^(-1) in H$。
  ],
  detailed: [
    Lean 4 証明では「$G = H union g_0 H$」を `hcov : ∀ x, H.carrier x ∨ LeftCoset H g₀ x` という形で一般化しており、無限群でもそのまま成り立つ形で証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s08-prop-index-two-normal",
  lean-note: [
    これにより、交代群 $A_n$（$S_n$ における指数 2）が正規部分群であることが直ちにわかる！
  ],
)

#diagram-box(
  id: "v1-c02-s08-fig-normal-quotient",
  num: "2.8.1",
  title: "正規部分群と剰余群 G/N の積構造",
  file: "v1-c02-s08-fig-normal-quotient.svg",
  caption: [正規性 b⁻¹Nb ⊆ N により、代表元 n₁, n₂ の取り替えは (ab)N の内部に吸収されるため、剰余類どうしの積が well-defined に定まる。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s08-col-galois",
  kind: "galois",
  title: "正規部分群とガロア拡大（正規拡大）",
)[
  ガロア理論の基本定理では、中間体 $K subset.eq M subset.eq L$ について「$M \/ K$ がガロア拡大（正規拡大）であること」と「対応する部分群 $op("Gal")(L\/M)$ が $op("Gal")(L\/K)$ の*正規部分群*であること」が完全に同値であり、そのとき $op("Gal")(M\/K) tilde.equiv op("Gal")(L\/K) \/ op("Gal")(L\/M)$ が成り立つ！
]

#column-box(
  id: "v1-c02-s08-col-category",
  kind: "category",
  title: "正規部分群は Grp における核",
)[
  アーベル圏（ベクトル空間など）ではすべての部分対象が核（正規）になるが、群の圏 $bold("Grp")$ は非アーベル的であるため、部分群のうち*正規部分群*だけが射の核として現れ、商対象 $G \/ N$（余核）を作れる。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s08-exer-center-normal",
  num: "2.8.1",
  title: "中心 Z(G) は正規部分群",
  problem: [
    任意の群 $G$ について、中心 $Z(G)$ が $G$ の正規部分群であることを示せ。
  ],
  hint: [
    $z in Z(G)$ なら $g z g^(-1) = z$ である。
  ],
  solution: [
    演習 2.3.2 より $Z(G) <= G$。任意の $g in G, z in Z(G)$ に対し $g z = z g$ なので $g z g^(-1) = z g g^(-1) = z in Z(G)$。よって $Z(G) ⊴ G$。
  ],
)

#exercise-box(
  id: "v1-c02-s08-exer-s3-nonnormal",
  num: "2.8.2",
  title: "正規でない部分群の例",
  problem: [
    $S_3$ の部分群 $H = { e, (1 2) }$ が正規部分群でないことを、具体的な共役計算で示せ。
  ],
  hint: [
    $g = (1 3)$ で $(1 2)$ を共役してみる。
  ],
  solution: [
    $(1 3)(1 2)(1 3)^(-1) = (1 3)(1 2)(1 3) = (2 3) in.not H$。よって $H$ は $S_3$ の正規部分群ではない（一方、位数 3 の $A_3 = {e, (1 2 3), (1 3 2)}$ は指数 2 なので命題 2.8.4 より正規である）。
  ],
)

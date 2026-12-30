#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec02_RingField.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.2 環・体の定義",
  summary: "加法と乗法の 2 つの演算を持つ環・可換環・整域・体を定義し、零元・符号規則、可逆元がなす単元群 Rˣ、そして体が整域であることを 4 層証明で確認します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.2"),
)

群論の章であっても、具体例や応用では整数環 $ZZ$、多項式環 $K[x]$、有理数体 $QQ$、有限体 $FF_p$ が絶えず登場する。本節では最小限の環・体の語彙を厳密に揃えておく。

== 2.2.1 環・可換環・整域・体の定義

#def-box(
  id: "v1-c02-s02-def-ring-field",
  num: "2.2.1",
  title: "環・可換環・整域・体",
)[
  集合 $R$ と 2 つの 2 項演算 $(+, dot)$ の組が次の条件を満たすとき、$R$ を*環*（ring、単位元つき）という。
  1. $(R, +)$ は単位元 $0$ を持つアーベル群である。
  2. 乗法は結合的であり、単位元 $1 in R$ を持つ（$1 a = a = a 1$）。
  3. 分配律：$a (b + c) = a b + a c$ かつ $(a + b) c = a c + b c$。

  さらに特別な環を次のように呼ぶ。
  - *可換環*：$forall a, b in R, a b = b a$。
  - *整域*（integral domain）：$1 eq.not 0$ な可換環で、零因子を持たない（$a b = 0 ==> a = 0 or b = 0$）。
  - *体*（field）：$1 eq.not 0$ な可換環で、すべての非零元 $a eq.not 0$ が乗法逆元 $a^(-1)$ を持つもの。
]

#prop-box(
  id: "v1-c02-s02-prop-ring-zero-neg",
  num: "2.2.2",
  title: "環における零元と符号の計算規則",
)[
  任意の環 $R$ と $a, b in R$ に対して、次が成り立つ。
  1. $a dot 0 = 0$ かつ $0 dot a = 0$
  2. $(-a) b = -(a b)$ かつ $a (-b) = -(a b)$
  3. $(-a)(-b) = a b$
]

#proof4(
  id: "v1-c02-s02-prop-ring-zero-neg",
  title: "命題 2.2.2（環の零元と符号規則）",
  intuition: [
    $a dot 0 + a dot 0 = a(0 + 0) = a dot 0 + 0$ から加法の簡約律で $a dot 0 = 0$。また $a b + (-a) b = (a - a) b = 0$ から逆元の一意性で $(-a) b = -(a b)$ が従う。
  ],
  standard: [
    (1) $a dot 0 + a dot 0 = a(0 + 0) = a dot 0 = a dot 0 + 0$。$(R, +)$ の左簡約律より $a dot 0 = 0$。$0 dot a = 0$ も右分配律から同様。
    (2) $a b + (-a) b = (a + (-a)) b = 0 dot b = 0$ より、加法逆元の一意性から $(-a) b = -(a b)$。$a(-b) = -(a b)$ も同様。
    (3) $(-a)(-b) = -(a(-b)) = -(-(a b)) = a b$（命題 2.1.4 (1) を加法群に適用）。
  ],
  detailed: [
    環の加法群構造を `addGroup R` として取り出すことで、2.1 節で証明した `prop_mul_left_cancel`, `prop_inv_unique`, `prop_inv_inv` をそのまま再利用できる。
    1. `prop_ring_mul_zero`：`left_distrib` で $a dot 0 + a dot 0 = a dot 0 + 0$ を作り、`prop_mul_left_cancel` を適用。
    2. `prop_ring_neg_mul` / `prop_ring_mul_neg`：分配律と (1) で和が $0$ になることを示し、`prop_inv_unique` で結論。
    3. `prop_ring_neg_mul_neg`：(2) を 2 回適用して `prop_inv_inv` で二重のマイナスを外す。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s02-prop-ring-zero-neg",
)

#example-box(
  id: "v1-c02-s02-ex-rings-zero-div",
  num: "2.2.2'",
  title: "可換環・整域・零因子の具体例",
)[
  - *整数環 $ZZ$*：整域だが体ではない（$2$ の逆元 $1\/2$ が $ZZ$ にない）。
  - *剰余環 $ZZ \/ 6 ZZ$*：可換環だが整域ではない（$[2] dot [3] = [6] = [0]$ であり $[2], [3] eq.not [0]$ が*零因子*になる）。
  - *行列環 $M_2 (RR)$*：単位元 $I_2$ を持つ非可換環で、$mat(1, 0; 0, 0) mat(0, 0; 0, 1) = O$ のように零因子を持つ。
]

== 2.2.2 単元群と体・整域の関係

#prop-box(
  id: "v1-c02-s02-prop-unit-group",
  num: "2.2.3",
  title: "環の単元群 Rˣ",
)[
  環 $R$ の可逆元（単元）全体の集合
  $ R^(times) := { u in R mid(|) exists v in R, u v = 1 and v u = 1 } $
  は、$R$ の乗法に関して群をなす。これを $R$ の*単元群*（unit group）という。
]

#proof4(
  id: "v1-c02-s02-prop-unit-group",
  title: "命題 2.2.3（単元群の構成）",
  intuition: [
    可逆元どうしの積は逆順の積 $(x y)^(-1) = y^(-1) x^(-1)$ によって再び可逆になり、$1$ は可逆、可逆元の逆元も可逆なので、乗法で群になる。
  ],
  standard: [
    - *演算の閉性*：$x, y in R^(times)$ に対し逆元 $v_x, v_y$ が存在すれば、$(x y)(v_y v_x) = x(y v_y) v_x = x v_x = 1$、同様に $(v_y v_x)(x y) = 1$ なので $x y in R^(times)$。
    - *単位元*：$1 dot 1 = 1$ より $1 in R^(times)$。
    - *逆元*：$x in R^(times)$ に対し $v_x$ も $v_x x = x v_x = 1$ を満たすので $v_x in R^(times)$。
    結合律・単位元律は $R$ の乗法からそのまま遺伝する。
  ],
  detailed: [
    `Units R` を部分型 `{ u : R // ∃ v, mul u v = one ∧ mul v u = one }` として定義し、`Group (Units R)` の全 8 フィールドを直接構成する。等式の検証は `Subtype.ext` により元の環 $R$ での等式に帰着させる。逆元の取り出しには `Classical.choose` を使う（実際には逆元は一意である）。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s02-prop-unit-group",
  lean-note: [
    とくに $R = ZZ \/ n ZZ$ の単元群 $(ZZ \/ n ZZ)^(times)$ は、初等整数論のオイラーの定理や暗号理論、さらには円分体のガロア群 $op("Gal")(QQ(zeta_n)\/QQ) tilde.equiv (ZZ \/ n ZZ)^(times)$ として現れる！
  ],
)

#prop-box(
  id: "v1-c02-s02-prop-field-is-domain",
  num: "2.2.4",
  title: "体は整域である",
)[
  すべての体 $K$ は整域である（とくに零因子を持たない：$a b = 0 ==> a = 0 or b = 0$）。
]

#proof4(
  id: "v1-c02-s02-prop-field-is-domain",
  title: "命題 2.2.4（体は整域）",
  intuition: [
    $a b = 0$ で $a eq.not 0$ なら、左から $a^(-1)$ を掛けるだけで $b = 0$ が出る。
  ],
  standard: [
    体 $K$ は定義より $1 eq.not 0$ な可換環である。$a b = 0$ とする。もし $a = 0$ ならよい。$a eq.not 0$ ならば逆元 $a^(-1)$ が存在し、
    $ b = 1 dot b = (a^(-1) a) b = a^(-1) (a b) = a^(-1) dot 0 = 0. $
    よって $a = 0 or b = 0$ である。
  ],
  detailed: [
    排中律 `Classical.em (a = Ring.zero)` で場合分けする。`a = 0` の場合は即終了。`a ≠ 0` の場合は `Field.mul_inv a ha` と `CommRing.mul_comm` で `b = (a⁻¹ * a) * b` と変形し、結合律と `prop_ring_mul_zero` で `b = 0` を結論する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s02-prop-field-is-domain",
)

#example-box(
  id: "v1-c02-s02-ex-units-fields",
  num: "2.2.4'",
  title: "単元群 Rˣ と有限体の具体例",
)[
  - $ZZ^(times) = {1, -1} tilde.equiv ZZ \/ 2 ZZ$。
  - $(ZZ \/ 8 ZZ)^(times) = {[1], [3], [5], [7]}$（すべての非単位元でない元の 2 乗が $[1]$ なので、クラインの四元群 $ZZ \/ 2 ZZ times ZZ \/ 2 ZZ$ に同型）。
  - $FF_5 = ZZ \/ 5 ZZ$ は体であり、零因子を持たず $FF_5^(times) = {[1], [2], [3], [4]}$ は $[2]$ を生成元とする位数 4 の巡回群である（$[2]^1=[2], [2]^2=[4], [2]^3=[3], [2]^4=[1]$）。
]

#diagram-box(
  id: "v1-c02-s02-fig-algebra-hierarchy",
  num: "2.2.1",
  title: "群・環・整域・体の包含階層",
  file: "v1-c02-s02-fig-algebra-hierarchy.svg",
  caption: [公理の追加に伴って得られる代表的な代数構造の包含関係と典型例。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s02-col-galois",
  kind: "galois",
  title: "体の乗法群と円分体のガロア群",
)[
  体 $K$ に対して $K^(times) = K without {0}$ は可換群になる。さらに有限体 $FF_p$ の単元群 $FF_p^(times)$ は位数 $p - 1$ の*巡回群*であり、ガロア理論の主舞台は「体拡大 $L\/K$ の自己同型群 $op("Gal")(L\/K)$」として、*体の構造*と*群の構造*が完全に結びつく場所である。
]

#column-box(
  id: "v1-c02-s02-col-category",
  kind: "category",
  title: "単元群関手 (−)ˣ : Ring → Grp",
)[
  環準同型 $f : R -> S$ は $1$ を $1$ に送るため、可逆元を可逆元に送り、群準同型 $f^(times) : R^(times) -> S^(times)$ を誘導する。つまり単元群の対応は、環の圏 $bold("Ring")$ から群の圏 $bold("Grp")$ への*関手（functor）*である。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s02-exer-zero-ring",
  num: "2.2.1",
  title: "1 = 0 ならば零環",
  problem: [
    環 $R$ において $1 = 0$ が成り立つならば、$R = {0}$（零環）であることを示せ。
  ],
  hint: [
    任意の $a in R$ について $a = a dot 1$ に $1 = 0$ を代入せよ。
  ],
  solution: [
    任意の $a in R$ に対して $a = a dot 1 = a dot 0 = 0$（命題 2.2.2 (1)）。したがって $R = {0}$ である。
  ],
)

#exercise-box(
  id: "v1-c02-s02-exer-finite-domain",
  num: "2.2.2",
  title: "有限整域は体である",
  problem: [
    有限集合である整域 $R$ は体であることを示せ（鳩の巣原理を使う）。
  ],
  hint: [
    $a eq.not 0$ を固定し、左掛け算写像 $L_a : R -> R, x |-> a x$ が単射であることを示せ。
  ],
  solution: [
    $a in R without {0}$ を固定し、$L_a (x) = a x$ とおく。$a x = a y$ なら $a(x - y) = 0$ であり、整域かつ $a eq.not 0$ より $x - y = 0$ すなわち $x = y$。よって $L_a$ は有限集合から自分自身への単射なので全射である。とくに $L_a (b) = 1$ すなわち $a b = 1$ を満たす $b in R$ が存在し、可換性より $b a = 1$。したがって $R$ は体である。
  ],
)

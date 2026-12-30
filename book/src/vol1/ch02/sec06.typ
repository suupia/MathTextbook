#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec06_CosetsLagrange.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.6 同値関係と剰余類",
  summary: "部分群 H によって群 G を均等な大きさのパーツ（剰余類）に切り分ける技法。左右剰余類の対等性から、有限群論の大定理「ラグランジュの定理 |G| = [G:H]|H|」を 4 層証明で導きます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.6"),
)

第 1 章 1.2 で学んだ同値関係と類別を群に適用すると、群の最も美しい構造定理のひとつである*ラグランジュの定理*が姿を現す。

== 2.6.1 左右の剰余類

#def-box(
  id: "v1-c02-s06-def-coset",
  num: "2.6.1",
  title: "左剰余類・右剰余類・指数",
)[
  群 $G$ の部分群 $H <= G$ と元 $a in G$ に対して、
  $ a H := { a h mid(|) h in H }, quad H a := { h a mid(|) h in H } $
  をそれぞれ $a$ による*左剰余類*、*右剰余類*という。左剰余類全体の集合を $G \/ H$、右剰余類全体の集合を $H backslash G$ と書き、その濃度 $|G \/ H|$ を $H$ の $G$ における*指数*（index）といい $[G : H]$ と記す。
]

#prop-box(
  id: "v1-c02-s06-prop-coset-equiv",
  num: "2.6.2",
  title: "左剰余類による類別",
)[
  $G$ 上の 2 項関係 $x ~ y :<==> x^(-1) y in H$ は同値関係であり、各 $a in G$ の同値類は左剰余類 $a H = { x in G mid(|) a^(-1) x in H }$ に一致する。したがって $G$ は左剰余類たちの非交和に分割される。
]

#proof4(
  id: "v1-c02-s06-prop-coset-equiv",
  title: "命題 2.6.2（左剰余類による類別）",
  intuition: [
    $x^(-1) y in H$ が「同じ $H$ のずらし」を表し、反射・対称・推移がそれぞれ $e in H$・逆元の閉性・積の閉性にそのまま対応する。
  ],
  standard: [
    - *反射律*：$x^(-1) x = e in H$。
    - *対称律*：$x^(-1) y in H ==> y^(-1) x = (x^(-1) y)^(-1) in H$。
    - *推移律*：$x^(-1) y in H$ かつ $y^(-1) z in H ==> x^(-1) z = (x^(-1) y)(y^(-1) z) in H$。
    また
    $
      a^(-1) x in H & <==> exists h in H, x = a h \
                    & <==> x in a H
    $
    （$h = a^(-1) x$ とおけばよい）。
  ],
  detailed: [
    Lean 4 では `leftCosetSetoid H` と `rightCosetSetoid H`（$x ~ y <==> y x^(-1) in H$）を両方定義し、`prop_left_coset_equiv_class`（定義的等号 `rfl`）と `prop_left_coset_mem_iff` を示している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s06-prop-coset-equiv",
)

#example-box(
  id: "v1-c02-s06-ex-cosets-s3",
  num: "2.6.2'",
  title: "S₃ における左剰余類と右剰余類",
)[
  $G = S_3$, $H = {e, (1 2)}$ とすると、左剰余類は
  $
    e H = {e, (1 2)}, quad (1 3) H = {(1 3), (1 3 2)}, quad (2 3) H = {(2 3), (1 2 3)}
  $
  の 3 個（$[S_3 : H] = 3$）である。一方、右剰余類は $H(1 3) = {(1 3), (1 2 3)} eq.not (1 3) H$ であり、非可換群では左剰余類と右剰余類は一般には一致しない。
]

== 2.6.2 剰余類の大きさと左右の対応

#prop-box(
  id: "v1-c02-s06-prop-coset-equipotent",
  num: "2.6.3",
  title: "全剰余類の対等性と |G/H| = |H\\G|",
)[
  群 $G$ の部分群 $H <= G$ に対して、次が成り立つ。
  1. 任意の $a in G$ に対し、左剰余類 $a H$ は $H$ と対等である（$|a H| = |H|$）。
  2. 左剰余類全体の集合 $G \/ H$ と右剰余類全体の集合 $H backslash G$ は対等である（$|G \/ H| = |H backslash G|$）。
]

#proof4(
  id: "v1-c02-s06-prop-coset-equipotent",
  title: "命題 2.6.3（剰余類の対等性）",
  intuition: [
    $a H$ は $H$ を左から $a$ 倍しただけなので $a^(-1)$ 倍で元に戻る。また左剰余類 $a H$ を逆元でひっくり返すと $(a H)^(-1) = H a^(-1)$ という右剰余類になり、1 対 1 に対応する。
  ],
  standard: [
    (1) $f : H -> a H, h |-> a h$ と $g : a H -> H, x |-> a^(-1) x$ は互いに逆写像なので全単射である。
    (2) $phi : G \/ H -> H backslash G, a H |-> H a^(-1)$ を考える。
    $
      a^(-1) b in H & <==> b^(-1) a = (a^(-1) b)^(-1) in H \
                    & <==> (a^(-1)) (b^(-1))^(-1) in H
    $
    なので well-defined であり、同様に $psi : H backslash G -> G \/ H, H a |-> a^(-1) H$ が両側逆写像になる。
  ],
  detailed: [
    Lean 4 では (1) を `prop_left_coset_equipotent_subgroup`、(2) を `prop_left_right_cosets_equipotent` として証明し、ともに `thm_bijective_iff_exists_inverse` に逆写像を直接渡している。選択公理を一切使わない構成的証明である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s06-prop-coset-equipotent",
)

== 2.6.3 ラグランジュの定理

#thm-box(
  id: "v1-c02-s06-thm-lagrange",
  num: "2.6.4",
  title: "ラグランジュの定理（Lagrange's Theorem）",
)[
  任意の群 $G$ と部分群 $H <= G$ に対して、集合としての全単射 $G tilde.equiv (G \/ H) times H$ が成り立つ。とくに $G$ が有限群のとき、
  $ |G| = [G : H] dot |H| $
  が成り立ち、したがって $|H|$ は $|G|$ を割り切る。
]

#proof4(
  id: "v1-c02-s06-thm-lagrange",
  title: "定理 2.6.4（ラグランジュの定理）",
  intuition: [
    $G$ は互いに素な左剰余類に分割され、しかもすべての左剰余類が同じ大きさ $|H|$ を持つ。したがって全体の大きさ $|G|$ は「剰余類の個数 $[G : H]$ × 1 個あたりの大きさ $|H|$」になる。
  ],
  standard: [
    各左剰余類 $q in G \/ H$ から代表元 $r(q) in G$ を 1 つずつ選ぶ（選択公理；有限群では不要）。写像
    $ f : (G \/ H) times H -> G, quad (q, h) |-> r(q) h $
    および
    $ g : G -> (G \/ H) times H, quad x |-> ([x], r([x])^(-1) x) $
    を定めると、$g(f(q, h)) = (q, h)$ かつ $f(g(x)) = x$ が成り立つため、$G tilde.equiv (G \/ H) times H$。有限群で $|G| = n, |H| = m, [G:H] = k$ のとき、
    $
      op("Fin") n tilde.equiv op("Fin") k times op("Fin") m tilde.equiv op("Fin") (k m)
    $
    より $n = k m$、すなわち $m divides n$。
  ],
  detailed: [
    1. `thm_group_coset_decomp`：`Classical.choose (Quotient.exists_rep q)` で完全代表系 `rep` を構成し、`f` と `g` が互いに逆であることを検証する（`r([r(q)h])` の書き換えでは `show` で型を明示して依存型の書き換えを回避している）。
    2. 補題 `fin_inj_le`（鳩の巣原理）：`Fin a → Fin b` の単射があれば `a ≤ b` を帰納法で示し、これから `fin_equipotent_eq : Equipotent (Fin a) (Fin b) → a = b` を導く。
    3. `Fin k × Fin m ≃ Fin (k * m)` を `(i, j) ↦ i * m + j` と `(t / m, t % m)` で直接構成し、全単射の推移性から `n = k * m` と `m ∣ n` を結論する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s06-thm-lagrange",
  lean-note: [
    定理 2.6.4 の系として、有限群 $G$ の任意の元 $a$ の位数は $|G|$ を割り切り、とくに常に $a^(|G|) = e$ が成り立つ（フェルマーの小定理・オイラーの定理の一般化）。
  ],
)

#example-box(
  id: "v1-c02-s06-ex-lagrange-s3",
  num: "2.6.4'",
  title: "ラグランジュの定理の具体例（S₃ と位数 4 の不在）",
)[
  $|S_3| = 6$ なので、ラグランジュの定理より $S_3$ の部分群の位数は $6$ の約数 $1, 2, 3, 6$ のいずれかに限られる。とくに $S_3$ には位数 $4$ や位数 $5$ の部分群は*存在し得ない*。

  実際、すべての部分群を列挙すると：位数 1 は ${e}$、位数 2 は $chevron.l (1 2) chevron.r, chevron.l (1 3) chevron.r, chevron.l (2 3) chevron.r$、位数 3 は $A_3$、位数 6 は $S_3$ だけである。
]

#diagram-box(
  id: "v1-c02-s06-fig-lagrange-cosets",
  num: "2.6.1",
  title: "ラグランジュの定理：左剰余類による分割",
  file: "v1-c02-s06-fig-lagrange-cosets.svg",
  caption: [G はすべて同じ大きさ |H| の互いに素な左剰余類に分割されるため、|G| = [G : H] · |H| が成り立つ。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s06-col-galois",
  kind: "galois",
  title: "指数 [G : H] と体の拡大次数 [L : K]",
)[
  ガロア理論の基本定理のもとでは、中間体 $K subset.eq M subset.eq L$ に対する*体の拡大次数* $[M : K]$ と、対応する部分群 $H = op("Gal")(L\/M) <= G = op("Gal")(L\/K)$ の*指数* $[G : H]$ がぴったり一致する！つまりラグランジュの定理 $|G| = [G : H] |H|$ は、拡大次数の乗法公式 $[L : K] = [L : M][M : K]$ の鏡像なのである。
]

#column-box(
  id: "v1-c02-s06-col-category",
  kind: "category",
  title: "ファイバーバンドルとしての G → G/H",
)[
  射影 $G -> G \/ H$ は、どの点 $q in G \/ H$ の逆像（ファイバー）も $H$ と同一視できる（命題 2.6.3 (1)）。幾何学ではこの構造が「主 $H$ 束（principal $H$-bundle）」と呼ばれ、全空間 $G$ が底空間 $G \/ H$ 上にファイバー $H$ を乗せたものとして理解される。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s06-exer-prime-order",
  num: "2.6.1",
  title: "素数位数の群は巡回群である",
  problem: [
    位数 $p$（$p$ は素数）の群 $G$ は巡回群であることを、ラグランジュの定理から示せ。
  ],
  hint: [
    $a eq.not e$ なる元を 1 つとり、巡回部分群 $chevron.l a chevron.r$ の位数を考えよ。
  ],
  solution: [
    $p >= 2$ なので $a in G without {e}$ が存在する。$H = chevron.l a chevron.r$ は $G$ の部分群であり、$e, a in H$ より $|H| >= 2$。ラグランジュの定理より $|H| divides p$。$p$ は素数なので $|H| = p = |G|$、したがって $G = chevron.l a chevron.r$ は巡回群である。
  ],
)

#exercise-box(
  id: "v1-c02-s06-exer-fermat",
  num: "2.6.2",
  title: "オイラーの定理の導出",
  problem: [
    $n >= 2$ とし、$gcd(a, n) = 1$ のとき $a^(phi(n)) equiv 1 (mod n)$（ここで $phi(n) = |(ZZ \/ n ZZ)^(times)|$）であることを示せ。
  ],
  hint: [
    単元群 $G = (ZZ \/ n ZZ)^(times)$ にラグランジュの定理と定理 2.4.3 を適用する。
  ],
  solution: [
    $x = [a] in G = (ZZ \/ n ZZ)^(times)$ とし、その位数を $d$ とする。$H = chevron.l x chevron.r$ は位数 $d$ の部分群なので、ラグランジュの定理より $d divides |G| = phi(n)$。定理 2.4.3 より $x^(phi(n)) = 1$、すなわち $a^(phi(n)) equiv 1 (mod n)$。
  ],
)

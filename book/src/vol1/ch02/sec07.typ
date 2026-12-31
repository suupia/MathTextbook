#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec07_DoubleCosets.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.7 両側剰余類",
  summary: "2 つの部分群 H, K で左右から挟み込む両側剰余類 HxK。類別としての性質と、HxK がちょうど [H : H ∩ xKx⁻¹] 個の左 K 剰余類に分かれるという構造公式を 4 層証明で導きます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (2/2)", "第2章 2.7"),
)

左剰余類 $x K$ は片側だけの作用だが、左から $H$、右から $K$ を同時に掛けると*両側剰余類*（double coset）$H x K$ が得られる。これは後にシローの定理の証明や表現論（マッキーの公式）で決定的な役割を果たす。

== 2.7.1 両側剰余類による類別

#def-box(
  id: "v1-c02-s07-def-double-coset",
  num: "2.7.1",
  title: "両側剰余類",
)[
  群 $G$ の 2 つの部分群 $H, K <= G$ と元 $x in G$ に対して、
  $ H x K := { h x k mid(|) h in H, k in K } subset.eq G $
  を*両側剰余類*（$(H, K)$-double coset）という。両側剰余類全体の集合を $H backslash G \/ K$ と書く。
]

#prop-box(
  id: "v1-c02-s07-prop-double-coset-equiv",
  num: "2.7.2",
  title: "両側剰余類による類別",
)[
  $G$ 上の 2 項関係 $x ~ y :<==> y in H x K$（すなわち $exists h in H, exists k in K, y = h x k$）は同値関係であり、その同値類は $H x K$ に一致する。したがって異なる両側剰余類は互いに素である。
]

#proof4(
  id: "v1-c02-s07-prop-double-coset-equiv",
  title: "命題 2.7.2（両側剰余類による類別）",
  intuition: [
    $x$ を「左から $H$ 倍、右から $K$ 倍」する操作が群 $H times K$ の作用になっているため、軌道である $H x K$ は $G$ を互いに素に分割する。
  ],
  standard: [
    - *反射律*：$x = e x e in H x K$。
    - *対称律*：$y = h x k$ なら $x = h^(-1) y k^(-1) in H y K$。
    - *推移律*：$y = h_1 x k_1, z = h_2 y k_2$ なら $z = (h_2 h_1) x (k_1 k_2) in H x K$。
    よって同値関係であり、命題 1.2.2 (2) から異なる両側剰余類は互いに素である。
  ],
  detailed: [
    `doubleCosetSetoid H K` を定義し、`refl`, `symm`, `trans` の結合律変形を `simp only [gmul_assoc]` で検証している。非交和性は 1.2 節の `prop_equiv_class_disjoint_or_eq` をそのまま再利用する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s07-prop-double-coset-equiv",
)

#example-box(
  id: "v1-c02-s07-ex-double-coset-s3",
  num: "2.7.2'",
  title: "S₃ における両側剰余類分解",
)[
  $G = S_3$, $H = K = {e, (1 2)}$ とする。
  - $H e H = {e, (1 2)}$（大きさ 2）。
  - $H (1 3) H = {(1 3), (1 3 2), (1 2 3), (2 3)}$（大きさ 4）。
  $S_3 = H e H ⊔ H (1 3) H$ と非交和に分解される。また命題 2.7.3 の公式を検算すると、$H inter (1 3) H (1 3)^(-1) = {e, (1 2)} inter {e, (2 3)} = {e}$ なので
  $ |H (1 3) H| = (|H| dot |H|) / (|{e}|) = (2 times 2) / 1 = 4 $
  と一致する！
]

== 2.7.2 両側剰余類 HxK 内の左 K 剰余類の分解

#prop-box(
  id: "v1-c02-s07-prop-double-coset-decomp",
  num: "2.7.3",
  title: "両側剰余類 HxK 内の左 K 剰余類の個数",
)[
  両側剰余類 $H x K$ に含まれる左 $K$ 剰余類全体の集合は、$H$ の部分群 $H inter x K x^(-1)$ による左剰余類集合 $H \/ (H inter x K x^(-1))$ と対等である。とくに有限群では
  $
    |H x K| = [H : H inter x K x^(-1)] dot |K| = (|H| dot |K|) / (|H inter x K x^(-1)|)
  $
  が成り立つ。
]

#proof4(
  id: "v1-c02-s07-prop-double-coset-decomp",
  title: "命題 2.7.3（両側剰余類の大きさ）",
  intuition: [
    $H x K$ とは $x K$ を左から $H$ で動かしたときの集合である。$h_1 x K = h_2 x K$ となる条件は $(h_1 x)^(-1)(h_2 x) in K$、すなわち $h_1^(-1) h_2 in H inter x K x^(-1)$ なので、$H \/ (H inter x K x^(-1))$ と 1 対 1 に対応する。
  ],
  standard: [
    写像 $phi : H -> { q in G \/ K mid(|) q subset.eq H x K }$ を $phi(h) = h x K$ で定める。$phi$ は明らかに全射。さらに
    $
      h_1 x K = h_2 x K & <==> x^(-1) h_1^(-1) h_2 x in K \
                        & <==> h_1^(-1) h_2 in H inter x K x^(-1)
    $
    であるから、命題 1.2.6（写像の標準分解）より誘導写像
    $ overline(phi) : H \/ (H inter x K x^(-1)) -> { h x K mid(|) h in H } $
    は全単射である。各左 $K$ 剰余類の大きさは $|K|$ なので、有限群では $|H x K| = [H : H inter x K x^(-1)] |K|$ となる。
  ],
  detailed: [
    1. `stabSubgroup H K x` を `H.Elem` 上の部分群 `{ h : H.Elem // K.carrier (x⁻¹ * h.val * x) }` として定義する（単位元・積・逆元の閉性を直接検証）。
    2. `Quotient.lift` で `raw h := ⟨h x K, ⟨h, rfl⟩⟩` を持ち上げ、well-definedness と単射性の双方で恒等式 `(h₁ x)⁻¹ (h₂ x) = x⁻¹ (h₁⁻¹ h₂) x` を用いる。
    3. 全射性は定義そのものから直ちに従う。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s07-prop-double-coset-decomp",
  lean-note: [
    左剰余類とは違い、両側剰余類 $H x K$ の大きさは $x$ によって変わり得る（例：第 4 章で扱う $|H x H|$ の計算）。
  ],
)

#example-box(
  id: "v1-c02-s07-ex-bruhat",
  num: "2.7.3'",
  title: "GL₂(ℝ) のブリュア分解（幾何・線形代数的な両側剰余類）",
)[
  $G = op("GL")_2 (RR)$、$B$ を上三角可逆行列全体のなす部分群、$w = mat(0, 1; 1, 0)$ とおくと、
  $ op("GL")_2 (RR) = B ⊔ B w B $
  （2 つの両側剰余類のみ）に分解される。これはガウスの消去法（$(2, 1)$ 成分が $0$ か非零かの分類）そのものである。
]

#diagram-box(
  id: "v1-c02-s07-fig-double-cosets",
  num: "2.7.1",
  title: "S₃ の両側剰余類分解（不均一な大きさ）",
  file: "v1-c02-s07-fig-double-cosets.svg",
  caption: [片側剰余類とは異なり、両側剰余類の大きさは代表元 x に依存しうる。H = {e, (1 2)} のとき HeH は大きさ 2、H(1 3)H は大きさ 4 に分かれる。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s07-col-galois",
  kind: "galois",
  title: "両側剰余類とガロア群の制限",
)[
  有限次拡大や表現論では、部分群 $H, K <= G$ による両側剰余類 $H backslash G \/ K$ が「$H$ と $K$ の相対的な位置関係」を分類する。たとえば $G = op("GL")_n (K)$ において上三角行列のボレル部分群 $B$ をとると、$B backslash op("GL")_n (K) \/ B$ は対称群 $S_n$ と 1 対 1 に対応する（ブリュア分解）。
]

#column-box(
  id: "v1-c02-s07-col-category",
  kind: "category",
  title: "軌道・安定化群定理の原型",
)[
  命題 2.7.3 は、群 $H$ が左剰余類集合 $G \/ K$ に左掛け算で作用したときの「点 $x K$ の軌道」が $H x K \/ K$ であり、「安定化群」が $H inter x K x^(-1)$ であることの表現そのものである。これは第 4 章の軌道・安定化群定理の直接の原型である。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s07-exer-double-coset-size",
  num: "2.7.1",
  title: "両側剰余類の大きさが一定でない例",
  problem: [
    $G = S_3$, $H = K = { e, (1 2) }$ とおき、$G$ の両側剰余類 $H backslash G \/ H$ への分解をすべて求め、各両側剰余類の大きさが一定でないことを確かめよ。
  ],
  hint: [
    $H e H = H$ と、$x = (1 3)$ を含む $H (1 3) H$ を直接計算する。
  ],
  solution: [
    - $H e H = H = { e, (1 2) }$（大きさ 2）。
    - $H (1 3) H$ の計算：
      $
        H (1 3) H & = { (1 3), (1 2)(1 3), (1 3)(1 2), (1 2)(1 3)(1 2) } \
                  & = { (1 3), (1 3 2), (1 2 3), (2 3) }
      $
      （大きさ 4）。
    合計 $2 + 4 = 6 = |S_3|$ であり、$S_3$ は大きさ 2 と大きさ 4 の 2 つの両側剰余類に分かれる。
  ],
)

#exercise-box(
  id: "v1-c02-s07-exer-normal-double",
  num: "2.7.2",
  title: "K が正規なら両側剰余類は簡単になる",
  problem: [
    $K$ が正規部分群（$x K = K x$）なら、すべての $x in G$ に対し $H x K = (H K) x$ となることを示せ。
  ],
  hint: [
    $h x k = h (x k x^(-1)) x$ を考える。
  ],
  solution: [
    $K$ が正規なので $x K = K x$。よって $H x K = H (K x) = (H K) x$ である。
  ],
)

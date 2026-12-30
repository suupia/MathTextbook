#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec05_Localization.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.5 局所化と商体",
  summary: "整数環 ℤ から有理数体 ℚ を構成するアイデアを一般の可換環と乗法閉集合 S へ拡張し、局所化 S⁻¹R の構成・普遍性・整域の商体 Frac(R) を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "局所化 S⁻¹R",
    "商体 Frac(R)",
  ),
)

== 1.5.1 局所化 S⁻¹R とその普遍性

#def-box(
  id: "v2-c01-s05-def-localization",
  num: "1.5.1",
  title: "乗法閉集合と局所化 S⁻¹R",
)[
  可換環 $R$ の部分集合 $S subset.eq R$ が $1 in S$ かつ $a, b in S ==> a b in S$ を満たすとき、$S$ を*乗法閉集合*という。$R times S$ 上に同値関係
  $ (a, s) ~ (b, t) <==> exists u in S, quad u(t a - s b) = 0 $
  を定め、その商集合 $S^(-1) R$ に分数の和と積
  $ a/s + b/t = (t a + s b)/(s t), quad (a/s) dot (b/t) = (a b)/(s t) $
  を入れた可換環を $R$ の $S$ による*局所化*（localization）という。
]

#thm-box(
  id: "v2-c01-s05-thm-localization-ring",
  num: "1.5.2",
  title: "局所化 S⁻¹R の可換環構造",
)[
  $S^(-1) R$ 上の加法・乗法は well-defined で可換環をなし、自然な写像 $iota : R -> S^(-1) R, r |-> r/1$ はすべての $s in S$ を単元へ送る環準同型である。
]

#proof4(
  id: "v2-c01-s05-thm-localization-ring",
  title: "定理 1.5.2（局所化の環構造）",
  intuition: [
    $R$ が零因子を持つ場合でも、同値関係に補助因子 $u in S$ を入れておくことで推移律が壊れず、分数の和・積の規則がそのまま通用する。
  ],
  standard: [
    $(a, s) ~ (b, t)$ と $(b, t) ~ (c, w)$ のとき、$u t a = u s b$ かつ $v w b = v t c$ を満たす $u, v in S$ が取れる。すると
    $
      (u v t)(w a) = (v w)(u t a) = (v w)(u s b) = (u s)(v w b) = (u s)(v t c) = (u v t)(s c)
    $
    となり $u v t in S$ より推移律が成立。和・積の well-defined 性も同様に `u * v` を掛けて確認できる。
  ],
  detailed: [
    Lean 4 証明では `CommRing` 上に `Std.Associative` と `Std.Commutative` のローカルインスタンスを登録し、`ac_rfl` を駆使して局所化の全 12 公理を漏れなく機械検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s05-thm-localization-ring",
)

#example-box(
  id: "v2-c01-s05-ex-localization",
  num: "1.5.2'",
  title: "局所化の具体例：ℤ_(p) と ℤ[1/p]",
)[
  - *素イデアルでの局所化*：$S = ZZ without (p)$ とおくと、$ZZ_((p)) = {a\/b in QQ mid(bar) p ∤ b}$ は唯一の極大イデアル $(p)$ を持つ局所環になる。
  - *単一元の逆元添加*：$S = {1, p, p^2, dots}$ とおくと、$ZZ[1\/p] = {a\/p^k mid(bar) a in ZZ, k >= 0}$ が得られる。
]

#thm-box(
  id: "v2-c01-s05-thm-localization-univ",
  num: "1.5.3",
  title: "局所化の普遍性",
)[
  可換環準同型 $f : R -> T$ がすべての $s in S$ に対し $f(s) in T^times$（単元）を満たすならば、
  $ g compose iota = f $
  を満たす環準同型 $g : S^(-1) R -> T$ が*ただ 1 つ*存在する。
]

#proof4(
  id: "v2-c01-s05-thm-localization-univ",
  title: "定理 1.5.3（局所化の普遍性）",
  intuition: [
    $S$ の元を可逆にする「最も自由で無駄のない方法」が $S^(-1) R$ なので、$g(a\/s) := f(a) f(s)^(-1)$ と置く以外に選択肢がない。
  ],
  standard: [
    $g(a\/s) := f(a) f(s)^(-1)$ と定める。$(a, s) ~ (b, t)$ なら $u t a = u s b$（$u in S$）に $f$ を施し、可逆元 $f(u)$ を消去して $f(t) f(a) = f(s) f(b)$、さらに $f(s)^(-1) f(t)^(-1)$ を掛けて $f(a) f(s)^(-1) = f(b) f(t)^(-1)$ を得る。準同型性も分数計算そのものであり、一意性は $a\/s = (a\/1)(s\/1)^(-1)$ から従う。
  ],
  detailed: [
    Lean 4 では `Classical.choose` で逆元選択関数 `invOf` を作り、`inv_unique` と `inv_mul_s` を示して `g` の存在と一意性を厳密に証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s05-thm-localization-univ",
)

#example-box(
  id: "v2-c01-s05-ex-loc-univ",
  num: "1.5.3'",
  title: "普遍性の応用：ℤ → 𝔽_p (p ≠ 2) は ℤ[1/2] を経由する",
)[
  奇素数 $p$ に対し、$ZZ -> FF_p$ は $2$ を単元（$2 dot (p+1)\/2 equiv 1$）へ送るため、普遍性から環準同型 $ZZ[1\/2] -> FF_p$ が一意に定まる。一方 $ZZ -> FF_2$ は $2 |-> 0$ なので経由しない。
]

== 1.5.2 整域の商体 Frac(R)

#thm-box(
  id: "v2-c01-s05-thm-frac-field",
  num: "1.5.4",
  title: "整域の商体 Frac(R)",
)[
  整域 $R$ と $S = R without {0}$ に対し、局所化 $op("Frac")(R) := S^(-1) R$ は体であり、自然な写像 $iota : R -> op("Frac")(R)$ は単射環準同型である。
]

#proof4(
  id: "v2-c01-s05-thm-frac-field",
  title: "定理 1.5.4（整域の商体）",
  intuition: [
    零因子がなければすべての非零元を分母にでき、$a\/s eq.not 0$ なら $a eq.not 0$ だから逆元 $s\/a$ がいつでも作れる。
  ],
  standard: [
    $R$ は整域だから $S = R without {0}$ は乗法閉集合。$1\/1 = 0\/1$ ならある $u eq.not 0$ で $u dot 1 = u dot 0 = 0$ となり矛盾ゆえ $1 eq.not 0$。$a\/s eq.not 0$ なら $a eq.not 0$ より $a in S$、よって $(a\/s)(s\/a) = 1\/1$。また $a\/1 = b\/1$ なら $u a = u b$（$u eq.not 0$）より簡約して $a = b$ となり $iota$ は単射。
  ],
  detailed: [
    Lean 4 証明では `nonZeroSet R` 上で `cancel`（整域の簡約律）を導き、非零性・逆元存在・埋め込み単射性の 3 点を一括証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s05-thm-frac-field",
)

#example-box(
  id: "v2-c01-s05-ex-frac-field",
  num: "1.5.4'",
  title: "代表的な商体",
)[
  - $op("Frac")(ZZ) = QQ$（有理数体）。
  - $op("Frac")(K[x]) = K(x)$（体 $K$ 上の有理関数体）。
  - $op("Frac")(ZZ[i]) = QQ(i)$（ガウス有理数体）。
]

#diagram-box(
  id: "v2-c01-s05-fig-localization",
  num: "1.5.1",
  title: "局所化 S⁻¹R の普遍性の可換図式",
  file: "v2-c01-s05-fig-localization.svg",
  caption: [$S$ の元をすべて単元にする準同型 $f : R -> T$ は、局所化 $S^(-1) R$ を一意に経由する。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s05-col-galois",
  kind: "galois",
  title: "対称式と有理関数体のガロア理論",
)[
  商体として得られる有理関数体 $K(x_1, dots, x_n)$ 上で対称群 $S_n$ が変数を置換すると、その固定体は基本対称式が生成する体 $K(s_1, dots, s_n)$ になる。これが第4章の一般 $n$ 次方程式のガロア理論の舞台である。
]

#column-box(
  id: "v2-c01-s05-col-category",
  kind: "category",
  title: "開集合への制限と局所化（第3巻へ）",
)[
  幾何学的には、$R -> R_f$（単一元 $f$ での局所化）はアフィンスキーム $op("Spec")(R)$ における開集合 $D(f) = {P mid(bar) f in.not P}$ への制限に対応する。第3巻では局所化が完全関手かつ平坦である性質を学ぶ。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s05-exer-zp-local",
  num: "1.5.1",
  title: "局所環 ℤ_(p) の単元と極大イデアル",
  problem: [
    素数 $p$ に対し、$ZZ_((p)) = {a\/b in QQ mid(bar) p ∤ b}$ の単元全体と唯一の極大イデアルを求めよ。
  ],
  hint: [
    分数 $a\/b$ の逆数 $b\/a$ が再び $ZZ_((p))$ に属する条件を考える。
  ],
  solution: [
    単元は $p ∤ a$ かつ $p ∤ b$ なる $a\/b$。非単元はすべて $p divides a$ の形であり、これらはちょうど単項イデアル $p ZZ_((p))$ をなす。よって $p ZZ_((p))$ が唯一の極大イデアル。
  ],
)

#exercise-box(
  id: "v2-c01-s05-exer-zero-loc",
  num: "1.5.2",
  title: "0 ∈ S のときの局所化",
  problem: [
    乗法閉集合 $S$ が $0 in S$ を含むとき、$S^(-1) R$ は零環になることを示せ。
  ],
  hint: [
    同値関係の $u$ として $u = 0 in S$ を選ぶ。
  ],
  solution: [
    任意の $(a, s)$ に対し $u = 0 in S$ を取れば $0 dot (1 dot a - s dot 0) = 0$ より $a\/s = 0\/1$。よって $S^(-1) R = {0}$。
  ],
)

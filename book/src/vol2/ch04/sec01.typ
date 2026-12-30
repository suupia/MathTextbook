#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch04_Sec01_GaloisFT.lean"

#section-header(
  kicker: "第2巻 第4章 ガロア理論",
  title: "4.1 ガロア拡大とガロア理論の基本定理",
  summary: "いよいよガロア理論の頂上です。「体 L の中間体全体」と「ガロア群 Gal(L/K) の部分群全体」の間に、包含関係を逆にする完全な 1 対 1 対応があり、しかも「正規拡大 ⟺ 正規部分群」が成立するガロア理論の基本定理を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "ガロア接続",
    "ガロア理論の基本定理",
  ),
)

== 4.1.1 ガロア拡大・ガロア群・固定体

#def-box(
  id: "v2-c04-s01-def-galois-ext",
  num: "4.1.1",
  title: "ガロア拡大とガロア群",
)[
  有限拡大 $L\/K$ が*正規拡大*かつ*分離拡大*であるとき、$L\/K$ を*ガロア拡大*（Galois extension）という。$L$ の環自己同型であって $K$ の各元を固定するものの全体を*ガロア群*といい、
  $ op("Gal")(L\/K) := op("Aut")_K (L) $
  と書く。有限ガロア拡大では $|op("Gal")(L\/K)| = [L : K]$ が成り立つ。
]

#thm-box(
  id: "v2-c04-s01-thm-galois-group",
  num: "4.1.2",
  title: "ガロア群の群構造と固定体 Lᴴ の部分体性",
)[
  1. $op("Gal")(L\/K)$ は写像の合成に関して群をなす。
  2. 任意の部分集合 $H subset.eq op("Gal")(L\/K)$ に対し、*固定体*
  $ L^H := {x in L mid(bar) forall sigma in H, quad sigma(x) = x} $
  は $K$ と $L$ の中間体（$K subset.eq L^H subset.eq L$）である。
]

#proof4(
  id: "v2-c04-s01-thm-galois-group",
  title: "定理 4.1.2（ガロア群と固定体）",
  intuition: [
    $K$-自己同型の合成・逆写像は再び $K$-自己同型になる。また $sigma$ は環準同型だから、$sigma(a) = a, sigma(b) = b$ なら和・積・逆元もすべて $sigma$ で不変に保たれる。
  ],
  standard: [
    1. 恒等写像は $K$ を固定し、2 つの $K$-自己同型の合成も $K$ を固定する。逆写像 $sigma^(-1)$ も $sigma^(-1)(k) = sigma^(-1)(sigma(k)) = k$ より $K$ を固定する。
    2. $sigma$ は $0, 1, K$ を固定し、$a, b in L^H$ なら $sigma(a + b) = sigma(a) + sigma(b) = a + b$, $sigma(a b) = sigma(a) sigma(b) = a b$。$a eq.not 0$ なら $a dot sigma(a^(-1)) = sigma(a a^(-1)) = 1$ より $sigma(a^(-1)) = a^(-1)$。
  ],
  detailed: [
    Lean 4 では `galoisGroupInst` によって `Group (FieldAut K L inc)` インスタンスを構成し、`thm_fixed_field_closed` で固定体の全演算閉性を形式証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s01-thm-galois-group",
)

#example-box(
  id: "v2-c04-s01-ex-galois-group",
  num: "4.1.2'",
  title: "複素共役と ℚ(√2, √3) のガロア群",
)[
  - *$CC\/RR$*：$op("Gal")(CC\/RR) = {op("id"), tau}$（$tau$ は複素共役）$tilde.equiv C_2$。固定体は $CC^(chevron.l tau chevron.r) = RR$。
  - *$QQ(sqrt(2), sqrt(3))\/QQ$*：$sigma(sqrt(2)) = -sqrt(2), sigma(sqrt(3)) = sqrt(3)$ と $tau(sqrt(2)) = sqrt(2), tau(sqrt(3)) = -sqrt(3)$ が生成するクラインの四元群 $V_4 tilde.equiv C_2 times C_2$。
]

== 4.1.2 ガロア接続とガロア理論の基本定理

#thm-box(
  id: "v2-c04-s01-thm-galois-connection",
  num: "4.1.3",
  title: "中間体と部分群の包含反転ガロア接続",
)[
  中間体 $M$ に対して $op("Fix")(M) := {sigma in op("Gal")(L\/K) mid(bar) forall x in M, sigma(x) = x}$ と定める。このとき任意の中間体 $M$ と部分群 $H$ に対し、
  $ M subset.eq L^H <==> H subset.eq op("Fix")(M) $
  が成り立つ。さらに $M subset.eq L^(op("Fix")(M))$ かつ $H subset.eq op("Fix")(L^H)$。
]

#proof4(
  id: "v2-c04-s01-thm-galois-connection",
  title: "定理 4.1.3（ガロア接続）",
  intuition: [
    「$M$ のすべての元が $H$ のすべての元で止まる」という条件と、「$H$ のすべての元が $M$ のすべての元を止める」という条件は、量化子 $forall x in M$ と $forall sigma in H$ の順序を交換しただけの全く同じ論理式である！
  ],
  standard: [
    両辺とも $forall x in M, forall sigma in H, sigma(x) = x$ に等しい。$H = op("Fix")(M)$ を代入すれば $M subset.eq L^(op("Fix")(M))$、$M = L^H$ を代入すれば $H subset.eq op("Fix")(L^H)$ が直ちに従う。
  ],
  detailed: [
    Lean 4 証明では `thm_galois_connection` により 3 つの性質を 3 行で完全証明している。これこそ「ガロア接続」という圏論用語の名前の由来である（第1巻 2.3 節の部分群生成との対比！）。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s01-thm-galois-connection",
)

#example-box(
  id: "v2-c04-s01-ex-galois-conn",
  num: "4.1.3'",
  title: "包含反転の具体例：ℚ(√2, √3) ⊂ ℚ(√2, √3)",
)[
  $M_1 = QQ(sqrt(2)) subset QQ(sqrt(2), sqrt(3)) = M_2$ に対し、$op("Fix")(M_2) = {op("id")} subset {op("id"), tau} = op("Fix")(M_1)$ と包含関係がきれいに逆転する。
]

#thm-box(
  id: "v2-c04-s01-thm-galois-ft",
  num: "4.1.4",
  title: "ガロア理論の基本定理",
)[
  有限次ガロア拡大 $L\/K$（ガロア群 $G = op("Gal")(L\/K)$）に対し、対応
  $ M |-> op("Gal")(L\/M), quad H |-> L^H $
  は「$L\/K$ の中間体全体」と「$G$ の部分群全体」の間の*包含関係を逆にする 1 対 1 対応*であり、さらに次が成り立つ。
  1. $[L : M] = |op("Gal")(L\/M)|$ および $[M : K] = [G : op("Gal")(L\/M)]$。
  2. 中間体 $M\/K$ が正規拡大（すなわちガロア拡大）$<==>$ $op("Gal")(L\/M) ⊴ G$（正規部分群）。
  3. このとき制限準同型 $sigma |-> sigma|_M$ は群同型
  $ op("Gal")(M\/K) tilde.equiv G \/ op("Gal")(L\/M) $
  を誘導する。
]

#proof4(
  id: "v2-c04-s01-thm-galois-ft",
  title: "定理 4.1.4（ガロア理論の基本定理）",
  intuition: [
    アルティンの補題（$|H| = [L : L^H]$）と塔の公式・定理 4.1.3 を組み合わせると、$M = L^(op("Fix")(M))$ と $H = op("Fix")(L^H)$ の両方が完全に一致し、双射になる！　さらに正規性のもとで制限写像 $G -> op("Gal")(M\/K)$ に第1準同型定理（第1巻 2.10 節）を適用すれば商群同型が出る。
  ],
  standard: [
    $L\/K$ がガロア拡大なら任意の中間体 $M$ に対し $L\/M$ もガロア拡大（命題 3.4.3）。よって $|op("Gal")(L\/M)| = [L : M]$。一方、アルティンの補題から $[L : L^H] = |H|$ が成り立つため、ガロア接続（定理 4.1.3）の包含 $M subset.eq L^(op("Fix")(M))$ と $H subset.eq op("Fix")(L^H)$ はともに等号となる。

    正規性：$M\/K$ が正規なら任意の $sigma in G$ が $sigma(M) = M$ を満たすため、制限準同型 $op("res") : G -> op("Gal")(M\/K)$ が定まる。その核はちょうど $op("Gal")(L\/M)$（ゆえに正規部分群）。全射性は $M$ 上の埋め込みが $L$ 上へ延長できることから従い、第1準同型定理より $op("Gal")(M\/K) tilde.equiv G\/op("Gal")(L\/M)$。
  ],
  detailed: [
    Lean 4 スニペットでは、包含反転双射の核 `thm_galois_ft_bijection` と制限準同型の核の正規性 `thm_galois_ft_normal_ker`（第1巻 2.8 節 `thm_ker_isNormal` の直接適用）を形式検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c04-s01-thm-galois-ft",
)

#example-box(
  id: "v2-c04-s01-ex-galois-ft-s3",
  num: "4.1.4'",
  title: "x³ - 2 の分解体 ℚ(∛2, ω) と S₃ の完全対応",
)[
  $L = QQ(root(3, 2), omega)$ のガロア群は $S_3$（位数 6）である（第1巻 2.3 節の $S_3$ 部分群束と比較せよ！）：
  - $S_3$（位数 6）$arrow.l.r$ $QQ$（次数 1）
  - $A_3 = chevron.l sigma chevron.r ⊴ S_3$（位数 3）$arrow.l.r$ $QQ(omega)$（次数 2、正規拡大！）
  - $chevron.l tau chevron.r$, $chevron.l sigma tau chevron.r$, $chevron.l sigma^2 tau chevron.r$（位数 2、非正規）$arrow.l.r$ $QQ(root(3, 2))$, $QQ(omega root(3, 2))$, $QQ(omega^2 root(3, 2))$（次数 3、非正規！）
  - ${e}$（位数 1）$arrow.l.r$ $L$（次数 6）
]

#diagram-box(
  id: "v2-c04-s01-fig-galois-ft",
  num: "4.1.1",
  title: "ℚ(∛2, ω)/ℚ の中間体束と S₃ の部分群束の反転対応",
  file: "v2-c04-s01-fig-galois-ft.svg",
  caption: [左：中間体の包含格子。右：ガロア群 $S_3$ の部分群束。正規部分群 $A_3$ だけが正規中間体 $QQ(omega)$ に対応する。],
)

== 発展コラム

#column-box(
  id: "v2-c04-s01-col-galois",
  kind: "galois",
  title: "無限次ガロア理論とクルル位相（第3巻へ）",
)[
  無限次ガロア拡大（例：$overline(QQ)\/QQ$）ではすべての部分群が中間体に対応するとは限らない。そこで $op("Gal")(L\/K)$ に*クルル位相*（射有限位相）を入れると、「中間体全体」と「*閉*部分群全体」が 1 対 1 に対応する（第3巻 1.3–1.4 節）。
]

#column-box(
  id: "v2-c04-s01-col-category",
  kind: "category",
  title: "グロタンディークのガロア理論",
)[
  ガロア理論は、圏論的には「有限エタール $K$-代数全体の圏」と「連続 $op("Gal")(K^("sep")\/K)$-集合の圏」のあいだの*反変圏同値*として統一される。これは基本群 $pi_1$ と被覆空間のガロア対応とも全く同じ構造である。
]

== 演習問題

#exercise-box(
  id: "v2-c04-s01-exer-v4-subfields",
  num: "4.1.1",
  title: "ℚ(√2, √3) のすべての中間体",
  problem: [
    ガロア理論の基本定理を用いて、$QQ(sqrt(2), sqrt(3))\/QQ$ の中間体をすべて列挙せよ。
  ],
  hint: [
    ガロア群 $V_4 tilde.equiv C_2 times C_2$ には位数 2 の部分群がちょうど 3 つある。
  ],
  solution: [
    $V_4$ の部分群は ${e}$, $chevron.l sigma chevron.r$, $chevron.l tau chevron.r$, $chevron.l sigma tau chevron.r$, $V_4$ の 5 つ。対応する中間体は $QQ(sqrt(2), sqrt(3))$, $QQ(sqrt(3))$, $QQ(sqrt(2))$, $QQ(sqrt(6))$, $QQ$ のちょうど 5 つ。
  ],
)

#exercise-box(
  id: "v2-c04-s01-exer-non-galois-fix",
  num: "4.1.2",
  title: "非ガロア拡大 ℚ(∛2)/ℚ の自己同型群",
  problem: [
    $op("Aut")_QQ (QQ(root(3, 2)))$ が自明群 ${op("id")}$ であることを示し、なぜ基本定理の条件「正規性」が不可欠か説明せよ。
  ],
  hint: [
    $sigma(root(3, 2))$ は $x^3 - 2$ の実根でなければならない。
  ],
  solution: [
    $QQ(root(3, 2)) subset RR$ なので、$sigma(root(3, 2))$ は $x^3 - 2 = 0$ の実根、すなわち $root(3, 2)$ 自身しかない。よって $|op("Aut")| = 1 < 3 = [QQ(root(3, 2)) : QQ]$ となり、固定体は $QQ(root(3, 2)) eq.not QQ$ で基本定理の双射が崩れる。
  ],
)

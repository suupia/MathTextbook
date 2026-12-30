#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec04_PrimeMaximal.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.4 素イデアル・極大イデアル",
  summary: "可換環の最も重要な 2 種類のイデアルである素イデアルと極大イデアルを、商環の「整域性」「体性」によって完全に特徴づけ、ツォルンの補題を用いたクルルの定理（極大イデアルの存在）まで形式証明します。",
  badges: (
    "Lean 4 Verified",
    "素イデアル",
    "極大イデアル・クルルの定理",
  ),
)

== 1.4.1 素イデアルと極大イデアルの特徴づけ

#def-box(
  id: "v2-c01-s04-def-prime-max",
  num: "1.4.1",
  title: "素イデアルと極大イデアル",
)[
  可換環 $R$ の真イデアル（$1 in.not I$）について：
  - $a b in P ==> (a in P or b in P)$ を満たすとき、$P$ を*素イデアル*（prime ideal）という。
  - $M subset.eq I subset R$ となるイデアルが $I = M$ しかないとき、$M$ を*極大イデアル*（maximal ideal）という。
]

#thm-box(
  id: "v2-c01-s04-thm-prime-iff-domain",
  num: "1.4.2",
  title: "素イデアル ⟺ 商環が整域",
)[
  可換環 $R$ のイデアル $P$ について、
  $ P "が素イデアル" <==> R\/P "が整域". $
]

#proof4(
  id: "v2-c01-s04-thm-prime-iff-domain",
  title: "定理 1.4.2（素イデアルと整域）",
  intuition: [
    $x in P$ を「$overline(x) = 0$ in $R\/P$」と翻訳するだけで、真イデアル条件が $overline(1) eq.not 0$ に、素条件が「$overline(a) overline(b) = 0 ==> overline(a) = 0 or overline(b) = 0$」にそのまま変わる。
  ],
  standard: [
    $pi(a) = 0 <==> a in P$ という辞書を用いて、
    $
      1 in.not P &<==> pi(1) eq.not 0, \
      a b in P ==> (a in P or b in P) &<==> pi(a) pi(b) = 0 ==> (pi(a) = 0 or pi(b) = 0).
    $
  ],
  detailed: [
    Lean 4 証明では補題 `mkQ_eq_zero_iff`（`mkQ P a = 0 ↔ P.carrier a`）を先に示し、`Quotient.inductionOn₂` で両方向を一気に閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s04-thm-prime-iff-domain",
)

#example-box(
  id: "v2-c01-s04-ex-prime",
  num: "1.4.2'",
  title: "素イデアルの例",
)[
  - *$(0) subset ZZ$*：$ZZ\/(0) tilde.equiv ZZ$ は整域なので素イデアル（ただし極大ではない）。
  - *$(x) subset ZZ[x]$*：$ZZ[x]\/(x) tilde.equiv ZZ$ は整域なので素イデアルだが、体でないため極大ではない（実際 $(x) subset (2, x) subset ZZ[x]$）。
]

#thm-box(
  id: "v2-c01-s04-thm-max-iff-field",
  num: "1.4.3",
  title: "極大イデアル ⟺ 商環が体",
)[
  可換環 $R$ のイデアル $M$ について、
  $ M "が極大イデアル" <==> R\/M "が体". $
]

#proof4(
  id: "v2-c01-s04-thm-max-iff-field",
  title: "定理 1.4.3（極大イデアルと体）",
  intuition: [
    $M$ より真に大きいイデアルが $R$ しかないことは、「$a in.not M$ なら $M + (a) = R$、すなわち $m + r a = 1$ と書ける」＝「$overline(a)$ に逆元 $overline(r)$ がある」ことと全く同じである！
  ],
  standard: [
    ($==>$) $a in.not M$ のとき $M subset M + (a)$ なので極大性から $1 in M + (a)$。よって $m + r a = 1$（$m in M, r in R$）となり、$R\/M$ において $overline(a) overline(r) = overline(1)$。

    ($<==$) $M subset.eq I subset R$ とし、$x in I without M$ を取る。$overline(x) eq.not 0$ より $R\/M$ における逆元 $overline(r)$ が存在し、$x r - 1 in M subset.eq I$。$x r in I$ より $1 in I$ となり $I$ が真イデアルであることに矛盾する。
  ],
  detailed: [
    Lean 4 証明ではイデアル `addPrincipal M a` を定義して `M + (a)` がイデアルであることを検証した上で、逆元の存在と極大性の同値を `Quotient.inductionOn` と背理法で完全に形式化している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s04-thm-max-iff-field",
)

#example-box(
  id: "v2-c01-s04-ex-max",
  num: "1.4.3'",
  title: "極大イデアルによる体の構成",
)[
  - *$(p) subset ZZ$*（$p$ 素数）：$ZZ\/(p) = FF_p$（有限体）なので極大。
  - *$(x^2 + 1) subset RR[x]$*：$RR[x]\/(x^2 + 1) tilde.equiv CC$ は体なので極大。
  - *$(2, x) subset ZZ[x]$*：$ZZ[x]\/(2, x) tilde.equiv FF_2$ は体なので極大。
]

== 1.4.2 クルルの定理

#cor-box(
  id: "v2-c01-s04-cor-max-is-prime",
  num: "1.4.4",
  title: "極大イデアルは素イデアル ＋ クルルの定理",
)[
  1. 可換環の極大イデアルはすべて素イデアルである。
  2. （*クルルの定理*）可換環 $R$ の任意の真イデアル $I$ を含む極大イデアル $M$ が存在する。
]

#proof4(
  id: "v2-c01-s04-cor-max-is-prime",
  title: "系 1.4.4（極大 ⇒ 素・クルルの定理）",
  intuition: [
    (1) 体は整域だから（定理 1.4.2・1.4.3）。(2) $I$ を含む真イデアルの鎖の和集合は $1$ を含まないので再び真イデアルになり、ツォルンの補題（第1巻 1.3 節）が極大元を保証する。
  ],
  standard: [
    (1) $M$ 極大 $==>$ $R\/M$ 体 $==>$ $R\/M$ 整域 $==>$ $M$ 素。

    (2) $cal(P) = {J subset R mid(bar) I subset.eq J}$ を包含関係で半順序づける。鎖 $cal(C) subset.eq cal(P)$ に対し $U = I union ⋃_(J in cal(C)) J$ を取ると、全順序性から $U$ はイデアルであり、$1$ はどの $J$ にも入らないので $1 in.not U$。よってツォルンの補題より極大元 $M in cal(P)$ が存在し、これが求める極大イデアルである。
  ],
  detailed: [
    Lean 4 では `MathTextbook.Vol1.Ch01.thm_zorn_lemma` を直接 import して呼び出しており、第1巻で形式化した選択公理・ツォルンの補題がそのまま第2巻の環論（クルルの定理）に接続されている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s04-cor-max-is-prime",
)

#diagram-box(
  id: "v2-c01-s04-fig-prime-max",
  num: "1.4.1",
  title: "イデアルの性質と商環の対応",
  file: "v2-c01-s04-fig-prime-max.svg",
  caption: [真イデアル ⊃ 素イデアル ⊃ 極大イデアル の包含関係と、商環 $R\/I$（非零環・整域・体）との完全な対応。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s04-col-galois",
  kind: "galois",
  title: "代数閉包の存在とクルルの定理",
)[
  第3章 3.2 節で「任意の体 $K$ は代数閉包を持つ」ことを示す際、多項式環に無限個の不定元を入れた巨大環の真イデアルをクルルの定理で極大イデアルへ拡張する（アルティンの証明）。
]

#column-box(
  id: "v2-c01-s04-col-category",
  kind: "category",
  title: "Spec(R) と代数幾何（第3巻へ）",
)[
  可換環 $R$ の素イデアル全体 $op("Spec")(R)$ にザリスキー位相を入れた空間は、代数幾何学における*アフィンスキーム*の台空間になる。環準同型 $phi : R -> S$ は逆像 $P |-> phi^(-1)(P)$ によって連続写像 $op("Spec")(S) -> op("Spec")(R)$ を誘導する（反変関手）。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s04-exer-zx-x",
  num: "1.4.1",
  title: "ℤ[x] の (x) が素だが極大でない理由",
  problem: [
    $ZZ[x]$ のイデアル $(x)$ が素イデアルであり、かつ極大イデアルでないことを商環の同型を用いて示せ。
  ],
  hint: [
    定数項を取り出す全射準同型 $ZZ[x] -> ZZ$ の核を考える。
  ],
  solution: [
    $f(p) = p(0)$ は全射で $ker(f) = (x)$ だから $ZZ[x]\/(x) tilde.equiv ZZ$。$ZZ$ は整域なので $(x)$ は素だが、$ZZ$ は体ではないので $(x)$ は極大ではない。
  ],
)

#exercise-box(
  id: "v2-c01-s04-exer-fin-domain",
  num: "1.4.2",
  title: "有限整域は体",
  problem: [
    有限集合である整域 $R$ は必ず体であることを示せ。
  ],
  hint: [
    $a eq.not 0$ に対し、左掛け算 $x |-> a x$ が単射であることを確認する。
  ],
  solution: [
    $a x = a y$ なら $a(x - y) = 0$、整域性から $x = y$。有限集合から自分自身への単射は全射（第1巻 1.1 節）なので $a b = 1$ となる $b in R$ が存在する。
  ],
)

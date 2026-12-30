#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch03_Sec02_SplittingAlgClosure.lean"

#section-header(
  kicker: "第2巻 第3章 体論の基本",
  title: "3.2 分解体と代数閉包の存在",
  summary: "「方程式の解が存在する世界」を抽象的に構成するのがクロネッカーの定理と分解体・代数閉包です。クルルの定理（ツォルンの補題）によって任意の体が代数閉包を持つ仕組みと、代数閉体の同値特徴づけを学びます。",
  badges: (
    "Lean 4 Verified",
    "クロネッカーの定理",
    "分解体・代数閉包",
  ),
)

== 3.2.1 クロネッカーの定理と分解体

#thm-box(
  id: "v2-c03-s02-thm-kronecker-root",
  num: "3.2.1",
  title: "クロネッカーの定理",
)[
  体 $K$ 上の定数でない多項式 $f(x) in K[x]$（$deg f >= 1$）に対し、$K$ の拡大体 $L$ と元 $alpha in L$ が存在して $f(alpha) = 0$ を満たす。
]

#proof4(
  id: "v2-c03-s02-thm-kronecker-root",
  title: "定理 3.2.1（クロネッカーの定理）",
  intuition: [
    $f$ の既約因子 $p$ を 1 つ取って商環 $L = K[x]\/(p)$ を作れば、$L$ は体になり、しかも剰余類 $alpha := overline(x)$ を $p$ に代入すると $p(overline(x)) = overline(p(x)) = 0$ になる！
  ],
  standard: [
    $K[x]$ は PID（UFD）だから $f$ は既約因子 $p(x)$ を持つ。命題 3.1.4 より $L := K[x]\/(p)$ は $K$ を含む体である。自然な射影 $pi : K[x] -> L$ において $alpha := pi(x)$ とおくと、$p(alpha) = pi(p(x)) = 0$ であり、$p divides f$ より $f(alpha) = 0$。
  ],
  detailed: [
    Lean 4 では `thm_kronecker_quot_root` において `QuotRing (principalIdeal f)` が体であることと `quotProj (principalIdeal f) f = 0` を同時に証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s02-thm-kronecker-root",
)

#example-box(
  id: "v2-c03-s02-ex-splitting",
  num: "3.2.1'",
  title: "x³ - 2 の最小分解体",
)[
  $f(x) = x^3 - 2 in QQ[x]$ の 3 つの根は $root(3, 2), omega root(3, 2), omega^2 root(3, 2)$（$omega = e^(2 pi i \/ 3)$）。
  1 つの根だけ添加した $QQ(root(3, 2))$（次数 3）は他の 2 根を含まないため分解体ではない。$omega$ も添加した $L = QQ(root(3, 2), omega)$ が最小分解体であり、$[L : QQ] = 6$。
]

== 3.2.2 代数閉包の存在と同値条件

#def-box(
  id: "v2-c03-s02-def-alg-closed",
  num: "3.2.2",
  title: "代数閉体と代数閉包",
)[
  体 $Omega$ 上の任意の非定数多項式 $f(x) in Omega[x]$ が $Omega$ 内に根を持つとき、$Omega$ を*代数閉体*という。体 $K$ の拡大体 $overline(K)$ が「$K$ 上代数的」かつ「代数閉体」であるとき、$overline(K)$ を $K$ の*代数閉包*という。
]

#thm-box(
  id: "v2-c03-s02-thm-alg-closed-equiv",
  num: "3.2.3",
  title: "代数閉体の同値特徴づけ",
)[
  体 $Omega$ について、次は同値である。
  1. 任意の $deg f >= 1$ なる $f in Omega[x]$ が $Omega$ 内に根を持つ。
  2. 任意の $f in Omega[x]$ が $Omega[x]$ 内で 1 次式の積に完全分解する。
]

#proof4(
  id: "v2-c03-s02-thm-alg-closed-equiv",
  title: "定理 3.2.3（代数閉体の同値条件）",
  intuition: [
    根 $a$ を 1 つ見つけたら因数定理で $x - a$ をくくり出して次数を 1 下げる。これを帰納的に繰り返せば 1 次式の積になる。
  ],
  standard: [
    (1 $==>$ 2) $deg f$ に関する帰納法。$deg f = 0$ なら明らか。$deg f >= 1$ なら根 $a in Omega$ により $f = (x - a) g$（$deg g = deg f - 1$）。帰納法の仮定で $g$ が 1 次式の積に分解するので $f$ も分解する。
    (2 $==>$ 1) $deg f >= 1$ の完全分解から 1 次因子 $x - a$ を取り出せば $f(a) = 0$。
  ],
  detailed: [
    Lean 4 では次数と因数分解の帰納構造を抽象化した `thm_alg_closed_iff_splits` を証明している。さらに「任意の体 $K$ が代数閉包を持つ」こと（アルティンの定理）は、すべてのモニック多項式 $f$ に変数 $X_f$ を用意した巨大多項式環で $(f(X_f))$ が真イデアルであることを確認し、クルルの定理（系 1.4.4）で極大イデアルを取ることで証明される。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s02-thm-alg-closed-equiv",
)

#example-box(
  id: "v2-c03-s02-ex-alg-closed",
  num: "3.2.3'",
  title: "代数閉体の例と非例",
)[
  - *代数閉体*：複素数体 $CC$（代数学の基本定理；第4章 4.7 節）、$QQ$ の $CC$ 内での代数閉包 $overline(QQ)$（代数的数全体）。
  - *代数閉体でない*：$QQ, RR$（$x^2 + 1$ に根なし）、および*すべての有限体 $FF_q$*（$1 + product_(a in FF_q) (x - a)$ に根なし）。
]

#diagram-box(
  id: "v2-c03-s02-fig-splitting",
  num: "3.2.1",
  title: "クロネッカーの定理から分解体・代数閉包へ",
  file: "v2-c03-s02-fig-splitting.svg",
  caption: [1 つの根を添加するクロネッカーの定理を繰り返し適用して分解体と代数閉包を得る流れ。],
)

== 発展コラム

#column-box(
  id: "v2-c03-s02-col-galois",
  kind: "galois",
  title: "なぜ代数閉包を固定すると楽になるか",
)[
  ガロア理論では、すべての拡大体と中間体を 1 つの代数閉包 $overline(K)$ の中に埋め込んで考えることで、「$K$-埋め込み $L arrow.r.hook overline(K)$」の合成や合成体 $L_1 L_2$ を同一の宇宙の中で明快に扱えるようになる。
]

#column-box(
  id: "v2-c03-s02-col-category",
  kind: "category",
  title: "有限体は代数閉体になりえない",
)[
  素数の無限性に関するユークリッドの証明と全く同じアイデアで、有限体 $FF_q$ 上に $1 + product_(a in FF_q) (x - a)$ を作るとどの元を代入しても $1 eq.not 0$ になる。
]

== 演習問題

#exercise-box(
  id: "v2-c03-s02-exer-finite-not-algclosed",
  num: "3.2.1",
  title: "有限体は代数閉体でない",
  problem: [
    任意の有限体 $FF_q$ が代数閉体でないことを明示的な多項式を構成して示せ。
  ],
  hint: [
    $f(x) = 1 + product_(a in FF_q) (x - a)$ の値を考える。
  ],
  solution: [
    $deg f = q >= 2$。任意の $b in FF_q$ に対し積の因子に $(b - b) = 0$ が現れるため $f(b) = 1 eq.not 0$。よって $f$ は $FF_q$ 内に根を持たない。
  ],
)

#exercise-box(
  id: "v2-c03-s02-exer-split-deg",
  num: "3.2.2",
  title: "n 次多項式の分解体の拡大次数上界",
  problem: [
    $deg f = n$ なる $f in K[x]$ の最小分解体 $L$ について $[L : K] <= n!$ を示せ。
  ],
  hint: [
    $n$ に関する帰納法と塔の公式を使う。
  ],
  solution: [
    根 $alpha_1$ を添加すると最小多項式の次数は $n$ 以下ゆえ $[K(alpha_1) : K] <= n$。$K(alpha_1)$ 上で $f(x) = (x - alpha_1) g(x)$（$deg g = n - 1$）となり、帰納法の仮定から $[L : K(alpha_1)] <= (n - 1)!$。塔の公式より $[L : K] <= n dot (n - 1)! = n!$。
  ],
)

#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec07_NoetherianArtinian.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.7 ネーター環・アルティン環",
  summary: "環論の基本の締めくくりとして、イデアルの昇鎖条件（ネーター環）と降鎖条件（アルティン環）を扱います。ネーター環の極大元条件との同値性、およびアルティン整域が体であることを形式証明し、代数幾何・非可換環論へ展望を開きます。",
  badges: (
    "Lean 4 Verified",
    "ネーター環",
    "アルティン環",
  ),
)

== 1.7.1 ネーター環の同値条件

#def-box(
  id: "v2-c01-s07-def-noether-artin",
  num: "1.7.1",
  title: "ネーター環（ACC）とアルティン環（DCC）",
)[
  可換環 $R$ について：
  - イデアルの任意の昇鎖 $I_0 subset.eq I_1 subset.eq I_2 subset.eq dots.c$ が有限で停留するとき（$exists N, forall n >= N, I_n = I_N$）、$R$ を*ネーター環*（Noetherian ring）という。
  - イデアルの任意の降鎖 $I_0 supset.eq I_1 supset.eq I_2 supset.eq dots.c$ が有限で停留するとき、$R$ を*アルティン環*（Artinian ring）という。
]

#thm-box(
  id: "v2-c01-s07-thm-noetherian-equiv",
  num: "1.7.2",
  title: "ネーター環の同値条件（ACC ⟺ 極大元条件）",
)[
  可換環 $R$ について、次は同値である。
  1. $R$ は昇鎖条件（ACC）を満たす（ネーター環）。
  2. $R$ の任意の空でないイデアル族 $cal(S)$ は包含関係に関する極大元を持つ。
]

#proof4(
  id: "v2-c01-s07-thm-noetherian-equiv",
  title: "定理 1.7.2（ネーター環の同値条件）",
  intuition: [
    極大元がないイデアル族からは、次々と真に大きいイデアルを選び続けることで無限に伸びる昇鎖が作れてしまう（従属選択）。逆に極大元条件があれば、昇鎖の集合族に極大元を取った瞬間に停留が確定する。
  ],
  standard: [
    (1 $==>$ 2) 空でない族 $cal(S)$ に極大元がないと仮定すると、$I_0 in cal(S)$ を出発点に $I_n subset I_(n+1) in cal(S)$ を無限に選べて ACC に矛盾する。

    (2 $==>$ 1) 昇鎖 $(I_n)$ がなす族 $cal(S) = {I_n mid(bar) n in NN}$ は空でないから極大元 $I_N$ を持つ。すると任意の $n >= N$ に対し $I_N subset.eq I_n$ と極大性から $I_n = I_N$ となる。
  ],
  detailed: [
    Lean 4 証明では `buildAscChain` によって `Classical.choose` による昇鎖構成をトップレベルで再帰定義し、`thm_noetherian_iff_maximal` で双方向を完全に形式化している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s07-thm-noetherian-equiv",
)

#example-box(
  id: "v2-c01-s07-ex-noether",
  num: "1.7.2'",
  title: "ネーター環と非ネーター環",
)[
  - *ネーター環*：すべての体、すべての PID（$ZZ$, $K[x]$）、さらにヒルベルトの基底定理より多変数多項式環 $K[x_1, dots, x_n]$ やその剰余環。
  - *非ネーター環*：無限変数多項式環 $K[x_1, x_2, x_3, dots]$（昇鎖 $(x_1) subset (x_1, x_2) subset (x_1, x_2, x_3) subset dots.c$ が止まらない）。
]

== 1.7.2 アルティン整域は体である

#thm-box(
  id: "v2-c01-s07-thm-artinian-domain-field",
  num: "1.7.3",
  title: "アルティン整域は体である",
)[
  降鎖条件（DCC）を満たす整域 $R$ は必ず体である。
]

#proof4(
  id: "v2-c01-s07-thm-artinian-domain-field",
  title: "定理 1.7.3（アルティン整域は体）",
  intuition: [
    $a eq.not 0$ のとき、$(a) supset.eq (a^2) supset.eq (a^3) supset.eq dots.c$ という降鎖はいつか $(a^N) = (a^(N+1))$ で止まる。すると $a^N = c a^(N+1)$ から $a^N$ を消去すれば $c a = 1$ が得られる！
  ],
  standard: [
    任意の $a in R without {0}$ に対し降鎖 $(a^0) supset.eq (a^1) supset.eq (a^2) supset.eq dots.c$ を考えると、DCC よりある $N$ で $(a^N) = (a^(N+1))$。よって $a^N = c a^(N+1)$ を満たす $c in R$ が存在する。整域性より $a^N eq.not 0$ を消去すると $1 - c a = 0$、すなわち $a c = 1$ となり $a$ は可逆元。
  ],
  detailed: [
    Lean 4 では `rpow a n` を定義して `f n := principalIdeal (rpow a n)` の降鎖を作り、帰納法で `rpow a n ≠ 0` を示した後に `IntegralDomain.mul_eq_zero` で簡約している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s07-thm-artinian-domain-field",
)

#example-box(
  id: "v2-c01-s07-ex-artin",
  num: "1.7.3'",
  title: "アルティン環の例と反例",
)[
  - *アルティン環*：有限環（例：$ZZ\/n ZZ$、$FF_p [x]\/(x^k)$）や体上の有限次元多元環（例：$K[epsilon]\/(epsilon^2)$）。
  - *ネーターだがアルティンでない*：$ZZ$ は降鎖 $(2) supset (4) supset (8) supset dots.c$ が止まらない（整域で体でもないため定理 1.7.3 の対偶からも明らか）。
]

#diagram-box(
  id: "v2-c01-s07-fig-noether-artin",
  num: "1.7.1",
  title: "昇鎖条件（ネーター）と降鎖条件（アルティン）",
  file: "v2-c01-s07-fig-noether-artin.svg",
  caption: [ネーター環の昇鎖安定化（ACC）とアルティン環の降鎖安定化（DCC）。整域上で DCC を課すと $(a^N)=(a^(N+1))$ から体になる。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s07-col-galois",
  kind: "galois",
  title: "代数幾何と非可換環（第3巻へ）",
)[
  可換環における「有限生成イデアル」と「ネーター環」は、代数多様体が有限個の多項式方程式で切り出せること（ヒルベルトの基底定理）と表裏一体である。一方、非可換環ではアルティン半単純環の理論（アルティン–ウェダーバーン定理）が有限群の表現論（第3巻第5章）の基礎となる。
]

#column-box(
  id: "v2-c01-s07-col-category",
  kind: "category",
  title: "ネーター性の閉性と完全系列",
)[
  ネーター環の剰余環・局所化は再びネーター環である。さらに第2章では、ネーター性を「環上の加群」へ拡張し、短完全系列 $0 -> L -> M -> N -> 0$ のもとで $M$ ネーター $<==> L, N$ ネーターであることを示す。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s07-exer-z-not-artin",
  num: "1.7.1",
  title: "ℤ がアルティンでないこと",
  problem: [
    $ZZ$ がアルティン環でないことを直接の降鎖と定理 1.7.3 の両方で説明せよ。
  ],
  hint: [
    $(2^n)$ が狭義減少することを見る。
  ],
  solution: [
    $2^n in (2^n) without (2^(n+1))$ なので $(2) supset (4) supset (8) supset dots.c$ は停留しない。また $ZZ$ は体でない整域なので定理 1.7.3 の対偶からも非アルティン。
  ],
)

#exercise-box(
  id: "v2-c01-s07-exer-quot-noether",
  num: "1.7.2",
  title: "ネーター環の剰余環はネーター環",
  problem: [
    ネーター環 $R$ とイデアル $I$ に対し、剰余環 $R\/I$ もネーター環であることを示せ。
  ],
  hint: [
    対応定理（$R\/I$ のイデアルは $I$ を含む $R$ のイデアルと包含関係を保って 1 対 1 に対応する）を使う。
  ],
  solution: [
    $R\/I$ の昇鎖 $overline(J_0) subset.eq overline(J_1) subset.eq dots.c$ を射影 $pi : R -> R\/I$ の逆像で引き戻すと $R$ の昇鎖 $pi^(-1)(overline(J_0)) subset.eq pi^(-1)(overline(J_1)) subset.eq dots.c$ を得る。$R$ はネーターなのである $N$ で停留し、$pi$ の全射性から元の昇鎖も $N$ で停留する。
  ],
)

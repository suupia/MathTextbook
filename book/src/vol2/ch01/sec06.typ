#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec06_PIDUFD.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.6 ユークリッド整域・PID・UFD と既約性判定",
  summary: "素因数分解の一意性が成り立つ環の階層「体 ⊂ ED ⊂ PID ⊂ UFD ⊂ 整域」を整理し、素元と既約元・ED ⇒ PID・PID における非零素イデアルの極大性・アイゼンシュタイン判定法を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "ED / PID / UFD",
    "アイゼンシュタイン判定法",
  ),
)

== 1.6.1 素元・既約元と ED ⇒ PID

#def-box(
  id: "v2-c01-s06-def-ed-pid-ufd",
  num: "1.6.1",
  title: "素元・既約元・PID・ユークリッド整域",
)[
  整域 $R$ の非零・非単元 $p in R$ について：
  - $p divides a b ==> (p divides a or p divides b)$ を満たすとき $p$ を*素元*（prime element）。
  - $p = a b ==> (a in R^times or b in R^times)$ を満たすとき $p$ を*既約元*（irreducible element）。

  すべてのイデアルが単項イデアルである整域を*単項イデアル整域*（PID）といい、余りつきの除法 $a = b q + r$（$r = 0$ または $delta(r) < delta(b)$）を持つ整域を*ユークリッド整域*（ED）という。
]

#prop-box(
  id: "v2-c01-s06-prop-prime-is-irred",
  num: "1.6.2",
  title: "整域では素元は既約元",
)[
  任意の整域 $R$ において、素元 $p in R$ は必ず既約元である。
]

#proof4(
  id: "v2-c01-s06-prop-prime-is-irred",
  title: "命題 1.6.2（素元 ⇒ 既約元）",
  intuition: [
    $p = a b$ なら $p$ は $a b$ を割るから、素性により $a$ か $b$ のどちらかを割る。割られる側が $p$ の倍数なので、もう片方が単元でなければならない。
  ],
  standard: [
    $p = a b$ のとき $p divides a b$ より $p divides a$ または $p divides b$。$p divides a$ なら $a = p c$ と書けて $p dot 1 = p (c b)$。整域の簡約律から $c b = 1$ となり $b$ は単元。$p divides b$ の場合も同様に $a$ が単元。
  ],
  detailed: [
    Lean 4 証明では補題 `domain_cancel_left` を使って両ケースを対称的に処理し、$p eq.not 0$ を直接活用している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s06-prop-prime-is-irred",
)

#thm-box(
  id: "v2-c01-s06-thm-ed-is-pid",
  num: "1.6.3",
  title: "ユークリッド整域は PID（および PID で非零素イデアルは極大）",
)[
  1. 任意のユークリッド整域 $R$ は単項イデアル整域（PID）である。
  2. PID において、非零素イデアル $P eq.not (0)$ は必ず極大イデアルである。
]

#proof4(
  id: "v2-c01-s06-thm-ed-is-pid",
  title: "定理 1.6.3（ED ⇒ PID・PID の非零素イデアル）",
  intuition: [
    (1) 非零イデアル $I$ の中で「ユークリッド次数 $delta$ が最小の元 $b$」を選べば、割り算の余り $r$ は $I$ に入りながら $delta(r) < delta(b)$ になるから $r = 0$ しかありえない。
    (2) $(p) subset.eq (a)$ なら $p = c a$。$p$ の素性から $a in (p)$ か $c in (p)$ になり、後者では $a$ が単元となる。
  ],
  standard: [
    (1) $I = (0)$ なら明らか。$I eq.not (0)$ のとき $delta(b)$ を最小にする非零元 $b in I$ を取る。任意の $x in I$ を $x = b q + r$ と割ると $r = x - b q in I$。最小性から $r = 0$ ゆえ $I = (b)$。

    (2) $P = (p) subset.eq (a) = I$ とすると $p = c a$。$P$ は素だから $a in P$（このとき $I = P$）または $c in P$（$c = d p$ と書けて $d a = 1$ より $a in I$ が単元になり $I = R$）。
  ],
  detailed: [
    Lean 4 では `exists_min_nat`（`Nat.strongRecOn` による整列原理）を純粋 Lean 4 で証明し、最小次数の元を取り出して `thm_ed_is_pid` と `thm_pid_nonzero_prime_is_max` をともに完全証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s06-thm-ed-is-pid",
)

#example-box(
  id: "v2-c01-s06-ex-ed-pid",
  num: "1.6.3'",
  title: "ED・PID・UFD の代表例と反例",
)[
  - *ユークリッド整域*：$ZZ$、ガウス整数環 $ZZ[i]$、体上の 1 変数多項式環 $K[x]$（よって $K[x]$ の任意の非零既約多項式 $f$ に対し $K[x]\/(f)$ は体！）。
  - *UFD だが PID でない*：$ZZ[x]$（$(2, x)$ は非単項）、$K[x, y]$（$(x, y)$ は非単項）。
  - *UFD でない整域*：$ZZ[sqrt(-5)]$ では $6 = 2 dot 3 = (1 + sqrt(-5))(1 - sqrt(-5))$ と異なる既約分解を持つ。
]

== 1.6.2 アイゼンシュタインの既約性判定法

#thm-box(
  id: "v2-c01-s06-thm-eisenstein",
  num: "1.6.4",
  title: "アイゼンシュタインの既約性判定法",
)[
  UFD $R$ の商体を $K$、素元を $p in R$ とする。モニック多項式（または原始多項式）$f(x) = a_n x^n + dots.c + a_1 x + a_0 in R[x]$（$n >= 1$）が
  1. $p ∤ a_n$、
  2. $p divides a_i$（$0 <= i < n$）、
  3. $p^2 ∤ a_0$
  を満たすならば、$f(x)$ は $K[x]$ 上既約である。
]

#proof4(
  id: "v2-c01-s06-thm-eisenstein",
  title: "定理 1.6.4（アイゼンシュタイン判定法）",
  intuition: [
    $mod p$ で眺めると $f(x) equiv overline(a_n) x^n$ という単項式に潰れてしまう！　もし $f = g h$（次数 $r, s >= 1$）と分解できたら、$g, h$ の定数項はともに $p$ で割り切れ、$a_0 = g_0 h_0$ が $p^2$ で割り切れて矛盾する。
  ],
  standard: [
    ガウスの補題により $R[x]$ で $f = g h$（$deg g = r >= 1, deg h = s >= 1, r + s = n$）と仮定すればよい。$R\/(p)$ は整域（定理 1.4.2）ゆえ $(R\/(p))[x]$ での分解 $overline(a_n) x^n = overline(g) overline(h)$ と一意性から $overline(g) = overline(b) x^r$, $overline(h) = overline(c) x^s$。$r, s >= 1$ だから $g(0), h(0)$ はともに $p$ の倍数、よって $p^2 divides g(0) h(0) = a_0$ となり仮定 (3) に矛盾。
  ],
  detailed: [
    Lean 4 スニペットでは、非自明な分解 $r + s = n$（$r, s >= 1$）において $r < n$ かつ $s < n$ となる核心的な次数不等式 `thm_eisenstein_deg_contradiction` を検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s06-thm-eisenstein",
)

#example-box(
  id: "v2-c01-s06-ex-eisenstein",
  num: "1.6.4'",
  title: "アイゼンシュタイン判定法の威力：xⁿ - 2 と円分多項式",
)[
  - *$x^n - 2 in QQ[x]$*（任意の $n >= 1$）：$p = 2$ を選ぶと $2 ∤ 1, 2 divides (-2), 4 ∤ (-2)$ より既約。
  - *円分多項式 $Phi_p (x) = (x^p - 1)\/(x - 1) = x^(p-1) + dots.c + 1$*（$p$ 素数）：$x = y + 1$ と置換すると $Phi_p (y + 1) = y^(p-1) + binom(p, p-1) y^(p-2) + dots.c + binom(p, 1)$ となり、$p$ に関するアイゼンシュタイン条件を満たすため $QQ[x]$ 上既約！
]

#diagram-box(
  id: "v2-c01-s06-fig-ed-pid-ufd",
  num: "1.6.1",
  title: "整域の階層：体 ⊂ ED ⊂ PID ⊂ UFD ⊂ 整域",
  file: "v2-c01-s06-fig-ed-pid-ufd.svg",
  caption: [代表的な整域クラスの真包含関係と、各包含が真であることを示す典型例。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s06-col-galois",
  kind: "galois",
  title: "円分多項式の既約性とガロア群",
)[
  $Phi_p (x)$ の既約性により、$p$ 次円分体 $QQ(zeta_p)\/QQ$ の拡大次数はちょうど $p - 1$ であり、ガロア群は $(ZZ\/p ZZ)^times tilde.equiv C_(p-1)$（巡回群）に同型になる（第4章 4.3 節）。
]

#column-box(
  id: "v2-c01-s06-col-category",
  kind: "category",
  title: "整数環とデデキント環（第3巻へ）",
)[
  $ZZ[sqrt(-5)]$ のように元の素因数分解が一意でない環でも、*イデアルの素イデアル分解*なら一意に成り立つ。これがデデキント環の理論（第3巻 2.8 節・代数的整数論）である。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s06-exer-phi-p",
  num: "1.6.1",
  title: "Φ_p(x) の既約性",
  problem: [
    素数 $p$ に対し、$Phi_p (x) = x^(p-1) + dots.c + x + 1$ が $QQ[x]$ 上既約であることを示せ。
  ],
  hint: [
    $x = y + 1$ と変数変換し、二項係数 $binom(p, k)$（$1 <= k <= p-1$）が $p$ の倍数であることを使う。
  ],
  solution: [
    $Phi_p (y+1) = ((y+1)^p - 1)\/y = sum_(k=1)^p binom(p, k) y^(k-1)$。最高次係数 $1$ は $p$ で割れず、それ以外の係数はすべて $p$ の倍数、定数項 $p$ は $p^2$ で割れないのでアイゼンシュタイン判定法より既約。
  ],
)

#exercise-box(
  id: "v2-c01-s06-exer-z-sqrt-5",
  num: "1.6.2",
  title: "ℤ[√-5] での非一意分解",
  problem: [
    ノルム $N(a + b sqrt(-5)) = a^2 + 5 b^2$ を用いて、$ZZ[sqrt(-5)]$ において $2, 3, 1 plus.minus sqrt(-5)$ がすべて既約元であることを確かめよ。
  ],
  hint: [
    $a^2 + 5 b^2 = 2$ や $a^2 + 5 b^2 = 3$ となる整数解が存在しないことを確認する。
  ],
  solution: [
    $N$ は乗法的で $N(u) = 1 <==> u = plus.minus 1$。$N(2)=4, N(3)=9, N(1 plus.minus sqrt(-5))=6$ だが、ノルム $2$ または $3$ の元が存在しない（$a^2 + 5 b^2 in {2, 3}$ は整数解なし）ため、いずれも非自明な積に分解できない。
  ],
)

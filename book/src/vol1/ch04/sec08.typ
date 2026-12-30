#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec08_FiniteAbelian.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.8 有限アーベル群の基本定理",
  summary: "ベズーの等式による互いに素分解 G ≅ G[m] × G[n]、互いに素な位数の元の積、最大位数元がすべての元の位数を割り切る指数定理を証明し、有限アーベル群の構造を完全に解明します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第4章 4.8"),
)

有限アーベル群は「素数べき位数の巡回群の直積」へ一意的に分解できるという驚異的に美しい分類定理を持つ。本節ではその中核をなす 3 つの定理を形式証明とともに確立する。

== 4.8.1 互いに素分解（主成分分解）

可換群 $G$ と自然数 $n$ に対し、$G[n] := { x in G mid(bar) x^n = e }$ を $G$ の *$n$-ねじれ部分群*という（可換性より部分群をなす）。

#thm-box(
  id: "v1-c04-s08-thm-abelian-primary-decomp",
  num: "4.8.1",
  title: "有限アーベル群の互いに素分解",
)[
  アーベル群 $G$ について、$gcd(m, n) = 1$ かつすべての $x in G$ で $x^(m n) = e$ とする。このとき積写像 $phi : G[m] times G[n] -> G, (a, b) |-> a b$ は群同型である：
  $ G tilde.equiv G[m] times G[n]. $
  これを素因数分解 $|G| = p_1^(e_1) dots.c p_r^(e_r)$ に繰り返すと、*$p$-主成分分解*
  $ G tilde.equiv G(p_1) times dots.c times G(p_r) $
  が得られる。
]

#proof4(
  id: "v1-c04-s08-thm-abelian-primary-decomp",
  title: "定理 4.8.1（互いに素分解）",
  intuition: [
    $gcd(m, n) = 1$ よりベズーの等式 $s m + t n = 1$ が成り立つ。すると任意の $x$ が $x = x^(t n) dot.op x^(s m)$ と $G[m]$ 成分・$G[n]$ 成分に魔法のように割れる！
  ],
  standard: [
    $G$ は可換なので $phi(a_1 b_1, a_2 b_2) = (a_1 a_2)(b_1 b_2) = phi(a_1, a_2) phi(b_1, b_2)$ より $phi$ は準同型。ベズーの等式 $s m + t n = 1$（$s, t in ZZ$）をとる。

    *単射性*：$a b = e$（$a in G[m], b in G[n]$）とする。$a = b^(-1) in G[n]$ なので $a^m = e$ かつ $a^n = e$。よって
    $ a = a^1 = a^(s m + t n) = (a^m)^s (a^n)^t = e, $
    したがって $b = e$。

    *全射性*：任意の $x in G$ に対し $x_1 = x^(t n)$, $x_2 = x^(s m)$ とおけば $x_1^m = (x^(m n))^t = e$, $x_2^n = (x^(m n))^s = e$ より $(x_1, x_2) in G[m] times G[n]$ かつ $phi(x_1, x_2) = x^(t n + s m) = x$。
  ],
  detailed: [
    Lean 4 では拡張ユークリッド互除法 `bezout_nat` と整数べきの法則 `gpow_add_local`, `gpow_mul_local` をすべて素の Lean 4 で構築し、`thm_abelian_coprime_decomp` において単射性・全射性・準同型性のすべてを完全に検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s08-thm-abelian-primary-decomp",
)

#example-box(
  id: "v1-c04-s08-ex-primary-36",
  num: "4.8.1'",
  title: "位数 36 = 4 × 9 のアーベル群の主成分分解",
)[
  位数 $36$ のアーベル群 $G$ は $gcd(4, 9) = 1$ より $G tilde.equiv G[4] times G[9]$ と分解する。$G[4] in {C_4, C_2 times C_2}$（2 通り）、$G[9] in {C_9, C_3 times C_3}$（2 通り）だから、位数 $36$ のアーベル群は同型を除いてちょうど $2 times 2 = 4$ 種類：
  $
    C_4 times C_9, quad C_4 times C_3^2, quad C_2^2 times C_9, quad C_2^2 times C_3^2.
  $
]

== 4.8.2 互いに素な位数の元の積

#thm-box(
  id: "v1-c04-s08-thm-abelian-max-order",
  num: "4.8.2",
  title: "アーベル群における互いに素な位数の積",
)[
  アーベル群 $G$ の元 $a, b in G$ の位数がそれぞれ $m, n$ であり $gcd(m, n) = 1$ とする。このとき積 $a b$ の位数はちょうど $m n$ である。
]

#proof4(
  id: "v1-c04-s08-thm-abelian-max-order",
  title: "定理 4.8.2（互いに素な位数の積）",
  intuition: [
    可換なら $(a b)^k = a^k b^k$。$m$ と $n$ が互いに素なら、$a^k$ と $b^k$ が互いに打ち消し合う余地が一切ないため、両方同時に $e$ にならなければならず、最小の正指数は $m n$ になる。
  ],
  standard: [
    可換性より $(a b)^(m n) = (a^m)^n (b^n)^m = e$。次に正整数 $k$ で $(a b)^k = e$、すなわち $a^k b^k = e$ とする。両辺を $n$ 乗すると $a^(k n) = e$ より $m divides k n$。$gcd(m, n) = 1$ だから $m divides k$。同様に $m$ 乗して $n divides k$。再び $gcd(m, n) = 1$ より $m n divides k$ であり、とくに $m n <= k$。よって $op("ord")(a b) = m n$。
  ],
  detailed: [
    Lean 4 では `thm_abelian_order_mul_coprime` として、ベズーの等式から $m divides k n ==> m divides k$ および $m divides k and n divides k ==> m n divides k$ を `Int` の可換結合性（`ac_rfl`）のみで厳密に閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s08-thm-abelian-max-order",
)

#example-box(
  id: "v1-c04-s08-ex-crt-c12",
  num: "4.8.2'",
  title: "C₄ × C₃ における位数 12 の生成元（中国剰余定理）",
)[
  $G = C_4 times C_3$ において $a = (1, 0)$ は位数 $4$、$b = (0, 1)$ は位数 $3$。$gcd(4, 3) = 1$ なので定理 4.8.2 より $a b = (1, 1)$ の位数は $4 times 3 = 12$ となり、$C_4 times C_3 tilde.equiv C_(12)$。
]

== 4.8.3 最大位数元の整除性（指数定理）と構造定理

#thm-box(
  id: "v1-c04-s08-thm-finite-abelian-structure",
  num: "4.8.3",
  title: "最大位数元の整除性と有限アーベル群の基本定理",
)[
  アーベル群 $G$ において、$a in G$ がすべての元の中で*最大の位数* $m$ を持つとする。このとき、$G$ の任意の元 $x in G$（位数 $k$）について
  $ k divides m quad (text("とくに ") x^m = e) $
  が成り立つ。

  *有限アーベル群の基本定理*：任意の有限アーベル群 $G$ は、素数べき位数の巡回群の直積に分解される（単因子形 $C_(d_1) times dots.c times C_(d_s), d_1 divides d_2 divides dots.c divides d_s$ も同型を除いて一意）。
]

#proof4(
  id: "v1-c04-s08-thm-finite-abelian-structure",
  title: "定理 4.8.3（最大位数元の整除性）",
  intuition: [
    もし $k ∤ m$ なら、$k$ の素因数分解に $m$ より大きい指数で現れる素数べき $p^e$ がある。そこで $a$ から $p$ 成分だけ取り除いた元と $x$ の $p$ 成分を掛け合わせれば、$m$ より大きい位数の元が作れて矛盾する！
  ],
  standard: [
    背理法で $k ∤ m$ と仮定する。するとある素数 $p$ と自然数 $e$ があり、$p^e divides k$ かつ $p^e ∤ m$。$m = p^f m'$（$p ∤ m'$）と書くと $f < e$。

    ここで $a' = a^(p^f)$ の位数は $m'$、$x' = x^(k\/p^e)$ の位数は $p^e$ であり、$gcd(m', p^e) = 1$。定理 4.8.2 より $a' x'$ の位数は $m' p^e > m' p^f = m$ となり、$m$ の最大性に矛盾する。
  ],
  detailed: [
    Lean 4 では `thm_abelian_max_order_divides` として、最小の素因子探索・最大指数関数 `maxPowExp`・定理 4.8.2 を組み合わせて、一切の Mathlib なしで完全に形式化している。この定理を有限体の乗法群 $K^(times)$ に適用すると、多項式 $X^m - 1$ の根の個数が最大 $m$ 個であることから *$K^(times)$ が巡回群*であることが即座に従う！
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s08-thm-finite-abelian-structure",
)

#example-box(
  id: "v1-c04-s08-ex-order8-abelian",
  num: "4.8.3'",
  title: "位数 8 のアーベル群と有限体 F₇ˣ の巡回性",
)[
  - 位数 $8 = 2^3$ のアーベル群は $8$ の分割 $3, 2+1, 1+1+1$ に対応し、$C_8$, $C_4 times C_2$, $C_2 times C_2 times C_2$ のちょうど 3 種類。
  - 有限体 $FF_7$ の乗法群 $FF_7^(times)$（位数 $6$）において、$3^1 = 3, 3^2 = 2, 3^3 = 6, 3^6 = 1$ より最大位数は $6$、すなわち $FF_7^(times) = chevron.l 3 chevron.r tilde.equiv C_6$ である。
]

#diagram-box(
  id: "v1-c04-s08-fig-abelian-decomp",
  num: "4.8.1",
  title: "有限アーベル群の主成分分解（位数 36 の例）",
  file: "v1-c04-s08-fig-abelian-decomp.svg",
  caption: [位数 36 = 2² × 3² の有限アーベル群は 2-成分（2 型）と 3-成分（2 型）の直積としてちょうど 4 種類存在する。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s08-col-galois",
  kind: "galois",
  title: "有限体のガロア群と円分拡大のガロア群",
)[
  定理 4.8.3 から従う「有限体の乗法群 $FF_q^(times)$ は巡回群」という事実は、有限体の拡大と*原始根*の理論の基盤である。また、$n$ 次円分体 $QQ(zeta_n)\/QQ$ のガロア群は $(ZZ\/n ZZ)^(times)$ に同型な有限アーベル群であり、定理 4.8.1 はそのまま中国剰余定理
  $
    (ZZ\/m n ZZ)^(times) tilde.equiv (ZZ\/m ZZ)^(times) times (ZZ\/n ZZ)^(times)
  $
  を与える。
]

#column-box(
  id: "v1-c04-s08-col-category",
  kind: "category",
  title: "PID 上の有限生成加群の構造定理",
)[
  有限アーベル群は $ZZ$-加群の特別な場合であり、本定理はより一般に単項イデアル整域（PID）上の有限生成加群の構造定理（および線形代数の*ジョルダン標準形*・*有理標準形*！）へと統一される。
]

== 演習問題

#exercise-box(
  id: "v1-c04-s08-exer-order72",
  num: "4.8.1",
  title: "位数 72 のアーベル群の個数",
  problem: [
    位数 $72 = 2^3 times 3^2$ のアーベル群は、同型を除いていくつ存在するか。すべて書き下せ。
  ],
  hint: [
    $p$-主成分分解（定理 4.8.1）により位数 $8$ のアーベル群と位数 $9$ のアーベル群の直積になる。
  ],
  solution: [
    位数 $8 = 2^3$ が 3 通り（$C_8, C_4 times C_2, C_2^3$）、位数 $9 = 3^2$ が 2 通り（$C_9, C_3^2$）なので合計 $3 times 2 = 6$ 種類：$C_8 times C_9$, $C_8 times C_3^2$, $C_4 times C_2 times C_9$, $C_4 times C_2 times C_3^2$, $C_2^3 times C_9$, $C_2^3 times C_3^2$。
  ],
)

#exercise-box(
  id: "v1-c04-s08-exer-k-mult-cyclic",
  num: "4.8.2",
  title: "体の有限乗法部分群は巡回群",
  problem: [
    定理 4.8.3 を用いて、体 $K$ の乗法群 $K^(times)$ の任意の有限部分群 $G$ が巡回群であることを示せ。
  ],
  hint: [
    最大位数を $m$ とすると、$G$ のすべての元が体上の多項式 $X^m - 1$ の根になる。
  ],
  solution: [
    $G$ の元の最大位数を $m$ とする。定理 4.8.3 よりすべての $x in G$ は $x^m = 1$、すなわち多項式 $X^m - 1 in K[X]$ の根である。体上では $m$ 次多項式は高々 $m$ 個の根しか持たないので $|G| <= m$。一方、位数 $m$ の元が生成する巡回群の位数は $m$ なので $|G| >= m$。よって $|G| = m$ であり $G$ は巡回群である。
  ],
)

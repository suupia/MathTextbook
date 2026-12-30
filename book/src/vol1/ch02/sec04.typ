#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec04_Order.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.4 元の位数",
  summary: "群の元の冪 aⁿ と指数法則、元の位数 ord(a) の整除性（aᵐ = e ⇔ ord(a) | m）、巡回群の可換性と逆元の位数を 4 層証明で整理します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 2.4"),
)

1 つの元 $a in G$ から繰り返し積をとってできる冪 $a^n$ は、群の中で最も扱いやすい情報源である。

== 2.4.1 指数法則

#def-box(
  id: "v1-c02-s04-def-pow-order",
  num: "2.4.1",
  title: "元の冪・位数・巡回群",
)[
  群 $G$ の元 $a in G$ と自然数 $n in NN$ に対し、$a^0 = e$, $a^(n+1) = a^n a$ で帰納的に定め、負整数 $-k$（$k >= 1$）に対して $a^(-k) = (a^k)^(-1)$ と定める。
  - $a^n = e$ を満たす正の整数 $n$ が存在するとき、その最小のものを $a$ の*位数*（order）といい $op("ord")(a)$ と記す。存在しないときは無限位数という。
  - ある 1 元 $g in G$ に対して $G = chevron.l g chevron.r = { g^k mid(|) k in ZZ }$ が成り立つとき、$G$ を*巡回群*（cyclic group）という。
]

#example-box(
  id: "v1-c02-s04-ex-orders",
  num: "2.4.1'",
  title: "元の位数の具体例",
)[
  - 乗法群 $CC^(times)$ において $i^1 = i, i^2 = -1, i^3 = -i, i^4 = 1$ なので $op("ord")(i) = 4$。一方 $2 in CC^(times)$ は無限位数。
  - 加法群 $ZZ \/ 6 ZZ$ において $[2] + [2] + [2] = [6] = [0]$ なので $op("ord")([2]) = 3$。
  - 対称群 $S_3$ において、互換 $(1 2)$ の位数は $2$、3 巡回置換 $(1 2 3)$ の位数は $3$。
]

#prop-box(
  id: "v1-c02-s04-prop-gpow-laws",
  num: "2.4.2",
  title: "冪の指数法則",
)[
  群 $G$ の元 $a in G$ と自然数 $m, n in NN$ に対して、次が成り立つ。
  1. $a^(m + n) = a^m a^n$
  2. $a^(m n) = (a^m)^n$
  3. $(a^(-1))^n = (a^n)^(-1)$
  4. $a^m a^n = a^n a^m$
]

#proof4(
  id: "v1-c02-s04-prop-gpow-laws",
  title: "命題 2.4.2（冪の指数法則）",
  intuition: [
    $a$ を $m$ 回掛けてからさらに $n$ 回掛ければ合計 $m + n$ 回であり、$n$ に関する単純な帰納法ですべて従う。
  ],
  standard: [
    (1) $n$ に関する帰納法：$n = 0$ のとき $a^m = a^m e$。$n = k + 1$ なら $a^(m+k+1) = a^(m+k) a = (a^m a^k) a = a^m a^(k+1)$。
    (2) $n$ に関する帰納法：$n = 0$ で $e = e$。$n = k + 1$ なら $a^(m(k+1)) = a^(m k + m) = a^(m k) a^m = (a^m)^k a^m = (a^m)^(k+1)$。
    (3) まず $a^j a = a a^j$ を帰納法で示し、これと $(x y)^(-1) = y^(-1) x^(-1)$ を使って $n$ に関する帰納法で示す。
    (4) $a^m a^n = a^(m + n) = a^(n + m) = a^n a^m$。
  ],
  detailed: [
    Lean 4 実装では `prop_npow_add`, `prop_npow_mul`, `prop_npow_inv`, `prop_npow_comm` の 4 定理として順に証明している。とくに `prop_npow_inv` は非可換群でも $(a^k a)^(-1) = a^(-1) (a^k)^(-1)$ が $a$ と $a^k$ の可換性から $(a^k)^(-1) a^(-1)$ と一致する点に注意を要する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s04-prop-gpow-laws",
)

== 2.4.2 位数の整除性と巡回群の可換性

#thm-box(
  id: "v1-c02-s04-thm-order-divides",
  num: "2.4.3",
  title: "元の位数の整除性",
)[
  群 $G$ の元 $a in G$ が有限位数 $n = op("ord")(a)$ を持つとき、任意の $m in NN$ に対して
  $ a^m = e <==> n divides m $
  が成り立つ。
]

#proof4(
  id: "v1-c02-s04-thm-order-divides",
  title: "定理 2.4.3（位数の整除性）",
  intuition: [
    $m$ を $n$ で割って $m = n q + r$（$0 <= r < n$）とすれば、$a^m = (a^n)^q a^r = a^r$。$n$ の最小性から $a^r = e$ が成り立つのは余り $r = 0$ のときだけである。
  ],
  standard: [
    ($<==$) $m = n q$ と書ければ $a^m = (a^n)^q = e^q = e$。

    ($==>$) $m$ を $n$ で割った商を $q$、余りを $r$ とすると $m = n q + r$（$0 <= r < n$）。よって
    $ e = a^m = a^(n q + r) = (a^n)^q a^r = e^q a^r = a^r. $
    もし $r > 0$ なら $0 < r < n$ で $a^r = e$ となり、位数 $n$ の最小性に矛盾する。ゆえに $r = 0$、すなわち $n divides m$ である。
  ],
  detailed: [
    1. `Nat.div_add_mod m n : n * (m / n) + m % n = m` と `prop_npow_mul`, `hpow_n` から `npow a (n * (m / n)) = e`（`e` の任意乗は帰納法で `e`）。
    2. `rw [← hdiv] at hm` を避けて `hm' : npow a (n * (m / n) + m % n) = e := by rwa [hdiv]` とし、`prop_npow_add` と `hqn` で `npow a (m % n) = e` を取り出す。
    3. `Classical.em (m % n = 0)` で場合分けし、非零の場合は `Nat.mod_lt m hn_pos` と `hmin` で矛盾させ、`Nat.dvd_of_mod_eq_zero` で結論する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s04-thm-order-divides",
)

#example-box(
  id: "v1-c02-s04-ex-order-divides",
  num: "2.4.3'",
  title: "位数の整除性による冪計算の具体例",
)[
  - $CC^(times)$ の $i$ は $op("ord")(i) = 4$。$4 divides 100$ なので直ちに $i^(100) = 1$。また $2027 = 4 times 506 + 3$ なので $i^(2027) = i^3 = -i$。
  - $S_3$ の $(1 2 3)$ は位数 $3$。$2026 = 3 times 675 + 1$ なので $(1 2 3)^(2026) = (1 2 3)$。
]

#prop-box(
  id: "v1-c02-s04-prop-cyclic-abelian",
  num: "2.4.4",
  title: "巡回群の可換性と逆元の位数",
)[
  1. すべての巡回群 $G$ はアーベル群である。
  2. 元 $a in G$ が位数 $n$ を持てば、逆元 $a^(-1)$ も同じ位数 $n$ を持つ。
]

#proof4(
  id: "v1-c02-s04-prop-cyclic-abelian",
  title: "命題 2.4.4（巡回群の可換性と逆元の位数）",
  intuition: [
    巡回群の元はすべて同じ生成元 $g$ の整数乗なので互いに可換になる。また $(a^(-1))^k = (a^k)^(-1)$ なので単位元になる指数が $a$ と全く同じである。
  ],
  standard: [
    (1) $G = chevron.l g chevron.r$ とすると、任意の $x, y in G$ は $x = g^j, y = g^k$（$j, k in ZZ$）と書け、$g^j g^k = g^(j+k) = g^(k+j) = g^k g^j$。
    (2) $(a^(-1))^k = (a^k)^(-1)$ であり、$x^(-1) = e <==> x = e$ なので $(a^(-1))^k = e <==> a^k = e$。よって最小の正の指数はともに $n$ である。
  ],
  detailed: [
    Lean 4 では負の指数も含む `gpow` に対して `j, k` の符号 4 ケースに分けて `prop_gpow_comm` を直接示す（`x * y = y * x → x⁻¹ * y = y * x⁻¹` を補助として使う）。`prop_order_inv` は `prop_npow_inv` と `prop_inv_inv`, `prop_inv_one` から即座に導ける。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s04-prop-cyclic-abelian",
)

#diagram-box(
  id: "v1-c02-s04-fig-cyclic-z6",
  num: "2.4.1",
  title: "巡回群 ℤ/6ℤ の円周配置と各元の位数",
  file: "v1-c02-s04-fig-cyclic-z6.svg",
  caption: [ℤ/6ℤ の各元が生成する部分群を円周上の多角形（位数 3 の三角形・位数 2 の対角線）として可視化したもの。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s04-col-galois",
  kind: "galois",
  title: "1 の原始 n 乗根と巡回ガロア群",
)[
  $CC^(times)$ の中で位数 $n$ を持つ元がまさに*1 の原始 $n$ 乗根* $zeta_n = e^(2 pi i \/ n)$ である。巡回拡大（ガロア群が巡回群となる体拡大）はクンマー理論を通じて「$n$ 乗根を添加する拡大」と対応しており、これが「べき根で解ける方程式」を判定する決定的な鍵になる。
]

#column-box(
  id: "v1-c02-s04-col-category",
  kind: "category",
  title: "自由群 ℤ の普遍性",
)[
  整数乗 $k |-> a^k$ は、加法群 $ZZ$ から群 $G$ への準同型 $phi_a : ZZ -> G$ を定める。逆に任意の準同型 $phi : ZZ -> G$ は $a = phi(1)$ によって一意に決まる。すなわち $op("Hom")_(bold("Grp"))(ZZ, G) tilde.equiv G$ が成り立ち、$ZZ$ は「1 元で生成される自由群」という普遍対象である。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s04-exer-pow-order",
  num: "2.4.1",
  title: "冪の位数公式",
  problem: [
    $op("ord")(a) = n$ のとき、任意の正の整数 $k$ に対して $op("ord")(a^k) = n \/ gcd(n, k)$ であることを示せ。
  ],
  hint: [
    定理 2.4.3 より $(a^k)^m = e <==> n divides k m$。両辺を $d = gcd(n, k)$ で割って考えよ。
  ],
  solution: [
    $d = gcd(n, k)$ とし、$n = d n'$, $k = d k'$（$gcd(n', k') = 1$）とおく。定理 2.4.3 より
    $
      (a^k)^m = e & <==> a^(k m) = e \
                  & <==> n divides k m \
                  & <==> d n' divides d k' m \
                  & <==> n' divides k' m \
                  & <==> n' divides m.
    $
    これを満たす最小の正整数 $m$ は $n' = n \/ d = n \/ gcd(n, k)$ である。
  ],
)

#exercise-box(
  id: "v1-c02-s04-exer-conj-order",
  num: "2.4.2",
  title: "共役元と積 ab, ba の位数",
  problem: [
    群 $G$ の任意の元 $a, b in G$ に対し、$op("ord")(b a b^(-1)) = op("ord")(a)$ および $op("ord")(a b) = op("ord")(b a)$ を示せ。
  ],
  hint: [
    $(b a b^(-1))^k = b a^k b^(-1)$ を帰納法で示し、$b a = b (a b) b^(-1)$ と書く。
  ],
  solution: [
    $(b a b^(-1))^k = b a^k b^(-1)$ であり、$b a^k b^(-1) = e <==> a^k = b^(-1) e b = e$。よって $b a b^(-1)$ と $a$ の位数は等しい。さらに $b a = b (a b) b^(-1)$ は $a b$ の共役なので $op("ord")(a b) = op("ord")(b a)$。
  ],
)

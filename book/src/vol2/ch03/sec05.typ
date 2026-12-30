#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch03_Sec05_FiniteFields.lean"

#section-header(
  kicker: "第2巻 第3章 体論の基本",
  title: "3.5 有限体 𝔽_{p^n}",
  summary: "素数標数 p の世界を支配するフロベニウス準同型 F(x) = xᵖ と、有限体の位数分類 |𝔽| = pⁿ および乗法群の巡回性をまとめます。符号理論・暗号理論から現代整数論まで広く使われる美しい理論です。",
  badges: (
    "Lean 4 Verified",
    "フロベニウス準同型",
    "有限体 𝔽_{p^n}",
  ),
)

== 3.5.1 フロベニウス準同型

#thm-box(
  id: "v2-c03-s05-thm-frobenius-hom",
  num: "3.5.1",
  title: "フロベニウス準同型",
)[
  素数 $p$ を標数とする可換環 $R$（すなわち任意の $x in R$ に対し $p dot.op x = 0$）において、$p$ 乗写像
  $ F : R -> R, quad x |-> x^p $
  は環準同型（*フロベニウス準同型*）である。とくに
  $ (x + y)^p = x^p + y^p $
  （*フレッシュマンの夢*）が成り立つ。
]

#proof4(
  id: "v2-c03-s05-thm-frobenius-hom",
  title: "定理 3.5.1（フロベニウス準同型）",
  intuition: [
    二項展開 $(x + y)^p = sum binom(p, k) x^k y^(p-k)$ の中間項（$1 <= k <= p - 1$）では、分子の $p!$ に素数 $p$ が含まれるのに分母 $k!(p-k)!$ には $p$ が現れないから、すべての二項係数が $p$ の倍数で消えてしまう！
  ],
  standard: [
    $1^p = 1$, $0^p = 0$, $(x y)^p = x^p y^p$ は可換律と帰納法より明らか。加法については二項定理
    $ (x + y)^p = x^p + y^p + sum_(k=1)^(p-1) binom(p, k) x^k y^(p-k). $
    $1 <= k <= p - 1$ のとき $p$ は素数ゆえ $p divides binom(p, k)$ となり、標数 $p$ より中間項はすべて $0$ になる。よって $(x + y)^p = x^p + y^p$。
  ],
  detailed: [
    Lean 4 証明では、標数 $p$ における倍数消滅 `thm_frob_middle_vanish`、乗法・単位元・零元保存 `thm_frobenius_mul_one_zero`、および標数 $2$ の直接展開 `thm_freshman_char2` を完全に検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s05-thm-frobenius-hom",
)

#example-box(
  id: "v2-c03-s05-ex-frobenius",
  num: "3.5.1'",
  title: "有限体におけるフロベニウス自己同型",
)[
  - *素体 $FF_p$*：フェルマーの小定理より $x^p = x$ なので、$F = op("id")_(FF_p)$。
  - *$FF_4 = FF_2 [x]\/(x^2 + x + 1) = {0, 1, alpha, alpha + 1}$*：$F(alpha) = alpha^2 = alpha + 1$、$F(alpha + 1) = alpha^2 + 1 = alpha$ となり、$op("Gal")(FF_4\/FF_2) = chevron.l F chevron.r tilde.equiv C_2$ を生成する！
]

== 3.5.2 有限体の分類と乗法群の巡回性

#thm-box(
  id: "v2-c03-s05-thm-finite-field-order",
  num: "3.5.2",
  title: "有限体の位数と分類・乗法群の巡回性",
)[
  有限体 $K$ について次が成り立つ。
  1. 標数はある素数 $p$ であり、素体 $FF_p$ 上の次元を $n = [K : FF_p] >= 1$ とすると $|K| = p^n$。
  2. $K$ は $x^(p^n) - x in FF_p [x]$ の最小分解体であり、したがって位数 $q = p^n$ の有限体は同型を除き*ただ 1 つ*存在する（$FF_q$ と書く）。
  3. 乗法群 $FF_q^times$ は位数 $q - 1$ の*巡回群*である。
  4. $op("Gal")(FF_(p^n)\/FF_p)$ はフロベニウス写像 $F$ が生成する位数 $n$ の*巡回群* $C_n$ である。
]

#proof4(
  id: "v2-c03-s05-thm-finite-field-order",
  title: "定理 3.5.2（有限体の構造定理）",
  intuition: [
    $K$ は $FF_p$-ベクトル空間だから元数は $p^n$。非零元全体は位数 $q - 1$ の群なのでラグランジュの定理から $a^(q - 1) = 1$、ゆえに $a^q = a$。また $m$ 次方程式は体内に高々 $m$ 個の根しか持てないため、指数 $e = exp(FF_q^times)$ は $q - 1$ 未満になりえず、$FF_q^times$ は巡回群になる！
  ],
  standard: [
    (1) 有限体なので標数は素数 $p$。$FF_p$-基底の個数を $n$ とすると $|K| = p^n$。
    (2) ラグランジュの定理（第1巻 2.6 節）より $a in K^times ==> a^(q-1) = 1 ==> a^q = a$。$a = 0$ も満たすので $K$ の全 $q$ 元が $x^q - x$ の根。次数 $q$ ゆえ $K$ は最小分解体となり一意（存在は $x^q - x$ の分解体がちょうど $q$ 元を持つことから従う：$(x^q - x)' = -1 eq.not 0$ より分離的！）。
    (3) 有限アーベル群 $K^times$ の指数を $e$ とすると、第1巻 4.8 節の指数定理より $e$ を位数とする元が存在し、全元が $x^e - 1$ の根。よって $q - 1 <= e <= q - 1$ より $e = q - 1$、ゆえに巡回群。
    (4) $F$ は $FF_(p^n)\/FF_p$ の位数 $n$ の自己同型なので $|op("Gal")(FF_(p^n)\/FF_p)| = n$ より $chevron.l F chevron.r$ が全体を生成する。
  ],
  detailed: [
    Lean 4 スニペット `thm_finite_field_units_card` は位数 $q = p^n$ の基本的な下界検証を与えており、本定理全体は第1巻のラグランジュの定理（2.6 節）・指数定理（4.8 節）と本節のフロベニウス準同型を結びつけて完成する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s05-thm-finite-field-order",
)

#example-box(
  id: "v2-c03-s05-ex-finite-field",
  num: "3.5.2'",
  title: "𝔽₇ˣ の原始根と 𝔽_(pⁿ) の部分体格子",
)[
  - *$FF_7^times$（位数 6）*：$3^1=3, 3^2=2, 3^3=6, 3^4=4, 3^5=5, 3^6=1$ より $3$ が生成元（原始根）で $FF_7^times tilde.equiv C_6$。
  - *部分体の包含条件*：$FF_(p^d) subset.eq FF_(p^n) <==> d divides n$。たとえば $FF_(p^6)$ の部分体は $FF_p, FF_(p^2), FF_(p^3), FF_(p^6)$ のちょうど 4 つ（ガロア群 $C_6$ の部分群束と完全対応！）。
]

#diagram-box(
  id: "v2-c03-s05-fig-finite-field",
  num: "3.5.1",
  title: "有限体 𝔽_(p^6) の部分体束とガロア群 C₆",
  file: "v2-c03-s05-fig-finite-field.svg",
  caption: [$FF_(p^6)$ の部分体格子は $6$ の約数束 $\{1, 2, 3, 6\}$ に同型で、ガロア群 $C_6 = chevron.l F chevron.r$ の部分群束と逆向きに対応する。],
)

== 発展コラム

#column-box(
  id: "v2-c03-s05-col-galois",
  kind: "galois",
  title: "有限体のガロア理論は最も美しい実例",
)[
  すべての有限体拡大 $FF_(p^n)\/FF_p$ は巡回ガロア拡大であり、そのガロア群はフロベニウス写像 $F$ で生成される $C_n$。さらに第3巻の「絶対ガロア群」$op("Gal")(overline(FF_p)\/FF_p) tilde.equiv hat(ZZ)$（射有限整数環）へと美しく拡張される。
]

#column-box(
  id: "v2-c03-s05-col-category",
  kind: "category",
  title: "ヴィット環への伏線（第3巻へ）",
)[
  $FF_p$ を標数 $0$ へ持ち上げた環が $p$ 進整数環 $ZZ_p$ であり、一般の完全体 $FF_(p^n)$ を持ち上げたものが第3巻 7.3 節の*ヴィット環* $W(FF_(p^n))$ である。
]

== 演習問題

#exercise-box(
  id: "v2-c03-s05-exer-f16-sub",
  num: "3.5.1",
  title: "𝔽₁₆ の部分体すべて",
  problem: [
    $FF_(16) = FF_(2^4)$ のすべての部分体を列挙し、それぞれの位数と包含関係を示せ。
  ],
  hint: [
    $FF_(2^d) subset.eq FF_(2^4) <==> d divides 4$ を使う。
  ],
  solution: [
    $4$ の正の約数は $1, 2, 4$ なので、部分体は $FF_2 subset FF_4 subset FF_(16)$ の 3 つだけである（一直線の鎖）。
  ],
)

#exercise-box(
  id: "v2-c03-s05-exer-f11-prim",
  num: "3.5.2",
  title: "𝔽₁₁ˣ の原始根",
  problem: [
    $2$ が $FF_(11)^times$（位数 $10$）の生成元（原始根）であることを確かめよ。
  ],
  hint: [
    $10$ の極大な真約数は $2$ と $5$ なので、$2^2$ と $2^5$ が $1 (mod 11)$ でないことを計算すればよい。
  ],
  solution: [
    $2^2 = 4 eq.triple.not 1 (mod 11)$, $2^5 = 32 equiv 10 equiv -1 eq.triple.not 1 (mod 11)$。ラグランジュの定理より $op("ord")(2) divides 10$ かつ $2, 5$ を割らないので $op("ord")(2) = 10$。よって $2$ は原始根。
  ],
)

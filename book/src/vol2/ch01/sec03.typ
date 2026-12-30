#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch01_Sec03_PolyDualDeriv.lean"

#section-header(
  kicker: "第2巻 第1章 環論の基本",
  title: "1.3 多項式環・整域と双対数の環・形式的微分",
  summary: "多項式環 R[x] の代入準同型を形式化し、極限を一切使わずに双対数環 R[ε]/(ε²) への環準同型として微分（ライプニッツ律）を捉えます。形式的微分の積の法則は第3章の重根判定・分離拡大の鍵です。",
  badges: (
    "Lean 4 Verified",
    "多項式環",
    "双対数・微分",
  ),
)

== 1.3.1 多項式環と代入準同型

#def-box(
  id: "v2-c01-s03-def-poly-ring",
  num: "1.3.1",
  title: "1 変数多項式環 R[x]",
)[
  可換環 $R$ に対し、不定元 $x$ に関する係数 $a_i in R$ の有限和 $f(x) = sum_(i=0)^n a_i x^i$ 全体に通常の和と畳み込み積を与えた可換環を $R[x]$ と書く。$R$ が整域ならば $R[x]$ も整域であり、$deg(f g) = deg(f) + deg(g)$ が成り立つ。
]

#thm-box(
  id: "v2-c01-s03-thm-poly-eval-hom",
  num: "1.3.2",
  title: "代入評価準同型 ev_a",
)[
  可換環 $R$ と元 $a in R$ に対し、代入評価写像 $op("ev")_a : R[x] -> R$, $f(x) |-> f(a)$ は環準同型である。すなわち任意の $p, q in R[x]$ に対し
  $
    op("ev")_a (p + q) = op("ev")_a (p) + op("ev")_a (q), quad op("ev")_a (p q) = op("ev")_a (p) op("ev")_a (q).
  $
]

#proof4(
  id: "v2-c01-s03-thm-poly-eval-hom",
  title: "定理 1.3.2（代入評価準同型）",
  intuition: [
    多項式の和・積を先に計算してから $x = a$ を入れても、$x = a$ を入れてから和・積を計算しても同じ。ホーナー法 `eval a (c :: cs) = c + a * eval a cs` による帰納法で 3 行で終わる。
  ],
  standard: [
    係数リスト $p = c :: p_1$ に関する構造帰納法を用いる。加法は成分ごとの足し算と分配律より従い、スカラー倍は $op("ev")_a (r q) = r dot op("ev")_a (q)$ となる。乗法は
    $ p q = c q + x (p_1 q) $
    より、両辺を $x = a$ で評価すると
    $
      op("ev")_a (p q) = c op("ev")_a (q) + a op("ev")_a (p_1) op("ev")_a (q) = op("ev")_a (p) op("ev")_a (q).
    $
  ],
  detailed: [
    Lean 4 では `Poly R := List R` 上のホーナー評価 `eval` に対し、`thm_eval_add`・`thm_eval_scale`・`thm_eval_mul` をすべてリスト帰納法で証明し、非零性や次数に依存せず一般の可換環上で成立させている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s03-thm-poly-eval-hom",
)

#example-box(
  id: "v2-c01-s03-ex-poly-eval",
  num: "1.3.2'",
  title: "代入準同型と剰余定理・因数定理",
)[
  $f(x) in R[x]$ をモニック多項式 $x - a$ で割った余りは $r in R$。両辺に $op("ev")_a$ を施すと $f(a) = (a - a) q(a) + r = r$ となるため、「$f(a) = 0 <==> (x - a) divides f(x)$」（因数定理）が直ちに従う。
]

== 1.3.2 双対数の環と微分の代数的定義

#def-box(
  id: "v2-c01-s03-def-dual-numbers",
  num: "1.3.3",
  title: "双対数の環 R[ε]/(ε²)",
)[
  可換環 $R$ 上の双対数の環 $R[epsilon] := R[x]\/(x^2)$ は、組 $(a, b) in R times R$（$a + b epsilon$ と記す）に
  $ (a + b epsilon) + (c + d epsilon) = (a + c) + (b + d) epsilon, $
  $ (a + b epsilon)(c + d epsilon) = a c + (a d + b c) epsilon $
  を入れた可換環である（$epsilon^2 = 0$）。
]

#thm-box(
  id: "v2-c01-s03-thm-dual-deriv",
  num: "1.3.4",
  title: "双対数環への準同型と微分の対応",
)[
  可換環準同型 $phi : R -> S$ と写像 $d : R -> S$ について、次は同値である。
  1. $psi(r) = phi(r) + d(r) epsilon$ が環準同型 $R -> S[epsilon]$ を定める。
  2. $d(0) = 0$、$d(a + b) = d(a) + d(b)$、およびライプニッツ律
  $ d(a b) = phi(a) d(b) + d(a) phi(b) $
  が成り立つ（すなわち $d$ は $phi$-*微分*である）。
]

#proof4(
  id: "v2-c01-s03-thm-dual-deriv",
  title: "定理 1.3.4（双対数環と微分）",
  intuition: [
    $epsilon^2 = 0$ の世界では、1 次近似 $f(x + epsilon) = f(x) + f'(x) epsilon$ が「誤差なし」で厳密に成り立つ！　積の準同型条件の $epsilon$ 成分を読むと、そのままライプニッツ律が飛び出す。
  ],
  standard: [
    $
      psi(a) psi(b) = (phi(a) + d(a) epsilon)(phi(b) + d(b) epsilon) = phi(a) phi(b) + (phi(a) d(b) + d(a) phi(b)) epsilon
    $
    であるから、$psi$ が乗法を保つことの $epsilon$ 成分がまさにライプニッツ律である。さらに $a = b = 1$ を代入すると $d(1) = d(1) + d(1)$ より $d(1) = 0$ が自動的に従う。
  ],
  detailed: [
    Lean 4 では `Dual R` の可換環構造 `dualCommRing` を構成し、`Dual.snd` を取り出す方向と `d(1) = 0` を加法簡約で導いて `RingHom` を組み立てる方向の両方を完全証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s03-thm-dual-deriv",
)

#example-box(
  id: "v2-c01-s03-ex-dual-deriv",
  num: "1.3.4'",
  title: "自動微分と多項式への x + ε 代入",
)[
  $f(x) = x^3 + 2 x$ に $x + epsilon$ を代入すると $(x + epsilon)^3 + 2(x + epsilon) = (x^3 + 2 x) + (3 x^2 + 2) epsilon$ となり、$epsilon$ の係数に導関数 $f'(x) = 3 x^2 + 2$ がそのまま現れる（現代の機械学習で使う*前進型自動微分*の代数的原理）。
]

== 1.3.3 多項式の形式的微分

#prop-box(
  id: "v2-c01-s03-prop-poly-deriv-leibniz",
  num: "1.3.5",
  title: "形式的微分の線形性と積の法則",
)[
  多項式の形式的微分 $D(sum a_k x^k) = sum k a_k x^(k-1)$ は、任意の可換環 $R$ 上で
  $ D(p + q) = D(p) + D(q), quad D(p q) = D(p) q + p D(q) $
  を満たす（とくに評価写像 $op("ev")_a$ の下でも成り立つ）。
]

#proof4(
  id: "v2-c01-s03-prop-poly-deriv-leibniz",
  title: "命題 1.3.5（形式的微分の積の法則）",
  intuition: [
    多項式を $p = c + x p_1$ と書けば $D(p) = p_1 + x D(p_1)$ という再帰式になる。これと積の展開 $p q = c q + x (p_1 q)$ を組み合わせれば、帰納法だけでライプニッツ律が出る。
  ],
  standard: [
    $p = c + x p_1$ について $D(p q) = D(c q) + D(x p_1 q) = c D(q) + p_1 q + x D(p_1 q)$。帰納法の仮定より $D(p_1 q) = D(p_1) q + p_1 D(q)$ だから、整理すると $(p_1 + x D(p_1)) q + (c + x p_1) D(q) = D(p) q + p D(q)$。
  ],
  detailed: [
    Lean 4 では `deriv` を `c :: cs ↦ polyAdd cs (0 :: deriv cs)` と極めて簡潔に再帰定義し、定数項の乗算 `Nat.iterate` すら不要にして、任意の可換環上での評価等式 `prop_eval_deriv_mul` を証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c01-s03-prop-poly-deriv-leibniz",
)

#diagram-box(
  id: "v2-c01-s03-fig-dual-deriv",
  num: "1.3.1",
  title: "双対数環 R[ε]/(ε²) と形式的微分",
  file: "v2-c01-s03-fig-dual-deriv.svg",
  caption: [環準同型 $R -> S[epsilon]$ は「準同型 $phi$」と「$phi$-微分 $d$」の組と 1 対 1 に対応する。第3巻ではこれが接空間・ケーラー微分へ発展する。],
)

== 発展コラム

#column-box(
  id: "v2-c01-s03-col-galois",
  kind: "galois",
  title: "正標数における微分と分離拡大",
)[
  標数 $0$ では $deg(f) >= 1$ なら必ず $f' eq.not 0$ だが、標数 $p > 0$ では $(x^p - a)' = p x^(p-1) = 0$ となる。このとき根は $p$ 重根になり、*非分離拡大*が生じる（第3章 3.3 節）。
]

#column-box(
  id: "v2-c01-s03-col-category",
  kind: "category",
  title: "双対数環とザリスキー接空間",
)[
  代数幾何では、多様体 $X = op("Spec")(R)$ の点 $x : R -> k$ における接ベクトルは、まさに $x$ を拡張する環準同型 $R -> k[epsilon]\/(epsilon^2)$ として定義される（第3巻第2章への伏線）。
]

== 演習問題

#exercise-box(
  id: "v2-c01-s03-exer-ker-eval",
  num: "1.3.1",
  title: "代入準同型の核",
  problem: [
    可換環 $R$ と $a in R$ に対し、$op("ev")_a : R[x] -> R$ の核が単項イデアル $(x - a)$ であることを示せ。
  ],
  hint: [
    $x - a$ はモニック（最高次係数が $1$）なので、一般の可換環でも除法 $f = (x - a) q + r$（$r in R$）が可能である。
  ],
  solution: [
    $f(a) = 0$ なら $f = (x - a) q + r$ に $a$ を代入して $r = 0$ より $f in (x - a)$。逆は $op("ev")_a (x - a) = 0$ より明らか。
  ],
)

#exercise-box(
  id: "v2-c01-s03-exer-charp-deriv",
  num: "1.3.2",
  title: "𝔽_p[x] で微分が 0 になる多項式",
  problem: [
    素数 $p$ に対し、$f(x) in FF_p [x]$ が $f'(x) = 0$ を満たすための必要十分条件を求めよ。
  ],
  hint: [
    $f(x) = sum a_k x^k$ の導関数 $sum k a_k x^(k-1)$ の各係数が $mod p$ で $0$ になる条件を考える。
  ],
  solution: [
    $k a_k equiv 0 (mod p)$ より、$p ∤ k$ ならば $a_k = 0$。したがって $f(x)$ が $x^p$ の多項式 $g(x^p)$ と書けることが必要十分である。
  ],
)

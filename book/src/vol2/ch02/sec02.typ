#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch02_Sec02_FreeModuleDim.lean"

#section-header(
  kicker: "第2巻 第2章 環上の加群",
  title: "2.2 自由加群・表現行列と行列式",
  summary: "基底を持つ自由加群 Rⁿ の普遍性から線形写像の「表現行列」が自然に生まれ、行列式の乗法性 det(AB) = det(A)det(B) が一般線形群 GLₙ(R) や GLₙ(ℤ/mℤ) の構造を支えます。",
  badges: (
    "Lean 4 Verified",
    "自由加群 Rⁿ",
    "行列式・GLₙ",
  ),
)

== 2.2.1 自由加群の普遍性と表現行列

#def-box(
  id: "v2-c02-s02-def-free-mod",
  num: "2.2.1",
  title: "自由加群と基底",
)[
  $R$-加群 $F$ の部分集合 $B = {e_1, dots, e_n}$ について、$F$ の任意の元が
  $ x = r_1 e_1 + dots.c + r_n e_n quad (r_i in R) $
  と*ただ 1 通り*に表されるとき、$B$ を $F$ の*基底*、$F$ を（有限階数の）*自由 $R$-加群*という。標準的な自由加群 $R^n$ は $e_i = (0, dots, 1, dots, 0)$ を基底に持つ。
]

#thm-box(
  id: "v2-c02-s02-thm-free-univ",
  num: "2.2.2",
  title: "自由加群 R² の普遍性",
)[
  任意の $R$-加群 $M$ と 2 元 $m_1, m_2 in M$ に対し、
  $ f(1, 0) = m_1, quad f(0, 1) = m_2 $
  を満たす $R$-線形写像 $f : R^2 -> M$ が*ただ 1 つ*存在する（すなわち $op("Hom")_R (R^2, M) tilde.equiv M^2$）。
]

#proof4(
  id: "v2-c02-s02-thm-free-univ",
  title: "定理 2.2.2（自由加群の普遍性）",
  intuition: [
    基底の行き先 $(m_1, m_2)$ を決めるだけで、線形性から $f(r, s) = r m_1 + s m_2$ の一択に決まる。これがまさに「線形写像は表現行列で完全に表せる」ことの根拠である。
  ],
  standard: [
    *存在*：$f(r, s) := r dot.op m_1 + s dot.op m_2$ と定めると、分配律・結合律から $R$-線形であり、$f(1, 0) = m_1$, $f(0, 1) = m_2$。

    *一意性*：別の $R$-線形写像 $g$ が同じ条件を満たすとき、$(r, s) = r(1, 0) + s(0, 1)$ より $g(r, s) = r g(1, 0) + s g(0, 1) = r m_1 + s m_2 = f(r, s)$。
  ],
  detailed: [
    Lean 4 証明では `prodModInst` と `selfModInst` を構成した上で `LinearMap.ext` により存在と一意性の双方を直接証明している（一般の $R^n$ でも全く同じ）。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s02-thm-free-univ",
)

#example-box(
  id: "v2-c02-s02-ex-free-mod",
  num: "2.2.2'",
  title: "表現行列と非自由加群",
)[
  - *表現行列*：$f : R^2 -> R^2$ は $f(e_1) = (a, c), f(e_2) = (b, d)$ の 2 列で完全に決定され、行列 $mat(a, b; c, d)$ と 1 対 1 に対応する。
  - *非自由加群の例*：$ZZ\/2 ZZ$ は $ZZ$-加群として自由ではない（任意の $x in ZZ\/2 ZZ$ で $2 x = 0$ となり、1 次独立な非零元が存在しない）。
]

== 2.2.2 行列式の乗法性と GLₙ(ℤ/mℤ)

#thm-box(
  id: "v2-c02-s02-thm-det2-mul",
  num: "2.2.3",
  title: "2×2 行列式の乗法性",
)[
  可換環 $R$ 上の任意の 2×2 行列 $A, B in M_2 (R)$ に対して、
  $ det(A B) = det(A) det(B) $
  が成り立つ。
]

#proof4(
  id: "v2-c02-s02-thm-det2-mul",
  title: "定理 2.2.3（行列式の乗法性）",
  intuition: [
    2×2 では直接展開すると交差項がちょうど 2 組相殺して $det(A) det(B)$ に一致する。一般の $n times n$ では交代多重線形形式の 1 次元性（$and.big^n R^n tilde.equiv R$）から同じ式が出る。
  ],
  standard: [
    $A = mat(a, b; c, d)$, $B = mat(p, q; r, s)$ とおくと
    $ det(A B) = (a p + b r)(c q + d s) - (a q + b s)(c p + d r). $
    展開すると $a p c q$ と $-a q c p$、$b r d s$ と $-b s d r$ が打ち消し合い、$(a d - b c)(p s - q r) = det(A) det(B)$ が残る。
  ],
  detailed: [
    Lean 4 では `CommRing` 上に `Std.Associative`/`Std.Commutative` を登録し、`ac_rfl` と `Ring.add_neg` によって任意の可換環上（正標数・零因子ありを含む）で厳密に検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s02-thm-det2-mul",
)

#example-box(
  id: "v2-c02-s02-ex-gln-zm",
  num: "2.2.3'",
  title: "GL₂(ℤ/2ℤ) ≅ S₃ と可逆性判定",
)[
  - *可逆性判定*：可換環 $R$ 上で $A in M_2 (R)$ が可逆（$A in op("GL")_2 (R)$）$<==> det(A) in R^times$（単元）。
  - *有限体上の一般線形群*：$op("GL")_2 (FF_2)$ は位数 $(2^2 - 1)(2^2 - 2) = 6$ の非可換群であり、$FF_2^2 without {0}$ の 3 点への置換作用から $op("GL")_2 (FF_2) tilde.equiv S_3$。
  - *CRT 分解*：$gcd(m_1, m_2) = 1$ のとき
    $
      op("GL")_n (ZZ\/m_1 m_2 ZZ) tilde.equiv op("GL")_n (ZZ\/m_1 ZZ) times op("GL")_n (ZZ\/m_2 ZZ).
    $
]

#diagram-box(
  id: "v2-c02-s02-fig-free-det",
  num: "2.2.1",
  title: "自由加群の普遍性と表現行列",
  file: "v2-c02-s02-fig-free-det.svg",
  caption: [基底集合 $S$ から加群 $M$ への写像と、自由加群 $R^S$ からの線形写像の 1 対 1 対応（表現行列の起源）。],
)

== 発展コラム

#column-box(
  id: "v2-c02-s02-col-galois",
  kind: "galois",
  title: "拡大次数・行列式とガロア表現",
)[
  $n$ 次ガロア拡大 $L\/K$ のガロア群 $op("Gal")(L\/K)$ は、$L$ の基底を取ることで $op("GL")_n (K)$ へ埋め込まれる。また、第4章 4.5 節の*ノルム* $N_(L\/K)(alpha)$ は左掛け算 $x |-> alpha x$ の*行列式*そのもの、*トレース* $op("Tr")_(L\/K)(alpha)$ はその*跡*そのものである！
]

#column-box(
  id: "v2-c02-s02-col-category",
  kind: "category",
  title: "自由加群関手と忘却関手の随伴",
)[
  定理 2.2.2 は、自由加群関手 $F : bold("Set") -> bold("R-Mod")$ が忘却関手 $U : bold("R-Mod") -> bold("Set")$ の*左随伴*であることを表す（第1巻 4.6 節の自由群と全く同じ図式）。
]

== 演習問題

#exercise-box(
  id: "v2-c02-s02-exer-gl2-f2",
  num: "2.2.1",
  title: "GL₂(𝔽₂) ≅ S₃",
  problem: [
    $op("GL")_2 (FF_2)$ の位数が $6$ であることを確かめ、対称群 $S_3$ に同型であることを示せ。
  ],
  hint: [
    第 1 列は非零ベクトル $3$ 通り、第 2 列は第 1 列と独立な $2$ 通り。また $FF_2^2 without {0}$ の 3 要素への作用を考える。
  ],
  solution: [
    第 1 列は $3$ 通り、第 2 列は残り $2$ 通りで $|op("GL")_2 (FF_2)| = 3 times 2 = 6$。3 個の非零ベクトルへの作用は単射準同型 $op("GL")_2 (FF_2) arrow.r.hook S_3$ を与え、位数がともに $6$ だから同型。
  ],
)

#exercise-box(
  id: "v2-c02-s02-exer-inv-det",
  num: "2.2.2",
  title: "det(A) ∈ Rˣ ⟺ A ∈ GL₂(R)",
  problem: [
    可換環 $R$ 上の 2×2 行列 $A$ について、$A in op("GL")_2 (R) <==> det(A) in R^times$ を余因子行列を用いて示せ。
  ],
  hint: [
    $A = mat(a, b; c, d)$ に対し余因子行列 $tilde(A) = mat(d, -b; -c, a)$ との積を計算する。
  ],
  solution: [
    ($==>$) $A B = I$ なら定理 2.2.3 より $det(A) det(B) = det(I) = 1$ なので $det(A) in R^times$。
    ($<==$) $A tilde(A) = tilde(A) A = det(A) I$ だから、$det(A)$ の逆元を掛けて $A^(-1) = det(A)^(-1) tilde(A)$ が得られる。
  ],
)

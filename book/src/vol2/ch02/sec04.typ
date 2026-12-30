#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch02_Sec04_TensorDual.lean"

#section-header(
  kicker: "第2巻 第2章 環上の加群",
  title: "2.4 テンソル積と双対加群",
  summary: "双線形写像を線形写像に線形化する「テンソル積」の心臓部である Tensor–Hom 随伴と、加群の双対 M* = Hom_R(M, R) および基底によらない自然な二重双対評価写像 ev : M → M** を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "テンソル積",
    "双対加群",
  ),
)

== 2.4.1 双線形写像と Tensor–Hom 随伴

#def-box(
  id: "v2-c02-s04-def-bilin-tensor",
  num: "2.4.1",
  title: "双線形写像とテンソル積 M ⊗_R N",
)[
  可換環 $R$ 上の加群 $M, N, P$ に対し、各変数についてそれぞれ $R$-線形である写像 $B : M times N -> P$ を*$R$-双線形写像*という。

  *$R$-テンソル積* $M ⊗_R N$ は、双線形写像 $⊗ : M times N -> M ⊗_R N$ を持ち、任意の双線形写像 $B : M times N -> P$ が一意な $R$-線形写像 $tilde(B) : M ⊗_R N -> P$ に分解する普遍対象として定義される：
  $ op("Hom")_R (M ⊗_R N, P) tilde.equiv op("Bilin")_R (M, N; P). $
]

#thm-box(
  id: "v2-c02-s04-thm-tensor-hom-adj",
  num: "2.4.2",
  title: "双線形写像のカリー化（Tensor–Hom 随伴）",
)[
  可換環 $R$ 上の任意の加群 $M, N, P$ に対し、$op("Hom")_R (N, P)$ は自然な $R$-加群構造を持ち、カリー化によって全単射
  $ op("Bilin")_R (M, N; P) tilde.equiv op("Hom")_R (M, op("Hom")_R (N, P)) $
  が得られる。テンソル積の普遍性と合わせると、これが *Tensor–Hom 随伴*
  $
    op("Hom")_R (M ⊗_R N, P) tilde.equiv op("Hom")_R (M, op("Hom")_R (N, P))
  $
  を与える。
]

#proof4(
  id: "v2-c02-s04-thm-tensor-hom-adj",
  title: "定理 2.4.2（Tensor–Hom 随伴）",
  intuition: [
    第1巻 1.2 節で見た集合のカリー化 $op("Map")(X times Y, Z) tilde.equiv op("Map")(X, op("Map")(Y, Z))$ の線形版である。第 1 変数を止めれば第 2 変数について線形写像になり、その対応自体が第 1 変数について線形になる。
  ],
  standard: [
    $B in op("Bilin")_R (M, N; P)$ に対し $Phi(B)(m) := (n |-> B(m, n))$ と定める。$B$ の右線形性から $Phi(B)(m) in op("Hom")_R (N, P)$、左線形性から $Phi(B) in op("Hom")_R (M, op("Hom")_R (N, P))$。逆に $Psi(F)(m, n) := F(m)(n)$ とおけば $Phi$ と $Psi$ は互いに逆写像となる。
  ],
  detailed: [
    Lean 4 ではまず `homModInst`（$R$ の可換性を `smul` の結合・交換に使用）を構成し、`bilinToHom` と `homToBilin` の往復が定義的等号 `rfl` で閉じることを示している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s04-thm-tensor-hom-adj",
)

#example-box(
  id: "v2-c02-s04-ex-tensor",
  num: "2.4.2'",
  title: "テンソル積の計算例：消滅と係数拡大",
)[
  - *消滅の例*：$ZZ\/2 ZZ ⊗_ZZ ZZ\/3 ZZ = 0$。実際
    $
      a ⊗ b = 3(a ⊗ b) - 2(a ⊗ b) = a ⊗ (3 b) - (2 a) ⊗ b = 0 - 0 = 0.
    $
  - *係数拡大*：体拡大 $L\/K$ に対し、$K$-ベクトル空間 $V$ を $V ⊗_K L$ にテンソルすると同じ次元の $L$-ベクトル空間になる（例：$RR^n ⊗_RR CC tilde.equiv CC^n$）。
]

== 2.4.2 双対加群と自然な二重双対評価

#prop-box(
  id: "v2-c02-s04-prop-double-dual",
  num: "2.4.3",
  title: "双対加群と二重双対評価写像 ev : M → M**",
)[
  可換環 $R$ 上の加群 $M$ の双対加群を $M^* := op("Hom")_R (M, R)$ とおく。このとき写像
  $ op("ev") : M -> M^(**), quad m |-> (phi |-> phi(m)) $
  は、基底の選択に一切依存しない自然な $R$-線形写像である。
]

#proof4(
  id: "v2-c02-s04-prop-double-dual",
  title: "命題 2.4.3（二重双対評価写像）",
  intuition: [
    「元 $m$」と「線形汎関数 $phi$」の役割をひっくり返して、$m$ を「$phi$ を受け取って $phi(m)$ を返す装置」とみるだけ。第1巻 1.2 節の「自然な対象」の典型例である。
  ],
  standard: [
    $op("ev")(m)(phi + psi) = (phi + psi)(m) = phi(m) + psi(m)$ より $op("ev")(m) in M^(**)$。さらに $op("ev")(m_1 + m_2)(phi) = phi(m_1 + m_2) = phi(m_1) + phi(m_2)$ および $op("ev")(r m)(phi) = phi(r m) = r phi(m)$ より $op("ev")$ は $R$-線形である。
  ],
  detailed: [
    Lean 4 証明では `DualMod R M` を `LinearMap R M R` の `abbrev` とし、`evalDoubleDual R M` の線形性と適用則 `rfl` をそのまま検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s04-prop-double-dual",
)

#example-box(
  id: "v2-c02-s04-ex-double-dual",
  num: "2.4.3'",
  title: "有限次元ベクトル空間での自然な同型 V ≅ V**",
)[
  $V$ が体 $K$ 上の有限次元ベクトル空間なら、$dim V = dim V^* = dim V^(**)$。さらに非零元 $v eq.not 0$ を含む基底を取れば $phi(v) = 1$ となる $phi in V^*$ が存在するため $op("ev")$ は単射、よって $op("ev") : V arrow.r^tilde.equiv V^(**)$ は*自然な同型*となる（$V tilde.equiv V^*$ は基底依存だが $V tilde.equiv V^(**)$ は基底非依存！）。
]

#diagram-box(
  id: "v2-c02-s04-fig-tensor-adj",
  num: "2.4.1",
  title: "テンソル積の普遍性と Tensor–Hom 随伴",
  file: "v2-c02-s04-fig-tensor-adj.svg",
  caption: [双線形写像 $M times N -> P$ がテンソル積 $M ⊗_R N$ を一意に経由する普遍性とカリー化の対応。],
)

== 発展コラム

#column-box(
  id: "v2-c02-s04-col-galois",
  kind: "galois",
  title: "ガロア降下とテンソル積",
)[
  有限次ガロア拡大 $L\/K$ に対し、$L ⊗_K L tilde.equiv product_(sigma in op("Gal")(L\/K)) L$（$a ⊗ b |-> (a sigma(b))_sigma$）という驚くべき環同型が成り立つ。これが現代代数幾何における*ガロア降下*とエタール拡大の心臓部である。
]

#column-box(
  id: "v2-c02-s04-col-category",
  kind: "category",
  title: "テンソル代数・外積代数・Tor（第3巻へ）",
)[
  定理 2.4.2 は、関手 $(- ⊗_R N)$ が $op("Hom")_R (N, -)$ の左随伴であることを述べる。第3巻では、テンソル積を繰り返し取ることでテンソル代数・対称代数・外積代数（第4章）や導来関手 $op("Tor")_n$（第6章）を構成する。
]

== 演習問題

#exercise-box(
  id: "v2-c02-s04-exer-z2-z3",
  num: "2.4.1",
  title: "ℤ/2ℤ ⊗_ℤ ℤ/3ℤ = 0",
  problem: [
    $ZZ\/2 ZZ ⊗_ZZ ZZ\/3 ZZ = 0$ であることを直接の等式変形で示せ。
  ],
  hint: [
    $1 = 3 - 2$ を使って純粋テンソル $a ⊗ b$ を変形する。
  ],
  solution: [
    任意の $a in ZZ\/2 ZZ, b in ZZ\/3 ZZ$ に対し
    $
      a ⊗ b = 1 dot (a ⊗ b) = (3 - 2)(a ⊗ b) = a ⊗ (3 b) - (2 a) ⊗ b = a ⊗ 0 - 0 ⊗ b = 0.
    $
    生成元がすべて $0$ なので全体が $0$。
  ],
)

#exercise-box(
  id: "v2-c02-s04-exer-ev-inj",
  num: "2.4.2",
  title: "有限次元ベクトル空間で ev : V → V** は同型",
  problem: [
    体 $K$ 上の有限次元ベクトル空間 $V$ に対し、命題 2.4.3 の評価写像 $op("ev") : V -> V^(**)$ が同型であることを示せ。
  ],
  hint: [
    単射性（非零ベクトル $v$ を基底に拡張して双対基底の元 $v^*$ を評価）と次元の比較 $dim V = dim V^(**)$ を使う。
  ],
  solution: [
    $v eq.not 0$ なら $v$ を含む基底 $(v = e_1, e_2, dots, e_n)$ を取れる。$e_1^* in V^*$ は $e_1^*(v) = 1$ を満たすので $op("ev")(v)(e_1^*) = 1 eq.not 0$、よって $op("ev")(v) eq.not 0$ となり単射。$dim V = dim V^* = dim V^(**)$ が有限だから $op("ev")$ は全単射（同型）。
  ],
)

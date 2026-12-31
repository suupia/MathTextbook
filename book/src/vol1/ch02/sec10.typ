#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch02_Sec10_IsoTheorems.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第2章 群の基本",
  title: "2.10 準同型定理",
  summary: "第 2 章の集大成！剰余群の普遍性、第 1 準同型定理（G/ker φ ≅ Im φ）、第 2 準同型定理（H/(H∩N) ≅ HN/N）、第 3 準同型定理（(G/N)/(K/N) ≅ G/K）のすべてを 4 層証明で完結させます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第2章 完結"),
)

第 1 章 1.2 の「写像の標準分解」に群の構造を乗せると、代数学全体で最も頻繁に使われる*準同型定理*（isomorphism theorems）が得られる。

== 2.10.1 剰余群の普遍性と第 1 準同型定理

#thm-box(
  id: "v1-c02-s10-thm-first-iso",
  num: "2.10.1",
  title: "剰余群の普遍性と第 1 準同型定理",
)[
  1. *剰余群の普遍性*：$N ⊴ G$、自然な射影 $pi : G -> G \/ N$（$pi(g) = g N$）、および群準同型 $phi : G -> H$ が $N subset.eq ker(phi)$ を満たすとき、$psi compose pi = phi$ を満たす群準同型 $psi : G \/ N -> H$ が*ただ 1 つ*存在する。
  2. *第 1 準同型定理*：任意の群準同型 $phi : G -> H$ に対して、$ker(phi) ⊴ G$ であり、誘導される写像
    $
      overline(phi) : G \/ ker(phi) -> op("Im")(phi), quad overline(phi)(x ker(phi)) = phi(x)
    $
    は*群同型*である（$G \/ ker(phi) tilde.equiv op("Im")(phi)$）。
]

#proof4(
  id: "v1-c02-s10-thm-first-iso",
  title: "定理 2.10.1（第 1 準同型定理）",
  intuition: [
    $phi$ が $N$ を $e$ に潰すなら、$N$ で割った $G \/ N$ を経由しても情報は一切失われない。とくに $ker(phi)$ ちょうどで割り、終域を $op("Im")(phi)$ に絞れば、単射かつ全射な群同型になる。
  ],
  standard: [
    (1) 代表元の独立性は
    $
      a N = b N & ==> a^(-1) b in N subset.eq ker(phi) \
                & ==> phi(a)^(-1) phi(b) = e \
                & ==> phi(a) = phi(b)
    $
    なので、$psi(a N) := phi(a)$ は well-defined。さらに $psi((a N)(b N)) = phi(a b) = phi(a) phi(b) = psi(a N) psi(b N)$ より準同型。一意性は $psi'(a N) = phi(a) = psi(a N)$ から明らか。

    (2) $N = ker(phi)$ をとれば (1) より well-defined な準同型 $overline(phi) : G \/ ker(phi) -> op("Im")(phi)$ が得られる。
    - *単射*：
      $
        overline(phi)(a ker(phi)) = overline(phi)(b ker(phi)) & ==> phi(a) = phi(b) \
        & ==> a^(-1) b in ker(phi) \
        & ==> a ker(phi) = b ker(phi).
      $
    - *全射*：任意の $y in op("Im")(phi)$ に対し $y = phi(x) = overline(phi)(x ker(phi))$。
  ],
  detailed: [
    補助定理 `eq_of_inv_mul_eq_one`（`a⁻¹ * b = e → a = b`）を用意すると、well-definedness の計算が極めて簡潔になる。Lean 4 では `thm_quotient_group_universal` と `thm_first_iso` として形式化し、暗黙の商群インスタンスを明示的に渡して警告ゼロで型チェックを通している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s10-thm-first-iso",
)

#example-box(
  id: "v1-c02-s10-ex-first-iso",
  num: "2.10.1'",
  title: "第 1 準同型定理の具体例：GLₙ(ℝ)/SLₙ(ℝ) ≅ ℝˣ",
)[
  行列式準同型 $det : op("GL")_n (RR) -> RR^(times)$ は全射で核は $op("SL")_n (RR)$ であるから、第 1 準同型定理により
  $ op("GL")_n (RR) \/ op("SL")_n (RR) tilde.equiv RR^(times) $
  が直ちに従う。同様に符号準同型 $op("sgn") : S_n -> {plus.minus 1}$（$n >= 2$）からは $S_n \/ A_n tilde.equiv ZZ \/ 2 ZZ$ が得られる。
]

== 2.10.2 第 2 準同型定理（ダイヤモンド同型定理）

#thm-box(
  id: "v1-c02-s10-thm-second-iso",
  num: "2.10.2",
  title: "第 2 準同型定理",
)[
  群 $G$ の部分群 $H <= G$ と正規部分群 $N ⊴ G$ に対して、次が成り立つ。
  1. $H N := { h n mid(|) h in H, n in N }$ は $G$ の部分群であり、$N ⊴ H N$ である。
  2. $H inter N ⊴ H$ である。
  3. 群同型 $H \/ (H inter N) tilde.equiv H N \/ N$ が成り立つ。
]

#proof4(
  id: "v1-c02-s10-thm-second-iso",
  title: "定理 2.10.2（第 2 準同型定理）",
  intuition: [
    $H$ から $H N \/ N$ へ「$h |-> h N$」と送る準同型を考えると、$H N$ の元は $h n$ なので $h n N = h N$ となって全射になり、核はちょうど $H inter N$ になる。あとは第 1 準同型定理を呼ぶだけ！
  ],
  standard: [
    (1) $e = e e in H N$。$N ⊴ G$ なので $(h_1 n_1)(h_2 n_2) = (h_1 h_2)(h_2^(-1) n_1 h_2 dot n_2) in H N$、および $(h n)^(-1) = h^(-1)(h n^(-1) h^(-1)) in H N$。よって $H N <= G$ であり、$N ⊴ G$ から $N ⊴ H N$。

    (2) 合成準同型 $phi : H arrow.hook H N ->^(pi) H N \/ N, h |-> h N$ を考える。$ker(phi) = { h in H mid(|) h in N } = H inter N$ なので、定理 2.8.3 (3) より $H inter N ⊴ H$。

    (3) 任意の $x = h n in H N$ に対し $phi(h) = h N = h n N = x N$ なので $phi$ は全射。第 1 準同型定理より $H \/ (H inter N) tilde.equiv H N \/ N$。
  ],
  detailed: [
    `subgroupProd H N hN` で $H N$ を部分群として構成し、合成準同型 `φ = (quotientMkHom NinHN hNorm1).comp incl` の核が `HcapN` に一致すること（`hker_eq`）と全射性（`hsurj`）を示して、直接同型写像 `ψ : H/(H∩N) → HN/N` を構成している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s10-thm-second-iso",
)

#example-box(
  id: "v1-c02-s10-ex-second-iso",
  num: "2.10.2'",
  title: "第 2 準同型定理の具体例：4ℤ/12ℤ ≅ 2ℤ/6ℤ",
)[
  加法群 $G = ZZ$ で $H = 4 ZZ$, $N = 6 ZZ$ とおく。このとき $H + N = gcd(4, 6) ZZ = 2 ZZ$、$H inter N = op("lcm")(4, 6) ZZ = 12 ZZ$ である。したがって第 2 準同型定理により
  $ 4 ZZ \/ 12 ZZ tilde.equiv 2 ZZ \/ 6 ZZ $
  （どちらも位数 3 の巡回群 $ZZ \/ 3 ZZ$）が得られる。
]

== 2.10.3 第 3 準同型定理

#thm-box(
  id: "v1-c02-s10-thm-third-iso",
  num: "2.10.3",
  title: "第 3 準同型定理",
)[
  群 $G$ の正規部分群 $N, K ⊴ G$ が $N subset.eq K$ を満たすならば、$K \/ N ⊴ G \/ N$ であり、群同型
  $ (G \/ N) \/ (K \/ N) tilde.equiv G \/ K $
  が成り立つ。
]

#proof4(
  id: "v1-c02-s10-thm-third-iso",
  title: "定理 2.10.3（第 3 準同型定理）",
  intuition: [
    「分数の約分」と同じである！まず $N$ で割り、さらに $K \/ N$ で割る操作は、最初から一気に $K$ で割る操作と同じ結果になる。
  ],
  standard: [
    自然な射影 $pi_K : G -> G \/ K$ の核は $K$ であり $N subset.eq K$ なので、定理 2.10.1 (1)（剰余群の普遍性）より全射群準同型 $overline(pi)_K : G \/ N -> G \/ K, g N |-> g K$ が存在する。その核は
    $
      ker(overline(pi)_K) = { g N in G \/ N mid(|) g K = K } = { g N mid(|) g in K } = K \/ N
    $
    であるから、$K \/ N ⊴ G \/ N$。これに第 1 準同型定理を適用すれば $(G \/ N) \/ (K \/ N) tilde.equiv G \/ K$ を得る。
  ],
  detailed: [
    Lean 4 証明は驚くほど美しく、まさに `thm_quotient_group_universal` → `thm_ker_isNormal` → `thm_first_iso` → `prop_iso_comp` の 4 手で完結している！
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c02-s10-thm-third-iso",
  lean-note: [
    第 1・第 2・第 3 準同型定理は、いずれも「適切な全射準同型を作って第 1 準同型定理に流し込む」という統一戦略で証明できる。
  ],
)

#example-box(
  id: "v1-c02-s10-ex-third-iso",
  num: "2.10.3'",
  title: "第 3 準同型定理の具体例：(ℤ/12ℤ)/(4ℤ/12ℤ) ≅ ℤ/4ℤ",
)[
  $G = ZZ$, $N = 12 ZZ$, $K = 4 ZZ$ とおくと $N subset.eq K$。$G \/ N = ZZ \/ 12 ZZ$, $K \/ N = 4 ZZ \/ 12 ZZ = {[0], [4], [8]}$, $G \/ K = ZZ \/ 4 ZZ$ であり、第 3 準同型定理から
  $ (ZZ \/ 12 ZZ) \/ (4 ZZ \/ 12 ZZ) tilde.equiv ZZ \/ 4 ZZ $
  （「分数の約分」のように $12 ZZ$ が打ち消し合う）が得られる。
]

#diagram-box(
  id: "v1-c02-s10-fig-iso-theorems",
  num: "2.10.1",
  title: "第 1・第 2 準同型定理の可換図式",
  file: "v1-c02-s10-fig-iso-theorems.svg",
  caption: [左：第 1 準同型定理 G/ker(φ) ≅ Im(φ)。右：第 2 準同型定理（ダイヤモンド同型定理）HN/N ≅ H/(H∩N)。],
)

== 発展コラム

#column-box(
  id: "v1-c02-s10-col-galois",
  kind: "galois",
  title: "可解群と 5 次方程式の不解性への道",
)[
  「5 次以上の一般代数方程式はべき根で解けない」というアーベル・ルフィニの定理とガロアの定理では、ガロア群 $G$ が正規部分群の列
  $
    {e} = G_0 ⊴ G_1 ⊴ dots.c ⊴ G_r = G
  $
  であって各商群 $G_(i+1) \/ G_i$ が可換群（巡回群）となるものを持つか（*可解群*）が判定基準になる。その構造を分解・再構成する道具こそが、本節の 3 つの準同型定理である。
]

#column-box(
  id: "v1-c02-s10-col-category",
  kind: "category",
  title: "余等化子としての G/N と正規モノ・エピ分解",
)[
  定理 2.10.1 (1) は、$G \/ N$ が射影の*普遍性*によって（同型を除き）一意に定まることを意味する。さらに第 1 準同型定理 $G \/ ker(phi) tilde.equiv op("Im")(phi)$ は、圏論における「射の正規エピ・モノ分解（canonical factorization）」の群論版であり、環・加群・線形空間のすべてで全く同じ形で成り立つ。
]

== 演習問題

#exercise-box(
  id: "v1-c02-s10-exer-sgn-iso",
  num: "2.10.1",
  title: "対称群 Sₙ と交代群 Aₙ の商群",
  problem: [
    符号準同型 $op("sgn") : S_n -> {plus.minus 1}$（$n >= 2$）に第 1 準同型定理を適用し、$S_n \/ A_n tilde.equiv {plus.minus 1} tilde.equiv ZZ \/ 2 ZZ$ を示せ。
  ],
  hint: [
    互換 $(1 2)$ が $op("sgn")((1 2)) = -1$ を満たすことから全射性が言える。
  ],
  solution: [
    $n >= 2$ なので互換 $(1 2) in S_n$ が存在し、$op("sgn")(e) = 1$, $op("sgn")((1 2)) = -1$ より $op("sgn")$ は全射。核は定義より交代群 $A_n = ker(op("sgn"))$ である。第 1 準同型定理より $S_n \/ A_n tilde.equiv {plus.minus 1} tilde.equiv ZZ \/ 2 ZZ$。
  ],
)

#exercise-box(
  id: "v1-c02-s10-exer-exp-iso",
  num: "2.10.2",
  title: "円周群 S¹ ≅ ℝ/ℤ",
  problem: [
    写像 $phi : (RR, +) -> (CC^(times), dot), phi(x) = e^(2 pi i x)$ に第 1 準同型定理を適用して、$RR \/ ZZ tilde.equiv S^1 = { z in CC mid(|) |z| = 1 }$ を示せ。
  ],
  hint: [
    $e^(2 pi i x) = 1 <==> x in ZZ$ を確認する。
  ],
  solution: [
    $phi(x + y) = e^(2 pi i (x + y)) = e^(2 pi i x) e^(2 pi i y) = phi(x) phi(y)$ より群準同型。核は $ker(phi) = { x in RR mid(|) e^(2 pi i x) = 1 } = ZZ$。また任意の $z in S^1$ は $z = e^(2 pi i theta)$（$theta in [0, 1)$）と書けるので $op("Im")(phi) = S^1$。第 1 準同型定理より $RR \/ ZZ tilde.equiv S^1$。
  ],
)

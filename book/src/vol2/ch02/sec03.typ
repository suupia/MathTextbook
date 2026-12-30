#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch02_Sec03_ExactCompNoether.lean"

#section-header(
  kicker: "第2巻 第2章 環上の加群",
  title: "2.3 完全系列・組成列とネーター加群",
  summary: "現代代数学の共通言語「短完全系列」を導入し、分裂補題とネーター加群の短完全系列閉性を Lean 4 で形式証明します。ここからジョルダン–ヘルダーの定理や第3巻のホモロジー代数へと広がります。",
  badges: (
    "Lean 4 Verified",
    "完全系列・分裂補題",
    "ネーター加群",
  ),
)

== 2.3.1 完全系列と分裂補題

#def-box(
  id: "v2-c02-s03-def-exact-seq",
  num: "2.3.1",
  title: "短完全系列",
)[
  $R$-加群と $R$-線形写像の列
  $ 0 -> L arrow.r^i M arrow.r^p N -> 0 $
  が次をすべて満たすとき、これを*短完全系列*（short exact sequence）という。
  1. $i$ は単射（$ker i = 0$）。
  2. $op("Im") i = ker p$（$M$ での*完全性*）。
  3. $p$ は全射（$op("Im") p = N$）。
]

#thm-box(
  id: "v2-c02-s03-thm-splitting-lemma",
  num: "2.3.2",
  title: "短完全系列の分裂補題",
)[
  短完全系列 $0 -> L arrow.r^i M arrow.r^p N -> 0$ に対し、$p compose s = op("id")_N$ を満たす $R$-線形写像（切断）$s : N -> M$ が存在するならば、
  $ phi : L times N -> M, quad (l, n) |-> i(l) + s(n) $
  は $R$-加群の*同型*である。
]

#proof4(
  id: "v2-c02-s03-thm-splitting-lemma",
  title: "定理 2.3.2（分裂補題）",
  intuition: [
    $M$ の任意の元 $m$ は、切断 $s(p(m))$ を差し引くと $ker p = op("Im") i$ の中へ落ちる！　だから $M$ は「$L$ 成分」と「$N$ 成分」に過不足なく直和分解される。
  ],
  standard: [
    *単射性*：$i(l_1) + s(n_1) = i(l_2) + s(n_2)$ に $p$ を施すと $p compose i = 0$ と $p compose s = op("id")_N$ より $n_1 = n_2$。これを戻して消去すると $i(l_1) = i(l_2)$、$i$ の単射性から $l_1 = l_2$。

    *全射性*：任意の $m in M$ に対し $n := p(m)$ とおくと $p(m - s(n)) = p(m) - p(s(p(m))) = 0$。完全性から $m - s(n) = i(l)$ なる $l in L$ が取れ、$m = i(l) + s(n) = phi(l, n)$。
  ],
  detailed: [
    Lean 4 では `ShortExact` 構造体を定義し、`p.map_add`・`prop_linearmap_neg`・`i_inj`・`exact` から直接 `φ` の線形性・単射性・全射性を形式証明している（第1巻 4.7 節の非可換版＝半直積と好対照！）。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s03-thm-splitting-lemma",
)

#example-box(
  id: "v2-c02-s03-ex-splitting",
  num: "2.3.2'",
  title: "分裂する短完全系列と分裂しない例",
)[
  - *分裂する例*：体 $K$ 上の短完全系列は、常に基底を延長して切断 $s$ を作れるため*すべて分裂*する。
  - *分裂しない例*：$0 -> ZZ arrow.r^(times 2) ZZ -> ZZ\/2 ZZ -> 0$。もし切断 $s : ZZ\/2 ZZ -> ZZ$ があれば $2 s([1]) = s([0]) = 0$ より $s([1]) = 0$ となり $p(s([1])) = [0] eq.not [1]$ で矛盾。実際 $ZZ ≇ ZZ times ZZ\/2 ZZ$。
]

== 2.3.2 ネーター加群と組成列

#thm-box(
  id: "v2-c02-s03-thm-noetherian-ses",
  num: "2.3.3",
  title: "短完全系列におけるネーター加群の閉性",
)[
  短完全系列 $0 -> L arrow.r^i M arrow.r^p N -> 0$ において、$L$ と $N$ がともにネーター加群（部分加群の昇鎖条件 ACC を満たす）ならば、中央の $M$ もネーター加群である。
]

#proof4(
  id: "v2-c02-s03-thm-noetherian-ses",
  title: "定理 2.3.3（ネーター加群の閉性）",
  intuition: [
    $M$ の昇鎖 $F_n$ を $L$ へ引き戻した昇鎖と $N$ へ押し出した昇鎖は、それぞれ $K_L, K_N$ で止まる。すると $K = max(K_L, K_N)$ より先は、$N$ 側の成分も $L$ 側の誤差も動かなくなる！
  ],
  standard: [
    $M$ の部分加群昇鎖 $(F_n)$ に対し、$L$ の昇鎖 $i^(-1)(F_n)$ が $K_L$ で、$N$ の昇鎖 $p(F_n)$ が $K_N$ で停留するとする。$K = max(K_L, K_N)$ とし、$n >= K$ と $m in F_n$ を取る。$p(m) in p(F_n) = p(F_K)$ より $p(m) = p(m_0)$ となる $m_0 in F_K$ がある。$p(m - m_0) = 0$ なので $m - m_0 = i(l)$ なる $l in L$ が存在し、$m - m_0 in F_n$ より $l in i^(-1)(F_n) = i^(-1)(F_K)$。ゆえに $m - m_0 in F_K$、$m_0 in F_K$ と足して $m in F_K$。
  ],
  detailed: [
    Lean 4 証明では `fL n` と `fN n` の部分加群構造を直接構成し、`K := max KL KN` に対して `Nat.le_max_left` / `Nat.le_max_right` で停留性を厳密に検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s03-thm-noetherian-ses",
)

#example-box(
  id: "v2-c02-s03-ex-comp-series",
  num: "2.3.3'",
  title: "ℤ/12ℤ の組成列とネーター加群",
)[
  - *有限生成加群はネーター*：定理 2.3.3 の帰納法からネーター環 $R$ 上の $R^n$ はネーター加群。よってその商として書ける任意の有限生成 $R$-加群もネーター加群になる。
  - *組成列の例*：$ZZ\/12 ZZ$ の組成列 $ZZ\/12 ZZ supset 2 ZZ\/12 ZZ supset 6 ZZ\/12 ZZ supset 0$ の商因子は $(ZZ\/2 ZZ, ZZ\/3 ZZ, ZZ\/2 ZZ)$。別の列を取っても順序を除いて同じ単純加群が現れる（ジョルダン–ヘルダーの定理）。
]

#diagram-box(
  id: "v2-c02-s03-fig-ses-split",
  num: "2.3.1",
  title: "短完全系列と分裂補題",
  file: "v2-c02-s03-fig-ses-split.svg",
  caption: [短完全系列 $0 -> L -> M -> N -> 0$。右逆射 $s$（切断）があると $M$ は $L times N$ の直和に分解する。],
)

== 発展コラム

#column-box(
  id: "v2-c02-s03-col-galois",
  kind: "galois",
  title: "ガロア群の拡大と可解性",
)[
  群の短完全系列 $1 -> N -> G -> H -> 1$ で $N$ と $H$ が可解なら $G$ も可解（第1巻 4.3 節）。これは「$L, N$ ネーター $==> M$ ネーター」と全く同じ「部分と商から全体が分かる」拡大の原理である。
]

#column-box(
  id: "v2-c02-s03-col-category",
  kind: "category",
  title: "蛇の補題と長完全系列（第3巻へ）",
)[
  第3巻第6章のホモロジー代数では、短完全系列を「鎖複体」に並べると*長完全系列*と導来関手 $op("Ext")^n, op("Tor")_n$ が生まれる。とくに $op("Ext")^1_R (N, L)$ は「$0 -> L -> M -> N -> 0$ がどれだけ分裂から遠いか」を測る群になる。
]

== 演習問題

#exercise-box(
  id: "v2-c02-s03-exer-no-split",
  num: "2.3.1",
  title: "0 → ℤ → ℤ → ℤ/2ℤ → 0 が分裂しないこと",
  problem: [
    $0 -> ZZ arrow.r^(times 2) ZZ -> ZZ\/2 ZZ -> 0$ に $ZZ$-線形な切断 $s : ZZ\/2 ZZ -> ZZ$ が存在しないことを示せ。
  ],
  hint: [
    $s([1]) = k in ZZ$ とおいて $2 k$ を計算する。
  ],
  solution: [
    $2 k = 2 s([1]) = s(2 [1]) = s([0]) = 0$ より $k = 0$。すると $p(s([1])) = p(0) = [0] eq.not [1]$ となり切断の条件に矛盾。
  ],
)

#exercise-box(
  id: "v2-c02-s03-exer-z12-comp",
  num: "2.3.2",
  title: "ℤ/12ℤ の 2 通りの組成列",
  problem: [
    $ZZ\/12 ZZ$ の組成列を 2 通り挙げ、それぞれの単純因子（組成因子）の重複度付きリストが一致することを確かめよ。
  ],
  hint: [
    $12 = 2 dot 2 dot 3 = 3 dot 2 dot 2$ に対応するイデアル鎖を作る。
  ],
  solution: [
    (1) $ZZ\/12 supset (2) supset (4) supset 0$ → 因子は $(ZZ\/2, ZZ\/2, ZZ\/3)$。
    (2) $ZZ\/12 supset (3) supset (6) supset 0$ → 因子は $(ZZ\/3, ZZ\/2, ZZ\/2)$。
    順序を除き完全に一致する。
  ],
)

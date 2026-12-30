#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec04_PGroups.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.4 p 群とその構造",
  summary: "素数 p に対し位数が pᵏ の群（p 群）を調べ、不動点合同式 |X| ≡ |Xᴳ| (mod p) から非自明な中心の存在、位数 p² の群のアーベル性を導きます。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第4章 4.4"),
)

素数 $p$ に対して、位数が $p^k$（$k >= 0$）となる有限群を *$p$ 群*と呼ぶ。$p$ 群は「軌道の大きさが $1$ か $p$ の倍数しかない」という強烈な制約を持ち、シローの定理の証明の心臓部にもなる。

== 4.4.1 $p$ 群の不動点合同式

#thm-box(
  id: "v1-c04-s04-thm-pgroup-fixed-mod",
  num: "4.4.1",
  title: "p 群の作用と不動点合同式",
)[
  素数 $p$ と有限 $p$ 群 $G$（$|G| = p^k$）が有限集合 $X$ に作用するとき、次が成り立つ：
  $ |X| equiv |X^G| quad (mod p). $
]

#proof4(
  id: "v1-c04-s04-thm-pgroup-fixed-mod",
  title: "定理 4.4.1（p 群の不動点合同式）",
  intuition: [
    $X$ を $G$ の軌道に分割すると、1 点だけの軌道が $X^G$ に集まり、2 点以上の軌道はどれも大きさが $p^k$ の約数（$> 1$）なので $p$ の倍数になる。$mod p$ で見れば大きい軌道はすべて消えてしまう！
  ],
  standard: [
    $X$ は互いに素な軌道の和集合に分解される：
    $
      X = X^G ⊔ (G dot.op x_1) ⊔ dots.c ⊔ (G dot.op x_r) quad (|G dot.op x_i| >= 2).
    $
    各 $i$ について軌道・安定化群定理より $|G dot.op x_i|$ は $|G| = p^k$ を割り切る。$p$ は素数で $|G dot.op x_i| >= 2$ だから、$p divides |G dot.op x_i|$。両辺を $p$ で割った余りを取れば $|X| equiv |X^G| (mod p)$ を得る。
  ],
  detailed: [
    Lean 4 では軌道の総和を明示的なリストで扱う代わりに、$|Y|$ に関する*強帰納法*（`Nat.strongRecOn`）で証明している。不動点でない元 $y_0$ を 1 つ選び、その軌道 $O$（大きさ $d >= 2$ かつ $p divides d$）を取り除いた $G$ 不変な補集合 $Y' = Y without O$ には全く同じ個数の不動点があり、$|Y| = d + |Y'|$ から $mod p$ で帰納仮定に繋がる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s04-thm-pgroup-fixed-mod",
)

#example-box(
  id: "v1-c04-s04-ex-d4-mod2",
  num: "4.4.1'",
  title: "D₄（2 群）の正方形の対角線・頂点・辺への作用",
)[
  $D_4$（位数 $2^3 = 8$）が 4 頂点に作用するとき、どの頂点も不動点でない（$|X^(D_4)| = 0$）が $|X| = 4 equiv 0 (mod 2)$。一方、正方形の中心 $1$ 点を含む 5 点の集合に作用させると不動点は中心のみ（$1$ 個）で $5 equiv 1 (mod 2)$。もし $|X|$ が奇数なら、不動点が*必ず 1 つ以上存在する*ことが直ちに従う。
]

== 4.4.2 非自明な $p$ 群の中心

#thm-box(
  id: "v1-c04-s04-thm-pgroup-center-nontrivial",
  num: "4.4.2",
  title: "非自明な p 群の中心は非自明",
)[
  素数 $p$ と $k >= 1$ に対し、位数 $p^k$ の群 $G$ の中心 $Z(G)$ は非自明である：
  $ |Z(G)| >= p > 1 quad (text("とくに ") exists z in Z(G), z eq.not e). $
]

#proof4(
  id: "v1-c04-s04-thm-pgroup-center-nontrivial",
  title: "定理 4.4.2（p 群の中心の非自明性）",
  intuition: [
    $G$ に共役作用させたときの不動点がまさに中心 $Z(G)$ である。定理 4.4.1 より $|Z(G)| equiv |G| = p^k equiv 0 (mod p)$。単位元 $e in Z(G)$ があるから $|Z(G)|$ は $0$ ではなく、よって少なくとも $p$ 以上！
  ],
  standard: [
    $G$ への共役作用に定理 4.4.1 を適用すると、不動点集合が $Z(G)$ であるから
    $ |Z(G)| equiv |G| = p^k equiv 0 quad (mod p). $
    したがって $p divides |Z(G)|$。ところが $e in Z(G)$ より $|Z(G)| >= 1$ なので、$|Z(G)| >= p >= 2$ となり、単位元以外の元 $z in Z(G)$ が存在する。
  ],
  detailed: [
    Lean 4 では `thm_pgroup_fixed_mod` に `conjAction G` を渡し、`e` が不動点であることから `0 < zcard` を得て、`p ∣ zcard` と `2 ≤ p` から `2 ≤ zcard` を導く。`Fin zcard` の `0` 番目と `1` 番目の像のどちらかが必ず $e$ でないことを `by_cases` で取り出している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s04-thm-pgroup-center-nontrivial",
)

#example-box(
  id: "v1-c04-s04-ex-d4-q8-center",
  num: "4.4.2'",
  title: "位数 8 の非アーベル 2 群 D₄ と Q₈ の中心",
)[
  位数 $8 = 2^3$ の非アーベル群は同型を除いて $D_4$ と四元数群 $Q_8 = {plus.minus 1, plus.minus i, plus.minus j, plus.minus k}$ の 2 つである。それぞれの中心は
  $ Z(D_4) = {e, r^2}, quad Z(Q_8) = {1, -1} $
  であり、どちらも位数 $2$ で非自明である。
]

== 4.4.3 位数 $p^2$ の群はアーベル群

#thm-box(
  id: "v1-c04-s04-cor-p2-abelian",
  num: "4.4.3",
  title: "G/Z(G) が巡回群なら G はアーベル群（系：位数 p² の群はアーベル）",
)[
  群 $G$ とその中心に含まれる正規部分群 $Z subset.eq Z(G)$ について、商群 $G \/ Z$ が巡回群ならば $G$ はアーベル群である。

  *系*：素数 $p$ に対し、位数 $p^2$ の群 $G$ は必ずアーベル群であり、$C_(p^2)$ または $C_p times C_p$ のいずれかに同型である。
]

#proof4(
  id: "v1-c04-s04-cor-p2-abelian",
  title: "定理 4.4.3（G/Z(G) 巡回と位数 p² の群）",
  intuition: [
    $G \/ Z$ の生成元を $g Z$ とすると、$G$ の元はすべて「$g$ のべき乗 × 中心の元」の形に書ける。$g$ のべき乗同士も、中心の元との積もすべて可換なので、$G$ 全体が可換になる！
  ],
  standard: [
    $G \/ Z = chevron.l g Z chevron.r$ とおく。任意の $x, y in G$ に対し $x Z = g^j Z$, $y Z = g^k Z$ となる $j, k in ZZ$ があり、$x = g^j z_1$, $y = g^k z_2$（$z_1, z_2 in Z$）と書ける。$z_1, z_2 in Z(G)$ かつ $g^j g^k = g^(j+k) = g^k g^j$ より、
    $
      x y = g^j z_1 g^k z_2 = g^(j+k) z_1 z_2 = g^(k+j) z_2 z_1 = g^k z_2 g^j z_1 = y x.
    $
    *系*：$|G| = p^2$ なら定理 4.4.2 より $|Z(G)| in {p, p^2}$。$|Z(G)| = p^2$ なら明らかにアーベル。$|Z(G)| = p$ なら $|G \/ Z(G)| = p$（素数）で巡回群となるため、前半より $G$ はアーベル（実は矛盾して $Z(G) = G$）。
  ],
  detailed: [
    Lean 4 では前半の補題 `lem_abelian_of_quotient_center_cyclic` を完全に証明している。商群でのべき乗 `@gpow _ qZ (mk g) k = mk (gpow g k)` を自然数・負の整数それぞれで検証したのち、`prop_gpow_comm` と `hZsub` を `calc` で繋げて可換性を閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s04-cor-p2-abelian",
)

#example-box(
  id: "v1-c04-s04-ex-order4-9",
  num: "4.4.3'",
  title: "位数 4 および位数 9 の群の完全分類",
)[
  - 位数 $4 = 2^2$ の群は、すべてアーベル群で $C_4$ と $C_2 times C_2$（クラインの四元群）の 2 種類しかない。
  - 位数 $9 = 3^2$ の群もすべてアーベル群で、$C_9$ と $C_3 times C_3$ の 2 種類しかない。

  非アーベルな最小の $p$ 群は位数 $p^3$（例：$p = 2$ なら $D_4$ と $Q_8$）から初めて登場する。
]

#diagram-box(
  id: "v1-c04-s04-fig-pgroup-center",
  num: "4.4.1",
  title: "p 群の類等式と中心の非自明性",
  file: "v1-c04-s04-fig-pgroup-center.svg",
  caption: [非自明な p 群では非中心共役類の大きさがすべて p で割り切れるため、mod p の類等式から |Z(G)| ≥ p が従う。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s04-col-galois",
  kind: "galois",
  title: "p 群はすべて可解群（べき零群）",
)[
  定理 4.4.2 を繰り返すと、非自明な $p$ 群 $G$ に対して中心の列 ${e} = Z_0 subset Z_1 subset dots.c subset Z_r = G$（ここで $Z_(i+1)\/Z_i = Z(G\/Z_i)$）が得られ、とくに $p$ 群はすべて*可解群*である。したがって、ガロア群の位数が $2^k$ である拡大体（たとえば*定規とコンパスで作図可能な数*の拡大体！）は必ず平方根の塔で書ける。
]

#column-box(
  id: "v1-c04-s04-col-category",
  kind: "category",
  title: "中心と圏の中心",
)[
  群 $G$ を 1 対象圏 $bold("B") G$ と見なしたとき、中心 $Z(G)$ は恒等関手 $op("Id")_(bold("B") G)$ の*自己自然変換の集合* $op("End")(op("Id"))$ に一致する。実は任意の環やモノイド圏でも同様に「恒等関手の自己自然変換」として中心が定義される。
]

== 演習問題

#exercise-box(
  id: "v1-c04-s04-exer-p-group-solv",
  num: "4.4.1",
  title: "p 群が可解群であることの証明",
  problem: [
    定理 4.4.2 と定理 4.3.3 を用いて、すべての有限 $p$ 群が可解群であることを $|G|$ に関する帰納法で示せ。
  ],
  hint: [
    $|G| = 1$ は自明。$|G| > 1$ のとき $Z = Z(G)$ と商 $G\/Z$ に帰納法を適用する。
  ],
  solution: [
    $|G| = 1$ のときは自明に可解。$|G| = p^k$（$k >= 1$）のとき、定理 4.4.2 より $Z(G) eq.not {e}$。$Z(G)$ はアーベル群ゆえ可解であり、$|G\/Z(G)| < |G|$ かつ $|G\/Z(G)|$ も $p$ のべき乗なので帰納法の仮定より $G\/Z(G)$ も可解。したがって定理 4.3.3 により $G$ は可解である。
  ],
)

#exercise-box(
  id: "v1-c04-s04-exer-index-p",
  num: "4.4.2",
  title: "p 群の指数 p の部分群の正規性",
  problem: [
    位数 $p^k$ の $p$ 群 $G$ の部分群 $H$ が $[G : H] = p$ を満たすならば、$H ⊴ G$ であることを示せ。
  ],
  hint: [
    $G$ が左剰余類集合 $G\/H$ に左掛け算で作用する準同型 $phi : G -> S_p$ を考える。
  ],
  solution: [
    $phi : G -> S_p$ の核を $K = ker(phi)$ とすると $K subset.eq H$ であり、$[G : K] = |phi(G)|$ は $p!$ と $p^k$ の両方を割り切る。$p!$ を割り切る $p$ の最大べきは $p^1 = p$ だから $[G : K] divides p$。一方 $K subset.eq H subset G$ より $[G : K] >= [G : H] = p$ なので $K = H$。核は正規なので $H ⊴ G$。
  ],
)

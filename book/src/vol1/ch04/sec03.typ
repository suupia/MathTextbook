#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec03_CommutatorSolvable.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.3 交換子群と可解群",
  summary: "群の「非可換さ」を測る交換子群 [G, G] とその普遍性を証明し、導来列を通じてガロア理論の主役である可解群の基本性質（部分群・剰余群・拡大）を確立します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第4章 4.3"),
)

方程式がべき根で解けるかどうかは、そのガロア群が*可解群*（アーベル群の積み重ねで分解できる群）であるかどうかに帰着される。本節ではその土台となる交換子群と可解群を厳密に扱う。

== 4.3.1 交換子群の正規性とアーベル化の普遍性

群 $G$ の 2 元 $x, y in G$ に対して $[x, y] := x y x^(-1) y^(-1)$ を*交換子*という。$[x, y] = e <==> x y = y x$ であり、交換子は非可換性の度合いを測る。交換子全体で生成される部分群を*交換子群* $[G, G] = chevron.l [x, y] mid(bar) x, y in G chevron.r$ という。

#thm-box(
  id: "v1-c04-s03-thm-comm-normal-abelian",
  num: "4.3.1",
  title: "交換子群の正規性とアーベル化の普遍性",
)[
  任意の群 $G$ に対して、次が成り立つ。
  1. 交換子群 $[G, G]$ は $G$ の正規部分群である（$[G, G] ⊴ G$）。
  2. 正規部分群 $N ⊴ G$ について、剰余群 $G \/ N$ がアーベル群であることと $[G, G] subset.eq N$ は同値である。
  とくに $G^"ab" = G \/ [G, G]$（*アーベル化*）はアーベル群であり、$G$ からアーベル群への準同型はすべて $G^"ab"$ を一意に経由する。
]

#proof4(
  id: "v1-c04-s03-thm-comm-normal-abelian",
  title: "定理 4.3.1（交換子群とアーベル化）",
  intuition: [
    交換子の共役はまた交換子になり、剰余群で $a b = b a$ となることは「$a b b^(-1) a^(-1)$、つまり交換子が $N$ に吸収されて消えること」そのものである。
  ],
  standard: [
    (1) $g in G$ に対し $g [a, b] g^(-1) = [g a g^(-1), g b g^(-1)] in [G, G]$。生成元が共役で $[G, G]$ に留まるので、$K = { y in G mid(bar) g y g^(-1) in [G, G] }$ は生成元を含む部分群、したがって $[G, G] subset.eq K$。ゆえに $[G, G] ⊴ G$。

    (2) $G \/ N$ がアーベル群ならば、任意の $a, b in G$ で $(a b) N = (b a) N$、すなわち $(b a)^(-1)(a b) in N$。$N$ の正規性より
    $
      (a b) dot.op (b a)^(-1)(a b) dot.op (a b)^(-1) = a b a^(-1) b^(-1) = [a, b] in N.
    $
    生成集合が $N$ に含まれるので $[G, G] subset.eq N$。

    逆に $[G, G] subset.eq N$ ならば、任意の $x, y in G$ に対して $(x y)^(-1)(y x) = y^(-1) x^(-1) y x = [y^(-1), x^(-1)] in [G, G] subset.eq N$ なので $(x y) N = (y x) N$。
  ],
  detailed: [
    Lean 4 では `thm_comm_isNormal` と `thm_quotient_abelian_iff_comm_subset` として、`thm_closure_le_iff`（生成部分群の最小性）を活用して簡潔に証明している。なお逆向きの等式 $(x y)^(-1)(y x) = [y^(-1), x^(-1)]$ に注意すると、正規性を改めて使う必要すらなく 3 行で閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s03-thm-comm-normal-abelian",
)

#example-box(
  id: "v1-c04-s03-ex-s3-comm",
  num: "4.3.1'",
  title: "対称群 Sₙ の交換子群とアーベル化",
)[
  符号準同型 $op("sgn") : S_n -> {plus.minus 1}$ の終域はアーベル群なので、定理 4.3.1(2) より $[S_n, S_n] subset.eq ker(op("sgn")) = A_n$。$n = 3$ では $[(1 thin 2), (2 thin 3)] = (1 thin 2 thin 3)$ が $A_3$ を生成するため $[S_3, S_3] = A_3$ であり、アーベル化は $S_3 \/ A_3 tilde.equiv C_2$ である。実際、一般の $n >= 3$ でも $[S_n, S_n] = A_n$ が成り立つ。
]

== 4.3.2 可解群の部分群・剰余群・拡大

$G^((0)) := G$, $G^((k+1)) := [G^((k)), G^((k))]$ と帰納的に定まる正規部分群の降鎖を*導来列*という。ある自然数 $k$ が存在して $G^((k)) = {e}$ となるとき、$G$ を*可解群*という。

#thm-box(
  id: "v1-c04-s03-thm-solvable-subgroup-quotient",
  num: "4.3.2",
  title: "可解群の部分群と剰余群は可解",
)[
  $G$ が可解群であるとする。
  1. 任意の部分群 $H lt.eq G$ は可解群である。
  2. 任意の正規部分群 $N ⊴ G$ について、剰余群 $G \/ N$ は可解群である。
]

#proof4(
  id: "v1-c04-s03-thm-solvable-subgroup-quotient",
  title: "定理 4.3.2（可解群の部分群と剰余群）",
  intuition: [
    準同型 $phi : G -> H$ は交換子を交換子へ写すため $phi(G^((k))) subset.eq H^((k))$。包含写像と射影 $pi : G -> G\/N$ に適用すれば、どちらも同じ段数 $k$ 以内に ${e}$ へ潰れる。
  ],
  standard: [
    まず任意の準同型 $phi : G -> H$ について $phi(G^((m))) subset.eq H^((m))$ が帰納法で分かる（$m = 0$ は自明。$phi([a, b]) = [phi(a), phi(b)]$ より生成元が移る）。

    (1) 包含準同型 $iota : H arrow.r.hook G$ に適用すると $H^((k)) subset.eq G^((k)) = {e}$ より $H^((k)) = {e}$。

    (2) 全射準同型 $pi : G arrow.r.twohead G \/ N$ については帰納法で $(G\/N)^((m)) subset.eq pi(G^((m)))$ が分かる（実際等号）。したがって $(G\/N)^((k)) subset.eq pi(G^((k))) = pi({e}) = {e}$。
  ],
  detailed: [
    Lean 4 ではまず補題 `hom_maps_derivedSeries` を証明し、`thm_solvable_subgroup` は包含準同型への 3 行の適用で完了する。`thm_solvable_quotient` では「$q in (G\/N)^((m))$ ならばある $x in G^((m))$ で $pi(x) = q$」を $m$ に関する帰納法で示し、最後に `hk` と `prop_hom_map_one` で閉じる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s03-thm-solvable-subgroup-quotient",
)

#example-box(
  id: "v1-c04-s03-ex-s4-solvable",
  num: "4.3.2'",
  title: "S₄ の導来列と可解性（および S₃ の例）",
)[
  $S_4$ の導来列は
  $ S_4 ⊃ A_4 ⊃ V_4 ⊃ {e} $
  である（各段の商は順に $C_2$, $C_3$, $C_2 times C_2$ とすべてアーベル群！）。したがって $S_4$ は可解群であり、定理 4.3.2 よりその部分群である $A_4, D_4, S_3, V_4$ もすべて可解群である。これが 4 次以下の方程式がべき根で解ける群論的理由である。
]

#thm-box(
  id: "v1-c04-s03-thm-solvable-extension",
  num: "4.3.3",
  title: "可解群による拡大は可解",
)[
  群 $G$ とその正規部分群 $N ⊴ G$ について、$N$ と $G \/ N$ がともに可解群ならば、$G$ も可解群である。
]

#proof4(
  id: "v1-c04-s03-thm-solvable-extension",
  title: "定理 4.3.3（可解群の拡大）",
  intuition: [
    $G\/N$ が $j$ 回で潰れるなら $G^((j))$ は $N$ の中に落ち込む。そこからさらに $N$ が $i$ 回で潰れるのと同じだけ進めば、$G^((j+i))$ は ${e}$ になる。
  ],
  standard: [
    $(G\/N)^((j)) = {e}$、$N^((i)) = {e}$ とする。自然な射影 $pi : G -> G\/N$ に対し $pi(G^((j))) subset.eq (G\/N)^((j)) = {e}$ であるから、$G^((j)) subset.eq ker(pi) = N$。

    次に $m$ に関する帰納法で $G^((j+m)) subset.eq N^((m))$ が従う（$m = 0$ は上で示した。$G^((j+m+1)) = [G^((j+m)), G^((j+m))] subset.eq [N^((m)), N^((m))] = N^((m+1))$）。よって $m = i$ とすれば $G^((j+i)) subset.eq N^((i)) = {e}$。
  ],
  detailed: [
    Lean 4 では `thm_quotient_mk_ker` により `hGj_in_N` を得た後、$m$ に関する帰納法 `hshift` で「$x in G^((j+m)) ==> exists n in N^((m)), n."val" = x$」を証明し、$j + i$ を証人として `IsSolvable G` を構築している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s03-thm-solvable-extension",
)

#example-box(
  id: "v1-c04-s03-ex-ext-order12",
  num: "4.3.3'",
  title: "S₃ や A₄ の可解性を拡大から即座に判定",
)[
  $S_3$ は $A_3 tilde.equiv C_3$ と $S_3 \/ A_3 tilde.equiv C_2$ がともにアーベル（よって可解）なので定理 4.3.3 から可解。同様に $A_4$ も正規部分群 $V_4 tilde.equiv C_2 times C_2$ と商 $A_4 \/ V_4 tilde.equiv C_3$ が可解なので可解であり、さらに $S_4 \/ A_4 tilde.equiv C_2$ より $S_4$ も再び可解であることが即座に従う。
]

#diagram-box(
  id: "v1-c04-s03-fig-solvable-chain",
  num: "4.3.1",
  title: "導来列の比較：可解な S₄ と非可解な S₅",
  file: "v1-c04-s03-fig-solvable-chain.svg",
  caption: [交換子部分群を繰り返し取ると、S₄ は {e} に達する（可解）が、S₅ は非可換単純群 A₅ で停止し続ける（非可解）。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s03-col-galois",
  kind: "galois",
  title: "アーベル・ルフィニの定理と S₅ の非可解性",
)[
  もし $n >= 5$ で $A_n$ が単純群（4.9 節）であれば、$A_n$ は非アーベル単純群なので $[A_n, A_n] = A_n$ となり、導来列は永遠に $A_n$ で止まる（非可解！）。すると定理 4.3.2 の対偶により、$A_n$ を部分群に含む $S_n$ も非可解となり、一般の $n$ 次方程式にはべき根による解の公式が存在しないことが従う。
]

#column-box(
  id: "v1-c04-s03-col-category",
  kind: "category",
  title: "アーベル化関手の左随伴性",
)[
  アーベル化 $G mapsto G^"ab" = G \/ [G, G]$ は、群の圏 $bold("Grp")$ からアーベル群の圏 $bold("Ab")$ への関手を定め、忘却関手 $U : bold("Ab") -> bold("Grp")$ の*左随伴関手*になっている：
  $
    op("Hom")_(bold("Ab"))(G^"ab", A) tilde.equiv op("Hom")_(bold("Grp"))(G, U(A)).
  $
]

== 演習問題

#exercise-box(
  id: "v1-c04-s03-exer-d4-comm",
  num: "4.3.1",
  title: "D₄ の交換子群とアーベル化",
  problem: [
    $D_4 = chevron.l r, s mid(bar) r^4 = s^2 = e, s r s = r^(-1) chevron.r$ の交換子群 $[D_4, D_4]$ とアーベル化 $D_4^"ab"$ を求めよ。
  ],
  hint: [
    $[s, r] = s r s^(-1) r^(-1) = r^(-2) = r^2$ を計算し、$D_4 \/ chevron.l r^2 chevron.r$ の位数を調べる。
  ],
  solution: [
    $[s, r] = r^2 in [D_4, D_4]$ なので $chevron.l r^2 chevron.r = {e, r^2} subset.eq [D_4, D_4]$。一方 $D_4 \/ {e, r^2}$ は位数 $4$ でアーベル群（クラインの四元群 $C_2 times C_2$）なので定理 4.3.1(2) より $[D_4, D_4] subset.eq {e, r^2}$。よって $[D_4, D_4] = {e, r^2}$, $D_4^"ab" tilde.equiv C_2 times C_2$。
  ],
)

#exercise-box(
  id: "v1-c04-s03-exer-solv-prod",
  num: "4.3.2",
  title: "可解群の直積",
  problem: [
    定理 4.3.3 を用いて、2 つの可解群 $G_1, G_2$ の直積 $G_1 times G_2$ が可解群であることを示せ。
  ],
  hint: [
    $N = G_1 times {e} ⊴ G_1 times G_2$ を考える。
  ],
  solution: [
    $N = G_1 times {e}$ は $G_1 times G_2$ の正規部分群であり、$N tilde.equiv G_1$ および $(G_1 times G_2) \/ N tilde.equiv G_2$ がともに可解なので、定理 4.3.3 より $G_1 times G_2$ は可解である。
  ],
)

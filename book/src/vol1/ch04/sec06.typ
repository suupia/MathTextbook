#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec06_GenRel.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.6 生成元と関係式",
  summary: "集合 S 上の自由群 F(S) の普遍性と、正規閉包による群の表示 ⟨S | R⟩ の普遍性を厳密に構成し、二面体群 Dₙ の定義関係と位数を証明します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第4章 4.6"),
)

群を「具体的な元の集合と乗積表」で与える代わりに、「生成元と、それらが満たすべき関係式だけ」で簡潔に記述する手法が*群の表示（presentation）*である。本節ではその厳密な土台となる自由群と正規閉包の普遍性を確立する。

== 4.6.1 自由群とその普遍性

集合 $S$ の各元 $s in S$ とその形式的逆元 $s^(-1)$ を並べた有限の語（word）の全体を、隣接する $s s^(-1)$ や $s^(-1) s$ を消去する同値関係 $~$ で割った商集合を $F(S)$ とおく。語の連結を積とすれば $F(S)$ は群になり、これを $S$ で生成される*自由群*と呼ぶ。

#thm-box(
  id: "v1-c04-s06-thm-free-group-universal",
  num: "4.6.1",
  title: "自由群の普遍性",
)[
  集合 $S$ と自然な埋め込み $iota : S -> F(S)$ に対して、任意の群 $H$ と任意の*写像* $f : S -> H$ が与えられたとき、
  $ forall s in S, quad phi(iota(s)) = f(s) $
  を満たす群準同型 $phi : F(S) -> H$ が*ただ 1 つ*存在する。
]

#proof4(
  id: "v1-c04-s06-thm-free-group-universal",
  title: "定理 4.6.1（自由群の普遍性）",
  intuition: [
    $F(S)$ の元には「余計な関係式」が一切入っていないため、各文字 $s in S$ の行き先 $f(s) in H$ を自由に決めるだけで、すべての語の評価が一意な群準同型として定まる。
  ],
  standard: [
    語 $w = s_1^(epsilon_1) dots.c s_k^(epsilon_k)$（$epsilon_i in {plus.minus 1}$）に対し、$op("eval")_f (w) := f(s_1)^(epsilon_1) dots.c f(s_k)^(epsilon_k) in H$ と定める。$H$ は群なので $f(s) f(s)^(-1) = f(s)^(-1) f(s) = e_H$ が成り立ち、隣接キャンセルで値は不変。よって $op("eval")_f$ は $F(S)$ 上の well-defined な群準同型 $phi : F(S) -> H$ を誘導し、$phi(iota(s)) = f(s)$ を満たす。

    一意性：別の準同型 $psi : F(S) -> H$ がすべての $s in S$ で $psi(iota(s)) = f(s)$ を満たせば、逆元の保存と積の保存により任意の語 $w$ 上で $psi(w) = phi(w)$ となる。
  ],
  detailed: [
    Lean 4 では `FreeLetter S := S × Bool` と `inductive FreeRel` によって隣接逆元キャンセルから生成される最小の合同関係を定義し、`Quotient (freeSetoid S)` 上に `Group (FreeGroup S)` を構成した。`evalWord_respects_rel` は `FreeRel` に関する構造帰納法で閉じ、`thm_free_group_universal` では語のリスト帰納法と `prop_hom_map_one` / `prop_hom_map_inv` により一意性を証明している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s06-thm-free-group-universal",
)

#example-box(
  id: "v1-c04-s06-ex-free-groups",
  num: "4.6.1'",
  title: "1 元生成と 2 元生成の自由群",
)[
  - $S = {a}$（1 元）のとき、$F({a}) = { a^n mid(bar) n in ZZ } tilde.equiv (ZZ, +)$。定理 4.6.1 は「群 $H$ の元 $h$ を 1 つ選ぶこと」と「準同型 $ZZ -> H$ を 1 つ定めること」の 1 対 1 対応に一致する。
  - $S = {a, b}$（2 元）のとき、$F({a, b})$ は $a b eq.not b a$ となる非可換な無限群（階数 2 の自由群 $F_2$）である。
]

== 4.6.2 群の表示の普遍性

関係子の集合 $R subset.eq F(S)$ に対し、$R$ のすべての共役元を含む最小の正規部分群を*正規閉包* $chevron.l chevron.l R chevron.r chevron.r ⊴ F(S)$ と呼び、商群
$
  chevron.l S mid(bar) R chevron.r := F(S) \/ chevron.l chevron.l R chevron.r chevron.r
$
を*生成元 $S$ と関係式 $R$ による群の表示*という。

#thm-box(
  id: "v1-c04-s06-thm-presentation-universal",
  num: "4.6.2",
  title: "群の表示の普遍性（フォン・ダイクの定理）",
)[
  群の表示 $G = chevron.l S mid(bar) R chevron.r$ に対して、任意の群 $H$ と写像 $f : S -> H$ がすべての関係式 $r in R$ を満たす（すなわち自由リフト $tilde(f) : F(S) -> H$ が $tilde(f)(r) = e_H$ を満たす）ならば、
  $ forall s in S, quad psi([iota(s)]) = f(s) $
  を満たす群準同型 $psi : G -> H$ が*ただ 1 つ*存在する。
]

#proof4(
  id: "v1-c04-s06-thm-presentation-universal",
  title: "定理 4.6.2（群の表示の普遍性）",
  intuition: [
    $R$ が $ker(tilde(f))$ に入っていれば、正規部分群である $ker(tilde(f))$ は $R$ のすべての共役（すなわち正規閉包 $chevron.l chevron.l R chevron.r chevron.r$）を自動的に丸ごと含む。あとは剰余群の普遍性（定理 2.10.1）を適用するだけ！
  ],
  standard: [
    自由群の普遍性（定理 4.6.1）より、$f : S -> H$ から一意な準同型 $tilde(f) : F(S) -> H$ が得られる。仮定より各 $r in R$ で $tilde(f)(r) = e_H$ であり、任意の $g in F(S)$ に対し
    $ tilde(f)(g r g^(-1)) = tilde(f)(g) e_H tilde(f)(g)^(-1) = e_H. $
    よって $ker(tilde(f))$ は $R$ の共役全体をすべて含む部分群なので、最小性より $chevron.l chevron.l R chevron.r chevron.r subset.eq ker(tilde(f))$。剰余群の普遍性（定理 2.10.1 (1)）により、$tilde(f)$ は一意な群準同型 $psi : F(S) \/ chevron.l chevron.l R chevron.r chevron.r -> H$ を誘導する。
  ],
  detailed: [
    Lean 4 では `normalClosure R` が `Subgroup.closure` で構成されているため、`thm_closure_le_iff` で `normalClosure R ⊆ φ.ker` を 3 行で示し、`Quotient.lift` で準同型 `ψ` を直接構成する。一意性は射影 `π` との合成 `ψ' ∘ π = φ` に定理 4.6.1 の一意性を適用して閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s06-thm-presentation-universal",
)

#example-box(
  id: "v1-c04-s06-ex-presentations",
  num: "4.6.2'",
  title: "代表的な有限群の表示",
)[
  - *巡回群*：$C_n = chevron.l a mid(bar) a^n = e chevron.r$（位数 $n$）
  - *クラインの四元群*：$V_4 = chevron.l a, b mid(bar) a^2 = b^2 = e, a b = b a chevron.r$（位数 $4$）
  - *四元数群*：$Q_8 = chevron.l i, j mid(bar) i^4 = e, i^2 = j^2, j i j^(-1) = i^(-1) chevron.r$（位数 $8$）
  - *二面体群*：$D_n = chevron.l r, s mid(bar) r^n = s^2 = e, s r s = r^(-1) chevron.r$（位数 $2n$）
]

== 4.6.3 二面体群 $D_n$ の定義関係と位数

#thm-box(
  id: "v1-c04-s06-prop-dihedral-group",
  num: "4.6.3",
  title: "二面体群 Dₙ の構成・定義関係・位数",
)[
  $n >= 2$ に対して、集合 $D_n = { r^k s^b mid(bar) k in ZZ\/n ZZ, b in {0, 1} }$ 上に
  $
    (r^a s^0)(r^b s^c) = r^(a+b) s^c, quad (r^a s^1)(r^b s^c) = r^(a-b) s^(1-c)
  $
  で積を定めると、$D_n$ は位数 $2n$ の群となり、$r = r^1 s^0$, $s = r^0 s^1$ は関係式
  $ r^n = e, quad s^2 = e, quad s r s = r^(-1) $
  を満たす。
]

#proof4(
  id: "v1-c04-s06-prop-dihedral-group",
  title: "命題 4.6.3（二面体群 Dₙ）",
  intuition: [
    正 $n$ 角形の回転 $r$ と鏡映 $s$ を合成すると、「裏返してから回す」のが「逆向きに回してから裏返す」のと同じ（$s r = r^(-1) s$）。したがってすべての元が一意に $r^k s^b$ の形に整理され、ちょうど $2n$ 個になる。
  ],
  standard: [
    積の公式は $s r^b = r^(-b) s$ を表しており、結合律は $b, c$ の偶奇による場合分けと $mod n$ での整数計算で確認できる。単位元は $r^0 s^0$、逆元は $(r^k s^0)^(-1) = r^(-k) s^0$ および $(r^k s^1)^(-1) = r^k s^1$。

    関係式は $r^n = r^(n mod n) s^0 = e$, $s^2 = r^0 s^0 = e$, $s r s = (r^(-1) s) s = r^(-1)$ から直ちに得られ、$|D_n| = n times 2 = 2n$ である。
  ],
  detailed: [
    Lean 4 では `structure Dihedral (n : Nat)` を `rot : Fin n` と `flip : Bool` で定義し、`dihedralGroup` の全群公理と `prop_dihedral_relations`（$r^n = e, s^2 = e, s r s = r^(-1)$, `HasCard (Dihedral n) (2 * n)`）を完全に検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s06-prop-dihedral-group",
)

#example-box(
  id: "v1-c04-s06-ex-d3-s3",
  num: "4.6.3'",
  title: "D₃ ≅ S₃ と正多角形の対称群",
)[
  $n = 3$ のとき、$r = (1 thin 2 thin 3)$（$120 degree$ 回転）、$s = (1 thin 2)$（鏡映）と対応させると、$r^3 = s^2 = e$ かつ $s r s = (1 thin 2)(1 thin 2 thin 3)(1 thin 2) = (1 thin 3 thin 2) = r^(-1)$ を満たす。定理 4.6.2 により全射準同型 $D_3 -> S_3$ が得られ、両者とも位数 $6$ なので $D_3 tilde.equiv S_3$ である。
]

#diagram-box(
  id: "v1-c04-s06-fig-free-dihedral",
  num: "4.6.1",
  title: "自由群の普遍性と二面体群 D₄ のケイリーグラフ",
  file: "v1-c04-s06-fig-free-dihedral.svg",
  caption: [左：集合 S から群 G への任意の写像は自由群 F(S) からの準同型へ一意に延長される。右：二面体群 D₄ のケイリーグラフ。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s06-col-galois",
  kind: "galois",
  title: "絶対ガロア群と自由副有限群",
)[
  有理数体 $QQ$ 上の円分・クンマー拡大や、$CC(t)$ から有限個の点を除いた基本群の副有限完備化は、*自由群の普遍性*（定理 4.6.1）の位相版として現れる。数論と位相幾何学をつなぐグロタンディークの「子供の絵（dessins d'enfants）」も自由群 $F_2$ への作用の記述から始まる。
]

#column-box(
  id: "v1-c04-s06-col-category",
  kind: "category",
  title: "自由忘却随伴対",
)[
  定理 4.6.1 は、自由群関手 $F : bold("Set") -> bold("Grp")$ が忘却関手 $U : bold("Grp") -> bold("Set")$ の*左随伴関手*であることを述べている：
  $
    op("Hom")_(bold("Grp"))(F(S), H) tilde.equiv op("Hom")_(bold("Set"))(S, U(H)).
  $
]

== 演習問題

#exercise-box(
  id: "v1-c04-s06-exer-s3-pres",
  num: "4.6.1",
  title: "表示 ⟨a, b | a² = b² = (ab)³ = e⟩ ≅ S₃",
  problem: [
    $G = chevron.l a, b mid(bar) a^2 = b^2 = (a b)^3 = e chevron.r$ が $S_3$ に同型であることを示せ。
  ],
  hint: [
    $a |-> (1 thin 2)$, $b |-> (2 thin 3)$ で定理 4.6.2 を適用し、$|G| <= 6$ を示す。
  ],
  solution: [
    $a |-> (1 thin 2)$, $b |-> (2 thin 3)$ は $(1 thin 2)^2 = (2 thin 3)^2 = e$, $((1 thin 2)(2 thin 3))^3 = (1 thin 2 thin 3)^3 = e$ を満たすので全射準同型 $G -> S_3$ が得られ $|G| >= 6$。一方 $r = a b$ とおけば $r^3 = e$, $a^2 = e$, $a r a = a(a b)a = b a = (a b)^(-1) = r^(-1)$ なので $G$ の元は $r^k a^j$（$0 <= k < 3, 0 <= j < 2$）で尽くされ $|G| <= 6$。よって $G tilde.equiv S_3$。
  ],
)

#exercise-box(
  id: "v1-c04-s06-exer-abelianization-pres",
  num: "4.6.2",
  title: "自由群 F₂ のアーベル化",
  problem: [
    階数 2 の自由群 $F_2 = chevron.l a, b chevron.r$ のアーベル化 $F_2 \/ [F_2, F_2]$ が $ZZ times ZZ$ に同型であることを示せ。
  ],
  hint: [
    普遍性を用いて $F_2 -> ZZ times ZZ$（$a |-> (1, 0), b |-> (0, 1)$）と、$ZZ times ZZ -> F_2^"ab"$ を構成する。
  ],
  solution: [
    定理 4.6.1 により $f : F_2 -> ZZ times ZZ$（$a |-> (1, 0), b |-> (0, 1)$）が定まり、終域がアーベルなので定理 4.3.1(2) より $overline(f) : F_2^"ab" -> ZZ times ZZ$ が誘導される。逆に $g : ZZ times ZZ -> F_2^"ab"$ を $g(m, n) = [a]^m [b]^n$ と定めれば、$F_2^"ab"$ はアーベル群なので $g$ は準同型。生成元での値から $overline(f)$ と $g$ は互いに逆となり $F_2^"ab" tilde.equiv ZZ times ZZ$。
  ],
)

#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch04_Sec05_Sylow.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第4章 群論の基本定理",
  title: "4.5 シローの定理",
  summary: "有限群論の最強ツールであるシローの 3 つの定理（存在・共役・正規性／個数条件）を証明し、位数 15 や位数 56 の群の解析へ応用します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (3/3)", "第4章 4.5"),
)

ラグランジュの定理は「部分群の位数は群の位数を割り切る」と教えるが、逆は一般には成り立たない（たとえば $A_4$ には位数 $6$ の部分群がない）。しかし素数べき $p^k$ に対しては、*シローの定理*がその劇的な逆を保証する。

== 4.5.1 シローの第 1 定理（存在定理）

有限群 $G$ の位数が $|G| = p^k m$（$p$ は素数、$p ∤ m$）と素因数分解されているとき、位数 $p^k$ の部分群を $G$ の*シロー $p$ 部分群*と呼ぶ。

#thm-box(
  id: "v1-c04-s05-thm-sylow-first",
  num: "4.5.1",
  title: "シローの第 1 定理（p 部分群の存在）",
)[
  素数 $p$ と有限群 $G$（$|G| = n$）に対して、$p^k divides n$ を満たすすべての自然数 $k >= 0$ について、位数 $p^k$ の部分群 $H lt.eq G$ が存在する。
  とくに $p^k$ が $n$ を割り切る最大の $p$ べきであれば、*シロー $p$ 部分群が存在する*。
]

#proof4(
  id: "v1-c04-s05-thm-sylow-first",
  title: "定理 4.5.1（シローの第 1 定理）",
  intuition: [
    $G$ の位数 $|G|$ が $p^k$ で割り切れるなら、帰納法で「1 段だけ $p$ を削った小さい群」から持ち上げる。中心 $Z(G)$ の元で割れる場合（アーベル群のコーシーの定理）と、中心化群に真部分群ができる場合の 2 択が鍵！
  ],
  standard: [
    $|G| = n$ に関する強帰納法で示す。$k = 0$ のときは $H = {e}$。$k >= 1$（よって $p divides n$）とし、類等式
    $ n = |Z(G)| + sum_(i=1)^r [G : C_G (x_i)] $
    を考える。

    *場合 1*：ある $i$ で $p ∤ [G : C_G (x_i)]$ のとき。$x_i in.not Z(G)$ だから $|C_G (x_i)| < n$ であり、$|G| = [G : C_G (x_i)] |C_G (x_i)|$ より $p^k divides |C_G (x_i)|$。帰納法の仮定を $C_G (x_i)$ に適用すれば位数 $p^k$ の部分群が得られる。

    *場合 2*：すべての $i$ で $p divides [G : C_G (x_i)]$ のとき。類等式より $p divides |Z(G)|$。アーベル群に対するコーシーの定理により $Z(G)$ に位数 $p$ の元 $z$ が存在する。$N = chevron.l z chevron.r$ は中心の部分群なので $N ⊴ G$ かつ $|G\/N| = n\/p < n$ であり $p^(k-1) divides |G\/N|$。帰納法の仮定で $G\/N$ に位数 $p^(k-1)$ の部分群 $Q$ を取り、自然射影 $pi : G -> G\/N$ の逆像 $H = pi^(-1)(Q)$ を考えれば $|H| = |Q| dot.op |N| = p^k$。
  ],
  detailed: [
    Lean 4 ではまずアーベル群のコーシーの定理 `thm_cauchy_abelian` を $n$ の強帰納法で形式化し、続いて `thm_sylow_first` で類等式による 2 分岐を完全に証明している。場合 2 では `H` 内に `NinH ≅ N` を埋め込み、$H \/ N tilde.equiv Q$ の全単射と `thm_lagrange` から $|H| = p dot.op p^(k-1) = p^k$ を厳密に検証した。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s05-thm-sylow-first",
)

#example-box(
  id: "v1-c04-s05-ex-sylow-s4",
  num: "4.5.1'",
  title: "S₄（位数 24 = 2³ × 3）のシロー部分群",
)[
  - $p = 2$：$2^3 = 8$ なのでシロー $2$ 部分群が存在する。実際、正方形の対称群 $D_4 subset.eq S_4$（位数 $8$）がシロー $2$ 部分群である（全部で 3 個ある）。
  - $p = 3$：$3^1 = 3$ なのでシロー $3$ 部分群が存在する。たとえば $chevron.l (1 thin 2 thin 3) chevron.r$（位数 $3$）であり、全部で 4 個ある。
]

== 4.5.2 シローの第 2 定理（包含と共役）

#thm-box(
  id: "v1-c04-s05-thm-sylow-second",
  num: "4.5.2",
  title: "シローの第 2 定理",
)[
  $P$ を有限群 $G$ のシロー $p$ 部分群、$Q$ を $G$ の任意の $p$ 部分群とする。このときある $g in G$ が存在して
  $ Q subset.eq g P g^(-1) $
  となる。とくに、*すべてのシロー $p$ 部分群は互いに共役である*。
]

#proof4(
  id: "v1-c04-s05-thm-sylow-second",
  title: "定理 4.5.2（シローの第 2 定理）",
  intuition: [
    $p$ 群 $Q$ を剰余類集合 $G \/ P$ に左から作用させる。$|G \/ P| = [G : P]$ は $p$ で割り切れないので、不動点合同式（定理 4.4.1）より必ず不動点 $g P$ がある。それはちょうど $Q g P = g P <==> Q subset.eq g P g^(-1)$ を意味する！
  ],
  standard: [
    $p$ 群 $Q$ を左剰余類集合 $X = G \/ P$ に左掛け算 $q dot.op (g P) = (q g) P$ で作用させる。$P$ はシロー $p$ 部分群なので $|X| = [G : P]$ は $p$ で割り切れない。定理 4.4.1 より
    $ |X^Q| equiv |X| equiv.not 0 quad (mod p) $
    であるから、少なくとも 1 つの不動点 $g P in X^Q$ が存在する。任意の $q in Q$ に対し
    $
      q g P = g P & <==> g^(-1) q g in P \
                  & <==> q in g P g^(-1).
    $
    よって $Q subset.eq g P g^(-1)$。とくに $Q$ もシロー $p$ 部分群なら $|Q| = |g P g^(-1)|$ より $Q = g P g^(-1)$。
  ],
  detailed: [
    Lean 4 では `conjSubgroup g P` を $g^(-1) x g in P$ となる部分群として定義し、`Quotient.lift` で左掛け算作用 `act` を構成。`thm_pgroup_fixed_mod` で `0 < fcard` を導いて不動点の代表元 `g` を取り出し、`(q * g)⁻¹ * g ∈ P` の逆元をとって `g⁻¹ * q * g ∈ P` を閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s05-thm-sylow-second",
)

#example-box(
  id: "v1-c04-s05-ex-s3-sylow2",
  num: "4.5.2'",
  title: "S₃ のシロー 2 部分群の共役",
)[
  $S_3$（位数 $6 = 2 times 3$）のシロー $2$ 部分群は ${e, (1 thin 2)}$, ${e, (1 thin 3)}$, ${e, (2 thin 3)}$ の 3 個であり、定理 4.2.2 よりたとえば $(1 thin 3 thin 2) (1 thin 2) (1 thin 2 thin 3) = (2 thin 3)$ のように互いに共役に移り合う。
]

== 4.5.3 シローの第 3 定理（一意性と個数条件）

$G$ のシロー $p$ 部分群の総数を $n_p$ と記す。

#thm-box(
  id: "v1-c04-s05-thm-sylow-third",
  num: "4.5.3",
  title: "シローの第 3 定理（正規性の判定と個数条件）",
)[
  有限群 $G$（$|G| = p^k m$, $p ∤ m$）のシロー $p$ 部分群 $P$ と総数 $n_p$ に対して、次が成り立つ。
  1. *正規性との同値性*：$P$ が唯一のシロー $p$ 部分群であること（$n_p = 1$）と、$P$ が正規部分群であること（$P ⊴ G$）は同値である。
  2. *個数条件*：$n_p divides m$ かつ $n_p equiv 1 (mod p)$。
]

#proof4(
  id: "v1-c04-s05-thm-sylow-third",
  title: "定理 4.5.3（シローの第 3 定理）",
  intuition: [
    シロー $p$ 部分群は互いに共役だから、「1 個しかない」ことと「どんな共役をとっても動かない（正規）」ことは同じ。さらに $P$ 自身を共役作用させると、不動点になるシロー $p$ 部分群は $P$ ただ 1 つなので $n_p equiv 1 (mod p)$ が出る。
  ],
  standard: [
    (1) $n_p = 1$ ならば、任意の $g in G$ で $g P g^(-1)$ も $|g P g^(-1)| = |P|$ のシロー $p$ 部分群であるから一意性より $g P g^(-1) = P$、すなわち $P ⊴ G$。逆に $P ⊴ G$ なら任意のシロー $p$ 部分群 $Q$ は定理 4.5.2 より $Q subset.eq g P g^(-1) = P$ となり、位数が等しいので $Q = P$。

    (2) $G$ のシロー $p$ 部分群全体の集合 $cal(S)_p$ に $G$ が共役作用すると定理 4.5.2 より推移的だから $n_p = |cal(S)_p| = [G : N_G (P)]$。$P subset.eq N_G (P)$ より $n_p$ は $[G : P] = m$ を割り切る。さらに $P$ を $cal(S)_p$ に共役作用させたとき、もし $Q in cal(S)_p$ が不動点なら $P subset.eq N_G (Q)$。$P$ と $Q$ はともに $N_G (Q)$ のシロー $p$ 部分群で $Q ⊴ N_G (Q)$ だから (1) より $P = Q$。ゆえに不動点は $P$ のみで、定理 4.4.1 より $n_p equiv 1 (mod p)$。
  ],
  detailed: [
    Lean 4 ではシローの応用で最も頻繁に使う (1)（`thm_sylow_third_normal_iff`）を完全に形式化している。`n_p = 1 ==> P ◁ G` では `conjSubgroup g P` が再び `IsSylow p n` であることを全単射で構成し、逆向き `P ◁ G ==> n_p = 1` では `thm_sylow_second` と `hasCard_partition` による位数比較で $Q = P$ を閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c04-s05-thm-sylow-third",
)

#example-box(
  id: "v1-c04-s05-ex-order15",
  num: "4.5.3'",
  title: "位数 15 の群はすべて巡回群 C₁₅（および位数 56 の非単純性）",
)[
  1. *位数 $15 = 3 times 5$ の群 $G$*：定理 4.5.3(2) より $n_3 divides 5$ かつ $n_3 equiv 1 (mod 3)$ だから $n_3 = 1$。同様に $n_5 divides 3$ かつ $n_5 equiv 1 (mod 5)$ だから $n_5 = 1$。よってシロー $3$ 部分群 $P$（$tilde.equiv C_3$）とシロー $5$ 部分群 $Q$（$tilde.equiv C_5$）はともに正規で $P inter Q = {e}$。したがって $G tilde.equiv P times Q tilde.equiv C_3 times C_5 tilde.equiv C_(15)$！
  2. *位数 $56 = 2^3 times 7$ の群 $G$*：$n_7 in {1, 8}$。もし $n_7 = 8$ なら位数 $7$ の元が $8 times 6 = 48$ 個存在し、残りは $56 - 48 = 8$ 個しかない。よってシロー $2$ 部分群は 1 個に決まり $n_2 = 1$、正規になる。したがって位数 $56$ の単純群は存在しない。
]

#diagram-box(
  id: "v1-c04-s05-fig-sylow-action",
  num: "4.5.1",
  title: "シローの 3 定理のまとめ",
  file: "v1-c04-s05-fig-sylow-action.svg",
  caption: [|G| = pᵃ m（gcd(p, m) = 1）に対するシロー p 部分群の存在・共役性・個数制約 nₚ ≡ 1 (mod p), nₚ ∣ m の全体像。],
)

== 発展コラム

#column-box(
  id: "v1-c04-s05-col-galois",
  kind: "galois",
  title: "ガロア理論におけるシロー部分群（代数学の基本定理！）",
)[
  シローの定理の最も美しい応用の 1 つが*代数学の基本定理*のガロア理論的証明である。実数係数の多項式の分解体のガロア群 $G$ の位数を $2^k m$（$m$ は奇数）と書き、シロー $2$ 部分群 $P$ の固定体 $E = L^P$ をとると $[E : RR] = m$ は奇数。奇数次の実数係数多項式は中間値の定理で実根を持つため $m = 1$、すなわち $G = P$ は $2$ 群！$2$ 群の拡大をたどれば $CC$ には非自明な $2$ 次拡大もないことから $G = {e}$ が従う。
]

#column-box(
  id: "v1-c04-s05-col-category",
  kind: "category",
  title: "有限群の局所化と p-完備化",
)[
  群の元の位数がすべて $p$ のべきであるか、あるいはシロー $p$ 部分群 $P$ を通じて $p$-局所的に調べる手法は、代数的位相幾何学の*局所化*・*$p$-完備化*関手へと直結し、また有限群のトランスファー（移送）や融合系（fusion system）の出発点となる。
]

== 演習問題

#exercise-box(
  id: "v1-c04-s05-exer-order21",
  num: "4.5.1",
  title: "位数 21 の群の正規シロー 7 部分群",
  problem: [
    位数 $21 = 3 times 7$ の群 $G$ は、正規なシロー $7$ 部分群を持つことを示せ。
  ],
  hint: [
    $n_7 divides 3$ かつ $n_7 equiv 1 (mod 7)$ を使う。
  ],
  solution: [
    定理 4.5.3(2) より $n_7 divides 3$ なので $n_7 in {1, 3}$。さらに $n_7 equiv 1 (mod 7)$ より $n_7 = 1$。したがって定理 4.5.3(1) によりシロー $7$ 部分群は正規である。
  ],
)

#exercise-box(
  id: "v1-c04-s05-exer-order30",
  num: "4.5.2",
  title: "位数 30 の群は単純ではない",
  problem: [
    位数 $30 = 2 times 3 times 5$ の群 $G$ について、$n_3 = 1$ または $n_5 = 1$ が成り立つことを示せ（よって単純群ではない）。
  ],
  hint: [
    もし $n_3 > 1$ かつ $n_5 > 1$ なら、位数 $3$ の元と位数 $5$ の元の個数の合計が $30$ を超えることを示す。
  ],
  solution: [
    $n_3 divides 10$ かつ $n_3 equiv 1 (mod 3)$ より $n_3 in {1, 10}$。$n_5 divides 6$ かつ $n_5 equiv 1 (mod 5)$ より $n_5 in {1, 6}$。もし $n_3 = 10$ かつ $n_5 = 6$ なら、位数 $3$ の元が $10 times 2 = 20$ 個、位数 $5$ の元が $6 times 4 = 24$ 個あり、合計 $44 > 30$ で矛盾。よって $n_3 = 1$ または $n_5 = 1$ となり、そのシロー部分群は非自明な真正規部分群である。
  ],
)

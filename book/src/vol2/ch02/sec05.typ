#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch02_Sec05_PIDModule.lean"

#section-header(
  kicker: "第2巻 第2章 環上の加群",
  title: "2.5 PID 上の有限生成加群の構造定理",
  summary: "第1巻の「有限アーベル群の基本定理」と線形代数の「ジョルダン標準形」をただ 1 つの定理に統合するのが、PID 上の有限生成加群の構造定理です。捩れ部分加群の分離と主成分分解を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "捩れ部分加群",
    "主成分分解",
  ),
)

== 2.5.1 捩れ部分加群と商の捩れなし性

#def-box(
  id: "v2-c02-s05-def-torsion",
  num: "2.5.1",
  title: "捩れ部分加群と捩れなし加群",
)[
  整域 $R$ 上の加群 $M$ に対し、
  $
    M_("tor") := {m in M mid(bar) exists r in R without {0}, quad r dot.op m = 0}
  $
  を $M$ の*捩れ部分加群*（torsion submodule）という。$M_("tor") = {0}$ のとき、$M$ は*捩れなし*（torsion-free）であるという。
]

#prop-box(
  id: "v2-c02-s05-prop-torsion-submodule",
  num: "2.5.2",
  title: "商加群 M / M_tor は捩れなし",
)[
  整域 $R$ 上の任意の加群 $M$ について、$M_("tor")$ は $M$ の部分加群であり、商加群 $M \/ M_("tor")$ は捩れなしである。
]

#proof4(
  id: "v2-c02-s05-prop-torsion-submodule",
  title: "命題 2.5.2（商の捩れなし性）",
  intuition: [
    「非零元を掛けて $0$ になる元」をすべて潰したのだから、もう $2$ 段階目で非零元を掛けて $0$ になる元は残っていない（積 $s r$ も非零だから）。
  ],
  standard: [
    *部分加群性*：$r m = 0, s n = 0$（$r, s eq.not 0$）なら整域性より $r s eq.not 0$ であり $(r s)(m + n) = s(r m) + r(s n) = 0$。

    *捩れなし性*：$r eq.not 0$ で $r (m + M_("tor")) = 0$ ならば $r m in M_("tor")$。よってある $s eq.not 0$ で $s (r m) = (s r) m = 0$。整域性より $s r eq.not 0$ なので $m in M_("tor")$、すなわち $m + M_("tor") = 0$。
  ],
  detailed: [
    Lean 4 証明では `torsionSubmod R M` の部分加群性と `prop_quot_torsion_free` の両方を整域公理 `IntegralDomain.mul_eq_zero` から厳密に導いている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s05-prop-torsion-submodule",
)

#example-box(
  id: "v2-c02-s05-ex-torsion",
  num: "2.5.2'",
  title: "捩れ部分加群の例",
)[
  - $M = ZZ times ZZ\/6 ZZ$（$ZZ$-加群）：$M_("tor") = {0} times ZZ\/6 ZZ$ であり、商 $M\/M_("tor") tilde.equiv ZZ$ は自由（捩れなし）。
  - $R = K[x]$、$M = K[x]\/(x^2) times K[x]$：$M_("tor") = K[x]\/(x^2) times {0}$。
]

== 2.5.2 主成分分解と構造定理

#thm-box(
  id: "v2-c02-s05-thm-torsion-primary",
  num: "2.5.3",
  title: "互いに素な元による主成分分解",
)[
  可換環 $R$ 上の加群 $M$ と 2 元 $a, b in R$ がベズー関係式 $u a + v b = 1$（$u, v in R$）を満たすならば、$M[x] := {m in M mid(bar) x dot.op m = 0}$ について自然な $R$-加群同型
  $ M[a] times M[b] tilde.equiv M[a b], quad (x, y) |-> x + y $
  が成り立つ（逆写像は $m |-> ((v b) dot.op m, (u a) dot.op m)$）。
]

#proof4(
  id: "v2-c02-s05-thm-torsion-primary",
  title: "定理 2.5.3（主成分分解）",
  intuition: [
    $u a + v b = 1$ だから、$M[a b]$ の元 $m$ を $m = (v b) m + (u a) m$ と割ると、第 1 項は $a$ で、第 2 項は $b$ で消える！　これは第1巻 4.8 節の有限アーベル群の主成分分解と全く同じ公式である。
  ],
  standard: [
    $phi(x, y) := x + y$, $psi(m) := ((v b) m, (u a) m)$ と定める。$m in M[a b]$ なら $a((v b) m) = v (a b m) = 0$、$b((u a) m) = u (a b m) = 0$ より $psi$ は well-defined。
    - $phi(psi(m)) = (v b + u a) m = 1 dot m = m$。
    - $(x, y) in M[a] times M[b]$ なら $(v b)(x + y) = (v b) x + 0 = (u a + v b) x = x$、同様に $(u a)(x + y) = y$。
  ],
  detailed: [
    Lean 4 では `AnnMod R M a` の加群インスタンスを定義した上で、`φ` と `ψ` の双方が `LinearMap` であり互いに逆写像になることを完全検証している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c02-s05-thm-torsion-primary",
)

#example-box(
  id: "v2-c02-s05-ex-pid-structure",
  num: "2.5.3'",
  title: "PID 上の有限生成加群の構造定理の 2 大応用",
)[
  PID 上の有限生成加群は一般に $M tilde.equiv R^r ⊕ ⨁_(i=1)^k R\/(p_i^(e_i))$（$p_i$ は素元、一意）と分解される。
  - *$R = ZZ$*：*有限生成アーベル群の基本定理*（第1巻 4.8 節）。例：$ZZ\/60 ZZ tilde.equiv ZZ\/4 ZZ times ZZ\/3 ZZ times ZZ\/5 ZZ$。
  - *$R = K[x]$*：線形変換 $T : V -> V$ を持つ有限次元ベクトル空間に適用すると、$K[x]\/((x - lambda)^e)$ がサイズ $e$ の*ジョルダンブロック*になり、*ジョルダン標準形*が直ちに得られる。
]

#diagram-box(
  id: "v2-c02-s05-fig-pid-mod",
  num: "2.5.1",
  title: "PID 上の有限生成加群の構造分解",
  file: "v2-c02-s05-fig-pid-mod.svg",
  caption: [PID 上の有限生成加群は「自由部分 $R^r$」と「素冪捩れ部分」に分解され、$R=ZZ$ でアーベル群、$R=K[x]$ でジョルダン標準形になる。],
)

== 発展コラム

#column-box(
  id: "v2-c02-s05-col-galois",
  kind: "galois",
  title: "有限体の乗法群の巡回性",
)[
  第3章 3.5 節で有限体 $FF_q$ の乗法群 $FF_q^times$ が巡回群であることを証明する際、第1巻 4.8 節の指数定理（有限アーベル群の最大位数が全体を割る）が決め手になる。また、ガロア拡大 $L\/K$ の正規底定理（第4章 4.5 節）も $K[op("Gal")(L\/K)]$-加群の構造として読める。
]

#column-box(
  id: "v2-c02-s05-col-category",
  kind: "category",
  title: "完全系列と局所化（第3巻へ）",
)[
  局所化関手 $S^(-1)(-)$ は完全列を完全列へ写す*完全関手*である（$S^(-1) R$ は $R$ 上*平坦*）。第3巻では、平坦性と下降定理・正則局所環・デデキント環上の射影加群分解へと進む。
]

== 演習問題

#exercise-box(
  id: "v2-c02-s05-exer-z60",
  num: "2.5.1",
  title: "ℤ/60ℤ の主成分分解",
  problem: [
    定理 2.5.3 のベズー係数を用いて $ZZ\/60 ZZ tilde.equiv ZZ\/4 ZZ times ZZ\/3 ZZ times ZZ\/5 ZZ$ の逆写像を明示的に書け。
  ],
  hint: [
    まず $60 = 4 dot 15$ で $1 = 4 dot 4 + (-1) dot 15$ を使う。
  ],
  solution: [
    $[n]_(60) |-> ([n]_4, [n]_3, [n]_5)$ であり、逆写像は $1 = 16 + (-15)$、$1 = 6 + (-5)$ の組み合わせから $([a]_4, [b]_3, [c]_5) |-> [45 a + 40 b + 36 c]_(60)$（確認：$45 equiv 1 (mod 4), 40 equiv 1 (mod 3), 36 equiv 1 (mod 5)$ かつ他の法で $0$）。
  ],
)

#exercise-box(
  id: "v2-c02-s05-exer-jordan",
  num: "2.5.2",
  title: "K[x]/(x-λ)ᵉ とジョルダンブロック",
  problem: [
    $M = K[x]\/((x - lambda)^3)$ 上に「$x$ を掛ける」線形変換 $T$ を考えるとき、基底 $(1, x - lambda, (x - lambda)^2)$ に関する $T$ の表現行列を求めよ。
  ],
  hint: [
    $x = lambda + (x - lambda)$ を使って各基底元の像を計算する。
  ],
  solution: [
    $T(1) = lambda dot 1 + (x - lambda)$, $T(x - lambda) = lambda(x - lambda) + (x - lambda)^2$, $T((x - lambda)^2) = lambda(x - lambda)^2$。よって表現行列は $mat(lambda, 0, 0; 1, lambda, 0; 0, 1, lambda)$（3×3 ジョルダンブロック）。
  ],
)

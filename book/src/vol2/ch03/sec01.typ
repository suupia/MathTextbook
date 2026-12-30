#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch03_Sec01_FieldExt.lean"

#section-header(
  kicker: "第2巻 第3章 体論の基本",
  title: "3.1 体の拡大と拡大次数・塔の公式",
  summary: "環論と加群論の力を合わせて「体の拡大 L/K」を立ち上げます。体準同型の単射性、拡大次数の塔の公式 [M : K] = [M : L][L : K]、そして既約多項式 f から体 K[x]/(f) を構成する単拡大定理を形式証明します。",
  badges: (
    "Lean 4 Verified",
    "拡大次数・塔の公式",
    "単拡大 K[x]/(f)",
  ),
)

== 3.1.1 体準同型の単射性と拡大次数

#def-box(
  id: "v2-c03-s01-def-field-ext",
  num: "3.1.1",
  title: "体の拡大と拡大次数",
)[
  体 $K$ から体 $L$ への環準同型 $K arrow.r.hook L$ を（または $K subset.eq L$ を）*体の拡大*といい、$L\/K$ と書く。$L$ を $K$-ベクトル空間とみなしたときの次元 $dim_K L$ を*拡大次数*といい、$[L : K]$ で表す。$[L : K] < infinity$ のとき*有限拡大*という。
]

#prop-box(
  id: "v2-c03-s01-prop-fieldhom-inj",
  num: "3.1.2",
  title: "体準同型は常に単射",
)[
  体 $K$ から非零環 $L$（とくに体 $L$）への任意の環準同型 $f : K -> L$ は必ず*単射*である。
]

#proof4(
  id: "v2-c03-s01-prop-fieldhom-inj",
  title: "命題 3.1.2（体準同型の単射性）",
  intuition: [
    体には $0$ 以外に逆元を持たない元が存在しない。もし非零元 $a$ が $0$ に潰れたら、$1 = a a^(-1)$ まで $0$ に潰れて $1_L = 0_L$ となってしまう。
  ],
  standard: [
    $a in ker(f)$ かつ $a eq.not 0$ と仮定すると、$a^(-1) in K$ が存在し $1_L = f(1_K) = f(a a^(-1)) = f(a) f(a^(-1)) = 0 dot f(a^(-1)) = 0_L$ となって $L$ が非零環であることに矛盾。ゆえに $ker(f) = {0}$ であり、定理 1.1.4 より $f$ は単射。
  ],
  detailed: [
    Lean 4 証明では `thm_ringhom_inj_iff_ker_trivial`（1.1 節）と `Field.mul_inv` を組み合わせて 8 行で閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s01-prop-fieldhom-inj",
)

#example-box(
  id: "v2-c03-s01-ex-field-ext",
  num: "3.1.2'",
  title: "代表的な体拡大と拡大次数",
)[
  - $[CC : RR] = 2$（基底 ${1, i}$）。
  - $[QQ(sqrt(2)) : QQ] = 2$（基底 ${1, sqrt(2)}$）。
  - $[QQ(root(3, 2)) : QQ] = 3$（基底 ${1, root(3, 2), root(3, 4)}$）。
  - $[RR : QQ] = infinity$（非可算次元）。
]

== 3.1.2 塔の公式と単拡大の構成

#thm-box(
  id: "v2-c03-s01-thm-tower-law",
  num: "3.1.3",
  title: "拡大次数の塔の公式",
)[
  体の拡大の塔 $K subset.eq L subset.eq M$ について、$L\/K$ と $M\/L$ が有限拡大ならば $M\/K$ も有限拡大であり、
  $ [M : K] = [M : L] [L : K] $
  が成り立つ。
]

#proof4(
  id: "v2-c03-s01-thm-tower-law",
  title: "定理 3.1.3（塔の公式）",
  intuition: [
    $L\/K$ の基底 ${e_1, dots, e_m}$ と $M\/L$ の基底 ${f_1, dots, f_n}$ を掛け合わせた $n m$ 個の元 ${f_i e_j}$ がそのまま $M\/K$ の基底になる（添字集合は `Fin n × Fin m ≃ Fin (n * m)`）。
  ],
  standard: [
    任意の $x in M$ は $x = sum_(i=1)^n a_i f_i$（$a_i in L$）と一意に書け、さらに各 $a_i$ は $a_i = sum_(j=1)^m c_(i j) e_j$（$c_(i j) in K$）と一意に書ける。よって $x = sum_(i, j) c_(i j) (f_i e_j)$ と一意に表され、${f_i e_j}$ は $M\/K$ の基底となる。個数を数えて $[M : K] = n m = [M : L][L : K]$。
  ],
  detailed: [
    Lean 4 証明では積基底の添字全単射 `thm_tower_law_index_equiv : Fin n × Fin m ≃ Fin (n * m)` と整除帰結 `thm_tower_law_degree` を完全に形式検証している（第1巻 2.6 節のラグランジュの定理と同じ全単射の仕組み）。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s01-thm-tower-law",
)

#example-box(
  id: "v2-c03-s01-ex-tower-law",
  num: "3.1.3'",
  title: "塔の公式による拡大次数の決定",
)[
  $QQ subset.eq QQ(sqrt(2)) subset.eq QQ(sqrt(2), sqrt(3))$ を考える。$sqrt(3) in.not QQ(sqrt(2))$ より $[QQ(sqrt(2), sqrt(3)) : QQ(sqrt(2))] = 2$。よって塔の公式から
  $ [QQ(sqrt(2), sqrt(3)) : QQ] = 2 times 2 = 4. $
  これは第4章 4.4 節で作図不能性（$3$ は $2$ 冪でない）を示す最強の武器である！
]

#prop-box(
  id: "v2-c03-s01-prop-alg-simple-field",
  num: "3.1.4",
  title: "PID において既約元で割った商環は体",
)[
  PID $R$ の既約元（= 素元）$p$ について、商環 $R\/(p)$ は体である。とくに $K$ を体、$f(x) in K[x]$ を既約多項式とすると、$K[x]\/(f(x))$ は $K$ を含む拡大体である。
]

#proof4(
  id: "v2-c03-s01-prop-alg-simple-field",
  title: "命題 3.1.4（K[x]/(f) は体）",
  intuition: [
    $p$ が素元なら $(p)$ は非零素イデアル。PID では非零素イデアルは必ず極大（定理 1.6.3）なので、商環 $R\/(p)$ は体（定理 1.4.3）になる！
  ],
  standard: [
    $p$ が素元なので $(p)$ は非零素イデアル。PID の性質（定理 1.6.3）から $(p)$ は極大イデアルであり、定理 1.4.3 より $R\/(p)$ は体である。$R = K[x]$ はユークリッド整域ゆえ PID であるから、既約多項式 $f$ に対し $K[x]\/(f)$ は体となり、$[K[x]\/(f) : K] = deg(f)$。
  ],
  detailed: [
    Lean 4 では `prop_principal_prime_ideal`、`thm_pid_nonzero_prime_is_max`（1.6 節）、`thm_max_iff_quot_field`（1.4 節）を連結して完全に閉じている。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s01-prop-alg-simple-field",
)

#example-box(
  id: "v2-c03-s01-ex-simple-field",
  num: "3.1.4'",
  title: "既約多項式から体を作る",
)[
  - $FF_2 [x]\/(x^2 + x + 1) tilde.equiv FF_4$（$x^2 + x + 1$ は $FF_2$ に根を持たないので既約、位数 $2^2 = 4$ の体）。
  - $QQ[x]\/(x^3 - 2) tilde.equiv QQ(root(3, 2))$（アイゼンシュタイン判定法で既約、$QQ$ 上 3 次拡大）。
]

#diagram-box(
  id: "v2-c03-s01-fig-tower-law",
  num: "3.1.1",
  title: "体の拡大の塔と拡大次数の乗法性",
  file: "v2-c03-s01-fig-tower-law.svg",
  caption: [$K subset.eq L subset.eq M$ の塔に沿って拡大次数が掛け算で積み上がる（例：$QQ subset.eq QQ(sqrt(2)) subset.eq QQ(sqrt(2), sqrt(3))$）。],
)

== 発展コラム

#column-box(
  id: "v2-c03-s01-col-galois",
  kind: "galois",
  title: "塔の公式とガロア群のラグランジュ定理",
)[
  有限次ガロア拡大 $L\/K$ では $|op("Gal")(L\/K)| = [L : K]$ が成り立つ。中間体 $M$ に対する塔の公式 $[L : K] = [L : M][M : K]$ は、ガロア対応の向こう側でまさに第1巻 2.6 節のラグランジュの定理 $|G| = |H| [G : H]$ に対応する！
]

#column-box(
  id: "v2-c03-s01-col-category",
  kind: "category",
  title: "超越基底と超越次数（第3巻へ）",
)[
  有限次・代数的な拡大を越えて、$QQ(pi, e)$ のような*超越拡大*を扱うには「超越基底」と「超越次数」が必要になる（第3巻 1.1 節）。
]

== 演習問題

#exercise-box(
  id: "v2-c03-s01-exer-f8",
  num: "3.1.1",
  title: "𝔽₈ の構成",
  problem: [
    $f(x) = x^3 + x + 1$ が $FF_2 [x]$ 上既約であることを確かめ、$FF_2 [x]\/(f)$ の元の個数が $8$ であることを示せ。
  ],
  hint: [
    3 次多項式が可約なら 1 次因子（つまり $FF_2$ 内の根）を持つ。$f(0), f(1)$ を代入する。
  ],
  solution: [
    $f(0) = 1 eq.not 0$, $f(1) = 1 + 1 + 1 = 1 eq.not 0$ より根がなく既約。基底は ${1, overline(x), overline(x)^2}$ だから $|FF_2 [x]\/(f)| = 2^3 = 8$。
  ],
)

#exercise-box(
  id: "v2-c03-s01-exer-deg-coprime",
  num: "3.1.2",
  title: "拡大次数が互いに素な 2 つの中間体",
  problem: [
    $M\/K$ の中間体 $L_1, L_2$ が $gcd([L_1 : K], [L_2 : K]) = 1$ を満たすならば、$L_1 inter L_2 = K$ であることを示せ。
  ],
  hint: [
    $d := [L_1 inter L_2 : K]$ に塔の公式を 2 回適用する。
  ],
  solution: [
    $K subset.eq L_1 inter L_2 subset.eq L_1$ より $d divides [L_1 : K]$、同様に $d divides [L_2 : K]$。互いに素より $d = 1$ ゆえ $L_1 inter L_2 = K$。
  ],
)

#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol2/Ch03_Sec04_NormalExt.lean"

#section-header(
  kicker: "第2巻 第3章 体論の基本",
  title: "3.4 正規拡大",
  summary: "「すべての共役根が体の中に揃っている」という対称性の条件が正規拡大です。K-埋め込みが根の集合を保つ性質と、正規性が中間体 M 上の拡大 L/M へそのまま遺伝することを形式証明します。",
  badges: (
    "Lean 4 Verified",
    "正規拡大",
    "分解体と自己同型",
  ),
)

== 3.4.1 K-埋め込みと根の置換

#def-box(
  id: "v2-c03-s04-def-normal",
  num: "3.4.1",
  title: "正規拡大",
)[
  代数拡大 $L\/K$ が次の同値な条件を満たすとき、$L\/K$ を*正規拡大*（normal extension）という。
  1. $K[x]$ 内の既約多項式が $L$ に 1 つでも根を持てば、$L[x]$ で 1 次式の積に完全分解する。
  2. （有限拡大の場合）$L$ はある多項式 $f(x) in K[x]$ の最小分解体である。
  3. 任意の $K$-埋め込み $sigma : L arrow.r.hook overline(K)$ が $sigma(L) = L$ を満たす。
]

#thm-box(
  id: "v2-c03-s04-thm-normal-aut-invariance",
  num: "3.4.2",
  title: "K-準同型は K 係数の多項式の根を根へ写す",
)[
  $K$-準同型 $sigma : L -> L'$ と多項式 $f(x) in K[x]$ について、任意の $alpha in L$ に対し
  $ sigma(f(alpha)) = f(sigma(alpha)). $
  とくに $f(alpha) = 0$ ならば $f(sigma(alpha)) = 0$ であり、分解体上の $K$-埋め込みは根の集合を自分自身へ置換する。
]

#proof4(
  id: "v2-c03-s04-thm-normal-aut-invariance",
  title: "定理 3.4.2（K-準同型による根の保存）",
  intuition: [
    $sigma$ は $K$ の係数も加法も乗法もすべて固定するから、多項式計算と $sigma$ の順番をまるごと交換できる。$0$ は $0$ に行くので、根は必ず同じ多項式の別の根（共役根）へ移る！
  ],
  standard: [
    $f(x) = sum c_k x^k$（$c_k in K$）について、$sigma(c_k) = c_k$ と環準同型性から
    $
      sigma(sum c_k alpha^k) = sum sigma(c_k) sigma(alpha)^k = sum c_k sigma(alpha)^k = f(sigma(alpha)).
    $
    $f(alpha) = 0$ なら $f(sigma(alpha)) = sigma(0) = 0$。分解体は根全体で生成されるから、$sigma$ は根の集合を置換し分解体を不変に保つ。
  ],
  detailed: [
    Lean 4 証明では `thm_hom_maps_root` をホーナー法リスト帰納法で 4 行で証明し、系 `thm_hom_preserves_roots` を即座に導出している。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s04-thm-normal-aut-invariance",
)

#example-box(
  id: "v2-c03-s04-ex-normal",
  num: "3.4.2'",
  title: "正規拡大と非正規拡大の対比",
)[
  - *正規拡大*：すべての 2 次拡大（例：$QQ(sqrt(2))\/QQ$）、$x^3 - 2$ の分解体 $QQ(root(3, 2), omega)\/QQ$、円分体 $QQ(zeta_n)\/QQ$。
  - *非正規拡大*：$QQ(root(3, 2))\/QQ$。$x^3 - 2$ は $root(3, 2)$ を根に持つが、他の根 $omega root(3, 2)$（虚数）が実数体 $RR$ に含まれない $QQ(root(3, 2))$ の外にはみ出ている！
]

== 3.4.2 正規拡大の塔での振る舞い

#prop-box(
  id: "v2-c03-s04-prop-normal-tower",
  num: "3.4.3",
  title: "正規性の上側拡大への遺伝（L/K 正規 ⇒ L/M 正規）",
)[
  体の塔 $K subset.eq M subset.eq L$ において、$L\/K$ が正規拡大ならば、上側の拡大 $L\/M$ も正規拡大である。
  （注意：下側 $M\/K$ は一般には正規とは限らない！）
]

#proof4(
  id: "v2-c03-s04-prop-normal-tower",
  title: "命題 3.4.3（正規性の遺伝）",
  intuition: [
    $M$ 上で恒等である埋め込み $sigma : L arrow.r.hook overline(K)$ は、特に $K subset.eq M$ 上でも恒等である。だから $L\/K$ の正規性から即座に $sigma(L) subset.eq L$ が言える。
  ],
  standard: [
    $sigma : L arrow.r.hook overline(K)$ を任意の $M$-埋め込みとする。$K subset.eq M$ より $sigma$ は $K$-埋め込みでもある。$L\/K$ が正規だから $sigma(L) subset.eq L$ が成り立ち、よって $L\/M$ も正規拡大である。
  ],
  detailed: [
    Lean 4 では `prop_normal_tower_clean` によって「$M$-埋め込みは特に $K$-埋め込み」を 1 行で形式化している。なお、下側 $M\/K$ が正規でない典型例が $QQ subset.eq QQ(root(3, 2)) subset.eq QQ(root(3, 2), omega)$ であり、ガロア理論ではこれが「部分群 $H = {e, tau} <= S_3$ が*正規部分群でない*」ことに正確に対応する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v2-c03-s04-prop-normal-tower",
)

#example-box(
  id: "v2-c03-s04-ex-normal-nonnormal-sub",
  num: "3.4.3'",
  title: "非正規な中間体の典型例",
)[
  $QQ subset.eq QQ(root(3, 2)) subset.eq QQ(root(3, 2), omega)$ において、全体 $L\/QQ$ と上側 $L\/QQ(root(3, 2))$（2 次拡大）はともに正規だが、下側 $QQ(root(3, 2))\/QQ$ は非正規。ガロア群 $S_3$ における部分群 $H = {e, (1 2)}$ が非正規であることと完全一致する！
]

#diagram-box(
  id: "v2-c03-s04-fig-normal-ext",
  num: "3.4.1",
  title: "正規拡大と非正規拡大の幾何学的イメージ",
  file: "v2-c03-s04-fig-normal-ext.svg",
  caption: [左：正規拡大ではすべての共役根が体 $L$ 内に閉じている。右：$QQ(root(3, 2))$ では複素共役根が体の外へはみ出す。],
)

== 発展コラム

#column-box(
  id: "v2-c03-s04-col-galois",
  kind: "galois",
  title: "ガロア拡大 ＝ 正規 ＋ 分離",
)[
  第4章の主役「ガロア拡大」は、たった 1 行で *「正規拡大 かつ 分離拡大」* と定義される。正規性が「自己同型の数」を保証し、分離性が「重根の不在」を保証する。
]

#column-box(
  id: "v2-c03-s04-col-category",
  kind: "category",
  title: "正規部分群と正規拡大の双対",
)[
  $L\/K$ がガロア拡大のとき、「中間体 $M\/K$ が正規拡大」$<==>$「対応する部分群 $op("Gal")(L\/M)$ が $op("Gal")(L\/K)$ の*正規部分群*」。第1巻 2.8 節で学んだ正規部分群という概念の本当の理由は、まさにここにある！
]

== 演習問題

#exercise-box(
  id: "v2-c03-s04-exer-deg2-normal",
  num: "3.4.1",
  title: "2 次拡大はすべて正規",
  problem: [
    任意の体の拡大 $L\/K$ で $[L : K] = 2$ ならば、$L\/K$ は正規拡大であることを示せ。
  ],
  hint: [
    $alpha in L without K$ を取ると最小多項式 $f$ は 2 次であり、$L$ で $x - alpha$ で割ると残りは 1 次式。
  ],
  solution: [
    $[L : K] = 2$ より $L = K(alpha)$（$alpha in L without K$）であり、$alpha$ の最小多項式 $f(x) in K[x]$ は 2 次。$L[x]$ で $f(x) = (x - alpha) g(x)$ と割ると $deg g = 1$ なので残りの根も $L$ に属する。よって $L$ は $f$ の最小分解体ゆえ正規。
  ],
)

#exercise-box(
  id: "v2-c03-s04-exer-norm-nonnormal",
  num: "3.4.2",
  title: "正規性は推移的ではない",
  problem: [
    $QQ subset.eq QQ(sqrt(2)) subset.eq QQ(root(4, 2))$ を用いて、$M\/K$ 正規かつ $L\/M$ 正規でも $L\/K$ は正規とは限らないことを示せ。
  ],
  hint: [
    2 つの拡大はどちらも 2 次拡大だが、$x^4 - 2$ の根 $i root(4, 2)$ が $QQ(root(4, 2))$ に入るか調べる。
  ],
  solution: [
    $[QQ(sqrt(2)):QQ] = 2$ と $[QQ(root(4, 2)):QQ(sqrt(2))] = 2$ よりどちらも正規（演習 3.4.1）。しかし $x^4 - 2$ は $root(4, 2)$ を根に持つが虚根 $i root(4, 2)$ は実数体内の $QQ(root(4, 2))$ に含まれないため、$QQ(root(4, 2))\/QQ$ は正規でない。
  ],
)

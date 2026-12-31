#import "../../../template/textbook.typ": *

#let LEAN_FILE = "lean/MathTextbook/Vol1/Ch01_Sec02_WellDefined.lean"

#section-header(
  kicker: "第1巻 群論入門 · 第1章 集合論",
  title: "1.2 well-defined と自然な対象",
  summary: "代数学では「同値なものを同じとみなした商集合」や「写像を返す写像」が絶えず現れます。代表元の選び方に依存しない well-definedness、商集合の普遍性、写像の標準分解、そしてカリー化を 4 層証明で徹底整理します。",
  badges: ("Typst 0.15 Native MathML", "Lean 4 Verified (4/4)", "第1章 1.2"),
)

群論・環論・ガロア理論で最も頻繁につまずくのが、「代表元を使って定義した写像が本当に写像になっているのか（*well-defined* か）」という確認と、「*自然な*（canonical）写像・同型とはどういう意味か」という感覚である。本節では、同値関係と商集合の普遍性を土台にしてこれらを厳密に定式化する。

== 1.2.1 同値関係・同値類・商集合

#def-box(
  id: "v1-c01-s02-def-equiv-rel",
  num: "1.2.1",
  title: "同値関係・同値類・商集合",
)[
  集合 $X$ 上の 2 項関係 $~$ が次の 3 条件を満たすとき、$~$ を*同値関係*（equivalence relation）という。
  1. *反射律*：$forall x in X, x ~ x$
  2. *対称律*：$forall x, y in X, (x ~ y ==> y ~ x)$
  3. *推移律*：$forall x, y, z in X, (x ~ y and y ~ z ==> x ~ z)$

  各 $x in X$ に対し、$x$ と同値な元全体の集合
  $ [x] = { y in X mid(|) x ~ y } subset.eq X $
  を $x$ の*同値類*（equivalence class）といい、同値類全体の集合を*商集合*（quotient set）といい $X \/ ~$ と記す。また、$pi : X -> X \/ ~$ を $pi(x) = [x]$ で定め、*自然な射影*（canonical projection）と呼ぶ。
]

#prop-box(
  id: "v1-c01-s02-prop-equiv-class-eq",
  num: "1.2.2",
  title: "同値類の一致と類別",
)[
  集合 $X$ 上の同値関係 $~$ に対して、任意の $x, y in X$ について次が成り立つ。
  1. $[x] = [y] <==> x ~ y$
  2. $[x] inter [y] eq.not emptyset ==> [x] = [y]$（したがって異なる同値類は互いに素であり、$X$ は同値類の非交和に分割される）
]

#proof4(
  id: "v1-c01-s02-prop-equiv-class-eq",
  title: "命題 1.2.2（同値類の一致と類別）",
  intuition: [
    「同じグループに属している」という関係が反射・対称・推移を満たすなら、2 つのグループが 1 人でも共有すれば実は完全に同じグループになる。
  ],
  standard: [
    (1) ($==>$) $[x] = [y]$ とする。反射律より $y in [y] = [x]$ なので $x ~ y$。

    ($<==$) $x ~ y$ とする。任意の $z in X$ に対し、$z in [x]$ なら $x ~ z$ と対称律 $y ~ x$・推移律から $y ~ z$ すなわち $z in [y]$。逆向きも $x ~ y$ と $y ~ z$ から $x ~ z$ が得られ、$[x] = [y]$。

    (2) $z in [x] inter [y]$ とすると $x ~ z$ かつ $y ~ z$。対称律と推移律から $x ~ y$ が得られ、(1) より $[x] = [y]$。
  ],
  detailed: [
    1. *(1) 左から右*：`h : EquivClass s x = EquivClass s y` を仮定する。反射律 `s.iseqv.refl y` より `y ∈ [y]`。これを `h` で書き換えると `y ∈ [x]`、すなわち定義より `s.r x y` が直接得られる。
    2. *(1) 右から左*：`hxy : s.r x y` を仮定し、`Set.ext` により任意の `z : X` に対する同値 `[x] z ↔ [y] z` を示す。
      - 左から右：`hxz : s.r x z` と `s.iseqv.symm hxy : s.r y x` を `s.iseqv.trans` で繋いで `s.r y z`。
      - 右から左：`hxy : s.r x y` と `hyz : s.r y z` を `s.iseqv.trans` で繋いで `s.r x z`。
    3. *(2)*：証人 `z` と `hxz : s.r x z`, `hyz : s.r y z` を受け取る。`s.iseqv.trans hxz (s.iseqv.symm hyz)` から `s.r x y` が従い、(1) の右から左を適用して `[x] = [y]` を結論する。
    すべてのステップが排中律・選択公理を使わない構成的証明である。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s02-prop-equiv-class-eq",
  lean-note: [
    Lean 4 標準ライブラリの `Setoid X` は「型 `X` とその上の同値関係 `r` および `iseqv` の組」を表す構造体である。
  ],
)

#column-box(
  id: "v1-c01-s02-col-equiv-three-axioms",
  title: "なぜ反射律・対称律・推移律の 3 つが必要なのか",
)[
  反射律・対称律・推移律の 3 条件は、集合 $X$ を漏れも重なりもなくグループ分け（類別）し、自然な射影 $pi : X -> X \/ ~$ を成り立たせるための条件である。いずれか 1 つでも欠けると、$[x] = { y in X mid(|) x ~ y }$ は次のように壊れてしまう。

  - *反射律が欠ける例*：$X = {1, 2}$ で $1 ~ 1$ のみ成り立つ関係。このとき $2 in.not [2]$（すなわち $[2] = emptyset$）となり、どのグループにも属さない元が生じてしまう。
  - *対称律が欠ける例*：$X = {1, 2}$ で通常の順序関係 $x <= y$。$[1] = {1, 2}$, $[2] = {2}$ となり、元 $2$ が複数のグループに重複して属してしまう。
  - *推移律が欠ける例*：$X = {1, 2, 3}$ で $|x - y| <= 1$。$[1] = {1, 2}$, $[2] = {1, 2, 3}$, $[3] = {2, 3}$ となり、グループどうしが一部だけ重なってしまう。

  この 3 条件がすべて揃って初めて命題 1.2.2 の類別（漏れなく・重なりなく分割されること）が成り立ち、自然な射影 $pi(x) = [x]$ が「各 $x in X$ に対して所属先のグループがただ 1 つ定まる写像」として機能するのである。
]

== 1.2.2 写像の well-definedness と商集合の普遍性

#def-box(
  id: "v1-c01-s02-def-well-defined",
  num: "1.2.3",
  title: "well-defined（代表元に依らない定義）",
)[
  商集合 $X \/ ~$ から集合 $Y$ への写像 $overline(f) : X \/ ~ -> Y$ を、同値類 $[x]$ の*代表元* $x in X$ を用いて「$overline(f)([x]) := f(x)$」と定めようとするとき、条件
  $ forall x, y in X, quad (x ~ y ==> f(x) = f(y)) $
  が成り立つならば、$overline(f)$ は*well-defined*（代表元の選び方によらず一意に定まる）という。
]

#example-box(
  id: "v1-c01-s02-ex-welldef-and-illdef",
  num: "1.2.4",
  title: "well-defined な例とそうでない例",
)[
  整数 $ZZ$ 上で $m ~ n <==> 6 divides (m - n)$（$ZZ \/ 6ZZ$）とする。
  - *well-defined な例*：$overline(f)([m]) := [m]_3 in ZZ \/ 3ZZ$。実際 $6 divides (m - n)$ なら $3 divides (m - n)$ なので $[m]_3 = [n]_3$。
  - *well-defined でない例*：$overline(g)([m]) := m in ZZ$。たとえば $[1] = [7]$ だが $1 eq.not 7$ であり、行き先が代表元に依存してしまい写像として定まらない。
]

#lean-note-box(
  id: "v1-c01-s02-lean-quotient",
  title: "Lean 4 の Quotient 型と Quotient.lift",
)[
  Lean 4 のカーネルには商型 `Quotient (s : Setoid X)` が組み込まれており、写像 `f : X → Y` を商集合へ持ち上げるための関数が
  #raw(
    "Quotient.lift (f : X → Y) (h : ∀ a b, a ≈ b → f a = f b) : Quotient s → Y",
    lang: "lean",
    block: true,
  )
  である。つまり Lean 4 では、*well-definedness の証明 `h` を渡さない限り、商集合からの写像を定義すること自体が型エラーで弾かれる*。紙の証明で最も起きやすい「well-defined の確認漏れ」が、言語レベルで構造的に不可能になっている。
]

#thm-box(
  id: "v1-c01-s02-thm-quotient-universal",
  num: "1.2.5",
  title: "商集合の普遍性",
)[
  集合 $X$ 上の同値関係 $~$、自然な射影 $pi : X -> X \/ ~$（$pi(x) = [x]$、定義 1.2.1）、および写像 $f : X -> Y$ に対して、次は同値である。
  1. $f$ は $~$ に関して well-defined である（$forall x, y in X, x ~ y ==> f(x) = f(y)$）。
  2. $overline(f) compose pi = f$ を満たす写像 $overline(f) : X \/ ~ -> Y$ が*ただ 1 つ*存在する。

  さらに (1) が成り立つとき、誘導された写像 $overline(f)$ が単射であるための必要十分条件は
  $ forall x, y in X, quad (f(x) = f(y) ==> x ~ y) $
  である。
]

#proof4(
  id: "v1-c01-s02-thm-quotient-universal",
  title: "定理 1.2.5（商集合の普遍性）",
  intuition: [
    「同値な元は必ず同じ行き先に送る」写像 $f$ は、同値類をつぶす射影 $pi$ を経由して $X ->^pi X \/ ~ ->^(overline(f)) Y$ と一意に分解できる。逆に行き先が同じ元どうしをすべて同一視してしまえば、$overline(f)$ は単射になる。
  ],
  standard: [
    (1) $==>$ (2)：各 $c in X \/ ~$ に対し代表元 $x in c$ を選んで $overline(f)(c) = f(x)$ とおく。仮定 (1) よりこれは代表元に依らず定まり、$overline(f)(pi(x)) = f(x)$。一意性については、$g compose pi = f$ なる任意の $g$ に対し $g([x]) = g(pi(x)) = f(x) = overline(f)([x])$ となるから $g = overline(f)$。

    (2) $==>$ (1)：$x ~ y$ なら $pi(x) = pi(y)$ なので、$f(x) = overline(f)(pi(x)) = overline(f)(pi(y)) = f(y)$。

    *単射性の特徴づけ*：$overline(f)([x]) = overline(f)([y]) <==> f(x) = f(y)$ であり、また $[x] = [y] <==> x ~ y$ であるから、単射性の定義そのままより同値である。
  ],
  detailed: [
    1. *(1) $==>$ (2) 存在*：`hwd : ∀ x y, s.r x y → f x = f y` から `fbar := Quotient.lift f hwd` を構成する。計算規則により `fbar (Quotient.mk s x) = f x` は定義的等号 `rfl` で成り立つ。
    2. *(1) $==>$ (2) 一意性*：`hg : ∀ x, g (Quotient.mk s x) = f x` を仮定する。関数外延性 `funext` で任意の `q : Quotient s` をとり、`Quotient.inductionOn q` により `q = Quotient.mk s x` の場合に帰着させると、目標はまさに `hg x` になる。
    3. *(2) $==>$ (1)*：`hxy : s.r x y` より `Quotient.sound hxy : Quotient.mk s x = Quotient.mk s y`。`congrArg fbar` と分解等式 `hfac x, hfac y` を `calc` で繋げば `f x = f y` を得る。
    4. *単射性*：左から右は `Quotient.exact`（`Quotient.mk s x = Quotient.mk s y → s.r x y`）、右から左は `Quotient.inductionOn₂` で 2 つの商元を代表元に落としてから `Quotient.sound` を適用する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s02-thm-quotient-universal",
  lean-note: [
    `Quotient.sound`（$x ~ y ==> [x] = [y]$）と `Quotient.exact`（$[x] = [y] ==> x ~ y$）が商型の両輪である。
  ],
)

#example-box(
  id: "v1-c01-s02-ex-quotient-universal",
  num: "1.2.5'",
  title: "商集合の普遍性と標準分解の具体例",
)[
  $X = ZZ$、同値関係 $m ~ n <==> 6 divides (m - n)$ とし、$f : ZZ -> ZZ \/ 3 ZZ$ を $f(m) = [m]_3$ とする。$6 divides (m - n) ==> 3 divides (m - n)$ なので $f$ は $~$ に関して well-defined であり、定理 1.2.5 より $overline(f) : ZZ \/ 6 ZZ -> ZZ \/ 3 ZZ, [m]_6 |-> [m]_3$ がただ 1 つ誘導される。

  このとき $f(0) = f(3) = [0]_3$ だが $[0]_6 eq.not [3]_6$ なので $overline(f)$ は単射でない。そこで $f(m_1) = f(m_2)$ なる元をすべて同一視すると $ZZ \/ 3 ZZ$ の標準分解 $ZZ \/ ~_f tilde.equiv op("Im")(f) = ZZ \/ 3 ZZ$ が得られる。
]

#prop-box(
  id: "v1-c01-s02-prop-canonical-decomp",
  num: "1.2.6",
  title: "写像の標準分解（準同型定理の集合論版）",
)[
  任意の写像 $f : X -> Y$ に対し、$X$ 上の同値関係を $x_1 ~_f x_2 :<==> f(x_1) = f(x_2)$ と定めると、誘導写像
  $ overline(f) : X \/ ~_f -> op("Im")(f), quad overline(f)([x]) = f(x) $
  は well-defined な*全単射*であり、$pi : X -> X \/ ~_f$ を自然な射影（$pi(x) = [x]$）、$iota : op("Im")(f) arrow.hook Y$ を包含写像とするとき $f = iota compose overline(f) compose pi$ が成り立つ。
]

#proof4(
  id: "v1-c01-s02-prop-canonical-decomp",
  title: "命題 1.2.6（写像の標準分解）",
  intuition: [
    どんな写像でも、「同じ値に行く元をまとめる（全射 $pi$）」→「1 対 1 に対応させる（全単射 $overline(f)$）」→「終域に埋め込む（単射 $iota$）」という 3 段階に必ず分解できる。
  ],
  standard: [
    $~_f$ が同値関係であることは等号の反射・対称・推移律から明らか。また $x_1 ~_f x_2 <==> f(x_1) = f(x_2)$ なので、定理 1.2.5 より $overline(f) : X \/ ~_f -> op("Im")(f)$ は well-defined かつ単射である。さらに任意の $y in op("Im")(f)$ に対し $y = f(x)$ なる $x in X$ が存在するため $overline(f)([x]) = y$ となり全射でもある。分解等式 $iota(overline(f)(pi(x))) = f(x)$ は定義より明らか。
  ],
  detailed: [
    1. `kernelSetoid f` を `r x₁ x₂ := f x₁ = f x₂` で定義する。同値関係の 3 公理は `rfl`, `Eq.symm`, `Eq.trans`。
    2. 像 `Img f` を部分型 `{ y : Y // ∃ x, f x = y }` とする。`canonicalFactor f` は `Quotient.lift` で `x ↦ ⟨f x, ⟨x, rfl⟩⟩` を持ち上げた写像であり、well-definedness は `Subtype.ext h` で閉じる。
    3. *単射性*：`Quotient.inductionOn₂` で `q₁ = [x₁], q₂ = [x₂]` とおくと、`Subtype.val` を施して `f x₁ = f x₂`、これはまさに `x₁ ~_f x₂` なので `Quotient.sound` で `[x₁] = [x₂]`。
    4. *全射性*：`⟨y, x, rfl⟩ : Img f` に対し `[x]` を証人に選べば定義的に一致する。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s02-prop-canonical-decomp",
  lean-note: [
    この分解が第 2 章の*群の準同型定理* $G \/ ker(f) tilde.equiv op("Im")(f)$ の原型である！群の構造を乗せれば $x_1 ~_f x_2 <==> x_1^(-1) x_2 in ker(f)$ となる。
  ],
)

== 1.2.3 値が写像である写像（カリー化）と「自然な対象」

#def-box(
  id: "v1-c01-s02-def-map-set",
  num: "1.2.7",
  title: "写像集合とカリー化",
)[
  集合 $X, Y$ に対し、$X$ から $Y$ への写像全体の集合を $op("Map")(X, Y)$（または $Y^X$）と書く。3 つの集合 $X, Y, Z$ に対し、2 変数写像を「$Y$ から $Z$ への写像を返す 1 変数写像」に変換する対応
  $
    Phi : op("Map")(X times Y, Z) -> op("Map")(X, op("Map")(Y, Z)), quad (Phi(f)(x))(y) = f(x, y)
  $
  を*カリー化*（currying）という。
]

#thm-box(
  id: "v1-c01-s02-thm-currying",
  num: "1.2.8",
  title: "カリー化の全単射性",
)[
  任意の集合 $X, Y, Z$ に対して、カリー化 $Phi : op("Map")(X times Y, Z) -> op("Map")(X, op("Map")(Y, Z))$ は全単射である。
]

#proof4(
  id: "v1-c01-s02-thm-currying",
  title: "定理 1.2.8（カリー化の全単射性）",
  intuition: [
    「2 つの引数をまとめて受け取って結果を返す関数」と「まず 1 つ目の引数を受け取り、『2 つ目の引数待ちの関数』を返す関数」は、全く同じ情報を持っており互いにロスなく行き来できる。
  ],
  standard: [
    逆向きの写像 $Psi : op("Map")(X, op("Map")(Y, Z)) -> op("Map")(X times Y, Z)$ を $Psi(g)(x, y) = (g(x))(y)$ で定める。任意の $f, g, x, y$ について
    $
      (Psi(Phi(f)))(x, y) = (Phi(f)(x))(y) = f(x, y), quad ((Phi(Psi(g)))(x))(y) = Psi(g)(x, y) = (g(x))(y)
    $
    であるから $Psi compose Phi = op("id")$ かつ $Phi compose Psi = op("id")$。定理 1.1.15 より $Phi$ は全単射である。
  ],
  detailed: [
    定理 1.1.15（全単射と両側逆写像の同値性）を適用し、`uncurry` を両側逆写像として提示する。
    1. 左逆律 `uncurry (curry f) = f`：`funext p` で対 `p : X × Y` を固定し、`cases p` で `p = (x, y)` と分解すれば、両辺は定義的に `f (x, y)` に一致し `rfl` で閉じる。
    2. 右逆律 `curry (uncurry g) = g`：`funext x y` で `x : X, y : Y` を固定すれば、両辺は定義的に `g x y` に一致し `rfl` で閉じる。
    排中律・選択公理を一切使わず構成的に証明できる。
  ],
  lean-file: LEAN_FILE,
  lean-id: "v1-c01-s02-thm-currying",
  lean-note: [
    Lean 4 では `f : X → Y → Z`（カリー化済み）を関数の標準形とするため、`curry` と `uncurry` は日常的に登場する最も基本的な全単射である。
  ],
)

#example-box(
  id: "v1-c01-s02-ex-currying",
  num: "1.2.8'",
  title: "カリー化の具体例（平行移動・定数倍・行列作用）",
)[
  2 変数写像 $f : RR times RR -> RR, f(a, x) = a x$ をカリー化すると、写像
  $ Phi(f) : RR -> op("Map")(RR, RR), quad a |-> (x |-> a x) $
  が得られる。すなわち実数 $a$ に「$a$ 倍写像」を返す対応である。同様に、2 次正方行列のベクトルへの作用 $op("GL")_2 (RR) times RR^2 -> RR^2$ をカリー化すると、「行列に線形変換を返す写像」$op("GL")_2 (RR) -> op("Map")(RR^2, RR^2)$ になる。
]

#remark-box(
  id: "v1-c01-s02-rem-natural",
  num: "1.2.9",
  title: "「自然な」写像とは何か",
)[
  数学で「*自然な*（natural / canonical）写像・同型」と言うとき、大まかには「*基底や代表元などの人為的な選択を一切行わず、与えられた定義だけから一意に構成できる対応*」を指す。たとえば：
  - 商集合への射影 $pi : X -> X \/ ~$ や、命題 1.2.6 の標準分解 $overline(f) : X \/ ~_f -> op("Im")(f)$
  - カリー化 $Phi : op("Map")(X times Y, Z) -> op("Map")(X, op("Map")(Y, Z))$
  はすべて*自然*である。この直観は、圏論における*自然変換*（natural transformation）として厳密に定式化される。
]

#diagram-box(
  id: "v1-c01-s02-fig-quotient-univ",
  num: "1.2.1",
  title: "商集合の普遍性と写像の標準分解",
  file: "v1-c01-s02-fig-quotient-univ.svg",
  caption: [同値関係を尊重する写像 $f$ は商集合 $X \/ ~$ を一意に経由する（左）。とくに核同値関係 $~_f$ で割れば、任意の写像は「全射 → 全単射 → 包含単射」へ標準分解される（右）。],
)

== 発展コラム

#column-box(
  id: "v1-c01-s02-col-galois",
  kind: "galois",
  title: "準同型定理と群の作用は本節そのもの",
)[
  本節の 2 つの主役は、そのまま第 2 章〜第 4 章の柱になる。
  1. *写像の標準分解*（命題 1.2.6）は、群準同型 $phi : G -> H$ に対する*準同型定理* $G \/ ker(phi) tilde.equiv op("Im")(phi)$ を生み、ガロア理論では「拡大体 $L\/K$ の中間体とガロア群 $op("Gal")(L\/K)$ の部分群の対応」や正規部分群・可解群の判定に直結する。
  2. *カリー化*（定理 1.2.8）は、群の作用 $G times X -> X$ を「値が写像である写像」$G -> op("Map")(X, X)$（実際には全単射の群 $S(X)$ への準同型 $G -> S(X)$）へと読み替える魔法の道具である。
]

#column-box(
  id: "v1-c01-s02-col-category",
  kind: "category",
  title: "商集合の普遍性と随伴（テンソル・ホム随伴）",
)[
  定理 1.2.5（商集合の普遍性）と定理 1.2.8（カリー化）は、いずれも圏論の最重要概念そのものである。
  - *商集合 $X \/ ~$* は、同値な元を同一視する射 $f : X -> Y$ の集合から見た*余等化子（coequalizer）*という普遍対象である。
  - *カリー化*は、$bold("Set")$ において直積関手 $(- times Y)$ と指数関手 $(-)^Y$ が*随伴（adjunction）*をなすことを表す自然な全単射
    $
      op("Hom")_(bold("Set"))(X times Y, Z) tilde.equiv op("Hom")_(bold("Set"))(X, Z^Y)
    $
    にほかならない（$Z^Y = op("Map")(Y, Z)$）。
]

== 演習問題

#exercise-box(
  id: "v1-c01-s02-exer-frac-welldef",
  num: "1.2.1",
  title: "有理数の和の well-definedness",
  problem: [
    $X = ZZ times (ZZ without {0})$ 上に $(a, b) ~ (c, d) :<==> a d = b c$ で関係を定める。
    1. $~$ が同値関係であることを示せ。
    2. $X \/ ~$ 上の加法を $[(a, b)] + [(c, d)] := [(a d + b c, b d)]$ で定めるとき、これが well-defined であることを示せ。
  ],
  hint: [
    推移律では $b, d, f eq.not 0$ を用いて $(a d - b c)$ 等ではなく $a d f = b c f = b d e$ の形から $d eq.not 0$ を約分する。加法では $(a, b) ~ (a', b')$ と $(c, d) ~ (c', d')$ を別々に使ってもよい。
  ],
  solution: [
    1. 反射律：$a b = b a$。対称律：$a d = b c ==> c b = d a$。推移律：$a d = b c$ かつ $c f = d e$ とすると $d(a f) = (a d) f = b (c f) = b (d e) = d(b e)$。$d eq.not 0$ より $a f = b e$。
    2. $(a, b) ~ (a', b')$（すなわち $a b' = b a'$）と $(c, d) ~ (c', d')$（すなわち $c d' = d c'$）を仮定する。このとき
      $
        (a d + b c) b' d' = (a b') d d' + (c d') b b' = (b a') d d' + (d c') b b' = (a' d' + b' c') b d
      $
      となるので $(a d + b c, b d) ~ (a' d' + b' c', b' d')$。よって加法は well-defined である。
  ],
)

#exercise-box(
  id: "v1-c01-s02-exer-proj-surj-factor",
  num: "1.2.2",
  title: "射影経由の分解における全射性",
  problem: [
    定理 1.2.5 の状況で、誘導写像 $overline(f) : X \/ ~ -> Y$ が全射であるための必要十分条件が「$f$ が全射であること」であることを示せ。
  ],
  hint: [
    射影 $pi : X -> X \/ ~$ が常に全射であることと、定理 1.1.14 の合成の全射性を使えば 2 行で証明できる。
  ],
  solution: [
    $f = overline(f) compose pi$ が成り立ち、$pi : X -> X \/ ~$ は全射である。
    - ($==>$) $overline(f)$ が全射なら、全射どうしの合成 $overline(f) compose pi = f$ も全射（定理 1.1.14 (2)）。
    - ($<==$) $f = overline(f) compose pi$ が全射なら、定理 1.1.14 (5) より $overline(f)$ は全射である。
  ],
)

#exercise-box(
  id: "v1-c01-s02-exer-uncurry-eval",
  num: "1.2.3",
  title: "評価写像とカリー化の自然性",
  problem: [
    集合 $X, Y, Z$ に対し、任意の写像 $u : X' -> X$ を考える。$f in op("Map")(X times Y, Z)$ に対して
    $ Phi(f compose (u times op("id")_Y)) = Phi(f) compose u $
    が成り立つことを確かめよ（これが $X$ に関する自然性の具体的な式である）。
  ],
  hint: [
    任意の $x' in X'$ と $y in Y$ で両辺を評価すればよい。
  ],
  solution: [
    任意の $x' in X'$ および $y in Y$ に対して、
    $
      ((Phi(f compose (u times op("id")_Y)))(x'))(y)
      &= (f compose (u times op("id")_Y))(x', y) \
      &= f(u(x'), y) \
      &= (Phi(f)(u(x')))(y) \
      &= ((Phi(f) compose u)(x'))(y).
    $
    したがって両辺は写像として等しい。
  ],
)

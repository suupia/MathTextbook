# MathTextbook 執筆・組版スタイルガイド

本リポジトリは、**Typst v0.15+**（ネイティブ HTML + MathML 出力・PDF 出力対応）と **Lean 4**（Mathlib なし・軽量高速ビルド）を組み合わせた、自己完結型の代数学・ガロア理論 Web 教科書です。

---

## 1. 記法ルール（雪江『代数学1 群論入門』準拠）

| 意味 | 本教科書の記法 | Typst 記法 | 備考 |
| --- | --- | --- | --- |
| 要素の所属 | $x \in X$, $x \notin X$ | `$x in X$`, `$x in.not X$` | |
| 部分集合（等号を含む） | $A \subseteq B$ | `$A subset.eq B$` | 等号 $A = B$ を許す |
| 真部分集合（等号を含まない） | $A \subset B$ | `$A subset B$` | $A \subseteq B$ かつ $A \neq B$ |
| 集合の和・共通部分 | $A \cup B$, $A \cap B$ | `$A union B$`, `$A inter B$` | |
| 補集合 | $A^c$（全体集合 $U$ または $X$） | `$A^c$` | |
| 差集合 | $A \setminus B$ | `$A without B$` | |
| 直積集合 | $A \times B$ | `$A times B$` | |
| 写像の合成 | $g \circ f$ | `$g compose f$` | 右から左へ作用：$(g \circ f)(x) = g(f(x))$ |
| 恒等写像 | $\mathrm{id}_X$ | `$op("id")_X$` | |
| 像・逆像 | $f(A)$, $f^{-1}(B)$ | `$f(A)$`, `$f^(-1)(B)$` | 逆写像の存在を仮定しなくても $f^{-1}(B)$ を用いる |
| 論理結合子 | $\land$, $\lor$, $\neg$, $\implies$, $\iff$ | `$and$`, `$or$`, `$not$`, `$==>$`, `$<==>$` | |
| 量化子 | $\forall$, $\exists$ | `$forall$`, `$exists$` | |
| 集合の圏 | $\mathbf{Set}$ | `$bold("Set")$` | 圏論コラムで使用 |
| ガロア群 | $\mathrm{Gal}(L/K)$ | `$op("Gal")(L\/K)$` | |

> **同値変形・長い数式の組版ルール（スマホ可読性）**
>
> - 同値変形（`<==>`）が **1 個だけ**のときは、1 行に左右（`左辺 <==> 右辺`）で並べる。
> - 同値変形（`<==>`）や含意（`==>`）を **2 回以上**つなげる場合は、1 行に並べず、**ディスプレイ数式で `& <==>`（または `& ==>`）を縦に揃え、1 行に両矢印を 1 つだけ**配置する。
> - 長い多段階の等式変形もインラインに書かずディスプレイ数式とする。

---

> **相互参照の自動リンクと帰還機能**
>
> - 本文・証明・学習メモ中の `定理 2.6.4`・`命題 1.1.10`・`定義 1.1.5`・`演習 1.1.1`・`図 1.1.1`・`2.10 節` といった参照は、ビルド時（`scripts/build.py`）に自動でリンク化される。別巻を参照するときは `第1巻 定理 2.6.4` や `第1巻 2.9 節` のように巻番号を前置する（巻内参照は省略可）。存在しない番号への参照は `scripts/lint.py` で検出される。
> - リンクをタップすると元の位置（開いていた証明層 `Lv.0`〜`Lv.3` や演習解答折りたたみを含む）が `sessionStorage` の帰還スタックに保存され、画面下部の「↩ 戻る：…」バーからワンタップで元の場所へ復帰できる。

## 2. ID 命名規則

すべてのブロックは一意な `id` を持ちます。形式は次の通りです。

```text
v<巻>-c<章(2桁)>-s<節(2桁)>-<種別>-<slug>
```

- `<種別>` の標準語彙:
  - `def`: 定義
  - `thm`: 定理
  - `prop`: 命題
  - `lem`: 補題
  - `cor`: 系
  - `ex`: 例
  - `rem`: 注意
  - `lean`: Lean 4 / 型理論に関する補足
  - `col`: コラム（ガロア理論への伏線・圏論など）
  - `fig`: 遅延読み込みのベクトル SVG 図解
  - `exer`: 演習問題
- 例: `v1-c01-s01-thm-bij-iff-inv`

---

## 3. 全 12 ブロック規格（`book/template/textbook.typ`）

1. `#def-box(id:, num:, title:, body)` — 定義（青）
2. `#thm-box(id:, num:, title:, body)` — 定理（紫・最重要）
3. `#prop-box(id:, num:, title:, body)` — 命題（藍）
4. `#lemma-box(id:, num:, title:, body)` — 補題（ティール）
5. `#cor-box(id:, num:, title:, body)` — 系（シアン）
6. `#example-box(id:, num:, title:, body)` — 例（緑）
7. `#remark-box(id:, num:, title:, body)` — 注意（アンバー）
8. `#proof4(id:, title:, intuition:, standard:, detailed:, lean-file:, lean-id:, lean-note:)` — **4 層証明アコーディオン**
9. `#lean-note-box(id:, title:, body)` — ZFC / Mathlib / Lean 4 型理論の対比コラム（スレート・HTML では初期折りたたみ `<details>`）
10. `#column-box(id:, kind:, title:, body)` — 発展コラム（`kind`: `"galois"` / `"category"` / `"history"` 等）
11. `#exercise-box(id:, num:, title:, problem:, hint:, solution:)` — 演習問題（ヒント・解答折りたたみ付き）
12. `#diagram-box(id:, num:, title:, file:, caption:)` — **タップ時遅延読み込みベクトル SVG 図解**（`book/assets/diagrams/*.svg` を展開時に初回のみ `fetch`）

---

## 4. 4 層証明（`#proof4`）と具体例（`#example-box`）の執筆基準

すべての定理・命題・補題・系（`thm-box`, `prop-box`, `lemma-box`, `cor-box`）には、原則として直後に `#proof4` を配置します。

さらに、**すべての `#thm-box` の直後（`#proof4` の後、次の `#thm-box` の前）には必ず具体的な `#example-box` を 1 つ以上配置**し、各節には最低 2 個以上の `#example-box` を置きます（`scripts/lint.py` で機械検査）。

| 層 | 引数 | 内容基準 | 初期状態 |
| --- | --- | --- | --- |
| **Lv.0** | `intuition:` | 簡易証明（コアとなるアイデア・要点の短い見通し） | 折りたたみ |
| **Lv.1** | `standard:` | 標準証明（大学教科書レベルの簡潔で標準的な証明） | 折りたたみ |
| **Lv.2** | `detailed:` | 詳細証明（暗黙の論理変形・排中律・選択公理の使用箇所・境界条件まで省略ゼロで展開した証明） | 折りたたみ |
| **Lv.3** | `lean-file:`, `lean-id:` | `lean/` 内の `.lean` ファイルから `-- @begin:<id>` 〜 `-- @end:<id>` を Typst の `#read()` で自動抽出して埋め込み | 折りたたみ |

### Lean 4 マーカー規約

```lean
-- @begin:v1-c01-s01-thm-demorgan-set
theorem demorgan_union_compl (A B : Set X) :
    Set.compl (Set.union A B) = Set.inter (Set.compl A) (Set.compl B) := by
  ...
-- @end:v1-c01-s01-thm-demorgan-set
```

- **`sorry` / `admit` / 未証明の `axiom` の混入は厳禁**（`scripts/lint.py` で機械検査）。
- 4 層証明から参照する Lean 宣言は、`book/src/` と `lean/` で **完全一致する ID** を使うこと。

---

## 5. ビルド・検証コマンド

```powershell
# 1. Lean 4 形式証明の型チェック
cd lean; lake build; cd ..

# 2. フォーマット・構造・Lean 整合性 Lint
python scripts/lint.py

# 3. Web HTML ビルド（-> dist/）
python scripts/build.py
```

---

## 6. ユーザーメモ規約

各節に対応する学習メモは `notes/vol<v>/ch<cc>/sec<ss>.md` に配置し、Git で管理します。ビルド時に各節の末尾へ自動的にレンダリングされます。

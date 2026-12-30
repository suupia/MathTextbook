# MathTextbook

**Typst v0.15+**（ネイティブ HTML + MathML 出力）と **Lean 4**（Mathlib なし・軽量高速ビルド）を組み合わせた、代数学・ガロア理論のインタラクティブ Web 教科書です。

## 特徴

- **ネイティブ MathML 数式**：外部 JS（MathJax / KaTeX）不要で、高速・アクセシブル・ダークモード対応の数式表示。
- **4 層証明アコーディオン**：全定理・命題に「Lv.0 簡易証明 → Lv.1 標準証明 → Lv.2 詳細証明 → Lv.3 Lean 4 形式証明」を実装。
- **自然言語と形式証明の自動同期**：`lean/` 内の `-- @begin:<id>` 〜 `-- @end:<id>` を Typst の `#read()` が自動抽出。`scripts/lint.py` で参照切れ・定理ごとの例欠落・`sorry` 混入を防止。
- **記法規約**：`A ⊆ B`（`subset.eq`）は等号を許し、`A ⊂ B`（`subset`）は等号を含まない真部分集合とする。
- **単一ソース・マルチ出力**：同じ `.typ` から Web HTML と PDF の両方に出力可能。
- **章まとめページ & パンくず連携**：ホームおよび各節のパンくずリストから章まとめページ（`vol1/ch0X/index.html`）へ直接移動可能。
- **折りたたみ Lean 4 メモ**：Lean 4 / 基礎論メモ（`#lean-note-box`）は HTML では初期状態で折りたたまれ、必要なときだけ開ける。
- **遅延読み込みベクトル図解（SVG）**：全 27 節にテーマ自動追従の SVG 図解を配置。タップして開いた瞬間に初めて読み込むため初期表示は軽量。
- **相互参照自動リンク & ワンタップ帰還**：本文・証明・学習メモ中の `定理 2.6.4` や `2.10 節` を自動でリンク化。タップすると開いていた証明層（`Lv.0`〜`Lv.3`）やスクロール位置を記憶し、画面下部のフローティング「↩ 戻る：…」バーから元の証明へ即座に復帰可能（多段ジャンプ対応）。
- **Git 管理の学習メモ（MathML 対応）**：`notes/vol*/ch*/sec*.md` 内の `$...$` / `$$...$$` もネイティブ MathML として本文末尾へ自動反映。

## ディレクトリ構成

```text
MathTextbook/
├── .gitignore                  # 著作権PDF (雪江代数1.pdf等) と成果物を除外
├── STYLE_GUIDE.md              # 全12ブロック規格・記法・4層証明執筆ルール
├── lean/                       # Lean 4 プロジェクト（Mathlibなし・全80定理/命題検証済み）
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── MathTextbook.lean
│   └── MathTextbook/Vol1/
│       ├── Ch01_Sec01..04_*.lean  # 第1章 集合論（19 証明）
│       ├── Ch02_Sec01..10_*.lean  # 第2章 群の基本（29 証明）
│       ├── Ch03_Sec01..03_*.lean  # 第3章 群を学ぶ理由（6 証明）
│       └── Ch04_Sec01..10_*.lean  # 第4章 群論の基本定理（26 証明）
├── book/
│   ├── template/textbook.typ   # 12ブロック + Lean自動読込テンプレート
│   ├── assets/
│   │   ├── style.css           # Web教科書スタイル（ライト/ダーク・モバイル対応）
│   │   └── diagrams/           # 遅延読み込みベクトル SVG 図解（全 27 点）
│   └── src/vol1/
│       ├── ch01/sec01..04.typ  # 第1章 集合論（1.1〜1.4）
│       ├── ch02/sec01..10.typ  # 第2章 群の基本（2.1〜2.10）
│       ├── ch03/sec01..03.typ  # 第3章 群を学ぶ理由（3.1〜3.3）
│       └── ch04/sec01..10.typ  # 第4章 群論の基本定理（4.1〜4.10）
├── notes/vol1/
│   ├── ch01/sec01..04.md       # 第1章 学習メモ（Git管理）
│   ├── ch02/sec01..10.md       # 第2章 学習メモ（Git管理）
│   ├── ch03/sec01..03.md       # 第3章 学習メモ（Git管理）
│   └── ch04/sec01..10.md       # 第4章 学習メモ（Git管理）
├── scripts/
│   ├── generate_diagrams.py    # テーマ対応ベクトル SVG 図解ジェネレーター（全 27 点）
│   ├── lint.py                 # typstyle + 構造Lint + 定理→例 + 図解 + Lean整合性 + Git安全検査
│   └── build.py                # Typst HTMLビルド（章ページ・学習メモMathML・SVGコピー）-> dist/
└── .github/workflows/deploy.yml
```

## ローカル実行手順

```powershell
# 1. Lean 4 形式証明の検証
cd lean
lake build
cd ..

# 2. フォーマット & 構造 & Lean整合性チェック
python scripts/lint.py

# 3. HTML ビルド（-> dist/）
python scripts/build.py

# 4. ローカルプレビュー
python -m http.server 8000 --directory dist
```

ブラウザで `http://localhost:8000/` を開いて確認できます。

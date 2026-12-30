# MathTextbook

**Typst v0.15+**（ネイティブ HTML + MathML 出力）と **Lean 4**（Mathlib なし・軽量高速ビルド）を組み合わせた、代数学・ガロア理論のインタラクティブ Web 教科書です。

## 特徴

- **ネイティブ MathML 数式**：外部 JS（MathJax / KaTeX）不要で、高速・アクセシブル・ダークモード対応の数式表示。
- **4 層証明アコーディオン**：全定理・命題に「Lv.0 発想 → Lv.1 標準 → Lv.2 徹底詳細 → Lv.3 Lean 4」を実装。
- **自然言語と形式証明の自動同期**：`lean/` 内の `-- @begin:<id>` 〜 `-- @end:<id>` を Typst の `#read()` が自動抽出。`scripts/lint.py` で参照切れや `sorry` 混入を防止。
- **単一ソース・マルチ出力**：同じ `.typ` から Web HTML と PDF の両方に出力可能。
- **Git 管理の学習メモ**：`notes/vol*/ch*/sec*.md` がビルド時に各節の末尾へ自動反映。

## ディレクトリ構成

```text
MathTextbook/
├── .gitignore                  # 著作権PDF (雪江代数1.pdf等) と成果物を除外
├── STYLE_GUIDE.md              # 全11ブロック規格・記法・4層証明執筆ルール
├── lean/                       # Lean 4 プロジェクト（Mathlibなし・全19定理/命題検証済み）
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── MathTextbook.lean
│   └── MathTextbook/Vol1/
│       ├── Ch01_Sec01_SetsLogic.lean
│       ├── Ch01_Sec02_WellDefined.lean
│       ├── Ch01_Sec03_AxiomOfChoice.lean
│       └── Ch01_Sec04_Cardinality.lean
├── book/
│   ├── template/textbook.typ   # 11ブロック + Lean自動読込テンプレート
│   ├── assets/style.css        # Web教科書スタイル（ライト/ダーク両対応）
│   └── src/vol1/ch01/
│       ├── sec01.typ           # 1.1 集合と論理の復習
│       ├── sec02.typ           # 1.2 well-defined と自然な対象
│       ├── sec03.typ           # 1.3 選択公理とツォルンの補題
│       └── sec04.typ           # 1.4 集合の濃度
├── notes/vol1/ch01/sec01..04.md # 学習メモ（Git管理）
├── scripts/
│   ├── lint.py                 # typstyle + 構造Lint + Lean整合性 + Git安全検査
│   └── build.py                # Typst HTMLビルド -> dist/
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

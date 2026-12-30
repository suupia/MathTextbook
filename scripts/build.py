#!/usr/bin/env python3
"""MathTextbook static site builder (Typst v0.15+ native HTML + MathML -> dist/).

Zero third-party Python dependencies.
"""

from __future__ import annotations

import html
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DIST = ROOT / "dist"

SECTIONS = [
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.1",
        "title": "集合と論理の復習",
        "src": "book/src/vol1/ch01/sec01.typ",
        "notes": "notes/vol1/ch01/sec01.md",
        "out": "vol1/ch01/sec01.html",
        "description": "論理・量化子・集合演算・写像・像と逆像・単射/全射/全単射と逆写像。全 8 定理・命題に 4 層証明（Lean 4 検証済み）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.2",
        "title": "well-defined と自然な対象",
        "src": "book/src/vol1/ch01/sec02.typ",
        "notes": "notes/vol1/ch01/sec02.md",
        "out": "vol1/ch01/sec02.html",
        "description": "同値関係・商集合の普遍性・写像の標準分解・カリー化と自然性。全 4 定理・命題に 4 層証明（Lean 4 検証済み）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.3",
        "title": "選択公理とツォルンの補題",
        "src": "book/src/vol1/ch01/sec03.typ",
        "notes": "notes/vol1/ch01/sec03.md",
        "out": "vol1/ch01/sec03.html",
        "description": "選択公理と切断・半順序と鎖・ツォルンの補題（Lewin の証明）・ハウスドルフの極大原理。全 3 定理・命題に 4 層証明（Lean 4 検証済み）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.4",
        "title": "集合の濃度",
        "src": "book/src/vol1/ch01/sec04.typ",
        "notes": "notes/vol1/ch01/sec04.md",
        "out": "vol1/ch01/sec04.html",
        "description": "対等関係・ベルンシュタインの定理（Knaster–Tarski）・カントールの定理・ℕ×ℕ の可算性。全 4 定理・命題に 4 層証明（Lean 4 検証済み）。",
    },
]


def find_tool(name: str) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    candidates: list[Path] = []
    local_app = os.environ.get("LOCALAPPDATA")
    if local_app:
        candidates.append(Path(local_app) / "Microsoft" / "WinGet" / "Links" / f"{name}.exe")
        candidates.append(Path(local_app) / "Microsoft" / "WinGet" / "Links" / name)
    home = Path.home()
    candidates.extend([
        home / ".local" / "bin" / f"{name}.exe",
        home / ".local" / "bin" / name,
    ])
    for c in candidates:
        if c.is_file():
            return str(c)
    return None


def inline_md(text: str) -> str:
    """Minimal safe Markdown inline converter (escape HTML first)."""
    out = html.escape(text)
    out = re.sub(r"`([^`]+)`", r"<code>\1</code>", out)
    out = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", out)
    return out


def render_markdown(md_text: str) -> str:
    """Lightweight stdlib Markdown-to-HTML renderer for user study notes."""
    lines = md_text.splitlines()
    html_parts: list[str] = []
    in_ul = False

    def close_ul() -> None:
        nonlocal in_ul
        if in_ul:
            html_parts.append("</ul>")
            in_ul = False

    for raw in lines:
        line = raw.rstrip()
        if not line.strip():
            close_ul()
            continue
        if line.startswith("### "):
            close_ul()
            html_parts.append(f"<h4>{inline_md(line[4:])}</h4>")
        elif line.startswith("## "):
            close_ul()
            html_parts.append(f"<h3>{inline_md(line[3:])}</h3>")
        elif line.startswith("# "):
            close_ul()
            # Top heading already rendered in notes header
            continue
        elif line.startswith("- [ ] "):
            if not in_ul:
                html_parts.append('<ul class="notes-checklist">')
                in_ul = True
            html_parts.append(f"<li>☐ {inline_md(line[6:])}</li>")
        elif line.startswith("- [x] ") or line.startswith("- [X] "):
            if not in_ul:
                html_parts.append('<ul class="notes-checklist">')
                in_ul = True
            html_parts.append(f"<li>☑ {inline_md(line[6:])}</li>")
        elif line.startswith("- "):
            if not in_ul:
                html_parts.append("<ul>")
                in_ul = True
            html_parts.append(f"<li>{inline_md(line[2:])}</li>")
        else:
            close_ul()
            html_parts.append(f"<p>{inline_md(line)}</p>")

    close_ul()
    return "\n".join(html_parts)


def extract_body(typst_html: str) -> str:
    m = re.search(r"<body[^>]*>(.*)</body>", typst_html, re.DOTALL | re.IGNORECASE)
    if m:
        return m.group(1).strip()
    return typst_html.strip()


def extract_toc(body_html: str) -> list[tuple[str, str]]:
    """Find h2/h3 headings and collect their anchor ids."""
    toc: list[tuple[str, str]] = []
    for idx, m in enumerate(re.finditer(r"<h[23]([^>]*)>(.*?)</h[23]>", body_html, re.DOTALL), 1):
        attrs, inner = m.group(1), m.group(2)
        plain = re.sub(r"<[^>]+>", "", inner).strip()
        idm = re.search(r'id="([^"]+)"', attrs)
        hid = idm.group(1) if idm else f"sec-h-{idx}"
        toc.append((hid, plain))
    return toc


def ensure_h2_ids(body_html: str) -> str:
    counter = 0

    def repl(m: re.Match[str]) -> str:
        nonlocal counter
        counter += 1
        tag, attrs, inner = m.group(1), m.group(2), m.group(3)
        if 'id="' in attrs:
            return m.group(0)
        return f'<{tag}{attrs} id="sec-h-{counter}">{inner}</{tag}>'

    return re.sub(r"<(h[23])([^>]*)>(.*?)</\1>", repl, body_html, flags=re.DOTALL)


def build_sidebar(active_out: str | None, root_prefix: str, toc: list[tuple[str, str]]) -> str:
    items = [
        f'<li><a class="nav-link {"active" if active_out is None else ""}" href="{root_prefix}index.html">ホーム / 目次</a></li>'
    ]
    for s in SECTIONS:
        cls = "nav-link active" if active_out == s["out"] else "nav-link"
        items.append(
            f'<li><a class="{cls}" href="{root_prefix}{s["out"]}">{html.escape(s["code"])} {html.escape(s["title"])}</a></li>'
        )
    toc_html = ""
    if toc:
        toc_items = "".join(
            f'<li><a class="nav-link" href="#{html.escape(hid)}">{html.escape(title)}</a></li>'
            for hid, title in toc
        )
        toc_html = f"""
        <div class="nav-toc">
          <div class="nav-group-title">この節の構成</div>
          <ul class="nav-list">{toc_items}</ul>
        </div>
        """
    return f"""
    <aside class="sidebar" id="sidebar">
      <a class="brand" href="{root_prefix}index.html">
        <span class="brand-title">MathTextbook</span>
        <span class="brand-sub">代数学・ガロア理論 × Lean 4</span>
      </a>
      <div>
        <div class="nav-group-title">第1巻 第1章 集合論</div>
        <ul class="nav-list">{"".join(items)}</ul>
      </div>
      {toc_html}
    </aside>
    """


PAGE_SCRIPT = """
<script>
(() => {
  const root = document.documentElement;
  const saved = localStorage.getItem('mtb-theme');
  if (saved) {
    root.setAttribute('data-theme', saved);
  } else if (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches) {
    root.setAttribute('data-theme', 'dark');
  }
  const themeBtn = document.getElementById('btn-theme');
  if (themeBtn) {
    const syncLabel = () => {
      themeBtn.textContent = root.getAttribute('data-theme') === 'dark' ? '☀ ライト' : '🌙 ダーク';
    };
    syncLabel();
    themeBtn.addEventListener('click', () => {
      const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
      root.setAttribute('data-theme', next);
      localStorage.setItem('mtb-theme', next);
      syncLabel();
    });
  }
  const menuBtn = document.getElementById('btn-menu');
  const sidebar = document.getElementById('sidebar');
  if (menuBtn && sidebar) {
    menuBtn.addEventListener('click', () => sidebar.classList.toggle('open'));
    document.querySelectorAll('.sidebar a').forEach(a =>
      a.addEventListener('click', () => sidebar.classList.remove('open'))
    );
  }
  document.querySelectorAll('[data-proof-toggle]').forEach(btn => {
    btn.addEventListener('click', () => {
      const mode = btn.getAttribute('data-proof-toggle');
      const all = document.querySelectorAll('details.proof-layer');
      if (mode === 'close') {
        all.forEach(d => { d.open = false; });
      } else {
        all.forEach(d => { d.open = d.classList.contains('proof-layer--' + mode); });
      }
    });
  });
})();
</script>
"""


def wrap_page(
    title: str,
    breadcrumbs_html: str,
    main_html: str,
    active_out: str | None,
    root_prefix: str,
    toc: list[tuple[str, str]],
    show_proof_controls: bool,
) -> str:
    controls = ""
    if show_proof_controls:
        controls = """
        <button class="btn" type="button" data-proof-toggle="lv0">Lv.0 発想</button>
        <button class="btn" type="button" data-proof-toggle="lv1">Lv.1 標準</button>
        <button class="btn" type="button" data-proof-toggle="lv2">Lv.2 詳細</button>
        <button class="btn" type="button" data-proof-toggle="lv3">Lv.3 Lean 4</button>
        <button class="btn" type="button" data-proof-toggle="close">閉じる</button>
        """
    sidebar = build_sidebar(active_out, root_prefix, toc)
    return f"""<!DOCTYPE html>
<html lang="ja">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>{html.escape(title)} — MathTextbook</title>
  <link rel="stylesheet" href="{root_prefix}assets/style.css">
</head>
<body>
  <div class="layout">
    {sidebar}
    <div class="main-wrap">
      <header class="topbar">
        <div style="display:flex;align-items:center;gap:0.6rem;">
          <button class="btn btn-menu" id="btn-menu" type="button">☰ 目次</button>
          <div class="breadcrumbs">{breadcrumbs_html}</div>
        </div>
        <div class="toolbar">
          {controls}
          <button class="btn" id="btn-theme" type="button">🌙 ダーク</button>
        </div>
      </header>
      <main class="content">
        {main_html}
      </main>
      <footer class="site-footer">
        Built with Typst (Native HTML + MathML) &amp; Lean 4 · <code>suupia/MathTextbook</code>
      </footer>
    </div>
  </div>
  {PAGE_SCRIPT}
</body>
</html>
"""


def compile_typst_html(typst_bin: str, src_rel: str) -> str:
    src_path = ROOT / src_rel
    proc = subprocess.run(
        [typst_bin, "compile", "--root", str(ROOT), "--features", "html", "--format", "html", str(src_path), "-"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"typst compile failed for {src_rel}")
    return proc.stdout


def build_index() -> None:
    cards = []
    for s in SECTIONS:
        cards.append(f"""
        <a class="card" href="{s['out']}">
          <div class="card__kicker">{html.escape(s['vol'])} · {html.escape(s['chapter'])}</div>
          <div class="card__title">{html.escape(s['code'])} {html.escape(s['title'])}</div>
          <p class="card__desc">{html.escape(s['description'])}</p>
        </a>
        """)
    main_html = f"""
    <header class="doc-hero">
      <div class="doc-kicker">Interactive Algebra &amp; Galois Theory</div>
      <h1 class="doc-title">MathTextbook</h1>
      <p class="doc-summary">
        Typst v0.15+ ネイティブ HTML/MathML と Lean 4 形式証明を組み合わせた、4 層証明付きの代数学・ガロア理論 Web 教科書です。
      </p>
      <div class="doc-badges">
        <span class="badge">Typst v0.15+ MathML</span>
        <span class="badge badge--lean">Lean 4 Verified (19/19 · Zero sorry)</span>
        <span class="badge">第1章 完結（1.1〜1.4）</span>
      </div>
    </header>

    <h2>目次（公開済みセクション）</h2>
    <div class="card-grid">
      {"".join(cards)}
    </div>

    <h2>この教科書の読み方（4 層証明）</h2>
    <p>各定理・命題の直後には、理解度や目的に応じて開閉できる 4 層の証明ブロックを配置しています。</p>
    <ul>
      <li><strong>Lv.0 直観・発想</strong>：なぜ成り立つのか、証明のコアとなるアイデアを最短で掴みます。</li>
      <li><strong>Lv.1 標準証明</strong>：大学教科書レベルの簡潔で再現しやすい証明です。</li>
      <li><strong>Lv.2 徹底詳細証明</strong>：暗黙の論理変形・排中律・選択公理の使用箇所まで省略ゼロで展開します。</li>
      <li><strong>Lv.3 Lean 4 形式証明</strong>：<code>lean/</code> ディレクトリで <code>lake build</code> 検証済みのソースコードを自動埋め込みしています。</li>
    </ul>

    <h2>ロードマップ</h2>
    <ul>
      <li>第1巻 第1章：<strong>1.1 集合と論理の復習</strong>（公開中 · 8 定理/命題）</li>
      <li>第1巻 第1章：<strong>1.2 well-defined と自然な対象</strong>（公開中 · 4 定理/命題）</li>
      <li>第1巻 第1章：<strong>1.3 選択公理とツォルンの補題</strong>（公開中 · 3 定理/命題）</li>
      <li>第1巻 第1章：<strong>1.4 集合の濃度</strong>（公開中 · 4 定理/命題）</li>
      <li>第1巻 第2章：群の基本（予定）</li>
    </ul>
    """
    page = wrap_page(
        title="ホーム / 目次",
        breadcrumbs_html="<strong>ホーム</strong>",
        main_html=main_html,
        active_out=None,
        root_prefix="",
        toc=[],
        show_proof_controls=False,
    )
    (DIST / "index.html").write_text(page, encoding="utf-8")


def main() -> int:
    typst_bin = find_tool("typst")
    if not typst_bin:
        print("ERROR: typst binary not found. Please install Typst v0.15+.", file=sys.stderr)
        return 1

    if DIST.exists():
        shutil.rmtree(DIST)
    (DIST / "assets").mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / "book" / "assets" / "style.css", DIST / "assets" / "style.css")

    for idx, s in enumerate(SECTIONS):
        print(f"Building {s['src']} -> dist/{s['out']} ...")
        raw_html = compile_typst_html(typst_bin, s["src"])
        body_html = ensure_h2_ids(extract_body(raw_html))
        toc = extract_toc(body_html)

        depth = len(Path(s["out"]).parts) - 1
        root_prefix = "../" * depth

        notes_path = ROOT / s["notes"]
        if notes_path.is_file():
            notes_rendered = render_markdown(notes_path.read_text(encoding="utf-8"))
            toc.append(("study-notes", "学習メモ"))
            body_html += f"""
            <section class="study-notes" id="study-notes">
              <div class="study-notes__header">
                <h2 class="study-notes__title">学習メモ</h2>
                <span class="study-notes__path">{html.escape(s['notes'])}</span>
              </div>
              {notes_rendered}
            </section>
            """

        nav_links: list[str] = []
        if idx > 0:
            prev_s = SECTIONS[idx - 1]
            nav_links.append(
                f'<a class="section-nav__prev" href="{root_prefix}{prev_s["out"]}">'
                f'<span class="section-nav__label">← 前の節</span>'
                f'<span class="section-nav__title">{html.escape(prev_s["code"])} {html.escape(prev_s["title"])}</span>'
                f"</a>"
            )
        if idx + 1 < len(SECTIONS):
            next_s = SECTIONS[idx + 1]
            nav_links.append(
                f'<a class="section-nav__next" href="{root_prefix}{next_s["out"]}">'
                f'<span class="section-nav__label">次の節 →</span>'
                f'<span class="section-nav__title">{html.escape(next_s["code"])} {html.escape(next_s["title"])}</span>'
                f"</a>"
            )
        if nav_links:
            body_html += f'<nav class="section-nav" aria-label="節ナビゲーション">{"".join(nav_links)}</nav>'

        out_path = DIST / s["out"]
        out_path.parent.mkdir(parents=True, exist_ok=True)
        breadcrumbs = (
            f'<a href="{root_prefix}index.html">ホーム</a> / '
            f'{html.escape(s["chapter"])} / '
            f'<strong>{html.escape(s["code"])} {html.escape(s["title"])}</strong>'
        )
        page = wrap_page(
            title=f"{s['code']} {s['title']}",
            breadcrumbs_html=breadcrumbs,
            main_html=body_html,
            active_out=s["out"],
            root_prefix=root_prefix,
            toc=toc,
            show_proof_controls=True,
        )
        out_path.write_text(page, encoding="utf-8")

    build_index()
    print(f"Build complete: {DIST}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

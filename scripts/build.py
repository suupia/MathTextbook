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
    # 第1章 集合論
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.1",
        "title": "集合と論理の復習",
        "src": "book/src/vol1/ch01/sec01.typ",
        "notes": "notes/vol1/ch01/sec01.md",
        "out": "vol1/ch01/sec01.html",
        "description": "論理・量化子・集合演算・写像・像と逆像・単射/全射/全単射と逆写像（8 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.2",
        "title": "well-defined と自然な対象",
        "src": "book/src/vol1/ch01/sec02.typ",
        "notes": "notes/vol1/ch01/sec02.md",
        "out": "vol1/ch01/sec02.html",
        "description": "同値関係・商集合の普遍性・写像の標準分解・カリー化と自然性（4 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.3",
        "title": "選択公理とツォルンの補題",
        "src": "book/src/vol1/ch01/sec03.typ",
        "notes": "notes/vol1/ch01/sec03.md",
        "out": "vol1/ch01/sec03.html",
        "description": "選択公理と切断・半順序と鎖・ツォルンの補題・ハウスドルフの極大原理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第1章 集合論",
        "code": "1.4",
        "title": "集合の濃度",
        "src": "book/src/vol1/ch01/sec04.typ",
        "notes": "notes/vol1/ch01/sec04.md",
        "out": "vol1/ch01/sec04.html",
        "description": "対等関係・ベルンシュタインの定理・カントールの定理・ℕ×ℕ の可算性（4 証明）。",
    },
    # 第2章 群の基本
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.1",
        "title": "群の定義",
        "src": "book/src/vol1/ch02/sec01.typ",
        "notes": "notes/vol1/ch02/sec01.md",
        "out": "vol1/ch02/sec01.html",
        "description": "群の公理・単位元と逆元の一意性・簡約律・逆元規則・左公理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.2",
        "title": "環・体の定義",
        "src": "book/src/vol1/ch02/sec02.typ",
        "notes": "notes/vol1/ch02/sec02.md",
        "out": "vol1/ch02/sec02.html",
        "description": "環・可換環・整域・体・符号規則・単元群 Rˣ・体は整域（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.3",
        "title": "部分群と生成元",
        "src": "book/src/vol1/ch02/sec03.typ",
        "notes": "notes/vol1/ch02/sec03.md",
        "out": "vol1/ch02/sec03.html",
        "description": "1 ステップ判定条件・部分群族の共通部分・生成部分群と最小性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.4",
        "title": "元の位数",
        "src": "book/src/vol1/ch02/sec04.typ",
        "notes": "notes/vol1/ch02/sec04.md",
        "out": "vol1/ch02/sec04.html",
        "description": "指数法則・元の位数の整除性・巡回群の可換性と逆元の位数（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.5",
        "title": "準同型と同型",
        "src": "book/src/vol1/ch02/sec05.typ",
        "notes": "notes/vol1/ch02/sec05.md",
        "out": "vol1/ch02/sec05.html",
        "description": "単位元/逆元/冪の保存・核と像の部分群性・単射判定・逆同型（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.6",
        "title": "同値関係と剰余類",
        "src": "book/src/vol1/ch02/sec06.typ",
        "notes": "notes/vol1/ch02/sec06.md",
        "out": "vol1/ch02/sec06.html",
        "description": "左右剰余類による類別・対等性・ラグランジュの定理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.7",
        "title": "両側剰余類",
        "src": "book/src/vol1/ch02/sec07.typ",
        "notes": "notes/vol1/ch02/sec07.md",
        "out": "vol1/ch02/sec07.html",
        "description": "両側剰余類 HxK の類別・左 K 剰余類の分解公式（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.8",
        "title": "正規部分群と剰余群",
        "src": "book/src/vol1/ch02/sec08.typ",
        "notes": "notes/vol1/ch02/sec08.md",
        "out": "vol1/ch02/sec08.html",
        "description": "正規部分群の同値条件・剰余群 G/N と核・指数 2 の正規性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.9",
        "title": "群の直積",
        "src": "book/src/vol1/ch02/sec09.typ",
        "notes": "notes/vol1/ch02/sec09.md",
        "out": "vol1/ch02/sec09.html",
        "description": "外部直積の普遍性・内部直積の同型定理・互いに素な位数の積（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第2章 群の基本",
        "code": "2.10",
        "title": "準同型定理",
        "src": "book/src/vol1/ch02/sec10.typ",
        "notes": "notes/vol1/ch02/sec10.md",
        "out": "vol1/ch02/sec10.html",
        "description": "剰余群の普遍性・第 1 / 第 2 / 第 3 準同型定理（3 証明）。",
    },
    # 第3章 群を学ぶ理由
    {
        "vol": "第1巻 群論入門",
        "chapter": "第3章 群を学ぶ理由",
        "code": "3.1",
        "title": "3 次方程式と 4 次方程式の解法",
        "src": "book/src/vol1/ch03/sec01.typ",
        "notes": "notes/vol1/ch03/sec01.md",
        "out": "vol1/ch03/sec01.html",
        "description": "カルダノの恒等式とフェラーリの 4 次分解恒等式（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第3章 群を学ぶ理由",
        "code": "3.2",
        "title": "なぜ群を学ぶのか",
        "src": "book/src/vol1/ch03/sec02.typ",
        "notes": "notes/vol1/ch03/sec02.md",
        "out": "vol1/ch03/sec02.html",
        "description": "対称群 Perm(X) の群構造とケイリーの定理（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第3章 群を学ぶ理由",
        "code": "3.3",
        "title": "群の性質と構造",
        "src": "book/src/vol1/ch03/sec03.typ",
        "notes": "notes/vol1/ch03/sec03.md",
        "out": "vol1/ch03/sec03.html",
        "description": "内部自己同型群 Inn(G) ≅ G/Z(G) と単純群の準同型二分法（2 証明）。",
    },
    # 第4章 群論の基本定理
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.1",
        "title": "群の作用と軌道・安定化群定理",
        "src": "book/src/vol1/ch04/sec01.typ",
        "notes": "notes/vol1/ch04/sec01.md",
        "out": "vol1/ch04/sec01.html",
        "description": "群作用と置換表現の対応・軌道安定化群定理・共役作用と類等式（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.2",
        "title": "対称群の共役類と巡回置換",
        "src": "book/src/vol1/ch04/sec02.typ",
        "notes": "notes/vol1/ch04/sec02.md",
        "out": "vol1/ch04/sec02.html",
        "description": "互いに素な置換の可換性と互換・3 巡回置換の共役公式（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.3",
        "title": "交換子群と可解群",
        "src": "book/src/vol1/ch04/sec03.typ",
        "notes": "notes/vol1/ch04/sec03.md",
        "out": "vol1/ch04/sec03.html",
        "description": "交換子群の正規性・アーベル化の普遍性・可解群の基本定理（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.4",
        "title": "p 群とその構造",
        "src": "book/src/vol1/ch04/sec04.typ",
        "notes": "notes/vol1/ch04/sec04.md",
        "out": "vol1/ch04/sec04.html",
        "description": "p 群の不動点合同式・中心の非自明性・位数 p² の可換性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.5",
        "title": "シローの定理",
        "src": "book/src/vol1/ch04/sec05.typ",
        "notes": "notes/vol1/ch04/sec05.md",
        "out": "vol1/ch04/sec05.html",
        "description": "シローの第 1・第 2・第 3 定理の完全証明と位数 15, 30, 56 への応用（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.6",
        "title": "生成元と関係式",
        "src": "book/src/vol1/ch04/sec06.typ",
        "notes": "notes/vol1/ch04/sec06.md",
        "out": "vol1/ch04/sec06.html",
        "description": "自由群の普遍性・群の表示の普遍性・二面体群 Dₙ（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.7",
        "title": "位数 12 の群の分類",
        "src": "book/src/vol1/ch04/sec07.typ",
        "notes": "notes/vol1/ch04/sec07.md",
        "out": "vol1/ch04/sec07.html",
        "description": "半直積の構成・シロー正規性二分法・位数 12 の全 5 群分類（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.8",
        "title": "有限アーベル群の基本定理",
        "src": "book/src/vol1/ch04/sec08.typ",
        "notes": "notes/vol1/ch04/sec08.md",
        "out": "vol1/ch04/sec08.html",
        "description": "主成分分解・互いに素な位数の積・最大位数元の整除性（3 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.9",
        "title": "交代群 Aₙ の単純性",
        "src": "book/src/vol1/ch04/sec09.typ",
        "notes": "notes/vol1/ch04/sec09.md",
        "out": "vol1/ch04/sec09.html",
        "description": "3 巡回置換による生成と共役類サイズ判定による A₅ の単純性（2 証明）。",
    },
    {
        "vol": "第1巻 群論入門",
        "chapter": "第4章 群論の基本定理",
        "code": "4.10",
        "title": "正多面体群と SO(3) の有限部分群",
        "src": "book/src/vol1/ch04/sec10.typ",
        "notes": "notes/vol1/ch04/sec10.md",
        "out": "vol1/ch04/sec10.html",
        "description": "極方程式の 5 型完全分類と 5 つのプラトン立体の回転群（2 証明）。",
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
    out = html.escape(text)
    out = re.sub(r"`([^`]+)`", r"<code>\1</code>", out)
    out = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", out)
    return out


def render_markdown(md_text: str) -> str:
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
    return m.group(1).strip() if m else typst_html.strip()


def extract_toc(body_html: str) -> list[tuple[str, str]]:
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


def group_by_chapter() -> list[tuple[str, list[dict[str, str]]]]:
    groups: list[tuple[str, list[dict[str, str]]]] = []
    for s in SECTIONS:
        if not groups or groups[-1][0] != s["chapter"]:
            groups.append((s["chapter"], [s]))
        else:
            groups[-1][1].append(s)
    return groups


def build_sidebar(active_out: str | None, root_prefix: str, toc: list[tuple[str, str]]) -> str:
    home_cls = "nav-link active" if active_out is None else "nav-link"
    nav_sections = [
        f'<div><ul class="nav-list"><li><a class="{home_cls}" href="{root_prefix}index.html">ホーム / 目次</a></li></ul></div>'
    ]
    for chap, secs in group_by_chapter():
        items = "".join(
            f'<li><a class="nav-link {"active" if active_out == s["out"] else ""}" '
            f'href="{root_prefix}{s["out"]}">{html.escape(s["code"])} {html.escape(s["title"])}</a></li>'
            for s in secs
        )
        nav_sections.append(
            f'<div><div class="nav-group-title">{html.escape(chap)}</div><ul class="nav-list">{items}</ul></div>'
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
      {"".join(nav_sections)}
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
        <button class="btn" type="button" data-proof-toggle="lv0">Lv.0 簡易</button>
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
    chapter_blocks = []
    for chap, secs in group_by_chapter():
        cards = "".join(
            f"""
            <a class="card" href="{s['out']}">
              <div class="card__kicker">{html.escape(s['vol'])} · {html.escape(s['chapter'])}</div>
              <div class="card__title">{html.escape(s['code'])} {html.escape(s['title'])}</div>
              <p class="card__desc">{html.escape(s['description'])}</p>
            </a>
            """
            for s in secs
        )
        chapter_blocks.append(f'<h2>{html.escape(chap)}</h2><div class="card-grid">{cards}</div>')

    main_html = f"""
    <header class="doc-hero">
      <div class="doc-kicker">Interactive Algebra &amp; Galois Theory</div>
      <h1 class="doc-title">MathTextbook</h1>
      <p class="doc-summary">
        Typst v0.15+ ネイティブ HTML/MathML と Lean 4 形式証明を組み合わせた、4 層証明付きの代数学・ガロア理論 Web 教科書です。
      </p>
      <div class="doc-badges">
        <span class="badge">Typst v0.15+ MathML</span>
        <span class="badge badge--lean">Lean 4 Verified (80/80 · Zero sorry)</span>
        <span class="badge">第1巻 全4章 完結 (27 節)</span>
      </div>
    </header>

    {"".join(chapter_blocks)}

    <h2>この教科書の読み方（4 層証明）</h2>
    <p>各定理・命題の直後には、理解度や目的に応じて開閉できる 4 層の証明ブロックを配置しています。</p>
    <ul>
      <li><strong>Lv.0 簡易証明</strong>：証明の要点・コアとなるアイデアを最短で掴みます。</li>
      <li><strong>Lv.1 標準証明</strong>：大学教科書レベルの簡潔で再現しやすい証明です。</li>
      <li><strong>Lv.2 詳細証明</strong>：論理変形・排中律・選択公理の使用箇所まで省略ゼロで展開します。</li>
      <li><strong>Lv.3 Lean 4 形式証明</strong>：<code>lean/</code> ディレクトリで <code>lake build</code> 検証済みのソースコードを自動埋め込みしています。</li>
    </ul>

    <h2>ロードマップ</h2>
    <ul>
      <li>第1巻 第1章：<strong>集合論（1.1〜1.4）</strong>（公開中 · 19 証明）</li>
      <li>第1巻 第2章：<strong>群の基本（2.1〜2.10）</strong>（公開中 · 29 証明）</li>
      <li>第1巻 第3章：<strong>群を学ぶ理由（3.1〜3.3）</strong>（公開中 · 6 証明）</li>
      <li>第1巻 第4章：<strong>群論の基本定理（4.1〜4.10）</strong>（公開中 · 26 証明）</li>
      <li>第2巻：環と体・ガロア理論（予定）</li>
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

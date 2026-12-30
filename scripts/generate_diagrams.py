#!/usr/bin/env python3
"""Generate 27 theme-aware vector SVG mathematical diagrams for MathTextbook Vol. 1.

Zero third-party dependencies. All colors reference CSS custom properties from
`book/assets/style.css` with light-mode fallbacks so every diagram adapts cleanly
to both light and dark themes (and renders standalone in SVG viewers).
"""

from __future__ import annotations

import html
import math
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "book" / "assets" / "diagrams"

# Theme-aware palette with light-mode fallbacks
C_TEXT = "var(--text, #0f172a)"
C_MUTED = "var(--text-muted, #475569)"
C_SURFACE = "var(--surface, #ffffff)"
C_SUBTLE = "var(--surface-subtle, #f1f5f9)"
C_BORDER = "var(--border, #cbd5e1)"
C_ACCENT = "var(--accent, #4f46e5)"
C_ACCENT_BG = "var(--accent-soft, #eef2ff)"
C_DEF = "var(--c-def, #2563eb)"
C_DEF_BG = "var(--c-def-bg, #eff6ff)"
C_THM = "var(--c-thm, #7c3aed)"
C_THM_BG = "var(--c-thm-bg, #f5f3ff)"
C_EX = "var(--c-ex, #16a34a)"
C_EX_BG = "var(--c-ex-bg, #f0fdf4)"
C_REM = "var(--c-rem, #d97706)"
C_REM_BG = "var(--c-rem-bg, #fffbeb)"
C_GAL = "var(--c-col-galois, #be123c)"
C_GAL_BG = "var(--c-col-galois-bg, #fff1f2)"
C_CAT = "var(--c-col-cat, #0369a1)"
C_CAT_BG = "var(--c-col-cat-bg, #f0f9ff)"

FONT_SANS = "'Hiragino Kaku Gothic ProN', 'Yu Gothic UI', 'Noto Sans JP', system-ui, sans-serif"
FONT_MATH = "'STIX Two Math', 'Cambria Math', 'Times New Roman', serif"


def esc(s: str) -> str:
    return html.escape(s, quote=True)


class Svg:
    def __init__(self, slug: str, w: int, h: int, title: str) -> None:
        self.slug = slug
        self.w = w
        self.h = h
        self.title = title
        self.defs: list[str] = []
        self.body: list[str] = []
        self._markers: set[str] = set()

    def marker(self, name: str, color: str) -> str:
        mid = f"{self.slug}-{name}"
        if mid not in self._markers:
            self._markers.add(mid)
            self.defs.append(
                f'<marker id="{mid}" viewBox="0 0 10 10" refX="8.5" refY="5" '
                f'markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">'
                f'<path d="M 0 1.2 L 9 5 L 0 8.8 z" fill="{color}"/></marker>'
            )
        return mid

    def text(
        self,
        x: float,
        y: float,
        s: str,
        size: int = 13,
        fill: str = C_TEXT,
        weight: str = "normal",
        anchor: str = "middle",
        family: str = FONT_SANS,
        style: str = "normal",
    ) -> None:
        self.body.append(
            f'<text x="{x:.1f}" y="{y:.1f}" font-family="{esc(family)}" font-size="{size}" '
            f'font-weight="{weight}" font-style="{style}" fill="{fill}" '
            f'text-anchor="{anchor}" dominant-baseline="central">{esc(s)}</text>'
        )

    def rect(
        self,
        x: float,
        y: float,
        w: float,
        h: float,
        fill: str = C_SURFACE,
        stroke: str = C_BORDER,
        sw: float = 1.4,
        rx: float = 8,
        dash: str = "",
    ) -> None:
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.body.append(
            f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" '
            f'rx="{rx:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw:.1f}"{d}/>'
        )

    def circle(
        self,
        cx: float,
        cy: float,
        r: float,
        fill: str = C_SURFACE,
        stroke: str = C_BORDER,
        sw: float = 1.5,
        dash: str = "",
    ) -> None:
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.body.append(
            f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r:.1f}" '
            f'fill="{fill}" stroke="{stroke}" stroke-width="{sw:.1f}"{d}/>'
        )

    def ellipse(
        self,
        cx: float,
        cy: float,
        rx: float,
        ry: float,
        fill: str = C_SURFACE,
        stroke: str = C_BORDER,
        sw: float = 1.5,
        dash: str = "",
    ) -> None:
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.body.append(
            f'<ellipse cx="{cx:.1f}" cy="{cy:.1f}" rx="{rx:.1f}" ry="{ry:.1f}" '
            f'fill="{fill}" stroke="{stroke}" stroke-width="{sw:.1f}"{d}/>'
        )

    def line(
        self,
        x1: float,
        y1: float,
        x2: float,
        y2: float,
        stroke: str = C_MUTED,
        sw: float = 1.6,
        dash: str = "",
        arrow_end: str | None = None,
        arrow_start: str | None = None,
    ) -> None:
        d = f' stroke-dasharray="{dash}"' if dash else ""
        ae = f' marker-end="url(#{arrow_end})"' if arrow_end else ""
        a_s = f' marker-start="url(#{arrow_start})"' if arrow_start else ""
        self.body.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{stroke}" stroke-width="{sw:.1f}" stroke-linecap="round"{d}{ae}{a_s}/>'
        )

    def arrow(
        self,
        x1: float,
        y1: float,
        x2: float,
        y2: float,
        color: str = C_ACCENT,
        sw: float = 1.7,
        dash: str = "",
        trim_s: float = 0,
        trim_e: float = 0,
        mname: str = "arr",
    ) -> None:
        dx, dy = x2 - x1, y2 - y1
        dist = math.hypot(dx, dy)
        if dist < 1e-3:
            return
        ux, uy = dx / dist, dy / dist
        sx, sy = x1 + ux * trim_s, y1 + uy * trim_s
        ex, ey = x2 - ux * trim_e, y2 - uy * trim_e
        mid = self.marker(f"{mname}-{abs(hash(color)) % 9999}", color)
        self.line(sx, sy, ex, ey, stroke=color, sw=sw, dash=dash, arrow_end=mid)

    def path(
        self,
        d_str: str,
        stroke: str = C_ACCENT,
        fill: str = "none",
        sw: float = 1.6,
        dash: str = "",
        arrow_end: str | None = None,
    ) -> None:
        da = f' stroke-dasharray="{dash}"' if dash else ""
        ae = f' marker-end="url(#{arrow_end})"' if arrow_end else ""
        self.body.append(
            f'<path d="{d_str}" fill="{fill}" stroke="{stroke}" stroke-width="{sw:.1f}" '
            f'stroke-linecap="round" stroke-linejoin="round"{da}{ae}/>'
        )

    def polygon(
        self,
        pts: list[tuple[float, float]],
        fill: str = "none",
        stroke: str = C_BORDER,
        sw: float = 1.6,
        dash: str = "",
    ) -> None:
        p = " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)
        da = f' stroke-dasharray="{dash}"' if dash else ""
        self.body.append(
            f'<polygon points="{p}" fill="{fill}" stroke="{stroke}" stroke-width="{sw:.1f}" '
            f'stroke-linejoin="round"{da}/>'
        )

    def render(self) -> str:
        defs_block = f"<defs>{''.join(self.defs)}</defs>" if self.defs else ""
        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {self.w} {self.h}" '
            f'role="img" aria-label="{esc(self.title)}">'
            f"<title>{esc(self.title)}</title>"
            f"{defs_block}"
            f'<rect x="0" y="0" width="{self.w}" height="{self.h}" rx="10" fill="{C_SURFACE}"/>'
            f"{''.join(self.body)}"
            f"</svg>\n"
        )


def write_svg(filename: str, svg: Svg) -> None:
    path = OUT_DIR / filename
    content = svg.render()
    # Validate XML strictly
    ET.fromstring(content)
    path.write_text(content, encoding="utf-8")


# ---------------------------------------------------------------------------
# Chapter 1: 集合論 (4 diagrams)
# ---------------------------------------------------------------------------

def fig_1_1_maps() -> None:
    s = Svg("c01s01", 700, 270, "単射・全射・全単射の比較図")
    s.text(350, 24, "写像の 3 つの基本タイプ：単射・全射・全単射", size=14, weight="700")
    panels = [
        (20, "単射 (injective)", "相異なる元は相異なる像へ", C_DEF, C_DEF_BG,
         [1, 2], [1, 2, 3], [(0, 0), (1, 1)], "y₃ は像に含まれない"),
        (245, "全射 (surjective)", "すべての y に原像が存在", C_THM, C_THM_BG,
         [1, 2, 3], [1, 2], [(0, 0), (1, 0), (2, 1)], "x₁, x₂ が同じ y₁ へ"),
        (470, "全単射 (bijective)", "逆写像 f⁻¹ が一意に存在", C_EX, C_EX_BG,
         [1, 2, 3], [1, 2, 3], [(0, 0), (1, 1), (2, 2)], "完全な 1 対 1 対応"),
    ]
    for px, title, sub, col, bg, xs, ys, pairs, note in panels:
        s.rect(px, 44, 210, 206, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
        s.text(px + 105, 64, title, size=13, weight="700", fill=col)
        s.text(px + 105, 82, sub, size=10, fill=C_MUTED)
        lx, rx = px + 56, px + 154
        s.ellipse(lx, 154, 28, 56, fill=bg, stroke=col, sw=1.4)
        s.ellipse(rx, 154, 28, 56, fill=bg, stroke=col, sw=1.4)
        s.text(lx, 108, "X", size=11, weight="700", fill=col, family=FONT_MATH, style="italic")
        s.text(rx, 108, "Y", size=11, weight="700", fill=col, family=FONT_MATH, style="italic")
        x_pos = {i: 154 + (i - (len(xs) - 1) / 2) * 32 for i in range(len(xs))}
        y_pos = {j: 154 + (j - (len(ys) - 1) / 2) * 32 for j in range(len(ys))}
        for a, b in pairs:
            s.arrow(lx + 10, x_pos[a], rx - 10, y_pos[b], color=col, sw=1.7, trim_e=2)
        for i, v in enumerate(xs):
            s.circle(lx, x_pos[i], 4.5, fill=col, stroke=C_SURFACE, sw=1)
            s.text(lx - 14, x_pos[i], f"x{v}", size=10, fill=C_TEXT, family=FONT_MATH)
        for j, v in enumerate(ys):
            s.circle(rx, y_pos[j], 4.5, fill=col, stroke=C_SURFACE, sw=1)
            s.text(rx + 14, y_pos[j], f"y{v}", size=10, fill=C_TEXT, family=FONT_MATH)
        s.text(px + 105, 232, note, size=10, fill=C_MUTED)
    write_svg("v1-c01-s01-fig-maps.svg", s)


def fig_1_2_quotient() -> None:
    s = Svg("c01s02", 700, 260, "商集合の普遍性と写像の標準分解")
    s.text(350, 24, "商集合の普遍性（左）と写像の標準分解（右）", size=14, weight="700")
    # Left panel: universal property
    s.rect(20, 44, 310, 196, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(175, 64, "商集合の普遍性", size=12, weight="700", fill=C_DEF)
    s.rect(52, 92, 64, 36, fill=C_DEF_BG, stroke=C_DEF, sw=1.5)
    s.text(84, 110, "X", size=15, weight="700", fill=C_DEF, family=FONT_MATH, style="italic")
    s.rect(226, 92, 64, 36, fill=C_SURFACE, stroke=C_BORDER, sw=1.5)
    s.text(258, 110, "Y", size=15, weight="700", fill=C_TEXT, family=FONT_MATH, style="italic")
    s.rect(48, 178, 72, 38, fill=C_THM_BG, stroke=C_THM, sw=1.5)
    s.text(84, 197, "X / ~", size=14, weight="700", fill=C_THM, family=FONT_MATH)
    s.arrow(116, 110, 226, 110, color=C_TEXT, sw=1.7, trim_e=3)
    s.text(171, 96, "f", size=13, fill=C_TEXT, family=FONT_MATH, style="italic")
    s.arrow(84, 128, 84, 178, color=C_DEF, sw=1.7, trim_e=3)
    s.text(68, 152, "π", size=13, fill=C_DEF, family=FONT_MATH, style="italic")
    s.arrow(120, 186, 232, 126, color=C_THM, sw=1.8, dash="5,4", trim_e=3)
    s.text(186, 166, "∃! f̄", size=13, weight="700", fill=C_THM, family=FONT_MATH)
    s.text(175, 228, "x ~ y ⇒ f(x) = f(y) なら f̄ が一意に分解", size=10, fill=C_MUTED)

    # Right panel: canonical decomposition
    s.rect(352, 44, 328, 196, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(516, 64, "写像の標準分解", size=12, weight="700", fill=C_EX)
    s.rect(384, 92, 66, 36, fill=C_DEF_BG, stroke=C_DEF, sw=1.5)
    s.text(417, 110, "X", size=15, weight="700", fill=C_DEF, family=FONT_MATH, style="italic")
    s.rect(584, 92, 66, 36, fill=C_SURFACE, stroke=C_BORDER, sw=1.5)
    s.text(617, 110, "Y", size=15, weight="700", fill=C_TEXT, family=FONT_MATH, style="italic")
    s.rect(378, 178, 78, 38, fill=C_THM_BG, stroke=C_THM, sw=1.5)
    s.text(417, 197, "X / ~f", size=13, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(578, 178, 78, 38, fill=C_EX_BG, stroke=C_EX, sw=1.5)
    s.text(617, 197, "Im(f)", size=13, weight="700", fill=C_EX, family=FONT_MATH)
    s.arrow(450, 110, 584, 110, color=C_TEXT, sw=1.7, trim_e=3)
    s.text(517, 96, "f", size=13, fill=C_TEXT, family=FONT_MATH, style="italic")
    s.arrow(417, 128, 417, 178, color=C_DEF, sw=1.7, trim_e=3)
    s.text(397, 153, "全射", size=10, fill=C_DEF)
    s.arrow(456, 197, 578, 197, color=C_THM, sw=1.8, trim_e=3)
    s.text(517, 184, "全単射 (≅)", size=11, weight="700", fill=C_THM)
    s.arrow(617, 178, 617, 128, color=C_EX, sw=1.7, trim_e=3)
    s.text(638, 153, "単射", size=10, fill=C_EX)
    s.text(516, 228, "任意の写像 = 全射 → 全単射 → 包含単射", size=10, fill=C_MUTED)
    write_svg("v1-c01-s02-fig-quotient-univ.svg", s)


def fig_1_3_zorn() -> None:
    s = Svg("c01s03", 680, 270, "半順序集合の鎖・上界・極大元")
    s.text(340, 24, "ツォルンの補題：全順序鎖・上界・極大元のイメージ", size=14, weight="700")
    # Highlight chain region
    s.rect(120, 96, 170, 146, fill=C_DEF_BG, stroke=C_DEF, sw=1.2, rx=14, dash="5,4")
    s.text(142, 225, "鎖 C", size=11, weight="700", fill=C_DEF, anchor="start")
    nodes = {
        "a": (205, 212, "a", C_DEF, C_SURFACE),
        "b": (205, 162, "b", C_DEF, C_SURFACE),
        "c": (205, 114, "c", C_DEF, C_SURFACE),
        "u": (310, 68, "u (上界・極大)", C_EX, C_EX_BG),
        "d": (385, 192, "d", C_BORDER, C_SURFACE),
        "e": (420, 134, "e", C_BORDER, C_SURFACE),
        "m": (505, 76, "m (別の極大元)", C_THM, C_THM_BG),
    }
    edges = [
        ("a", "b", C_DEF, 2.2),
        ("b", "c", C_DEF, 2.2),
        ("c", "u", C_EX, 1.9),
        ("a", "d", C_MUTED, 1.3),
        ("d", "e", C_MUTED, 1.3),
        ("e", "u", C_MUTED, 1.3),
        ("e", "m", C_THM, 1.5),
    ]
    for p1, p2, col, sw in edges:
        x1, y1, *_ = nodes[p1]
        x2, y2, *_ = nodes[p2]
        s.line(x1, y1, x2, y2, stroke=col, sw=sw)
    for k, (x, y, label, col, bg) in nodes.items():
        if k in ("u", "m"):
            s.rect(x - 62, y - 16, 124, 32, fill=bg, stroke=col, sw=1.8, rx=16)
            s.text(x, y, label, size=11, weight="700", fill=col)
        else:
            s.circle(x, y, 13, fill=bg, stroke=col, sw=1.8)
            s.text(x, y, label, size=12, weight="700", fill=C_TEXT, family=FONT_MATH, style="italic")
    s.rect(470, 174, 185, 68, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=8)
    s.text(482, 192, "条件：空でない全順序鎖 C", size=10, weight="700", fill=C_TEXT, anchor="start")
    s.text(482, 209, "  すべてに上界 u が存在", size=10, fill=C_MUTED, anchor="start")
    s.text(482, 227, "結論：極大元が存在（一意不要）", size=10, weight="700", fill=C_EX, anchor="start")
    write_svg("v1-c01-s03-fig-zorn.svg", s)


def fig_1_4_cantor() -> None:
    s = Svg("c01s04", 700, 275, "N×N の対角線列挙とカントールの対角線論法")
    s.text(350, 24, "可算性のジグザグ列挙（左）とカントールの対角線論法（右）", size=14, weight="700")
    # Left: N x N grid
    s.rect(20, 44, 300, 212, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(170, 62, "ℕ × ℕ の対角線列挙（全単射）", size=12, weight="700", fill=C_DEF)
    gx, gy, step = 80, 96, 48
    coords = []
    for k in range(5):
        for r in range(k + 1):
            c = k - r
            if r < 4 and c < 4:
                coords.append((r, c))
    pts = [(gx + c * step, gy + r * step) for r, c in coords[:10]]
    for i in range(len(pts) - 1):
        s.arrow(pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1], color=C_DEF, sw=1.5, trim_s=13, trim_e=13)
    for r in range(4):
        s.text(46, gy + r * step, str(r), size=11, fill=C_MUTED)
    for c in range(4):
        s.text(gx + c * step, 78, str(c), size=11, fill=C_MUTED)
    order = {(r, c): idx for idx, (r, c) in enumerate(coords[:10])}
    for r in range(4):
        for c in range(4):
            cx, cy = gx + c * step, gy + r * step
            in_seq = (r, c) in order
            s.circle(cx, cy, 13, fill=C_DEF_BG if in_seq else C_SURFACE, stroke=C_DEF if in_seq else C_BORDER, sw=1.4)
            s.text(cx, cy, f"{r},{c}", size=9, fill=C_TEXT)
            if in_seq:
                s.text(cx + 12, cy - 12, str(order[(r, c)]), size=8, weight="700", fill=C_DEF)

    # Right: diagonal flip argument
    s.rect(342, 44, 338, 212, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(511, 62, "対角線論法：リスト外の部分集合 D", size=12, weight="700", fill=C_GAL)
    rows = [
        ("f(0)", ["1", "0", "1", "0"]),
        ("f(1)", ["0", "0", "1", "1"]),
        ("f(2)", ["1", "1", "0", "0"]),
        ("f(3)", ["0", "1", "0", "1"]),
    ]
    tx, ty, cw, ch = 418, 92, 42, 28
    for j in range(4):
        s.text(tx + j * cw + cw / 2, 79, str(j), size=10, fill=C_MUTED)
    for i, (lbl, bits) in enumerate(rows):
        s.text(384, ty + i * ch + ch / 2, lbl, size=11, weight="700", fill=C_TEXT, family=FONT_MATH)
        for j, b in enumerate(bits):
            is_diag = i == j
            s.rect(tx + j * cw, ty + i * ch, cw - 4, ch - 4,
                   fill=C_GAL_BG if is_diag else C_SURFACE,
                   stroke=C_GAL if is_diag else C_BORDER, sw=1.6 if is_diag else 1.0, rx=4)
            s.text(tx + j * cw + (cw - 4) / 2, ty + i * ch + (ch - 4) / 2, b,
                   size=12, weight="700" if is_diag else "normal", fill=C_GAL if is_diag else C_TEXT)
    # Constructed D row
    s.text(384, 224, "D", size=12, weight="700", fill=C_EX, family=FONT_MATH, style="italic")
    flipped = ["0", "1", "1", "0"]
    for j, b in enumerate(flipped):
        s.rect(tx + j * cw, 210, cw - 4, ch - 4, fill=C_EX_BG, stroke=C_EX, sw=1.6, rx=4)
        s.text(tx + j * cw + (cw - 4) / 2, 222, b, size=12, weight="700", fill=C_EX)
    s.text(628, 150, "対角成分を", size=10, fill=C_GAL)
    s.text(628, 166, "すべて反転", size=10, weight="700", fill=C_GAL)
    s.text(628, 222, "どの f(n) とも", size=10, fill=C_EX)
    s.text(628, 236, "必ず 1 桁相違", size=10, weight="700", fill=C_EX)
    write_svg("v1-c01-s04-fig-cantor-diag.svg", s)


# ---------------------------------------------------------------------------
# Chapter 2: 群の基本 (10 diagrams)
# ---------------------------------------------------------------------------

def fig_2_1_s3_cayley() -> None:
    s = Svg("c02s01", 700, 270, "正三角形の対称群 S3 の回転・鏡映とケイリーグラフ")
    s.text(350, 24, "正三角形の対称群 S₃ ≅ D₃：回転 σ・鏡映 τ とケイリーグラフ", size=14, weight="700")
    # Left: triangle symmetries
    s.rect(20, 44, 250, 206, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(145, 64, "生成元 σ=(1 2 3), τ=(1 2)", size=11, weight="700", fill=C_DEF)
    cx, cy, r = 145, 160, 62
    v1 = (cx, cy - r)
    v2 = (cx + r * math.sin(math.radians(60)), cy + r * math.cos(math.radians(60)))
    v3 = (cx - r * math.sin(math.radians(60)), cy + r * math.cos(math.radians(60)))
    s.polygon([v1, v2, v3], fill=C_DEF_BG, stroke=C_DEF, sw=1.8)
    s.line(cx, cy - 76, cx, cy + 52, stroke=C_GAL, sw=1.4, dash="5,4")
    s.text(cx + 18, cy + 50, "鏡映 τ", size=10, weight="700", fill=C_GAL, anchor="start")
    mid_r = s.marker("rot", C_DEF)
    s.path(f"M {cx - 26} {cy - 10} A 28 28 0 0 1 {cx + 26} {cy - 10}", stroke=C_DEF, sw=1.8, arrow_end=mid_r)
    s.text(cx, cy - 46 + 56, "120° 回転 σ", size=10, weight="700", fill=C_DEF)
    for (vx, vy), lbl, dy in [(v1, "1", -13), (v2, "2", 14), (v3, "3", 14)]:
        s.circle(vx, vy, 10, fill=C_SURFACE, stroke=C_DEF, sw=1.5)
        s.text(vx, vy, lbl, size=11, weight="700", fill=C_TEXT)
    s.text(145, 234, "σ³ = e,  τ² = e,  τσ = σ²τ", size=11, fill=C_MUTED, family=FONT_MATH)

    # Right: Cayley graph
    s.rect(290, 44, 390, 206, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(485, 64, "ケイリーグラフ（青: ×σ, 赤: ×τ）", size=11, weight="700", fill=C_TEXT)
    gcx, gcy = 485, 162
    ro, ri = 72, 34
    angles = [-90, 30, 150]
    outer = [(gcx + ro * math.cos(math.radians(a)), gcy + ro * math.sin(math.radians(a))) for a in angles]
    inner = [(gcx + ri * math.cos(math.radians(a)), gcy + ri * math.sin(math.radians(a))) for a in angles]
    # outer cycle (×σ)
    for i in range(3):
        p1, p2 = outer[i], outer[(i + 1) % 3]
        s.arrow(p1[0], p1[1], p2[0], p2[1], color=C_DEF, sw=1.8, trim_s=15, trim_e=15)
    # inner cycle (×σ reversed orientation)
    for i in range(3):
        p1, p2 = inner[(i + 1) % 3], inner[i]
        s.arrow(p1[0], p1[1], p2[0], p2[1], color=C_DEF, sw=1.5, dash="4,2", trim_s=13, trim_e=13)
    # radial involutions (×τ)
    for i in range(3):
        s.line(outer[i][0], outer[i][1], inner[i][0], inner[i][1], stroke=C_GAL, sw=1.7)
    o_lbls = ["e", "σ", "σ²"]
    i_lbls = ["τ", "τσ", "τσ²"]
    for i in range(3):
        s.circle(outer[i][0], outer[i][1], 14, fill=C_SURFACE, stroke=C_DEF, sw=1.8)
        s.text(outer[i][0], outer[i][1], o_lbls[i], size=11, weight="700", fill=C_TEXT, family=FONT_MATH)
        s.circle(inner[i][0], inner[i][1], 13, fill=C_GAL_BG, stroke=C_GAL, sw=1.5)
        s.text(inner[i][0], inner[i][1], i_lbls[i], size=10, weight="700", fill=C_GAL, family=FONT_MATH)
    write_svg("v1-c02-s01-fig-s3-cayley.svg", s)


def fig_2_2_hierarchy() -> None:
    s = Svg("c02s02", 700, 260, "群・環・整域・体の包含階層")
    s.text(350, 24, "代数構造の階層：公理が増えるほど豊かな性質が成り立つ", size=14, weight="700")
    # Left branch: Groups
    s.rect(24, 52, 180, 184, fill=C_DEF_BG, stroke=C_DEF, sw=1.6, rx=12)
    s.text(114, 74, "群 (Group)", size=13, weight="700", fill=C_DEF)
    s.text(114, 94, "結合律・単位元・逆元", size=10, fill=C_MUTED)
    s.text(114, 110, "例: S₃, GLₙ(ℝ)", size=10, fill=C_TEXT)
    s.rect(44, 132, 140, 84, fill=C_SURFACE, stroke=C_DEF, sw=1.5, rx=10)
    s.text(114, 156, "アーベル群", size=12, weight="700", fill=C_DEF)
    s.text(114, 176, "+ 交換律 ab = ba", size=10, fill=C_MUTED)
    s.text(114, 196, "例: ℤ, ℤ/nℤ, ℝˣ", size=10, fill=C_TEXT)

    # Right branch: Rings -> Fields
    s.rect(230, 52, 446, 184, fill=C_SUBTLE, stroke=C_BORDER, sw=1.5, rx=12)
    s.text(248, 72, "環 (Ring)  —  例: M₂(ℝ)", size=12, weight="700", fill=C_TEXT, anchor="start")
    s.rect(248, 88, 412, 134, fill=C_THM_BG, stroke=C_THM, sw=1.4, rx=10)
    s.text(266, 108, "可換環 (Comm. Ring)  —  例: ℤ/6ℤ", size=12, weight="700", fill=C_THM, anchor="start")
    s.rect(268, 124, 372, 84, fill=C_EX_BG, stroke=C_EX, sw=1.4, rx=10)
    s.text(286, 144, "整域 (Domain: ab=0 ⇒ a=0 or b=0)  —  例: ℤ, ℚ[x]", size=11, weight="700", fill=C_EX, anchor="start")
    s.rect(290, 160, 326, 36, fill=C_SURFACE, stroke=C_GAL, sw=1.8, rx=8)
    s.text(453, 178, "体 (Field: 非零元がすべて可逆)  —  例: ℚ, ℝ, ℂ, 𝔽ₚ", size=11, weight="700", fill=C_GAL)
    write_svg("v1-c02-s02-fig-algebra-hierarchy.svg", s)


def fig_2_3_s3_lattice() -> None:
    s = Svg("c02s03", 680, 270, "対称群 S3 の部分群束（ハッセ図）")
    s.text(340, 24, "S₃（位数 6）の部分群束（ハッセ図）", size=14, weight="700")
    nodes = {
        "S3": (340, 66, "S₃ (位数 6)", C_THM, C_THM_BG, 106),
        "A3": (175, 134, "A₃ = ⟨(1 2 3)⟩ ⊴ S₃", C_EX, C_EX_BG, 146),
        "H1": (360, 156, "⟨(1 2)⟩", C_DEF, C_DEF_BG, 82),
        "H2": (468, 156, "⟨(1 3)⟩", C_DEF, C_DEF_BG, 82),
        "H3": (576, 156, "⟨(2 3)⟩", C_DEF, C_DEF_BG, 82),
        "e": (340, 226, "{e} (位数 1)", C_MUTED, C_SUBTLE, 96),
    }
    edges = [("S3", "A3"), ("S3", "H1"), ("S3", "H2"), ("S3", "H3"), ("A3", "e"), ("H1", "e"), ("H2", "e"), ("H3", "e")]
    for a, b in edges:
        s.line(nodes[a][0], nodes[a][1] + 15, nodes[b][0], nodes[b][1] - 15, stroke=C_BORDER, sw=1.8)
    for k, (x, y, lbl, col, bg, w) in nodes.items():
        s.rect(x - w / 2, y - 16, w, 32, fill=bg, stroke=col, sw=1.8, rx=8)
        s.text(x, y, lbl, size=11, weight="700", fill=col if k != "e" else C_TEXT)
    s.text(102, 168, "位数 3（正規）", size=10, fill=C_EX, weight="700")
    s.text(468, 192, "位数 2（非正規・互いに共役）", size=10, fill=C_DEF)
    s.text(192, 92, "指数 2", size=10, fill=C_MUTED)
    write_svg("v1-c02-s03-fig-s3-lattice.svg", s)


def fig_2_4_cyclic_z6() -> None:
    s = Svg("c02s04", 680, 270, "巡回群 Z/6Z の円周図と元の位数")
    s.text(340, 24, "巡回群 ℤ/6ℤ：円周上の配置と各元の位数", size=14, weight="700")
    cx, cy, r = 210, 152, 82
    s.circle(cx, cy, r, fill="none", stroke=C_BORDER, sw=1.5, dash="5,4")
    # highlight triangle for subgroup 2Z/6Z (order 3)
    pts = [(cx + r * math.cos(math.radians(-90 + i * 60)), cy + r * math.sin(math.radians(-90 + i * 60))) for i in range(6)]
    s.polygon([pts[0], pts[2], pts[4]], fill=C_EX_BG, stroke=C_EX, sw=1.5)
    s.line(pts[0][0], pts[0][1], pts[3][0], pts[3][1], stroke=C_THM, sw=1.5, dash="4,3")
    colors = [C_MUTED, C_DEF, C_EX, C_THM, C_EX, C_DEF]
    bgs = [C_SUBTLE, C_DEF_BG, C_EX_BG, C_THM_BG, C_EX_BG, C_DEF_BG]
    for i in range(6):
        x, y = pts[i]
        s.circle(x, y, 18, fill=bgs[i], stroke=colors[i], sw=2.0)
        s.text(x, y, f"[{i}]", size=12, weight="700", fill=C_TEXT)
    # Legend / table
    s.rect(360, 64, 290, 174, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(378, 86, "元", size=11, weight="700", anchor="start")
    s.text(448, 86, "位数", size=11, weight="700", anchor="start")
    s.text(516, 86, "生成する部分群", size=11, weight="700", anchor="start")
    rows = [
        ("[0]", "1", "{[0]}", C_MUTED),
        ("[1], [5]", "6", "ℤ/6ℤ 全体 (生成元)", C_DEF),
        ("[2], [4]", "3", "{[0], [2], [4]}", C_EX),
        ("[3]", "2", "{[0], [3]}", C_THM),
    ]
    for idx, (el, ordv, subg, col) in enumerate(rows):
        ry = 118 + idx * 32
        s.line(372, ry - 16, 638, ry - 16, stroke=C_BORDER, sw=0.8)
        s.text(378, ry, el, size=11, weight="700", fill=col, anchor="start")
        s.text(456, ry, ordv, size=11, weight="700", fill=C_TEXT, anchor="start")
        s.text(516, ry, subg, size=11, fill=C_MUTED, anchor="start")
    write_svg("v1-c02-s04-fig-cyclic-z6.svg", s)


def fig_2_5_hom_ker_im() -> None:
    s = Svg("c02s05", 700, 260, "群準同型の核・ファイバー・像")
    s.text(350, 24, "群準同型 φ : G → H の核 ker(φ)・剰余類ファイバー・像 Im(φ)", size=14, weight="700")
    s.ellipse(165, 148, 120, 86, fill=C_DEF_BG, stroke=C_DEF, sw=1.8)
    s.text(165, 72, "G（始域群）", size=12, weight="700", fill=C_DEF)
    s.ellipse(535, 148, 120, 86, fill=C_EX_BG, stroke=C_EX, sw=1.8)
    s.text(535, 72, "H（終域群）", size=12, weight="700", fill=C_EX)
    # Fibers inside G
    s.rect(92, 98, 146, 28, fill=C_THM_BG, stroke=C_THM, sw=1.4, rx=14)
    s.text(165, 112, "ker(φ) = φ⁻¹(e_H)", size=11, weight="700", fill=C_THM)
    s.rect(92, 138, 146, 28, fill=C_SURFACE, stroke=C_DEF, sw=1.3, rx=14)
    s.text(165, 152, "g₁ · ker(φ)", size=11, fill=C_TEXT)
    s.rect(92, 178, 146, 28, fill=C_SURFACE, stroke=C_DEF, sw=1.3, rx=14)
    s.text(165, 192, "g₂ · ker(φ)", size=11, fill=C_TEXT)
    # Im(phi) inside H
    s.ellipse(535, 152, 86, 60, fill=C_SURFACE, stroke=C_EX, sw=1.6, dash="5,3")
    s.text(535, 222, "Im(φ) ≤ H", size=11, weight="700", fill=C_EX)
    for y, lbl, col in [(112, "e_H", C_THM), (152, "φ(g₁)", C_EX), (192, "φ(g₂)", C_EX)]:
        s.circle(535, y, 16, fill=C_THM_BG if lbl == "e_H" else C_EX_BG, stroke=col, sw=1.5)
        s.text(535, y, lbl, size=10, weight="700", fill=col)
        s.arrow(238, y, 519, y, color=col, sw=1.7, trim_e=3)
    s.text(350, 96, "φ(ab) = φ(a)φ(b)", size=12, weight="700", fill=C_TEXT, family=FONT_MATH)
    write_svg("v1-c02-s05-fig-hom-ker-im.svg", s)


def fig_2_6_lagrange() -> None:
    s = Svg("c02s06", 680, 260, "ラグランジュの定理のタイル分割")
    s.text(340, 24, "ラグランジュの定理：同じ大きさ |H| の左剰余類による G の分割", size=14, weight="700")
    s.rect(50, 56, 580, 150, fill=C_SUBTLE, stroke=C_TEXT, sw=1.8, rx=10)
    cols = [
        ("H = eH", C_THM, C_THM_BG),
        ("a₂H", C_DEF, C_DEF_BG),
        ("a₃H", C_EX, C_EX_BG),
        ("…", C_MUTED, C_SURFACE),
        ("aₖH", C_REM, C_REM_BG),
    ]
    cw = 580 / 5
    for i, (lbl, col, bg) in enumerate(cols):
        x = 50 + i * cw
        s.rect(x + 6, 66, cw - 12, 130, fill=bg, stroke=col, sw=1.6, rx=8)
        s.text(x + cw / 2, 88, lbl, size=13, weight="700", fill=col, family=FONT_MATH)
        if lbl != "…":
            for r in range(3):
                s.circle(x + cw / 2, 118 + r * 26, 7, fill=col, stroke=C_SURFACE, sw=1)
        else:
            s.text(x + cw / 2, 144, "⋯", size=22, fill=C_MUTED)
    s.line(50, 224, 630, 224, stroke=C_TEXT, sw=1.5, arrow_start=s.marker("bl", C_TEXT), arrow_end=s.marker("br", C_TEXT))
    s.text(340, 242, "|G|  =  [G : H]  ×  |H|      （各剰余類はすべて |H| 個で互いに素）", size=13, weight="700", fill=C_TEXT)
    write_svg("v1-c02-s06-fig-lagrange-cosets.svg", s)


def fig_2_7_double_cosets() -> None:
    s = Svg("c02s07", 680, 250, "S3 の両側剰余類分解（大きさが不均一）")
    s.text(340, 24, "S₃ の両側剰余類 H \\ S₃ / H（H = {e, (1 2)}）：サイズは一定ではない", size=14, weight="700")
    # Whole S3 container divided 2 : 4
    s.rect(50, 62, 190, 130, fill=C_DEF_BG, stroke=C_DEF, sw=2.0, rx=10)
    s.text(145, 84, "H e H = H （大きさ 2）", size=12, weight="700", fill=C_DEF)
    for i, lbl in enumerate(["e", "(1 2)"]):
        s.rect(74 + i * 74, 112, 66, 54, fill=C_SURFACE, stroke=C_DEF, sw=1.4, rx=8)
        s.text(107 + i * 74, 139, lbl, size=13, weight="700", fill=C_TEXT)
    s.rect(260, 62, 370, 130, fill=C_GAL_BG, stroke=C_GAL, sw=2.0, rx=10)
    s.text(445, 84, "H (1 3) H （大きさ 4）", size=12, weight="700", fill=C_GAL)
    for i, lbl in enumerate(["(1 3)", "(1 3 2)", "(1 2 3)", "(2 3)"]):
        s.rect(278 + i * 86, 112, 76, 54, fill=C_SURFACE, stroke=C_GAL, sw=1.4, rx=8)
        s.text(316 + i * 86, 139, lbl, size=12, weight="700", fill=C_TEXT)
    s.text(340, 218, "|S₃| = 2 + 4 = 6　（|H x K| = [H : H ∩ xKx⁻¹] · |K| より一般には x 依存）", size=12, fill=C_MUTED)
    write_svg("v1-c02-s07-fig-double-cosets.svg", s)


def fig_2_8_normal_quotient() -> None:
    s = Svg("c02s08", 680, 260, "正規部分群と剰余群 G/N の積構造")
    s.text(340, 24, "正規部分群 N ⊴ G のとき、剰余類どうしの積が well-defined になる", size=14, weight="700")
    s.rect(36, 62, 160, 96, fill=C_DEF_BG, stroke=C_DEF, sw=1.6, rx=10)
    s.text(116, 86, "剰余類 aN", size=13, weight="700", fill=C_DEF)
    s.text(116, 114, "a n₁  (n₁ ∈ N)", size=11, fill=C_TEXT, family=FONT_MATH)
    s.circle(116, 138, 5, fill=C_DEF)
    s.text(216, 110, "×", size=20, weight="700", fill=C_TEXT)
    s.rect(236, 62, 160, 96, fill=C_EX_BG, stroke=C_EX, sw=1.6, rx=10)
    s.text(316, 86, "剰余類 bN", size=13, weight="700", fill=C_EX)
    s.text(316, 114, "b n₂  (n₂ ∈ N)", size=11, fill=C_TEXT, family=FONT_MATH)
    s.circle(316, 138, 5, fill=C_EX)
    s.arrow(396, 110, 444, 110, color=C_THM, sw=2.0, trim_e=2)
    s.rect(446, 62, 198, 96, fill=C_THM_BG, stroke=C_THM, sw=1.8, rx=10)
    s.text(545, 86, "剰余類 (ab)N", size=13, weight="700", fill=C_THM)
    s.text(545, 114, "a(n₁b)n₂ = ab(b⁻¹n₁b)n₂", size=11, fill=C_TEXT, family=FONT_MATH)
    s.text(545, 138, "∈ (ab)N", size=11, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(86, 184, 508, 54, fill=C_SUBTLE, stroke=C_BORDER, sw=1.2, rx=8)
    s.text(340, 202, "鍵：b⁻¹ N b ⊆ N （正規性）があるから代表元 n₁, n₂ の選び方によらない！", size=12, weight="700", fill=C_TEXT)
    s.text(340, 222, "商写像 π : G → G/N は ker(π) = N を持つ全射準同型になる。", size=11, fill=C_MUTED)
    write_svg("v1-c02-s08-fig-normal-quotient.svg", s)


def fig_2_9_direct_prod() -> None:
    s = Svg("c02s09", 700, 265, "直積群の普遍性と Z/2Z × Z/3Z ≅ Z/6Z の格子図")
    s.text(350, 24, "直積群の普遍性（左）と ℤ/2ℤ × ℤ/3ℤ ≅ ℤ/6ℤ の 2×3 格子（右）", size=14, weight="700")
    # Left: universal property
    s.rect(20, 44, 310, 200, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(175, 64, "直積の普遍性（Grp の積）", size=12, weight="700", fill=C_CAT)
    s.rect(144, 84, 62, 34, fill=C_CAT_BG, stroke=C_CAT, sw=1.5)
    s.text(175, 101, "K", size=14, weight="700", fill=C_CAT, family=FONT_MATH, style="italic")
    s.rect(134, 152, 82, 36, fill=C_THM_BG, stroke=C_THM, sw=1.7)
    s.text(175, 170, "G × H", size=13, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(42, 198, 56, 32, fill=C_SURFACE, stroke=C_BORDER, sw=1.4)
    s.text(70, 214, "G", size=13, weight="700", fill=C_TEXT, family=FONT_MATH, style="italic")
    s.rect(252, 198, 56, 32, fill=C_SURFACE, stroke=C_BORDER, sw=1.4)
    s.text(280, 214, "H", size=13, weight="700", fill=C_TEXT, family=FONT_MATH, style="italic")
    s.arrow(175, 118, 175, 152, color=C_THM, sw=1.8, dash="4,3", trim_e=2)
    s.text(204, 134, "∃! χ", size=11, weight="700", fill=C_THM, family=FONT_MATH)
    s.arrow(144, 108, 76, 196, color=C_TEXT, sw=1.5, trim_e=3)
    s.text(98, 144, "φ", size=12, fill=C_TEXT, family=FONT_MATH, style="italic")
    s.arrow(206, 108, 274, 196, color=C_TEXT, sw=1.5, trim_e=3)
    s.text(252, 144, "ψ", size=12, fill=C_TEXT, family=FONT_MATH, style="italic")
    s.arrow(134, 178, 98, 204, color=C_MUTED, sw=1.4, trim_e=2)
    s.text(122, 202, "p₁", size=10, fill=C_MUTED)
    s.arrow(216, 178, 252, 204, color=C_MUTED, sw=1.4, trim_e=2)
    s.text(228, 202, "p₂", size=10, fill=C_MUTED)

    # Right: 2x3 CRT torus grid
    s.rect(352, 44, 328, 200, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(516, 64, "gcd(2, 3) = 1 ⇒ 対角ステップで全 6 点を巡回", size=11, weight="700", fill=C_EX)
    ox, oy, dx, dy = 416, 114, 96, 72
    order = [(0, 0), (1, 1), (0, 2), (1, 0), (0, 1), (1, 2)]
    for i in range(5):
        r1, c1 = order[i]
        r2, c2 = order[i + 1]
        s.arrow(ox + c1 * dx, oy + r1 * dy, ox + c2 * dx, oy + r2 * dy,
                color=C_EX, sw=1.4, dash="4,3", trim_s=20, trim_e=20)
    for r in range(2):
        s.text(378, oy + r * dy, f"[{r}]₂", size=11, fill=C_MUTED)
    for c in range(3):
        s.text(ox + c * dx, 86, f"[{c}]₃", size=11, fill=C_MUTED)
    for k, (r, c) in enumerate(order):
        cx, cy = ox + c * dx, oy + r * dy
        s.circle(cx, cy, 19, fill=C_EX_BG if k == 1 else C_SURFACE, stroke=C_EX, sw=1.8)
        s.text(cx, cy, f"[{k}]₆", size=12, weight="700", fill=C_TEXT)
    s.text(516, 226, "生成元 ([1]₂, [1]₃) ↦ [1]₆ の位数は 2 × 3 = 6", size=10, fill=C_MUTED)
    write_svg("v1-c02-s09-fig-direct-prod.svg", s)


def fig_2_10_iso() -> None:
    s = Svg("c02s10", 700, 265, "第1準同型定理と第2準同型定理の図式")
    s.text(350, 24, "第 1 準同型定理（左）と第 2 準同型定理のダイヤモンド（右）", size=14, weight="700")
    # First iso theorem
    s.rect(20, 44, 315, 200, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(177, 64, "第 1 準同型定理", size=12, weight="700", fill=C_THM)
    s.rect(52, 92, 66, 36, fill=C_DEF_BG, stroke=C_DEF, sw=1.5)
    s.text(85, 110, "G", size=15, weight="700", fill=C_DEF, family=FONT_MATH, style="italic")
    s.rect(232, 92, 66, 36, fill=C_SURFACE, stroke=C_BORDER, sw=1.5)
    s.text(265, 110, "H", size=15, weight="700", fill=C_TEXT, family=FONT_MATH, style="italic")
    s.rect(42, 178, 86, 38, fill=C_THM_BG, stroke=C_THM, sw=1.6)
    s.text(85, 197, "G / ker φ", size=12, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(226, 178, 78, 38, fill=C_EX_BG, stroke=C_EX, sw=1.6)
    s.text(265, 197, "Im φ", size=13, weight="700", fill=C_EX, family=FONT_MATH)
    s.arrow(118, 110, 232, 110, color=C_TEXT, sw=1.6, trim_e=3)
    s.text(175, 96, "φ", size=13, fill=C_TEXT, family=FONT_MATH, style="italic")
    s.arrow(85, 128, 85, 178, color=C_DEF, sw=1.6, trim_e=3)
    s.text(68, 152, "π", size=12, fill=C_DEF, family=FONT_MATH, style="italic")
    s.arrow(128, 197, 226, 197, color=C_THM, sw=1.9, trim_e=3)
    s.text(177, 184, "φ̄  (≅)", size=12, weight="700", fill=C_THM, family=FONT_MATH)
    s.arrow(265, 178, 265, 128, color=C_EX, sw=1.6, trim_e=3)
    s.text(286, 152, "包含", size=10, fill=C_EX)
    s.text(177, 230, "G / ker(φ) ≅ Im(φ)", size=11, weight="700", fill=C_THM)

    # Second iso theorem (diamond)
    s.rect(355, 44, 325, 200, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(517, 64, "第 2 準同型定理（ダイヤモンド）", size=12, weight="700", fill=C_DEF)
    top = (517, 94)
    left = (430, 148)
    right = (604, 148)
    bot = (517, 204)
    s.line(top[0] - 20, top[1] + 14, left[0] + 16, left[1] - 14, stroke=C_DEF, sw=2.2)
    s.line(right[0] - 16, right[1] + 14, bot[0] + 20, bot[1] - 14, stroke=C_DEF, sw=2.2)
    s.line(top[0] + 20, top[1] + 14, right[0] - 16, right[1] - 14, stroke=C_EX, sw=2.0)
    s.line(left[0] + 16, left[1] + 14, bot[0] - 20, bot[1] - 14, stroke=C_EX, sw=2.0)
    for (x, y), lbl, col, bg in [
        (top, "HN", C_THM, C_THM_BG),
        (left, "N", C_EX, C_EX_BG),
        (right, "H", C_DEF, C_DEF_BG),
        (bot, "H ∩ N", C_MUTED, C_SURFACE),
    ]:
        s.rect(x - 36, y - 15, 72, 30, fill=bg, stroke=col, sw=1.6, rx=8)
        s.text(x, y, lbl, size=12, weight="700", fill=C_TEXT)
    s.text(448, 114, "HN/N", size=10, weight="700", fill=C_DEF)
    s.text(596, 184, "H/(H∩N)", size=10, weight="700", fill=C_DEF)
    s.text(517, 230, "対向する青辺どうしの商が同型：HN/N ≅ H/(H∩N)", size=10, weight="700", fill=C_DEF)
    write_svg("v1-c02-s10-fig-iso-theorems.svg", s)


# ---------------------------------------------------------------------------
# Chapter 3: 群を学ぶ理由 (3 diagrams)
# ---------------------------------------------------------------------------

def fig_3_1_resolvent() -> None:
    s = Svg("c03s01", 700, 250, "4 次方程式の分解と正規列 S4 ▷ A4 ▷ V4 ▷ {e}")
    s.text(350, 24, "高次方程式の代数的解法と正規列による対称性の低減", size=14, weight="700")
    boxes = [
        (24, "S₄", "位数 24", "4 次方程式", C_THM, C_THM_BG),
        (194, "A₄", "位数 12", "平方根 √Δ", C_DEF, C_DEF_BG),
        (364, "V₄", "位数 4", "3 次分解式", C_EX, C_EX_BG),
        (534, "{e}", "位数 1", "平方根 ×2", C_REM, C_REM_BG),
    ]
    for i, (x, grp, ordl, desc, col, bg) in enumerate(boxes):
        s.rect(x, 72, 140, 92, fill=bg, stroke=col, sw=1.8, rx=10)
        s.text(x + 70, 98, grp, size=18, weight="700", fill=col, family=FONT_MATH)
        s.text(x + 70, 124, ordl, size=11, fill=C_MUTED)
        s.text(x + 70, 146, desc, size=11, weight="700", fill=C_TEXT)
        if i < 3:
            s.arrow(x + 140, 118, x + 170, 118, color=C_TEXT, sw=1.8, trim_e=2)
            s.text(x + 155, 100, ["÷2", "÷3", "÷4"][i], size=10, weight="700", fill=C_GAL)
    s.rect(34, 188, 632, 46, fill=C_GAL_BG, stroke=C_GAL, sw=1.3, rx=8)
    s.text(350, 204, "すべての商群がアーベル（巡回群）⇒ べき根で解ける！（2次・3次・4次）", size=11, weight="700", fill=C_GAL)
    s.text(350, 222, "一方 5 次以上では A₅（位数 60）が非可換単純群となり、ここで鎖が止まる（第 4.9 節・ガロア理論）", size=10, fill=C_MUTED)
    write_svg("v1-c03-s01-fig-resolvent.svg", s)


def fig_3_2_cayley_embed() -> None:
    s = Svg("c03s02", 680, 250, "ケイリーの定理：G ↪ S(G)")
    s.text(340, 24, "ケイリーの定理：あらゆる群は置換群の部分群として実現できる", size=14, weight="700")
    s.rect(40, 66, 170, 128, fill=C_DEF_BG, stroke=C_DEF, sw=1.8, rx=12)
    s.text(125, 92, "抽象群 G", size=13, weight="700", fill=C_DEF)
    s.text(125, 122, "g ∈ G", size=13, fill=C_TEXT, family=FONT_MATH)
    s.text(125, 150, "積 gh", size=12, fill=C_MUTED, family=FONT_MATH)
    s.arrow(210, 130, 316, 130, color=C_THM, sw=2.1, trim_e=3)
    s.text(263, 110, "g ↦ L_g", size=12, weight="700", fill=C_THM, family=FONT_MATH)
    s.text(263, 148, "単射準同型 ↪", size=10, fill=C_THM)
    s.rect(318, 66, 322, 128, fill=C_EX_BG, stroke=C_EX, sw=1.8, rx=12)
    s.text(479, 92, "対称群 S(G) = Perm(G)", size=13, weight="700", fill=C_EX)
    s.rect(342, 110, 274, 68, fill=C_SURFACE, stroke=C_EX, sw=1.4, rx=8)
    s.text(479, 132, "左移動 L_g : x ↦ g x", size=13, weight="700", fill=C_TEXT, family=FONT_MATH)
    s.text(479, 158, "L_g ∘ L_h = L_{gh}   ・   L_g = id ⇒ g = e", size=11, fill=C_MUTED, family=FONT_MATH)
    s.text(340, 222, "結論：|G| = n の有限群はすべて Sₙ のある部分群に同型である。", size=12, weight="700", fill=C_TEXT)
    write_svg("v1-c03-s02-fig-cayley-embed.svg", s)


def fig_3_3_inn_simple() -> None:
    s = Svg("c03s03", 700, 255, "内部自己同型群と単純群の準同型二分法")
    s.text(350, 24, "Inn(G) ≅ G/Z(G)（左）と単純群の準同型二分法（右）", size=14, weight="700")
    s.rect(20, 44, 320, 194, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(180, 64, "共役作用 c : G → Aut(G)", size=12, weight="700", fill=C_DEF)
    s.rect(50, 96, 80, 36, fill=C_DEF_BG, stroke=C_DEF, sw=1.5)
    s.text(90, 114, "G", size=14, weight="700", fill=C_DEF, family=FONT_MATH, style="italic")
    s.rect(224, 96, 92, 36, fill=C_SURFACE, stroke=C_BORDER, sw=1.5)
    s.text(270, 114, "Aut(G)", size=13, weight="700", fill=C_TEXT, family=FONT_MATH)
    s.rect(46, 174, 88, 36, fill=C_THM_BG, stroke=C_THM, sw=1.6)
    s.text(90, 192, "G / Z(G)", size=12, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(228, 174, 84, 36, fill=C_EX_BG, stroke=C_EX, sw=1.6)
    s.text(270, 192, "Inn(G)", size=12, weight="700", fill=C_EX, family=FONT_MATH)
    s.arrow(130, 114, 224, 114, color=C_TEXT, sw=1.6, trim_e=3)
    s.text(177, 100, "c(g)(x)=gxg⁻¹", size=10, fill=C_TEXT, family=FONT_MATH)
    s.arrow(90, 132, 90, 174, color=C_DEF, sw=1.6, trim_e=3)
    s.text(58, 152, "ker=Z(G)", size=9, fill=C_DEF)
    s.arrow(134, 192, 228, 192, color=C_THM, sw=1.8, trim_e=3)
    s.text(181, 179, "≅", size=14, weight="700", fill=C_THM)
    s.arrow(270, 174, 270, 132, color=C_EX, sw=1.6, trim_e=3)

    s.rect(360, 44, 320, 194, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(520, 64, "単純群 G からの準同型 φ : G → H", size=12, weight="700", fill=C_GAL)
    s.rect(456, 86, 128, 34, fill=C_GAL_BG, stroke=C_GAL, sw=1.5, rx=8)
    s.text(520, 103, "ker(φ) ⊴ G", size=12, weight="700", fill=C_GAL, family=FONT_MATH)
    s.arrow(490, 120, 440, 154, color=C_EX, sw=1.7, trim_e=2)
    s.arrow(550, 120, 600, 154, color=C_REM, sw=1.7, trim_e=2)
    s.rect(376, 156, 132, 62, fill=C_EX_BG, stroke=C_EX, sw=1.5, rx=8)
    s.text(442, 176, "ker(φ) = {e}", size=11, weight="700", fill=C_EX)
    s.text(442, 198, "φ は単射", size=11, fill=C_TEXT)
    s.rect(532, 156, 132, 62, fill=C_REM_BG, stroke=C_REM, sw=1.5, rx=8)
    s.text(598, 176, "ker(φ) = G", size=11, weight="700", fill=C_REM)
    s.text(598, 198, "φ は自明写像", size=11, fill=C_TEXT)
    write_svg("v1-c03-s03-fig-inn-simple.svg", s)


# ---------------------------------------------------------------------------
# Chapter 4: 群論の基本定理 (10 diagrams)
# ---------------------------------------------------------------------------

def fig_4_1_orbit_stab() -> None:
    s = Svg("c04s01", 700, 265, "群作用の軌道分解と軌道–安定化群定理")
    s.text(350, 24, "軌道分解 X = ⨆ G·x と軌道–安定化群定理 G/Gₓ ≅ G·x", size=14, weight="700")
    # Partition of X
    s.rect(24, 52, 290, 190, fill=C_SUBTLE, stroke=C_BORDER, sw=1.2, rx=12)
    s.text(169, 72, "集合 X の軌道分解", size=12, weight="700", fill=C_TEXT)
    s.ellipse(118, 138, 72, 42, fill=C_DEF_BG, stroke=C_DEF, sw=1.7)
    s.text(118, 118, "G · x", size=12, weight="700", fill=C_DEF, family=FONT_MATH)
    for dx, lbl in [(-32, "x"), (0, "g₁x"), (32, "g₂x")]:
        s.circle(118 + dx, 148, 9, fill=C_SURFACE, stroke=C_DEF, sw=1.3)
        s.text(118 + dx, 148, lbl, size=8, fill=C_TEXT)
    s.ellipse(244, 152, 48, 32, fill=C_EX_BG, stroke=C_EX, sw=1.5)
    s.text(244, 152, "G · y", size=11, weight="700", fill=C_EX, family=FONT_MATH)
    s.circle(168, 212, 16, fill=C_THM_BG, stroke=C_THM, sw=1.5)
    s.text(168, 212, "z", size=11, weight="700", fill=C_THM)
    s.text(242, 212, "（不動点）", size=10, fill=C_MUTED)

    # Bijection diagram
    s.rect(342, 52, 334, 190, fill=C_SUBTLE, stroke=C_BORDER, sw=1.2, rx=12)
    s.text(509, 72, "軌道–安定化群定理", size=12, weight="700", fill=C_DEF)
    s.rect(368, 108, 118, 56, fill=C_THM_BG, stroke=C_THM, sw=1.6, rx=10)
    s.text(427, 128, "G / Gₓ", size=14, weight="700", fill=C_THM, family=FONT_MATH)
    s.text(427, 149, "左剰余類の集合", size=9, fill=C_MUTED)
    s.arrow(486, 136, 538, 136, color=C_EX, sw=2.0, trim_e=2)
    s.text(512, 118, "全単射", size=10, weight="700", fill=C_EX)
    s.rect(540, 108, 112, 56, fill=C_DEF_BG, stroke=C_DEF, sw=1.6, rx=10)
    s.text(596, 128, "G · x", size=14, weight="700", fill=C_DEF, family=FONT_MATH)
    s.text(596, 149, "x の軌道", size=9, fill=C_MUTED)
    s.text(509, 194, "g Gₓ  ↦  g · x", size=13, weight="700", fill=C_TEXT, family=FONT_MATH)
    s.text(509, 220, "|G · x| = [G : Gₓ] = |G| / |Gₓ|", size=12, weight="700", fill=C_DEF)
    write_svg("v1-c04-s01-fig-orbit-stab.svg", s)


def fig_4_2_cycle_conj() -> None:
    s = Svg("c04s02", 700, 260, "巡回置換の共役公式と S4 の共役類（分割）")
    s.text(350, 24, "共役によるラベル貼り替え公式と S₄ の 5 つの共役類（巡回型）", size=14, weight="700")
    s.rect(36, 48, 628, 56, fill=C_DEF_BG, stroke=C_DEF, sw=1.6, rx=10)
    s.text(350, 76, "σ (a₁  a₂  …  aₗ) σ⁻¹  =  (σ(a₁)  σ(a₂)  …  σ(aₗ))", size=15, weight="700", fill=C_DEF, family=FONT_MATH)
    # 5 partitions of 4 (Young diagrams)
    parts = [
        ([1, 1, 1, 1], "1+1+1+1", "e", "1 個"),
        ([2, 1, 1], "2+1+1", "(1 2)", "6 個"),
        ([2, 2], "2+2", "(1 2)(3 4)", "3 個"),
        ([3, 1], "3+1", "(1 2 3)", "8 個"),
        ([4], "4", "(1 2 3 4)", "6 個"),
    ]
    cw = 122
    for i, (rows, pstr, rep, cnt) in enumerate(parts):
        px = 36 + i * 127
        s.rect(px, 122, cw - 4, 114, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=8)
        s.text(px + (cw - 4) / 2, 138, pstr, size=11, weight="700", fill=C_THM)
        bx, by = px + 18, 152
        bsz = 11
        for r, length in enumerate(rows):
            for c in range(length):
                s.rect(bx + c * (bsz + 2), by + r * (bsz + 2), bsz, bsz, fill=C_THM_BG, stroke=C_THM, sw=1.1, rx=2)
        s.text(px + (cw - 4) / 2, 206, rep, size=10, fill=C_TEXT, family=FONT_MATH)
        s.text(px + (cw - 4) / 2, 224, cnt, size=10, weight="700", fill=C_DEF)
    write_svg("v1-c04-s02-fig-cycle-conj.svg", s)


def fig_4_3_solvable() -> None:
    s = Svg("c04s03", 700, 260, "アーベル化の普遍性と導来列の比較")
    s.text(350, 24, "可解群の導来列：S₄ は {e} へ到達し、S₅ は A₅ で停止する", size=14, weight="700")
    # Row 1: S4 solvable
    s.rect(24, 56, 652, 76, fill=C_EX_BG, stroke=C_EX, sw=1.5, rx=10)
    s.text(80, 94, "S₄ 可解", size=12, weight="700", fill=C_EX)
    s4 = [("S₄", "24"), ("A₄", "12"), ("V₄", "4"), ("{e}", "1")]
    for i, (g, n) in enumerate(s4):
        x = 148 + i * 136
        s.rect(x, 72, 90, 44, fill=C_SURFACE, stroke=C_EX, sw=1.6, rx=8)
        s.text(x + 45, 88, g, size=14, weight="700", fill=C_TEXT, family=FONT_MATH)
        s.text(x + 45, 106, f"|·|={n}", size=9, fill=C_MUTED)
        if i < 3:
            s.arrow(x + 90, 94, x + 136, 94, color=C_EX, sw=1.7, trim_e=2)
            s.text(x + 113, 80, "[-,-]", size=9, fill=C_EX)

    # Row 2: S5 not solvable
    s.rect(24, 152, 652, 82, fill=C_GAL_BG, stroke=C_GAL, sw=1.5, rx=10)
    s.text(80, 193, "S₅ 非可解", size=12, weight="700", fill=C_GAL)
    s5 = [("S₅", "120"), ("A₅", "60"), ("A₅", "60"), ("A₅ …", "停止")]
    for i, (g, n) in enumerate(s5):
        x = 148 + i * 136
        s.rect(x, 170, 90, 46, fill=C_SURFACE, stroke=C_GAL, sw=1.6, rx=8)
        s.text(x + 45, 187, g, size=14, weight="700", fill=C_GAL if i >= 1 else C_TEXT, family=FONT_MATH)
        s.text(x + 45, 206, f"|·|={n}" if n != "停止" else n, size=9, fill=C_MUTED)
        if i < 3:
            s.arrow(x + 90, 193, x + 136, 193, color=C_GAL, sw=1.7, trim_e=2)
            s.text(x + 113, 179, "[-,-]", size=9, fill=C_GAL)
    write_svg("v1-c04-s03-fig-solvable-chain.svg", s)


def fig_4_4_pgroup() -> None:
    s = Svg("c04s04", 680, 250, "p 群の類等式と中心の非自明性")
    s.text(340, 24, "p 群の類等式：|G| = |Z(G)| + Σ [G : C_G(xᵢ)] ⇒ p ∣ |Z(G)|", size=14, weight="700")
    # Center block
    s.rect(40, 66, 180, 122, fill=C_EX_BG, stroke=C_EX, sw=2.0, rx=12)
    s.text(130, 88, "中心 Z(G)", size=13, weight="700", fill=C_EX)
    s.text(130, 108, "1 点共役類", size=10, fill=C_MUTED)
    for dx in (-38, 0, 38):
        s.circle(130 + dx, 146, 11, fill=C_SURFACE, stroke=C_EX, sw=1.6)
        s.text(130 + dx, 146, "1", size=10, weight="700", fill=C_EX)
    s.text(130, 174, "常に e ∈ Z(G)（≥1）", size=10, fill=C_EX)

    s.text(242, 127, "+", size=22, weight="700", fill=C_TEXT)
    # Non-central classes (multiples of p)
    for i, lbl in enumerate(["pᵃ¹", "pᵃ²", "pᵃ³"]):
        x = 266 + i * 126
        s.rect(x, 66, 110, 122, fill=C_DEF_BG, stroke=C_DEF, sw=1.6, rx=12)
        s.text(x + 55, 92, f"類 C{i + 1}", size=11, weight="700", fill=C_DEF)
        s.text(x + 55, 128, lbl, size=18, weight="700", fill=C_TEXT, family=FONT_MATH)
        s.text(x + 55, 162, "p で割り切れる", size=10, fill=C_MUTED)
    s.rect(86, 206, 508, 32, fill=C_THM_BG, stroke=C_THM, sw=1.3, rx=8)
    s.text(340, 222, "|G| = pⁿ ≡ 0 (mod p) かつ各類も ≡ 0 (mod p) ⇒ |Z(G)| ≡ 0 (mod p) ゆえ |Z(G)| ≥ p", size=11, weight="700", fill=C_THM)
    write_svg("v1-c04-s04-fig-pgroup-center.svg", s)


def fig_4_5_sylow() -> None:
    s = Svg("c04s05", 700, 255, "シローの第1・第2・第3定理の論理フロー")
    s.text(350, 24, "シローの 3 定理（|G| = pᵃ m,  gcd(p, m) = 1）", size=14, weight="700")
    cards = [
        (24, "第 1 定理（存在）", C_DEF, C_DEF_BG,
         ["位数 pᵃ の部分群 P が", "必ず存在する", "（|G| の p 冪部分全体）"]),
        (252, "第 2 定理（共役性）", C_THM, C_THM_BG,
         ["すべての p 部分群は", "あるシロー p 部分群の", "共役にすっぽり含まれる"]),
        (480, "第 3 定理（個数制約）", C_EX, C_EX_BG,
         ["nₚ ≡ 1 (mod p)", "かつ  nₚ ∣ m", "nₚ = 1 ⟺ P ⊴ G"]),
    ]
    for i, (x, title, col, bg, lines) in enumerate(cards):
        s.rect(x, 60, 196, 134, fill=bg, stroke=col, sw=1.8, rx=12)
        s.text(x + 98, 86, title, size=12, weight="700", fill=col)
        s.line(x + 20, 102, x + 176, 102, stroke=col, sw=0.9)
        for li, ln in enumerate(lines):
            s.text(x + 98, 124 + li * 22, ln, size=11, weight="700" if li == 2 and i == 2 else "normal", fill=C_TEXT)
        if i < 2:
            s.arrow(x + 196, 127, x + 228, 127, color=C_MUTED, sw=2.0, trim_e=2)
    s.rect(60, 208, 580, 34, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=8)
    s.text(350, 225, "例：|G| = 15 = 3·5 ⇒ n₃ ∣ 5 かつ n₃ ≡ 1 (mod 3) ⇒ n₃ = 1,  n₅ = 1 ⇒ G ≅ C₁₅", size=11, weight="700", fill=C_TEXT)
    write_svg("v1-c04-s05-fig-sylow-action.svg", s)


def fig_4_6_free_dihedral() -> None:
    s = Svg("c04s06", 700, 265, "自由群の普遍性と二面体群 D4 のケイリーグラフ")
    s.text(350, 24, "自由群 F(S) の普遍性（左）と二面体群 D₄ の正方形対称性（右）", size=14, weight="700")
    s.rect(20, 44, 310, 200, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(175, 64, "自由群 F(S) の普遍性", size=12, weight="700", fill=C_DEF)
    s.rect(52, 96, 70, 36, fill=C_SURFACE, stroke=C_BORDER, sw=1.5)
    s.text(87, 114, "S (集合)", size=11, weight="700", fill=C_TEXT)
    s.rect(226, 96, 70, 36, fill=C_EX_BG, stroke=C_EX, sw=1.5)
    s.text(261, 114, "G (群)", size=11, weight="700", fill=C_EX)
    s.rect(48, 178, 78, 36, fill=C_DEF_BG, stroke=C_DEF, sw=1.6)
    s.text(87, 196, "F(S)", size=13, weight="700", fill=C_DEF, family=FONT_MATH)
    s.arrow(122, 114, 226, 114, color=C_TEXT, sw=1.6, trim_e=3)
    s.text(174, 99, "∀写像 f", size=10, fill=C_TEXT)
    s.arrow(87, 132, 87, 178, color=C_DEF, sw=1.6, trim_e=3)
    s.text(68, 155, "ι", size=12, fill=C_DEF, family=FONT_MATH, style="italic")
    s.arrow(126, 186, 232, 132, color=C_THM, sw=1.8, dash="5,4", trim_e=3)
    s.text(192, 170, "∃! f̃ (準同型)", size=10, weight="700", fill=C_THM)
    s.text(175, 228, "関係式 R で割ると表示 ⟨S | R⟩ が得られる", size=10, fill=C_MUTED)

    # Right: D4 Cayley graph (two concentric squares)
    s.rect(352, 44, 328, 200, fill=C_SUBTLE, stroke=C_BORDER, sw=1.1, rx=10)
    s.text(516, 64, "D₄ = ⟨r, s | r⁴ = s² = e, srs = r⁻¹⟩", size=11, weight="700", fill=C_GAL)
    cx, cy = 516, 152
    angles = [-135, -45, 45, 135]
    outer = [(cx + 68 * math.cos(math.radians(a)), cy + 68 * math.sin(math.radians(a))) for a in angles]
    inner = [(cx + 34 * math.cos(math.radians(a)), cy + 34 * math.sin(math.radians(a))) for a in angles]
    for i in range(4):
        s.arrow(outer[i][0], outer[i][1], outer[(i + 1) % 4][0], outer[(i + 1) % 4][1], color=C_DEF, sw=1.7, trim_s=12, trim_e=12)
        s.arrow(inner[(i + 1) % 4][0], inner[(i + 1) % 4][1], inner[i][0], inner[i][1], color=C_DEF, sw=1.4, dash="3,2", trim_s=11, trim_e=11)
        s.line(outer[i][0], outer[i][1], inner[i][0], inner[i][1], stroke=C_GAL, sw=1.5)
    ol = ["e", "r", "r²", "r³"]
    il = ["s", "sr", "sr²", "sr³"]
    for i in range(4):
        s.circle(outer[i][0], outer[i][1], 12, fill=C_SURFACE, stroke=C_DEF, sw=1.6)
        s.text(outer[i][0], outer[i][1], ol[i], size=10, weight="700", fill=C_TEXT)
        s.circle(inner[i][0], inner[i][1], 11, fill=C_GAL_BG, stroke=C_GAL, sw=1.4)
        s.text(inner[i][0], inner[i][1], il[i], size=8, weight="700", fill=C_GAL)
    write_svg("v1-c04-s06-fig-free-dihedral.svg", s)


def fig_4_7_order12() -> None:
    s = Svg("c04s07", 700, 275, "位数 12 の群の完全分類決定木（全 5 群）")
    s.text(350, 24, "位数 12 = 2² · 3 の群の完全分類（同型を除き全 5 種類）", size=14, weight="700")
    s.rect(250, 44, 200, 32, fill=C_THM_BG, stroke=C_THM, sw=1.7, rx=8)
    s.text(350, 60, "|G| = 12 (n₃ ∈ {1, 4})", size=12, weight="700", fill=C_THM)
    s.arrow(300, 76, 210, 108, color=C_DEF, sw=1.6, trim_e=2)
    s.text(230, 88, "n₃ = 1", size=10, weight="700", fill=C_DEF)
    s.arrow(400, 76, 560, 108, color=C_GAL, sw=1.6, trim_e=2)
    s.text(508, 88, "n₃ = 4", size=10, weight="700", fill=C_GAL)

    s.rect(115, 110, 190, 32, fill=C_DEF_BG, stroke=C_DEF, sw=1.5, rx=8)
    s.text(210, 126, "P₃ ⊴ G ⇒ G = P₃ ⋊_φ P₂", size=11, weight="700", fill=C_DEF)
    s.rect(500, 110, 130, 60, fill=C_GAL_BG, stroke=C_GAL, sw=1.8, rx=10)
    s.text(565, 132, "A₄", size=16, weight="700", fill=C_GAL, family=FONT_MATH)
    s.text(565, 154, "（唯一・n₂=1）", size=10, fill=C_MUTED)

    s.arrow(155, 142, 92, 178, color=C_EX, sw=1.5, trim_e=2)
    s.text(102, 156, "φ 自明 (可換)", size=9, fill=C_EX)
    s.arrow(265, 142, 340, 178, color=C_REM, sw=1.5, trim_e=2)
    s.text(328, 156, "φ 非自明 (非可換)", size=9, fill=C_REM)

    leaves = [
        (24, "C₁₂", "P₂ ≅ C₄", C_EX, C_EX_BG),
        (132, "C₆ × C₂", "P₂ ≅ C₂×C₂", C_EX, C_EX_BG),
        (254, "Dic₃", "P₂ ≅ C₄", C_REM, C_REM_BG),
        (362, "D₆", "P₂ ≅ C₂×C₂", C_REM, C_REM_BG),
    ]
    for x, lbl, sub, col, bg in leaves:
        s.rect(x, 180, 96, 62, fill=bg, stroke=col, sw=1.6, rx=10)
        s.text(x + 48, 204, lbl, size=14, weight="700", fill=col, family=FONT_MATH)
        s.text(x + 48, 227, sub, size=9, fill=C_MUTED)
    s.text(565, 212, "計 5 群：", size=11, weight="700", fill=C_TEXT)
    s.text(565, 229, "可換 2 ＋ 非可換 3", size=10, fill=C_MUTED)
    write_svg("v1-c04-s07-fig-order12-tree.svg", s)


def fig_4_8_abelian() -> None:
    s = Svg("c04s08", 680, 260, "有限アーベル群の基本定理：位数 36 の分解")
    s.text(340, 24, "有限アーベル群の基本定理：例 |G| = 36 = 2² × 3² の全 4 型", size=14, weight="700")
    s.rect(40, 56, 600, 42, fill=C_DEF_BG, stroke=C_DEF, sw=1.5, rx=8)
    s.text(340, 77, "主成分分解： G  ≅  G(2) × G(3)    （|G(2)| = 4,  |G(3)| = 9）", size=13, weight="700", fill=C_DEF)
    rows = [
        (40, 114, "C₄ × C₉", "≅  C₃₆", "2=4, 3=9", C_THM, C_THM_BG),
        (352, 114, "C₄ × (C₃×C₃)", "≅  C₁₂ × C₃", "2=4, 3=3+3", C_DEF, C_DEF_BG),
        (40, 182, "(C₂×C₂) × C₉", "≅  C₁₈ × C₂", "2=2+2, 3=9", C_EX, C_EX_BG),
        (352, 182, "(C₂×C₂) × (C₃×C₃)", "≅  C₆ × C₆", "2=2+2, 3=3+3", C_REM, C_REM_BG),
    ]
    for x, y, elem, inv, part, col, bg in rows:
        s.rect(x, y, 288, 54, fill=bg, stroke=col, sw=1.6, rx=10)
        s.text(x + 144, y + 19, f"{elem}   {inv}", size=12, weight="700", fill=C_TEXT)
        s.text(x + 144, y + 39, f"分割: {part}", size=10, fill=col)
    write_svg("v1-c04-s08-fig-abelian-decomp.svg", s)


def fig_4_9_a5_simple() -> None:
    s = Svg("c04s09", 700, 260, "交代群 A5（位数 60）の共役類サイズと単純性")
    s.text(350, 24, "交代群 A₅（位数 60）の 5 つの共役類：1 を含む真の約数の和は作れない", size=14, weight="700")
    classes = [
        ("e", 1, C_EX, C_EX_BG),
        ("(12)(34)", 15, C_DEF, C_DEF_BG),
        ("(123)", 20, C_THM, C_THM_BG),
        ("5巡回 (A)", 12, C_REM, C_REM_BG),
        ("5巡回 (B)", 12, C_GAL, C_GAL_BG),
    ]
    # Proportional horizontal bar
    bx, by, bw, bh = 40, 72, 620, 62
    cur = bx
    for lbl, sz, col, bg in classes:
        w = bw * sz / 60
        s.rect(cur + 1, by, w - 2, bh, fill=bg, stroke=col, sw=1.8, rx=6)
        if w > 40:
            s.text(cur + w / 2, by + 22, str(sz), size=16, weight="700", fill=col)
            s.text(cur + w / 2, by + 44, lbl, size=9, fill=C_TEXT)
        else:
            s.text(cur + w / 2, by - 12, f"{lbl}:1", size=9, weight="700", fill=col)
        cur += w
    s.text(350, 154, "合計：1 + 15 + 20 + 12 + 12 = 60 = |A₅|", size=12, weight="700", fill=C_TEXT)
    s.rect(60, 178, 580, 60, fill=C_SUBTLE, stroke=C_BORDER, sw=1.2, rx=10)
    s.text(350, 198, "正規部分群 N ⊴ A₅ は e（サイズ 1）を含む共役類の和で、|N| は 60 の約数", size=11, fill=C_MUTED)
    s.text(350, 220, "1 を含む部分和 ∈ {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60}  ∩  60 の約数  =  {1, 60}！", size=11, weight="700", fill=C_GAL)
    write_svg("v1-c04-s09-fig-a5-simple.svg", s)


def fig_4_10_platonic() -> None:
    s = Svg("c04s10", 700, 260, "正多面体群（A4, S4, A5）の分類")
    s.text(350, 24, "SO(3) の有限部分群：3 つの正多面体回転群と極の位数 (e₁, e₂, e₃)", size=14, weight="700")
    cards = [
        (24, "正四面体群 T ≅ A₄", "|G| = 12", "(2, 3, 3)", "面4・辺6・頂点4", C_DEF, C_DEF_BG, 3),
        (252, "正六/八面体群 O ≅ S₄", "|G| = 24", "(2, 3, 4)", "立方体 ↔ 正八面体", C_THM, C_THM_BG, 4),
        (480, "正十二/二十面体群 I ≅ A₅", "|G| = 60", "(2, 3, 5)", "正十二 ↔ 正二十", C_GAL, C_GAL_BG, 5),
    ]
    for x, title, ordl, poles, dual, col, bg, sides in cards:
        s.rect(x, 52, 196, 174, fill=bg, stroke=col, sw=1.7, rx=12)
        s.text(x + 98, 74, title, size=11, weight="700", fill=col)
        # stylized polygon representing primary symmetry axis
        cx, cy, r = x + 98, 128, 30
        pts = [
            (cx + r * math.cos(math.radians(-90 + i * 360 / sides)),
             cy + r * math.sin(math.radians(-90 + i * 360 / sides)))
            for i in range(sides)
        ]
        s.polygon(pts, fill=C_SURFACE, stroke=col, sw=1.8)
        for px, py in pts:
            s.line(cx, cy, px, py, stroke=col, sw=0.8, dash="3,2")
        s.circle(cx, cy, 4, fill=col)
        s.text(x + 98, 178, f"{ordl}  ・  極 {poles}", size=11, weight="700", fill=C_TEXT)
        s.text(x + 98, 200, dual, size=10, fill=C_MUTED)
    s.text(350, 242, "その他に巡回群 Cₙ と二面体群 Dₙ を加えて、SO(3) の有限部分群を完全分類", size=11, fill=C_MUTED)
    write_svg("v1-c04-s10-fig-platonic.svg", s)


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    builders = [
        fig_1_1_maps,
        fig_1_2_quotient,
        fig_1_3_zorn,
        fig_1_4_cantor,
        fig_2_1_s3_cayley,
        fig_2_2_hierarchy,
        fig_2_3_s3_lattice,
        fig_2_4_cyclic_z6,
        fig_2_5_hom_ker_im,
        fig_2_6_lagrange,
        fig_2_7_double_cosets,
        fig_2_8_normal_quotient,
        fig_2_9_direct_prod,
        fig_2_10_iso,
        fig_3_1_resolvent,
        fig_3_2_cayley_embed,
        fig_3_3_inn_simple,
        fig_4_1_orbit_stab,
        fig_4_2_cycle_conj,
        fig_4_3_solvable,
        fig_4_4_pgroup,
        fig_4_5_sylow,
        fig_4_6_free_dihedral,
        fig_4_7_order12,
        fig_4_8_abelian,
        fig_4_9_a5_simple,
        fig_4_10_platonic,
    ]
    for fn in builders:
        fn()
    svgs = sorted(OUT_DIR.glob("*.svg"))
    print(f"Generated {len(svgs)} valid SVG diagrams in {OUT_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

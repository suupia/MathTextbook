#!/usr/bin/env python3
"""Generate 51 theme-aware vector SVG mathematical diagrams for MathTextbook Vol. 1 & Vol. 2.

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


# ---------------------------------------------------------------------------
# Volume 2 Chapter 1: 環論の基本 (7 diagrams)
# ---------------------------------------------------------------------------

def fig_v2_1_1_ring_ideal() -> None:
    s = Svg("v2c01s01", 700, 260, "環準同型と核イデアルの構造")
    s.text(350, 24, "環準同型 φ: R → S と核イデアル ker(φ) ⊴ R の吸収性", size=14, weight="700")
    s.rect(40, 56, 260, 166, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=14)
    s.text(170, 78, "環 R", size=14, weight="700", fill=C_DEF)
    s.ellipse(140, 148, 72, 48, fill=C_THM_BG, stroke=C_THM, sw=1.7)
    s.text(140, 136, "I = ker(φ)", size=12, weight="700", fill=C_THM)
    s.text(140, 158, "r ∈ R, a ∈ I ⇒ ra, ar ∈ I", size=10, fill=C_TEXT)
    s.circle(248, 128, 10, fill=C_SURFACE, stroke=C_DEF, sw=1.4)
    s.text(248, 128, "r", size=11, style="italic", family=FONT_MATH)
    s.arrow(238, 134, 198, 144, color=C_THM, sw=1.4, dash="3,2")
    s.text(246, 156, "吸収!", size=10, weight="700", fill=C_THM)
    s.rect(400, 56, 260, 166, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=14)
    s.text(530, 78, "環 S", size=14, weight="700", fill=C_EX)
    s.ellipse(530, 148, 86, 48, fill=C_SURFACE, stroke=C_EX, sw=1.4, dash="5,3")
    s.text(530, 128, "im(φ) ⊆ S（部分環）", size=11, weight="700", fill=C_EX)
    s.circle(530, 160, 13, fill=C_THM_BG, stroke=C_THM, sw=1.5)
    s.text(530, 160, "0ₛ", size=11, weight="700", fill=C_THM)
    s.arrow(304, 118, 396, 118, color=C_ACCENT, sw=2.0)
    s.text(350, 103, "φ(a+b), φ(ab), φ(1)=1", size=10, fill=C_ACCENT)
    s.arrow(212, 156, 514, 160, color=C_THM, sw=1.6, dash="4,3")
    s.text(350, 240, "核 ker(φ) は両側イデアル、像 im(φ) は部分環（φ が単射 ⟺ ker(φ) = {0}）", size=11, fill=C_MUTED)
    write_svg("v2-c01-s01-fig-ring-ideal.svg", s)


def fig_v2_1_2_ring_crt() -> None:
    s = Svg("v2c01s02", 700, 260, "環の第 1 準同型定理と中国剰余定理")
    s.text(350, 24, "第 1 準同型定理と中国剰余定理（I + J = R）", size=14, weight="700")
    # Left triangle: first iso thm
    s.rect(24, 52, 310, 184, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    s.text(179, 72, "第 1 準同型定理", size=12, weight="700", fill=C_DEF)
    s.rect(54, 96, 70, 36, fill=C_DEF_BG, stroke=C_DEF, sw=1.6, rx=8)
    s.text(89, 114, "R", size=15, weight="700", fill=C_DEF, family=FONT_MATH)
    s.rect(224, 96, 86, 36, fill=C_EX_BG, stroke=C_EX, sw=1.6, rx=8)
    s.text(267, 114, "im(φ)", size=13, weight="700", fill=C_EX, family=FONT_MATH)
    s.rect(54, 178, 112, 36, fill=C_THM_BG, stroke=C_THM, sw=1.6, rx=8)
    s.text(110, 196, "R / ker(φ)", size=13, weight="700", fill=C_THM, family=FONT_MATH)
    s.arrow(128, 114, 220, 114, color=C_ACCENT, sw=1.7)
    s.text(174, 100, "φ", size=12, style="italic", fill=C_ACCENT)
    s.arrow(89, 136, 89, 174, color=C_MUTED, sw=1.6)
    s.text(72, 155, "π", size=12, style="italic", fill=C_MUTED)
    s.arrow(168, 186, 250, 136, color=C_THM, sw=1.8)
    s.text(226, 172, "φ̄ (≅)", size=12, weight="700", fill=C_THM)
    # Right panel: CRT
    s.rect(360, 52, 316, 184, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    s.text(518, 72, "中国剰余定理（例：ℤ/6ℤ ≅ ℤ/2ℤ × ℤ/3ℤ）", size=11, weight="700", fill=C_GAL)
    s.rect(388, 96, 260, 34, fill=C_GAL_BG, stroke=C_GAL, sw=1.6, rx=8)
    s.text(518, 113, "R / (I ∩ J)   ≅   (R/I) × (R/J)", size=13, weight="700", fill=C_GAL)
    pairs = [("0", "(0,0)"), ("1", "(1,1)"), ("2", "(0,2)"), ("3", "(1,0)"), ("4", "(0,1)"), ("5", "(1,2)")]
    for i, (a, b) in enumerate(pairs):
        cx = 400 + i * 47
        s.rect(cx - 20, 152, 40, 26, fill=C_SURFACE, stroke=C_BORDER, sw=1.2, rx=5)
        s.text(cx, 165, a, size=11, weight="700")
        s.arrow(cx, 180, cx, 196, color=C_GAL, sw=1.2, mname="c")
        s.rect(cx - 20, 198, 40, 26, fill=C_DEF_BG, stroke=C_DEF, sw=1.2, rx=5)
        s.text(cx, 211, b, size=10, fill=C_DEF)
    write_svg("v2-c01-s02-fig-ring-crt.svg", s)


def fig_v2_1_3_dual_deriv() -> None:
    s = Svg("v2c01s03", 700, 250, "双対数環 R[ε]/(ε²) と形式的微分")
    s.text(350, 24, "双対数環 R[ε]/(ε²)（ε² = 0）は微分の情報を代数化する", size=14, weight="700")
    s.rect(40, 62, 190, 146, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=12)
    s.text(135, 90, "多項式 f(x)", size=13, weight="700", fill=C_DEF)
    s.text(135, 126, "x ↦ a + ε を代入", size=12, fill=C_TEXT)
    s.rect(62, 148, 146, 38, fill=C_SURFACE, stroke=C_DEF, sw=1.2, rx=8)
    s.text(135, 167, "ε² = 0 で 2 次以上が消滅", size=10, fill=C_DEF)
    s.arrow(234, 134, 286, 134, color=C_ACCENT, sw=2.2)
    s.rect(290, 62, 370, 146, fill=C_THM_BG, stroke=C_THM, sw=1.7, rx=12)
    s.text(475, 92, "f(a + ε)  =  f(a)  +  f'(a) · ε", size=18, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(318, 126, 146, 56, fill=C_EX_BG, stroke=C_EX, sw=1.5, rx=8)
    s.text(391, 145, "定数項：f(a)", size=12, weight="700", fill=C_EX)
    s.text(391, 166, "値（環準同型 φ）", size=10, fill=C_MUTED)
    s.rect(486, 126, 146, 56, fill=C_REM_BG, stroke=C_REM, sw=1.5, rx=8)
    s.text(559, 145, "ε の係数：f'(a)", size=12, weight="700", fill=C_REM)
    s.text(559, 166, "ライプニッツ則を満たす", size=10, fill=C_MUTED)
    s.text(350, 228, "幾何学的には「点 a の無限小 1 次近傍（接ベクトル）」を表す（第3巻・スキーム論へ）", size=11, fill=C_MUTED)
    write_svg("v2-c01-s03-fig-dual-deriv.svg", s)


def fig_v2_1_4_prime_max() -> None:
    s = Svg("v2c01s04", 700, 260, "イデアルの性質と商環の対応")
    s.text(350, 24, "可換環 R のイデアルと商環 R/I の完全対応", size=14, weight="700")
    rows = [
        (56, "極大イデアル  𝔪", "R / 𝔪  は体 (Field)", "例：ℤ の (p),  ℂ[x] の (x - a)", C_GAL, C_GAL_BG),
        (124, "素イデアル  𝔭", "R / 𝔭  は整域 (Domain)", "例：ℤ の (0), (p),  ℤ[x] の (x)", C_THM, C_THM_BG),
        (192, "真のイデアル  I ⊂ R", "R / I  は非零可換環", "例：ℤ の (6)（零因子あり）", C_DEF, C_DEF_BG),
    ]
    for y, left, right, ex, col, bg in rows:
        s.rect(36, y, 188, 48, fill=bg, stroke=col, sw=1.7, rx=10)
        s.text(130, y + 24, left, size=12, weight="700", fill=col)
        s.arrow(228, y + 24, 274, y + 24, color=col, sw=1.8, mname="bi")
        s.arrow(274, y + 24, 228, y + 24, color=col, sw=1.8, mname="bi2")
        s.rect(278, y, 198, 48, fill=C_SURFACE, stroke=col, sw=1.6, rx=10)
        s.text(377, y + 24, right, size=12, weight="700", fill=C_TEXT)
        s.rect(490, y, 176, 48, fill=C_SUBTLE, stroke=C_BORDER, sw=1.2, rx=10)
        s.text(578, y + 24, ex, size=10, fill=C_MUTED)
    s.text(130, 114, "⇓（常に）", size=11, weight="700", fill=C_MUTED)
    s.text(130, 182, "⇓（常に）", size=11, weight="700", fill=C_MUTED)
    s.text(377, 114, "⇓（体は整域）", size=10, fill=C_MUTED)
    s.text(377, 182, "⇓（整域は非零）", size=10, fill=C_MUTED)
    write_svg("v2-c01-s04-fig-prime-max.svg", s)


def fig_v2_1_5_localization() -> None:
    s = Svg("v2c01s05", 700, 250, "局所化 S⁻¹R の普遍性の可換図式")
    s.text(350, 24, "局所化 S⁻¹R の普遍性：S の元を可逆化する最も自由な環", size=14, weight="700")
    s.rect(90, 68, 130, 50, fill=C_DEF_BG, stroke=C_DEF, sw=1.8, rx=10)
    s.text(155, 93, "R", size=18, weight="700", fill=C_DEF, family=FONT_MATH)
    s.rect(310, 68, 150, 50, fill=C_THM_BG, stroke=C_THM, sw=1.8, rx=10)
    s.text(385, 93, "S⁻¹R", size=16, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(90, 168, 130, 50, fill=C_EX_BG, stroke=C_EX, sw=1.8, rx=10)
    s.text(155, 193, "T", size=18, weight="700", fill=C_EX, family=FONT_MATH)
    s.arrow(224, 93, 306, 93, color=C_DEF, sw=1.9)
    s.text(265, 78, "ι : r ↦ r/1", size=11, fill=C_DEF)
    s.arrow(155, 122, 155, 164, color=C_EX, sw=1.9)
    s.text(114, 143, "φ (φ(S)⊆Tˣ)", size=10, fill=C_EX)
    s.arrow(342, 122, 224, 184, color=C_GAL, sw=2.0, dash="5,3")
    s.text(310, 166, "∃! φ̃ (r/s ↦ φ(r)φ(s)⁻¹)", size=11, weight="700", fill=C_GAL)
    s.rect(490, 68, 182, 150, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    s.text(581, 90, "重要例", size=12, weight="700", fill=C_TEXT)
    s.text(581, 120, "S = R\\{0} ⇒ Frac(R)", size=11, fill=C_DEF)
    s.text(581, 144, "例：ℤ → ℚ", size=10, fill=C_MUTED)
    s.text(581, 174, "S = R\\𝔭 ⇒ R_𝔭（局所環）", size=11, fill=C_THM)
    s.text(581, 198, "例：ℤ_(p)（極大 (p) のみ）", size=10, fill=C_MUTED)
    write_svg("v2-c01-s05-fig-localization.svg", s)


def fig_v2_1_6_ed_pid_ufd() -> None:
    s = Svg("v2c01s06", 700, 260, "整域の階層：体 ⊂ ED ⊂ PID ⊂ UFD ⊂ 整域")
    s.text(350, 24, "可換整域の 5 段階包含階層（すべて真包含）", size=14, weight="700")
    boxes = [
        (26, 48, 648, 196, "整域 (Integral Domain)", "例：ℤ[√−5]  （6 = 2·3 = (1+√−5)(1−√−5)）", C_MUTED, C_SUBTLE),
        (46, 80, 520, 150, "UFD（一意分解整域）", "例：ℤ[x],  K[x, y]", C_DEF, C_DEF_BG),
        (66, 112, 400, 104, "PID（単項イデアル整域）", "例：ℤ[(1+√−19)/2]", C_THM, C_THM_BG),
        (86, 144, 280, 58, "ED（ユークリッド整域）", "例：ℤ,  K[x],  ℤ[i]", C_EX, C_EX_BG),
        (106, 172, 110, 22, "体 (Field)", "", C_GAL, C_GAL_BG),
    ]
    for x, y, w, h, lbl, ex, col, bg in boxes:
        s.rect(x, y, w, h, fill=bg, stroke=col, sw=1.7, rx=10)
        if ex:
            s.text(x + 12, y + 16, lbl, size=11, weight="700", fill=col, anchor="start")
            s.text(x + w - 12, y + 16, ex, size=10, fill=C_MUTED, anchor="end")
        else:
            s.text(x + w / 2, y + h / 2, lbl, size=11, weight="700", fill=col)
    s.text(566, 192, "ℚ, ℝ, ℂ, 𝔽_p", size=10, fill=C_GAL)
    write_svg("v2-c01-s06-fig-ed-pid-ufd.svg", s)


def fig_v2_1_7_noether_artin() -> None:
    s = Svg("v2c01s07", 700, 250, "昇鎖条件（ネーター）と降鎖条件（アルティン）")
    s.text(350, 24, "ネーター環（ACC）とアルティン環（DCC）の対比", size=14, weight="700")
    s.rect(36, 56, 300, 162, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=12)
    s.text(186, 80, "ネーター環（昇鎖条件 ACC）", size=13, weight="700", fill=C_DEF)
    s.text(186, 112, "I₁ ⊆ I₂ ⊆ I₃ ⊆ ⋯", size=14, weight="700", family=FONT_MATH)
    s.arrow(186, 128, 186, 152, color=C_DEF, sw=1.8)
    s.text(186, 166, "∃n,  Iₙ = Iₙ₊₁ = ⋯ （必ず停止）", size=12, weight="700", fill=C_DEF)
    s.text(186, 194, "⟺ 全イデアルが有限生成", size=11, fill=C_MUTED)
    s.rect(364, 56, 300, 162, fill=C_THM_BG, stroke=C_THM, sw=1.7, rx=12)
    s.text(514, 80, "アルティン環（降鎖条件 DCC）", size=13, weight="700", fill=C_THM)
    s.text(514, 112, "I₁ ⊇ I₂ ⊇ I₃ ⊇ ⋯", size=14, weight="700", family=FONT_MATH)
    s.arrow(514, 128, 514, 152, color=C_THM, sw=1.8)
    s.text(514, 166, "∃n,  Iₙ = Iₙ₊₁ = ⋯ （必ず停止）", size=12, weight="700", fill=C_THM)
    s.text(514, 194, "アルティン整域 ⟺ 体（ℤ は違う！）", size=11, fill=C_MUTED)
    s.text(350, 234, "ホプキンス–レヴィツキ：アルティン環 ⇒ ネーター環（さらに次元 0）", size=11, fill=C_GAL, weight="700")
    write_svg("v2-c01-s07-fig-noether-artin.svg", s)


# ---------------------------------------------------------------------------
# Volume 2 Chapter 2: 環上の加群 (5 diagrams)
# ---------------------------------------------------------------------------

def fig_v2_2_1_module_iso() -> None:
    s = Svg("v2c02s01", 700, 250, "加群の第 1 準同型定理と統一的視点")
    s.text(350, 24, "環 R 上の加群：ベクトル空間・アーベル群・イデアルの統一", size=14, weight="700")
    cards = [
        (30, "R = 体 K", "K-ベクトル空間", "線形代数", C_DEF, C_DEF_BG),
        (252, "R = ℤ", "アーベル群", "第1巻 4.8 節", C_EX, C_EX_BG),
        (474, "R = K[x]", "K-線形空間 + 自己準同型", "ジョルダン標準形", C_THM, C_THM_BG),
    ]
    for x, r, m, app, col, bg in cards:
        s.rect(x, 54, 196, 82, fill=bg, stroke=col, sw=1.6, rx=10)
        s.text(x + 98, 76, r, size=12, weight="700", fill=col)
        s.text(x + 98, 100, m, size=11, weight="700", fill=C_TEXT)
        s.text(x + 98, 120, f"→ {app}", size=10, fill=C_MUTED)
    s.rect(120, 158, 460, 72, fill=C_SUBTLE, stroke=C_ACCENT, sw=1.6, rx=12)
    s.text(350, 180, "加群の第 1 準同型定理（φ : M → N）", size=12, weight="700", fill=C_ACCENT)
    s.text(350, 206, "M / ker(φ)   ≅   im(φ)   ⊆   N   （すべての R-加群で成立）", size=13, weight="700", family=FONT_MATH)
    write_svg("v2-c02-s01-fig-module-iso.svg", s)


def fig_v2_2_2_free_det() -> None:
    s = Svg("v2c02s02", 700, 250, "自由加群の普遍性と表現行列")
    s.text(350, 24, "自由加群 Rⁿ の普遍性と線形写像の行列表示", size=14, weight="700")
    s.rect(40, 62, 260, 150, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=12)
    s.text(170, 86, "自由加群 Rⁿ の基底", size=13, weight="700", fill=C_DEF)
    s.text(170, 120, "e₁, e₂, …, eₙ", size=16, weight="700", family=FONT_MATH)
    s.text(170, 156, "任意の m₁, …, mₙ ∈ M に対し", size=11, fill=C_TEXT)
    s.text(170, 180, "∃! f : Rⁿ → M,  f(eᵢ) = mᵢ", size=12, weight="700", fill=C_DEF)
    s.arrow(304, 137, 356, 137, color=C_ACCENT, sw=2.0)
    s.rect(360, 62, 300, 150, fill=C_THM_BG, stroke=C_THM, sw=1.7, rx=12)
    s.text(510, 86, "表現行列 A = (aᵢⱼ) ∈ Mₘ×ₙ(R)", size=12, weight="700", fill=C_THM)
    s.text(510, 122, "f(eⱼ) = ∑ᵢ aᵢⱼ e'ᵢ", size=15, weight="700", family=FONT_MATH)
    s.rect(388, 148, 244, 46, fill=C_SURFACE, stroke=C_THM, sw=1.3, rx=8)
    s.text(510, 165, "det(AB) = det(A) det(B)", size=12, weight="700", fill=C_THM)
    s.text(510, 183, "A 可逆 ⟺ det(A) ∈ Rˣ", size=10, fill=C_MUTED)
    s.text(350, 232, "可換環では Rᵐ ≅ Rⁿ ⇒ m = n（不変基底数、IBN）が成立", size=11, fill=C_MUTED)
    write_svg("v2-c02-s02-fig-free-det.svg", s)


def fig_v2_2_3_ses_split() -> None:
    s = Svg("v2c02s03", 700, 250, "短完全系列と分裂補題")
    s.text(350, 24, "短完全系列 0 → A → B → C → 0 と分裂補題", size=14, weight="700")
    nodes = [(68, "0"), (188, "A"), (350, "B"), (512, "C"), (632, "0")]
    for cx, lbl in nodes:
        col = C_DEF if lbl == "A" else C_THM if lbl == "B" else C_EX if lbl == "C" else C_MUTED
        bg = C_DEF_BG if lbl == "A" else C_THM_BG if lbl == "B" else C_EX_BG if lbl == "C" else C_SUBTLE
        s.circle(cx, 108, 26, fill=bg, stroke=col, sw=1.8)
        s.text(cx, 108, lbl, size=15, weight="700", fill=col, family=FONT_MATH)
    s.arrow(96, 108, 160, 108, color=C_MUTED, sw=1.7)
    s.arrow(216, 108, 322, 108, color=C_DEF, sw=1.9)
    s.text(269, 92, "f（単射）", size=11, fill=C_DEF)
    s.arrow(378, 108, 484, 108, color=C_EX, sw=1.9)
    s.text(431, 92, "g（全射）", size=11, fill=C_EX)
    s.arrow(540, 108, 604, 108, color=C_MUTED, sw=1.7)
    # section & retraction arcs
    s.path("M 498 84 Q 431 44 364 84", stroke=C_GAL, sw=1.6, dash="4,3", arrow_end=s.marker("sec", C_GAL))
    s.text(431, 56, "s : g∘s = id_C", size=10, weight="700", fill=C_GAL)
    s.path("M 336 132 Q 269 170 202 132", stroke=C_REM, sw=1.6, dash="4,3", arrow_end=s.marker("ret", C_REM))
    s.text(269, 162, "r : r∘f = id_A", size=10, weight="700", fill=C_REM)
    s.rect(90, 186, 520, 46, fill=C_THM_BG, stroke=C_THM, sw=1.5, rx=10)
    s.text(350, 209, "im(f) = ker(g)   ／   右切断 s または左引き込み r が存在 ⟺  B ≅ A ⊕ C", size=12, weight="700", fill=C_THM)
    write_svg("v2-c02-s03-fig-ses-split.svg", s)


def fig_v2_2_4_tensor_adj() -> None:
    s = Svg("v2c02s04", 700, 250, "テンソル積の普遍性と Tensor–Hom 随伴")
    s.text(350, 24, "テンソル積 M ⊗_R N の普遍性と Tensor–Hom 随伴", size=14, weight="700")
    s.rect(50, 66, 150, 48, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=10)
    s.text(125, 90, "M × N", size=15, weight="700", fill=C_DEF, family=FONT_MATH)
    s.rect(284, 66, 160, 48, fill=C_THM_BG, stroke=C_THM, sw=1.7, rx=10)
    s.text(364, 90, "M ⊗_R N", size=15, weight="700", fill=C_THM, family=FONT_MATH)
    s.rect(50, 168, 150, 48, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=10)
    s.text(125, 192, "P", size=16, weight="700", fill=C_EX, family=FONT_MATH)
    s.arrow(204, 90, 280, 90, color=C_DEF, sw=1.8)
    s.text(242, 75, "双線形", size=10, fill=C_DEF)
    s.arrow(125, 118, 125, 164, color=C_EX, sw=1.8)
    s.text(84, 141, "任意の双線形 B", size=10, fill=C_EX)
    s.arrow(320, 118, 204, 184, color=C_GAL, sw=1.9, dash="5,3")
    s.text(294, 166, "∃! f̃（R-線形）", size=11, weight="700", fill=C_GAL)
    s.rect(476, 66, 194, 150, fill=C_CAT_BG, stroke=C_CAT, sw=1.6, rx=12)
    s.text(573, 92, "Tensor–Hom 随伴", size=12, weight="700", fill=C_CAT)
    s.text(573, 126, "Hom(M ⊗ N, P)", size=12, weight="700", family=FONT_MATH)
    s.text(573, 148, "≅", size=16, weight="700", fill=C_CAT)
    s.text(573, 170, "Hom(M, Hom(N, P))", size=12, weight="700", family=FONT_MATH)
    s.text(573, 196, "（第3巻・ホモロジー代数）", size=9, fill=C_MUTED)
    write_svg("v2-c02-s04-fig-tensor-adj.svg", s)


def fig_v2_2_5_pid_mod() -> None:
    s = Svg("v2c02s05", 700, 250, "PID 上の有限生成加群の構造分解")
    s.text(350, 24, "PID R 上の有限生成加群の構造定理", size=14, weight="700")
    s.rect(240, 52, 220, 44, fill=C_DEF_BG, stroke=C_DEF, sw=1.8, rx=10)
    s.text(350, 74, "M  ≅  Rʳ  ⊕  T(M)", size=15, weight="700", fill=C_DEF, family=FONT_MATH)
    s.arrow(290, 98, 170, 128, color=C_EX, sw=1.7)
    s.arrow(410, 98, 530, 128, color=C_THM, sw=1.7)
    s.rect(40, 130, 260, 74, fill=C_EX_BG, stroke=C_EX, sw=1.6, rx=10)
    s.text(170, 152, "自由部分  Rʳ", size=13, weight="700", fill=C_EX)
    s.text(170, 178, "階数（rank）r は一意", size=11, fill=C_MUTED)
    s.rect(356, 130, 304, 74, fill=C_THM_BG, stroke=C_THM, sw=1.6, rx=10)
    s.text(508, 152, "捩れ部分  T(M) ≅ ⨁ R/(pᵢ^{eᵢ})", size=12, weight="700", fill=C_THM)
    s.text(508, 178, "R = ℤ → 有限アーベル群 ／ R = K[x] → ジョルダン", size=10, fill=C_MUTED)
    s.text(350, 228, "単因子形：M ≅ Rʳ ⊕ R/(d₁) ⊕ ⋯ ⊕ R/(dₛ)   （d₁ ∣ d₂ ∣ ⋯ ∣ dₛ）", size=11, fill=C_TEXT, weight="700")
    write_svg("v2-c02-s05-fig-pid-mod.svg", s)


# ---------------------------------------------------------------------------
# Volume 2 Chapter 3: 体論の基本 (5 diagrams)
# ---------------------------------------------------------------------------

def fig_v2_3_1_tower_law() -> None:
    s = Svg("v2c03s01", 700, 260, "体の拡大の塔と拡大次数の乗法性")
    s.text(350, 24, "塔の公式：[M : K] = [M : L] · [L : K]", size=14, weight="700")
    # Left tower
    nodes = [(200, 72, "M = ℚ(√2, √3)", C_GAL, C_GAL_BG), (200, 146, "L = ℚ(√2)", C_THM, C_THM_BG), (200, 218, "K = ℚ", C_DEF, C_DEF_BG)]
    for cx, cy, lbl, col, bg in nodes:
        s.rect(cx - 110, cy - 22, 220, 44, fill=bg, stroke=col, sw=1.8, rx=10)
        s.text(cx, cy, lbl, size=13, weight="700", fill=col, family=FONT_MATH)
    s.line(200, 94, 200, 124, stroke=C_MUTED, sw=2.0)
    s.line(200, 168, 200, 196, stroke=C_MUTED, sw=2.0)
    s.text(142, 109, "[M : L] = 2", size=11, weight="700", fill=C_GAL, anchor="end")
    s.text(142, 182, "[L : K] = 2", size=11, weight="700", fill=C_THM, anchor="end")
    s.path("M 322 72 L 348 72 L 348 218 L 322 218", stroke=C_ACCENT, sw=1.8)
    s.text(364, 146, "[M : K] = 2 × 2 = 4", size=12, weight="700", fill=C_ACCENT, anchor="start")
    s.rect(400, 76, 268, 140, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    s.text(534, 104, "K-基底の積が M の基底", size=12, weight="700", fill=C_TEXT)
    s.text(534, 136, "{1, √2}  ×  {1, √3}", size=14, weight="700", fill=C_THM, family=FONT_MATH)
    s.text(534, 166, "=  {1, √2, √3, √6}", size=14, weight="700", fill=C_GAL, family=FONT_MATH)
    s.text(534, 194, "作図不能性（4.4 節）の最強の武器", size=10, fill=C_MUTED)
    write_svg("v2-c03-s01-fig-tower-law.svg", s)


def fig_v2_3_2_splitting() -> None:
    s = Svg("v2c03s02", 700, 250, "クロネッカーの定理から分解体・代数閉包へ")
    s.text(350, 24, "クロネッカーの定理 → 分解体 → 代数閉包の構成", size=14, weight="700")
    steps = [
        (30, "1. クロネッカー", "K[x]/(f(x))", "1 つの根 α を添加", C_DEF, C_DEF_BG),
        (252, "2. 分解体", "K(α₁, …, αₙ)", "f が 1 次式の積に分解", C_THM, C_THM_BG),
        (474, "3. 代数閉包 K̄", "ツォルンの補題", "すべての多項式が分解", C_GAL, C_GAL_BG),
    ]
    for i, (x, title, body, sub, col, bg) in enumerate(steps):
        s.rect(x, 64, 196, 128, fill=bg, stroke=col, sw=1.8, rx=12)
        s.text(x + 98, 90, title, size=12, weight="700", fill=col)
        s.text(x + 98, 128, body, size=15, weight="700", family=FONT_MATH)
        s.text(x + 98, 164, sub, size=10, fill=C_MUTED)
        if i < 2:
            s.arrow(x + 200, 128, x + 220, 128, color=C_ACCENT, sw=2.2)
    s.text(350, 224, "例：x³ − 2 ∈ ℚ[x] の最小分解体は ℚ(∛2, ω)（拡大次数 6、ℚ(∛2) では根が 1 つだけ）", size=11, fill=C_MUTED)
    write_svg("v2-c03-s02-fig-splitting.svg", s)


def fig_v2_3_3_primitive() -> None:
    s = Svg("v2c03s03", 700, 250, "原始元定理：禁止直線（有限個）を回避する")
    s.text(350, 24, "原始元定理：K(α, β) = K(α + cβ)（無限体では禁止の c は有限個）", size=14, weight="700")
    s.rect(40, 56, 360, 158, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    # Show a line of c values with a few forbidden red points
    s.line(70, 136, 370, 136, stroke=C_DEF, sw=3.0)
    s.text(220, 102, "基礎体 K の元 c（無限個）", size=12, weight="700", fill=C_DEF)
    for px in [120, 196, 286]:
        s.circle(px, 136, 7, fill=C_GAL_BG, stroke=C_GAL, sw=2.0)
        s.text(px, 162, "禁止", size=9, weight="700", fill=C_GAL)
    s.circle(244, 136, 8, fill=C_EX_BG, stroke=C_EX, sw=2.2)
    s.text(244, 184, "良い c を選択！", size=10, weight="700", fill=C_EX)
    s.rect(424, 56, 240, 158, fill=C_EX_BG, stroke=C_EX, sw=1.6, rx=12)
    s.text(544, 86, "例：ℚ(√2, √3)", size=13, weight="700", fill=C_EX)
    s.text(544, 120, "c = 1 → γ = √2 + √3", size=12, weight="700", family=FONT_MATH)
    s.text(544, 152, "γ³ − 5γ = 2√2 ∈ ℚ(γ)", size=11, fill=C_TEXT)
    s.text(544, 180, "∴ ℚ(√2, √3) = ℚ(√2 + √3)", size=11, weight="700", fill=C_EX)
    s.text(350, 232, "禁止条件：c = (αᵢ − α)/(β − βⱼ)  （有限個）  ／  有限体は乗法群が巡回群なので単拡大", size=11, fill=C_MUTED)
    write_svg("v2-c03-s03-fig-primitive.svg", s)


def fig_v2_3_4_normal_ext() -> None:
    s = Svg("v2c03s04", 700, 250, "正規拡大と非正規拡大の幾何学的イメージ")
    s.text(350, 24, "正規拡大 vs 非正規拡大：共役な根をすべて含むか？", size=14, weight="700")
    # Non-normal
    s.rect(36, 54, 300, 168, fill=C_GAL_BG, stroke=C_GAL, sw=1.7, rx=12)
    s.text(186, 78, "非正規：ℚ(∛2) / ℚ", size=13, weight="700", fill=C_GAL)
    s.circle(186, 138, 46, fill=C_SURFACE, stroke=C_GAL, sw=1.6, dash="4,3")
    s.circle(232, 138, 6, fill=C_EX)
    s.text(254, 138, "∛2 ∈", size=11, weight="700", fill=C_EX, anchor="start")
    s.circle(163, 98, 6, fill=C_GAL)
    s.text(112, 98, "ω∛2 ∉", size=11, weight="700", fill=C_GAL)
    s.circle(163, 178, 6, fill=C_GAL)
    s.text(112, 178, "ω²∛2 ∉", size=11, weight="700", fill=C_GAL)
    s.text(186, 206, "1 根だけ入り、2 根が外にある", size=10, fill=C_MUTED)
    # Normal
    s.rect(364, 54, 300, 168, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=12)
    s.text(514, 78, "正規：ℚ(∛2, ω) / ℚ", size=13, weight="700", fill=C_EX)
    s.circle(514, 138, 52, fill=C_SURFACE, stroke=C_EX, sw=1.8)
    for ang, lbl in [(0, "∛2"), (120, "ω∛2"), (240, "ω²∛2")]:
        px = 514 + 34 * math.cos(math.radians(ang))
        py = 138 + 34 * math.sin(math.radians(ang))
        s.circle(px, py, 6, fill=C_EX)
        s.text(px + (22 if ang == 0 else -20), py + (0 if ang == 0 else -12 if ang == 240 else 12), lbl, size=10, weight="700", fill=C_EX)
    s.text(514, 206, "すべての共役根が体の中にそろう（分解体）", size=10, fill=C_MUTED)
    write_svg("v2-c03-s04-fig-normal-ext.svg", s)


def fig_v2_3_5_finite_field() -> None:
    s = Svg("v2c03s05", 700, 260, "有限体 𝔽_(p^6) の部分体束とガロア群 C₆")
    s.text(350, 24, "有限体 𝔽_{p⁶} の部分体束：包含 𝔽_{pᵈ} ⊆ 𝔽_{pⁿ} ⟺ d ∣ n", size=14, weight="700")
    pos = {
        "6": (210, 72, "𝔽_{p⁶}", C_GAL, C_GAL_BG),
        "2": (110, 144, "𝔽_{p²}", C_THM, C_THM_BG),
        "3": (310, 144, "𝔽_{p³}", C_THM, C_THM_BG),
        "1": (210, 214, "𝔽_p", C_DEF, C_DEF_BG),
    }
    edges = [("6", "2", "3"), ("6", "3", "2"), ("2", "1", "2"), ("3", "1", "3")]
    for a, b, deg in edges:
        x1, y1 = pos[a][0], pos[a][1]
        x2, y2 = pos[b][0], pos[b][1]
        s.line(x1, y1 + 18, x2, y2 - 18, stroke=C_MUTED, sw=1.8)
        s.text((x1 + x2) / 2 + (14 if x2 > x1 else -14), (y1 + y2) / 2, deg, size=11, weight="700", fill=C_MUTED)
    for k, (cx, cy, lbl, col, bg) in pos.items():
        s.rect(cx - 46, cy - 20, 92, 40, fill=bg, stroke=col, sw=1.8, rx=10)
        s.text(cx, cy, lbl, size=13, weight="700", fill=col, family=FONT_MATH)
    s.rect(420, 62, 246, 162, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    s.text(543, 88, "ガロア群 Gal(𝔽_{pⁿ}/𝔽_p) ≅ Cₙ", size=12, weight="700", fill=C_ACCENT)
    s.text(543, 124, "生成元：フロベニウス写像", size=11, fill=C_TEXT)
    s.text(543, 152, "F(x) = xᵖ", size=18, weight="700", fill=C_ACCENT, family=FONT_MATH)
    s.text(543, 186, "乗法群 𝔽_qˣ は必ず巡回群", size=11, weight="700", fill=C_EX)
    s.text(543, 206, "約数束 6 = 2 × 3 と完全一致", size=10, fill=C_MUTED)
    write_svg("v2-c03-s05-fig-finite-field.svg", s)


# ---------------------------------------------------------------------------
# Volume 2 Chapter 4: ガロア理論 (7 diagrams)
# ---------------------------------------------------------------------------

def fig_v2_4_1_galois_ft() -> None:
    s = Svg("v2c04s01", 700, 290, "ℚ(∛2, ω)/ℚ の中間体束と S₃ の部分群束の反転対応")
    s.text(350, 24, "ガロア理論の基本定理：ℚ(∛2, ω)/ℚ の中間体 ⟷ S₃ の部分群（包含反転）", size=13, weight="700")
    # Left: intermediate fields
    s.text(175, 50, "中間体束（包含 ↑）", size=11, weight="700", fill=C_DEF)
    fpos = {
        "L": (175, 84, "ℚ(∛2, ω)", C_GAL, C_GAL_BG),
        "M0": (70, 166, "ℚ(ω) ★", C_EX, C_EX_BG),
        "M1": (150, 166, "ℚ(∛2)", C_DEF, C_DEF_BG),
        "M2": (230, 166, "ℚ(ω∛2)", C_DEF, C_DEF_BG),
        "M3": (310, 166, "ℚ(ω²∛2)", C_DEF, C_DEF_BG),
        "K": (175, 246, "ℚ ★", C_THM, C_THM_BG),
    }
    for m in ["M0", "M1", "M2", "M3"]:
        s.line(fpos["L"][0], fpos["L"][1] + 16, fpos[m][0], fpos[m][1] - 16, stroke=C_MUTED, sw=1.4)
        s.line(fpos[m][0], fpos[m][1] + 16, fpos["K"][0], fpos["K"][1] - 16, stroke=C_MUTED, sw=1.4)
    for k, (cx, cy, lbl, col, bg) in fpos.items():
        w = 88 if k == "L" else 68
        s.rect(cx - w / 2, cy - 16, w, 32, fill=bg, stroke=col, sw=1.5, rx=7)
        s.text(cx, cy, lbl, size=10, weight="700", fill=col)
    # Right: subgroups (inverted!)
    s.text(525, 50, "S₃ の部分群束（包含 ↓）", size=11, weight="700", fill=C_THM)
    gpos = {
        "e": (525, 84, "{e}", C_GAL, C_GAL_BG),
        "A3": (420, 166, "A₃ ⊴ ★", C_EX, C_EX_BG),
        "H1": (500, 166, "⟨τ⟩", C_THM, C_THM_BG),
        "H2": (580, 166, "⟨στ⟩", C_THM, C_THM_BG),
        "H3": (654, 166, "⟨σ²τ⟩", C_THM, C_THM_BG),
        "S3": (525, 246, "S₃ ⊴ ★", C_THM, C_THM_BG),
    }
    for h in ["A3", "H1", "H2", "H3"]:
        s.line(gpos["e"][0], gpos["e"][1] + 16, gpos[h][0], gpos[h][1] - 16, stroke=C_MUTED, sw=1.4)
        s.line(gpos[h][0], gpos[h][1] + 16, gpos["S3"][0], gpos["S3"][1] - 16, stroke=C_MUTED, sw=1.4)
    for k, (cx, cy, lbl, col, bg) in gpos.items():
        w = 64
        s.rect(cx - w / 2, cy - 16, w, 32, fill=bg, stroke=col, sw=1.5, rx=7)
        s.text(cx, cy, lbl, size=10, weight="700", fill=col)
    # middle correspondence arrows
    s.arrow(300, 84, 410, 84, color=C_ACCENT, sw=1.4, dash="3,3")
    s.arrow(300, 246, 410, 246, color=C_ACCENT, sw=1.4, dash="3,3")
    s.text(350, 274, "★印：ℚ 上正規拡大 ⟺ S₃ の正規部分群（Gal(ℚ(ω)/ℚ) ≅ S₃/A₃ ≅ C₂）", size=10, weight="700", fill=C_EX)
    write_svg("v2-c04-s01-fig-galois-ft.svg", s)


def fig_v2_4_2_cubic_quartic() -> None:
    s = Svg("v2c04s02", 700, 250, "既約 3 次・4 次多項式のガロア群判定フロー")
    s.text(350, 24, "判別式 D = Δ² による既約 3 次多項式 f(x) のガロア群判定", size=14, weight="700")
    s.rect(210, 52, 280, 44, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=10)
    s.text(350, 74, "既約 3 次多項式  f(x)  （char ≠ 2）", size=12, weight="700", fill=C_DEF)
    s.arrow(350, 98, 350, 122, color=C_MUTED, sw=1.8)
    s.rect(200, 124, 300, 38, fill=C_THM_BG, stroke=C_THM, sw=1.6, rx=18)
    s.text(350, 143, "判別式 D = −4p³ − 27q² は平方数か？", size=12, weight="700", fill=C_THM)
    s.arrow(260, 164, 175, 190, color=C_EX, sw=1.8)
    s.text(196, 172, "YES", size=10, weight="700", fill=C_EX)
    s.arrow(440, 164, 525, 190, color=C_GAL, sw=1.8)
    s.text(504, 172, "NO", size=10, weight="700", fill=C_GAL)
    s.rect(50, 192, 250, 46, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=10)
    s.text(175, 209, "G  ≅  A₃  ≅  C₃", size=13, weight="700", fill=C_EX)
    s.text(175, 227, "例：x³ − 3x + 1（D = 81 = 9²）", size=9, fill=C_MUTED)
    s.rect(400, 192, 250, 46, fill=C_GAL_BG, stroke=C_GAL, sw=1.7, rx=10)
    s.text(525, 209, "G  ≅  S₃ （位数 6）", size=13, weight="700", fill=C_GAL)
    s.text(525, 227, "例：x³ − 2（D = −108 ∉ (ℚˣ)²）", size=9, fill=C_MUTED)
    write_svg("v2-c04-s02-fig-cubic-quartic.svg", s)


def fig_v2_4_3_natural_irrat() -> None:
    s = Svg("v2c04s03", 700, 260, "推進定理の平行四辺形と円分体 ℚ(ζ₅)")
    s.text(350, 24, "推進定理の平行四辺形と円分拡大 Gal(K(ζₙ)/K) ↪ (ℤ/nℤ)ˣ", size=13, weight="700")
    # Diamond
    dpos = {
        "LM": (180, 74, "LM", C_GAL, C_GAL_BG),
        "L": (90, 146, "L（K上ガロア）", C_DEF, C_DEF_BG),
        "M": (270, 146, "M", C_EX, C_EX_BG),
        "Cap": (180, 218, "L ∩ M", C_THM, C_THM_BG),
    }
    s.line(180, 92, 90, 128, stroke=C_MUTED, sw=1.8)
    s.line(180, 92, 270, 128, stroke=C_GAL, sw=2.2)
    s.line(90, 164, 180, 200, stroke=C_THM, sw=2.2)
    s.line(270, 164, 180, 200, stroke=C_MUTED, sw=1.8)
    for k, (cx, cy, lbl, col, bg) in dpos.items():
        w = 112 if k == "L" else 84
        s.rect(cx - w / 2, cy - 18, w, 36, fill=bg, stroke=col, sw=1.7, rx=9)
        s.text(cx, cy, lbl, size=11, weight="700", fill=col)
    s.text(248, 108, "≅", size=14, weight="700", fill=C_GAL)
    s.text(112, 188, "≅", size=14, weight="700", fill=C_THM)
    s.rect(368, 60, 296, 166, fill=C_SUBTLE, stroke=C_BORDER, sw=1.3, rx=12)
    s.text(516, 86, "円分体 ℚ(ζ₅)（正五角形）", size=12, weight="700", fill=C_ACCENT)
    s.text(516, 118, "Gal(ℚ(ζ₅)/ℚ)  ≅  (ℤ/5ℤ)ˣ  ≅  C₄", size=12, weight="700", fill=C_THM)
    s.text(516, 150, "ℚ ⊂ ℚ(ζ₅ + ζ₅⁻¹) = ℚ(√5) ⊂ ℚ(ζ₅)", size=11, fill=C_TEXT)
    s.text(516, 182, "η = 2cos(2π/5) = (√5 − 1)/2", size=12, weight="700", fill=C_EX)
    s.text(516, 206, "すべての円分拡大はアーベル拡大", size=10, fill=C_MUTED)
    write_svg("v2-c04-s03-fig-natural-irrat.svg", s)


def fig_v2_4_4_constructible() -> None:
    s = Svg("v2c04s04", 700, 250, "作図可能な数の 2 次拡大塔と次数 3 の不可能性")
    s.text(350, 24, "定規とコンパスによる作図：拡大次数は必ず 2 の冪 2ᵐ", size=14, weight="700")
    tower = [(60, "ℚ"), (170, "K₁"), (280, "K₂"), (390, "Kₘ")]
    for i, (x, lbl) in enumerate(tower):
        s.rect(x, 76, 70, 44, fill=C_DEF_BG, stroke=C_DEF, sw=1.7, rx=9)
        s.text(x + 35, 98, lbl, size=14, weight="700", fill=C_DEF, family=FONT_MATH)
        if i < 3:
            s.arrow(x + 74, 98, x + 106, 98, color=C_DEF, sw=1.6)
            s.text(x + 90, 82, "2" if i < 2 else "⋯", size=11, weight="700", fill=C_DEF)
    s.rect(500, 68, 166, 60, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=10)
    s.text(583, 89, "α 作図可能", size=12, weight="700", fill=C_EX)
    s.text(583, 111, "⇒ [ℚ(α) : ℚ] = 2ᵐ", size=11, weight="700", fill=C_TEXT)
    s.rect(40, 152, 290, 74, fill=C_GAL_BG, stroke=C_GAL, sw=1.7, rx=10)
    s.text(185, 174, "作図不能（次数 3 ≠ 2ᵐ）", size=12, weight="700", fill=C_GAL)
    s.text(185, 196, "立方体倍積：∛2（x³ − 2 = 0）", size=11, fill=C_TEXT)
    s.text(185, 214, "角の三等分：cos 20°（8x³ − 6x − 1 = 0）", size=10, fill=C_MUTED)
    s.rect(370, 152, 296, 74, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=10)
    s.text(518, 174, "正 n 角形の作図（ガウス–ヴァンツェル）", size=11, weight="700", fill=C_EX)
    s.text(518, 196, "○：3, 4, 5, 6, 8, 10, 12, 17, 257", size=11, fill=C_TEXT)
    s.text(518, 214, "×：7, 9, 11, 13, 14, 18, …", size=10, fill=C_MUTED)
    write_svg("v2-c04-s04-fig-constructible.svg", s)


def fig_v2_4_5_h90() -> None:
    s = Svg("v2c04s05", 700, 250, "ヒルベルトの定理 90 の項ズレ（テレスコーピング）")
    s.text(350, 24, "ヒルベルトの定理 90：N_{L/K}(α) = 1 ⟺ ∃β ∈ Lˣ, α = β / σ(β)", size=13, weight="700")
    s.rect(40, 58, 620, 74, fill=C_THM_BG, stroke=C_THM, sw=1.6, rx=12)
    s.text(350, 80, "ラグランジュ・レゾルベント：  b = c₀ a + c₁ σ(a) + c₂ σ²(a) + ⋯ + c_{n−1} σ^{n−1}(a)", size=12, weight="700", fill=C_THM)
    s.text(350, 108, "c₀ = 1,   cᵢ = α · σ(α) ⋯ σ^{i−1}(α)   （N(α) = 1 より cₙ = 1 = c₀！）", size=11, fill=C_MUTED)
    s.arrow(350, 134, 350, 158, color=C_ACCENT, sw=2.0)
    s.rect(80, 160, 540, 56, fill=C_EX_BG, stroke=C_EX, sw=1.7, rx=10)
    s.text(350, 180, "σ(b) = α⁻¹ · b     ⟹     α  =  b / σ(b)", size=15, weight="700", fill=C_EX, family=FONT_MATH)
    s.text(350, 202, "例：ℚ(i)/ℚ で N(α) = 1 を解くとピタゴラス数 ((m²−n²)/(m²+n²), 2mn/(m²+n²)) が出現", size=10, fill=C_MUTED)
    s.text(350, 234, "群コホモロジーの言葉：H¹(Gal(L/K), Lˣ) = 1 （第3巻 6.8 節へ）", size=11, weight="700", fill=C_GAL)
    write_svg("v2-c04-s05-fig-h90.svg", s)


def fig_v2_4_6_kummer_as() -> None:
    s = Svg("v2c04s06", 700, 250, "クンマー理論（乗法版）とアルティン–シュライアー理論（加法版）の双対")
    s.text(350, 24, "巡回拡大の 2 大理論：クンマー（乗法） vs アルティン–シュライアー（加法）", size=13, weight="700")
    s.rect(32, 54, 306, 174, fill=C_DEF_BG, stroke=C_DEF, sw=1.8, rx=12)
    s.text(185, 80, "クンマー理論（乗法版）", size=13, weight="700", fill=C_DEF)
    s.text(185, 108, "前提：ζₙ ∈ K,  char(K) ∤ n", size=11, fill=C_MUTED)
    s.text(185, 138, "xⁿ = a   （L = K(ⁿ√a)）", size=14, weight="700", family=FONT_MATH)
    s.text(185, 170, "N(ζₙ⁻¹) = 1  →  H90 を適用", size=11, fill=C_DEF)
    s.text(185, 198, "H¹(G, Lˣ) = 1", size=12, weight="700", fill=C_TEXT)
    s.arrow(342, 141, 358, 141, color=C_ACCENT, sw=2.0, mname="dl")
    s.arrow(358, 141, 342, 141, color=C_ACCENT, sw=2.0, mname="dl2")
    s.rect(362, 54, 306, 174, fill=C_THM_BG, stroke=C_THM, sw=1.8, rx=12)
    s.text(515, 80, "アルティン–シュライアー（加法版）", size=12, weight="700", fill=C_THM)
    s.text(515, 108, "前提：char(K) = p > 0", size=11, fill=C_MUTED)
    s.text(515, 138, "xᵖ − x = a   （wp(x) = a）", size=14, weight="700", family=FONT_MATH)
    s.text(515, 170, "Tr(−1) = 0  →  加法版 H90", size=11, fill=C_THM)
    s.text(515, 198, "H¹(G, L) = 0", size=12, weight="700", fill=C_TEXT)
    s.text(350, 240, "第3巻 7.4 節：ヴィット環により標数 p の pᵐ 次巡回拡大も完全に分類", size=10, fill=C_MUTED)
    write_svg("v2-c04-s06-fig-kummer-as.svg", s)


def fig_v2_4_7_solvability_fta() -> None:
    s = Svg("v2c04s07", 700, 265, "第1巻〜第2巻の集大成：ガロア理論の全体マップ")
    s.text(350, 24, "第 1 巻〜第 2 巻の集大成：群・環・体からガロア理論の 3 大頂点へ", size=13, weight="700")
    # Row 1: foundations
    founds = [
        (30, "第1巻：群論", "ラグランジュ・シロー\n可解群・A₅ の単純性", C_DEF, C_DEF_BG),
        (252, "第2巻 1–2 章：環・加群", "PID/UFD・既約性判定\n線形空間・拡大次数", C_EX, C_EX_BG),
        (474, "第2巻 3 章：体論", "分解体・分離・正規\n有限体・原始元定理", C_THM, C_THM_BG),
    ]
    for x, title, sub, col, bg in founds:
        s.rect(x, 52, 196, 62, fill=bg, stroke=col, sw=1.6, rx=10)
        s.text(x + 98, 70, title, size=11, weight="700", fill=col)
        lines = sub.split("\n")
        s.text(x + 98, 89, lines[0], size=9, fill=C_TEXT)
        s.text(x + 98, 103, lines[1], size=9, fill=C_MUTED)
        s.arrow(x + 98, 116, 350, 144, color=col, sw=1.5)
    # Center: Galois FT
    s.rect(200, 146, 300, 38, fill=C_ACCENT_BG, stroke=C_ACCENT, sw=2.0, rx=10)
    s.text(350, 165, "ガロア理論の基本定理（中間体 ⟷ 部分群）", size=12, weight="700", fill=C_ACCENT)
    # Row 3: 3 summits
    summits = [
        (30, "アーベル–ルフィニ", "x⁵ − 4x + 2 の Gal ≅ S₅\n非可解 ⇒ 解の公式なし", C_GAL, C_GAL_BG),
        (252, "作図不能性", "∛2, cos 20° は次数 3\n2ᵐ にならず作図不能", C_REM, C_REM_BG),
        (474, "代数学の基本定理", "シロー 2-部分群により\nℂ は代数閉体", C_CAT, C_CAT_BG),
    ]
    for x, title, sub, col, bg in summits:
        s.arrow(350, 186, x + 98, 206, color=col, sw=1.5)
        s.rect(x, 208, 196, 48, fill=bg, stroke=col, sw=1.7, rx=9)
        s.text(x + 98, 224, title, size=11, weight="700", fill=col)
        s.text(x + 98, 242, sub.replace("\n", " ／ "), size=8, fill=C_TEXT)
    write_svg("v2-c04-s07-fig-solvability-fta.svg", s)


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
        # Volume 2 (24 diagrams)
        fig_v2_1_1_ring_ideal,
        fig_v2_1_2_ring_crt,
        fig_v2_1_3_dual_deriv,
        fig_v2_1_4_prime_max,
        fig_v2_1_5_localization,
        fig_v2_1_6_ed_pid_ufd,
        fig_v2_1_7_noether_artin,
        fig_v2_2_1_module_iso,
        fig_v2_2_2_free_det,
        fig_v2_2_3_ses_split,
        fig_v2_2_4_tensor_adj,
        fig_v2_2_5_pid_mod,
        fig_v2_3_1_tower_law,
        fig_v2_3_2_splitting,
        fig_v2_3_3_primitive,
        fig_v2_3_4_normal_ext,
        fig_v2_3_5_finite_field,
        fig_v2_4_1_galois_ft,
        fig_v2_4_2_cubic_quartic,
        fig_v2_4_3_natural_irrat,
        fig_v2_4_4_constructible,
        fig_v2_4_5_h90,
        fig_v2_4_6_kummer_as,
        fig_v2_4_7_solvability_fta,
    ]
    for fn in builders:
        fn()
    svgs = sorted(OUT_DIR.glob("*.svg"))
    print(f"Generated {len(svgs)} valid SVG diagrams in {OUT_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

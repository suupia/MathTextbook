// =========================================================================
// MathTextbook — Typst v0.15+ Dual-Target Template (HTML + MathML / PDF)
// All 11 semantic blocks + automatic Lean 4 snippet extraction via #read()
// =========================================================================

// Workaround: Typst v0.15 HTML/MathML export drops `math.overline`.
// Emit a MathML `<mover accent="true">` overline in HTML while keeping native `std.math.overline` for PDF.
#let overline(body) = context if target() == "html" {
  math.accent(body, "\u{203E}")
} else {
  std.math.overline(body)
}

#let extract-lean-snippet(lean-file, lean-id) = {
  let raw-text = read("/" + lean-file).replace("\r\n", "\n")
  let begin-marker = "-- @begin:" + lean-id
  let end-marker = "-- @end:" + lean-id
  let lines = raw-text.split("\n")
  let start-idx = none
  let end-idx = none
  for (i, line) in lines.enumerate() {
    let trimmed = line.trim()
    if trimmed == begin-marker {
      assert(
        start-idx == none,
        message: "Duplicate Lean begin marker: "
          + begin-marker
          + " in "
          + lean-file,
      )
      start-idx = i + 1
    } else if trimmed == end-marker {
      assert(
        end-idx == none,
        message: "Duplicate Lean end marker: "
          + end-marker
          + " in "
          + lean-file,
      )
      end-idx = i
    }
  }
  assert(
    start-idx != none,
    message: "Lean begin marker missing: " + begin-marker + " in " + lean-file,
  )
  assert(
    end-idx != none and end-idx > start-idx,
    message: "Lean end marker missing or invalid: "
      + end-marker
      + " in "
      + lean-file,
  )
  lines.slice(start-idx, end-idx).join("\n").trim()
}

#let _math-box(
  kind-class,
  kind-label,
  id: none,
  num: none,
  title: none,
  color: blue,
  bg: rgb("#eff6ff"),
  body,
) = {
  let full-label = if num != none { kind-label + " " + num } else { kind-label }
  context if target() == "html" {
    let attrs = if id != none {
      (class: "math-box " + kind-class, id: id)
    } else {
      (class: "math-box " + kind-class)
    }
    html.elem("section", attrs: attrs)[
      #html.elem("div", attrs: (class: "math-box__header"))[
        #html.elem("span", attrs: (class: "math-box__kind"))[#full-label]
        #if title != none {
          html.elem("span", attrs: (class: "math-box__title"))[#title]
        }
      ]
      #html.elem("div", attrs: (class: "math-box__body"))[#body]
    ]
  } else {
    block(
      width: 100%,
      fill: bg,
      stroke: (left: 3pt + color, rest: 0.5pt + color.lighten(60%)),
      inset: (x: 12pt, y: 10pt),
      radius: 4pt,
      above: 1.1em,
      below: 0.9em,
    )[
      #text(weight: "bold", fill: color)[#full-label]
      #if title != none [ — *#title*]
      #parbreak()
      #body
    ]
  }
}

// 1. Definition
#let def-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--definition",
  "定義",
  id: id,
  num: num,
  title: title,
  color: rgb("#2563eb"),
  bg: rgb("#eff6ff"),
  body,
)

// 2. Theorem
#let thm-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--theorem",
  "定理",
  id: id,
  num: num,
  title: title,
  color: rgb("#7c3aed"),
  bg: rgb("#f5f3ff"),
  body,
)

// 3. Proposition
#let prop-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--proposition",
  "命題",
  id: id,
  num: num,
  title: title,
  color: rgb("#4f46e5"),
  bg: rgb("#eef2ff"),
  body,
)

// 4. Lemma
#let lemma-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--lemma",
  "補題",
  id: id,
  num: num,
  title: title,
  color: rgb("#0d9488"),
  bg: rgb("#f0fdfa"),
  body,
)

// 5. Corollary
#let cor-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--corollary",
  "系",
  id: id,
  num: num,
  title: title,
  color: rgb("#0891b2"),
  bg: rgb("#ecfeff"),
  body,
)

// 6. Example
#let example-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--example",
  "例",
  id: id,
  num: num,
  title: title,
  color: rgb("#16a34a"),
  bg: rgb("#f0fdf4"),
  body,
)

// 7. Remark
#let remark-box(id: none, num: none, title: none, body) = _math-box(
  "math-box--remark",
  "注意",
  id: id,
  num: num,
  title: title,
  color: rgb("#d97706"),
  bg: rgb("#fffbeb"),
  body,
)

// 8. 4-Layer Proof Accordion (Lv.0 -> Lv.1 -> Lv.2 -> Lv.3 Lean 4)
#let _proof-layer(level-class, badge, label, body) = {
  context if target() == "html" {
    html.elem("details", attrs: (class: "proof-layer " + level-class))[
      #html.elem("summary")[
        #html.elem("span", attrs: (class: "layer-badge"))[#badge]
        #label
      ]
      #html.elem("div", attrs: (class: "proof-layer__body"))[#body]
    ]
  } else {
    block(
      width: 100%,
      stroke: 0.5pt + luma(200),
      inset: 8pt,
      radius: 3pt,
      above: 0.5em,
      below: 0.5em,
    )[
      *\[#badge\] #label*
      #parbreak()
      #body
    ]
  }
}

#let proof4(
  id: none,
  title: none,
  intuition: none,
  standard: none,
  detailed: none,
  lean-file: none,
  lean-id: none,
  lean-note: none,
) = {
  let effective-lean-id = if lean-id != none { lean-id } else { id }
  let snippet = extract-lean-snippet(lean-file, effective-lean-id)
  let header-title = if title != none { "証明：" + title } else { "4 層証明" }
  context if target() == "html" {
    let attrs = if id != none {
      (class: "proof4", id: id + "-proof")
    } else {
      (class: "proof4")
    }
    html.elem("div", attrs: attrs)[
      #html.elem("div", attrs: (class: "proof4__header"))[
        #html.elem("span")[#header-title]
        #html.elem("span", attrs: (
          class: "proof4__lean-ref",
        ))[Lean 4 Verified]
      ]
      #_proof-layer(
        "proof-layer--lv0",
        "Lv.0",
        "簡易証明",
        intuition,
      )
      #_proof-layer(
        "proof-layer--lv1",
        "Lv.1",
        "標準証明",
        standard,
      )
      #_proof-layer(
        "proof-layer--lv2",
        "Lv.2",
        "詳細証明",
        detailed,
      )
      #_proof-layer(
        "proof-layer--lv3",
        "Lv.3",
        "Lean 4 形式証明",
      )[
        #html.elem("div", attrs: (
          class: "lean-meta",
        ))[Source: #lean-file]
        #raw(snippet, lang: "lean", block: true)
        #if lean-note != none {
          html.elem("div", attrs: (class: "lean-note"))[#lean-note]
        }
      ]
    ]
  } else {
    block(width: 100%, above: 0.6em, below: 1.2em)[
      *#header-title*
      #_proof-layer("proof-layer--lv0", "Lv.0", "簡易証明", intuition)
      #_proof-layer("proof-layer--lv1", "Lv.1", "標準証明", standard)
      #_proof-layer("proof-layer--lv2", "Lv.2", "詳細証明", detailed)
      #_proof-layer("proof-layer--lv3", "Lv.3", "Lean 4 形式証明")[
        Source: `#lean-file` (`#effective-lean-id`)
        #raw(snippet, lang: "lean", block: true)
        #if lean-note != none [#lean-note]
      ]
    ]
  }
}

// 9. Lean 4 / ZFC / Mathlib comparison note (collapsible on HTML)
#let lean-note-box(id: none, title: none, body) = {
  context if target() == "html" {
    let attrs = if id != none {
      (class: "math-box math-box--lean math-box--collapsible", id: id)
    } else {
      (class: "math-box math-box--lean math-box--collapsible")
    }
    html.elem("details", attrs: attrs)[
      #html.elem("summary", attrs: (class: "math-box__summary"))[
        #html.elem("span", attrs: (
          class: "math-box__kind",
        ))[Lean 4 / 基礎論メモ]
        #if title != none {
          html.elem("span", attrs: (class: "math-box__title"))[#title]
        }
      ]
      #html.elem("div", attrs: (class: "math-box__body"))[#body]
    ]
  } else {
    _math-box(
      "math-box--lean",
      "Lean 4 / 基礎論メモ",
      id: id,
      title: title,
      color: rgb("#334155"),
      bg: rgb("#f1f5f9"),
      body,
    )
  }
}

// 10. Column (Galois foreshadowing / Category theory / History)
#let column-box(id: none, kind: "general", title: none, body) = {
  let (cls, label, col, bg) = if kind == "galois" {
    (
      "math-box--column-galois",
      "ガロア理論への伏線",
      rgb("#be123c"),
      rgb("#fff1f2"),
    )
  } else if kind == "category" {
    ("math-box--column-category", "圏論コラム", rgb("#0369a1"), rgb("#f0f9ff"))
  } else {
    ("math-box--column", "コラム", rgb("#4f46e5"), rgb("#eef2ff"))
  }
  _math-box(cls, label, id: id, title: title, color: col, bg: bg, body)
}

// 11. Exercise with collapsible hint & solution
#let exercise-box(
  id: none,
  num: none,
  title: none,
  problem: none,
  hint: none,
  solution: none,
) = {
  let full-label = if num != none { "演習 " + num } else { "演習" }
  context if target() == "html" {
    let attrs = if id != none {
      (class: "math-box math-box--exercise", id: id)
    } else {
      (class: "math-box math-box--exercise")
    }
    html.elem("section", attrs: attrs)[
      #html.elem("div", attrs: (class: "math-box__header"))[
        #html.elem("span", attrs: (class: "math-box__kind"))[#full-label]
        #if title != none {
          html.elem("span", attrs: (class: "math-box__title"))[#title]
        }
      ]
      #html.elem("div", attrs: (class: "math-box__body"))[
        #problem
        #if hint != none {
          html.elem("details", attrs: (class: "exer-fold"))[
            #html.elem("summary")[ヒントを表示]
            #html.elem("div", attrs: (class: "exer-fold__body"))[#hint]
          ]
        }
        #if solution != none {
          html.elem("details", attrs: (class: "exer-fold"))[
            #html.elem("summary")[解答例を表示]
            #html.elem("div", attrs: (class: "exer-fold__body"))[#solution]
          ]
        }
      ]
    ]
  } else {
    block(
      width: 100%,
      fill: rgb("#f7fee7"),
      stroke: (left: 3pt + rgb("#65a30d"), rest: 0.5pt + rgb("#bef264")),
      inset: 10pt,
      radius: 4pt,
    )[
      *#full-label*#if title != none [ — *#title*]
      #parbreak()
      #problem
      #if hint != none [
        #parbreak()
        *ヒント：* #hint
      ]
      #if solution != none [
        #parbreak()
        *解答例：* #solution
      ]
    ]
  }
}

// 12. Lazy-loaded Vector Mathematical Diagram (SVG loaded on tap)
#let diagram-box(
  id: none,
  num: none,
  title: none,
  file: none,
  caption: none,
) = {
  let full-label = if num != none { "図 " + num } else { "図" }
  context if target() == "html" {
    let attrs = if id != none {
      (class: "diagram-fold", id: id, "data-diagram-file": file)
    } else {
      (class: "diagram-fold", "data-diagram-file": file)
    }
    html.elem("details", attrs: attrs)[
      #html.elem("summary", attrs: (class: "diagram-fold__summary"))[
        #html.elem("span", attrs: (class: "diagram-fold__badge"))[#full-label]
        #if title != none {
          html.elem("span", attrs: (class: "diagram-fold__title"))[#title]
        }
        #html.elem("span", attrs: (
          class: "diagram-fold__hint",
        ))[タップして図を表示]
      ]
      #html.elem("div", attrs: (class: "diagram-fold__body"))[
        #html.elem("div", attrs: (class: "diagram-fold__canvas"))[
          #html.elem("span", attrs: (
            class: "diagram-fold__status",
          ))[図を読み込み中...]
        ]
        #if caption != none {
          html.elem("p", attrs: (class: "diagram-fold__caption"))[#caption]
        }
      ]
    ]
  } else {
    block(
      width: 100%,
      fill: rgb("#f8fafc"),
      stroke: 0.5pt + rgb("#cbd5e1"),
      inset: 10pt,
      radius: 4pt,
    )[
      *#full-label*#if title != none [ — *#title*]
      #if caption != none [
        #parbreak()
        #caption
      ]
    ]
  }
}

// Section header helper for clean web hero
#let section-header(kicker: none, title: none, summary: none, badges: ()) = {
  context if target() == "html" {
    html.elem("header", attrs: (class: "doc-hero"))[
      #if kicker != none {
        html.elem("div", attrs: (class: "doc-kicker"))[#kicker]
      }
      #html.elem("h1", attrs: (class: "doc-title"))[#title]
      #if summary != none {
        html.elem("p", attrs: (class: "doc-summary"))[#summary]
      }
      #if badges.len() > 0 {
        html.elem("div", attrs: (class: "doc-badges"))[
          #for b in badges {
            let cls = if b.starts-with("Lean") {
              "badge badge--lean"
            } else {
              "badge"
            }
            html.elem("span", attrs: (class: cls))[#b]
          }
        ]
      }
    ]
  } else {
    [
      #if kicker != none [#text(size: 9pt, fill: gray)[#kicker]\ ]
      #heading(level: 1, title)
      #if summary != none [#emph(summary)\ ]
    ]
  }
}

#!/usr/bin/env python3
"""MathTextbook quality & consistency linter.

Checks:
1. `typstyle --check` formatting on all `book/**/*.typ`.
2. Valid, unique block IDs (`v<vol>-c<ch>-s<sec>-<kind>-<slug>`) in `book/src/**/*.typ`.
3. Every `thm-box`, `prop-box`, `lemma-box`, `cor-box` has a matching `#proof4`
   with non-empty intuition, standard, detailed, lean-file, and lean-id.
4. Every referenced Lean marker (`-- @begin:<id>` .. `-- @end:<id>`) exists,
   is unique, non-empty, and contains no `sorry` / `admit` / `axiom`.
5. No `sorry` / `admit` anywhere in `lean/MathTextbook/**/*.lean` (outside comments).
6. No `.pdf` files are tracked by Git.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ID_RE = re.compile(r"^v\d+-c\d{2}-s\d{2}-[a-z]+-[a-z0-9-]+$")
PROVED_KINDS = ("thm-box", "prop-box", "lemma-box", "cor-box")
ALL_BLOCK_KINDS = (
    "def-box",
    "thm-box",
    "prop-box",
    "lemma-box",
    "cor-box",
    "example-box",
    "remark-box",
    "lean-note-box",
    "column-box",
    "exercise-box",
    "diagram-box",
)
KIND_LABELS = {
    "def-box": "定義",
    "thm-box": "定理",
    "prop-box": "命題",
    "lemma-box": "補題",
    "cor-box": "系",
    "example-box": "例",
    "remark-box": "注意",
    "exercise-box": "演習",
    "diagram-box": "図",
}
XREF_RE = re.compile(
    r"(?:第\s*(?P<vol>[12])\s*巻\s*)?(?P<kind>定義|定理|命題|補題|系|例|注意|演習|図)\s*(?P<num>[0-9]+\.[0-9]+\.[0-9]+'?)"
)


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
        home / ".elan" / "bin" / f"{name}.exe",
        home / ".elan" / "bin" / name,
    ])
    for c in candidates:
        if c.is_file():
            return str(c)
    return None


def extract_typst_calls(text: str, macro_names: tuple[str, ...]) -> list[tuple[str, str, int]]:
    """Return list of (macro_name, arg_source_inside_parens, line_number)."""
    results: list[tuple[str, str, int]] = []
    pattern = re.compile(r"#(" + "|".join(re.escape(m) for m in macro_names) + r")\s*\(")
    for m in pattern.finditer(text):
        macro = m.group(1)
        start = m.end()
        depth = 1
        i = start
        in_str = False
        while i < len(text) and depth > 0:
            ch = text[i]
            if in_str:
                if ch == "\\":
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
            i += 1
        if depth == 0:
            line = text.count("\n", 0, m.start()) + 1
            results.append((macro, text[start : i - 1], line))
    return results


def parse_file_string_vars(text: str) -> dict[str, str]:
    """Collect simple top-level `#let NAME = "value"` bindings."""
    return dict(re.findall(r'^#let\s+([A-Za-z_][A-Za-z0-9_-]*)\s*=\s*"([^"]*)"', text, re.MULTILINE))


def parse_named_string(args: str, key: str, vars_map: dict[str, str] | None = None) -> str | None:
    m = re.search(rf"\b{re.escape(key)}\s*:\s*\"([^\"]*)\"", args)
    if m:
        return m.group(1)
    if vars_map:
        m_var = re.search(rf"\b{re.escape(key)}\s*:\s*([A-Za-z_][A-Za-z0-9_-]*)\b", args)
        if m_var and m_var.group(1) in vars_map:
            return vars_map[m_var.group(1)]
    return None


def has_nonempty_named_arg(args: str, key: str) -> bool:
    m = re.search(rf"\b{re.escape(key)}\s*:\s*(.+)", args, re.DOTALL)
    if not m:
        return False
    rest = m.group(1).lstrip()
    if rest.startswith("none"):
        return False
    if rest.startswith("["):
        depth = 0
        for i, ch in enumerate(rest):
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    return len(rest[1:i].strip()) > 0
        return False
    if rest.startswith('"'):
        m2 = re.match(r'"((?:\\.|[^"\\])*)"', rest)
        return bool(m2 and m2.group(1).strip())
    return True


def strip_lean_comments(code: str) -> str:
    # Remove block comments /- ... -/ (non-nested approximation adequate for linter)
    code = re.sub(r"/-.*?-/", "", code, flags=re.DOTALL)
    # Remove line comments -- ...
    code = re.sub(r"--[^\n]*", "", code)
    return code


def main() -> int:
    errors: list[str] = []
    warnings: list[str] = []

    # 1. typstyle formatting check
    typstyle = find_tool("typstyle")
    typ_files = sorted((ROOT / "book").rglob("*.typ"))
    if not typstyle:
        warnings.append("typstyle not found; skipping formatting check.")
    elif typ_files:
        for f in typ_files:
            proc = subprocess.run(
                [typstyle, "--check", str(f)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if proc.returncode != 0:
                rel = f.relative_to(ROOT)
                errors.append(f"[typstyle] Formatting diff in {rel}. Run: typstyle -i {rel}")

    # 2 & 3. Block IDs and 4-layer proof coverage
    src_files = sorted((ROOT / "book" / "src").rglob("*.typ"))
    seen_ids: dict[str, str] = {}
    proved_blocks: list[tuple[str, str, int]] = []
    proof4_by_id: dict[str, tuple[str, str, int]] = {}
    lean_refs: list[tuple[str, str, str, int]] = []

    for f in src_files:
        rel = str(f.relative_to(ROOT)).replace("\\", "/")
        content = f.read_text(encoding="utf-8")
        vars_map = parse_file_string_vars(content)

        for macro, args, line in extract_typst_calls(content, ALL_BLOCK_KINDS):
            bid = parse_named_string(args, "id", vars_map)
            if not bid:
                errors.append(f"[id] Missing id on #{macro} in {rel}:{line}")
                continue
            if not ID_RE.match(bid):
                errors.append(f"[id] Invalid ID format '{bid}' in {rel}:{line}")
            if bid in seen_ids:
                errors.append(f"[id] Duplicate ID '{bid}' in {rel}:{line} (already in {seen_ids[bid]})")
            else:
                seen_ids[bid] = f"{rel}:{line}"
            if macro in PROVED_KINDS:
                proved_blocks.append((bid, rel, line))

        for _, args, line in extract_typst_calls(content, ("proof4",)):
            pid = parse_named_string(args, "id", vars_map)
            lean_file = parse_named_string(args, "lean-file", vars_map)
            lean_id = parse_named_string(args, "lean-id", vars_map) or pid
            if not pid:
                errors.append(f"[proof4] Missing id in {rel}:{line}")
                continue
            if pid in proof4_by_id:
                errors.append(f"[proof4] Duplicate #proof4 id '{pid}' in {rel}:{line}")
            proof4_by_id[pid] = (args, rel, line)

            for req in ("intuition", "standard", "detailed"):
                if not has_nonempty_named_arg(args, req):
                    errors.append(f"[proof4] '{pid}' missing/empty '{req}:' in {rel}:{line}")
            if not lean_file:
                errors.append(f"[proof4] '{pid}' missing 'lean-file:' in {rel}:{line}")
            elif not lean_id:
                errors.append(f"[proof4] '{pid}' missing 'lean-id:' in {rel}:{line}")
            else:
                lean_refs.append((pid, lean_file, lean_id, line))

    for bid, rel, line in proved_blocks:
        if bid not in proof4_by_id:
            errors.append(f"[proof4] Missing #proof4 for '{bid}' ({rel}:{line})")

    # 3b. Check theorem -> example coverage in each section file
    for f in src_files:
        rel = str(f.relative_to(ROOT)).replace("\\", "/")
        content = f.read_text(encoding="utf-8")
        thm_calls = extract_typst_calls(content, ("thm-box",))
        ex_calls = extract_typst_calls(content, ("example-box",))
        min_ex = max(2, len(thm_calls))
        if len(ex_calls) < min_ex:
            errors.append(
                f"[example] {rel} has {len(ex_calls)} #example-box(es), expected at least {min_ex} (theorems={len(thm_calls)})"
            )
        thm_lines = [ln for _, _, ln in thm_calls]
        ex_lines = [ln for _, _, ln in ex_calls]
        for idx, tline in enumerate(thm_lines):
            next_tline = thm_lines[idx + 1] if idx + 1 < len(thm_lines) else 10**9
            has_ex_after = any(tline < el < next_tline for el in ex_lines)
            if not has_ex_after:
                tid = parse_named_string(thm_calls[idx][1], "id") or f"line:{tline}"
                errors.append(
                    f"[example] Missing #example-box after #thm-box '{tid}' in {rel}:{tline}"
                )

    # 3c. Validate #diagram-box references and SVG XML files
    diagrams_dir = ROOT / "book" / "assets" / "diagrams"
    diagram_refs: list[tuple[str, str, str, int]] = []
    for f in src_files:
        rel = str(f.relative_to(ROOT)).replace("\\", "/")
        content = f.read_text(encoding="utf-8")
        vars_map = parse_file_string_vars(content)
        for _, args, line in extract_typst_calls(content, ("diagram-box",)):
            did = parse_named_string(args, "id", vars_map) or f"line:{line}"
            dfile = parse_named_string(args, "file", vars_map)
            if not dfile:
                errors.append(f"[diagram] Missing 'file:' on #diagram-box '{did}' in {rel}:{line}")
                continue
            diagram_refs.append((did, dfile, rel, line))
            svg_path = diagrams_dir / dfile
            if not svg_path.is_file():
                errors.append(f"[diagram] '{did}' references missing SVG '{dfile}' ({rel}:{line})")

    svg_files = sorted(diagrams_dir.glob("*.svg")) if diagrams_dir.is_dir() else []
    for sf in svg_files:
        try:
            tree = ET.parse(sf)
            root_tag = tree.getroot().tag
            if not (root_tag == "svg" or root_tag.endswith("}svg")):
                errors.append(f"[diagram] Invalid SVG root tag '{root_tag}' in {sf.relative_to(ROOT)}")
        except ET.ParseError as exc:
            errors.append(f"[diagram] XML parse error in {sf.relative_to(ROOT)}: {exc}")

    # 3d. Validate all cross-references (volume-scoped & cross-volume) resolve to a real numbered block
    num_registry: set[tuple[str, str, str]] = set()
    for f in src_files:
        rel_parts = f.relative_to(ROOT / "book" / "src").parts
        vid = rel_parts[0] if rel_parts else "vol1"
        content = f.read_text(encoding="utf-8")
        vars_map = parse_file_string_vars(content)
        for macro, args, _ in extract_typst_calls(content, tuple(KIND_LABELS.keys())):
            num = parse_named_string(args, "num", vars_map)
            bid = parse_named_string(args, "id", vars_map)
            if num and bid:
                num_registry.add((vid, KIND_LABELS[macro], num))

    xref_count = 0
    for f in src_files:
        rel = str(f.relative_to(ROOT)).replace("\\", "/")
        rel_parts = f.relative_to(ROOT / "book" / "src").parts
        cur_vid = rel_parts[0] if rel_parts else "vol1"
        lines = f.read_text(encoding="utf-8").splitlines()
        for lineno, ln in enumerate(lines, 1):
            stripped = ln.strip()
            if stripped.startswith("//") or stripped.startswith("title:"):
                continue
            for m in XREF_RE.finditer(ln):
                vol_num = m.group("vol")
                tvid = f"vol{vol_num}" if vol_num else cur_vid
                lbl, num = m.group("kind"), m.group("num")
                xref_count += 1
                if (tvid, lbl, num) not in num_registry:
                    errors.append(f"[xref] Unresolved reference '{m.group(0)}' ({tvid}) in {rel}:{lineno}")

    # 4. Validate Lean markers referenced by Typst
    for pid, lean_file, lean_id, line in lean_refs:
        lp = ROOT / lean_file
        if not lp.is_file():
            errors.append(f"[lean-ref] '{pid}' references missing file '{lean_file}' (line {line})")
            continue
        ltext = lp.read_text(encoding="utf-8")
        lines = ltext.splitlines()
        begin_tag = f"-- @begin:{lean_id}"
        end_tag = f"-- @end:{lean_id}"
        b_indices = [i for i, ln in enumerate(lines) if ln.strip() == begin_tag]
        e_indices = [i for i, ln in enumerate(lines) if ln.strip() == end_tag]
        if len(b_indices) != 1:
            errors.append(f"[lean-ref] Expected exactly 1 '{begin_tag}' in {lean_file}, found {len(b_indices)}")
            continue
        if len(e_indices) != 1:
            errors.append(f"[lean-ref] Expected exactly 1 '{end_tag}' in {lean_file}, found {len(e_indices)}")
            continue
        bidx, eidx = b_indices[0], e_indices[0]
        if eidx <= bidx:
            errors.append(f"[lean-ref] '{end_tag}' appears before '{begin_tag}' in {lean_file}")
            continue
        snippet = "\n".join(lines[bidx + 1 : eidx]).strip()
        if not snippet:
            errors.append(f"[lean-ref] Empty Lean snippet for '{lean_id}' in {lean_file}")
        cleaned = strip_lean_comments(snippet)
        for forbidden in ("sorry", "admit", "axiom"):
            if re.search(rf"\b{forbidden}\b", cleaned):
                errors.append(f"[lean-ref] Forbidden '{forbidden}' inside '{lean_id}' in {lean_file}")

    # 5. Scan all Lean textbook files for sorry / admit
    lean_files = sorted((ROOT / "lean" / "MathTextbook").rglob("*.lean"))
    for lf in lean_files:
        rel = str(lf.relative_to(ROOT)).replace("\\", "/")
        cleaned = strip_lean_comments(lf.read_text(encoding="utf-8"))
        for forbidden in ("sorry", "admit"):
            if re.search(rf"\b{forbidden}\b", cleaned):
                errors.append(f"[lean] Forbidden '{forbidden}' found in {rel}")

    # 6. Verify no PDF files are tracked in Git
    git = shutil.which("git")
    if git:
        proc = subprocess.run(
            [git, "ls-files"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if proc.returncode == 0:
            for tracked in proc.stdout.splitlines():
                if tracked.lower().endswith(".pdf"):
                    errors.append(f"[git-safety] PDF file is tracked by Git: {tracked}")

    # Report
    print("=== MathTextbook Lint Report ===")
    print(f"Typst files checked : {len(typ_files)}")
    print(f"Source blocks found : {len(seen_ids)}")
    print(f"Proved theorems     : {len(proved_blocks)}")
    print(f"4-layer proofs      : {len(proof4_by_id)}")
    print(f"Diagrams checked    : {len(diagram_refs)} (SVG files: {len(svg_files)})")
    print(f"Cross-refs verified : {xref_count}")
    print(f"Lean files scanned  : {len(lean_files)}")

    for w in warnings:
        print(f"WARN: {w}")
    for e in errors:
        print(f"ERROR: {e}")

    if errors:
        print(f"\nFAILED with {len(errors)} error(s).")
        return 1

    print("\nPASS: All lint checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

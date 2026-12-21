#!/usr/bin/env python3
"""Lean project scanner and markdown chunker for GitHub Actions audits (stdlib only)."""

from __future__ import annotations

import os
import re
from collections import Counter, defaultdict
from pathlib import Path

MAX_BYTES = 13_900
EXTRACTED_DIR = Path("extracted")
DIGEST_PATH = Path("AUDIT_DIGEST.md")
OUT_DIR = Path("audit_chunks")

KEYWORDS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "implemented_by",
    "extern",
    "unsafe",
    "partial",
    "opaque",
    "ofReduceBool",
    "trustCompiler",
)
KEYWORD_RE = re.compile(r"\b(" + "|".join(re.escape(k) for k in KEYWORDS) + r")\b")

SPINE_FILES = (
    "extracted/qqrh-part-a/QQRH_PartA/Combined.lean",
    "extracted/qqrh-part-a/QQRH_PartA/main.lean",
    "extracted/rh-red/RHRed/LocalCap.lean",
    "extracted/rh-red/RHRed/Box.lean",
    "extracted/rh-red/RHCriterion.lean",
    "extracted/rh-red/RHInterchange.lean",
)


def utf8_len(text: str) -> int:
    return len(text.encode("utf-8"))


def strip_lean_comments(text: str) -> str:
    """Replace Lean -- line comments and nested /- ... -/ block comments with spaces/newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(ch)
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def split_utf8_chunks(text: str, max_bytes: int = MAX_BYTES) -> list[str]:
    """Split text on line boundaries so every chunk is strictly under max_bytes UTF-8 bytes."""
    if not text:
        return []
    chunks: list[str] = []
    cur: list[str] = []
    cur_bytes = 0

    for line in text.splitlines(keepends=True):
        lb = utf8_len(line)
        if lb > max_bytes:
            if cur:
                chunks.append("".join(cur))
                cur = []
                cur_bytes = 0
            buf: list[str] = []
            buf_b = 0
            for ch in line:
                cb = utf8_len(ch)
                if buf_b + cb > max_bytes:
                    chunks.append("".join(buf))
                    buf = [ch]
                    buf_b = cb
                else:
                    buf.append(ch)
                    buf_b += cb
            if buf:
                cur = buf
                cur_bytes = buf_b
            continue

        if cur_bytes + lb > max_bytes and cur:
            chunks.append("".join(cur))
            cur = [line]
            cur_bytes = lb
        else:
            cur.append(line)
            cur_bytes += lb

    if cur:
        chunks.append("".join(cur))
    return chunks


def cap_markdown(text: str, max_bytes: int = MAX_BYTES) -> str:
    """Truncate text cleanly on a line boundary to stay strictly under max_bytes."""
    if utf8_len(text) <= max_bytes:
        return text
    suffix = "\n... (truncated to stay under 14 KB)\n"
    budget = max_bytes - utf8_len(suffix)
    kept: list[str] = []
    used = 0
    for line in text.splitlines(keepends=True):
        lb = utf8_len(line)
        if used + lb > budget:
            break
        kept.append(line)
        used += lb
    return "".join(kept) + suffix


def scan_extracted() -> str:
    lean_files: list[Path] = []
    if EXTRACTED_DIR.is_dir():
        for root, dirs, files in os.walk(EXTRACTED_DIR):
            dirs[:] = sorted(d for d in dirs if "NativeMathlib" not in d)
            root_path = Path(root)
            if "NativeMathlib" in root_path.parts:
                continue
            for fname in sorted(files):
                if not fname.endswith(".lean"):
                    continue
                fpath = root_path / fname
                if "NativeMathlib" in fpath.as_posix():
                    continue
                lean_files.append(fpath)
    lean_files.sort(key=lambda p: p.as_posix())

    total_loc = 0
    subtrees: dict[str, list[int]] = defaultdict(lambda: [0, 0])
    keyword_totals: Counter[str] = Counter()
    hit_locations: list[str] = []

    for fpath in lean_files:
        raw = fpath.read_text(encoding="utf-8", errors="replace")
        loc = len(raw.splitlines())
        total_loc += loc

        rel = fpath.as_posix()
        parts = fpath.parts
        if len(parts) >= 4:
            tree = "/".join(parts[:3])
        elif len(parts) >= 3:
            tree = "/".join(parts[:2])
        else:
            tree = parts[0] if parts else "."
        subtrees[tree][0] += 1
        subtrees[tree][1] += loc

        code_only = strip_lean_comments(raw)
        for lineno, line in enumerate(code_only.splitlines(), start=1):
            for match in KEYWORD_RE.finditer(line):
                kw = match.group(1)
                keyword_totals[kw] += 1
                if len(hit_locations) < 120:
                    hit_locations.append(f"- `{rel}:{lineno}`: `{kw}`")

    lines: list[str] = [
        "# Project Scan (`extracted/`, excluding `NativeMathlib`)",
        "",
        f"- **Lean files**: {len(lean_files)}",
        f"- **Total LOC**: {total_loc}",
        f"- **Total anti-cheat keyword hits**: {sum(keyword_totals.values())}",
        "",
        "## Subtree Breakdown",
        "",
        "| Subtree | Files | LOC |",
        "| --- | ---: | ---: |",
    ]
    if subtrees:
        for tree in sorted(subtrees):
            fcount, lcount = subtrees[tree]
            lines.append(f"| `{tree}` | {fcount} | {lcount} |")
    else:
        lines.append("| _(no `.lean` files found)_ | 0 | 0 |")

    lines.extend(["", "## Anti-Cheat Keyword Hits (outside `--` and `/- ... -/` comments)", ""])
    lines.append("| Keyword | Hits |")
    lines.append("| --- | ---: |")
    for kw in KEYWORDS:
        lines.append(f"| `{kw}` | {keyword_totals.get(kw, 0)} |")

    if hit_locations:
        lines.extend(["", "### Hit Locations", ""])
        lines.extend(hit_locations)

    return cap_markdown("\n".join(lines) + "\n")


def write_digest_chunks() -> None:
    if not DIGEST_PATH.is_file():
        return
    content = DIGEST_PATH.read_text(encoding="utf-8", errors="replace")
    parts = split_utf8_chunks(content, max_bytes=MAX_BYTES)
    for idx, chunk in enumerate(parts, start=1):
        out_path = OUT_DIR / f"digest_{idx:02d}.md"
        out_path.write_text(chunk, encoding="utf-8")


def write_spine_chunks() -> None:
    sections: list[str] = []
    for rel in SPINE_FILES:
        path = Path(rel)
        if not path.is_file():
            continue
        body = path.read_text(encoding="utf-8", errors="replace")
        if body and not body.endswith("\n"):
            body += "\n"
        sections.append(f"## `{rel}`\n\n```lean\n{body}```\n\n")
    if not sections:
        return
    combined = "# Spine Top-Level Files\n\n" + "".join(sections)
    if utf8_len(combined) <= MAX_BYTES:
        (OUT_DIR / "spine_top.md").write_text(combined, encoding="utf-8")
        return
    parts = split_utf8_chunks(combined, max_bytes=MAX_BYTES)
    for idx, chunk in enumerate(parts, start=1):
        (OUT_DIR / f"spine_top_{idx:02d}.md").write_text(chunk, encoding="utf-8")


def clear_previous_outputs() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for pattern in ("00_project_scan.md", "digest_*.md", "spine_top*.md"):
        for old in OUT_DIR.glob(pattern):
            if old.is_file():
                old.unlink()


def main() -> int:
    clear_previous_outputs()
    scan_md = scan_extracted()
    (OUT_DIR / "00_project_scan.md").write_text(scan_md, encoding="utf-8")
    write_digest_chunks()
    write_spine_chunks()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

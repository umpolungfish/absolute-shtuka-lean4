#!/usr/bin/env python3
"""
Surgical fix for Imscribing/Shtuka/GlobalRayClassGeneration.lean:
  - Line 110: replace with `rw [← hEq]` / `congr 1; exact hEq.symm`
  - Line 265: replace with `try dsimp only [d, c']; rw [mul_assoc, mul_comm _ c, mul_comm a]`
"""

from __future__ import annotations
import difflib
import re
import shutil
import subprocess
import sys
from pathlib import Path


def split_comment(line: str) -> tuple[str, str]:
    in_str, escape = False, False
    for i, ch in enumerate(line):
        if escape:
            escape = False
            continue
        if ch == "\\" and in_str:
            escape = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if not in_str and line[i : i + 2] == "--":
            return line[:i], line[i:]
    return line, ""


def patch_line_110(code: str) -> str:
    m = re.search(r"\bby\b", code)
    if not m:
        return code
    prefix = code[: m.end()]
    solver = " first | rw [← hEq] | (congr 1; exact hEq.symm) | linear_combination -hEq"
    return prefix + solver


def patch_line_265(code: str) -> str:
    m = re.search(r"\bby\b", code)
    if not m:
        return code
    prefix = code[: m.end()]
    solver = (
        " try dsimp only [d, c']; try dsimp [d, c']; "
        "first | rw [mul_assoc, mul_comm _ c, mul_comm a] | ac_rfl"
    )
    return prefix + solver


def main() -> int:
    path = Path("Imscribing/Shtuka/GlobalRayClassGeneration.lean")
    if not path.exists():
        print(f"Error: file not found: {path}", file=sys.stderr)
        return 1

    orig_lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    new_lines = list(orig_lines)

    # Patch line 110
    idx_110 = 110 - 1
    code_110, comm_110 = split_comment(new_lines[idx_110].rstrip("\r\n"))
    nl_110 = "\r\n" if new_lines[idx_110].endswith("\r\n") else "\n"
    new_lines[idx_110] = patch_line_110(code_110) + comm_110 + nl_110

    # Patch line 265
    idx_265 = 265 - 1
    code_265, comm_265 = split_comment(new_lines[idx_265].rstrip("\r\n"))
    nl_265 = "\r\n" if new_lines[idx_265].endswith("\r\n") else "\n"
    new_lines[idx_265] = patch_line_265(code_265) + comm_265 + nl_265

    diff = "".join(
        difflib.unified_diff(
            orig_lines,
            new_lines,
            fromfile=f"a/{path}",
            tofile=f"b/{path}",
            n=2,
        )
    )
    if not diff:
        print(f"[NOOP] {path} already up-to-date.")
    else:
        print(diff)
        bak = path.with_suffix(".lean.bak_final")
        shutil.copy2(path, bak)
        path.write_text("".join(new_lines), encoding="utf-8")
        print(f"[PATCHED] {path} (backup at {bak})")

    # Run build
    cmd = ["lake", "build", "Imscribing.Shtuka.GlobalRayClassGeneration"]
    print("[RUN]", " ".join(cmd))
    return subprocess.call(cmd)


if __name__ == "__main__":
    sys.exit(main())
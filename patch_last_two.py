#!/usr/bin/env python3
"""
Patch script for:
  1. Imscribing/Shtuka/GlobalRayClassGeneration.lean (lines 103, 110, 265, 315)
  2. Imscribing/Millennium/ClinkStarkBridge.lean (lines 1603, 1604, 1605, 2098)

Usage (from repository root):
  python3 patch_last_two.py --dry-run
  python3 patch_last_two.py --build
"""

from __future__ import annotations

import argparse
import difflib
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Callable, Dict, Optional, Tuple


def split_comment(line: str) -> Tuple[str, str]:
    in_str = False
    escape = False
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


def find_balanced_by_span(code: str, col_1based: int) -> Optional[Tuple[int, int]]:
    idx = col_1based - 1
    candidates = [m for m in re.finditer(r"\bby\b", code) if m.start() <= idx + 5]
    if not candidates:
        return None
    m = candidates[-1]
    if not code[m.end() :].strip():
        return None
    prefix = code[: m.start()].rstrip()
    if prefix.endswith("("):
        depth = 1
        j = m.end()
        while j < len(code) and depth > 0:
            if code[j] == "(":
                depth += 1
            elif code[j] == ")":
                depth -= 1
                if depth == 0:
                    return (m.end(), j)
            j += 1
    return (m.end(), len(code))


def patch_global_103(code: str, col_1based: int) -> str:
    if "dsimp only" in code:
        return code
    matches = list(re.finditer(r"\brw\s*\[", code))
    if not matches:
        raise ValueError(f"Line 103: expected 'rw [' near col {col_1based}, got: {code!r}")
    best = min(matches, key=lambda m: abs(m.start() - (col_1based - 1)))
    return code[: best.start()] + "dsimp only; " + code[best.start() :]


def patch_global_110(code: str, col_1based: int) -> str:
    solver = (
        "first "
        "| (try rw [sub_mul, one_mul]; exact sub_eq_zero.mpr hEq.symm) "
        "| (try rw [sub_mul, one_mul]; exact sub_eq_zero.mpr hEq) "
        "| exact mul_right_cancel₀ hcoeff (by rw [one_mul]; exact hEq.symm) "
        "| exact sub_eq_zero.mpr (mul_right_cancel₀ hcoeff (by rw [one_mul]; exact hEq.symm))"
    )
    if "sub_eq_zero.mpr hEq" in code:
        return code
    span = find_balanced_by_span(code, col_1based)
    if span is not None:
        s, e = span
        return code[:s] + " " + solver + code[e:]
    matches = list(re.finditer(r"\brw\s*\[[^\]]*\]", code))
    if matches:
        best = min(matches, key=lambda m: abs(m.start() - (col_1based - 1)))
        return code[: best.start()] + f"({solver})" + code[best.end() :]
    raise ValueError(f"Line 110: expected 'by' or 'rw [...]' near col {col_1based}, got: {code!r}")


def patch_global_265(code: str, col_1based: int) -> str:
    if "ac_rfl" in code:
        return code
    matches = list(re.finditer(r"\bgroup\b", code))
    if matches:
        best = min(matches, key=lambda m: abs(m.start() - (col_1based - 1)))
        return code[: best.start()] + "(first | (group <;> ac_rfl) | ac_rfl)" + code[best.end() :]
    span = find_balanced_by_span(code, col_1based)
    if span is not None:
        s, e = span
        inner = code[s:e].strip()
        return code[:s] + f" ({inner}) <;> ac_rfl" + code[e:]
    return code.rstrip() + " <;> ac_rfl"


def patch_global_315(code: str, col_1based: int) -> str:
    if "(D.action c 1).symm" in code:
        return code
    matches = list(re.finditer(r"D\.action\s+c\s+1\b", code))
    if not matches:
        raise ValueError(f"Line 315: expected 'D.action c 1' near col {col_1based}, got: {code!r}")
    best = min(matches, key=lambda m: abs(m.start() - (col_1based - 1)))
    return code[: best.start()] + "(D.action c 1).symm" + code[best.end() :]


def patch_clink_decide(code: str, col_1based: int) -> str:
    if "norm_num [disc]" in code:
        return code
    matches = list(re.finditer(r"\bdecide\b", code))
    if not matches:
        raise ValueError(f"Expected 'decide' near col {col_1based}, got: {code!r}")
    best = min(matches, key=lambda m: abs(m.start() - (col_1based - 1)))
    return code[: best.start()] + "norm_num [disc]" + code[best.end() :]


def apply_line_patches(
    path: Path,
    patches: Dict[int, Tuple[int, Callable[[str, int], str]]],
    dry_run: bool,
) -> None:
    if not path.exists():
        raise FileNotFoundError(f"Missing target file: {path}")

    raw = path.read_text(encoding="utf-8")
    orig_lines = raw.splitlines(keepends=True)
    new_lines = list(orig_lines)

    for line_1based, (col_1based, fn) in sorted(patches.items()):
        idx = line_1based - 1
        if idx < 0 or idx >= len(new_lines):
            raise IndexError(f"{path}: line {line_1based} out of range (len={len(new_lines)})")
        line_with_nl = new_lines[idx]
        nl = "\r\n" if line_with_nl.endswith("\r\n") else ("\n" if line_with_nl.endswith("\n") else "")
        body = line_with_nl[: -len(nl)] if nl else line_with_nl
        code, comment = split_comment(body)
        patched_code = fn(code, col_1based)
        new_lines[idx] = patched_code + comment + nl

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
        print(f"[NOOP] {path} already patched.")
        return

    print(diff)
    if not dry_run:
        bak = path.with_suffix(path.suffix + ".bak")
        if not bak.exists():
            shutil.copy2(path, bak)
        path.write_text("".join(new_lines), encoding="utf-8")
        print(f"[PATCHED] {path} (backup at {bak})")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--dry-run", action="store_true", help="Print diff without modifying files")
    parser.add_argument("--build", action="store_true", help="Build both patched modules via lake")
    args = parser.parse_args()

    apply_line_patches(
        Path("Imscribing/Shtuka/GlobalRayClassGeneration.lean"),
        {
            103: (12, patch_global_103),
            110: (65, patch_global_110),
            265: (33, patch_global_265),
            315: (61, patch_global_315),
        },
        dry_run=args.dry_run,
    )

    apply_line_patches(
        Path("Imscribing/Millennium/ClinkStarkBridge.lean"),
        {
            1603: (43, patch_clink_decide),
            1604: (55, patch_clink_decide),
            1605: (60, patch_clink_decide),
            2098: (27, patch_clink_decide),
        },
        dry_run=args.dry_run,
    )

    if args.build and not args.dry_run:
        cmd = [
            "lake",
            "build",
            "Imscribing.Shtuka.GlobalRayClassGeneration",
            "Imscribing.Millennium.ClinkStarkBridge",
        ]
        print("[RUN]", " ".join(cmd))
        return subprocess.call(cmd)
    return 0


if __name__ == "__main__":
    sys.exit(main())
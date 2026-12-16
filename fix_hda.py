#!/usr/bin/env python3
"""
Final patch for line 265 in Imscribing/Shtuka/GlobalRayClassGeneration.lean:
Replaces the tactic at `have hda` with the exact closed term proof:
  (mul_right_comm a b⁻¹ c).trans ((congrArg (· * b⁻¹) (mul_comm a c)).trans (mul_right_comm c a b⁻¹))
"""

from __future__ import annotations
import difflib
import re
import shutil
import subprocess
import sys
from pathlib import Path

TERM_PROOF = "(mul_right_comm a b⁻¹ c).trans ((congrArg (· * b⁻¹) (mul_comm a c)).trans (mul_right_comm c a b⁻¹))"


def main() -> int:
    path = Path("Imscribing/Shtuka/GlobalRayClassGeneration.lean")
    if not path.exists():
        print(f"Error: {path} not found.", file=sys.stderr)
        return 1

    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    orig_lines = list(lines)

    # 1. Locate the line around 260-270 containing `hda` or `d * c = c' * a`
    target_idx = None
    for i in range(250, min(275, len(lines))):
        if "hda" in lines[i] or ("d * c" in lines[i] and "c' * a" in lines[i]):
            target_idx = i
            break

    if target_idx is None:
        # Fallback to line 265 (0-indexed 264)
        target_idx = 264

    line_str = lines[target_idx]
    nl = "\r\n" if line_str.endswith("\r\n") else "\n"
    indent_match = re.match(r"^(\s*)", line_str)
    indent = indent_match.group(1) if indent_match else "    "

    # Replace line target_idx with the clean closed term assignment
    lines[target_idx] = f"{indent}have hda : d * c = c' * a := {TERM_PROOF}{nl}"

    # If the subsequent line (line 266) was an orphaned tactic body from an earlier patch, clean it
    next_idx = target_idx + 1
    if next_idx < len(lines):
        next_str = lines[next_idx].strip()
        if any(
            kw in next_str
            for kw in [
                "group",
                "ac_rfl",
                "try dsimp",
                "first |",
                "unexpected token",
            ]
        ):
            # Comment out the leftover tactic line
            lines[next_idx] = (
                f"{indent}-- cleaned orphaned tactic: {next_str}{nl}"
            )

    diff = "".join(
        difflib.unified_diff(
            orig_lines,
            lines,
            fromfile=f"a/{path}",
            tofile=f"b/{path}",
            n=3,
        )
    )

    if not diff:
        print(f"[NOOP] {path} already up-to-date.")
    else:
        print(diff)
        bak = path.with_suffix(".lean.bak_hda")
        shutil.copy2(path, bak)
        path.write_text("".join(lines), encoding="utf-8")
        print(f"[PATCHED] {path}")

    # Build and verify
    cmd = ["lake", "build", "Imscribing.Shtuka.GlobalRayClassGeneration"]
    print("[RUN]", " ".join(cmd))
    return subprocess.call(cmd)


if __name__ == "__main__":
    sys.exit(main())
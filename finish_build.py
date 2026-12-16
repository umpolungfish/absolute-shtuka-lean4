#!/usr/bin/env python3
"""
Cleans up lines 260-272 in Imscribing/Shtuka/GlobalRayClassGeneration.lean:
Replaces the `have hda` declaration and its old tactic body with:
  have hda : d * c = c' * a := by
    exact (mul_right_comm a b⁻¹ c).trans
      ((congrArg (· * b⁻¹) (mul_comm a c)).trans (mul_right_comm c a b⁻¹))
"""

from __future__ import annotations
import difflib
import re
import shutil
import subprocess
import sys
from pathlib import Path


def main() -> int:
    path = Path("Imscribing/Shtuka/GlobalRayClassGeneration.lean")
    if not path.exists():
        print(f"Error: {path} not found.", file=sys.stderr)
        return 1

    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    orig_lines = list(lines)

    # 1. Locate `have hda` around lines 255-270
    start_idx = None
    for i in range(250, min(275, len(lines))):
        if "have hda" in lines[i] or ("hda" in lines[i] and ("d * c" in lines[i] or "b⁻¹" in lines[i])):
            start_idx = i
            break

    if start_idx is None:
        start_idx = 264  # line 265

    # Determine indentation
    m = re.match(r"^(\s*)", lines[start_idx])
    indent = m.group(1) if m else "    "

    # 2. Find where the old body ends (look for the next outer tactic: `rw [hda`, `have`, `show`, `exact`)
    end_idx = start_idx + 1
    while end_idx < len(lines):
        line_strip = lines[end_idx].strip()
        # If line contains the continuation of the proof (using hda or another step)
        if (
            re.match(r"^(rw|have|exact|show|apply|refine)\b", line_strip)
            and "hda :" not in line_strip
            and "dsimp" not in line_strip
            and "ac_rfl" not in line_strip
            and "group" not in line_strip
            and "cleaned orphaned" not in line_strip
        ):
            break
        # If indentation popped back out
        if line_strip and len(lines[end_idx]) - len(lines[end_idx].lstrip()) < len(indent):
            break
        end_idx += 1

    nl = "\r\n" if lines[start_idx].endswith("\r\n") else "\n"

    # 3. Construct the clean replacement block
    replacement = [
        f"{indent}have hda : d * c = c' * a := by{nl}",
        f"{indent}  exact (mul_right_comm a b⁻¹ c).trans{nl}",
        f"{indent}    ((congrArg (· * b⁻¹) (mul_comm a c)).trans (mul_right_comm c a b⁻¹)){nl}",
    ]

    # Replace the slice [start_idx : end_idx]
    lines[start_idx:end_idx] = replacement

    diff = "".join(
        difflib.unified_diff(
            orig_lines,
            lines,
            fromfile=f"a/{path}",
            tofile=f"b/{path}",
            n=3,
        )
    )

    print("=== PROPOSED DIFF ===")
    print(diff)

    bak = path.with_suffix(".lean.bak_clean")
    shutil.copy2(path, bak)
    path.write_text("".join(lines), encoding="utf-8")
    print(f"[PATCHED] {path}")

    # 4. Run build
    cmd = ["lake", "build", "Imscribing.Shtuka.GlobalRayClassGeneration"]
    print("[RUN]", " ".join(cmd))
    res = subprocess.call(cmd)
    if res == 0:
        print("\n=== SUCCESS: Building full Imscribing target ===")
        return subprocess.call(["lake", "build", "Imscribing"])
    return res


if __name__ == "__main__":
    sys.exit(main())
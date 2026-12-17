#!/usr/bin/env python3
"""
Self-verifying patcher for Imscribing/Shtuka/AbsoluteShtukaStarkIntegration.lean.
Always restores cleanly from AbsoluteShtukaStarkIntegration.lean.orig if present.
"""

from __future__ import annotations

import difflib
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple


DEFAULT_REPO = Path("/home/mrnob0dy666/imsgct/absolute-shtuka-lean4")
TARGET_REL = Path("Imscribing/Shtuka/AbsoluteShtukaStarkIntegration.lean")

OPEN_BRACKETS = {"(", "{", "[", "⟨", "«"}
CLOSE_BRACKETS = {")": "(", "}": "{", "]": "[", "⟩": "⟨", "»": "«"}
ATOM_RE = r"(\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)"
OPT_NS_RE = r"(?:[A-Za-z_][A-Za-z0-9_.']*\.)?"


@dataclass
class DeclInfo:
    name: str
    kind: str
    module: str
    namespace: str
    full_name: str
    file: Path
    outer_start: int
    start: int
    end: int
    binders: str
    return_type: str
    body: str


def skip_comment_or_string(src: str, i: int) -> Optional[int]:
    n = len(src)
    if src.startswith("--", i):
        j = src.find("\n", i)
        return n if j == -1 else j + 1
    if src.startswith("/-", i):
        depth = 1
        j = i + 2
        while j < n and depth > 0:
            if src.startswith("/-", j):
                depth += 1
                j += 2
            elif src.startswith("-/", j):
                depth -= 1
                j += 2
            else:
                j += 1
        return j
    if src[i] == '"':
        j = i + 1
        while j < n:
            if src[j] == "\\":
                j += 2
            elif src[j] == '"':
                return j + 1
            else:
                j += 1
        return n
    if src[i] == "'":
        prev = src[i - 1] if i > 0 else " "
        if not (prev.isalnum() or prev in "_'"):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                return i + 3
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                return i + 4
    return None


def compute_outer_start(src: str, mod_start: int) -> int:
    """Walk backwards across whitespace, attributes, and `/-- ... -/` doc comments."""
    pos = mod_start
    while pos > 0:
        j = pos
        while j > 0 and src[j - 1] in " \t\r\n":
            j -= 1
        if j >= 2 and src[j - 2:j] == "-/":
            depth = 1
            k = j - 2
            while k > 0 and depth > 0:
                if k >= 2 and src[k - 2:k] == "-/":
                    depth += 1
                    k -= 2
                elif k >= 2 and src[k - 2:k] == "/-":
                    depth -= 1
                    k -= 2
                else:
                    k -= 1
            if depth == 0 and src.startswith("/--", k):
                pos = k
                continue
        break
    return pos


def parse_decl_at(src: str, outer_start: int, decl_start: int, name: str, kind: str,
                  module: str, namespace: str, file: Path) -> Optional[DeclInfo]:
    n = len(src)
    m = re.match(rf"{re.escape(kind)}\s+{re.escape(name)}\b", src[decl_start:])
    if not m:
        return None
    i = decl_start + m.end()
    stack: List[str] = []
    colon_idx: Optional[int] = None
    assign_idx: Optional[int] = None

    while i < n:
        nxt = skip_comment_or_string(src, i)
        if nxt is not None:
            i = nxt
            continue
        ch = src[i]
        if ch in OPEN_BRACKETS:
            stack.append(ch)
            i += 1
            continue
        if ch in CLOSE_BRACKETS:
            if stack and stack[-1] == CLOSE_BRACKETS[ch]:
                stack.pop()
            i += 1
            continue
        if not stack:
            if src.startswith(":=", i):
                assign_idx = i
                break
            if ch == ":" and colon_idx is None:
                if i + 1 < n and src[i + 1] == ":":
                    i += 2
                    continue
                colon_idx = i
        i += 1

    if colon_idx is None or assign_idx is None:
        return None

    binders = src[decl_start + m.end():colon_idx].strip()
    return_type = src[colon_idx + 1:assign_idx].strip()

    body_start = assign_idx + 2
    cmd_re = re.compile(
        r"\n(?=(?:/--|\s*@\[|private\s|protected\s|noncomputable\s|unsafe\s|partial\s|"
        r"theorem\b|lemma\b|def\b|abbrev\b|structure\b|inductive\b|class\b|instance\b|"
        r"axiom\b|opaque\b|namespace\b|section\b|end\b|open\b|variable\b|universe\b|"
        r"#check\b|#print\b|#eval\b|set_option\b))"
    )
    end_match = cmd_re.search(src, body_start)
    decl_end = end_match.start() if end_match else n
    body = src[body_start:decl_end].strip()

    full_name = f"{namespace}.{name}" if namespace else name
    return DeclInfo(
        name=name,
        kind=kind,
        module=module,
        namespace=namespace,
        full_name=full_name,
        file=file,
        outer_start=outer_start,
        start=decl_start,
        end=decl_end,
        binders=binders,
        return_type=return_type,
        body=body,
    )


def find_decl_spans(src: str, module: str, file: Path) -> List[DeclInfo]:
    decls: List[DeclInfo] = []
    ns_stack: List[Tuple[str, str]] = []
    n = len(src)
    i = 0

    decl_pat = re.compile(
        r"(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
        r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )
    ns_pat = re.compile(r"namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\b")
    sec_pat = re.compile(r"section(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\b")
    end_pat = re.compile(r"end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\b")

    while i < n:
        nxt = skip_comment_or_string(src, i)
        if nxt is not None:
            i = nxt
            continue

        if i == 0 or src[i - 1] == "\n":
            m_ns = ns_pat.match(src, i)
            if m_ns:
                for part in m_ns.group(1).split("."):
                    ns_stack.append(("ns", part))
                i = m_ns.end()
                continue

            m_sec = sec_pat.match(src, i)
            if m_sec:
                ns_stack.append(("sec", m_sec.group(1) or ""))
                i = m_sec.end()
                continue

            m_end = end_pat.match(src, i)
            if m_end:
                target = m_end.group(1)
                if not target:
                    if ns_stack:
                        ns_stack.pop()
                else:
                    for _ in target.split("."):
                        if ns_stack:
                            ns_stack.pop()
                i = m_end.end()
                continue

            m_decl = decl_pat.match(src, i)
            if m_decl:
                kind, name = m_decl.group(1), m_decl.group(2)
                kw_pos = src.rfind(kind, m_decl.start(), m_decl.end())
                outer_pos = compute_outer_start(src, m_decl.start())
                cur_ns = ".".join(p for tag, p in ns_stack if tag == "ns" and p)
                info = parse_decl_at(src, outer_pos, kw_pos, name, kind, module, cur_ns, file)
                if info is not None:
                    decls.append(info)
                    i = info.end
                    continue

        i += 1

    return decls


def path_to_module(repo: Path, file: Path) -> str:
    return ".".join(file.relative_to(repo).with_suffix("").parts)


def scan_repo_decls(repo: Path) -> Dict[str, List[DeclInfo]]:
    index: Dict[str, List[DeclInfo]] = {}
    for f in sorted((repo / "Imscribing").rglob("*.lean")):
        src = f.read_text(encoding="utf-8")
        mod = path_to_module(repo, f)
        for d in find_decl_spans(src, mod, f):
            index.setdefault(d.name, []).append(d)
    return index


def get_decl_span_offsets(src: str, decl: DeclInfo) -> Tuple[int, int, int, int]:
    n = len(src)
    m = re.match(rf"{re.escape(decl.kind)}\s+{re.escape(decl.name)}\b", src[decl.start:])
    assert m is not None
    i = decl.start + m.end()
    stack: List[str] = []
    colon_pos = -1
    assign_pos = -1
    while i < n:
        nxt = skip_comment_or_string(src, i)
        if nxt is not None:
            i = nxt
            continue
        ch = src[i]
        if ch in OPEN_BRACKETS:
            stack.append(ch)
            i += 1
            continue
        if ch in CLOSE_BRACKETS:
            if stack and stack[-1] == CLOSE_BRACKETS[ch]:
                stack.pop()
            i += 1
            continue
        if not stack:
            if src.startswith(":=", i):
                assign_pos = i
                break
            if ch == ":" and colon_pos == -1:
                if i + 1 < n and src[i + 1] == ":":
                    i += 2
                    continue
                colon_pos = i
        i += 1
    assert colon_pos != -1 and assign_pos != -1
    return colon_pos, assign_pos, assign_pos + 2, decl.end


def replace_span(src: str, start: int, end: int, new_text: str) -> str:
    return src[:start] + new_text + src[end:]


def run_lean_probe(repo: Path, lean_code: str) -> Tuple[int, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(repo), delete=False) as tf:
        tf.write(lean_code)
        tf_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tf_path)],
            cwd=str(repo),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=120,
        )
        return proc.returncode, proc.stdout
    finally:
        tf_path.unlink(missing_ok=True)


def extract_check_type(output: str) -> Optional[str]:
    sentinel = "___PROBE_BEGIN___"
    sidx = output.rfind(sentinel)
    tail = output[sidx + len(sentinel):] if sidx != -1 else output
    idx = tail.rfind("info:")
    if idx == -1:
        return None
    payload = tail[idx + len("info:"):].strip()
    loc_m = re.search(r"\n[^\s:]+:\d+:\d+:", payload)
    if loc_m:
        payload = payload[:loc_m.start()].strip()
    stack: List[str] = []
    i = 0
    while i < len(payload):
        nxt = skip_comment_or_string(payload, i)
        if nxt is not None:
            i = nxt
            continue
        ch = payload[i]
        if ch in OPEN_BRACKETS:
            stack.append(ch)
        elif ch in CLOSE_BRACKETS and stack and stack[-1] == CLOSE_BRACKETS[ch]:
            stack.pop()
        elif not stack and ch == ":" and not payload.startswith(":=", i) and not payload.startswith("::", i):
            return payload[i + 1:].strip()
        i += 1
    return None


def probe_expr_type(
    repo: Path,
    context_prefix: str,
    expr: str,
    binders: str = "",
    pp_proofs: bool = False,
) -> Tuple[Optional[str], str]:
    var_line = f"variable {binders}\n" if binders.strip() else ""
    code = (
        f"{context_prefix}\n"
        f"section _ProbeSec\n"
        f"{var_line}"
        f"set_option pp.proofs {'true' if pp_proofs else 'false'}\n"
        f"set_option pp.universes false\n"
        f"set_option pp.notation true\n"
        f"#eval IO.println \"___PROBE_BEGIN___\"\n"
        f"#check ({expr})\n"
        f"end _ProbeSec\n"
    )
    rc, out = run_lean_probe(repo, code)
    if rc != 0:
        return None, out
    return extract_check_type(out), out


def verify_theorem_compiles(
    repo: Path,
    context_prefix: str,
    binders: str,
    ret_type: str,
    proof_expr: str,
) -> Tuple[bool, str]:
    code = (
        f"{context_prefix}\n"
        f"theorem _verify_tmp {binders} :\n"
        f"    ({ret_type}) :=\n"
        f"  {proof_expr}\n"
    )
    rc, out = run_lean_probe(repo, code)
    return (rc == 0 and "sorry" not in out), out


def probe_and_verify_type(
    repo: Path,
    context_prefix: str,
    binders: str,
    probe_term: str,
    verify_proof_expr: str,
    fallback_candidates: Optional[List[str]] = None,
) -> Optional[str]:
    candidates: List[str] = []
    diag_log: List[str] = []

    t_false, out_false = probe_expr_type(repo, context_prefix, probe_term, binders=binders, pp_proofs=False)
    if t_false:
        if "⋯" not in t_false:
            candidates.append(t_false)
        else:
            candidates.append(t_false.replace("⋯", "(mul_pos (by norm_num) r.property)"))
            candidates.append(t_false.replace("⋯", "(by positivity)"))
            candidates.append(t_false.replace("⋯", "(by decide)"))
            candidates.append(t_false.replace("⋯", "(by simp_all)"))
    else:
        diag_log.append(f"[pp.proofs=false probe failed]\n{out_false}")

    t_true, out_true = probe_expr_type(repo, context_prefix, probe_term, binders=binders, pp_proofs=True)
    if t_true and "⋯" not in t_true:
        candidates.append(t_true)
    elif not t_true:
        diag_log.append(f"[pp.proofs=true probe failed]\n{out_true}")

    if fallback_candidates:
        candidates.extend(fallback_candidates)

    for cand in candidates:
        ok, vout = verify_theorem_compiles(repo, context_prefix, binders, cand, verify_proof_expr)
        if ok:
            return cand
        diag_log.append(f"[verify failed]\n{cand}\n---\n{vout}")

    print("\n".join(diag_log), file=sys.stderr)
    return None


def find_working_epsilon_proof(repo: Path, context_up_to_arch: str, d: DeclInfo) -> str:
    lhs = d.return_type.split("=", 1)[0].strip() if "=" in d.return_type else "realEmbedding2048 (starkUnit shtuka2048.tower)"
    bridge_prefix = (
        f"have h_emb : {lhs} = AbsoluteShtukaTower.epsilonReal 2048 := realEmbedding2048_starkUnit\n"
    )

    candidates: List[str] = [
        f"by\n    {bridge_prefix}    exact h_emb",
    ]
    for mod_hint in ("ClinkStarkBridge", "AbsoluteShtukaTower"):
        for p in (repo / "Imscribing").rglob(f"*{mod_hint}*.lean"):
            txt = p.read_text(encoding="utf-8")
            for m in re.finditer(r"(?:theorem|lemma)\s+([A-Za-z0-9_']*epsilon[A-Za-z0-9_']*)", txt):
                nm = m.group(1)
                candidates.append(f"by\n    {bridge_prefix}    rw [h_emb]\n    exact {mod_hint}.{nm}")
                candidates.append(f"by\n    {bridge_prefix}    rw [h_emb]\n    exact {nm}")

    candidates.extend([
        f"by\n    {bridge_prefix}    rw [h_emb]\n    unfold AbsoluteShtukaTower.epsilonReal ClinkStarkBridge.epsilonReal\n    norm_num",
        f"by\n    {bridge_prefix}    rw [h_emb]\n    unfold AbsoluteShtukaTower.epsilonReal ClinkStarkBridge.epsilonReal\n    ring_nf",
        f"by\n    {bridge_prefix}    rw [h_emb]\n    unfold AbsoluteShtukaTower.epsilonReal ClinkStarkBridge.epsilonReal\n    simp only [sicDiscriminant]\n    norm_num",
        f"by\n    {bridge_prefix}    rw [h_emb]\n    unfold AbsoluteShtukaTower.epsilonReal ClinkStarkBridge.epsilonReal\n    congr 1 <;> norm_num",
        f"by\n    {bridge_prefix}    rw [h_emb]\n    unfold AbsoluteShtukaTower.epsilonReal ClinkStarkBridge.epsilonReal\n    congr 2 <;> norm_num",
        (
            f"by\n"
            f"    {bridge_prefix}"
            f"    rw [h_emb]\n"
            f"    have hmul : ClinkStarkBridge.epsilonReal 2048 * ClinkStarkBridge.epsilonConjReal 2048 = 1 :=\n"
            f"      stark_master_closure_unconditional.1.1\n"
            f"    have hsum : ClinkStarkBridge.epsilonReal 2048 + ClinkStarkBridge.epsilonConjReal 2048 = 2047 :=\n"
            f"      stark_master_closure_unconditional.1.2.1\n"
            f"    have hc_gt : 2046 < ClinkStarkBridge.epsilonReal 2048 :=\n"
            f"      stark_master_closure_unconditional.1.2.2.1\n"
            f"    have hc_quad : (ClinkStarkBridge.epsilonReal 2048) ^ 2 -\n"
            f"        2047 * ClinkStarkBridge.epsilonReal 2048 + 1 = 0 := by\n"
            f"      nlinarith\n"
            f"    have ha_gt : 1 < AbsoluteShtukaTower.epsilonReal 2048 := by\n"
            f"      unfold AbsoluteShtukaTower.epsilonReal\n"
            f"      have hsq : (2045 : ℝ) < Real.sqrt 4190205 := by\n"
            f"        rw [Real.lt_sqrt (by norm_num)]\n"
            f"        norm_num\n"
            f"      linarith\n"
            f"    have ha_quad : (AbsoluteShtukaTower.epsilonReal 2048) ^ 2 -\n"
            f"        2047 * AbsoluteShtukaTower.epsilonReal 2048 + 1 = 0 := by\n"
            f"      unfold AbsoluteShtukaTower.epsilonReal\n"
            f"      have hsq : Real.sqrt 4190205 ^ 2 = 4190205 := Real.sq_sqrt (by norm_num)\n"
            f"      nlinarith\n"
            f"    have hfac : (AbsoluteShtukaTower.epsilonReal 2048 - ClinkStarkBridge.epsilonReal 2048) *\n"
            f"        (AbsoluteShtukaTower.epsilonReal 2048 + ClinkStarkBridge.epsilonReal 2048 - 2047) = 0 := by\n"
            f"      linear_combination ha_quad - hc_quad\n"
            f"    rcases mul_eq_zero.mp hfac with h | h\n"
            f"    · exact sub_eq_zero.mp h\n"
            f"    · linarith"
        ),
    ])

    for cand in candidates:
        ok, _ = verify_theorem_compiles(repo, context_up_to_arch, d.binders, d.return_type, cand)
        if ok:
            return cand

    raise RuntimeError(f"Could not find a compiling proof for {d.name}; check ClinkStarkBridge.epsilonReal definition.")


def parse_binders_names_and_types(binders: str) -> List[Tuple[str, str]]:
    res: List[Tuple[str, str]] = []
    i = 0
    n = len(binders)
    while i < n:
        if binders[i] in "({[":
            close = {"(": ")", "{": "}", "[": "]"}[binders[i]]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if binders[j] == binders[i]:
                    depth += 1
                elif binders[j] == close:
                    depth -= 1
                j += 1
            inner = binders[i + 1:j - 1].strip()
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                for var in lhs.strip().split():
                    res.append((var, rhs.strip()))
            i = j
        else:
            i += 1
    return res


def ensure_import(src: str, module: str) -> str:
    imp_line = f"import {module}"
    if re.search(rf"^\s*import\s+{re.escape(module)}\b", src, re.M):
        return src
    last_imp = None
    for m in re.finditer(r"^\s*import\s+\S+.*$", src, re.M):
        last_imp = m
    if last_imp:
        pos = last_imp.end()
        return src[:pos] + "\n" + imp_line + src[pos:]
    return imp_line + "\n" + src


def patch_file(repo: Path) -> int:
    target = repo / TARGET_REL
    if not target.exists():
        print(f"Target file not found: {target}", file=sys.stderr)
        return 1

    orig_backup = target.with_suffix(".lean.orig")
    if orig_backup.exists():
        orig_src = orig_backup.read_text(encoding="utf-8")
        print(f"Restoring clean baseline from: {orig_backup}")
    else:
        orig_src = target.read_text(encoding="utf-8")
        orig_backup.write_text(orig_src, encoding="utf-8")
        print(f"Created backup: {orig_backup}")

    src = orig_src
    print("Scanning repository declarations...")
    repo_index = scan_repo_decls(repo)

    sic1_decls = repo_index.get("sic1_nonsplit_obstruction", [])
    sic1_decl: Optional[DeclInfo] = sic1_decls[0] if sic1_decls else None
    if sic1_decl:
        print(f"Found sic1_nonsplit_obstruction: {sic1_decl.full_name} in {sic1_decl.module}")
        src = ensure_import(src, sic1_decl.module)
    else:
        print("Warning: sic1_nonsplit_obstruction not found in Imscribing/", file=sys.stderr)

    target_mod = path_to_module(repo, target)

    def refresh_decls() -> Tuple[List[DeclInfo], Dict[str, DeclInfo]]:
        ds = find_decl_spans(src, target_mod, target)
        return ds, {d.name: d for d in ds}

    # -------------------------------------------------------------------------
    # Fix 1: shtuka2048_stark_unit_archimedean (line ~72)
    # -------------------------------------------------------------------------
    _, by_name = refresh_decls()
    if "shtuka2048_stark_unit_archimedean" in by_name:
        d = by_name["shtuka2048_stark_unit_archimedean"]
        _, _, body_start, decl_end = get_decl_span_offsets(src, d)
        arch_proof = find_working_epsilon_proof(repo, src[:d.outer_start], d)
        src = replace_span(src, body_start, decl_end, "\n  " + arch_proof + "\n")
        print("Patched & verified shtuka2048_stark_unit_archimedean")

    # -------------------------------------------------------------------------
    # Fix 2: shtuka2048_finite_artin_generator_laws (line ~130)
    # -------------------------------------------------------------------------
    _, by_name = refresh_decls()
    if "shtuka2048_finite_artin_generator_laws" in by_name:
        d = by_name["shtuka2048_finite_artin_generator_laws"]
        _, _, body_start, decl_end = get_decl_span_offsets(src, d)
        new_body = (
            "\n  ⟨AdelicSpecZFlow.adelicGalois2048_laws.2.1,\n"
            "    AdelicSpecZFlow.adelicGalois2048_laws.2.2.1,\n"
            "    AdelicSpecZFlow.adelicGalois2048_laws.1⟩\n"
        )
        src = replace_span(src, body_start, decl_end, new_body)
        print("Patched shtuka2048_finite_artin_generator_laws")

    # -------------------------------------------------------------------------
    # Fix 3: shtuka2048_adelic_reciprocity (line ~152)
    # -------------------------------------------------------------------------
    _, by_name = refresh_decls()
    if "shtuka2048_adelic_reciprocity" in by_name:
        d = by_name["shtuka2048_adelic_reciprocity"]
        colon_pos, assign_pos, _, _ = get_decl_span_offsets(src, d)
        m_call = re.search(
            rf"({OPT_NS_RE}glued_adelic_reciprocity_2048(?:\s+{ATOM_RE}\s+{ATOM_RE})?)",
            d.return_type,
        )
        if m_call:
            call_expr = m_call.group(1)
            prefix = d.return_type[:m_call.start()]
            suffix = d.return_type[m_call.end():]
            m_fa = re.match(r"^\s*∀\s*(.+?),\s*$", prefix, re.S)
            if m_fa:
                fa_vars = m_fa.group(1).strip()
                probe_term = f"fun {fa_vars} => {call_expr}"
                verified_prop = probe_and_verify_type(
                    repo, src[:d.outer_start], d.binders, probe_term, d.body
                )
                if not verified_prop:
                    raise RuntimeError(f"Failed to verify Prop type for {probe_term} in shtuka2048_adelic_reciprocity")
                new_ret = f"{verified_prop}{suffix}"
            else:
                verified_prop = probe_and_verify_type(
                    repo, src[:d.outer_start], d.binders, call_expr, d.body
                )
                if not verified_prop:
                    raise RuntimeError(f"Failed to verify Prop type for {call_expr} in shtuka2048_adelic_reciprocity")
                new_ret = f"{prefix}({verified_prop}){suffix}"

            src = replace_span(src, colon_pos + 1, assign_pos, "\n    " + new_ret + " ")
            print("Patched & verified shtuka2048_adelic_reciprocity")

    # -------------------------------------------------------------------------
    # Fix 4: d2048_unconditional_stark_endpoint (line ~165)
    # -------------------------------------------------------------------------
    _, by_name = refresh_decls()
    if "d2048_unconditional_stark_endpoint" in by_name:
        d = by_name["d2048_unconditional_stark_endpoint"]
        colon_pos, assign_pos, _, _ = get_decl_span_offsets(src, d)
        verified_prop = probe_and_verify_type(
            repo, src[:d.outer_start], d.binders, d.return_type.strip(), d.body
        )
        if not verified_prop:
            raise RuntimeError("Failed to verify Prop type for d2048_unconditional_stark_endpoint")
        src = replace_span(src, colon_pos + 1, assign_pos, "\n    " + verified_prop + " ")
        print("Patched & verified d2048_unconditional_stark_endpoint")

    # -------------------------------------------------------------------------
    # Fix 5: sic1_nonsplit_obstruction wrapper theorem (lines ~171-172)
    # -------------------------------------------------------------------------
    target_decls, _ = refresh_decls()
    sic1_wrapper_name: Optional[str] = None
    for d in target_decls:
        if "sic1_nonsplit_obstruction" in d.return_type and "glued_absolute_shtuka_2048" not in d.return_type:
            if not sic1_decl:
                raise RuntimeError("sic1_nonsplit_obstruction not found in repository")
            colon_pos, assign_pos, body_start, decl_end = get_decl_span_offsets(src, d)
            sic1_candidates = [
                sic1_decl.full_name,
                f"{sic1_decl.module}.{sic1_decl.name}",
                sic1_decl.name,
            ]
            chosen_ref: Optional[str] = None
            verified_prop: Optional[str] = None
            for ref in sic1_candidates:
                t_ok, _ = probe_expr_type(repo, src[:d.outer_start], ref, binders=d.binders, pp_proofs=False)
                if t_ok is not None:
                    chosen_ref = ref
                    verified_prop = probe_and_verify_type(
                        repo, src[:d.outer_start], d.binders, ref, ref
                    )
                    if verified_prop:
                        break
            if not chosen_ref or not verified_prop:
                raise RuntimeError(f"Failed to resolve/verify sic1_nonsplit_obstruction ({sic1_candidates})")
            new_body = re.sub(rf"{OPT_NS_RE}sic1_nonsplit_obstruction", chosen_ref, d.body)
            src = replace_span(src, body_start, decl_end, "\n  " + new_body + "\n")
            src = replace_span(src, colon_pos + 1, assign_pos, "\n    " + verified_prop + " ")
            sic1_wrapper_name = d.name
            print(f"Patched & verified {d.name} ({chosen_ref})")
            break

    # -------------------------------------------------------------------------
    # Fix 6: absolute_shtuka_benchmark_family (line ~187)
    # -------------------------------------------------------------------------
    _, by_name = refresh_decls()
    if "absolute_shtuka_benchmark_family" in by_name:
        d = by_name["absolute_shtuka_benchmark_family"]
        colon_pos, assign_pos, _, _ = get_decl_span_offsets(src, d)
        verified_prop = probe_and_verify_type(
            repo, src[:d.outer_start], d.binders, d.return_type.strip(), d.body
        )
        if not verified_prop:
            raise RuntimeError("Failed to verify Prop type for absolute_shtuka_benchmark_family")
        src = replace_span(src, colon_pos + 1, assign_pos, "\n    " + verified_prop + " ")
        print("Patched & verified absolute_shtuka_benchmark_family")

    # -------------------------------------------------------------------------
    # Fix 7: Master theorem (lines ~230+)
    # -------------------------------------------------------------------------
    target_decls, by_name = refresh_decls()
    master: Optional[DeclInfo] = None
    for d in target_decls:
        if "glued_absolute_shtuka_2048" in d.return_type and "specZ_transition_is_cech_coboundary" in d.return_type:
            master = d
            break

    if master is not None:
        colon_pos, assign_pos, body_start, decl_end = get_decl_span_offsets(src, master)
        ret = master.return_type
        body = master.body
        probe_ctx = src[:master.outer_start]

        # 7a. glued_absolute_shtuka_2048 <a1> <a2>
        m_glued = re.search(rf"({OPT_NS_RE}glued_absolute_shtuka_2048\s+{ATOM_RE}\s+{ATOM_RE})", ret)
        if m_glued:
            call_expr = m_glued.group(1)
            prop = probe_and_verify_type(repo, probe_ctx, master.binders, call_expr, call_expr)
            if not prop:
                raise RuntimeError(f"Failed to verify Prop type for {call_expr}")
            ret = ret[:m_glued.start()] + f"({prop})" + ret[m_glued.end():]

        # 7b. Zero-arg integration theorems already fixed in `by_name`
        zero_arg_names = [
            "shtuka2048_ks_is_stark_derivative",
            "shtuka2048_stark_unit_archimedean",
            "shtuka2048_ks_plectic_laws",
            "shtuka2048_finite_galois_component",
            "shtuka2048_finite_artin_generator_laws",
            "d2048_class_number_is_64",
            "d2048_unconditional_stark_endpoint",
            "absolute_shtuka_benchmark_family",
        ]
        if sic1_wrapper_name:
            zero_arg_names.append(sic1_wrapper_name)
        for thm_name in zero_arg_names:
            if thm_name in by_name:
                pat = rf"{OPT_NS_RE}{re.escape(thm_name)}\b"
                if re.search(pat, ret):
                    ret = re.sub(pat, f"({by_name[thm_name].return_type})", ret)

        # 7c. shtuka2048_adelic_reciprocity (with or without explicit args)
        m_rec = re.search(
            rf"({OPT_NS_RE}shtuka2048_adelic_reciprocity(?:\s+{ATOM_RE}\s+{ATOM_RE})?)",
            ret,
        )
        if m_rec and "shtuka2048_adelic_reciprocity" in by_name:
            rec_d = by_name["shtuka2048_adelic_reciprocity"]
            if m_rec.group(2):
                prop = probe_and_verify_type(repo, probe_ctx, master.binders, m_rec.group(1), m_rec.group(1))
                if not prop:
                    raise RuntimeError(f"Failed to verify {m_rec.group(1)}")
            elif rec_d.binders.strip():
                prop = f"∀ {rec_d.binders}, ({rec_d.return_type})"
            else:
                prop = rec_d.return_type
            ret = ret[:m_rec.start()] + f"({prop})" + ret[m_rec.end():]

        # 7d. d12_quartic_plectic_degeneracy (resolve implicit parameter cleanly)
        if re.search(rf"{OPT_NS_RE}d12_quartic_plectic_degeneracy\b", ret):
            d12_decl = by_name.get("d12_quartic_plectic_degeneracy") or (repo_index.get("d12_quartic_plectic_degeneracy") or [None])[0]
            if d12_decl is not None:
                d12_params = parse_binders_names_and_types(d12_decl.binders)
                if d12_params:
                    bind_str = " ".join(f"({v} : {t})" for v, t in d12_params)
                    d12_prop = f"∀ {bind_str}, ({d12_decl.return_type})"
                    arg_names = " ".join(v for v, _ in d12_params)
                    body = re.sub(
                        rf"{OPT_NS_RE}d12_quartic_plectic_degeneracy\b",
                        f"(fun {arg_names} => @{d12_decl.name} {arg_names})",
                        body,
                    )
                else:
                    d12_prop = d12_decl.return_type
                ret = re.sub(rf"{OPT_NS_RE}d12_quartic_plectic_degeneracy\b", f"({d12_prop})", ret)

        # 7e. specZ_transition_is_cech_coboundary <cov>
        def repl_cech(m: re.Match) -> str:
            cov = m.group(1)
            return (
                f"(AbsoluteShtukaSpecZ.baseGluingMatrix {cov} =\n"
                f"      AbsoluteShtukaSpecZ.CechGauge.upperUnipotent (-AbsoluteShtukaSpecZ.CechGauge.gaugePOnOverlap {cov}) *\n"
                f"        AbsoluteShtukaSpecZ.CechGauge.upperUnipotent (AbsoluteShtukaSpecZ.CechGauge.gaugeQOnOverlap {cov}))"
            )

        ret = re.sub(rf"{OPT_NS_RE}specZ_transition_is_cech_coboundary\s+{ATOM_RE}", repl_cech, ret)

        # 7f. specZ_stabilized_transition_is_cech_coboundary <cov> <n>
        def repl_stab(m: re.Match) -> str:
            cov, nn = m.group(1), m.group(2)
            return (
                f"(AbsoluteShtukaSpecZ.stabilizedCocycle {cov} {nn} =\n"
                f"      AbsoluteShtukaSpecZ.CechGauge.upperUnipotentStabilized {nn}\n"
                f"          (-AbsoluteShtukaSpecZ.CechGauge.gaugePOnOverlap {cov}) *\n"
                f"        AbsoluteShtukaSpecZ.CechGauge.upperUnipotentStabilized {nn}\n"
                f"          (AbsoluteShtukaSpecZ.CechGauge.gaugeQOnOverlap {cov}))"
            )

        ret = re.sub(
            rf"{OPT_NS_RE}specZ_stabilized_transition_is_cech_coboundary\s+{ATOM_RE}\s+{ATOM_RE}",
            repl_stab,
            ret,
        )

        src = replace_span(src, body_start, decl_end, "\n  " + body + "\n")
        src = replace_span(src, colon_pos + 1, assign_pos, "\n    " + ret + " ")
        print(f"Patched master theorem: {master.name}")

    old_lines = orig_src.splitlines(keepends=True)
    new_lines = src.splitlines(keepends=True)
    target.write_text(src, encoding="utf-8")

    print("\n=== UNIFIED DIFF ===")
    sys.stdout.writelines(
        difflib.unified_diff(old_lines, new_lines, fromfile=str(TARGET_REL) + ".orig", tofile=str(TARGET_REL))
    )

    print("\n=== RUNNING lake build Imscribing.Shtuka.AbsoluteShtukaStarkIntegration ===")
    build = subprocess.run(
        ["lake", "build", "Imscribing.Shtuka.AbsoluteShtukaStarkIntegration"],
        cwd=str(repo),
        text=True,
    )
    return build.returncode


if __name__ == "__main__":
    repo_arg = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_REPO
    sys.exit(patch_file(repo_arg))
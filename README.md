# Absolute Shtuka — Lean 4 Formalization & GitHub Pages Monograph

[![Deploy GitHub Pages](https://github.com/umpolungfish/absolute-shtuka-lean4/actions/workflows/pages.yml/badge.svg)](https://github.com/umpolungfish/absolute-shtuka-lean4/actions/workflows/pages.yml)

A standalone Lean 4 project carrying the absolute-shtuka formalization
from the `p4ramill` Imscribing kernel, together with its interactive
GitHub Pages monograph, **“Absolute Shtuka Proofs and Structure.”**

The absolute shtuka is realized here as the Frobenius correspondence
cycle over `Spec ℤ`: a bundle `E`, its Frobenius pullback `F*E`, a split
`δ`, a fuse `μ` realized by `φ : F*E → E` with `μ ∘ δ = id`, nonzero
integer winding, unbounded rank escalation, diverging correlation
length, ℤ₂ polarity on the CL8NK/FP face, and a nonzero bridge
commutator on the CL9NK/EP face. Angles are carried as windings (one
winding is `2π`), so winding invariants are exact integers.

**Site:** https://umpolungfish.github.io/absolute-shtuka-lean4/
**Repo:** https://github.com/umpolungfish/absolute-shtuka-lean4

## Contents

| Path | What it is |
|---|---|
| `index.html` | The Pages monograph. A fully self-contained bundle (inline module script and styles; Google Fonts is the only external reference), 2.9 MB, 4815 lines. Interactive proofs, commutative structure, and formalizations of absolute shtukas. |
| `Imscribing/Shtuka/` | The five formalization modules (below), byte-for-byte from the kernel. No file was edited. |
| `Imscribing/TrilatticeYM/` | The two vendored modules `AbsoluteShtukaGlue` depends on: `Trilattice`, `PrimalSheafGlue`. Also byte-for-byte. |
| `Imscribing/AbsoluteShtukaSpecZ.lean`, `Imscribing/AbsoluteShtukaTower.lean` | One-line shims re-exporting the canonical `Imscribing.Shtuka.*` modules at the top-level paths Glue imports. |
| `Imscribing.lean` | Umbrella module importing the whole project. |
| `lakefile.toml`, `lean-toolchain` | Lake project definition; Mathlib pinned to `v4.28.0`. |
| `.github/workflows/pages.yml` | GitHub Pages deployment on push to `main`. |
| `.nojekyll` | Served at the root so Jekyll never processes the bundle. |

## The Lean modules

| Module | Lines | Role |
|---|---:|---|
| `Imscribing.Shtuka.ParaconsistentShtuka` | 909 | Paraconsistent (Belnap FOUR) control system: truth values, opcodes, execution phases 0–6, master coherence theorem. Sorry-free by construction. |
| `Imscribing.Shtuka.AbsoluteShtukaSpecZ` | 1500 | Internal control system over `Spec ℤ`: schemes, sheaves, monads/adjunctions, the `ParaconsistentShtuka` namespace, thermodynamic stability. |
| `Imscribing.Shtuka.AbsoluteShtukaTower` | 4906 | Arithmetic engine: Belnap semantics, the `Sixteen3` informational walk, the Stark subfield tower at `d = 2048` (`ksGen² = 4190205`, conductor legs `[5, 409, 3, 683]`), adelic reciprocity flow, Weyl–Heisenberg orbit. |
| `Imscribing.Shtuka.AbsoluteShtukaGlue` | 636 | The glue: identifies `TruthVal` with `BelnapVal` (preserving negation, truth meet, information join, designatedness), builds the tower-indexed master system, and bridges the primal-sheaf carrier to the Tower `Sixteen3` walk. |
| `Imscribing.Shtuka.AbsoluteShtuka` | 269 | Unified CL8NK/EP readout of the 30-entry catalog complex: exact 12-glyph tuples, FP/EP promoted atoms, distances, and the native operator/topology realization. |
| `Imscribing.Shtuka.AbsoluteShtukaFormal` | 302 | Canonical formalization with four realized faces (Grammar, Register, Catalog, Carrier) plus the topological winding bridge. No `sorry`, no new axioms. |

Two structural notes:

- **Shims.** `AbsoluteShtukaGlue` imports `Imscribing.AbsoluteShtukaSpecZ`
  and `Imscribing.AbsoluteShtukaTower` at the top level, while the
  canonical modules live under `Imscribing.Shtuka.*`. The two shim files
  resolve this without touching Glue's source.
- **Duplicate namespace.** `AbsoluteShtukaSpecZ` defines the
  `ParaconsistentShtuka` namespace itself, so the standalone
  `ParaconsistentShtuka` module cannot be co-imported with it
  (“environment already contains `ParaconsistentShtuka.Opcode.SelfRecog`”).
  The umbrella `Imscribing.lean` therefore omits that import; the module
  still builds on its own and remains in the library globs for direct
  import.

## Building the Lean project

Requires [elan](https://github.com/leanprover/elan). The toolchain is
pinned in `lean-toolchain`; Lake fetches Mathlib at the pinned revision
(`rev = "v4.28.0"` in `lakefile.toml`, the exact revision and tag the
modules were built against in p4ramill).

```bash
lake exe cache get   # optional: fetch Mathlib oleans instead of building
lake build Imscribing
```

Individual modules:

```bash
lake build Imscribing.Shtuka.AbsoluteShtukaTower
lake build Imscribing.Shtuka.AbsoluteShtukaGlue
```

> **Toolchain caveat.** These modules were originally built in p4ramill
> with a custom `p4rakernel` toolchain (Lean 4.28.0, commit `eb0df4ad`),
> whose oleans stock 4.28.0 rejects (“incompatible header”). A cold
> `lake build` here therefore rebuilds Mathlib from source (or uses the
> cache) rather than reusing p4ramill's build cache. The pin itself is
> exact, and every module above has been verified compiling, 0 errors,
> against Mathlib v4.28.0.

## The GitHub Pages site

`index.html` is the deliverable at the repository root: a single
self-contained file, so it deploys unchanged by either Pages path.

- **GitHub Actions (default, already wired).**
  `.github/workflows/pages.yml` triggers on pushes to `main`, uploads
  the repository root as the Pages artifact, and deploys it. One-time
  setup: repository **Settings → Pages → Source: GitHub Actions**.
- **Deploy from a branch (fallback).** Settings → Pages → Source:
  **Deploy from a branch**, `/ (root)`. The root `.nojekyll` stops
  Jekyll from mangling the bundle; the Actions upload honors it as well.

Preview locally:

```bash
python3 -m http.server 8000
# then open http://localhost:8000/
```

## Repository layout

```
.
├── index.html                  # Pages monograph (self-contained)
├── README.md
├── lakefile.toml
├── lean-toolchain              # leanprover/lean4:v4.28.0
├── Imscribing.lean             # umbrella
├── Imscribing/
│   ├── AbsoluteShtukaSpecZ.lean   # shim -> Shtuka.AbsoluteShtukaSpecZ
│   ├── AbsoluteShtukaTower.lean   # shim -> Shtuka.AbsoluteShtukaTower
│   ├── Shtuka/
│   │   ├── ParaconsistentShtuka.lean
│   │   ├── AbsoluteShtukaSpecZ.lean
│   │   ├── AbsoluteShtukaTower.lean
│   │   ├── AbsoluteShtukaGlue.lean
│   │   └── AbsoluteShtuka.lean
│   └── TrilatticeYM/
│       ├── Trilattice.lean
│       └── PrimalSheafGlue.lean
├── .github/workflows/pages.yml
└── .nojekyll
```

## Provenance

Extracted from the `p4ramill` Imscribing kernel
(`Imscribing/Shtuka/`, `Imscribing/TrilatticeYM/`), where the modules
live at identical paths and build as part of the kernel. This repository
is the standalone form: same sources, same Mathlib pin, plus the Pages
site that presents the proofs and structure interactively.

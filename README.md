# Absolute Shtuka — Lean 4 Formalization & GitHub Pages Monograph

[![Deploy GitHub Pages](https://github.com/umpolungfish/absolute-shtuka-lean4/actions/workflows/pages.yml/badge.svg)](https://github.com/umpolungfish/absolute-shtuka-lean4/actions/workflows/pages.yml)

A standalone Lean 4 project carrying the absolute-shtuka formalization
from the `p4ramill` Imscribing kernel, together with its interactive
GitHub Pages monograph, **"Absolute Shtuka Proofs and Structure."**

The absolute shtuka is realized here as the Frobenius correspondence
cycle over `Spec ℤ`: a bundle `E`, its Frobenius pullback `F*E`, a split
`δ`, a fuse `μ` realized by `φ : F*E → E` with `μ ∘ δ = id`, nonzero
integer winding, unbounded rank escalation, diverging correlation
length, ℤ₂ polarity on the CL8NK/FP face, and a nonzero bridge
commutator on the CL9NK/EP face.

**Site:** https://umpolungfish.github.io/absolute-shtuka-lean4/
**Repo:** https://github.com/umpolungfish/absolute-shtuka-lean4

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain is
pinned in `lean-toolchain` (Lean v4.28.0); Mathlib is pinned by commit
hash in `lakefile.toml`.

```bash
lake exe cache get   # optional: fetch Mathlib oleans instead of building
lake build           # default target: the Imscribing library
```

The full build passes with no errors and no `sorryAx` dependencies.
Individual modules build the same way, e.g.
`lake build Imscribing.Shtuka.AbsoluteShtukaTower`.

## Contents

| Path | What it is |
|---|---|
| `index.html` | The Pages monograph: a fully self-contained bundle (inline script and styles; Google Fonts is the only external reference), about 2.9 MB. Interactive proofs and commutative structure diagrams. |
| `Imscribing.lean` | Umbrella module importing the core Shtuka modules. |
| `Imscribing/Shtuka/` | Core formalization: `AbsoluteShtuka`, `AbsoluteShtukaSpecZ`, `AbsoluteShtukaTower`, `AbsoluteShtukaGlue`, `AbsoluteShtukaFormal`, `ParaconsistentShtuka`, and the Scholze shtuka modules. |
| `Imscribing/Millennium/`, `Imscribing/YangMills/`, `Imscribing/TrilatticeYM/`, `Imscribing/ShtukaCore/` | Millennium-facing formalizations (Stark/Hilbert 12, SIC POVM, Shintani–Barnes), the Yang–Mills mass-gap program modules, and the trilattice YM construction. |
| `Imscribing/Plasma*.lean`, `Imscribing/NumbersAsPlasmaTensors.lean`, `Imscribing/Primitives/` | Plasma tensor, carrier, and primitive-type modules. |
| `Imscribing/Ob3ects/` | 1919 generated scaffold modules on record. Deliberately excluded from the library globs in `lakefile.toml`, so they are not part of the build. |
| `Judge/` | Judge-side bridge modules (`Hilbert12Bridge`, BSD, Lorentz spectral). |
| `lakefile.toml`, `lean-toolchain` | Lake project definition. The `Imscribing` library is built from the explicit module list in `globs`; there is no recursive `.+` glob. |
| `.github/workflows/pages.yml` | GitHub Pages deployment on push to `main`. |
| `BUILD_STATUS.md` | Current build status report. |
| `SCHOLZE_DEFINITION_AUDIT.md` | Audit of the formalization against Scholze's shtuka definitions. |

## The GitHub Pages site

`index.html` is the deliverable at the repository root: a single
self-contained file, deployed by the GitHub Actions workflow in
`.github/workflows/pages.yml` on pushes to `main` (one-time setup:
repository Settings → Pages → Source: GitHub Actions). The root
`.nojekyll` stops Jekyll from processing the bundle; the Actions
upload honors it as well.

Preview locally:

```bash
python3 -m http.server 8000
# then open http://localhost:8000/
```

## Provenance

Extracted from the `p4ramill` Imscribing kernel, where the modules
live at identical paths and build as part of the kernel. This
repository is the standalone form: same sources, same Mathlib pin,
plus the Pages site that presents the proofs and structure
interactively.

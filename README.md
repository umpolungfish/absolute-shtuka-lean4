# Absolute Shtuka — Lean 4 formalization + GitHub Pages monograph

Standalone Lake project extracted from the `p4ramill` Imscribing kernel,
carrying the five absolute-shtuka modules byte-for-byte, plus the
self-contained Pages site (`index.html`) for the repo
<https://github.com/umpolungfish/absolute-shtuka-lean4>.

## Lean build

```
lake build Imscribing
```

Toolchain `leanprover/lean4:v4.28.0`, Mathlib `rev = "v4.28.0"` (the pin
the modules were built against in p4ramill).

### Layout and the import shims

The five modules live at their kernel paths under `Imscribing/Shtuka/`
(`ParaconsistentShtuka`, `AbsoluteShtukaSpecZ`, `AbsoluteShtukaTower`,
`AbsoluteShtukaGlue`, `AbsoluteShtuka`). No file was edited.

`AbsoluteShtukaGlue` imports `Imscribing.AbsoluteShtukaSpecZ` and
`Imscribing.AbsoluteShtukaTower` at the top level (plus
`Imscribing.TrilatticeYM.PrimalSheafGlue`), while the canonical modules
sit under `Imscribing.Shtuka.*`. Two one-line shims at
`Imscribing/AbsoluteShtukaSpecZ.lean` and
`Imscribing/AbsoluteShtukaTower.lean` re-export them, so Glue's imports
resolve without touching its source. The two files Glue actually needs
from the TrilatticeYM chain (`Trilattice`, `PrimalSheafGlue`) are vendored
under `Imscribing/TrilatticeYM/`, also byte-for-byte.

## GitHub Pages

`index.html` is a fully self-contained bundle (inline module script and
styles, Google Fonts only external reference), so it serves as-is:

- **Actions path (default):** `.github/workflows/pages.yml` uploads the
  repo root as the Pages artifact on every push to `main`. One-time
  setup: repo Settings -> Pages -> Source: **GitHub Actions**.
- **Branch path:** Settings -> Pages -> Source: **Deploy from a branch**,
  `/ (root)`. The root `.nojekyll` stops Jekyll from mangling the bundle;
  the workflow upload also honors it.

Expected URL: <https://umpolungfish.github.io/absolute-shtuka-lean4/>

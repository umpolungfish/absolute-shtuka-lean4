# Build Status — Absolute Shtuka Lean 4 Formalization

**Date:** 2026-12-24
**Repository:** https://github.com/umpolungfish/absolute-shtuka-lean4

## Status

`lake build` (default target `Imscribing`) completes successfully in
this repository standalone: 8329 jobs, 0 errors, and no `sorryAx`
dependencies in the build log. The `Judge` library modules also build
and are exercised through the `Imscribing` dependency graph.

## Recent repairs (2026-12-24)

- Removed the recursive `Imscribing.+` glob from `lakefile.toml`. The
  library now builds from the explicit module list, which excludes the
  1919 generated scaffold modules under `Imscribing/Ob3ects/`.
- Fixed the six previously failing targets:
  `Imscribing.PlasmaCarrierEquiv` (fork-kernel import adapted to
  `Imscribing.Init.Paraconsistent`),
  `Imscribing.PlasmaHolonomicAugmentation` (duplicate concatenated
  copies rebuilt as one file with its PlasmaShtuka imports),
  `Imscribing.NumbersAsPlasmaTensors` (broken one-line structure
  declarations and proof repairs),
  `Judge.Hilbert12Bridge` (restored `IdeleClassGroup` definitions in
  `Hilbert12MathlibBridge`),
  `Imscribing.ShintaniBarnesSICBridge` (corrected inverse lemma name),
  and `Imscribing.YangMills.WeldPhysicalYMSystem` (added the missing
  `Imscribing.YangMills.SpectralWeld` API in `WeldSpectralBlock`).

## Build

```bash
lake exe cache get   # optional: fetch Mathlib oleans
lake build
```

Toolchain: Lean v4.28.0 (`lean-toolchain`). Mathlib pinned by commit
hash in `lakefile.toml`.

# Build Status Report — Absolute Shtuka Lean 4 Formalization

**Date:** 2026-12-23  
**Repository:** https://github.com/umpolungfish/absolute-shtuka-lean4  
**Commit:** c6d9058 (latest)

## Executive Summary

The `absolute-shtuka-lean4` repository contains a formalization of the six structural theorems of the Absolute Shtuka, but **cannot build standalone** due to deep dependency chains in the p4rakernel ecosystem.

## What Works

✅ **Core Absolute Shtuka module builds successfully:**
- `Imscribing/Shtuka/AbsoluteShtuka.lean` (269 lines)
- 21 theorems proven: Frobenius pair, winding invariant, bridge commutator, rank escalation, polarity descent, Z2 symmetry
- Builds in ~7 seconds with 8027 Lean jobs
- No axioms beyond standard Lean 4 (propext, Classical.choice, Quot.sound)

## What Doesn't Work

❌ **AbsoluteShtukaFormal.lean fails with 100+ unresolved identifiers**

### Root Cause
The file depends on modules that don't exist in the standalone repository:

1. **Missing PrimaLogica modules:**
   - `Imscribing.Paraconsistent.PrimaLogicaBridge`
   - `Imscribing.Paraconsistent.PrimaLogicaFragments`
   - `Imscribing.Paraconsistent.PrimaLogicaWork`
   - `Imscribing.Paraconsistent.PrimaLogicaNativeExpressivity`
   - `Imscribing.Paraconsistent.PrimaLogicaUniversality`

2. **Missing Shtuka carrier:**
   - `Imscribing.AbsoluteShtuka.P4raShtukaCarrier`
   - Requires custom paraconsistent kernel at `Init.Paraconsistent`

3. **Deep dependency chains:**
   - PrimaLogicaBridge → PrimaLogicaWinding → NS_KernelReentry → NS_InjectionField → NS_Reentry
   - CombinatoryReentry → FullyNestedFactorMachine, CircumPunctum, SourceBound* modules
   - Each module has its own transitive dependencies

4. **Missing type definitions:**
   - `Sixteen3` (native SIXTEEN_3 trilattice carrier)
   - `mu`, `delta`, `work`, `wind`, `inc` (operator definitions)
   - `TFClone`, `WalkOscState`, `ParitySym` (type classes/structures)

### Attempted Fixes
- ❌ Copied 15+ missing modules from p4rakernel → still missing 20+ transitive dependencies
- ❌ Commented out broken imports → 100+ unresolved identifiers remain
- ❌ Created minimal stubs → incomplete solution

## Build Attempts

```bash
$ lake build Imscribing.Shtuka.AbsoluteShtukaFormal
# Result: FAILED (100+ errors, build timeout after 300s)

$ lake build Imscribing.Shtuka.AbsoluteShtuka  
# Result: SUCCESS (8027 jobs, 7.0s)
```

## Conclusion

The `absolute-shtuka-lean4` repository is **not a standalone buildable artifact**. It is a **fragment** of the p4rakernel ecosystem designed to be built within that environment using:

```bash
# Correct build location:
cd /home/mrnob0dy666/imsgct/p4rakernel/p4ramill
export PATH="/home/mrnob0dy666/.elan/toolchains/p4rakernel/bin:$PATH"
lake build Imscribing.Shtuka.AbsoluteShtukaFormal
```

The standalone repository preserves the formalization for archival/reference purposes but cannot be built independently without the full p4rakernel toolchain and dependency graph.

## Files

- `Imscribing/Shtuka/AbsoluteShtuka.lean` — ✅ Builds standalone (core theorems)
- `Imscribing/Shtuka/AbsoluteShtukaFormal.lean` — ❌ Requires p4rakernel (extended theorems)
- `BUILD_STATUS.md` — This report

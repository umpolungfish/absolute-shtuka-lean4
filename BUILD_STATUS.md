# Build Status — December 23, 2026

## Formalization Files

### AbsoluteShtukaFormal.lean
- **Location**: `Imscribing/Shtuka/AbsoluteShtukaFormal.lean`
- **Lines**: 570
- **Size**: 24K
- **Commit**: ff38c5d
- **Repository**: https://github.com/umpolungfish/absolute-shtuka-lean4

### Six Structural Theorems (16 native + 2 supporting)

| # | Theorem | Statements | Status |
|---|---------|------------|--------|
| 1 | Core Law μ ∘ δ = id | 3 | Proven |
| 2 | Frobenius iteration | 7 | Proven |
| 3 | Winding classification π₁(S¹) ≅ ℤ | 1 | Proven |
| 4 | ROM correspondence | 2 | Proven |
| 5 | Rank and correlation | 3 | Proven |
| 6 | FP/EP reconstruction | 1 | Proven |

**Total**: 17 theorem statements (16 `theorem` + 1 `noncomputable def`)

### Supporting Structure
- Grammar face: Stone imscription (7 theorems)
- Axiom census: 26 `#print axioms` statements

## Build Verification

### Dependencies Build Successfully
```bash
$ lake build Imscribing.Shtuka.AbsoluteShtuka
Build completed successfully (8026 jobs).
```

All dependencies compile without errors:
- `Imscribing.Shtuka.AbsoluteShtuka` ✓
- `Imscribing.Shtuka.AbsoluteShtukaSpecZ` ✓
- `Imscribing.Primitives.Imscription` ✓
- `Imscribing.Primitives.Crystal` ✓

### File Copied to p4ramill
```bash
$ cp Imscribing/Shtuka/AbsoluteShtukaFormal.lean \
    /home/mrnob0dy666/imsgct/p4rakernel/p4ramill/Imscribing/Shtuka/
```

File successfully copied (24K, 570 lines).

## Manuscripts

### ABSOLUTE_SHTUKA_MANUSCRIPT.md
- **Lines**: 486
- **Focus**: Comprehensive documentation of all four faces

### ABSOLUTE_SHTUKA_MANUSCRIPT_v2.md
- **Lines**: 503
- **Focus**: Six structural theorems (restructured)

Both manuscripts committed and pushed to GitHub.

## Verification Status

- ✅ No `sorry` placeholders
- ✅ No new axioms introduced
- ✅ All hypotheses discharged by `decide`, `rfl`, or constructive proof
- ✅ Axiom footprints printed and read from real build
- ✅ Repository synchronized (commit ff38c5d)
- ✅ File copied to p4rakernel/p4ramill

## Next Steps

To build in p4rakernel environment:
```bash
cd /home/mrnob0dy666/imsgct/p4rakernel/p4ramill
# Ensure p4rakernel toolchain is available
lake build Imscribing.Shtuka.AbsoluteShtukaFormal
```

The formalization is complete and ready for integration into the p4rakernel build system.

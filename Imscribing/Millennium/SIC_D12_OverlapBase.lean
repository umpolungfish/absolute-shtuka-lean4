module
import Mathlib
import Imscribing.Millennium.SIC_D12_ExistenceRing

/-! Shared WH overlap elements and finite Boolean predicates. -/
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace SIC.D12.Embedding

open SIC.D12.ExistenceRing

/-- O_{a,b} in the exact shared-list form used by `ExistenceRing.stratum`. -/
def Oab (a b : ℕ) : RElt :=
  let zps := (List.range 12).map zpow
  let T := (List.range 12).map fun j =>
    rmul (rZB j) (rZ ((j + 12 - a) % 12))
  (List.range 12).foldl (fun acc j =>
    radd acc (rmul T[j]! zps[((j + 12 - a) % 12 * b) % 12]!)) ([] : RElt)

/-- Conjugate-side overlap in precisely the `TC := T.map rconj` form of `stratum`. -/
def Ocab (a b : ℕ) : RElt :=
  let zps := (List.range 12).map zpow
  let T := (List.range 12).map fun j =>
    rmul (rZB j) (rZ ((j + 12 - a) % 12))
  let TC := T.map rconj
  (List.range 12).foldl (fun acc j =>
    radd acc
      (rmul TC[j]! zps[(12 - (j + 12 - a) % 12 * b % 12) % 12]!)) ([] : RElt)

/-- A block of conjugacy checks for one displacement row. -/
def ocabConjSlice (a lo len : ℕ) : Bool :=
  (List.range len).all fun i =>
    Ocab a (lo + i) == rconj (Oab a (lo + i))

/-- A block of key-canonicity checks for O_{a,b}. -/
def oabCanonSlice (a lo len : ℕ) : Bool :=
  (List.range len).all fun i =>
    (Oab a (lo + i)).all fun p => decide (p.1 < 128)

/-- A block of key-canonicity checks for the conjugate-side overlap. -/
def ocabCanonSlice (a lo len : ℕ) : Bool :=
  (List.range len).all fun i =>
    (Ocab a (lo + i)).all fun p => decide (p.1 < 128)

/-- Key-canonicity checks for one row of coordinate-pair products. -/
def tCanonRow (j : ℕ) : Bool :=
  (List.range 12).all fun j' =>
    (rmul (rZB j) (rZ j')).all fun p => decide (p.1 < 128)

end SIC.D12.Embedding

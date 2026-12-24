-- Kernel-independence proof. No fork, no custom command, import Init only.
structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
deriving Inhabited, BEq, DecidableEq, Repr

namespace Sixteen3
def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩
def join_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩
def le_i (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
  (!x.hasF || y.hasF) && (!x.hasB || y.hasB)
def complete : Sixteen3 := ofBelnap true true true true
def unmarked : Sixteen3 := ofBelnap false false false false
def onlyN : Sixteen3 := ofBelnap true false false false
def onlyB : Sixteen3 := ofBelnap false false false true
end Sixteen3
open Sixteen3

def stage : Nat → Sixteen3
  | 0 => unmarked
  | 1 => onlyN
  | 2 => ofBelnap true true false false
  | 3 => ofBelnap true true true false
  | _ => complete

def wind (s : Sixteen3) : Sixteen3 :=
  if s.hasN = false then join_i s onlyN
  else if s.hasT = false then join_i s (ofBelnap false true false false)
  else if s.hasF = false then join_i s (ofBelnap false false true false)
  else if s.hasB = false then join_i s onlyB
  else s

def work (s : Sixteen3) : Nat :=
  (if s.hasN then 0 else 1) + (if s.hasT then 0 else 1) +
  (if s.hasF then 0 else 1) + (if s.hasB then 0 else 1)

-- A: rfl
theorem wind_stage_three : wind (stage 3) = complete := rfl
-- A: decide
theorem wind_four_unmarked : wind (wind (wind (wind unmarked))) = complete := by decide
-- B: one state
theorem work_le_four (s : Sixteen3) : work s ≤ 4 := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide
theorem wind_four_from_any (s : Sixteen3) :
    wind (wind (wind (wind s))) = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl
-- B: two states
theorem wind_monotone (s t : Sixteen3) :
    le_i s t = true → le_i (wind s) (wind t) = true := by
  rcases s with ⟨sn, st, sf, sb⟩
  rcases t with ⟨tn, tt, tf, tb⟩
  cases sn <;> cases st <;> cases sf <;> cases sb <;>
    cases tn <;> cases tt <;> cases tf <;> cases tb <;> decide

-- C: inductive predicate, portable rw/change case
inductive Clone : (Sixteen3 → Sixteen3) → Prop where
  | id : Clone (fun x => x)
  | const (c : Sixteen3) : Clone (fun _ => c)
  | join {f g} : Clone f → Clone g → Clone (fun x => join_i (f x) (g x))

theorem clone_TF_determined {f : Sixteen3 → Sixteen3} (hf : Clone f) :
    ∀ x y, x.hasT = y.hasT → x.hasF = y.hasF →
      (f x).hasT = (f y).hasT ∧ (f x).hasF = (f y).hasF := by
  induction hf with
  | id => intro x y ht hf; exact ⟨ht, hf⟩
  | const c => intro x y ht hf; exact ⟨rfl, rfl⟩
  | join =>
      rename_i f g hf hg ihf ihg
      intro x y ht hf
      rcases ihf x y ht hf with ⟨hfT, hfF⟩
      rcases ihg x y ht hf with ⟨hgT, hgF⟩
      constructor
      · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT)
        rw [hfT, hgT]
      · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF)
        rw [hfF, hgF]

theorem wind_not_in_clone : ¬ Clone wind := by
  intro h
  have hdet := (clone_TF_determined h unmarked onlyN rfl rfl).1
  change false = true at hdet
  cases hdet

#print axioms wind_stage_three
#print axioms wind_four_unmarked
#print axioms work_le_four
#print axioms wind_four_from_any
#print axioms wind_monotone
#print axioms clone_TF_determined
#print axioms wind_not_in_clone

#eval show IO Unit from do
  for mask in [:16] do
    let s := match mask with
      | 0 => unmarked | 1 => onlyN | 2 => ofBelnap false true false false
      | 3 => ofBelnap true true false false | 4 => ofBelnap false false true false
      | 5 => ofBelnap true false true false | 6 => ofBelnap false true true false
      | 7 => ofBelnap true true true false | 8 => onlyB | 9 => ofBelnap true false false true
      | 10 => ofBelnap false true false true | 11 => ofBelnap true true false true
      | 12 => ofBelnap false false true true | 13 => ofBelnap true false true true
      | 14 => ofBelnap false true true true | _ => complete
    unless wind (wind (wind (wind s))) == complete do
      throw <| IO.userError "winding failed"
  IO.println "stock kernel: all 16 states reach complete"

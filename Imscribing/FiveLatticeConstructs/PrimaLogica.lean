import Init

namespace Imscribing.FiveLatticeConstructs.PrimaLogica

/-! ## Prima Logica carrier and information walk -/

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

def state (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩
def void : Sixteen3 := state false false false false
def onlyN : Sixteen3 := state true false false false
def onlyT : Sixteen3 := state false true false false
def onlyF : Sixteen3 := state false false true false
def total : Sixteen3 := state true true true true

def joinI (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT,
    x.hasF || y.hasF, x.hasB || y.hasB⟩

def leI (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
    (!x.hasF || y.hasF) && (!x.hasB || y.hasB)

def wind (x : Sixteen3) : Sixteen3 :=
  if x.hasN = false then joinI x (state true false false false)
  else if x.hasT = false then joinI x onlyT
  else if x.hasF = false then joinI x onlyF
  else if x.hasB = false then joinI x (state false false false true)
  else x

def inc (a b : Sixteen3) : Sixteen3 := ⟨b.hasN, a.hasT, b.hasF, true⟩

def delta (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  (state x.hasN false false false,
   state false x.hasT false x.hasB,
   state false false x.hasF x.hasB)

def mu (p : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  state p.1.hasN p.2.1.hasT p.2.2.hasF (p.2.1.hasB && p.2.2.hasB)

theorem mu_delta (x : Sixteen3) : mu (delta x) = x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem inc_noncommutative : inc onlyT onlyF ≠ inc onlyF onlyT := by decide

theorem inc_total_fixed : inc total total = total := rfl

theorem wind_four_to_total (x : Sixteen3) :
    wind (wind (wind (wind x))) = total := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem wind_information_monotone (x : Sixteen3) : leI x (wind x) = true := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

inductive TFClone : (Sixteen3 → Sixteen3) → Prop where
  | identity : TFClone (fun x => x)
  | constant (c : Sixteen3) : TFClone (fun _ => c)
  | join {f g} : TFClone f → TFClone g → TFClone (fun x => joinI (f x) (g x))

theorem tfClone_determined {f : Sixteen3 → Sixteen3} (hf : TFClone f) :
    ∀ x y, x.hasT = y.hasT → x.hasF = y.hasF →
      (f x).hasT = (f y).hasT ∧ (f x).hasF = (f y).hasF := by
  induction hf with
  | identity => intro x y ht hF; exact ⟨ht, hF⟩
  | constant c => intro x y _ _; exact ⟨rfl, rfl⟩
  | join =>
      rename_i f g hf hg ihf ihg
      intro x y ht hF
      rcases ihf x y ht hF with ⟨ft, ff⟩
      rcases ihg x y ht hF with ⟨gt, gf⟩
      constructor
      · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT)
        rw [ft, gt]
      · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF)
        rw [ff, gf]

theorem wind_not_TFClone : ¬ TFClone wind := by
  intro h
  have hdet := (tfClone_determined h void onlyN rfl rfl).1
  change false = true at hdet
  cases hdet

#print axioms mu_delta
#print axioms wind_four_to_total
#print axioms tfClone_determined
#print axioms wind_not_TFClone

end Imscribing.FiveLatticeConstructs.PrimaLogica

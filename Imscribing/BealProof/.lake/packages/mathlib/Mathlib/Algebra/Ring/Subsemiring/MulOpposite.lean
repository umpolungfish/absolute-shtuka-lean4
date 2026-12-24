/-
Copyright (c) 2024 Jz Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jz Pan
-/
module

public import Mathlib.Algebra.Group.Submonoid.MulOpposite
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Algebra.Ring.Opposite

/-!

# Subsemiring of opposite semirings

For every semiring `R`, we construct an equivalence between subsemirings of `R` and that of `Rᵐᵒᵖ`.

-/

@[expose] public section

namespace Subsemiring

variable {ι : Sort*} {R : Type*} [NonAssocSemiring R]

/-- Pull a subsemiring back to an opposite subsemiring along `MulOpposite.unop` -/
@[simps! coe toSubmonoid]
protected def op (S : Subsemiring R) : Subsemiring Rᵐᵒᵖ where
  toSubmonoid := S.toSubmonoid.op
  add_mem' {x} {y} hx hy := add_mem (show x.unop ∈ S from hx) (show y.unop ∈ S from hy)
  zero_mem' := zero_mem S

attribute [norm_cast] coe_op

@[simp]
theorem mem_op {x : Rᵐᵒᵖ} {S : Subsemiring R} : x ∈ S.op ↔ x.unop ∈ S := Iff.rfl
#print axioms mem_op

/-- Pull an opposite subsemiring back to a subsemiring along `MulOpposite.op` -/
@[simps! coe toSubmonoid]
protected def unop (S : Subsemiring Rᵐᵒᵖ) : Subsemiring R where
  toSubmonoid := S.toSubmonoid.unop
  add_mem' {x} {y} hx hy := add_mem
    (show MulOpposite.op x ∈ S from hx) (show MulOpposite.op y ∈ S from hy)
  zero_mem' := zero_mem S

attribute [norm_cast] coe_unop

@[simp]
theorem mem_unop {x : R} {S : Subsemiring Rᵐᵒᵖ} : x ∈ S.unop ↔ MulOpposite.op x ∈ S := Iff.rfl
#print axioms mem_unop

@[simp]
theorem unop_op (S : Subsemiring R) : S.op.unop = S := rfl
#print axioms unop_op

@[simp]
theorem op_unop (S : Subsemiring Rᵐᵒᵖ) : S.unop.op = S := rfl
#print axioms op_unop

/-! ### Lattice results -/

theorem op_le_iff {S₁ : Subsemiring R} {S₂ : Subsemiring Rᵐᵒᵖ} : S₁.op ≤ S₂ ↔ S₁ ≤ S₂.unop :=
#print axioms op_le_iff
  MulOpposite.op_surjective.forall

theorem le_op_iff {S₁ : Subsemiring Rᵐᵒᵖ} {S₂ : Subsemiring R} : S₁ ≤ S₂.op ↔ S₁.unop ≤ S₂ :=
#print axioms le_op_iff
  MulOpposite.op_surjective.forall

@[simp]
theorem op_le_op_iff {S₁ S₂ : Subsemiring R} : S₁.op ≤ S₂.op ↔ S₁ ≤ S₂ :=
#print axioms op_le_op_iff
  MulOpposite.op_surjective.forall

@[simp]
theorem unop_le_unop_iff {S₁ S₂ : Subsemiring Rᵐᵒᵖ} : S₁.unop ≤ S₂.unop ↔ S₁ ≤ S₂ :=
#print axioms unop_le_unop_iff
  MulOpposite.unop_surjective.forall

/-- A subsemiring `S` of `R` determines a subsemiring `S.op` of the opposite ring `Rᵐᵒᵖ`. -/
@[simps]
def opEquiv : Subsemiring R ≃o Subsemiring Rᵐᵒᵖ where
  toFun := Subsemiring.op
  invFun := Subsemiring.unop
  left_inv := unop_op
  right_inv := op_unop
  map_rel_iff' := op_le_op_iff

theorem op_injective : (@Subsemiring.op R _).Injective := opEquiv.injective
#print axioms op_injective
theorem unop_injective : (@Subsemiring.unop R _).Injective := opEquiv.symm.injective
#print axioms unop_injective

@[simp] theorem op_inj {S T : Subsemiring R} : S.op = T.op ↔ S = T := opEquiv.eq_iff_eq

@[simp]
theorem unop_inj {S T : Subsemiring Rᵐᵒᵖ} : S.unop = T.unop ↔ S = T := opEquiv.symm.eq_iff_eq
#print axioms unop_inj

@[simp]
theorem op_bot : (⊥ : Subsemiring R).op = ⊥ := opEquiv.map_bot
#print axioms op_bot

@[simp]
theorem op_eq_bot {S : Subsemiring R} : S.op = ⊥ ↔ S = ⊥ := op_injective.eq_iff' op_bot
#print axioms op_eq_bot

@[simp]
theorem unop_bot : (⊥ : Subsemiring Rᵐᵒᵖ).unop = ⊥ := opEquiv.symm.map_bot
#print axioms unop_bot

@[simp]
theorem unop_eq_bot {S : Subsemiring Rᵐᵒᵖ} : S.unop = ⊥ ↔ S = ⊥ := unop_injective.eq_iff' unop_bot
#print axioms unop_eq_bot

@[simp]
theorem op_top : (⊤ : Subsemiring R).op = ⊤ := rfl
#print axioms op_top

@[simp]
theorem op_eq_top {S : Subsemiring R} : S.op = ⊤ ↔ S = ⊤ := op_injective.eq_iff' op_top
#print axioms op_eq_top

@[simp]
theorem unop_top : (⊤ : Subsemiring Rᵐᵒᵖ).unop = ⊤ := rfl
#print axioms unop_top

@[simp]
theorem unop_eq_top {S : Subsemiring Rᵐᵒᵖ} : S.unop = ⊤ ↔ S = ⊤ := unop_injective.eq_iff' unop_top
#print axioms unop_eq_top

theorem op_sup (S₁ S₂ : Subsemiring R) : (S₁ ⊔ S₂).op = S₁.op ⊔ S₂.op :=
#print axioms op_sup
  opEquiv.map_sup _ _

theorem unop_sup (S₁ S₂ : Subsemiring Rᵐᵒᵖ) : (S₁ ⊔ S₂).unop = S₁.unop ⊔ S₂.unop :=
#print axioms unop_sup
  opEquiv.symm.map_sup _ _

theorem op_inf (S₁ S₂ : Subsemiring R) : (S₁ ⊓ S₂).op = S₁.op ⊓ S₂.op := rfl
#print axioms op_inf

theorem unop_inf (S₁ S₂ : Subsemiring Rᵐᵒᵖ) : (S₁ ⊓ S₂).unop = S₁.unop ⊓ S₂.unop := rfl
#print axioms unop_inf

theorem op_sSup (S : Set (Subsemiring R)) : (sSup S).op = sSup (.unop ⁻¹' S) :=
#print axioms op_sSup
  opEquiv.map_sSup_eq_sSup_symm_preimage _

theorem unop_sSup (S : Set (Subsemiring Rᵐᵒᵖ)) : (sSup S).unop = sSup (.op ⁻¹' S) :=
#print axioms unop_sSup
  opEquiv.symm.map_sSup_eq_sSup_symm_preimage _

theorem op_sInf (S : Set (Subsemiring R)) : (sInf S).op = sInf (.unop ⁻¹' S) :=
#print axioms op_sInf
  opEquiv.map_sInf_eq_sInf_symm_preimage _

theorem unop_sInf (S : Set (Subsemiring Rᵐᵒᵖ)) : (sInf S).unop = sInf (.op ⁻¹' S) :=
#print axioms unop_sInf
  opEquiv.symm.map_sInf_eq_sInf_symm_preimage _

theorem op_iSup (S : ι → Subsemiring R) : (iSup S).op = ⨆ i, (S i).op := opEquiv.map_iSup _
#print axioms op_iSup

theorem unop_iSup (S : ι → Subsemiring Rᵐᵒᵖ) : (iSup S).unop = ⨆ i, (S i).unop :=
#print axioms unop_iSup
  opEquiv.symm.map_iSup _

theorem op_iInf (S : ι → Subsemiring R) : (iInf S).op = ⨅ i, (S i).op := opEquiv.map_iInf _
#print axioms op_iInf

theorem unop_iInf (S : ι → Subsemiring Rᵐᵒᵖ) : (iInf S).unop = ⨅ i, (S i).unop :=
#print axioms unop_iInf
  opEquiv.symm.map_iInf _

theorem op_closure (s : Set R) : (closure s).op = closure (MulOpposite.unop ⁻¹' s) := by
#print axioms op_closure
  simp_rw [closure, op_sInf, Set.preimage_setOf_eq, coe_unop]
  congr with a
  exact MulOpposite.unop_surjective.forall

theorem unop_closure (s : Set Rᵐᵒᵖ) : (closure s).unop = closure (MulOpposite.op ⁻¹' s) := by
#print axioms unop_closure
  rw [← op_inj, op_unop, op_closure]
  simp_rw [Set.preimage_preimage, MulOpposite.op_unop, Set.preimage_id']

/-- Bijection between a subsemiring `S` and its opposite. -/
@[simps!]
def addEquivOp (S : Subsemiring R) : S ≃+ S.op where
  toEquiv := S.toSubmonoid.equivOp
  map_add' _ _ := rfl

-- TODO: Add this for `[Add]Submonoid` and `[Add]Subgroup`
/-- Bijection between a subsemiring `S` and `MulOpposite` of its opposite. -/
@[simps!]
def ringEquivOpMop (S : Subsemiring R) : S ≃+* (S.op)ᵐᵒᵖ where
  __ := S.addEquivOp.trans MulOpposite.opAddEquiv
  map_mul' _ _ := rfl

-- TODO: Add this for `[Add]Submonoid` and `[Add]Subgroup`
/-- Bijection between `MulOpposite` of a subsemiring `S` and its opposite. -/
@[simps!]
def mopRingEquivOp (S : Subsemiring R) : Sᵐᵒᵖ ≃+* S.op where
  __ := MulOpposite.opAddEquiv.symm.trans S.addEquivOp
  map_mul' _ _ := rfl

end Subsemiring

#print axioms op
#print axioms mem_op
#print axioms unop
#print axioms mem_unop
#print axioms unop_op
#print axioms op_unop
#print axioms op_le_iff
#print axioms le_op_iff
#print axioms op_le_op_iff
#print axioms unop_le_unop_iff
#print axioms opEquiv
#print axioms op_injective
#print axioms unop_injective
#print axioms unop_inj
#print axioms op_bot
#print axioms op_eq_bot
#print axioms unop_bot
#print axioms unop_eq_bot
#print axioms op_top
#print axioms op_eq_top
#print axioms unop_top
#print axioms unop_eq_top
#print axioms op_sup
#print axioms unop_sup
#print axioms op_inf
#print axioms unop_inf
#print axioms op_sSup
#print axioms unop_sSup
#print axioms op_sInf
#print axioms unop_sInf
#print axioms op_iSup
#print axioms unop_iSup
#print axioms op_iInf
#print axioms unop_iInf
#print axioms op_closure
#print axioms unop_closure
#print axioms addEquivOp
#print axioms ringEquivOpMop
#print axioms mopRingEquivOp

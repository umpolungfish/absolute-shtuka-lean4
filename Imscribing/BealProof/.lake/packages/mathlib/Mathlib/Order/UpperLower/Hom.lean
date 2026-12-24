/-
Copyright (c) 2022 Yaël Dillies, Sara Rousta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# `UpperSet.Ici` etc. as `Sup`/`sSup`/`Inf`/`sInf`-homomorphisms

In this file we define `UpperSet.iciSupHom` etc. These functions are `UpperSet.Ici` and
`LowerSet.Iic` bundled as `SupHom`s, `InfHom`s, `sSupHom`s, or `sInfHom`s.
-/

@[expose] public section


variable {α : Type*}

open OrderDual

namespace UpperSet

section SemilatticeSup

variable [SemilatticeSup α]

/-- `UpperSet.Ici` as a `SupHom`. -/
def iciSupHom : SupHom α (UpperSet α) :=
  ⟨Ici, Ici_sup⟩

@[simp]
theorem coe_iciSupHom : (iciSupHom : α → UpperSet α) = Ici :=
#print axioms coe_iciSupHom
  rfl

@[simp]
theorem iciSupHom_apply (a : α) : iciSupHom a = Ici a :=
#print axioms iciSupHom_apply
  rfl

end SemilatticeSup

variable [CompleteLattice α]

/-- `UpperSet.Ici` as a `sSupHom`. -/
def icisSupHom : sSupHom α (UpperSet α) :=
  ⟨Ici, fun s => (Ici_sSup s).trans sSup_image.symm⟩

@[simp]
theorem coe_icisSupHom : (icisSupHom : α → UpperSet α) = Ici :=
#print axioms coe_icisSupHom
  rfl

@[simp]
theorem icisSupHom_apply (a : α) : icisSupHom a = Ici a :=
#print axioms icisSupHom_apply
  rfl

end UpperSet

namespace LowerSet

section SemilatticeInf

variable [SemilatticeInf α]

/-- `LowerSet.Iic` as an `InfHom`. -/
def iicInfHom : InfHom α (LowerSet α) :=
  ⟨Iic, Iic_inf⟩

@[simp]
theorem coe_iicInfHom : (iicInfHom : α → LowerSet α) = Iic :=
#print axioms coe_iicInfHom
  rfl

@[simp]
theorem iicInfHom_apply (a : α) : iicInfHom a = Iic a :=
#print axioms iicInfHom_apply
  rfl

end SemilatticeInf

variable [CompleteLattice α]

/-- `LowerSet.Iic` as an `sInfHom`. -/
def iicsInfHom : sInfHom α (LowerSet α) :=
  ⟨Iic, fun s => (Iic_sInf s).trans sInf_image.symm⟩

@[simp]
theorem coe_iicsInfHom : (iicsInfHom : α → LowerSet α) = Iic :=
#print axioms coe_iicsInfHom
  rfl

@[simp]
theorem iicsInfHom_apply (a : α) : iicsInfHom a = Iic a :=
#print axioms iicsInfHom_apply
  rfl

end LowerSet

#print axioms iciSupHom
#print axioms coe_iciSupHom
#print axioms iciSupHom_apply
#print axioms icisSupHom
#print axioms coe_icisSupHom
#print axioms icisSupHom_apply
#print axioms iicInfHom
#print axioms coe_iicInfHom
#print axioms iicInfHom_apply
#print axioms iicsInfHom
#print axioms coe_iicsInfHom
#print axioms iicsInfHom_apply

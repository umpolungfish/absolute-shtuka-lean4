/-
The form-to-ideal stitch for the d = 2048 Stark class-number certificate.

CLINK atoms instantiated here:
  STITCH_3 (𐑝): a reduced form, its associated ideal, and its cycle
    representative are held in one resident object.
  MOAT_PARITY (𐑬): odd b makes ((b-1)/2)+ω an algebraic integer.
  BRIDGE_COMP (𐑑): the class of the ideal is transported along reduction.
  BRIDGE_COMM (𐑐): the transport respects the abelian class-group law.
  WIND_BRIDGE (𐑭): the cycle count is transferred to the class number.
-/

module
public import Mathlib
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Imscribing.Millennium.StarkClassNumberField
public import Imscribing.Millennium.StarkClassNumberCertificate

@[expose] public section

namespace Imscribing.Millennium.StarkClassNumberLink

set_option maxHeartbeats 800000

open scoped NumberField nonZeroDivisors
open Module
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate

/-- STITCH_3: the resident triple of a reduced form. -/
structure Stitch3 where
  form : ℕ × ℕ × ℤ
  ideal : Ideal (𝓞 F)
  cycleRep : ℕ × ℕ × ℤ

/-- The integral ideal attached to (a,b,c) with b odd:
    ⟨a, ((b-1)/2) + ω⟩ in ℤ[ω]. -/
noncomputable def formIdeal (f : ℕ × ℕ × ℤ) : Ideal (𝓞 F) :=
  Ideal.span ({ algebraMap ℤ (𝓞 F) (f.1 : ℤ),
    algebraMap ℤ (𝓞 F) (f.2.1 / 2 : ℕ) + omegaO } : Set (𝓞 F))

/-- STITCH_3 assembly at a reduced form. -/
noncomputable def stitch (f : ℕ × ℕ × ℤ) : Stitch3 :=
  ⟨f, formIdeal f, cycleMin f⟩

/-- MOAT_PARITY at the ideal seam: b odd means b/2 = (b-1)/2, so the second
    generator really is the algebraic integer ((b-1)/2)+ω. -/
theorem parity_generator (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (f.2.1 / 2 : ℕ) = (f.2.1 - 1) / 2 := by
  have hodd := moat_parity f hf
  omega

/-- HOLOBOUND at the ideal seam: the first generator is nonzero. -/
theorem first_generator_ne_zero (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    algebraMap ℤ (𝓞 F) (f.1 : ℤ) ≠ 0 := by
  have ha : 0 < f.1 := leading_pos f hf
  change (f.1 : 𝓞 F) ≠ 0
  exact_mod_cast (show (f.1 : ℤ) ≠ 0 by omega)



/-- The attached ideal is nonzero: it contains the nonzero first generator. -/
theorem formIdeal_ne_bot (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    formIdeal f ≠ ⊥ := by
  intro h
  have hmem : algebraMap ℤ (𝓞 F) (f.1 : ℤ) ∈ formIdeal f :=
    Ideal.subset_span (by simp [formIdeal])
  rw [h] at hmem
  exact first_generator_ne_zero f hf (by simpa using hmem)

/-- The ideal class attached to a reduced form. -/
noncomputable def classOfForm (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    ClassGroup (𝓞 F) :=
  ClassGroup.mk0 ⟨formIdeal f, mem_nonZeroDivisors_iff_ne_zero.mpr (formIdeal_ne_bot f hf)⟩


/-- Integer coordinates in the integral basis 1, ω, lifted to 𝓞 F. -/
noncomputable def omegaOCoords (a b : ℤ) : 𝓞 F :=
  algebraMap ℤ (𝓞 F) a + algebraMap ℤ (𝓞 F) b * omegaO

lemma coe_omegaOCoords (a b : ℤ) :
    algebraMap (𝓞 F) F (omegaOCoords a b) = omegaCoords a b := by
  change (algebraMap (𝓞 F) F) (algebraMap ℤ (𝓞 F) a + algebraMap ℤ (𝓞 F) b * omegaO) =
    (a : F) + (b : F) * omegaF
  rw [map_add, map_mul]
  rfl

lemma omegaOCoords_mul (a b c d : ℤ) :
    omegaOCoords a b * omegaOCoords c d =
      omegaOCoords (a * c + 1047551 * b * d) (a * d + b * c + b * d) := by
  apply Subtype.ext
  change (algebraMap (𝓞 F) F (omegaOCoords a b)) *
      (algebraMap (𝓞 F) F (omegaOCoords c d)) =
      algebraMap (𝓞 F) F (omegaOCoords (a * c + 1047551 * b * d) (a * d + b * c + b * d))
  rw [coe_omegaOCoords, coe_omegaOCoords, coe_omegaOCoords]
  have hw : omegaF * omegaF = omegaF + algebraMap ℚ F (1047551 : ℚ) := by
    have h0 := omegaF_sq_sub_omegaF
    rw [sub_eq_iff_eq_add] at h0
    simpa [pow_two, add_comm] using h0
  simp [omegaCoords]
  rw [show (↑a + ↑b * omegaF) * (↑c + ↑d * omegaF) =
      ↑a * ↑c + (↑a * ↑d + ↑b * ↑c) * omegaF + ↑b * ↑d * (omegaF * omegaF) by ring]
  rw [hw]
  norm_num
  push_cast
  ring


/-- The principal relation (√D − b)·α = 2am, where α = (b−1)/2 + ω. -/
lemma principal_alpha (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2 *
        omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 =
      algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) := by
  rw [omegaOCoords_mul]
  have hv := alpha_coord_zero f hf
  have hu := alpha_coord_one f hf
  ext
  norm_num [omegaOCoords, omegaCoords] at *
  norm_num at hv hu ⊢
  ring_nf at hv hu ⊢
  have hvZ := alpha_coord_zero_int f hf
  have huZ := alpha_coord_one_int f hf
  have hvF : ((1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 : F) = 0 := by
    exact_mod_cast hvZ
  have huF : ((2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 : F) = 0 := by
    exact_mod_cast huZ
  norm_num at hvF huF
  simp only [map_ofNat, Nat.cast_ofNat, Nat.cast_natAbs]
  linear_combination huF + hvF * (algebraMap (𝓞 F) F omegaO)



lemma omegaOCoords_zero (n : ℤ) : omegaOCoords n 0 = algebraMap ℤ (𝓞 F) n := by
  simp [omegaOCoords]

lemma omegaOCoords_add (a b c d : ℤ) :
    omegaOCoords a b + omegaOCoords c d = omegaOCoords (a + c) (b + d) := by
  ext
  simp [omegaOCoords, omegaCoords]
  ring

/-- The second-generator relation: y·β = x·a + k·(x·α). -/
lemma principal_beta (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    omegaOCoords (2 * (f.1 : ℤ)) 0 *
        omegaOCoords (((rho f).2.1 / 2 : ℕ) : ℤ) 1 =
      omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2 * omegaOCoords (f.1 : ℤ) 0 +
        omegaOCoords (rhoK f : ℤ) 0 *
          algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) := by
  rw [show algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) =
      omegaOCoords (2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) 0 by
    simp [omegaOCoords]]
  rw [omegaOCoords_mul, omegaOCoords_mul, omegaOCoords_mul]
  rw [← omegaOCoords_add]
  ext
  simp [omegaOCoords, omegaCoords, map_add, map_mul]
  norm_num
  have hZ : 2 * (f.1 : ℤ) * (((rho f).2.1 : ℤ) / 2) =
      -(f.2.1 + 1 : ℤ) * (f.1 : ℤ) + 2 * (f.1 : ℤ) * |f.2.2| * (rhoK f : ℤ) := by
    have h := beta_coord f hf
    norm_num at h ⊢
    ring_nf at h ⊢
    exact h
  have h := congrArg (fun z : ℤ => (z : F)) hZ
  norm_num at h
  rw [show (algebraMap (𝓞 F) F) (2 : 𝓞 F) = (2 : F) by
    change (algebraMap (𝓞 F) F) (algebraMap ℤ (𝓞 F) 2) = (2 : F)
    rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 F) F 2]
    norm_num]
  rw [h]
  ring



/-- The two principal relations together identify the ideals x·I(f) and y·I(ρ f). -/
lemma principal_ideal_eq (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    Ideal.span ({omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2} : Set (𝓞 F)) * formIdeal f =
      Ideal.span ({omegaOCoords (2 * (f.1 : ℤ)) 0} : Set (𝓞 F)) * formIdeal (rho f) := by
  let x : 𝓞 F := omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2
  let a0 : 𝓞 F := omegaOCoords (f.1 : ℤ) 0
  let al : 𝓞 F := omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1
  let m0 : 𝓞 F := omegaOCoords ((rho f).1 : ℤ) 0
  let be : 𝓞 F := omegaOCoords (((rho f).2.1 / 2 : ℕ) : ℤ) 1
  let y : 𝓞 F := omegaOCoords (2 * (f.1 : ℤ)) 0
  let k : 𝓞 F := omegaOCoords (rhoK f : ℤ) 0
  have hform : formIdeal f = Ideal.span ({a0, al} : Set (𝓞 F)) := by
    simp [formIdeal, a0, al, omegaOCoords]
  have hformR : formIdeal (rho f) = Ideal.span ({m0, be} : Set (𝓞 F)) := by
    simp [formIdeal, m0, be, omegaOCoords]
  -- (rho f).1 is definitionally f.2.2.natAbs, so y*m0 is the same integer
  -- generator that principal_alpha produces. Normalise this cast once here.
  have hm0 : y * m0 = algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) := by
    dsimp [y, m0]
    rw [omegaOCoords_mul]
    simp [omegaOCoords, rho]
  have hxal : x * al = y * m0 := by
    rw [show x * al = algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) by
      simpa [x, al] using principal_alpha f hf]
    exact hm0.symm
  have hybe : y * be = x * a0 + k * (y * m0) := by
    have hpb : y * be = x * a0 + k *
        algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) := by
      simpa [x, a0, y, be, k] using principal_beta f hf
    rw [hpb, ← hm0]
  -- The two transfer identities, proved once in the exact shape needed by
  -- Ideal.mem_span_singleton_mul (singleton generator on the left).
  have hleft (u v : 𝓞 F) :
      y * (u * be + (v - u * k) * m0) = x * (u * a0 + v * al) := by
    calc
      y * (u * be + (v - u * k) * m0)
          = u * (y * be) + (v - u * k) * (y * m0) := by ring
      _ = u * (x * a0 + k * (y * m0)) + (v - u * k) * (y * m0) := by rw [hybe]
      _ = u * (x * a0) + v * (y * m0) := by ring
      _ = u * (x * a0) + v * (x * al) := by rw [hxal]
      _ = x * (u * a0 + v * al) := by ring
  have hright (u v : 𝓞 F) :
      x * (v * a0 + (u + v * k) * al) = y * (u * m0 + v * be) := by
    calc
      x * (v * a0 + (u + v * k) * al)
          = v * (x * a0) + (u + v * k) * (x * al) := by ring
      _ = v * (x * a0) + (u + v * k) * (y * m0) := by rw [hxal]
      _ = v * (x * a0 + k * (y * m0)) + u * (y * m0) := by ring
      _ = v * (y * be) + u * (y * m0) := by rw [← hybe]
      _ = y * (u * m0 + v * be) := by ring
  change Ideal.span ({x} : Set (𝓞 F)) * formIdeal f =
    Ideal.span ({y} : Set (𝓞 F)) * formIdeal (rho f)
  rw [hform, hformR]
  apply le_antisymm
  · intro z hz
    rw [Ideal.mem_span_singleton_mul] at hz ⊢
    rcases hz with ⟨w, hw, rfl⟩
    have hw' : w ∈ Submodule.span (𝓞 F) ({a0, al} : Set (𝓞 F)) := hw
    rw [Submodule.mem_span_pair] at hw'
    rcases hw' with ⟨u, v, huv⟩
    refine ⟨u * be + (v - u * k) * m0, ?_, ?_⟩
    · exact Submodule.mem_span_pair.mpr ⟨v - u * k, u, by simp [smul_eq_mul]; ring⟩
    · rw [← huv]
      simpa [smul_eq_mul] using hleft u v
  · intro z hz
    rw [Ideal.mem_span_singleton_mul] at hz ⊢
    rcases hz with ⟨w, hw, rfl⟩
    have hw' : w ∈ Submodule.span (𝓞 F) ({m0, be} : Set (𝓞 F)) := hw
    rw [Submodule.mem_span_pair] at hw'
    rcases hw' with ⟨u, v, huv⟩
    refine ⟨v * a0 + (u + v * k) * al, ?_, ?_⟩
    · exact Submodule.mem_span_pair.mpr ⟨v, u + v * k, by simp [smul_eq_mul]⟩
    · rw [← huv]
      simpa [smul_eq_mul] using hright u v


/-- PHI_C / TEMPD2 lifted to classes: the Gauss neighbour has the same class. -/
theorem rho_class (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    classOfForm f hf = classOfForm (rho f) (tempd2_rho_mem f hf) := by
  let x : 𝓞 F := omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2
  let y : 𝓞 F := omegaOCoords (2 * (f.1 : ℤ)) 0
  have hmpos : 0 < f.2.2.natAbs := natAbs_pos f hf
  have hapos : 0 < f.1 := leading_pos f hf
  have hy_ne : y ≠ 0 := by
    dsimp [y]
    rw [omegaOCoords_zero]
    change ((2 * (f.1 : ℤ) : ℤ) : 𝓞 F) ≠ 0
    exact_mod_cast (show (2 * (f.1 : ℤ) : ℤ) ≠ 0 by omega)
  have hx_ne : x ≠ 0 := by
    intro hx
    have hpa := principal_alpha f hf
    rw [show x = omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2 by rfl] at hx
    have hzero : omegaOCoords (-(f.2.1 + 1 : ℕ) : ℤ) 2 *
        omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 = 0 := by rw [hx]; simp
    rw [hzero] at hpa
    have hne : algebraMap ℤ (𝓞 F) (2 * f.1 * f.2.2.natAbs) ≠ 0 := by
      change ((2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) : ℤ) : 𝓞 F) ≠ 0
      have haZ : (f.1 : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hapos)
      have hmZ : (f.2.2.natAbs : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
      have h2 : (2 : ℤ) ≠ 0 := by norm_num
      have hprod : (2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2 haZ) hmZ
      exact_mod_cast hprod
    exact hne hpa.symm
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  exact ⟨x, y, hx_ne, hy_ne, principal_ideal_eq f hf⟩




/-- Every algebraic integer has integer coordinates in 1, ω. -/
lemma exists_omegaOCoords (z : 𝓞 F) : ∃ a b : ℤ, omegaOCoords a b = z := by
  obtain ⟨a, b, hab⟩ := exists_omegaCoords z
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change algebraMap (𝓞 F) F (omegaOCoords a b) = algebraMap (𝓞 F) F z
  rw [coe_omegaOCoords, hab.symm]

/-- The ℤ-span of the two generators of a form ideal. -/
noncomputable def formSpan (f : ℕ × ℕ × ℤ) : Submodule ℤ (𝓞 F) :=
  Submodule.span ℤ ({omegaOCoords (f.1 : ℤ) 0,
    omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1} : Set (𝓞 F))

lemma omega_mul_formSpan (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    ∀ y ∈ formSpan f, omegaO * y ∈ formSpan f := by
  intro y hy
  let a0 : 𝓞 F := omegaOCoords (f.1 : ℤ) 0
  let al : 𝓞 F := omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1
  have ha0 : a0 ∈ formSpan f := by
    apply Submodule.subset_span
    simp [formSpan, a0, al]
  have hal : al ∈ formSpan f := by
    apply Submodule.subset_span
    simp [formSpan, a0, al]
  have homega_a0 : omegaO * a0 ∈ formSpan f := by
    have heq : omegaO * a0 = a0 * al - a0 * (((f.2.1 / 2 : ℕ) : ℤ) : 𝓞 F) := by
      apply Subtype.ext
      simp [a0, al, omegaOCoords, omegaCoords, omegaOCoords_mul]
      ring
    rw [heq]
    exact (formSpan f).sub_mem
      (by simpa [a0, omegaOCoords_zero, smul_eq_mul, mul_comm] using
        (formSpan f).smul_mem (f.1 : ℤ) hal)
      (by simpa [smul_eq_mul, mul_comm] using (formSpan f).smul_mem ((f.2.1 / 2 : ℕ) : ℤ) ha0)
  have homega_al : omegaO * al ∈ formSpan f := by
    have hkc := k_const f hf
    have heqF : (algebraMap (𝓞 F) F) (omegaO * al) =
        (algebraMap (𝓞 F) F) (omegaOCoords (-(f.2.2 : ℤ)) 0 * (f.1 : 𝓞 F) +
          al * ((((f.2.1 / 2 : ℕ) : ℤ) + 1 : ℤ) : 𝓞 F)) := by
      simp [al, omegaOCoords, omegaCoords, omegaOCoords_mul]
      have hw : omegaF ^ 2 = omegaF + algebraMap ℚ F (1047551 : ℚ) := by
        have h0 := omegaF_sq_sub_omegaF
        rw [sub_eq_iff_eq_add] at h0
        simpa [add_comm] using h0
      rw [show (algebraMap (𝓞 F) F) omegaO = omegaF by rfl]
      have hkcF : ((1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
          (((f.2.1 / 2 : ℕ) : ℤ) + 1) : F) =
          (-(f.1 : ℤ) * (f.2.2 : ℤ) : F) := by exact_mod_cast hkc
      norm_num at hw
      have hkdiv := k_ediv f hf
      have hkdivF : (((f.2.1 : ℤ) / 2 : ℤ) : F) = (((f.2.1 / 2 : ℕ) : ℤ) : F) := by
        exact_mod_cast hkdiv
      rw [hkdivF]
      push_cast at hkcF ⊢
      ring_nf at hw hkcF ⊢
      linear_combination hw + hkcF
    have heq : omegaO * al =
        omegaOCoords (-(f.2.2 : ℤ)) 0 * (f.1 : 𝓞 F) +
          al * ((((f.2.1 / 2 : ℕ) : ℤ) + 1 : ℤ) : 𝓞 F) :=
      Subtype.ext heqF
    rw [heq]
    exact (formSpan f).add_mem
      (by simpa [a0, omegaOCoords_zero, smul_eq_mul, mul_comm] using
        (formSpan f).smul_mem (-(f.2.2 : ℤ)) ha0)
      (by simpa [smul_eq_mul, mul_comm] using
        (formSpan f).smul_mem (((f.2.1 / 2 : ℕ) : ℤ) + 1) hal)
  induction hy using Submodule.span_induction with
  | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact homega_a0
      · exact homega_al
  | zero => simp
  | add x y hx hy ihx ihy =>
      simpa [mul_add] using (formSpan f).add_mem ihx ihy
  | smul n x hx ih =>
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using
        (formSpan f).smul_mem n ih


/-- The ℤ-span of a form ideal's two generators is itself an ideal. -/
noncomputable def formSpanIdeal (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) : Ideal (𝓞 F) where
  carrier := formSpan f
  zero_mem' := (formSpan f).zero_mem
  add_mem' := fun hx hy => (formSpan f).add_mem hx hy
  smul_mem' := by
    intro c x hx
    obtain ⟨u, v, rfl⟩ := exists_omegaOCoords c
    have hu : ((u : 𝓞 F) * x) ∈ formSpan f := by
      simpa [smul_eq_mul] using (formSpan f).smul_mem u hx
    have hv : (omegaO * x) ∈ formSpan f := omega_mul_formSpan f hf x hx
    have huv : ((v : 𝓞 F) * (omegaO * x)) ∈ formSpan f := by
      simpa [smul_eq_mul] using (formSpan f).smul_mem v hv
    simpa [omegaOCoords, omegaOCoords_zero, add_mul, mul_add, mul_assoc] using
      (formSpan f).add_mem hu huv

/-- Integer coordinates in ℤ[ω] are unique. -/
lemma omegaOCoords_eq_zero (a b : ℤ) (h : omegaOCoords a b = 0) : a = 0 ∧ b = 0 := by
  have hF : omegaCoords a b = 0 := by
    have := congrArg (algebraMap (𝓞 F) F) h
    simpa [coe_omegaOCoords] using this
  have h1 : (a : ℝ) + (b : ℝ) * (((1 : ℝ) + Real.sqrt 4190205) / 2) = 0 := by
    have := congrArg real_embedding_F hF
    simpa [omegaCoords, realEmbedding_omegaF] using this
  have h2 : (a : ℝ) + (b : ℝ) * (((1 : ℝ) - Real.sqrt 4190205) / 2) = 0 := by
    have := congrArg realEmbeddingConj hF
    simpa [omegaCoords, realEmbeddingConj_omegaF] using this
  have hdiff : (b : ℝ) * Real.sqrt 4190205 = 0 := by linarith
  have hneq : Real.sqrt 4190205 ≠ 0 := by
    exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 4190205)).ne' 
  have hbR : (b : ℝ) = 0 := by exact mul_eq_zero.mp hdiff |>.resolve_right hneq
  have hb : b = 0 := by exact_mod_cast hbR
  subst b
  have haR : (a : ℝ) = 0 := by simpa using h1
  have ha : a = 0 := by exact_mod_cast haR
  exact ⟨ha, rfl⟩

/-! ### Algebraic-number-theory carrier

HOLOBOUND is now the actual Minkowski bound on integral ideals, not a Set
predicate: every ideal class has an integral representative of norm below the
bound. BRIDGE_COMP and BRIDGE_COMM are the group law and its commutativity in
the ideal class group.
-/

/-- HOLOBOUND (𐑸): every ideal class has an integral representative of norm at
    most 1023 = floor(sqrt 4190205 / 2). -/
theorem holobound_ideal (C : ClassGroup (𝓞 F)) :
    ∃ I : (Ideal (𝓞 F))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 F)) ≤ 1023 := by
  obtain ⟨I, hI, hbound⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hI, ?_⟩
  have hM : (4 / Real.pi : ℝ) ^ (NumberField.InfinitePlace.nrComplexPlaces F) *
        ((Nat.factorial (Module.finrank ℚ F) : ℝ) /
          (Module.finrank ℚ F : ℝ) ^ (Module.finrank ℚ F) *
          Real.sqrt (|(NumberField.discr F : ℤ)| : ℝ)) < 1024 := by
    rw [nrComplexPlaces_F, finrank_F, discr_F_eq_4190205]
    norm_num
    have hsqrt : Real.sqrt (4190205 : ℝ) < 2047 := by
      rw [Real.sqrt_lt] <;> norm_num
    nlinarith
  have hlt : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) < 1024 := lt_of_le_of_lt hbound hM
  have hn : Ideal.absNorm (I : Ideal (𝓞 F)) < 1024 := by exact_mod_cast hlt
  omega

/-- BRIDGE_COMP (𐑑): transitivity of class equality under the class-group law. -/
theorem bridge_comp_ideal (I J K : (Ideal (𝓞 F))⁰)
    (hIJ : ClassGroup.mk0 I = ClassGroup.mk0 J)
    (hJK : ClassGroup.mk0 J = ClassGroup.mk0 K) :
    ClassGroup.mk0 I = ClassGroup.mk0 K := hIJ.trans hJK

/-- BRIDGE_COMM (𐑐): the class-group law is commutative. -/
theorem bridge_comm_ideal (I J : (Ideal (𝓞 F))⁰) :
    ClassGroup.mk0 I * ClassGroup.mk0 J = ClassGroup.mk0 J * ClassGroup.mk0 I :=
  mul_comm _ _

/-! ### Well-definedness of the cycle-to-class map

The Gauss neighbour stays inside `reducedForms`, so every iterate of `rho`
is again a reduced form; iterating `rho_class` therefore transports the class
along the whole cycle.  Combined with `moat_cross` this proves the easy half
of the class/cycle identification: forms in one cycle carry one class.
-/

lemma rho_iter_mem (n : ℕ) (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (rho^[n]) f ∈ reducedForms := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
      simpa [Function.iterate_succ_apply] using ih (rho f) (tempd2_rho_mem f hf)

lemma rho_iter_class (n : ℕ) (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    classOfForm f hf = classOfForm ((rho^[n]) f) (rho_iter_mem n f hf) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      calc
        classOfForm f hf = classOfForm (rho f) (tempd2_rho_mem f hf) := rho_class f hf
        _ = classOfForm ((rho^[n]) (rho f)) (rho_iter_mem n (rho f) (tempd2_rho_mem f hf)) :=
          ih (rho f) (tempd2_rho_mem f hf)
        _ = classOfForm ((rho^[n + 1]) f) (rho_iter_mem (n + 1) f hf) := by
          simp [Function.iterate_succ_apply]

/-- Extract the winding between a reduced form and its canonical representative. -/
lemma exists_rho_iter_cycleMin (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    ∃ n : ℕ, n ≤ 120 ∧ (rho^[n]) f = cycleMin f := by
  have hcross : ∀ f ∈ reducedForms, ∀ g ∈ reducedForms,
      cycleMin f = cycleMin g → ∃ n : ℕ, n ≤ 120 ∧ (rho^[n]) f = g := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using moat_cross
  exact hcross f hf (cycleMin f) (phi_c_cycleMin_mem f hf) (phi_c_roundtrip f hf).symm

/-- Forms in one reduction cycle carry the same ideal class. -/
theorem cycleMin_class (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    classOfForm f hf =
      classOfForm (cycleMin f) (phi_c_cycleMin_mem f hf) := by
  rcases exists_rho_iter_cycleMin f hf with ⟨n, hn, hnf⟩
  calc
    classOfForm f hf = classOfForm ((rho^[n]) f) (rho_iter_mem n f hf) :=
      rho_iter_class n f hf
    _ = classOfForm (cycleMin f) (phi_c_cycleMin_mem f hf) := by simpa [hnf]

/-- A shared canonical representative forces a shared ideal class. -/
theorem same_cycle_class (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (hfg : cycleMin f = cycleMin g) :
    classOfForm f hf = classOfForm g hg := by
  calc
    classOfForm f hf = classOfForm (cycleMin f) (phi_c_cycleMin_mem f hf) := cycleMin_class f hf
    _ = classOfForm (cycleMin g) (phi_c_cycleMin_mem g hg) := by simpa [hfg]
    _ = classOfForm g hg := (cycleMin_class g hg).symm

/-! ### The cycle-to-class map and its finite cardinalities -/

/-- The 64 canonical representatives of the reduction cycles. -/
def cycleReps : Finset (ℕ × ℕ × ℤ) :=
  (reducedForms.map cycleMin).toFinset

/-- The 64 cycle representatives have the declared cardinality: the Finset
    of cycle representatives carries exactly the dedupN count, i.e. the
    certified class number. -/
lemma cycleReps_card : cycleReps.card = 64 := by
  have hnodup : (dedupN (reducedForms.map cycleMin)).Nodup := nodup_dedupN _
  have hfeq : ((dedupN (reducedForms.map cycleMin))).toFinset
      = (reducedForms.map cycleMin).toFinset := by
    apply Finset.ext
    intro x
    simp only [List.mem_toFinset, mem_dedupN]
  calc cycleReps.card
      = ((dedupN (reducedForms.map cycleMin))).toFinset.card := by
        show ((reducedForms.map cycleMin).toFinset).card = _
        rw [hfeq]
    _ = (dedupN (reducedForms.map cycleMin)).length :=
        List.toFinset_card_of_nodup hnodup
    _ = formClassNumber := rfl
    _ = 64 := formClassNumber_eq

lemma cycleReps_mem (r : {f : ℕ × ℕ × ℤ // f ∈ cycleReps}) : r.1 ∈ reducedForms := by
  have hm0 : r.1 ∈ (reducedForms.map cycleMin).toFinset := by
    simpa only [cycleReps] using r.2
  have hm : r.1 ∈ reducedForms.map cycleMin := by
    simpa only [List.mem_toFinset] using hm0
  rcases List.mem_map.mp hm with ⟨f, hf, hfm⟩
  rw [← hfm]
  exact phi_c_cycleMin_mem f hf

/-- The class carried by a cycle representative. -/
noncomputable def repClass (r : {f : ℕ × ℕ × ℤ // f ∈ cycleReps}) : ClassGroup (𝓞 F) :=
  classOfForm r.1 (cycleReps_mem r)

/-- Every reduced form is sent to the same class as its cycle representative. -/
lemma repClass_of_form (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    repClass ⟨cycleMin f, by
      rw [cycleReps]
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨f, hf, rfl⟩⟩ = classOfForm f hf := by
  unfold repClass
  simpa using (cycleMin_class f hf).symm


/-- The cast bridge between integer and natural division by 2. -/
lemma div2_cast (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (((f.2.1 : ℤ) / 2 : ℤ) : 𝓞 F) = ((f.2.1 / 2 : ℕ) : 𝓞 F) := by
  exact congrArg (fun z : ℤ => (z : 𝓞 F)) (k_ediv f hf)

/-- A form ideal is exactly the ℤ-span of its two generators. -/
theorem formIdeal_eq_formSpan (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (formIdeal f : Set (𝓞 F)) = formSpan f := by
  let a0 : 𝓞 F := omegaOCoords (f.1 : ℤ) 0
  let al : 𝓞 F := omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1
  have hform : formIdeal f = Ideal.span ({a0, al} : Set (𝓞 F)) := by
    simp [formIdeal, a0, al, omegaOCoords]
  have ha_mem : a0 ∈ formIdeal f := by
    rw [hform]
    exact Ideal.subset_span (by simp)
  have hal_mem : al ∈ formIdeal f := by
    rw [hform]
    have hal_eq : al = ((f.2.1 / 2 : ℕ) : 𝓞 F) + omegaO := by
      simp [al, omegaOCoords, omegaOCoords_zero]
      exact div2_cast f hf
    rw [hal_eq]
    exact Ideal.subset_span (by simp)
  apply Set.Subset.antisymm
  · intro z hz
    have hle : formIdeal f ≤ formSpanIdeal f hf := by
      rw [hform]
      apply Ideal.span_le.mpr
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Submodule.subset_span (by simp [formSpan, a0, al])
      · exact Submodule.subset_span (by simp [formSpan, a0, al])
    exact (hle hz : z ∈ formSpan f)
  · intro z hz
    have hz' : z ∈ Submodule.span ℤ ({a0, al} : Set (𝓞 F)) := by simpa [formSpan, a0, al] using hz
    apply Submodule.span_induction (p := fun y _ => y ∈ formIdeal f) ?_ ?_ ?_ ?_ hz'
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ha_mem
      · exact hal_mem
    · exact (formIdeal f).zero_mem
    · intro x y _ _ hx hy
      exact (formIdeal f).add_mem hx hy
    · intro a x _ hx
      exact (formIdeal f).toAddSubgroup.zsmul_mem hx a

/-- Class equality supplies the principal multipliers x, y with x·I(f) = y·I(g). -/
lemma class_eq_exists (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (h : classOfForm f hf = classOfForm g hg) :
    ∃ x y : 𝓞 F, x ≠ 0 ∧ y ≠ 0 ∧
      Ideal.span ({x} : Set (𝓞 F)) * formIdeal f =
        Ideal.span ({y} : Set (𝓞 F)) * formIdeal g := by
  rcases ClassGroup.mk0_eq_mk0_iff.mp h with ⟨x, y, hx, hy, hxy⟩
  exact ⟨x, y, hx, hy, hxy⟩

/-- The two generators of a form ideal lie in it. -/
lemma formIdeal_generators_mem (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    omegaOCoords (f.1 : ℤ) 0 ∈ formIdeal f ∧
      omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 ∈ formIdeal f := by
  constructor
  · have hw : omegaOCoords (f.1 : ℤ) 0 ∈ formSpan f :=
      Submodule.subset_span (by simp [formSpan])
    change omegaOCoords (f.1 : ℤ) 0 ∈ (formIdeal f : Set (𝓞 F))
    rw [formIdeal_eq_formSpan f hf]
    exact hw
  · have hw : omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 ∈ formSpan f :=
      Submodule.subset_span (by simp [formSpan])
    change omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 ∈ (formIdeal f : Set (𝓞 F))
    rw [formIdeal_eq_formSpan f hf]
    exact hw

/-- Elements of x·I(f) are ℤ-combinations of x·a and x·α. -/
lemma mem_x_formIdeal (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (x z : 𝓞 F) :
    z ∈ Ideal.span ({x} : Set (𝓞 F)) * formIdeal f ↔
      ∃ p q : ℤ, p • (x * omegaOCoords (f.1 : ℤ) 0) +
        q • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) = z := by
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw0 : w ∈ (formIdeal f : Set (𝓞 F)) := hw
    rw [formIdeal_eq_formSpan f hf] at hw0
    have hw' : w ∈ Submodule.span ℤ ({omegaOCoords (f.1 : ℤ) 0,
        omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1} : Set (𝓞 F)) := by simpa [formSpan] using hw0
    apply Submodule.span_induction (p := fun w _ => ∃ p q : ℤ,
        p • (x * omegaOCoords (f.1 : ℤ) 0) +
          q • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) = x * w) ?_ ?_ ?_ ?_ hw'
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro y1 y2 _ _ ⟨p1, q1, h1⟩ ⟨p2, q2, h2⟩
      refine ⟨p1 + p2, q1 + q2, ?_⟩
      calc
        (p1 + p2) • (x * omegaOCoords (f.1 : ℤ) 0) +
            (q1 + q2) • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
            (p1 • (x * omegaOCoords (f.1 : ℤ) 0) +
              q1 • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) +
            (p2 • (x * omegaOCoords (f.1 : ℤ) 0) +
              q2 • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) := by
                rw [add_smul, add_smul]
                abel
        _ = x * y1 + x * y2 := by rw [h1, h2]
        _ = x * (y1 + y2) := by rw [mul_add]
    · intro a y _ ⟨p, q, h⟩
      refine ⟨a * p, a * q, ?_⟩
      calc
        (a * p) • (x * omegaOCoords (f.1 : ℤ) 0) +
            (a * q) • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
            a • (p • (x * omegaOCoords (f.1 : ℤ) 0) +
              q • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) := by
                rw [smul_add, smul_smul, smul_smul]
        _ = a • (x * y) := by rw [h]
        _ = x * (a • y) := by rw [mul_smul_comm]
  · rintro ⟨p, q, hpq⟩
    refine ⟨p • omegaOCoords (f.1 : ℤ) 0 + q • omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1, ?_, ?_⟩
    · change p • omegaOCoords (f.1 : ℤ) 0 + q • omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 ∈
        (formIdeal f : Set (𝓞 F))
      rw [formIdeal_eq_formSpan f hf]
      exact (formSpan f).add_mem
        ((formSpan f).smul_mem p (Submodule.subset_span (by simp [formSpan])))
        ((formSpan f).smul_mem q (Submodule.subset_span (by simp [formSpan])))
    · rw [← hpq, mul_add, mul_smul_comm, mul_smul_comm]

/-- Class equality yields the two integer transfer matrices between the scaled bases. -/
lemma class_eq_matrices (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (hclass : classOfForm f hf = classOfForm g hg) :
    ∃ x y : 𝓞 F, x ≠ 0 ∧ y ≠ 0 ∧
      ∃ p q r s u v w t : ℤ,
        p • (x * omegaOCoords (f.1 : ℤ) 0) +
          q • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
            y * omegaOCoords (g.1 : ℤ) 0 ∧
        r • (x * omegaOCoords (f.1 : ℤ) 0) +
          s • (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
            y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1 ∧
        u • (y * omegaOCoords (g.1 : ℤ) 0) +
          v • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) =
            x * omegaOCoords (f.1 : ℤ) 0 ∧
        w • (y * omegaOCoords (g.1 : ℤ) 0) +
          t • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) =
            x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 := by
  rcases class_eq_exists f g hf hg hclass with ⟨x, y, hx, hy, hxy⟩
  have hfg := formIdeal_generators_mem f hf
  have hgg := formIdeal_generators_mem g hg
  have hy1 : y * omegaOCoords (g.1 : ℤ) 0 ∈
      Ideal.span ({y} : Set (𝓞 F)) * formIdeal g := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords (g.1 : ℤ) 0, hgg.1, rfl⟩
  have hy2 : y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1 ∈
      Ideal.span ({y} : Set (𝓞 F)) * formIdeal g := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1, hgg.2, rfl⟩
  rw [← hxy] at hy1 hy2
  rcases (mem_x_formIdeal f hf x _).mp hy1 with ⟨p, q, hpq⟩
  rcases (mem_x_formIdeal f hf x _).mp hy2 with ⟨r, s, hrs⟩
  have hx1 : x * omegaOCoords (f.1 : ℤ) 0 ∈
      Ideal.span ({x} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords (f.1 : ℤ) 0, hfg.1, rfl⟩
  have hx2 : x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 ∈
      Ideal.span ({x} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1, hfg.2, rfl⟩
  rw [hxy] at hx1 hx2
  rcases (mem_x_formIdeal g hg y _).mp hx1 with ⟨u, v, huv⟩
  rcases (mem_x_formIdeal g hg y _).mp hx2 with ⟨w, t, hwt⟩
  exact ⟨x, y, hx, hy, p, q, r, s, u, v, w, t, hpq, hrs, huv, hwt⟩


/-- Integer linear independence of a form ideal's two generators. -/
lemma int_form_li (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (c d : ℤ)
    (h : (c : 𝓞 F) * omegaOCoords (f.1 : ℤ) 0 +
        (d : 𝓞 F) * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 = 0) : c = 0 ∧ d = 0 := by
  have hcoord : omegaOCoords (c * (f.1 : ℤ) + d * ((f.2.1 / 2 : ℕ) : ℤ)) d = 0 := by
    rw [← h]
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_add, omegaOCoords_zero]
    ring
  rcases omegaOCoords_eq_zero _ _ hcoord with ⟨hfirst, hd⟩
  subst d
  have ha : (f.1 : ℤ) ≠ 0 := by
    have hp := leading_pos f hf
    omega
  have hc : c = 0 := by
    have hfirst' : c * (f.1 : ℤ) = 0 := by simpa using hfirst
    exact (mul_eq_zero.mp hfirst').resolve_right ha
  exact ⟨hc, rfl⟩

/-- Scaling by a nonzero element preserves the integer linear independence. -/
lemma int_scaled_form_li (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (x : 𝓞 F) (hx : x ≠ 0)
    (c d : ℤ)
    (h : (c : 𝓞 F) * (x * omegaOCoords (f.1 : ℤ) 0) +
        (d : 𝓞 F) * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) = 0) : c = 0 ∧ d = 0 := by
  apply int_form_li f hf c d
  apply (mul_left_cancel₀ hx)
  simpa [mul_add, mul_assoc, mul_comm, mul_left_comm] using h


/-- The transfer matrix from class equality has determinant ±1. -/
lemma class_eq_det (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (hclass : classOfForm f hf = classOfForm g hg) :
    ∃ p q r s : ℤ, p * s - q * r = 1 ∨ p * s - q * r = -1 := by
  rcases class_eq_matrices f g hf hg hclass with
    ⟨x, y, hx, hy, p, q, r, s, u, v, w, t, hpq, hrs, huv, hwt⟩
  have h1 : (u * p + v * r - 1 : ℤ) = 0 ∧ (u * q + v * s : ℤ) = 0 := by
    apply int_scaled_form_li f hf x hx
    rw [← hpq, ← hrs] at huv
    simp only [zsmul_eq_mul] at huv
    calc
      ((u * p + v * r - 1 : ℤ) : 𝓞 F) * (x * omegaOCoords (f.1 : ℤ) 0) +
          ((u * q + v * s : ℤ) : 𝓞 F) * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)
          = u * (p * (x * omegaOCoords (f.1 : ℤ) 0) +
              q * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) +
            v * (r * (x * omegaOCoords (f.1 : ℤ) 0) +
              s * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) -
            x * omegaOCoords (f.1 : ℤ) 0 := by push_cast; ring
      _ = 0 := by rw [huv]; ring
  have h2 : (w * p + t * r : ℤ) = 0 ∧ (w * q + t * s - 1 : ℤ) = 0 := by
    apply int_scaled_form_li f hf x hx
    rw [← hpq, ← hrs] at hwt
    simp only [zsmul_eq_mul] at hwt
    calc
      ((w * p + t * r : ℤ) : 𝓞 F) * (x * omegaOCoords (f.1 : ℤ) 0) +
          ((w * q + t * s - 1 : ℤ) : 𝓞 F) * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)
          = w * (p * (x * omegaOCoords (f.1 : ℤ) 0) +
              q * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) +
            t * (r * (x * omegaOCoords (f.1 : ℤ) 0) +
              s * (x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1)) -
            x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 := by push_cast; ring
      _ = 0 := by rw [hwt]; ring
  have hdet : (p * s - q * r) * (u * t - v * w) = 1 := by
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet) with h | h
  · exact ⟨p, q, r, s, Or.inl h.1⟩
  · exact ⟨p, q, r, s, Or.inr h.1⟩


/-- Coordinates of an algebraic integer in the basis 1, ω. -/
noncomputable def coords (z : 𝓞 F) : ℤ × ℤ :=
  let a := Classical.choose (exists_omegaOCoords z)
  (a, Classical.choose (Classical.choose_spec (exists_omegaOCoords z)))

lemma coords_spec (z : 𝓞 F) : omegaOCoords (coords z).1 (coords z).2 = z := by
  dsimp [coords]
  exact Classical.choose_spec (Classical.choose_spec (exists_omegaOCoords z))

lemma omegaCoordsF_sub (a b c d : ℤ) :
    (algebraMap (𝓞 F) F) (omegaOCoords (a - c) (b - d)) =
      (algebraMap (𝓞 F) F) (omegaOCoords a b) -
        (algebraMap (𝓞 F) F) (omegaOCoords c d) := by
  simp [omegaOCoords, omegaCoords]
  ring

lemma coords_unique (a b : ℤ) (z : 𝓞 F) (h : omegaOCoords a b = z) : coords z = (a, b) := by
  have h0 : omegaOCoords ((coords z).1 - a) ((coords z).2 - b) = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 F) F) (omegaOCoords ((coords z).1 - a) ((coords z).2 - b)) =
      (algebraMap (𝓞 F) F) (0 : 𝓞 F)
    rw [omegaCoordsF_sub]
    have h1 := congrArg (algebraMap (𝓞 F) F) (coords_spec z)
    have h2 := congrArg (algebraMap (𝓞 F) F) h
    rw [h1, h2]
    simp
  rcases omegaOCoords_eq_zero _ _ h0 with ⟨h1, h2⟩
  ext <;> omega

lemma omegaCoordsF_add (a b c d : ℤ) :
    (algebraMap (𝓞 F) F) (omegaOCoords (a + c) (b + d)) =
      (algebraMap (𝓞 F) F) (omegaOCoords a b) +
        (algebraMap (𝓞 F) F) (omegaOCoords c d) := by
  simp [omegaOCoords, omegaCoords]
  ring

lemma coords_add (x y : 𝓞 F) :
    coords (x + y) = ((coords x).1 + (coords y).1, (coords x).2 + (coords y).2) := by
  apply coords_unique
  apply Subtype.ext
  change (algebraMap (𝓞 F) F) (omegaOCoords ((coords x).1 + (coords y).1) ((coords x).2 + (coords y).2)) =
    (algebraMap (𝓞 F) F) (x + y)
  rw [omegaCoordsF_add]
  have h1 := congrArg (algebraMap (𝓞 F) F) (coords_spec x)
  have h2 := congrArg (algebraMap (𝓞 F) F) (coords_spec y)
  rw [h1, h2]
  rfl

lemma omegaCoordsF_smul (n a b : ℤ) :
    (algebraMap (𝓞 F) F) (omegaOCoords (n * a) (n * b)) = (n : F) *
      (algebraMap (𝓞 F) F) (omegaOCoords a b) := by
  simp [omegaOCoords, omegaCoords]
  ring

lemma coords_smul (n : ℤ) (x : 𝓞 F) : coords (n • x) = (n * (coords x).1, n * (coords x).2) := by
  apply coords_unique
  apply Subtype.ext
  change (algebraMap (𝓞 F) F) (omegaOCoords (n * (coords x).1) (n * (coords x).2)) =
    (algebraMap (𝓞 F) F) (n • x)
  rw [omegaCoordsF_smul]
  have h1 := congrArg (algebraMap (𝓞 F) F) (coords_spec x)
  rw [h1]
  simpa [zsmul_eq_mul] using (map_zsmul (algebraMap (𝓞 F) F) n x).symm


/-- The ℤ-linear equivalence between 𝓞 F and ℤ × ℤ. -/
noncomputable def coordEquiv : 𝓞 F ≃ₗ[ℤ] ℤ × ℤ where
  toFun := coords
  invFun p := omegaOCoords p.1 p.2
  left_inv z := coords_spec z
  right_inv p := coords_unique p.1 p.2 _ rfl
  map_add' := coords_add
  map_smul' := coords_smul


/-- The coordinate image of an integral ideal as a ℤ-submodule of ℤ × ℤ. -/
noncomputable def idealCoords (I : Ideal (𝓞 F)) : Submodule ℤ (ℤ × ℤ) :=
  (I.restrictScalars ℤ).map coordEquiv.toLinearMap

lemma idealCoords_mem {I : Ideal (𝓞 F)} {z : 𝓞 F} (hz : z ∈ I) :
    coords z ∈ idealCoords I := by
  exact ⟨z, hz, rfl⟩

/-- The coordinate image of a nonzero ideal has ℤ-rank 2. -/
lemma finrank_idealCoords (I : (Ideal (𝓞 F))⁰) :
    Module.finrank ℤ (idealCoords (I : Ideal (𝓞 F))) = 2 := by
  let a : ℕ := Ideal.absNorm (I : Ideal (𝓞 F))
  have ha : a ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  let v1 : ℤ × ℤ := ((a : ℤ), (0 : ℤ))
  let v2 : ℤ × ℤ := ((0 : ℤ), (a : ℤ))
  have hv1 : v1 ∈ idealCoords (I : Ideal (𝓞 F)) := by
    have hz : (a : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := by
      change ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F))
      exact (Ideal.span_singleton_absNorm_le (I : Ideal (𝓞 F))) (Ideal.subset_span (by simp))
    have hc : coords (a : 𝓞 F) = v1 := by
      apply coords_unique
      change omegaOCoords ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : ℤ) 0 =
        (Ideal.absNorm (I : Ideal (𝓞 F)) : 𝓞 F)
      simp [omegaOCoords, omegaOCoords_zero]
    simpa [hc] using idealCoords_mem hz
  have hv2 : v2 ∈ idealCoords (I : Ideal (𝓞 F)) := by
    have hz0 : (a : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := by
      change ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F))
      exact (Ideal.span_singleton_absNorm_le (I : Ideal (𝓞 F))) (Ideal.subset_span (by simp))
    have hzmul : omegaO * (a : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := I.1.mul_mem_left _ hz0
    have hc : coords (omegaO * (a : 𝓞 F)) = v2 := by
      apply coords_unique 0 (a : ℤ)
      rw [mul_comm]
      simp [omegaOCoords, omegaOCoords_mul]
    simpa [hc] using idealCoords_mem hzmul
  have hind : LinearIndependent ℤ ![v1, v2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have h1 := congrArg Prod.fst hg
      simp [v1, v2] at h1
      exact h1.resolve_right ha
    · have h2 := congrArg Prod.snd hg
      simp [v1, v2] at h2
      exact h2.resolve_right ha
  have hspan : Submodule.span ℤ (Set.range ![v1, v2]) ≤ idealCoords (I : Ideal (𝓞 F)) := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases hz with ⟨i, rfl⟩
    fin_cases i <;> assumption
  have hlow : 2 ≤ Module.finrank ℤ (idealCoords (I : Ideal (𝓞 F))) := by
    calc
      2 = Module.finrank ℤ (Submodule.span ℤ (Set.range ![v1, v2])) := by
        rw [finrank_span_eq_card hind]
        simp
      _ ≤ Module.finrank ℤ (idealCoords (I : Ideal (𝓞 F))) := Submodule.finrank_mono hspan
  have hhigh : Module.finrank ℤ (idealCoords (I : Ideal (𝓞 F))) ≤ 2 := by
    calc
      _ ≤ Module.finrank ℤ (ℤ × ℤ) := Submodule.finrank_le _
      _ = 2 := by simp
  omega


/-- A Smith-normal-form basis of the coordinate image of an ideal. -/
noncomputable def smithBasis (I : (Ideal (𝓞 F))⁰) :
    Basis (Module.Free.ChooseBasisIndex ℤ (ℤ × ℤ)) ℤ (idealCoords (I : Ideal (𝓞 F))) :=
  Submodule.smithNormalFormBotBasis (Module.Free.chooseBasis ℤ (ℤ × ℤ)) (by
    rw [finrank_idealCoords I]
    simp)


/-- The predicate that m occurs as a positive absolute second coordinate. -/
def HasSecond (I : (Ideal (𝓞 F))⁰) (m : ℕ) : Prop :=
  ∃ v ∈ idealCoords (I : Ideal (𝓞 F)), 0 < v.2.natAbs ∧ v.2.natAbs = m

lemma exists_hasSecond (I : (Ideal (𝓞 F))⁰) : ∃ m, HasSecond I m := by
  let a : ℕ := Ideal.absNorm (I : Ideal (𝓞 F))
  have ha : a ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  refine ⟨a, ?_⟩
  have hz0 : ((a : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := by
    change ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F))
    exact (Ideal.span_singleton_absNorm_le (I : Ideal (𝓞 F))) (Ideal.subset_span (by simp))
  have hzmul : omegaO * ((a : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := I.1.mul_mem_left _ hz0
  refine ⟨((0 : ℤ), (a : ℤ)), ?_, by omega, ?_⟩
  · rw [idealCoords, Submodule.mem_map]
    refine ⟨omegaOCoords 0 (a : ℤ), ?_, ?_⟩
    · simpa [omegaOCoords, omegaOCoords_mul, mul_comm] using hzmul
    · apply coords_unique
      rfl
  · simp

/-- The minimal positive absolute second coordinate in the coordinate image. -/
noncomputable def minSecond (I : (Ideal (𝓞 F))⁰) : ℕ := by
  classical
  exact Nat.find (exists_hasSecond I)

lemma minSecond_spec (I : (Ideal (𝓞 F))⁰) : HasSecond I (minSecond I) := by
  classical
  exact Nat.find_spec (exists_hasSecond I)

lemma minSecond_min (I : (Ideal (𝓞 F))⁰) {v : ℤ × ℤ} (hv : v ∈ idealCoords (I : Ideal (𝓞 F)))
    (hv0 : v.2 ≠ 0) : minSecond I ≤ v.2.natAbs := by
  classical
  exact Nat.find_min' (exists_hasSecond I) ⟨v, hv, Int.natAbs_pos.mpr hv0, rfl⟩


/-- A vector in the image whose second coordinate is exactly minSecond. -/
lemma exists_minSecond_vec (I : (Ideal (𝓞 F))⁰) :
    ∃ v ∈ idealCoords (I : Ideal (𝓞 F)), v.2 = (minSecond I : ℤ) := by
  rcases minSecond_spec I with ⟨v, hv, hpos, hnat⟩
  by_cases hsign : 0 ≤ v.2
  · refine ⟨v, hv, ?_⟩
    have : v.2 = (v.2.natAbs : ℤ) := by exact (Int.natAbs_of_nonneg hsign).symm
    rw [this, hnat]
  · refine ⟨-v, (idealCoords (I : Ideal (𝓞 F))).neg_mem hv, ?_⟩
    have hs : v.2 ≤ 0 := le_of_not_ge hsign
    have hneg : (-v).2 = (v.2.natAbs : ℤ) := by
      change -v.2 = (v.2.natAbs : ℤ)
      have hnn : 0 ≤ -v.2 := by linarith
      have hnatneg : ((-v.2).natAbs : ℤ) = -v.2 := by exact Int.natAbs_of_nonneg hnn
      have habs : (-v.2).natAbs = v.2.natAbs := by rw [Int.natAbs_neg]
      rw [← habs, hnatneg]
    rw [hneg, hnat]

lemma minSecond_dvd_snd (I : (Ideal (𝓞 F))⁰) {v : ℤ × ℤ}
    (hv : v ∈ idealCoords (I : Ideal (𝓞 F))) : (minSecond I : ℤ) ∣ v.2 := by
  rcases exists_minSecond_vec I with ⟨w, hw, hw2⟩
  let m : ℤ := minSecond I
  have hmpos : 0 < m := by
    rcases minSecond_spec I with ⟨_, _, h, hnat⟩
    have : 0 < minSecond I := by omega
    change 0 < (minSecond I : ℤ)
    exact_mod_cast this
  let q : ℤ := v.2 / m
  let r : ℤ := v.2 % m
  have hdecomp : v.2 = q * m + r := by
    dsimp [q, r]
    rw [Int.ediv_mul_add_emod]
  have hwmem := (idealCoords (I : Ideal (𝓞 F))).sub_mem hv ((idealCoords (I : Ideal (𝓞 F))).smul_mem q hw)
  have hr2 : (v - q • w).2 = r := by
    simp [hw2]
    linarith
  have hr0 : r = 0 := by
    by_contra hrne
    have hrlt : r.natAbs < m := by
      have hnonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hmpos)
      have hlt : r < m := Int.emod_lt_of_pos _ hmpos
      have hrnat : (r.natAbs : ℤ) = r := by
        exact Int.natAbs_of_nonneg hnonneg
      have hlt' : (r.natAbs : ℤ) < m := by rw [hrnat]; exact hlt
      exact_mod_cast hlt' 
    have hne2 : (v - q • w).2 ≠ 0 := by
      intro h
      apply hrne
      rw [← hr2]
      exact h
    have hmin := minSecond_min I hwmem hne2
    have hnat_eq : (v - q • w).2.natAbs = r.natAbs := by rw [hr2]
    rw [hnat_eq] at hmin
    omega
  rw [hdecomp, hr0, add_zero]
  exact ⟨q, by ring⟩


/-- Predicate: n occurs as a positive absolute first coordinate with zero second coordinate. -/
def HasFirstZero (I : (Ideal (𝓞 F))⁰) (n : ℕ) : Prop :=
  ∃ v ∈ idealCoords (I : Ideal (𝓞 F)), v.2 = 0 ∧ 0 < v.1.natAbs ∧ v.1.natAbs = n

lemma exists_hasFirstZero (I : (Ideal (𝓞 F))⁰) : ∃ n, HasFirstZero I n := by
  let a : ℕ := Ideal.absNorm (I : Ideal (𝓞 F))
  have ha : a ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  refine ⟨a, ?_⟩
  have hz : ((a : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := by
    change ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : 𝓞 F) ∈ (I : Ideal (𝓞 F))
    exact (Ideal.span_singleton_absNorm_le (I : Ideal (𝓞 F))) (Ideal.subset_span (by simp))
  have hmem : ((a : ℤ), (0 : ℤ)) ∈ idealCoords (I : Ideal (𝓞 F)) := by
    rw [idealCoords, Submodule.mem_map]
    exact ⟨(a : 𝓞 F), hz, by apply coords_unique; simp [omegaOCoords, omegaOCoords_zero]⟩
  exact ⟨((a : ℤ), (0 : ℤ)), hmem, rfl, by omega, by simp⟩

noncomputable def minFirst (I : (Ideal (𝓞 F))⁰) : ℕ := by
  classical
  exact Nat.find (exists_hasFirstZero I)

lemma minFirst_spec (I : (Ideal (𝓞 F))⁰) : HasFirstZero I (minFirst I) := by
  classical
  exact Nat.find_spec (exists_hasFirstZero I)

lemma minFirst_min (I : (Ideal (𝓞 F))⁰) {v : ℤ × ℤ}
    (hv : v ∈ idealCoords (I : Ideal (𝓞 F))) (hv2 : v.2 = 0) (hv1 : v.1 ≠ 0) :
    minFirst I ≤ v.1.natAbs := by
  classical
  exact Nat.find_min' (exists_hasFirstZero I) ⟨v, hv, hv2, Int.natAbs_pos.mpr hv1, rfl⟩

lemma exists_minFirst_vec (I : (Ideal (𝓞 F))⁰) :
    ∃ v ∈ idealCoords (I : Ideal (𝓞 F)), v.2 = 0 ∧ v.1 = (minFirst I : ℤ) := by
  rcases minFirst_spec I with ⟨v, hv, hv2, hpos, hnat⟩
  by_cases hsign : 0 ≤ v.1
  · refine ⟨v, hv, hv2, ?_⟩
    have : v.1 = (v.1.natAbs : ℤ) := (Int.natAbs_of_nonneg hsign).symm
    rw [this, hnat]
  · refine ⟨-v, (idealCoords (I : Ideal (𝓞 F))).neg_mem hv, by simp [hv2], ?_⟩
    have hs : v.1 ≤ 0 := le_of_not_ge hsign
    have hnn : 0 ≤ -v.1 := by linarith
    have hnatneg : ((-v.1).natAbs : ℤ) = -v.1 := Int.natAbs_of_nonneg hnn
    have habs : (-v.1).natAbs = v.1.natAbs := by rw [Int.natAbs_neg]
    change -v.1 = (minFirst I : ℤ)
    rw [← hnatneg, habs, hnat]

lemma minFirst_dvd_fst (I : (Ideal (𝓞 F))⁰) {v : ℤ × ℤ}
    (hv : v ∈ idealCoords (I : Ideal (𝓞 F))) (hv2 : v.2 = 0) : (minFirst I : ℤ) ∣ v.1 := by
  rcases exists_minFirst_vec I with ⟨w, hw, hw2, hw1⟩
  let m : ℤ := minFirst I
  have hmpos : 0 < m := by
    rcases minFirst_spec I with ⟨_, _, _, h, hnat⟩
    have : 0 < minFirst I := by omega
    change 0 < (minFirst I : ℤ)
    exact_mod_cast this
  let q : ℤ := v.1 / m
  let r : ℤ := v.1 % m
  have hdecomp : v.1 = q * m + r := by
    dsimp [q, r]
    rw [Int.ediv_mul_add_emod]
  have hwmem := (idealCoords (I : Ideal (𝓞 F))).sub_mem hv ((idealCoords (I : Ideal (𝓞 F))).smul_mem q hw)
  have hw2' : (v - q • w).2 = 0 := by simp [hv2, hw2]
  have hr2 : (v - q • w).1 = r := by simp [hw1]; linarith
  have hr0 : r = 0 := by
    by_contra hrne
    have hnonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hmpos)
    have hlt : r < m := Int.emod_lt_of_pos _ hmpos
    have hrnat : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hnonneg
    have hlt' : (r.natAbs : ℤ) < m := by rw [hrnat]; exact hlt
    have hlt'' : (r.natAbs : ℤ) < (minFirst I : ℤ) := by simpa [m] using hlt'
    have hltNat : r.natAbs < minFirst I := by exact_mod_cast hlt''
    have hne1 : (v - q • w).1 ≠ 0 := by
      intro h
      apply hrne
      rw [← hr2]
      exact h
    have hmin := minFirst_min I hwmem hw2' hne1
    have heq : (v - q • w).1.natAbs = r.natAbs := by rw [hr2]
    rw [heq] at hmin
    omega
  rw [hdecomp, hr0, add_zero]
  exact ⟨q, by ring⟩


/-- Hermite normal form of the coordinate image of an ideal. -/
theorem idealCoords_hnf (I : (Ideal (𝓞 F))⁰) :
    ∃ n k m : ℤ, 0 < n ∧ 0 < m ∧
      idealCoords (I : Ideal (𝓞 F)) =
        Submodule.span ℤ ({((n, 0) : ℤ × ℤ), ((k, m) : ℤ × ℤ)} : Set (ℤ × ℤ)) := by
  rcases exists_minSecond_vec I with ⟨w, hw, hw2⟩
  rcases exists_minFirst_vec I with ⟨u, hu, hu2, hu1⟩
  let n : ℤ := minFirst I
  let m : ℤ := minSecond I
  let k : ℤ := w.1
  refine ⟨n, k, m, ?_, ?_, ?_⟩
  · change 0 < (minFirst I : ℤ)
    rcases minFirst_spec I with ⟨_, _, _, h, hnat⟩
    have : 0 < minFirst I := by omega
    exact_mod_cast this
  · change 0 < (minSecond I : ℤ)
    rcases minSecond_spec I with ⟨_, _, h, hnat⟩
    have : 0 < minSecond I := by omega
    exact_mod_cast this
  · change w.2 = m at hw2
    apply le_antisymm
    · intro v hv
      rcases minSecond_dvd_snd I hv with ⟨q, hq⟩
      change v.2 = m * q at hq
      have hwmem := (idealCoords (I : Ideal (𝓞 F))).sub_mem hv
        ((idealCoords (I : Ideal (𝓞 F))).smul_mem q hw)
      have hwzero : (v - q • w).2 = 0 := by
        simp [hw2, hq]
        ring
      rcases minFirst_dvd_fst I hwmem hwzero with ⟨p, hp⟩
      apply Submodule.mem_span_pair.mpr
      refine ⟨p, q, ?_⟩
      ext
      · simp [hu1, k, n]
        have hp' : v.1 - q * w.1 = n * p := by
          simpa [n, mul_comm] using hp
        change p * n + q * w.1 = v.1
        rw [mul_comm p n]
        linarith
      · simp [hu2, hw2, hq, m]
        exact mul_comm q (minSecond I : ℤ)
    · apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · have hnu : u = ((n, 0) : ℤ × ℤ) := by ext <;> simp [hu1, hu2, n]
        simpa [← hnu] using hu
      · have hkw : w = ((k, m) : ℤ × ℤ) := by ext <;> simp [hw2, k, m]
        simpa [← hkw] using hw


/-- In the HNF, m divides n and k, because ω preserves the ideal. -/
lemma hnf_div (I : (Ideal (𝓞 F))⁰) :
    ∃ n k m : ℤ, 0 < n ∧ 0 < m ∧ m ∣ n ∧ m ∣ k ∧
      idealCoords (I : Ideal (𝓞 F)) =
        Submodule.span ℤ ({((n, 0) : ℤ × ℤ), ((k, m) : ℤ × ℤ)} : Set (ℤ × ℤ)) := by
  rcases idealCoords_hnf I with ⟨n, k, m, hn, hm, hspan⟩
  refine ⟨n, k, m, hn, hm, ?_, ?_, hspan⟩
  · have ha : ((n : ℤ), (0 : ℤ)) ∈ idealCoords (I : Ideal (𝓞 F)) := by
      rw [hspan]
      exact Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩
    have hz : omegaOCoords n 0 ∈ (I : Ideal (𝓞 F)) := by
      rw [idealCoords, Submodule.mem_map] at ha
      rcases ha with ⟨z, hzI, hzcoords⟩
      change coords z = ((n : ℤ), (0 : ℤ)) at hzcoords
      have hz_eq : z = omegaOCoords n 0 := by
        rw [← coords_spec z, hzcoords]
      simpa [hz_eq] using hzI
    have hzmul : omegaO * omegaOCoords n 0 ∈ (I : Ideal (𝓞 F)) := I.1.mul_mem_left _ hz
    have hmem : ((0 : ℤ), (n : ℤ)) ∈ idealCoords (I : Ideal (𝓞 F)) := by
      change (0, n) ∈ idealCoords (I : Ideal (𝓞 F))
      have hc : coords (omegaO * omegaOCoords n 0) = ((0 : ℤ), (n : ℤ)) := by
        apply coords_unique 0 n
        simp [omegaOCoords, omegaOCoords_mul, mul_comm]
      rw [← hc]
      exact idealCoords_mem hzmul
    rw [hspan] at hmem
    rcases Submodule.mem_span_pair.mp hmem with ⟨p, q, hpq⟩
    have h2 := congrArg Prod.snd hpq
    simp at h2
    exact ⟨q, by linarith⟩
  · have hb : ((k : ℤ), (m : ℤ)) ∈ idealCoords (I : Ideal (𝓞 F)) := by
      rw [hspan]
      exact Submodule.mem_span_pair.mpr ⟨0, 1, by simp⟩
    have hz : omegaOCoords k m ∈ (I : Ideal (𝓞 F)) := by
      rw [idealCoords, Submodule.mem_map] at hb
      rcases hb with ⟨z, hzI, hzcoords⟩
      change coords z = ((k : ℤ), (m : ℤ)) at hzcoords
      have hz_eq : z = omegaOCoords k m := by
        rw [← coords_spec z, hzcoords]
      simpa [hz_eq] using hzI
    have hzmul : omegaO * omegaOCoords k m ∈ (I : Ideal (𝓞 F)) := I.1.mul_mem_left _ hz
    have hmem : ((1047551 : ℤ) * m, k + m) ∈ idealCoords (I : Ideal (𝓞 F)) := by
      have hc : coords (omegaO * omegaOCoords k m) = ((1047551 : ℤ) * m, k + m) := by
        apply coords_unique (1047551 * m) (k + m)
        rw [show omegaO = omegaOCoords 0 1 by simp [omegaOCoords], omegaOCoords_mul]
        congr 1 <;> ring
      rw [← hc]
      exact idealCoords_mem hzmul
    rw [hspan] at hmem
    rcases Submodule.mem_span_pair.mp hmem with ⟨p, q, hpq⟩
    have h2 := congrArg Prod.snd hpq
    simp at h2
    exact ⟨q - 1, by linarith⟩



/-- Membership in the coordinate image reflects back to ideal membership. -/
lemma mem_ideal_of_coords_mem (I : Ideal (𝓞 F)) {z : 𝓞 F}
    (hz : coords z ∈ idealCoords I) : z ∈ I := by
  rw [idealCoords, Submodule.mem_map] at hz
  rcases hz with ⟨w, hwI, hwc⟩
  change coords w = coords z at hwc
  have hw_eq : w = z := by
    rw [← coords_spec w, hwc]
    exact coords_spec z
  simpa [hw_eq] using hwI

/-- The ideal is generated by the two HNF coordinate generators. -/
lemma ideal_eq_hnf_span (I : (Ideal (𝓞 F))⁰) (n k m : ℤ)
    (hspan : idealCoords (I : Ideal (𝓞 F)) =
      Submodule.span ℤ ({((n, 0) : ℤ × ℤ), ((k, m) : ℤ × ℤ)} : Set (ℤ × ℤ))) :
    (I : Ideal (𝓞 F)) = Ideal.span ({omegaOCoords n 0, omegaOCoords k m} : Set (𝓞 F)) := by
  apply le_antisymm
  · intro z hz
    have hzc : coords z ∈ idealCoords (I : Ideal (𝓞 F)) := idealCoords_mem hz
    rw [hspan] at hzc
    rcases Submodule.mem_span_pair.mp hzc with ⟨p, q, hpq⟩
    have hpqs : coords z = p • ((n, 0) : ℤ × ℤ) + q • ((k, m) : ℤ × ℤ) := hpq.symm
    have heq : z = p • omegaOCoords n 0 + q • omegaOCoords k m := by
      apply Subtype.ext
      change (algebraMap (𝓞 F) F) z =
        (algebraMap (𝓞 F) F) (p • omegaOCoords n 0 + q • omegaOCoords k m)
      rw [show (algebraMap (𝓞 F) F) z =
          (algebraMap (𝓞 F) F) (omegaOCoords (coords z).1 (coords z).2) by
        exact (congrArg (algebraMap (𝓞 F) F) (coords_spec z)).symm]
      have h1 := congrArg Prod.fst hpqs
      have h2 := congrArg Prod.snd hpqs
      simp at h1 h2
      simp [omegaOCoords, omegaCoords]
      rw [h1, h2]
      push_cast
      ring
    rw [heq]
    exact (Ideal.span ({omegaOCoords n 0, omegaOCoords k m} : Set (𝓞 F))).add_mem
      ((Ideal.span ({omegaOCoords n 0, omegaOCoords k m} : Set (𝓞 F))).toAddSubgroup.zsmul_mem
        (Ideal.subset_span (by left; rfl)) p)
      ((Ideal.span ({omegaOCoords n 0, omegaOCoords k m} : Set (𝓞 F))).toAddSubgroup.zsmul_mem
        (Ideal.subset_span (by right; rfl)) q)
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · apply mem_ideal_of_coords_mem
      rw [hspan]
      exact Submodule.subset_span (by left; apply coords_unique; rfl)
    · apply mem_ideal_of_coords_mem
      rw [hspan]
      exact Submodule.subset_span (by right; apply coords_unique; rfl)


/-- A form ideal written in integer coordinates: ⟨a, b + ω⟩. -/
noncomputable def formIdealZ (a b : ℤ) : Ideal (𝓞 F) :=
  Ideal.span ({omegaOCoords a 0, omegaOCoords b 1} : Set (𝓞 F))

/-- The HNF of an ideal is a principal multiple of a coordinate form ideal. -/
lemma ideal_eq_principal_form (I : (Ideal (𝓞 F))⁰) :
    ∃ m a b : ℤ, 0 < m ∧
      (I : Ideal (𝓞 F)) = Ideal.span ({omegaOCoords m 0} : Set (𝓞 F)) * formIdealZ a b := by
  rcases hnf_div I with ⟨n, k, m, hn, hm, hmn, hmk, hspan⟩
  rcases hmn with ⟨a, ha⟩
  rcases hmk with ⟨b, hb⟩
  have hma : omegaOCoords m 0 * omegaOCoords a 0 = omegaOCoords n 0 := by
    apply Subtype.ext
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_zero, ha]
  have hmb : omegaOCoords m 0 * omegaOCoords b 1 = omegaOCoords k m := by
    apply Subtype.ext
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_zero, hb]
    ring_nf
  refine ⟨m, a, b, hm, ?_⟩
  rw [ideal_eq_hnf_span I n k m hspan]
  unfold formIdealZ
  rw [Ideal.span_mul_span]
  congr 1
  ext z
  constructor
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨omegaOCoords m 0, by simp, omegaOCoords a 0, by simp, by simpa using hma⟩
    · exact ⟨omegaOCoords m 0, by simp, omegaOCoords b 1, by simp, by simpa using hmb⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_singleton_iff] at hx
    subst x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · left
      simpa using hma
    · right
      simpa using hmb


/-- A coordinate form ideal is nonzero when a is nonzero. -/
lemma formIdealZ_ne_bot (a b : ℤ) (ha : a ≠ 0) : formIdealZ a b ≠ ⊥ := by
  intro h
  have hmem : omegaOCoords a 0 ∈ formIdealZ a b := Ideal.subset_span (by simp [formIdealZ])
  rw [h] at hmem
  have hz : omegaOCoords a 0 = 0 := by simpa using hmem
  exact ha (omegaOCoords_eq_zero a 0 hz).1

/-- The ideal class of an ideal equals that of its coordinate form ideal. -/
lemma class_eq_formZ (I : (Ideal (𝓞 F))⁰) :
    ∃ a b : ℤ, ∃ hJ : formIdealZ a b ≠ ⊥,
      ClassGroup.mk0 I = ClassGroup.mk0 ⟨formIdealZ a b, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ := by
  rcases hnf_div I with ⟨n, k, m, hn, hm, hmn, hmk, hspan⟩
  rcases hmn with ⟨a, ha⟩
  rcases hmk with ⟨b, hb⟩
  have hapos : 0 < a := by nlinarith [hn, hm, ha]
  have hJne : formIdealZ a b ≠ ⊥ := formIdealZ_ne_bot a b (ne_of_gt hapos)
  have hma : omegaOCoords m 0 * omegaOCoords a 0 = omegaOCoords n 0 := by
    apply Subtype.ext
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_zero, ha]
  have hmb : omegaOCoords m 0 * omegaOCoords b 1 = omegaOCoords k m := by
    apply Subtype.ext
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_zero, hb]
    ring_nf
  have hIeq : (I : Ideal (𝓞 F)) =
      Ideal.span ({omegaOCoords m 0} : Set (𝓞 F)) * formIdealZ a b := by
    rw [ideal_eq_hnf_span I n k m hspan]
    unfold formIdealZ
    rw [Ideal.span_mul_span]
    congr 1
    ext z
    constructor
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨omegaOCoords m 0, by simp, omegaOCoords a 0, by simp, by simpa using hma⟩
      · exact ⟨omegaOCoords m 0, by simp, omegaOCoords b 1, by simp, by simpa using hmb⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff] at hx
      subst x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · left; simpa using hma
      · right; simpa using hmb
  refine ⟨a, b, hJne, ?_⟩
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨1, omegaOCoords m 0, one_ne_zero, ?_, ?_⟩
  · intro hzero
    exact (ne_of_gt hm) (omegaOCoords_eq_zero m 0 hzero).1
  · rw [hIeq]
    simp


/-- If m·J is an ideal with m nonzero, J is closed under multiplication by ω. -/
lemma formIdealZ_closed_of_eq (I : (Ideal (𝓞 F))⁰) (m a b : ℤ) (hm : 0 < m)
    (hIeq : (I : Ideal (𝓞 F)) =
      Ideal.span ({omegaOCoords m 0} : Set (𝓞 F)) * formIdealZ a b) :
    omegaO * omegaOCoords b 1 ∈ formIdealZ a b := by
  have hm0 : omegaOCoords m 0 ≠ 0 := by
    intro hz
    exact (ne_of_gt hm) (omegaOCoords_eq_zero m 0 hz).1
  have hbmem : omegaOCoords b 1 ∈ formIdealZ a b :=
    Ideal.subset_span (by simp [formIdealZ])
  have hprod : omegaOCoords m 0 * omegaOCoords b 1 ∈ (I : Ideal (𝓞 F)) := by
    rw [hIeq, Ideal.mem_span_singleton_mul]
    exact ⟨omegaOCoords b 1, hbmem, rfl⟩
  have hmul : omegaO * (omegaOCoords m 0 * omegaOCoords b 1) ∈ (I : Ideal (𝓞 F)) :=
    (I : Ideal (𝓞 F)).mul_mem_left _ hprod
  rw [hIeq, Ideal.mem_span_singleton_mul] at hmul
  rcases hmul with ⟨w, hw, hw_eq⟩
  have heq : omegaOCoords m 0 * w = omegaOCoords m 0 * (omegaO * omegaOCoords b 1) := by
    rw [hw_eq]
    ring
  have hw_eq' : w = omegaO * omegaOCoords b 1 := mul_left_cancel₀ hm0 heq
  simpa [hw_eq'] using hw

/-- The quotient of 𝓞 F by I is additively equivalent to ℤ² modulo the HNF lattice. -/
noncomputable def idealQuotEquiv (I : (Ideal (𝓞 F))⁰) :
    (𝓞 F ⧸ (I : Ideal (𝓞 F)).restrictScalars ℤ) ≃ₗ[ℤ]
      ((ℤ × ℤ) ⧸ idealCoords (I : Ideal (𝓞 F))) := by
  let p := (I : Ideal (𝓞 F)).restrictScalars ℤ
  let q := idealCoords (I : Ideal (𝓞 F))
  apply Submodule.Quotient.equiv p q coordEquiv
  rfl


/-- The standard basis of ℤ × ℤ. -/
noncomputable def z2Basis : Basis (Fin 2) ℤ (ℤ × ℤ) := Basis.finTwoProd ℤ

lemma z2Basis_det (f : Fin 2 → ℤ × ℤ) :
    z2Basis.det f = (Matrix.of (fun i j : Fin 2 => (![(f j).1, (f j).2] : Fin 2 → ℤ) i)).det := by
  rw [Basis.det_apply]
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z2Basis, Basis.toMatrix_apply, Basis.finTwoProd, LinearEquiv.finTwoArrow]

/-- The norm of I in terms of the HNF generators. -/
lemma absNorm_eq_hnf_det (I : (Ideal (𝓞 F))⁰) (n k m : ℤ)
    (hn : 0 < n) (hm : 0 < m)
    (hspan : idealCoords (I : Ideal (𝓞 F)) =
      Submodule.span ℤ ({((n, 0) : ℤ × ℤ), ((k, m) : ℤ × ℤ)} : Set (ℤ × ℤ))) :
    Ideal.absNorm (I : Ideal (𝓞 F)) = (n * m).natAbs := by
  classical
  let L := idealCoords (I : Ideal (𝓞 F))
  let v : Fin 2 → ℤ × ℤ := ![(n, 0), (k, m)]
  have hrange : Set.range v = ({((n, 0) : ℤ × ℤ), ((k, m) : ℤ × ℤ)} : Set (ℤ × ℤ)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · intro hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hind : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h2 := congrArg Prod.snd hg
    simp [v] at h2
    fin_cases i
    · have h1 := congrArg Prod.fst hg
      simp [v, h2.resolve_right (ne_of_gt hm)] at h1
      exact h1.resolve_right (ne_of_gt hn)
    · exact h2.resolve_right (ne_of_gt hm)
  have hspanRange : Submodule.span ℤ (Set.range v) = L := by
    rw [hrange, ← hspan]
  let bL : Basis (Fin 2) ℤ L := Basis.mk (v := fun i => ⟨v i, by
      rw [← hspanRange]
      exact Submodule.subset_span ⟨i, rfl⟩⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg' : ∑ i, g i • v i = (0 : ℤ × ℤ) := by
        simpa [smul_eq_mul] using congrArg Subtype.val hg
      exact Fintype.linearIndependent_iff.mp hind g hg' i)
    (by
      intro z hz
      have hzL : (z : ℤ × ℤ) ∈ Submodule.span ℤ (Set.range v) := by
        rw [hspanRange]
        exact z.property
      rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hzL with ⟨c, hc⟩
      apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
      refine ⟨c, ?_⟩
      have hcv : (∑ i, c i • v i : ℤ × ℤ) = (z : ℤ × ℤ) := by
        simpa [smul_eq_mul] using hc
      ext
      · simpa [smul_eq_mul] using congrArg Prod.fst hcv
      · simpa [smul_eq_mul] using congrArg Prod.snd hcv)
  have hdetbL : (z2Basis.det (fun i => (bL i : ℤ × ℤ))).natAbs = (n * m).natAbs := by
    rw [z2Basis_det]
    rw [show (Matrix.of (fun i j : Fin 2 =>
      (![((bL j : L) : ℤ × ℤ).1, ((bL j : L) : ℤ × ℤ).2] : Fin 2 → ℤ) i)).det = n * m by
      rw [Matrix.det_fin_two]
      simp [bL, v]]
  have hindex : L.toAddSubgroup.index = (z2Basis.det (fun i => (bL i : ℤ × ℤ))).natAbs :=
    AddSubgroup.index_eq_natAbs_det z2Basis L.toAddSubgroup bL
  have hcard : Ideal.absNorm (I : Ideal (𝓞 F)) = L.toAddSubgroup.index := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    change Nat.card (𝓞 F ⧸ (I : Ideal (𝓞 F)).restrictScalars ℤ) =
      (idealCoords (I : Ideal (𝓞 F))).toAddSubgroup.index
    have hq := Nat.card_congr (idealQuotEquiv I).toEquiv
    rw [hq]
    change Nat.card ((ℤ × ℤ) ⧸ (idealCoords (I : Ideal (𝓞 F))).toAddSubgroup) =
      (idealCoords (I : Ideal (𝓞 F))).toAddSubgroup.index
    rw [AddSubgroup.index_eq_card]
  rw [hcard, hindex, hdetbL]


/-- The divisibility needed for the third quadratic-form coefficient. -/
lemma hnf_coeff_dvd (I : (Ideal (𝓞 F))⁰) (hbound : Ideal.absNorm (I : Ideal (𝓞 F)) ≤ 1023) :
    ∃ a b : ℤ, ∃ hJ : formIdealZ a b ≠ ⊥, 0 < a ∧ a ≤ 1023 ∧
      a ∣ b ^ 2 + b - 1047551 ∧
      ClassGroup.mk0 I = ClassGroup.mk0 ⟨formIdealZ a b,
        mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ := by
  rcases hnf_div I with ⟨n, k, m, hn, hm, hmn, hmk, hspan⟩
  rcases hmn with ⟨a, ha⟩
  rcases hmk with ⟨b, hb⟩
  have hapos : 0 < a := by nlinarith
  have hspanI : (I : Ideal (𝓞 F)) = Ideal.span ({omegaOCoords n 0, omegaOCoords k m} : Set (𝓞 F)) :=
    ideal_eq_hnf_span I n k m hspan
  have hkmem : omegaOCoords k m ∈ (I : Ideal (𝓞 F)) := by
    rw [hspanI]
    exact Ideal.subset_span (by simp)
  have hdvd := Ideal.absNorm_dvd_norm_of_mem (I := (I : Ideal (𝓞 F))) hkmem
  have hnorm : Ideal.absNorm (I : Ideal (𝓞 F)) = (m * m * a) := by
    rw [absNorm_eq_hnf_det I n k m hn hm hspan]
    rw [ha]
    have hnonneg : 0 ≤ m * a * m := by positivity
    rw [Int.natAbs_of_nonneg hnonneg]
    ring
  have hnormkm : Algebra.norm ℤ (omegaOCoords k m) = k ^ 2 + k * m - 1047551 * m ^ 2 := by
    have hq : ((Algebra.norm ℤ (omegaOCoords k m) : ℤ) : ℚ) =
        ((k ^ 2 + k * m - 1047551 * m ^ 2 : ℤ) : ℚ) := by
      rw [Algebra.coe_norm_int]
      change Algebra.norm ℚ (omegaCoords k m) = ((k ^ 2 + k * m - 1047551 * m ^ 2 : ℤ) : ℚ)
      rw [norm_omegaCoords]
      norm_num
    exact_mod_cast hq
  rw [hnorm, hnormkm] at hdvd
  rw [hb] at hdvd
  ring_nf at hdvd
  have ha_dvd : a ∣ b ^ 2 + b - 1047551 := by
    rcases hdvd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hm2ne : (m ^ 2 : ℤ) ≠ 0 := by nlinarith
    apply mul_left_cancel₀ hm2ne
    ring_nf at hz ⊢
    exact hz
  have hale : a ≤ 1023 := by
    have hboundZ : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℤ) ≤ 1023 := by exact_mod_cast hbound
    rw [hnorm] at hboundZ
    have hm1 : 1 ≤ m := by omega
    nlinarith
  have hJne : formIdealZ a b ≠ ⊥ := formIdealZ_ne_bot a b (ne_of_gt hapos)
  refine ⟨a, b, hJne, hapos, hale, ha_dvd, ?_⟩
  have hma : omegaOCoords m 0 * omegaOCoords a 0 = omegaOCoords n 0 := by
    apply Subtype.ext
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_zero, ha]
  have hmb : omegaOCoords m 0 * omegaOCoords b 1 = omegaOCoords k m := by
    apply Subtype.ext
    simp [omegaOCoords, omegaOCoords_mul, omegaOCoords_zero, hb]
    ring_nf
  have hIeq : (I : Ideal (𝓞 F)) =
      Ideal.span ({omegaOCoords m 0} : Set (𝓞 F)) * formIdealZ a b := by
    rw [hspanI]
    unfold formIdealZ
    rw [Ideal.span_mul_span]
    congr 1
    ext z
    constructor
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨omegaOCoords m 0, by simp, omegaOCoords a 0, by simp, by simpa using hma⟩
      · exact ⟨omegaOCoords m 0, by simp, omegaOCoords b 1, by simp, by simpa using hmb⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_singleton_iff] at hx
      subst x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · left; simpa using hma
      · right; simpa using hmb
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨1, omegaOCoords m 0, one_ne_zero, ?_, ?_⟩
  · intro hzero
    exact (ne_of_gt hm) (omegaOCoords_eq_zero m 0 hzero).1
  · rw [hIeq]
    simp



/-- Shifting the second generator by a multiple of the first does not change
    the coordinate form ideal. -/
lemma formIdealZ_shift (a b k : ℤ) : formIdealZ a b = formIdealZ a (b + a * k) := by
  unfold formIdealZ
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · let J := Ideal.span ({omegaOCoords a 0, omegaOCoords (b + a * k) 1} : Set (𝓞 F))
      have ha : omegaOCoords a 0 ∈ J := Ideal.subset_span (by simp)
      have hak_eq : omegaOCoords (a * (-k)) 0 = algebraMap ℤ (𝓞 F) (-k) * omegaOCoords a 0 := by
        ext
        simp [omegaOCoords]
        ring
      have hnegmem : omegaOCoords (a * (-k)) 0 ∈ J := by
        rw [hak_eq]
        exact J.mul_mem_left _ ha
      have hsum : omegaOCoords b 1 = omegaOCoords (b + a * k) 1 + omegaOCoords (a * (-k)) 0 := by
        ext
        simp [omegaOCoords]
        ring
      rw [hsum]
      exact J.add_mem (Ideal.subset_span (by simp)) hnegmem
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · let J := Ideal.span ({omegaOCoords a 0, omegaOCoords b 1} : Set (𝓞 F))
      have ha : omegaOCoords a 0 ∈ J := Ideal.subset_span (by simp)
      have hak_eq : omegaOCoords (a * k) 0 = algebraMap ℤ (𝓞 F) k * omegaOCoords a 0 := by
        ext
        simp [omegaOCoords]
        ring
      have hkmem : omegaOCoords (a * k) 0 ∈ J := by
        rw [hak_eq]
        exact J.mul_mem_left _ ha
      have hsum : omegaOCoords (b + a * k) 1 = omegaOCoords b 1 + omegaOCoords (a * k) 0 := by
        ext
        simp [omegaOCoords]
        ring
      rw [hsum]
      exact J.add_mem (Ideal.subset_span (by simp)) hkmem

/-- The coordinate form ideal agrees with the reduced-form ideal at a form. -/
lemma formIdealZ_eq_formIdeal (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    formIdealZ (f.1 : ℤ) (((f.2.1 / 2 : ℕ) : ℤ)) = formIdeal f := by
  unfold formIdealZ formIdeal
  apply congrArg Ideal.span
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · simp [omegaOCoords_zero]
    · simp [omegaOCoords]
  · rintro (rfl | rfl)
    · simp [omegaOCoords_zero]
    · simp [omegaOCoords]

/-- The reduced form attached to a small coordinate form ideal. -/
lemma small_form_represented (a b : ℤ) (ha : 0 < a) (hale : a ≤ 1023)
    (hdvd : a ∣ b ^ 2 + b - 1047551) :
    ∃ f : ℕ × ℕ × ℤ, f ∈ reducedForms ∧ formIdealZ a b = formIdeal f := by
  have hbmod_nonneg : 0 ≤ b % a := Int.emod_nonneg b (ne_of_gt ha)
  have hbmod_lt : b % a < a := Int.emod_lt_of_pos b ha
  have hbmod_eq : ((b % a).toNat : ℤ) = b % a := Int.toNat_of_nonneg hbmod_nonneg
  have hcong : b ≡ b % a [ZMOD a] := (Int.mod_modEq b a).symm
  have hsub : b ^ 2 + b - 1047551 ≡ (b % a) ^ 2 + (b % a) - 1047551 [ZMOD a] :=
    (hcong.pow 2).add hcong |>.sub (Int.ModEq.refl 1047551)
  have hdiff : a ∣ ((b % a) ^ 2 + (b % a) - 1047551) - (b ^ 2 + b - 1047551) :=
    Int.modEq_iff_dvd.mp hsub
  have hbmod_dvd : a ∣ (b % a) ^ 2 + (b % a) - 1047551 := by
    have hs := dvd_add hdvd hdiff
    convert hs using 1 <;> ring
  let A : Fin 1024 := ⟨a.toNat, by omega⟩
  let B : Fin 1024 := ⟨(b % a).toNat, by omega⟩
  have hA0 : A.val ≠ 0 := by
    dsimp [A]
    omega
  have hBA : B.val < A.val := by
    dsimp [A, B]
    omega
  have hAval : (A.val : ℤ) = a := by simp [A, Int.toNat_of_nonneg (le_of_lt ha)]
  have hBval : (B.val : ℤ) = b % a := by simp [B, hbmod_eq]
  have hAdvd : (A.val : ℤ) ∣ (B.val : ℤ) ^ 2 + B.val - 1047551 := by
    rw [hAval, hBval]
    exact hbmod_dvd
  let f := formShift A.val B.val
  have hfmem : f ∈ reducedForms := shift_mem_reduced A B hA0 hBA hAdvd
  have hfshift : ((f.2.1 / 2 : ℕ) : ℤ) = (B.val : ℤ) + (A.val : ℤ) * shiftK A.val B.val :=
    shift_eq A B hA0 hBA hAdvd
  refine ⟨f, hfmem, ?_⟩
  calc
    formIdealZ a b = formIdealZ a ((b % a) + a * (b / a)) := by rw [Int.emod_add_mul_ediv]
    _ = formIdealZ a (b % a) := (formIdealZ_shift a (b % a) (b / a)).symm
    _ = formIdealZ a ((b % a) + a * shiftK A.val B.val) := formIdealZ_shift a (b % a) (shiftK A.val B.val)
    _ = formIdealZ (f.1 : ℤ) (((f.2.1 / 2 : ℕ) : ℤ)) := by
      have hf1 : f.1 = A.val := by simp [f, formShift]
      rw [hf1, hAval, hfshift, hAval, hBval]
    _ = formIdeal f := formIdealZ_eq_formIdeal f hfmem



/-- Equal ideals carry equal classes, independently of the nonzero proofs. -/
lemma mk0_eq_of_eq {J K : Ideal (𝓞 F)} (hJ : J ≠ ⊥) (hK : K ≠ ⊥) (hJK : J = K) :
    ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ =
      ClassGroup.mk0 ⟨K, mem_nonZeroDivisors_iff_ne_zero.mpr hK⟩ := by
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
  simpa [hJK]

/-- Every ideal class is represented by one of the 64 cycle representatives. -/
lemma repClass_surjective : Function.Surjective repClass := by
  intro C
  obtain ⟨I, hI, hbound⟩ := holobound_ideal C
  obtain ⟨a, b, hJ, hapos, hale, hdvd, hclass⟩ := hnf_coeff_dvd I hbound
  obtain ⟨f, hf, hform⟩ := small_form_represented a b hapos hale hdvd
  let r : {f : ℕ × ℕ × ℤ // f ∈ cycleReps} := ⟨cycleMin f, by
    rw [cycleReps]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨f, hf, rfl⟩⟩
  refine ⟨r, ?_⟩
  calc
    repClass r = classOfForm f hf := repClass_of_form f hf
    _ = ClassGroup.mk0 ⟨formIdeal f, mem_nonZeroDivisors_iff_ne_zero.mpr
        (formIdeal_ne_bot f hf)⟩ := rfl
    _ = ClassGroup.mk0 ⟨formIdealZ a b, mem_nonZeroDivisors_iff_ne_zero.mpr hJ⟩ :=
      (mk0_eq_of_eq (formIdealZ_ne_bot a b (ne_of_gt hapos)) (formIdeal_ne_bot f hf) hform).symm
    _ = ClassGroup.mk0 I := hclass.symm
    _ = C := hI

/-- The class number is at most the number of reduction cycles. -/
lemma classNumber_le_64 : NumberField.classNumber F ≤ 64 := by
  rw [NumberField.classNumber]
  calc
    Fintype.card (ClassGroup (𝓞 F)) ≤ Fintype.card {f : ℕ × ℕ × ℤ // f ∈ cycleReps} :=
      Fintype.card_le_of_surjective repClass repClass_surjective
    _ = cycleReps.card := by rw [Fintype.card_coe]
    _ = 64 := cycleReps_card

end Imscribing.Millennium.StarkClassNumberLink

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkClassNumberLink.absNorm_eq_hnf_det
#print axioms Imscribing.Millennium.StarkClassNumberLink.bridge_comm_ideal
#print axioms Imscribing.Millennium.StarkClassNumberLink.bridge_comp_ideal
#print axioms Imscribing.Millennium.StarkClassNumberLink.classNumber_le_64
#print axioms Imscribing.Millennium.StarkClassNumberLink.class_eq_det
#print axioms Imscribing.Millennium.StarkClassNumberLink.class_eq_exists
#print axioms Imscribing.Millennium.StarkClassNumberLink.class_eq_formZ
#print axioms Imscribing.Millennium.StarkClassNumberLink.class_eq_matrices
#print axioms Imscribing.Millennium.StarkClassNumberLink.coe_omegaOCoords
#print axioms Imscribing.Millennium.StarkClassNumberLink.coords_add
#print axioms Imscribing.Millennium.StarkClassNumberLink.coords_smul
#print axioms Imscribing.Millennium.StarkClassNumberLink.coords_spec
#print axioms Imscribing.Millennium.StarkClassNumberLink.coords_unique
#print axioms Imscribing.Millennium.StarkClassNumberLink.cycleMin_class
#print axioms Imscribing.Millennium.StarkClassNumberLink.cycleReps_card
#print axioms Imscribing.Millennium.StarkClassNumberLink.cycleReps_mem
#print axioms Imscribing.Millennium.StarkClassNumberLink.div2_cast
#print axioms Imscribing.Millennium.StarkClassNumberLink.exists_hasFirstZero
#print axioms Imscribing.Millennium.StarkClassNumberLink.exists_hasSecond
#print axioms Imscribing.Millennium.StarkClassNumberLink.exists_minFirst_vec
#print axioms Imscribing.Millennium.StarkClassNumberLink.exists_minSecond_vec
#print axioms Imscribing.Millennium.StarkClassNumberLink.exists_omegaOCoords
#print axioms Imscribing.Millennium.StarkClassNumberLink.exists_rho_iter_cycleMin
#print axioms Imscribing.Millennium.StarkClassNumberLink.finrank_idealCoords
#print axioms Imscribing.Millennium.StarkClassNumberLink.first_generator_ne_zero
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdealZ_closed_of_eq
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdealZ_eq_formIdeal
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdealZ_ne_bot
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdealZ_shift
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdeal_eq_formSpan
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdeal_generators_mem
#print axioms Imscribing.Millennium.StarkClassNumberLink.formIdeal_ne_bot
#print axioms Imscribing.Millennium.StarkClassNumberLink.hnf_coeff_dvd
#print axioms Imscribing.Millennium.StarkClassNumberLink.hnf_div
#print axioms Imscribing.Millennium.StarkClassNumberLink.holobound_ideal
#print axioms Imscribing.Millennium.StarkClassNumberLink.idealCoords_hnf
#print axioms Imscribing.Millennium.StarkClassNumberLink.idealCoords_mem
#print axioms Imscribing.Millennium.StarkClassNumberLink.ideal_eq_hnf_span
#print axioms Imscribing.Millennium.StarkClassNumberLink.ideal_eq_principal_form
#print axioms Imscribing.Millennium.StarkClassNumberLink.int_form_li
#print axioms Imscribing.Millennium.StarkClassNumberLink.int_scaled_form_li
#print axioms Imscribing.Millennium.StarkClassNumberLink.mem_ideal_of_coords_mem
#print axioms Imscribing.Millennium.StarkClassNumberLink.mem_x_formIdeal
#print axioms Imscribing.Millennium.StarkClassNumberLink.minFirst_dvd_fst
#print axioms Imscribing.Millennium.StarkClassNumberLink.minFirst_min
#print axioms Imscribing.Millennium.StarkClassNumberLink.minFirst_spec
#print axioms Imscribing.Millennium.StarkClassNumberLink.minSecond_dvd_snd
#print axioms Imscribing.Millennium.StarkClassNumberLink.minSecond_min
#print axioms Imscribing.Millennium.StarkClassNumberLink.minSecond_spec
#print axioms Imscribing.Millennium.StarkClassNumberLink.mk0_eq_of_eq
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaCoordsF_add
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaCoordsF_smul
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaCoordsF_sub
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaOCoords_add
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaOCoords_eq_zero
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaOCoords_mul
#print axioms Imscribing.Millennium.StarkClassNumberLink.omegaOCoords_zero
#print axioms Imscribing.Millennium.StarkClassNumberLink.omega_mul_formSpan
#print axioms Imscribing.Millennium.StarkClassNumberLink.parity_generator
#print axioms Imscribing.Millennium.StarkClassNumberLink.principal_alpha
#print axioms Imscribing.Millennium.StarkClassNumberLink.principal_beta
#print axioms Imscribing.Millennium.StarkClassNumberLink.principal_ideal_eq
#print axioms Imscribing.Millennium.StarkClassNumberLink.repClass_of_form
#print axioms Imscribing.Millennium.StarkClassNumberLink.repClass_surjective
#print axioms Imscribing.Millennium.StarkClassNumberLink.rho_class
#print axioms Imscribing.Millennium.StarkClassNumberLink.rho_iter_class
#print axioms Imscribing.Millennium.StarkClassNumberLink.rho_iter_mem
#print axioms Imscribing.Millennium.StarkClassNumberLink.same_cycle_class
#print axioms Imscribing.Millennium.StarkClassNumberLink.small_form_represented
#print axioms Imscribing.Millennium.StarkClassNumberLink.z2Basis_det

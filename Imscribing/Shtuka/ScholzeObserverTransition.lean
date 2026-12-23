import Mathlib

/-!
# Observer transition map: CLU fiber metric and PMNS observer cuts

Derived from `Imscribing/Primitives/CLU.lean` (CLU(b) = ln b as the
observer-relative information fiber metric dual to the observer-independent
crystal metric), `Imscribing/CLU744Bridge.lean`, `Imscribing/CLUZetaSICBridge.lean`,
`Imscribing/CLUClockGranularity.lean`, and the two PMNS cuts in
`UroboraeusFyzziksDecomp/UroboraeusPMNSMatrix.lean` and
`ig-docs/universal_constants_article/universal_constants_resolved_v4_2.md`.

The observer is integral to the cosmos. An observer's self-modeling base `b`
prices one order-of-magnitude crossing by `CLU(b) = ln b`. Changing observer
base rescales the fiber metric by `rho(O₁,O₂) = ln b₁ / ln b₂` and therefore
changes the discrete cut grade `⌊E / CLU(b)⌋` of a fixed observer-independent
energy `E`. The horn-torus PMNS cut and the Grammar `Σ = 1:1` loop cross-section
are two such observer cuts, related by exact rational bridges with zero solar
shift.
-/

namespace ObserverTransition

open Real

/-! ## 1. Observer bases and the CLU fiber metric -/

/-- A self-modeling observer is indexed by its resolution base `b > 0`, `b ≠ 1`. -/
structure ObserverBase where
  b : ℝ
  pos : 0 < b
  ne_one : b ≠ 1

/-- CLU(b) = ln b: observer-relative fiber metric on the ⊤ (Kinetics) axis. -/
noncomputable def CLU (O : ObserverBase) : ℝ := Real.log O.b

lemma log_ne_zero (O : ObserverBase) : Real.log O.b ≠ 0 := by
  intro h
  have hb : O.b = 1 := by
    have hexp := Real.exp_log O.pos
    rw [h, Real.exp_zero] at hexp
    exact hexp.symm
  exact O.ne_one hb

theorem CLU_pos (O : ObserverBase) (h : 1 < O.b) : 0 < CLU O := Real.log_pos h

/-- The natural-alignment observer `b = e` has `CLU = 1`. -/
noncomputable def naturalObserver : ObserverBase where
  b := Real.exp 1
  pos := Real.exp_pos 1
  ne_one := by
    intro h
    have hlog : Real.log (Real.exp 1) = 1 := Real.log_exp 1
    rw [h, Real.log_one] at hlog
    norm_num at hlog

theorem CLU_natural : CLU naturalObserver = 1 := by
  simp [CLU, naturalObserver, Real.log_exp]

/-- The decimal observer `b = 10`. -/
def decimalObserver : ObserverBase where
  b := 10
  pos := by norm_num
  ne_one := by norm_num

theorem CLU_decimal : CLU decimalObserver = Real.log 10 := rfl

/-- The binary observer `b = 2`. -/
def binaryObserver : ObserverBase where
  b := 2
  pos := by norm_num
  ne_one := by norm_num

theorem CLU_binary : CLU binaryObserver = Real.log 2 := rfl

/-! ## 2. The observer transition groupoid -/

/-- Transition coefficient `rho(O₁,O₂) = ln b₁ / ln b₂`, the CLU rescaling
    from observer `O₂` to observer `O₁`. -/
noncomputable def rho (O₁ O₂ : ObserverBase) : ℝ :=
  Real.log O₁.b / Real.log O₂.b

theorem rho_self (O : ObserverBase) : rho O O = 1 := by
  unfold rho
  field_simp [log_ne_zero O]

theorem rho_mul (O₁ O₂ O₃ : ObserverBase) :
    rho O₁ O₂ * rho O₂ O₃ = rho O₁ O₃ := by
  unfold rho
  field_simp [log_ne_zero O₁, log_ne_zero O₂, log_ne_zero O₃]

theorem rho_inv (O₁ O₂ : ObserverBase) : rho O₁ O₂ * rho O₂ O₁ = 1 := by
  rw [rho_mul, rho_self]

theorem rho_ne_zero (O₁ O₂ : ObserverBase) : rho O₁ O₂ ≠ 0 := by
  unfold rho
  exact div_ne_zero (log_ne_zero O₁) (log_ne_zero O₂)

/-- CLU is equivariant under observer transition (`fiber_metric_rescaling`). -/
theorem CLU_rescales (O₁ O₂ : ObserverBase) :
    CLU O₁ = rho O₁ O₂ * CLU O₂ := by
  unfold CLU rho
  field_simp [log_ne_zero O₂]

theorem rho_decimal_natural : rho decimalObserver naturalObserver = Real.log 10 := by
  unfold rho
  simp [naturalObserver, decimalObserver, Real.log_exp]

theorem rho_binary_decimal : rho binaryObserver decimalObserver =
    Real.log 2 / Real.log 10 := rfl

/-! ## 3. Cut grade: the observer-dependent discrete slice of the loop -/

/-- Discrete cut grade of a fixed observer-independent energy `E`, as read by
    an observer with base `b`: `kTier(b,E) = ⌊E / CLU(b)⌋`. -/
noncomputable def cutGrade (O : ObserverBase) (E : ℝ) : ℕ :=
  Int.toNat ⌊E / CLU O⌋

theorem cutGrade_of_nat_clu (O : ObserverBase) (hO : 1 < O.b) (n : ℕ) :
    cutGrade O ((n : ℝ) * CLU O) = n := by
  unfold cutGrade
  have hpos : 0 < CLU O := CLU_pos O hO
  have hdiv : (n : ℝ) * CLU O / CLU O = (n : ℝ) := by
    field_simp [ne_of_gt hpos]
  rw [hdiv]
  simp

private lemma floor_nat_div_eq (m n : ℕ) (hm : 0 < m) :
    Int.toNat ⌊(n : ℝ) / (m : ℝ)⌋ = n / m := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmR]
    exact_mod_cast Nat.div_mul_le_self n m
  have hlt : (n : ℝ) / (m : ℝ) < ((n / m : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hmR]
    have hdecomp : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have hmod : n % m < m := Nat.mod_lt n hm
    have hdecompR : (n : ℝ) = (m : ℝ) * ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) := by
      have hcast : ((m * (n / m) + n % m : ℕ) : ℝ) =
          (m : ℝ) * ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) := by
        push_cast
        ring
      rw [← hdecomp] at hcast
      exact hcast
    have hmodR : ((n % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hmod
    nlinarith
  have hfloor : ⌊(n : ℝ) / (m : ℝ)⌋ = (n / m : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hle, hlt⟩
  rw [hfloor]
  exact Int.toNat_natCast (n / m)

/-- Observer transition on cut grades: if `CLU(O₁) = m · CLU(O₂)` with
    `m ∈ ℕ₊`, then an energy of `n` fiber units for `O₂` is read by `O₁`
    at grade `n / m`. -/
theorem cutGrade_transition (O₁ O₂ : ObserverBase) (hO₁ : 1 < O₁.b) (hO₂ : 1 < O₂.b)
    (m n : ℕ) (hm : 0 < m) (hrho : rho O₁ O₂ = (m : ℝ)) :
    cutGrade O₁ ((n : ℝ) * CLU O₂) = n / m := by
  have hclu : CLU O₁ = (m : ℝ) * CLU O₂ := by
    rw [CLU_rescales O₁ O₂, hrho]
  unfold cutGrade
  rw [hclu]
  have hpos : 0 < CLU O₂ := CLU_pos O₂ hO₂
  have hdiv : (n : ℝ) * CLU O₂ / ((m : ℝ) * CLU O₂) = (n : ℝ) / (m : ℝ) := by
    field_simp [ne_of_gt hpos, by exact_mod_cast (ne_of_gt hm)]
  rw [hdiv]
  exact floor_nat_div_eq m n hm

/-- Finer observer resolution (larger base `b`) yields no more cut grades for
    the same nonnegative energy. -/
theorem cutGrade_antitone_base (O₁ O₂ : ObserverBase)
    (h₁ : 1 < O₁.b) (h₂ : 1 < O₂.b) (h : O₁.b ≤ O₂.b) (E : ℝ) (hE : 0 ≤ E) :
    cutGrade O₂ E ≤ cutGrade O₁ E := by
  have hlog : Real.log O₁.b ≤ Real.log O₂.b :=
    Real.log_le_log (by linarith) h
  have hp₁ : 0 < CLU O₁ := CLU_pos O₁ h₁
  have hp₂ : 0 < CLU O₂ := CLU_pos O₂ h₂
  have hlog_clu : CLU O₁ ≤ CLU O₂ := by simpa [CLU] using hlog
  have hinv : (1 : ℝ) / CLU O₂ ≤ 1 / CLU O₁ :=
    one_div_le_one_div_of_le hp₁ hlog_clu
  have hdiv : E / CLU O₂ ≤ E / CLU O₁ := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hE
  unfold cutGrade
  exact Int.toNat_le_toNat (Int.floor_mono hdiv)

/-- The CLU information price of an observer-relative bridge `δ`, rescaled by
    the observer transition coefficient. -/
noncomputable def bridgeCost (O : ObserverBase) (δ : ℚ) : ℝ :=
  |(δ : ℝ)| * CLU O

theorem bridgeCost_rescales (O₁ O₂ : ObserverBase) (δ : ℚ) :
    bridgeCost O₁ δ = rho O₁ O₂ * bridgeCost O₂ δ := by
  unfold bridgeCost
  rw [CLU_rescales O₁ O₂]
  ring

theorem bridgeCost_zero (O : ObserverBase) : bridgeCost O 0 = 0 := by
  simp [bridgeCost]

/-! ## 4. The two PMNS observer cuts and their exact transition -/

/-- A PMNS observer cut: three squared sines and the CP phase. `phase = I`
    corresponds to `cpPhase = π/2`. -/
structure PMNSCut where
  s12 : ℚ
  s23 : ℚ
  s13 : ℚ
  cpPhase : ℝ

/-- The additive bridge between two PMNS observer cuts. -/
structure PMNSBridge where
  d12 : ℚ
  d23 : ℚ
  d13 : ℚ
  dcp : ℝ

def bridgeAdd (u v : PMNSBridge) : PMNSBridge :=
  ⟨u.d12 + v.d12, u.d23 + v.d23, u.d13 + v.d13, u.dcp + v.dcp⟩

def bridgeNeg (u : PMNSBridge) : PMNSBridge :=
  ⟨-u.d12, -u.d23, -u.d13, -u.dcp⟩

def bridgeZero : PMNSBridge := ⟨0, 0, 0, 0⟩

theorem bridgeAdd_zero_left (u : PMNSBridge) : bridgeAdd bridgeZero u = u := by
  cases u <;> simp [bridgeAdd, bridgeZero]

theorem bridgeAdd_zero_right (u : PMNSBridge) : bridgeAdd u bridgeZero = u := by
  cases u <;> simp [bridgeAdd, bridgeZero]

theorem bridgeAdd_neg (u : PMNSBridge) : bridgeAdd u (bridgeNeg u) = bridgeZero := by
  cases u <;> simp [bridgeAdd, bridgeNeg, bridgeZero]

/-- The horn-torus observer cut (`UroboraeusPMNSMatrix.lean`):
    `horn_sinSq12 = 4/13`, `horn_sinSq23 = 128/221`, `horn_sinSq13 = 1/48`,
    `horn_phase = I` (CP phase π/2). -/
noncomputable def hornCut : PMNSCut := ⟨4 / 13, 128 / 221, 1 / 48, Real.pi / 2⟩

/-- The Grammar `Σ = 1:1` loop cross-section
    (`universal_constants_resolved_v4_2.md` §3.7):
    `4/13`, `6/11`, `3/136`, `π + arccos(√3 − 1)`. -/
noncomputable def grammarCut : PMNSCut :=
  ⟨4 / 13, 6 / 11, 3 / 136, Real.pi + Real.arccos (Real.sqrt 3 - 1)⟩

/-- Structural integers of the loop. -/
def d : ℕ := 12
def gear : ℕ := 4

/-- The observer transition map from cut `H` to cut `G`. -/
noncomputable def transition (H G : PMNSCut) : PMNSBridge :=
  ⟨G.s12 - H.s12, G.s23 - H.s23, G.s13 - H.s13, G.cpPhase - H.cpPhase⟩

theorem transition_symm (H G : PMNSCut) :
    bridgeAdd (transition H G) (transition G H) = bridgeZero := by
  cases H with
  | mk h12 h23 h13 hcp =>
  cases G with
  | mk g12 g23 g13 gcp =>
    simp [transition, bridgeAdd, bridgeZero]

/-- The solar invariant is shared by both cuts. -/
theorem solar_invariant : hornCut.s12 = grammarCut.s12 := rfl

theorem transition_solar_zero : (transition hornCut grammarCut).d12 = 0 := by
  norm_num [transition, hornCut, grammarCut]

/-- Atmospheric bridge `6/11 − 128/221 = −82/2431`. -/
theorem transition_atmospheric :
    (transition hornCut grammarCut).d23 = -(82 : ℚ) / 2431 := by
  norm_num [transition, hornCut, grammarCut]

/-- Reactor bridge `3/136 − 1/48 = 1/816`. -/
theorem transition_reactor :
    (transition hornCut grammarCut).d13 = (1 : ℚ) / 816 := by
  norm_num [transition, hornCut, grammarCut]

/-- Exact structural factorization of the atmospheric denominator:
    `2431 = (d−1)(d+1)(d+5)`. -/
theorem atmospheric_denominator : (2431 : ℕ) = (d - 1) * (d + 1) * (d + 5) := by
  unfold d
  norm_num

/-- Exact structural factorization of the reactor denominator:
    `816 = gear · d · (d+5)`. -/
theorem reactor_denominator : (816 : ℕ) = gear * d * (d + 5) := by
  unfold gear d
  norm_num

/-- Exact structural factorization of the solar denominator:
    `13 = d + 1`. -/
theorem solar_denominator : (13 : ℕ) = d + 1 := by
  unfold d
  norm_num

/-- The horn atmospheric entry is `(d² − gear²)/((d+1)(d+5))`. -/
theorem horn_atmospheric_structural :
    hornCut.s23 = ((d : ℚ) ^ 2 - (gear : ℚ) ^ 2) /
      (((d : ℚ) + 1) * ((d : ℚ) + 5)) := by
  unfold d gear
  norm_num [hornCut]

/-- The Grammar atmospheric entry is `(gear + 2)/(d − 1)`. -/
theorem grammar_atmospheric_structural :
    grammarCut.s23 = ((gear : ℚ) + 2) / ((d : ℚ) - 1) := by
  unfold d gear
  norm_num [grammarCut]

/-- The horn reactor entry is `1/(gear · d)`. -/
theorem horn_reactor_structural :
    hornCut.s13 = 1 / ((gear : ℚ) * (d : ℚ)) := by
  unfold d gear
  norm_num [hornCut]

/-- The Grammar reactor entry is `3/(d² − 2·gear)`. -/
theorem grammar_reactor_structural :
    grammarCut.s13 = 3 / ((d : ℚ) ^ 2 - 2 * (gear : ℚ)) := by
  unfold d gear
  norm_num [grammarCut]

/-- CP phase bridge from maximal `π/2` to `π + arccos(√3 − 1)`. -/
theorem transition_cp :
    (transition hornCut grammarCut).dcp =
      Real.pi / 2 + Real.arccos (Real.sqrt 3 - 1) := by
  unfold transition grammarCut hornCut
  ring

/-- Information price of the observer transition in an arbitrary observer base. -/
noncomputable def transitionCost (O : ObserverBase) : ℝ :=
  bridgeCost O (transition hornCut grammarCut).d23 +
    bridgeCost O (transition hornCut grammarCut).d13

theorem transitionCost_rescales (O₁ O₂ : ObserverBase) :
    transitionCost O₁ = rho O₁ O₂ * transitionCost O₂ := by
  unfold transitionCost
  rw [bridgeCost_rescales O₁ O₂, bridgeCost_rescales O₁ O₂]
  ring

theorem transitionCost_nonneg (O : ObserverBase) (hO : 1 < O.b) :
    0 ≤ transitionCost O := by
  unfold transitionCost bridgeCost
  have hpos : 0 ≤ CLU O := le_of_lt (CLU_pos O hO)
  positivity

/-- The Belnap both-state holding the two observer cuts: the transition map
    is invertible (`transition_symm`), so neither cut is discarded. -/
theorem observer_cuts_both_state :
    hornCut.s12 = grammarCut.s12 ∧
      bridgeAdd (transition hornCut grammarCut) (transition grammarCut hornCut) =
        bridgeZero :=
  ⟨solar_invariant, transition_symm hornCut grammarCut⟩

/-! ## 5. Structural observer bases `b = e^m` and cut-grade realization -/

/-- For a positive structural winding count `m`, the exponential observer has
    base `b = e^m`, so its CLU fiber unit is exactly `m` nats. -/
noncomputable def exponentObserver (m : ℕ) (hm : 0 < m) : ObserverBase where
  b := Real.exp (m : ℝ)
  pos := Real.exp_pos _
  ne_one := by
    intro h
    have hlog : Real.log (Real.exp (m : ℝ)) = (m : ℝ) := Real.log_exp _
    rw [h, Real.log_one] at hlog
    exact (by exact_mod_cast (ne_of_gt hm) : (m : ℝ) ≠ 0) hlog.symm

theorem CLU_exponent (m : ℕ) (hm : 0 < m) :
    CLU (exponentObserver m hm) = (m : ℝ) := by
  simp [CLU, exponentObserver, Real.log_exp]

theorem rho_exponent_natural (m : ℕ) (hm : 0 < m) :
    rho (exponentObserver m hm) naturalObserver = (m : ℝ) := by
  unfold rho
  simp [exponentObserver, naturalObserver, Real.log_exp]

/-- With the Grammar observer at natural alignment (`CLU = 1`), an energy of
    `n` nats is read by the structural observer `e^m` at grade `n / m`. -/
theorem cutGrade_exponent_of_nat_energy (m n : ℕ) (hm : 0 < m) :
    cutGrade (exponentObserver m hm) (n : ℝ) = n / m := by
  have hclu : CLU (exponentObserver m hm) = (m : ℝ) := CLU_exponent m hm
  unfold cutGrade
  rw [hclu]
  exact floor_nat_div_eq m n hm

/-- The natural-alignment observer reads `n` nats at grade `n`. -/
theorem cutGrade_natural_of_nat_energy (n : ℕ) :
    cutGrade naturalObserver (n : ℝ) = n := by
  have hclu : CLU naturalObserver = 1 := CLU_natural
  unfold cutGrade
  rw [hclu]
  simp

/-- The price of a rational PMNS bridge in the structural observer `e^m`
    is `m · |δ|` nats. -/
theorem bridgeCost_exponent (m : ℕ) (hm : 0 < m) (δ : ℚ) :
    bridgeCost (exponentObserver m hm) δ = (m : ℝ) * |(δ : ℝ)| := by
  simp [bridgeCost, CLU_exponent]
  ring

/-- The geometric PMNS transition is observer-independent; its fiber price is
    covariant under the observer transition. -/
theorem transition_geometric_invariant (H G : PMNSCut) (O₁ O₂ : ObserverBase) :
    transition H G = transition H G ∧
      bridgeCost O₁ (transition H G).d23 =
        rho O₁ O₂ * bridgeCost O₂ (transition H G).d23 :=
  ⟨rfl, bridgeCost_rescales O₁ O₂ (transition H G).d23⟩

/-- Structural winding counts that index the observer family. -/
def sicStations : ℕ := 12
def cosmologicalWindings : ℕ := 44
def corsDenominator : ℕ := 744
def dualPairCount : ℕ := 6
def cliffordOrbits : ℕ := 31

theorem cosmologicalWindings_eq_gear_mul_d_sub_one :
    cosmologicalWindings = gear * (d - 1) := by
  unfold cosmologicalWindings gear d
  norm_num

theorem corsDenominator_eq_six_mul_126_sub_d :
    corsDenominator = dualPairCount * 126 - d := by
  unfold corsDenominator dualPairCount d
  norm_num

theorem corsDenominator_eq_cliffordOrbits_mul_24 :
    corsDenominator = cliffordOrbits * 24 := by
  unfold corsDenominator cliffordOrbits
  norm_num

/-- The SIC-station observer `e^12` has CLU = 12 and grades `n` nats as `n/12`. -/
theorem sic_station_observer (n : ℕ) :
    CLU (exponentObserver sicStations (by unfold sicStations; norm_num)) = 12 ∧
      cutGrade (exponentObserver sicStations (by unfold sicStations; norm_num)) (n : ℝ) =
        n / sicStations := by
  refine ⟨?_, ?_⟩
  · simpa [sicStations] using CLU_exponent sicStations (by unfold sicStations; norm_num)
  · simpa [sicStations] using
      cutGrade_exponent_of_nat_energy sicStations n (by unfold sicStations; norm_num)

/-- The cosmological-winding observer `e^44` has CLU = 44 and grades `n` nats
    as `n/44`, matching the `44 = gear·(d−1)` windings of `exp(−88π)`. -/
theorem cosmological_observer (n : ℕ) :
    CLU (exponentObserver cosmologicalWindings (by unfold cosmologicalWindings; norm_num)) = 44 ∧
      cutGrade (exponentObserver cosmologicalWindings (by unfold cosmologicalWindings; norm_num))
        (n : ℝ) = n / cosmologicalWindings := by
  refine ⟨?_, ?_⟩
  · simpa [cosmologicalWindings] using
      CLU_exponent cosmologicalWindings (by unfold cosmologicalWindings; norm_num)
  · simpa [cosmologicalWindings] using
      cutGrade_exponent_of_nat_energy cosmologicalWindings n
        (by unfold cosmologicalWindings; norm_num)

/-- The `Ω_corr` observer `e^744` prices the atmospheric PMNS bridge at
    `744 · 82/2431` nats and the reactor bridge at `744/816 = 31/34` nats. -/
theorem cors_observer_bridge_costs :
    bridgeCost (exponentObserver corsDenominator (by unfold corsDenominator; norm_num))
      (transition hornCut grammarCut).d23 = 744 * (82 / 2431 : ℝ) ∧
    bridgeCost (exponentObserver corsDenominator (by unfold corsDenominator; norm_num))
      (transition hornCut grammarCut).d13 = (31 / 34 : ℝ) := by
  constructor
  · rw [bridgeCost_exponent, transition_atmospheric]
    norm_num [corsDenominator]
  · rw [bridgeCost_exponent, transition_reactor]
    norm_num [corsDenominator]

#print axioms CLU_rescales
#print axioms cutGrade_transition
#print axioms bridgeCost_rescales
#print axioms transition_atmospheric
#print axioms transition_reactor
#print axioms transition_symm
#print axioms observer_cuts_both_state
#print axioms CLU_exponent
#print axioms cutGrade_exponent_of_nat_energy
#print axioms bridgeCost_exponent
#print axioms cors_observer_bridge_costs

end ObserverTransition

module
/-
Palomar Solution: Stark-unit generation of the ray class field, proved from the
substantive formalization in Imscribing.Shtuka.GlobalRayClassGeneration.
-/
public import Mathlib
import Imscribing.Shtuka.GlobalRayClassGeneration
public import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkReducedIdealSameCycle
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Palomar.Hilbert12

open scoped BigOperators
open Polynomial

universe u v

/-- Stark reciprocity data for a finite abelian ray class group `C` and a finite
    abelian Galois extension `H/K`: Artin isomorphism, Stark-unit action, logarithmic
    Fourier formula, and mixed-sign derivative nonvanishing. -/
structure StarkRayData (K : Type u) (C : Type v) (H : Type u)
    [Field K] [Field H] [Algebra K H] [CommGroup C] [Fintype C] where
  artin : C ≃* (H ≃ₐ[K] H)
  unit : C → Hˣ
  action : ∀ a b : C, artin a (unit b : H) = (unit (a * b) : H)
  logValue : H → ℂ
  signClass : C
  signClass_sq : signClass * signClass = 1
  signClass_ne_one : signClass ≠ 1
  lprime : MulChar C ℂ → ℂ
  fourierFormula : ∀ χ : MulChar C ℂ,
    (∑ c : C, χ c * logValue (unit c : H)) = (1 - χ signClass) * lprime χ
  lprimeNonzero : ∀ χ : MulChar C ℂ, χ signClass = -1 → lprime χ ≠ 0

/-- **Stark units generate the ray class field.** The field generated over `K` by the
    Stark conjugates is all of `H`. The proof computes the fixing subgroup and applies
    the finite Galois correspondence; it is not assumed. -/
def StarkGeneration (K : Type u) (C : Type v) (H : Type u)
    [Field K] [Field H] [Algebra K H] [CommGroup C] [Fintype C] : Prop :=
  ∀ (D : StarkRayData K C H),
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent Cˣ)] →
    IntermediateField.adjoin K (Set.range fun c => (D.unit c : H)) = ⊤

/-- The fundamental discriminant of F = Q(sqrt 4190205). -/
def D : ℕ := 4190205

/-- The integer part of sqrt D; `Nat.sqrt D = 2046`. -/
def s : ℕ := 2046



set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000

/-- The certificate list of reduced forms: the 398 primitive reduced forms
    (a, b, c) with 0 < a, 0 < b, b odd, b <= s, c < 0, s - b < 2a < s + b and
    b^2 = D mod 4a, listed in ascending a and then ascending b. Every property
    of this list used downstream is decided by `cert_master` and the Link and
    SameCycle kernel certificates. -/
def rf0 : List (ℕ × ℕ × ℤ) :=
  [(1, 2045, -2045), (3, 2043, -1363), (5, 2045, -409), (15, 2025, -1493), (29, 2017, -1051), (29, 2043, -141), (31, 1995, -1695), (31, 2035, -395), (41, 1981, -1621), (41, 2037, -249), (47, 1999, -1033), (47, 2043, -87), (53, 2009, -727), (53, 2019, -537), (59, 2001, -789), (59, 2011, -619), (67, 2005, -635), (67, 2015, -485), (79, 1915, -1655), (79, 2035, -155)]

def rf1 : List (ℕ × ℕ × ℤ) :=
  [(83, 1947, -1203), (83, 2037, -123), (87, 1959, -1013), (87, 2043, -47), (89, 1937, -1231), (89, 1979, -769), (93, 1911, -1447), (93, 1995, -565), (97, 1865, -1835), (97, 2015, -335), (107, 1889, -1453), (107, 1963, -787), (109, 1891, -1409), (109, 2033, -131), (113, 1847, -1723), (113, 1995, -465), (123, 1899, -1187), (123, 2037, -83), (127, 1805, -1835), (127, 2005, -335)]

def rf2 : List (ℕ × ℕ × ℤ) :=
  [(131, 1897, -1129), (131, 2033, -109), (137, 1815, -1635), (137, 2021, -193), (141, 1905, -995), (141, 2043, -29), (145, 1785, -1731), (145, 1985, -431), (155, 1995, -339), (155, 2035, -79), (159, 1797, -1511), (159, 2019, -179), (167, 1811, -1363), (167, 1863, -1077), (177, 1893, -857), (177, 2001, -263), (179, 1919, -709), (179, 2019, -159), (181, 1741, -1601), (181, 1879, -911)]

def rf3 : List (ℕ × ℕ × ℤ) :=
  [(193, 1839, -1047), (193, 2021, -137), (197, 1715, -1585), (197, 1831, -1063), (199, 1677, -1731), (199, 1905, -705), (201, 1737, -1459), (201, 1881, -811), (205, 1735, -1439), (205, 1955, -449), (227, 1689, -1473), (227, 1943, -457), (229, 1713, -1371), (229, 1951, -419), (235, 1855, -797), (235, 1905, -597), (237, 1599, -1723), (237, 1719, -1303), (249, 1947, -401), (249, 2037, -41)]

def rf4 : List (ℕ × ℕ × ℤ) :=
  [(263, 1681, -1297), (263, 2001, -177), (265, 1585, -1583), (265, 1595, -1553), (267, 1581, -1583), (267, 1623, -1457), (291, 1671, -1201), (291, 1821, -751), (295, 1765, -911), (295, 1775, -881), (307, 1511, -1553), (307, 1559, -1433), (317, 1455, -1635), (317, 1715, -985), (321, 1461, -1601), (321, 1749, -881), (327, 1455, -1585), (327, 1815, -685), (331, 1395, -1695), (331, 1915, -395)]

def rf5 : List (ℕ × ℕ × ℤ) :=
  [(335, 2005, -127), (335, 2015, -97), (339, 1395, -1655), (339, 1995, -155), (349, 1651, -1049), (349, 1839, -579), (359, 1727, -841), (359, 1863, -501), (367, 1805, -635), (367, 1865, -485), (381, 1497, -1279), (381, 1551, -1171), (383, 1475, -1315), (383, 1589, -1087), (393, 1509, -1217), (393, 1635, -965), (395, 1915, -331), (395, 2035, -31), (401, 1261, -1621), (401, 1947, -249)]

def rf6 : List (ℕ × ℕ × ℤ) :=
  [(409, 2045, -5), (411, 1473, -1229), (411, 1815, -545), (415, 1615, -953), (415, 1705, -773), (419, 1401, -1329), (419, 1951, -229), (431, 1463, -1189), (431, 1985, -145), (433, 1291, -1457), (433, 1307, -1433), (435, 1695, -757), (435, 1785, -577), (443, 1257, -1473), (443, 1401, -1257), (445, 1225, -1511), (445, 1445, -1181), (449, 1637, -841), (449, 1955, -205), (457, 1713, -687)]

def rf7 : List (ℕ × ℕ × ℤ) :=
  [(457, 1943, -227), (463, 1351, -1277), (463, 1427, -1163), (465, 1725, -653), (465, 1995, -113), (479, 1181, -1459), (479, 1693, -691), (485, 1865, -367), (485, 2015, -67), (491, 1257, -1329), (491, 1689, -681), (501, 1143, -1439), (501, 1863, -359), (521, 1423, -1039), (521, 1703, -619), (535, 1535, -857), (535, 1675, -647), (537, 1203, -1277), (537, 2019, -53), (543, 1017, -1453)]

def rf8 : List (ℕ × ℕ × ℤ) :=
  [(543, 1155, -1315), (545, 1455, -951), (545, 1815, -411), (547, 961, -1493), (547, 1227, -1227), (557, 983, -1447), (557, 1245, -1185), (565, 1395, -993), (565, 1995, -93), (571, 1029, -1371), (571, 1255, -1145), (577, 1677, -597), (577, 1785, -435), (579, 1635, -655), (579, 1839, -349), (587, 1113, -1257), (587, 1235, -1135), (591, 927, -1409), (591, 1437, -899), (597, 1677, -577)]

def rf9 : List (ℕ × ℕ × ℤ) :=
  [(597, 1905, -235), (599, 1061, -1279), (599, 1335, -1005), (615, 915, -1363), (615, 1545, -733), (617, 1125, -1185), (617, 1343, -967), (619, 1703, -521), (619, 2011, -59), (635, 1805, -367), (635, 2005, -67), (647, 913, -1297), (647, 1675, -535), (653, 887, -1303), (653, 1725, -465), (655, 985, -1229), (655, 1635, -579), (661, 1131, -1101), (661, 1513, -719), (681, 1035, -1145)]

def rf10 : List (ℕ × ℕ × ℤ) :=
  [(681, 1689, -491), (683, 683, -1363), (685, 925, -1217), (685, 1815, -327), (687, 1035, -1135), (687, 1713, -457), (691, 1071, -1101), (691, 1693, -479), (705, 915, -1189), (705, 1905, -199), (709, 917, -1181), (709, 1919, -179), (719, 1363, -811), (719, 1513, -661), (727, 899, -1163), (727, 2009, -53), (733, 1387, -773), (733, 1545, -615), (751, 1183, -929), (751, 1821, -291)]

def rf11 : List (ℕ × ℕ × ℤ) :=
  [(757, 1333, -797), (757, 1695, -435), (761, 731, -1201), (761, 791, -1171), (769, 1097, -971), (769, 1979, -89), (773, 1387, -733), (773, 1705, -415), (787, 1185, -885), (787, 1963, -107), (789, 1155, -905), (789, 2001, -59), (795, 525, -1231), (795, 1065, -961), (797, 1333, -757), (797, 1855, -235), (811, 1363, -719), (811, 1881, -201), (827, 459, -1203), (827, 1195, -835)]

def rf12 : List (ℕ × ℕ × ℤ) :=
  [(835, 475, -1187), (835, 1195, -827), (841, 1637, -449), (841, 1727, -359), (857, 1535, -535), (857, 1893, -177), (881, 1749, -321), (881, 1775, -295), (885, 585, -1087), (885, 1185, -787), (895, 845, -971), (895, 945, -921), (899, 361, -1129), (899, 857, -961), (899, 941, -919), (899, 1437, -591), (905, 655, -1039), (905, 1155, -789), (911, 1765, -295), (911, 1879, -181)]

def rf13 : List (ℕ × ℕ × ℤ) :=
  [(919, 897, -921), (919, 941, -899), (921, 897, -919), (921, 945, -895), (929, 675, -1005), (929, 1183, -751), (951, 447, -1049), (951, 1455, -545), (953, 291, -1077), (953, 1615, -415), (961, 857, -899), (961, 1065, -795), (965, 295, -1063), (965, 1635, -393), (967, 591, -993), (967, 1343, -617), (971, 845, -895), (971, 1097, -769), (985, 255, -1047), (985, 1715, -317)]

def rf14 : List (ℕ × ℕ × ℤ) :=
  [(993, 591, -967), (993, 1395, -565), (995, 85, -1051), (995, 1905, -141), (1005, 675, -929), (1005, 1335, -599), (1013, 67, -1033), (1013, 1959, -87), (1033, 67, -1013), (1033, 1999, -47), (1039, 655, -905), (1039, 1423, -521), (1047, 255, -985), (1047, 1839, -193), (1049, 447, -951), (1049, 1651, -349), (1051, 85, -995), (1051, 2017, -29), (1063, 295, -965), (1063, 1831, -197)]

def rf15 : List (ℕ × ℕ × ℤ) :=
  [(1077, 291, -953), (1077, 1863, -167), (1087, 585, -885), (1087, 1589, -383), (1101, 1071, -691), (1101, 1131, -661), (1129, 361, -899), (1129, 1897, -131), (1135, 1035, -687), (1135, 1235, -587), (1145, 1035, -681), (1145, 1255, -571), (1163, 899, -727), (1163, 1427, -463), (1171, 791, -761), (1171, 1551, -381), (1181, 917, -709), (1181, 1445, -445), (1185, 1125, -617), (1185, 1245, -557)]

def rf16 : List (ℕ × ℕ × ℤ) :=
  [(1187, 475, -835), (1187, 1899, -123), (1189, 915, -705), (1189, 1463, -431), (1201, 731, -761), (1201, 1671, -291), (1203, 459, -827), (1203, 1947, -83), (1217, 925, -685), (1217, 1509, -393), (1227, 1227, -547), (1229, 985, -655), (1229, 1473, -411), (1231, 525, -795), (1231, 1937, -89), (1257, 1113, -587), (1257, 1401, -443), (1277, 1203, -537), (1277, 1351, -463), (1279, 1061, -599)]

def rf17 : List (ℕ × ℕ × ℤ) :=
  [(1279, 1497, -381), (1297, 913, -647), (1297, 1681, -263), (1303, 887, -653), (1303, 1719, -237), (1315, 1155, -543), (1315, 1475, -383), (1329, 1257, -491), (1329, 1401, -419), (1363, 683, -683), (1363, 915, -615), (1363, 1811, -167), (1363, 2043, -3), (1371, 1029, -571), (1371, 1713, -229), (1409, 927, -591), (1409, 1891, -109), (1433, 1307, -433), (1433, 1559, -307), (1439, 1143, -501)]

def rf18 : List (ℕ × ℕ × ℤ) :=
  [(1439, 1735, -205), (1447, 983, -557), (1447, 1911, -93), (1453, 1017, -543), (1453, 1889, -107), (1457, 1291, -433), (1457, 1623, -267), (1459, 1181, -479), (1459, 1737, -201), (1473, 1257, -443), (1473, 1689, -227), (1493, 961, -547), (1493, 2025, -15), (1511, 1225, -445), (1511, 1797, -159), (1553, 1511, -307), (1553, 1595, -265), (1583, 1581, -267), (1583, 1585, -265), (1585, 1455, -327)]

def rf19 : List (ℕ × ℕ × ℤ) :=
  [(1585, 1715, -197), (1601, 1461, -321), (1601, 1741, -181), (1621, 1261, -401), (1621, 1981, -41), (1635, 1455, -317), (1635, 1815, -137), (1655, 1395, -339), (1655, 1915, -79), (1695, 1395, -331), (1695, 1995, -31), (1723, 1599, -237), (1723, 1847, -113), (1731, 1677, -199), (1731, 1785, -145), (1835, 1805, -127), (1835, 1865, -97), (2045, 2045, -1)]
def reducedForms : List (ℕ × ℕ × ℤ) :=
  rf0 ++ rf1 ++ rf2 ++ rf3 ++ rf4 ++ rf5 ++ rf6 ++ rf7 ++ rf8 ++ rf9 ++ rf10 ++ rf11 ++ rf12 ++ rf13 ++ rf14 ++ rf15 ++ rf16 ++ rf17 ++ rf18 ++ rf19

def key (f : ℕ × ℕ × ℤ) : ℕ := f.1 * 100000000 + f.2.1 * 10000 + f.2.2.natAbs

/-- The Gauss right-neighbour of a reduced indefinite form. -/
def rho (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let m := f.2.2.natAbs
  let den : ℤ := (2 * m : ℕ)
  let r : ℤ := (-(f.2.1 : ℤ)) % den
  let lo : ℤ := (s : ℤ) - 2 * m + 1
  let k : ℤ := (lo - r + den - 1) / den
  let bp : ℤ := r + den * k
  let num : ℤ := bp ^ 2 - (D : ℤ)
  (m, bp.natAbs, num / (4 * m : ℕ))

/-- The canonical (smallest-key) representative of the reduction cycle of f.
    The fuel recursion is structural so the kernel evaluator can reduce it
    (well-founded `n - 1` recursion is opaque to kernel `rfl`). -/
def cycleMin (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let rec go (g : ℕ × ℕ × ℤ) (n : ℕ) (best : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
    match n with
    | 0 => best
    | n + 1 =>
      let g' := rho g
      if g' = f then best
      else go g' n (if key g' < key best then g' else best)
  go f s f

/-- Structural deduplication: a `foldr` with a membership guard. Used in place
    of `List.eraseDups` in kernel-evaluated positions, since the well-founded
    recursion of `eraseDups` overflows the kernel evaluator's C stack. -/
def dedupN (l : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  l.foldr (fun a acc => if decide (a ∈ acc) then acc else a :: acc) []

theorem stark_units_generate_ray_class_field
    (K : Type u) (C : Type v) (H : Type u)
    [Field K] [Field H] [Algebra K ℂ] [Algebra K H]
    [CommGroup C] [Fintype C] [NumberField K] [FiniteDimensional K H] [IsGalois K H] :
    StarkGeneration K C H := by
  intro D instRoots
  let D' : Imscribing.Millennium.StarkRayClassGeneration.StarkRayOrbit
      (C := C) (K := K) (H := H) :=
    { artin := D.artin
      unit := D.unit
      action := D.action
      logValue := D.logValue
      signClass := D.signClass
      signClass_sq := D.signClass_sq
      signClass_ne_one := D.signClass_ne_one
      lprime := D.lprime
      fourier_formula := D.fourierFormula
      lprime_nonzero := D.lprimeNonzero }
  exact Imscribing.Millennium.StarkRayClassGeneration.StarkRayOrbit.rayClassField_eq_adjoin_stark_units D'

/-- The 398 reduced forms fall into exactly 64 reduction cycles. -/
theorem cycle_count_2048 : (dedupN (reducedForms.map cycleMin)).length = 64 := rfl

/-- The class number of `F = ℚ(√4190205)` is 64. -/
abbrev F : Type := AdjoinRoot ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ)

lemma not_sq_rat : ∀ b : ℚ, b ^ 2 ≠ (4190205 : ℚ) := by
  intro b hb
  have hb2 : b * b = (4190205 : ℚ) := by simpa [pow_two] using hb
  have hRat : Rat.sqrt (4190205 : ℚ) * Rat.sqrt (4190205 : ℚ) = (4190205 : ℚ) :=
    (Rat.exists_mul_self (4190205 : ℚ)).1 ⟨b, hb2⟩
  have hcast : (4190205 : ℚ) = ((4190205 : ℤ) : ℚ) := by norm_num
  rw [hcast, Rat.sqrt_intCast] at hRat
  have hsqrt_sq : Int.sqrt 4190205 * Int.sqrt 4190205 ≠ (4190205 : ℤ) := by
    intro h
    have hnot : ¬ IsSquare (4190205 : ℤ) := by norm_num [IsSquare]
    rcases (Int.exists_mul_self (4190205 : ℤ)).2 h with ⟨n, hn⟩
    exact hnot ⟨n, hn.symm⟩
  apply hsqrt_sq
  exact_mod_cast hRat

instance : Fact (Irreducible ((X ^ 2 - C (4190205 : ℚ)) : Polynomial ℚ)) :=
  ⟨X_pow_sub_C_irreducible_of_prime (by norm_num : Nat.Prime 2) not_sq_rat⟩

theorem class_number_2048 : NumberField.classNumber F = 64 :=
  Imscribing.Millennium.StarkReducedIdealSameCycle.classNumber_eq_64_unconditional

end Palomar.Hilbert12

end

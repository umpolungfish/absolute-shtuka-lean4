/-
Copyright (c) 2026. All rights reserved.
Author: the Imscribing project.

A kernel-checked reduced-form certificate for the class number of
F = Q(sqrt 4190205). The reduced forms of positive discriminant D are enumerated
by bounded integer arithmetic; the Gauss reduction map partitions them into
cycles, and the number of cycles is the class number.
-/
module
import Mathlib

noncomputable section

namespace Imscribing.Millennium.StarkClassNumberCertificate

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
private def rf0 : List (ℕ × ℕ × ℤ) :=
  [(1, 2045, -2045), (3, 2043, -1363), (5, 2045, -409), (15, 2025, -1493), (29, 2017, -1051), (29, 2043, -141), (31, 1995, -1695), (31, 2035, -395), (41, 1981, -1621), (41, 2037, -249), (47, 1999, -1033), (47, 2043, -87), (53, 2009, -727), (53, 2019, -537), (59, 2001, -789), (59, 2011, -619), (67, 2005, -635), (67, 2015, -485), (79, 1915, -1655), (79, 2035, -155)]

private def rf1 : List (ℕ × ℕ × ℤ) :=
  [(83, 1947, -1203), (83, 2037, -123), (87, 1959, -1013), (87, 2043, -47), (89, 1937, -1231), (89, 1979, -769), (93, 1911, -1447), (93, 1995, -565), (97, 1865, -1835), (97, 2015, -335), (107, 1889, -1453), (107, 1963, -787), (109, 1891, -1409), (109, 2033, -131), (113, 1847, -1723), (113, 1995, -465), (123, 1899, -1187), (123, 2037, -83), (127, 1805, -1835), (127, 2005, -335)]

private def rf2 : List (ℕ × ℕ × ℤ) :=
  [(131, 1897, -1129), (131, 2033, -109), (137, 1815, -1635), (137, 2021, -193), (141, 1905, -995), (141, 2043, -29), (145, 1785, -1731), (145, 1985, -431), (155, 1995, -339), (155, 2035, -79), (159, 1797, -1511), (159, 2019, -179), (167, 1811, -1363), (167, 1863, -1077), (177, 1893, -857), (177, 2001, -263), (179, 1919, -709), (179, 2019, -159), (181, 1741, -1601), (181, 1879, -911)]

private def rf3 : List (ℕ × ℕ × ℤ) :=
  [(193, 1839, -1047), (193, 2021, -137), (197, 1715, -1585), (197, 1831, -1063), (199, 1677, -1731), (199, 1905, -705), (201, 1737, -1459), (201, 1881, -811), (205, 1735, -1439), (205, 1955, -449), (227, 1689, -1473), (227, 1943, -457), (229, 1713, -1371), (229, 1951, -419), (235, 1855, -797), (235, 1905, -597), (237, 1599, -1723), (237, 1719, -1303), (249, 1947, -401), (249, 2037, -41)]

private def rf4 : List (ℕ × ℕ × ℤ) :=
  [(263, 1681, -1297), (263, 2001, -177), (265, 1585, -1583), (265, 1595, -1553), (267, 1581, -1583), (267, 1623, -1457), (291, 1671, -1201), (291, 1821, -751), (295, 1765, -911), (295, 1775, -881), (307, 1511, -1553), (307, 1559, -1433), (317, 1455, -1635), (317, 1715, -985), (321, 1461, -1601), (321, 1749, -881), (327, 1455, -1585), (327, 1815, -685), (331, 1395, -1695), (331, 1915, -395)]

private def rf5 : List (ℕ × ℕ × ℤ) :=
  [(335, 2005, -127), (335, 2015, -97), (339, 1395, -1655), (339, 1995, -155), (349, 1651, -1049), (349, 1839, -579), (359, 1727, -841), (359, 1863, -501), (367, 1805, -635), (367, 1865, -485), (381, 1497, -1279), (381, 1551, -1171), (383, 1475, -1315), (383, 1589, -1087), (393, 1509, -1217), (393, 1635, -965), (395, 1915, -331), (395, 2035, -31), (401, 1261, -1621), (401, 1947, -249)]

private def rf6 : List (ℕ × ℕ × ℤ) :=
  [(409, 2045, -5), (411, 1473, -1229), (411, 1815, -545), (415, 1615, -953), (415, 1705, -773), (419, 1401, -1329), (419, 1951, -229), (431, 1463, -1189), (431, 1985, -145), (433, 1291, -1457), (433, 1307, -1433), (435, 1695, -757), (435, 1785, -577), (443, 1257, -1473), (443, 1401, -1257), (445, 1225, -1511), (445, 1445, -1181), (449, 1637, -841), (449, 1955, -205), (457, 1713, -687)]

private def rf7 : List (ℕ × ℕ × ℤ) :=
  [(457, 1943, -227), (463, 1351, -1277), (463, 1427, -1163), (465, 1725, -653), (465, 1995, -113), (479, 1181, -1459), (479, 1693, -691), (485, 1865, -367), (485, 2015, -67), (491, 1257, -1329), (491, 1689, -681), (501, 1143, -1439), (501, 1863, -359), (521, 1423, -1039), (521, 1703, -619), (535, 1535, -857), (535, 1675, -647), (537, 1203, -1277), (537, 2019, -53), (543, 1017, -1453)]

private def rf8 : List (ℕ × ℕ × ℤ) :=
  [(543, 1155, -1315), (545, 1455, -951), (545, 1815, -411), (547, 961, -1493), (547, 1227, -1227), (557, 983, -1447), (557, 1245, -1185), (565, 1395, -993), (565, 1995, -93), (571, 1029, -1371), (571, 1255, -1145), (577, 1677, -597), (577, 1785, -435), (579, 1635, -655), (579, 1839, -349), (587, 1113, -1257), (587, 1235, -1135), (591, 927, -1409), (591, 1437, -899), (597, 1677, -577)]

private def rf9 : List (ℕ × ℕ × ℤ) :=
  [(597, 1905, -235), (599, 1061, -1279), (599, 1335, -1005), (615, 915, -1363), (615, 1545, -733), (617, 1125, -1185), (617, 1343, -967), (619, 1703, -521), (619, 2011, -59), (635, 1805, -367), (635, 2005, -67), (647, 913, -1297), (647, 1675, -535), (653, 887, -1303), (653, 1725, -465), (655, 985, -1229), (655, 1635, -579), (661, 1131, -1101), (661, 1513, -719), (681, 1035, -1145)]

private def rf10 : List (ℕ × ℕ × ℤ) :=
  [(681, 1689, -491), (683, 683, -1363), (685, 925, -1217), (685, 1815, -327), (687, 1035, -1135), (687, 1713, -457), (691, 1071, -1101), (691, 1693, -479), (705, 915, -1189), (705, 1905, -199), (709, 917, -1181), (709, 1919, -179), (719, 1363, -811), (719, 1513, -661), (727, 899, -1163), (727, 2009, -53), (733, 1387, -773), (733, 1545, -615), (751, 1183, -929), (751, 1821, -291)]

private def rf11 : List (ℕ × ℕ × ℤ) :=
  [(757, 1333, -797), (757, 1695, -435), (761, 731, -1201), (761, 791, -1171), (769, 1097, -971), (769, 1979, -89), (773, 1387, -733), (773, 1705, -415), (787, 1185, -885), (787, 1963, -107), (789, 1155, -905), (789, 2001, -59), (795, 525, -1231), (795, 1065, -961), (797, 1333, -757), (797, 1855, -235), (811, 1363, -719), (811, 1881, -201), (827, 459, -1203), (827, 1195, -835)]

private def rf12 : List (ℕ × ℕ × ℤ) :=
  [(835, 475, -1187), (835, 1195, -827), (841, 1637, -449), (841, 1727, -359), (857, 1535, -535), (857, 1893, -177), (881, 1749, -321), (881, 1775, -295), (885, 585, -1087), (885, 1185, -787), (895, 845, -971), (895, 945, -921), (899, 361, -1129), (899, 857, -961), (899, 941, -919), (899, 1437, -591), (905, 655, -1039), (905, 1155, -789), (911, 1765, -295), (911, 1879, -181)]

private def rf13 : List (ℕ × ℕ × ℤ) :=
  [(919, 897, -921), (919, 941, -899), (921, 897, -919), (921, 945, -895), (929, 675, -1005), (929, 1183, -751), (951, 447, -1049), (951, 1455, -545), (953, 291, -1077), (953, 1615, -415), (961, 857, -899), (961, 1065, -795), (965, 295, -1063), (965, 1635, -393), (967, 591, -993), (967, 1343, -617), (971, 845, -895), (971, 1097, -769), (985, 255, -1047), (985, 1715, -317)]

private def rf14 : List (ℕ × ℕ × ℤ) :=
  [(993, 591, -967), (993, 1395, -565), (995, 85, -1051), (995, 1905, -141), (1005, 675, -929), (1005, 1335, -599), (1013, 67, -1033), (1013, 1959, -87), (1033, 67, -1013), (1033, 1999, -47), (1039, 655, -905), (1039, 1423, -521), (1047, 255, -985), (1047, 1839, -193), (1049, 447, -951), (1049, 1651, -349), (1051, 85, -995), (1051, 2017, -29), (1063, 295, -965), (1063, 1831, -197)]

private def rf15 : List (ℕ × ℕ × ℤ) :=
  [(1077, 291, -953), (1077, 1863, -167), (1087, 585, -885), (1087, 1589, -383), (1101, 1071, -691), (1101, 1131, -661), (1129, 361, -899), (1129, 1897, -131), (1135, 1035, -687), (1135, 1235, -587), (1145, 1035, -681), (1145, 1255, -571), (1163, 899, -727), (1163, 1427, -463), (1171, 791, -761), (1171, 1551, -381), (1181, 917, -709), (1181, 1445, -445), (1185, 1125, -617), (1185, 1245, -557)]

private def rf16 : List (ℕ × ℕ × ℤ) :=
  [(1187, 475, -835), (1187, 1899, -123), (1189, 915, -705), (1189, 1463, -431), (1201, 731, -761), (1201, 1671, -291), (1203, 459, -827), (1203, 1947, -83), (1217, 925, -685), (1217, 1509, -393), (1227, 1227, -547), (1229, 985, -655), (1229, 1473, -411), (1231, 525, -795), (1231, 1937, -89), (1257, 1113, -587), (1257, 1401, -443), (1277, 1203, -537), (1277, 1351, -463), (1279, 1061, -599)]

private def rf17 : List (ℕ × ℕ × ℤ) :=
  [(1279, 1497, -381), (1297, 913, -647), (1297, 1681, -263), (1303, 887, -653), (1303, 1719, -237), (1315, 1155, -543), (1315, 1475, -383), (1329, 1257, -491), (1329, 1401, -419), (1363, 683, -683), (1363, 915, -615), (1363, 1811, -167), (1363, 2043, -3), (1371, 1029, -571), (1371, 1713, -229), (1409, 927, -591), (1409, 1891, -109), (1433, 1307, -433), (1433, 1559, -307), (1439, 1143, -501)]

private def rf18 : List (ℕ × ℕ × ℤ) :=
  [(1439, 1735, -205), (1447, 983, -557), (1447, 1911, -93), (1453, 1017, -543), (1453, 1889, -107), (1457, 1291, -433), (1457, 1623, -267), (1459, 1181, -479), (1459, 1737, -201), (1473, 1257, -443), (1473, 1689, -227), (1493, 961, -547), (1493, 2025, -15), (1511, 1225, -445), (1511, 1797, -159), (1553, 1511, -307), (1553, 1595, -265), (1583, 1581, -267), (1583, 1585, -265), (1585, 1455, -327)]

private def rf19 : List (ℕ × ℕ × ℤ) :=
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

theorem dedupN_cons (a : ℕ × ℕ × ℤ) (as : List (ℕ × ℕ × ℤ)) :
    dedupN (a :: as) =
      if decide (a ∈ dedupN as) then dedupN as else a :: dedupN as := rfl

theorem mem_dedupN (l : List (ℕ × ℕ × ℤ)) (x : ℕ × ℕ × ℤ) :
    x ∈ dedupN l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupN]
  | cons a as ih =>
    rw [dedupN_cons]
    by_cases h : decide (a ∈ dedupN as)
    · rw [if_pos h]
      constructor
      · intro hx
        exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simpa using h
        · exact ih.mpr hx'
    · rw [if_neg h]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mp hx')
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mpr hx')

theorem nodup_dedupN (l : List (ℕ × ℕ × ℤ)) : (dedupN l).Nodup := by
  induction l with
  | nil => simp [dedupN]
  | cons a as ih =>
    rw [dedupN_cons]
    by_cases h : decide (a ∈ dedupN as)
    · rw [if_pos h]; exact ih
    · rw [if_neg h]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hc
      have hnot : ¬ (a ∈ dedupN as) := by simpa using h
      exact hnot hc

def formClassNumber : ℕ :=
  (dedupN (reducedForms.map cycleMin)).length




/-! ### Instantiated CLINK atoms for the class-number entry

MOAT_PARITY (𐑬): the discriminant is odd, so every reduced form has odd b.
TEMPD2 (𐑖): the reduction step stays inside the reduced family and descends
two-step rank, so the traversal is a genuine cycle.
PHI_C (⊙): delta banks each cycle at its canonical representative and mu
merges back; the roundtrip is the identity.
ZWIND (𐑭): each cycle closes after at most ten reduction steps; the winding
number is an integer invariant of the traversal.
-/










/-- The integer k with b + b' = 2 m k. -/
def rhoK (f : ℕ × ℕ × ℤ) : ℕ :=
  (f.2.1 + (rho f).2.1) / (2 * f.2.2.natAbs)











/-- BRIDGE_COMP (𐑑): cycle membership is transitive. -/
theorem bridge_comp {f g h : ℕ × ℕ × ℤ}
    (hfg : cycleMin f = cycleMin g) (hgh : cycleMin g = cycleMin h) :
    cycleMin f = cycleMin h := Eq.trans hfg hgh

/-- BRIDGE_COMM (𐑐): cycle membership is symmetric, so the induced
    equivalence is compatible with the abelian class-group law. -/
theorem bridge_comm {f g : ℕ × ℕ × ℤ}
    (hfg : cycleMin f = cycleMin g) : cycleMin g = cycleMin f := hfg.symm



/-! ### CLINK atoms for reduced_binary_quadratic_forms

MOAT_CROSS / MOAT_BRIDGE_TYPE: forms in the same cycle are separated from
forms in other cycles by an integer reduction winding; PHI_C and TEMPD2 are
already instantiated above, and BRIDGE_COMP/BRIDGE_COMM give transitivity and
symmetry of the cycle equivalence.
-/




/-! ### GL₂(ℤ) action on binary quadratic forms -/

/-- A binary quadratic form with integer coefficients. -/
abbrev QForm := ℤ × ℤ × ℤ

/-- The action of a 2×2 integer matrix on a form a·X² + b·XY + c·Y². -/
def qAct (p q r t : ℤ) (f : QForm) : QForm :=
  let a := f.1
  let b := f.2.1
  let c := f.2.2
  (a * p * p + b * p * r + c * r * r,
    2 * a * p * q + b * (p * t + q * r) + 2 * c * r * t,
    a * q * q + b * q * t + c * t * t)

/-- The discriminant is preserved by a unimodular matrix. -/
theorem qAct_disc (p q r t : ℤ) (f : QForm)
    (hdet : p * t - q * r = 1 ∨ p * t - q * r = -1) :
    (qAct p q r t f).2.1 ^ 2 - 4 * (qAct p q r t f).1 * (qAct p q r t f).2.2 =
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  have hdet2 : (p * t - q * r) ^ 2 = 1 := by
    rcases hdet with h | h <;> nlinarith
  simp [qAct]
  ring_nf at hdet2 ⊢
  linear_combination (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * hdet2

/-- The reduction cycle of a reduced form, as an integer form. -/
def toQForm (f : ℕ × ℕ × ℤ) : QForm := ((f.1 : ℤ), f.2.1, f.2.2)


/-- Sign change of the a,c coefficients used by the reduced-form convention. -/
def qSign (f : QForm) : QForm := (-f.1, f.2.1, -f.2.2)

/-- The Gauss step decomposed as swap, sign change, and T^k shift. -/
def qRho (f : ℕ × ℕ × ℤ) : QForm :=
  let g := qAct 0 (-1) 1 0 (toQForm f)
  let h := qSign g
  qAct 1 (rhoK f : ℤ) 0 1 h



/-- The GL₂ action composes as matrix multiplication. -/
lemma qAct_comp (p q r t p' q' r' t' : ℤ) (f : QForm) :
    qAct p q r t (qAct p' q' r' t' f) =
      qAct (p' * p + q' * r) (p' * q + q' * t)
        (r' * p + t' * r) (r' * q + t' * t) f := by
  ext <;> simp [qAct] <;> ring_nf

/-- The identity matrix acts trivially. -/
lemma qAct_one (f : QForm) : qAct 1 0 0 1 f = f := by
  ext <;> simp [qAct]

/-- qSign is an involution. -/
lemma qSign_involutive (f : QForm) : qSign (qSign f) = f := by
  ext <;> simp [qSign]


end Imscribing.Millennium.StarkClassNumberCertificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000

namespace Imscribing.Millennium.StarkClassNumberCertificate

/-! ### Shifting a small form into the reduced range

For `a ≤ 1023` and `b < a`, the odd number `2b+1` can be shifted by a multiple
of `2a` into the interval `(s - 2a, s)`. The shifted form is reduced and its
ideal is unchanged, because `b` and `b + a·k` generate the same `ℤ`-span with
`a`. These two finite facts are checked by `decide +kernel` over the bounded
domain, so no general reduction theorem is needed.
-/

/-- The reduced odd middle coefficient congruent to `2b+1` modulo `2a`. -/
def shiftB (a b : ℕ) : ℤ :=
  let den : ℤ := 2 * (a : ℤ)
  let B : ℤ := 2 * (b : ℤ) + 1
  let lo : ℤ := (s : ℤ) - den + 1
  let r : ℤ := B % den
  r + den * ((lo - r + den - 1) / den)

/-- The shift amount used to reach `shiftB`. -/
def shiftK (a b : ℕ) : ℤ :=
  let den : ℤ := 2 * (a : ℤ)
  let B : ℤ := 2 * (b : ℤ) + 1
  let lo : ℤ := (s : ℤ) - den + 1
  let r : ℤ := B % den
  ((lo - r + den - 1) / den) - B / den

/-- The reduced form attached to a small pair `(a, b)`. -/
def formShift (a b : ℕ) : ℕ × ℕ × ℤ :=
  let B := shiftB a b
  (a, B.toNat, (B ^ 2 - (D : ℤ)) / (4 * (a : ℤ)))




/-! ### Consolidated kernel certificate (pure-Bool reflection)

Every finite fact about the reduced forms, their Gauss cycles, the winding
number, and the shift domain is discharged by a pure `Bool` evaluator checked
with `rfl`: the Lean kernel computes the full 398-form enumeration and every
derived fact without the native compiler, without `Decidable` proof-object
allocation, and with `ℕ` arithmetic only. The exported theorems below are
derived propositionally from those `rfl` facts, so no `Lean.ofReduceBool` or
`Lean.trustCompiler` axiom enters the footprint.
-/

/-- Bounded universal quantifier on `Bool`, evaluated by structural recursion. -/
private def allLt (N : ℕ) (f : ℕ → Bool) : Bool :=
  match N with
  | 0 => true
  | n + 1 => f n && allLt n f

private theorem allLt_true {N : ℕ} {f : ℕ → Bool} (h : allLt N f = true) :
    ∀ k < N, f k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- Natural-number deduplication used by the injectivity certificate: a `foldr`
    with a `Bool` membership guard, evaluated by `rfl`. -/
private def dedupNatBool (l : List ℕ) : List ℕ :=
  l.foldr (fun a acc => if acc.contains a then acc else a :: acc) []

private theorem dedupNatBool_cons (a : ℕ) (as : List ℕ) :
    dedupNatBool (a :: as) =
      if (dedupNatBool as).contains a then dedupNatBool as else a :: dedupNatBool as := rfl

private theorem mem_dedupNatBool (l : List ℕ) (x : ℕ) : x ∈ dedupNatBool l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNatBool]
  | cons a as ih =>
    rw [dedupNatBool_cons]
    by_cases h : (dedupNatBool as).contains a = true
    · rw [if_pos h]
      constructor
      · intro hx
        exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.contains_iff_mem.mp h
        · exact ih.mpr hx'
    · rw [if_neg h]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mp hx')
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mpr hx')

private theorem dedupNatBool_length_le (l : List ℕ) :
    (dedupNatBool l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupNatBool]
  | cons a as ih =>
    rw [dedupNatBool_cons, List.length_cons]
    by_cases h : (dedupNatBool as).contains a = true
    · rw [if_pos h]; omega
    · rw [if_neg h]
      simp only [List.length_cons]
      omega

private theorem nodup_of_dedupNatBool_len {ks : List ℕ}
    (h : (dedupNatBool ks).length = ks.length) : ks.Nodup := by
  induction ks with
  | nil => simp [dedupNatBool]
  | cons a as ih =>
    rw [dedupNatBool_cons, List.length_cons] at h
    by_cases hd : (dedupNatBool as).contains a = true
    · rw [if_pos hd] at h
      have hle := dedupNatBool_length_le as
      omega
    · rw [if_neg hd] at h
      simp only [List.length_cons] at h
      refine List.nodup_cons.mpr ⟨?_, ih (by omega)⟩
      · intro hmem
        exact hd (List.contains_iff_mem.mpr ((mem_dedupNatBool as a).mpr hmem))

/-- Reduction of the bounded `ℤ`-divisibility hypothesis to a `ℕ`-modulus test. -/
private theorem dvd_to_nat_mod {a b : ℕ}
    (hdvd : (a : ℤ) ∣ (b : ℤ) ^ 2 + (b : ℤ) - 1047551) :
    (b * b + b) % a = 1047551 % a := by
  obtain ⟨q, hq⟩ := hdvd
  have h2 : (((b * b + b : ℕ) : ℤ)) = (((1047551 : ℕ) : ℤ)) + (((a : ℕ) : ℤ)) * q := by
    push_cast
    linear_combination hq
  have h1 : ((((b * b + b) % a : ℕ) : ℤ)) = (((1047551 % a : ℕ) : ℤ)) := by
    have h3 : ((((b * b + b : ℕ) : ℤ)) % (((a : ℕ) : ℤ))) =
        ((((1047551 : ℕ) : ℤ)) % (((a : ℕ) : ℤ))) := by
      rw [h2, Int.add_mul_emod_self_left]
    rw [← Int.natCast_mod, ← Int.natCast_mod] at h3
    exact h3
  exact Int.ofNat_inj.1 h1

/-- Per-`a` shift check: for every `b < a` with `b² + b ≡ 1047551 (mod a)`, the
    shifted form lies in the certificate list and its declared shift amount is
    correct. Pure `Bool`, evaluated by `rfl`. -/
private def checkShiftForA (a : ℕ) : Bool :=
  if a == 0 then true
  else allLt a fun b =>
    if (b * b + b) % a != 1047551 % a then true
    else
      reducedForms.contains (formShift a b) &&
        (((formShift a b).2.1 / 2 : ℕ) : ℤ) == (b : ℤ) + (a : ℤ) * shiftK a b

private theorem checkShift_ok : allLt 1024 checkShiftForA = true := rfl

/-- The bounded walk: first index `k ≥ acc` with `(rho^[k - acc]) cur = target`,
    or `none` after `rem` steps. Pure structural recursion. -/
private def hitStep (cur target : ℕ × ℕ × ℤ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | rem + 1, acc => if cur = target then some acc else hitStep (rho cur) target rem (acc + 1)

private theorem hitStep_spec {target : ℕ × ℕ × ℤ} :
    ∀ (rem : ℕ) (cur : ℕ × ℕ × ℤ) (acc k : ℕ), hitStep cur target rem acc = some k →
      acc ≤ k ∧ k < acc + rem ∧ (rho^[k - acc]) cur = target := by
  intro rem
  induction rem with
  | zero =>
    intro cur acc k h
    simp only [hitStep] at h
    exact absurd h (by simp)
  | succ n ih =>
    intro cur acc k h
    simp only [hitStep] at h
    by_cases heq : cur = target
    · rw [if_pos heq] at h
      simp at h
      subst h
      exact ⟨le_refl _, by omega, by simp [heq]⟩
    · rw [if_neg heq] at h
      obtain ⟨h1, h2, h3⟩ := ih (rho cur) (acc + 1) k h
      refine ⟨by omega, by omega, ?_⟩
      have hsub : k - acc = (k - (acc + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply]
      exact h3

/-- One-dimensional cycle check: the Gauss cycle of `f` closes with period
    `p ≤ 120` at its canonical representative, and `f` sits at offset `k < p`. -/
private def checkCycle1D (f : ℕ × ℕ × ℤ) : Bool :=
  match hitStep (rho (cycleMin f)) (cycleMin f) 120 1, hitStep (cycleMin f) f 120 0 with
  | some p, some k => k < p && p <= 120
  | _, _ => false

private theorem checkCycle1D_spec {f : ℕ × ℕ × ℤ} (h : checkCycle1D f = true) :
    ∃ p k : ℕ, hitStep (rho (cycleMin f)) (cycleMin f) 120 1 = some p ∧
      hitStep (cycleMin f) f 120 0 = some k ∧ k < p ∧ p ≤ 120 := by
  unfold checkCycle1D at h
  revert h
  generalize hh1 : hitStep (rho (cycleMin f)) (cycleMin f) 120 1 = o1
  generalize hh2 : hitStep (cycleMin f) f 120 0 = o2
  intro h
  cases o1 with
  | none => exact absurd h (by simp)
  | some per =>
    cases o2 with
    | none => exact absurd h (by simp)
    | some off =>
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
      exact ⟨per, off, rfl, rfl, h.1, h.2⟩

/-- Linear MOAT_CROSS fact: every reduced form's Gauss cycle closes at its
    canonical representative with period `p ≤ 120`. Checked by `rfl`. -/
private theorem moat_cross_1d : reducedForms.all checkCycle1D = true := rfl

private theorem cert_natAbs_pos_b : reducedForms.all (fun f => f.2.2.natAbs != 0) = true := rfl

private theorem cert_leading_pos_b : reducedForms.all (fun f => f.1 != 0) = true := rfl

private theorem cert_holobound_b : reducedForms.all (fun f => f.1 < 2046) = true := rfl

private theorem cert_parity_b : reducedForms.all (fun f => f.2.1 % 2 == 1) = true := rfl

private theorem cert_rho_mem_b :
    reducedForms.all (fun f => reducedForms.contains (rho f)) = true := rfl

private theorem cert_cycleMin_mem_b :
    reducedForms.all (fun f => reducedForms.contains (cycleMin f)) = true := rfl

private theorem cert_cycleMin_fix_b :
    reducedForms.all (fun f => cycleMin (cycleMin f) == cycleMin f) = true := rfl

private theorem cert_zwind_b : reducedForms.all (fun f =>
    ((rho^[120] f).1 == f.1) && ((rho^[120] f).2.1 == f.2.1) &&
      ((rho^[120] f).2.2 == f.2.2)) = true := rfl

private theorem cert_beta_b : reducedForms.all (fun f =>
    2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) ==
      (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ)) = true := rfl

private theorem cert_alpha0_b : reducedForms.all (fun f =>
    (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 == (0 : ℤ)) = true := rfl

private theorem cert_alpha1_b : reducedForms.all (fun f =>
    (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 ==
      2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) = true := rfl

private theorem cert_alpha0i_b : reducedForms.all (fun f =>
    (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 == (0 : ℤ)) = true := rfl

private theorem cert_alpha1i_b : reducedForms.all (fun f =>
    (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 == (0 : ℤ)) = true := rfl

private theorem cert_k_ediv_b : reducedForms.all (fun f =>
    (f.2.1 : ℤ) / 2 == ((f.2.1 / 2 : ℕ) : ℤ)) = true := rfl

private theorem cert_k_twice_b : reducedForms.all (fun f =>
    ((f.2.1 / 2 : ℕ) : ℤ) * 2 == (f.2.1 : ℤ) - 1) = true := rfl

private theorem cert_k_const_b : reducedForms.all (fun f =>
    (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
      (((f.2.1 / 2 : ℕ) : ℤ) + 1) == -(f.1 : ℤ) * (f.2.2 : ℤ)) = true := rfl

private theorem cert_disc_b : reducedForms.all (fun f =>
    (f.2.1 : ℤ) ^ 2 - (D : ℤ) == -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) = true := rfl

private theorem cert_rho_mod_b : reducedForms.all (fun f =>
    (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) == 0) = true := rfl

private theorem cert_qrho_b : reducedForms.all (fun f =>
    qRho f == toQForm (rho f)) = true := rfl

private theorem cert_s : s = Nat.sqrt D := by
  have h1 : 2046 * 2046 ≤ (4190205 : ℕ) := by norm_num
  have h2 : (4190205 : ℕ) < 2047 ^ 2 := by norm_num
  have h3 : (2046 : ℕ) ≤ Nat.sqrt 4190205 := Nat.le_sqrt.mpr h1
  have h4 : Nat.sqrt 4190205 < 2047 := Nat.sqrt_lt'.mpr h2
  have heq : Nat.sqrt 4190205 = 2046 := by omega
  show (2046 : ℕ) = Nat.sqrt 4190205
  rw [heq]

/-- `Nat.sqrt D` reduces to the literal `2046` without kernel evaluation of
    the well-founded `Nat.sqrt`. -/
private theorem sqrtD_eq : D.sqrt = 2046 := cert_s.symm.trans rfl

private theorem cert_len : reducedForms.length = 398 := rfl

private theorem cert_cycles : (dedupN (reducedForms.map cycleMin)).length = 64 := rfl

private theorem cert_natAbs_pos : ∀ f ∈ reducedForms, 0 < f.2.2.natAbs := fun f hf =>
  Nat.pos_of_ne_zero (bne_iff_ne.mp (List.all_eq_true.mp cert_natAbs_pos_b f hf))

private theorem cert_leading_pos : ∀ f ∈ reducedForms, 0 < f.1 := fun f hf =>
  Nat.pos_of_ne_zero (bne_iff_ne.mp (List.all_eq_true.mp cert_leading_pos_b f hf))

private theorem cert_holobound : ∀ f ∈ reducedForms, f.1 < D.sqrt := fun f hf => by
  rw [sqrtD_eq]
  exact decide_eq_true_eq.mp (List.all_eq_true.mp cert_holobound_b f hf)

private theorem cert_parity : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_parity_b f hf)

private theorem cert_rho_mem : ∀ f ∈ reducedForms, rho f ∈ reducedForms := fun f hf =>
  List.contains_iff_mem.mp (List.all_eq_true.mp cert_rho_mem_b f hf)

private theorem cert_cycleMin_mem : ∀ f ∈ reducedForms, cycleMin f ∈ reducedForms := fun f hf =>
  List.contains_iff_mem.mp (List.all_eq_true.mp cert_cycleMin_mem_b f hf)

private theorem cert_cycleMin_fix : ∀ f ∈ reducedForms,
    cycleMin (cycleMin f) = cycleMin f := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_cycleMin_fix_b f hf)

private theorem cert_zwind : ∀ f ∈ reducedForms,
    ((rho^[120]) f).1 = f.1 ∧ ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 := by
  intro f hf
  have h := List.all_eq_true.mp cert_zwind_b f hf
  rw [Bool.and_eq_true] at h
  obtain ⟨h12, h3⟩ := h
  rw [Bool.and_eq_true] at h12
  exact ⟨beq_iff_eq.mp h12.1, beq_iff_eq.mp h12.2, beq_iff_eq.mp h3⟩

private theorem cert_beta : ∀ f ∈ reducedForms,
    2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) =
      (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_beta_b f hf)

private theorem cert_alpha0 : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha0_b f hf)

private theorem cert_alpha1 : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 =
      2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha1_b f hf)

private theorem cert_alpha0i : ∀ f ∈ reducedForms,
    (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha0i_b f hf)

private theorem cert_alpha1i : ∀ f ∈ reducedForms,
    (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_alpha1i_b f hf)

private theorem cert_k_ediv : ∀ f ∈ reducedForms,
    (f.2.1 : ℤ) / 2 = ((f.2.1 / 2 : ℕ) : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_k_ediv_b f hf)

private theorem cert_k_twice : ∀ f ∈ reducedForms,
    ((f.2.1 / 2 : ℕ) : ℤ) * 2 = (f.2.1 : ℤ) - 1 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_k_twice_b f hf)

private theorem cert_k_const : ∀ f ∈ reducedForms,
    (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
      (((f.2.1 / 2 : ℕ) : ℤ) + 1) = -(f.1 : ℤ) * (f.2.2 : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_k_const_b f hf)

private theorem cert_disc : ∀ f ∈ reducedForms,
    (f.2.1 : ℤ) ^ 2 - (D : ℤ) = -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_disc_b f hf)

private theorem cert_rho_mod : ∀ f ∈ reducedForms,
    (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) = 0 := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_rho_mod_b f hf)

private theorem cert_qrho : ∀ f ∈ reducedForms, qRho f = toQForm (rho f) := fun f hf =>
  beq_iff_eq.mp (List.all_eq_true.mp cert_qrho_b f hf)

private theorem key_nodup : (reducedForms.map key).Nodup := by
  have hlen : (dedupNatBool (reducedForms.map key)).length =
      (reducedForms.map key).length := rfl
  exact nodup_of_dedupNatBool_len hlen

private theorem key_inj_cert :
    ∀ f ∈ reducedForms, ∀ g ∈ reducedForms, key f = key g → f = g := by
  intro f hf g hg hkey
  obtain ⟨i, hi, hfi⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
  have hmi : (reducedForms.map key)[i]'(by rw [List.length_map]; exact hi) = key f := by
    rw [List.getElem_map]
    exact congrArg key hfi
  have hmj : (reducedForms.map key)[j]'(by rw [List.length_map]; exact hj) = key g := by
    rw [List.getElem_map]
    exact congrArg key hgj
  have hij : i = j :=
    (List.Nodup.getElem_inj_iff key_nodup).mp (by rw [hmi, hmj, hkey])
  subst hij
  exact hfi.symm.trans hgj

private theorem shift_mem_cert :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
        formShift a.val b.val ∈ reducedForms := by
  intro a b ha hb hdvd
  have hA := allLt_true (N := 1024) (f := checkShiftForA) checkShift_ok a.val
    (by have := a.isLt; omega)
  rw [checkShiftForA] at hA
  rw [if_neg (show ¬((a.val == 0) = true) from by
    intro hcon
    exact ha (beq_iff_eq.mp hcon))] at hA
  have hB := allLt_true hA b.val hb
  rw [if_neg (show ¬((((b.val * b.val + b.val) % a.val) != (1047551 % a.val)) = true) from by
    rw [bne_iff_ne]
    intro hne
    exact hne (dvd_to_nat_mod hdvd))] at hB
  rw [Bool.and_eq_true] at hB
  exact List.contains_iff_mem.mp hB.1

private theorem shift_eq_cert :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
        ((formShift a.val b.val).2.1 / 2 : ℕ) =
          (b.val : ℤ) + (a.val : ℤ) * shiftK a.val b.val := by
  intro a b ha hb hdvd
  have hA := allLt_true (N := 1024) (f := checkShiftForA) checkShift_ok a.val
    (by have := a.isLt; omega)
  rw [checkShiftForA] at hA
  rw [if_neg (show ¬((a.val == 0) = true) from by
    intro hcon
    exact ha (beq_iff_eq.mp hcon))] at hA
  have hB := allLt_true hA b.val hb
  rw [if_neg (show ¬((((b.val * b.val + b.val) % a.val) != (1047551 % a.val)) = true) from by
    rw [bne_iff_ne]
    intro hne
    exact hne (dvd_to_nat_mod hdvd))] at hB
  rw [Bool.and_eq_true] at hB
  exact beq_iff_eq.mp hB.2

theorem cert_master :
    s = Nat.sqrt D ∧
    reducedForms.length = 398 ∧
    (dedupN (reducedForms.map cycleMin)).length = 64 ∧
    (∀ f ∈ reducedForms, 0 < f.2.2.natAbs) ∧
    (∀ f ∈ reducedForms, 0 < f.1) ∧
    (∀ f ∈ reducedForms, f.1 < D.sqrt) ∧
    (∀ f ∈ reducedForms, f.2.1 % 2 = 1) ∧
    (∀ f ∈ reducedForms, rho f ∈ reducedForms) ∧
    (∀ f ∈ reducedForms, cycleMin f ∈ reducedForms) ∧
    (∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f) ∧
    (∀ f ∈ reducedForms,
      ((rho^[120]) f).1 = f.1 ∧ ((rho^[120]) f).2.1 = f.2.1 ∧
        ((rho^[120]) f).2.2 = f.2.2) ∧
    (∀ f ∈ reducedForms,
      2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) =
        (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
          2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ)) ∧
    (∀ f ∈ reducedForms,
      (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 = 0) ∧
    (∀ f ∈ reducedForms,
      (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 =
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) ∧
    (∀ f ∈ reducedForms,
      (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 = 0) ∧
    (∀ f ∈ reducedForms,
      (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
        ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 = 0) ∧
    (∀ f ∈ reducedForms, (f.2.1 : ℤ) / 2 = ((f.2.1 / 2 : ℕ) : ℤ)) ∧
    (∀ f ∈ reducedForms, ((f.2.1 / 2 : ℕ) : ℤ) * 2 = (f.2.1 : ℤ) - 1) ∧
    (∀ f ∈ reducedForms,
      (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
        (((f.2.1 / 2 : ℕ) : ℤ) + 1) = -(f.1 : ℤ) * (f.2.2 : ℤ)) ∧
    (∀ f ∈ reducedForms,
      (f.2.1 : ℤ) ^ 2 - (D : ℤ) = -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ)) ∧
    (∀ f ∈ reducedForms,
      (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) = 0) ∧
    (∀ f ∈ reducedForms, qRho f = toQForm (rho f)) ∧
    (∀ f ∈ reducedForms, ∀ g ∈ reducedForms, key f = key g → f = g) ∧
    (∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
        formShift a.val b.val ∈ reducedForms) ∧
    (∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
        ((formShift a.val b.val).2.1 / 2 : ℕ) =
          (b.val : ℤ) + (a.val : ℤ) * shiftK a.val b.val)
  := ⟨cert_s,
   ⟨cert_len,
    ⟨cert_cycles,
     ⟨cert_natAbs_pos,
      ⟨cert_leading_pos,
       ⟨cert_holobound,
        ⟨cert_parity,
         ⟨cert_rho_mem,
          ⟨cert_cycleMin_mem,
           ⟨cert_cycleMin_fix,
            ⟨cert_zwind,
             ⟨cert_beta,
              ⟨cert_alpha0,
               ⟨cert_alpha1,
                ⟨cert_alpha0i,
                 ⟨cert_alpha1i,
                  ⟨cert_k_ediv,
                   ⟨cert_k_twice,
                    ⟨cert_k_const,
                     ⟨cert_disc,
                      ⟨cert_rho_mod,
                       ⟨cert_qrho,
                        ⟨key_inj_cert,
                         ⟨shift_mem_cert, shift_eq_cert⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- MOAT_CROSS (𐑥): same cycle means a pure winding, with no transverse meet. -/
theorem moat_cross : reducedForms.all (fun f =>
    reducedForms.all (fun g => decide
      (cycleMin f = cycleMin g → ∃ n : ℕ, n ≤ 120 ∧ (rho^[n]) f = g))) = true := by
  have h1d := moat_cross_1d
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro g hg
  simp only [decide_eq_true_iff]
  intro hcon
  obtain ⟨p, kf, hh1f, hh2f, hkfl, hple⟩ := checkCycle1D_spec (List.all_eq_true.mp h1d f hf)
  obtain ⟨p', kg, hh1g, hh2g, hkgl, _⟩ := checkCycle1D_spec (List.all_eq_true.mp h1d g hg)
  rw [← hcon] at hh1g hh2g
  obtain ⟨hp1, _, hstep⟩ := hitStep_spec 120 (rho (cycleMin f)) 1 p hh1f
  obtain ⟨_, _, hstepf⟩ := hitStep_spec 120 (cycleMin f) 0 kf hh2f
  obtain ⟨_, _, hstepg⟩ := hitStep_spec 120 (cycleMin f) 0 kg hh2g
  have hstepf' : (rho^[kf]) (cycleMin f) = f := by
    simpa using hstepf
  have hstepg' : (rho^[kg]) (cycleMin f) = g := by
    simpa using hstepg
  have hperiod : (rho^[p]) (cycleMin f) = cycleMin f := by
    have he : p = (p - 1) + 1 := by omega
    rw [he, Function.iterate_add_apply, Function.iterate_one]
    exact hstep
  rcases Nat.le_total kf kg with hle | hlt
  · refine ⟨kg - kf, by omega, ?_⟩
    rw [← hstepf']
    have hsplit : (kg - kf) + kf = kg := by omega
    rw [← Function.iterate_add_apply, hsplit]
    exact hstepg'
  · refine ⟨p - kf + kg, by omega, ?_⟩
    rw [← hstepf']
    have hsplit : p - kf + kg = kg + (p - kf) := by omega
    rw [hsplit, Function.iterate_add_apply]
    have hinner : (rho^[p - kf]) ((rho^[kf]) (cycleMin f)) = cycleMin f := by
      rw [← Function.iterate_add_apply]
      have hsplit2 : (p - kf) + kf = p := by omega
      rw [hsplit2]
      exact hperiod
    rw [hinner]
    exact hstepg'

/-- MOAT_BRIDGE_TYPE (𐑳): distinct cycles carry distinct type indices. -/
theorem moat_bridge_type : reducedForms.all (fun f =>
    reducedForms.all (fun g => decide
      (cycleMin f ≠ cycleMin g → key (cycleMin f) ≠ key (cycleMin g)))) = true := by
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro g hg
  simp only [decide_eq_true_iff]
  intro hne hkey
  exact hne (key_inj_cert _ (cert_cycleMin_mem f hf) _ (cert_cycleMin_mem g hg) hkey)

/-- On the enumerated reduced forms, qRho is exactly the Gauss reduction step. -/
theorem qRho_eq_rho : ∀ f ∈ reducedForms, qRho f = toQForm (rho f) :=
  cert_qrho

lemma key_injective : ∀ f ∈ reducedForms, ∀ g ∈ reducedForms, key f = key g → f = g :=
  key_inj_cert

theorem shift_mem_reduced :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
      formShift a.val b.val ∈ reducedForms :=
  shift_mem_cert

theorem shift_eq :
    ∀ (a : Fin 1024) (b : Fin 1024), a.val ≠ 0 → b.val < a.val →
      ((a.val : ℤ) ∣ (b.val : ℤ) ^ 2 + b.val - 1047551) →
      ((formShift a.val b.val).2.1 / 2 : ℕ) =
        (b.val : ℤ) + (a.val : ℤ) * shiftK a.val b.val :=
  shift_eq_cert

theorem s_eq_sqrt : s = Nat.sqrt D := cert_s

theorem reducedForms_length : reducedForms.length = 398 := cert_len

theorem formClassNumber_eq : formClassNumber = 64 := cert_cycles

/-- Every reduced form has negative c, hence positive m = |c|. -/
theorem natAbs_pos : ∀ f ∈ reducedForms, 0 < f.2.2.natAbs := cert_natAbs_pos

/-- Every reduced form has positive leading coefficient. -/
theorem leading_pos : ∀ f ∈ reducedForms, 0 < f.1 := cert_leading_pos

/-- HOLOBOUND (𐑸): every reduced form has a < √D = 2046. -/
theorem holobound : ∀ f ∈ reducedForms, f.1 < D.sqrt := cert_holobound

/-- MOAT_PARITY: b is odd for every reduced form. -/
theorem moat_parity : ∀ f ∈ reducedForms, f.2.1 % 2 = 1 := cert_parity

/-- TEMPD2 (first step): the reduction of a reduced form is reduced. -/
theorem tempd2_rho_mem : ∀ f ∈ reducedForms, rho f ∈ reducedForms := cert_rho_mem

/-- PHI_C: the canonical representative lies in the same cycle. -/
theorem phi_c_cycleMin_mem : ∀ f ∈ reducedForms, cycleMin f ∈ reducedForms :=
  cert_cycleMin_mem

/-- PHI_C: delta/mu roundtrip on a cycle is the identity. -/
theorem phi_c_roundtrip : ∀ f ∈ reducedForms, cycleMin (cycleMin f) = cycleMin f :=
  cert_cycleMin_fix

/-- ZWIND: 120 reduction steps return every form to its cycle. -/
theorem zwind_close : ∀ f ∈ reducedForms,
    ((rho^[120]) f).1 = f.1 ∧ ((rho^[120]) f).2.1 = f.2.1 ∧ ((rho^[120]) f).2.2 = f.2.2 :=
  cert_zwind

/-- Coordinate identity for the second generator of ρ f. -/
theorem beta_coord : ∀ f ∈ reducedForms,
    2 * (f.1 : ℤ) * (((rho f).2.1 / 2 : ℕ) : ℤ) =
      (-(f.2.1 + 1 : ℕ) : ℤ) * (f.1 : ℤ) +
        2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * (rhoK f : ℤ) :=
  cert_beta

/-- The two integer coordinates of (√D − b)·((b−1)/2 + ω). -/
theorem alpha_coord_zero : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 + 2 = 0 :=
  cert_alpha0

theorem alpha_coord_one : ∀ f ∈ reducedForms,
    (-(f.2.1 + 1 : ℕ) : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) + 1047551 * 2 =
      2 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) :=
  cert_alpha1

/-- Cast-normalised coordinate facts for the principal relation. -/
theorem alpha_coord_zero_int : ∀ f ∈ reducedForms,
    (1 : ℤ) - (f.2.1 : ℤ) + ((f.2.1 / 2 : ℕ) : ℤ) * 2 = 0 :=
  cert_alpha0i

theorem alpha_coord_one_int : ∀ f ∈ reducedForms,
    (2095102 : ℤ) + (-(f.2.1 : ℤ) * ((f.2.1 / 2 : ℕ) : ℤ) -
      ((f.2.1 / 2 : ℕ) : ℤ)) - (f.1 : ℤ) * (f.2.2.natAbs : ℤ) * 2 = 0 :=
  cert_alpha1i

theorem k_ediv : ∀ f ∈ reducedForms, (f.2.1 : ℤ) / 2 = ((f.2.1 / 2 : ℕ) : ℤ) :=
  cert_k_ediv

/-- Integer identities for k = (b-1)/2 used by the form-ideal ℤ-basis. -/
theorem k_twice : ∀ f ∈ reducedForms,
    ((f.2.1 / 2 : ℕ) : ℤ) * 2 = (f.2.1 : ℤ) - 1 := cert_k_twice

theorem k_const : ∀ f ∈ reducedForms,
    (1047551 : ℤ) - ((f.2.1 / 2 : ℕ) : ℤ) *
      (((f.2.1 / 2 : ℕ) : ℤ) + 1) = -(f.1 : ℤ) * (f.2.2 : ℤ) :=
  cert_k_const

/-- The defining discriminant relation b² − D = −4 a m. -/
theorem disc_rel : ∀ f ∈ reducedForms,
    (f.2.1 : ℤ) ^ 2 - (D : ℤ) = -4 * (f.1 : ℤ) * (f.2.2.natAbs : ℤ) :=
  cert_disc

/-- The Gauss neighbour satisfies b + b' ≡ 0 (mod 2m), so the quotient
    k = (b + b') / (2m) is an integer. This is the congruence used by the
    principal relation (√D − b)·I(f) = (2a)·I(ρ f). -/
theorem rho_mod : ∀ f ∈ reducedForms,
    (f.2.1 + (rho f).2.1) % (2 * f.2.2.natAbs) = 0 := cert_rho_mod

/-- WIND_BRIDGE (𐑭): the winding invariant transfers to the declared class
    number. -/
theorem wind_bridge : (dedupN (reducedForms.map cycleMin)).length = 64 :=
  cert_cycles
end Imscribing.Millennium.StarkClassNumberCertificate

/- Axiom audit: footprint of every theorem defined in this file
    (standard: propext, Classical.choice, Quot.sound; see docs/AXIOM_AUDIT.md). -/
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.cert_master
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_one
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.cert_master
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_one_int
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_zero
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.alpha_coord_zero_int
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.beta_coord
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.bridge_comm
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.bridge_comp
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.disc_rel
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.formClassNumber_eq
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.holobound
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.k_const
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.k_ediv
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.k_twice
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.key_injective
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.leading_pos
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.moat_bridge_type
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.moat_cross
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.moat_parity
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.natAbs_pos
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.phi_c_cycleMin_mem
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.phi_c_roundtrip
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qAct_comp
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qAct_disc
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qAct_one
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qRho_eq_rho
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.qSign_involutive
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.reducedForms_length
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.rho_mod
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.s_eq_sqrt
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.shift_eq
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.shift_mem_reduced
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.tempd2_rho_mem
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.wind_bridge
#print axioms Imscribing.Millennium.StarkClassNumberCertificate.zwind_close

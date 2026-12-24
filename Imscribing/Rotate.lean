/-! A 3-cycle on SIXTEEN₃ rotating information → truth → falsity. Lean 4 core only.
    Bits of x : Fin 16 are membership of N (1), T (2), F (4), B (8). -/
namespace Rotate
def bit (x k : Nat) : Bool := x / 2^k % 2 == 1
/-- coordinates reversed by each order: information none, truth {N,F}, falsity {N,T} -/
def flip : Fin 3 → Nat | 0 => 0 | 1 => 5 | 2 => 3
def le (o : Fin 3) (x y : Fin 16) : Bool :=
  (List.range 4).all fun k => !(bit (x.val ^^^ flip o) k) || bit (y.val ^^^ flip o) k
/-- permute N → F → T → N (B fixed), then toggle N and F -/
def sigma (x : Fin 16) : Fin 16 :=
  let b := fun k => if bit x.val k then 1 else 0
  ⟨((b 0 * 4 + b 2 * 2 + b 1 * 1 + b 3 * 8) ^^^ 5) % 16, Nat.mod_lt _ (by decide)⟩
def ix := List.finRange 16
theorem rotates : ((List.finRange 3).all fun o => ix.all fun x => ix.all fun y =>
    le o x y == le (o+1) (sigma x) (sigma y)) = true := by decide
theorem order_three : (ix.all fun x => sigma (sigma (sigma x)) == x) = true := by decide
theorem four_fixed : (ix.filter fun x => sigma x == x).length = 4 := by decide
end Rotate
#print axioms Rotate.rotates

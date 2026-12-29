import Init

/-!
AFMC starts with a category, an endofunctor, a unit and a multiplication
natural transformation satisfying the monad equations. Its bar construction
has face maps obtained by inserting multiplication. For the identity monad,
each face is the identity; over F₂ the degree-n differential is the sum of
n+2 identical faces. The adjacent-degree composite vanishes because two
consecutive integers cannot both be odd.
-/

namespace Imscribing.FiveLatticeConstructs.AFMC

inductive OneObject | point deriving DecidableEq, Repr
def BoolHom (_ _ : OneObject) := Bool
def boolComp {X Y Z : OneObject} (g : BoolHom Y Z) (f : BoolHom X Y) : BoolHom X Z := xor g f

structure SmallCategory (Obj : Type) (Hom : Obj → Obj → Type) where
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

def boolCategory : SmallCategory OneObject BoolHom where
  id := fun _ => false
  comp := boolComp
  id_comp := by intro x y f; cases f <;> rfl
  comp_id := by intro x y f; cases f <;> rfl
  comp_assoc := by intro w x y z h g f; cases h <;> cases g <;> cases f <;> rfl

structure MonadOn {Obj : Type} {Hom : Obj → Obj → Type} (C : SmallCategory Obj Hom) where
  T : Obj → Obj
  map : {X Y : Obj} → Hom X Y → Hom (T X) (T Y)
  eta : (X : Obj) → Hom X (T X)
  mu : (X : Obj) → Hom (T (T X)) (T X)
  map_id : ∀ X, map (C.id X) = C.id (T X)
  map_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)
  eta_natural : ∀ {X Y} (f : Hom X Y),
    C.comp (map f) (eta X) = C.comp (eta Y) f
  mu_natural : ∀ {X Y} (f : Hom X Y),
    C.comp (map f) (mu X) = C.comp (mu Y) (map (map f))
  unit_left : ∀ X, C.comp (mu X) (eta (T X)) = C.id (T X)
  unit_right : ∀ X, C.comp (mu X) (map (eta X)) = C.id (T X)
  associativity : ∀ X, C.comp (mu X) (mu (T X)) = C.comp (mu X) (map (mu X))

def identityMonad : MonadOn boolCategory where
  T := id
  map := fun f => f
  eta := fun _ => false
  mu := fun _ => false
  map_id := by intro x; rfl
  map_comp := by intro x y z g f; rfl
  eta_natural := by intro x y f; cases f <;> rfl
  mu_natural := by intro x y f; cases f <;> rfl
  unit_left := by intro x; rfl
  unit_right := by intro x; rfl
  associativity := by intro x; rfl

def parity : Nat → Bool
  | 0 => false
  | n + 1 => !parity n

def repeatXor : Nat → Bool → Bool
  | 0, _ => false
  | n + 1, b => xor b (repeatXor n b)

theorem parity_succ (n : Nat) : parity (n + 1) = !parity n := by
  rfl

theorem parity_add_two (n : Nat) : parity (n + 2) = parity n := by
  calc
    parity (n + 2) = !parity (n + 1) := parity_succ (n + 1)
    _ = !!parity n := by rw [parity_succ n]
    _ = parity n := by cases parity n <;> rfl

theorem repeatXor_eq_parity (n : Nat) (b : Bool) :
    repeatXor n b = (if parity n then b else false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change xor b (repeatXor n b) = (if !parity n then b else false)
      rw [ih]
      cases parity n <;> cases b <;> rfl

def barFace (_degree _face : Nat) (φ : Bool) : Bool := φ

def barFaceSum (degree : Nat) (φ : Bool) : Bool :=
  repeatXor (degree + 2) φ

def barDifferential (degree : Nat) (φ : Bool) : Bool :=
  if parity degree then φ else false

theorem barFaceSum_eq_differential (degree : Nat) (φ : Bool) :
    barFaceSum degree φ = barDifferential degree φ := by
  change repeatXor (degree + 2) φ = (if parity degree then φ else false)
  rw [repeatXor_eq_parity]
  cases h : parity degree
  · have h₂ : parity (degree + 2) = false := by rw [parity_add_two, h]
    rw [h₂]
  · have h₂ : parity (degree + 2) = true := by rw [parity_add_two, h]
    rw [h₂]

theorem barDifferential_squared (degree : Nat) (φ : Bool) :
    barDifferential (degree + 1) (barDifferential degree φ) = false := by
  change (if parity (degree + 1) then (if parity degree then φ else false) else false) = false
  rw [parity_succ]
  cases parity degree <;> rfl

theorem barD0_zero (φ : Bool) : barDifferential 0 φ = false := rfl
theorem barD1_identity (φ : Bool) : barDifferential 1 φ = φ := rfl

theorem barD1_comp_barD0 (φ : Bool) :
    barDifferential 1 (barDifferential 0 φ) = false := barDifferential_squared 0 φ

#print axioms identityMonad
#print axioms repeatXor_eq_parity
#print axioms barFaceSum_eq_differential
#print axioms barDifferential_squared
#print axioms parity_add_two

end Imscribing.FiveLatticeConstructs.AFMC

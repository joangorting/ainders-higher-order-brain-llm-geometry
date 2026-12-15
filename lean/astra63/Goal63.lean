import Mathlib.Tactic

/-! Five ordered ternary sites. A kernel is a function on all 243 states.
An interaction is a signed table whose four-site marginals all vanish. -/
noncomputable section
namespace Ternary
abbrev I := Fin 5
abbrev T := Fin 3
abbrev X := I → T
abbrev B := I → Bool
abbrev Table := X → ℝ
abbrev Perm := Equiv.Perm I

def score (r g : Table) := ∑ x, r x * g x
def reorder (g : Table) (σ : Perm) : Table := fun x => g (x ∘ σ)
def shift (i : I) : Perm := Equiv.addRight i
def star : Perm where
  toFun i := 2*i
  invFun i := 3*i
  left_inv := by decide
  right_inv := by decide

def cyclic (g : Table) := ∀ (i : I) (x : X), g (x ∘ shift i) = g x
def line (r : Table) (i : I) (x : X) := ∑ a : T, r (Function.update x i a)
def interaction (r : Table) := ∀ i x, line r i x = 0

def digit (v : Bool) : T := if v then 1 else 0
def emb (b : B) : X := digit ∘ b
def basis (b : B) (x : X) : ℝ :=
  ∏ i : I, if x i = 2 then (-1:ℝ) else if x i = digit (b i) then 1 else 0

def Coordinates : Prop := ∀ (r : Table), interaction r ↔
  ∀ x : X, r x = ∑ b : B, r (emb b) * basis b x

/-- Traversing each cycle by twos gives the complementary cycle. -/
def Complement : Prop := ∀ r g : Table, interaction r → cyclic g → ∀ σ : Perm,
  score r (reorder g σ) + score r (reorder g (star.trans σ)) =
  score r g + score r (reorder g star)

def flat : Table := fun _ => 1/243
def hit (i : I) (x : X) : ℝ := if (∑ j, x j) + x i = 0 then 1 else 0
def model (t : ℝ) : Table := fun x => (1 + t * (hit 0 x - hit 1 x))/243

def Invisible : Prop := ∀ t : ℝ, 0 < t → t < 1 →
  (∀ x, 0 < model t x) ∧ (∑ x, model t x) = 1 ∧ model t ≠ flat ∧
  (∀ i x, line (model t) i x = 1/81) ∧
  (∀ g : Table, cyclic g → ∀ σ : Perm,
    score (model t) (reorder g σ) = score flat (reorder g σ))

def kl (p q : Table) := ∑ x, p x * Real.log (p x / q x)

def Divergence : Prop := ∀ t : ℝ, 0 < t → t < 1 →
  kl (model t) flat = (2/9)*((1+t)*Real.log (1+t)+(1-t)*Real.log (1-t)) ∧
  0 < kl (model t) flat
end Ternary

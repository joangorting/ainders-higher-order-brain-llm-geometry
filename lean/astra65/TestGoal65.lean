import Mathlib.Tactic
/-! An entropy e-value for independent finite bags with unrestricted internal dependence. -/
noncomputable section
namespace Bags
open Real
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def law (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1
def dot (p g : X → ℝ) := ∑ x, p x * g x
def entropy (p : X → ℝ) := -dot p (log ∘ p)
def mass (a : Fin n → Y → X → ℝ) (y : Fin n → Y) (x : X) := ∑ i, a i (y i) x
def bundle (p : Fin n → Y → ℝ) (y : Fin n → Y) := ∏ i, p i (y i)
def pooled (p : Fin n → Y → ℝ) (a : Fin n → Y → X → ℝ) (q : X → ℝ) :=
  ∀ x, (∑ i, ∑ y, p i y * a i y x) = n * q x
def agrees (W : (X → ℝ) → Prop) (a : Fin n → Y → X → ℝ)
    (F : (Fin n → Y) → X → ℝ) :=
  ∀ y, law (F y) ∧ ∀ g, W g → dot (mass a y) g = n * dot (F y) g

def score (a : Fin n → Y → X → ℝ) (F : (Fin n → Y) → X → ℝ)
    (r : X → ℝ) (y : Fin n → Y) :=
  exp (dot (mass a y) (log ∘ r) + n * entropy (F y))

def Valid : Prop := ∀ (X Y : Type) [Fintype X] [Fintype Y] (n : ℕ)
    (p : Fin n → Y → ℝ) (a : Fin n → Y → X → ℝ) (q r : X → ℝ)
    (W : (X → ℝ) → Prop) (F : (Fin n → Y) → X → ℝ),
    (∀ i, law (p i)) → (∀ i y, law (a i y)) →
    law q → (∀ x, 0 < q x) → pooled p a q → W (log ∘ q) →
    law r → (∀ x, 0 < r x) → agrees W a F →
    (∑ y, bundle p y * score a F r y) ≤ 1

def Threshold : Prop := ∀ (Z : Type) [Fintype Z] (p e : Z → ℝ),
    (∀ z, 0 ≤ p z) → (∀ z, 0 ≤ e z) → (∑ z, p z * e z) ≤ 1 →
    ∀ t : ℝ, 0 < t → (∑ z, if t ≤ e z then p z else 0) ≤ 1/t

def Ceiling : Prop := ∀ (X Y : Type) [Fintype X] (n : ℕ)
    (a : Fin n → Y → X → ℝ) (F : (Fin n → Y) → X → ℝ)
    (r P : X → ℝ) (y : Fin n → Y),
    law P → (∀ x, mass a y x = n * P x) → law r → (∀ x, 0 < r x) →
    score a F r y ≤ exp (n * (entropy (F y) - entropy P))

abbrev Five (k : ℕ) := Fin 5 → Fin k
def lower {k : ℕ} (g : Five k → ℝ) :=
  ∃ h : Fin 5 → Five k → ℝ, (∀ x, g x = ∑ i, h i x) ∧
  ∀ i x b, h i (Function.update x i b) = h i x

def Proper : Prop := ∀ (k : ℕ) (u v : Five k → ℝ),
    (∀ i x, (∑ b, u (Function.update x i b)) = ∑ b, v (Function.update x i b)) →
    ∀ g, lower g → dot u g = dot v g
end Bags

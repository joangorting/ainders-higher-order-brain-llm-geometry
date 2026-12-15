import Mathlib.Tactic

/-! A finite PCA lifting problem and the sign ambiguity of a ternary score. -/
noncomputable section
namespace Axes
abbrev T := Fin 3
abbrev X (n : ℕ) := Fin n → T
abbrev S (n : ℕ) := Fin n → Bool
abbrev Table (n : ℕ) := X n → ℝ
variable {n : ℕ}

def balanced (p : Table n) :=
  (∀ x, 0 < p x) ∧ (∑ x, p x) = 1 ∧
  ∀ i : Fin n, ∀ a : T, (∑ x, if x i = a then p x else 0) = 1/3

def bin (t y : ℝ) : T := if y < -t then 0 else if t < y then 2 else 1

/-- Two atoms per ternary cell, zero means and arbitrary positive variances. -/
def Lift : Prop := ∀ (k : ℕ) (p : Table k), balanced p →
  ∀ d : Fin k → ℝ, (∀ i, 0 < d i) →
  ∃ (w : X k → Bool → ℝ) (Y : X k → Bool → Fin k → ℝ) (t : Fin k → ℝ),
    (∀ i, 0 < t i) ∧ (∀ x b, 0 ≤ w x b) ∧
    (∀ x, (∑ b, w x b) = p x) ∧ (∀ x b i, bin (t i) (Y x b i) = x i) ∧
    (∀ i, (∑ x, ∑ b, w x b * Y x b i) = 0) ∧
    (∀ i j, (∑ x, ∑ b, w x b * Y x b i * Y x b j) =
      if i = j then d i else 0)

def interaction (r : Table n) :=
  ∀ i : Fin n, ∀ x : X n, (∑ a : T, r (Function.update x i a)) = 0

def rev (s : Bool) (x : T) : T := if s then 2-x else x
def orient (s : S n) (x : X n) : X n := fun i => rev (s i) (x i)
def extreme (s : S n) : X n := fun i => if s i then 2 else 0
def char1 (m s : Bool) : ℝ := if m && s then -1 else 1
def χ (m s : S n) := ∏ i, char1 (m i) (s i)
def coord (m : Bool) (x : T) : ℝ :=
  if m then (if x = 0 then 1 else if x = 1 then 0 else -1)
  else (if x = 1 then -2 else 1)
def φ (m : S n) : Table n := fun x => ∏ i, coord (m i) (x i)
def dot (r g : Table n) := ∑ x, r x * g x
def Γ (r g : Table n) (s : S n) := dot r (g ∘ orient s)
def walsh (f : S n → ℝ) (m : S n) := ∑ s, χ m s * f s

def Diagonal : Prop := ∀ (k : ℕ) (r g : Table k), interaction r → ∀ m : S k,
  walsh (Γ r g) m = walsh (r ∘ extreme) m * dot (φ m) g

def Recovery : Prop := ∀ (k : ℕ) (r g : Table k), interaction r →
  (∀ m : S k, dot (φ m) g ≠ 0) → ∀ x : X k,
    (∑ m : S k, walsh (Γ r g) m / dot (φ m) g * φ m x) = 2^k * r x

def Average : Prop := ∀ (k : ℕ) (r g : Table k), interaction r →
  (∑ s, Γ r g s) = (-1:ℝ)^k * r (fun _ => 1) * dot (φ (fun _ => false)) g

def Energy : Prop := ∀ (k : ℕ) (r g : Table k), interaction r →
  (∀ m : S k, dot (φ m) g ≠ 0) →
    (∑ m : S k, (walsh (Γ r g) m / dot (φ m) g)^2 * dot (φ m) (φ m)) =
      (2^k : ℝ)^2 * dot r r
end Axes

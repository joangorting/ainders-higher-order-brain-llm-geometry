import Goal64
noncomputable section
namespace Axes
variable {n : ℕ}

def prob (p : Table n) := (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1
def H (p : Table n) := -dot p (Real.log ∘ p)
def kl (p q : Table n) := ∑ x, p x * Real.log (p x / q x)
def oneNorm (r : Table n) := ∑ x, |r x|

def Spread : Prop := ∀ (k : ℕ) (r : Table k), interaction r →
    2^k * dot r r ≤ oneNorm r ^ 2

def Strong : Prop := ∀ (k : ℕ) (p q : Table k), prob p → prob q → (∀ x, 0 < q x) →
    interaction (p-q) → 2^k * dot (p-q) (p-q) ≤ 2 * kl p q

/-- F is any feasible positive fit. L need only match its top log contrasts. -/
def Regret : Prop := ∀ (k : ℕ) (y F L : Table k), prob y → prob F → (∀ x, 0 < F x) →
    interaction (y-F) → (∀ m : S k, dot (φ m) L = dot (φ m) (Real.log ∘ F)) →
    2 * 2^k * (H y - H F) ≤ dot L L

def Stability : Prop := ∀ (k : ℕ) (y F L : Table k), prob y → prob F → (∀ x, 0 < F x) →
    interaction (y-F) → (∀ m : S k, dot (φ m) L = dot (φ m) (Real.log ∘ F)) →
    H F ≤ H y → (2^k : ℝ)^2 * dot (y-F) (y-F) ≤ 4 * dot L L
end Axes

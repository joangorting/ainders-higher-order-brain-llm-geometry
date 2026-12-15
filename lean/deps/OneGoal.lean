import FiveGoal

namespace C5Spec
open OAI.Computability.VPVNP.WireTensor

/-- Choose ONE point before choosing the bond dimension or the polynomial. -/
def OnePoint (k : Type*) [Field k] : Prop :=
  ∀ C : Set ℝ, C.Countable → ∃ F : SpectralPoint k (Fin 5),
    ∀ q : ℕ, 2 ≤ q → ∀ (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
      (∀ ij ∈ A, c ij ∈ C) →
      (∑ ij ∈ A, c ij * (F.value (S k q) : ℝ)^ij.1 * (F.value (T k q) : ℝ)^ij.2 = 0) →
      ∀ ij ∈ A, c ij = 0
end C5Spec

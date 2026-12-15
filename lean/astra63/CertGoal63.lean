import Orbit63
noncomputable section
namespace Ternary

def law (p : Table) := (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1
def entropy (p : Table) := - score p (Real.log ∘ p)

/-- y ranges over every table with the prescribed proper marginals.
No convergence or log-linear assumption is made on the trial table q. -/
def Certificate : Prop := ∀ p y q : Table, law p → law y → law q → (∀ x, 0 < q x) →
  interaction (p - y) → ∀ ε : ℝ, 0 ≤ ε →
  (∀ b, |cube (Real.log ∘ q) b| ≤ ε) →
  entropy y - entropy p ≤ kl p q + 2 * ε
end Ternary

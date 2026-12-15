import FiveGoal

/-! A common finite support includes zero coefficients, so it accommodates
any two polynomials with natural coefficients. -/
noncomputable section
namespace C5Spec
open RectangleSite OAI.LinearAlgebra.SpectralBooks.SiteTensor
universe u

def build (k : Type u) [Field k] (q : ℕ) (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℕ) :
    TensorClass.{0} (Fin 5) k :=
  ∑ ij ∈ A, (c ij : TensorClass.{0} (Fin 5) k) *
    ofRaw (raw (S k q)) ^ ij.1 * ofRaw (raw (T k q)) ^ ij.2

def Free (k : Type u) [Field k] (q : ℕ) : Prop :=
  ∀ (A : Finset (ℕ × ℕ)) (c d : ℕ × ℕ → ℕ), build k q A c = build k q A d ↔
    ∀ ij ∈ A, c ij = d ij

def QuotientLaw (k : Type u) [Field k] (q : ℕ) : Prop :=
  ∀ (A : Finset (ℕ × ℕ)) (c d : ℕ × ℕ → ℕ),
   (∀ (J : Type) [Fintype J] (p : Fin 5 → J), Function.Surjective p → ¬Function.Injective p →
    groupClass p (build k q A c) = groupClass p (build k q A d)) ↔
   ∀ n : ℕ, (∑ ij ∈ A with ij.1 + ij.2 = n, c ij) = ∑ ij ∈ A with ij.1 + ij.2 = n, d ij

def Three (k : Type u) [Field k] (q : ℕ) : Prop :=
  ∀ (A : Finset (ℕ × ℕ)) (c d : ℕ × ℕ → ℕ),
    groupClass ![(0:Fin 3),0,1,1,2] (build k q A c) =
    groupClass ![(0:Fin 3),0,1,1,2] (build k q A d) ↔
   ∀ n : ℕ, (∑ ij ∈ A with ij.1 + ij.2 = n, c ij) = ∑ ij ∈ A with ij.1 + ij.2 = n, d ij
end C5Spec

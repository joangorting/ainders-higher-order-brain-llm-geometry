import SiteBridge
import Rate
import OAI.Hierarchy.FlatPrices

/-! Independent specification of the five-party pair in OAI's coordinate model.
All cycles start at an arbitrary vertex and can run in either direction. -/
noncomputable section
namespace C5Spec
open OAI.Computability.VPVNP.WireTensor
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
universe u
abbrev V := Fin 5
abbrev Five (k : Type u) := Tensor.{u,0,0} k V
variable (k : Type u) [Field k] (q : ℕ)

def cycle (a b c d e : V) : Five k :=
  tensorProduct (tensorProduct (tensorProduct (tensorProduct (wire a b (Fin q))
    (wire b c (Fin q))) (wire c d (Fin q))) (wire d e (Fin q))) (wire e a (Fin q))

local infixl:65 " ⊞ " => directSum
def S : Five k :=
  cycle k q 0 1 2 3 4 ⊞ cycle k q 0 2 3 1 4 ⊞ cycle k q 1 3 4 2 0 ⊞
  cycle k q 2 4 0 3 1 ⊞ cycle k q 3 0 1 4 2 ⊞ cycle k q 4 1 2 0 3
def T : Five k :=
  cycle k q 0 2 4 1 3 ⊞ cycle k q 0 1 3 2 4 ⊞ cycle k q 1 2 4 3 0 ⊞
  cycle k q 2 3 0 4 1 ⊞ cycle k q 3 4 1 0 2 ⊞ cycle k q 4 0 2 1 3

def Merge : Prop :=
  ∀ (J : Type) [Fintype J] (p : Fin 5 → J), Function.Surjective p →
    ¬ Function.Injective p →
    Raw.Equivalent ((RectangleSite.raw (S k q)).group p) ((RectangleSite.raw (T k q)).group p)

def Dense : Prop :=
  ∀ (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ),
    (∀ F : SpectralPoint k (Fin 5),
      ∑ ij ∈ A, c ij * (F.value (S k q) : ℝ)^ij.1 * (F.value (T k q) : ℝ)^ij.2 = 0) →
    ∀ ij ∈ A, c ij = 0

def EqualRates : Prop :=
  ExactRate.rate (S k q) (T k q) = ExactRate.rate (T k q) (S k q)

def Strict : Prop :=
  ExactRate.rate (S k q) (T k q) < 1 ∧ ExactRate.rate (T k q) (S k q) < 1 ∧
  ∀ (n : ℕ), 0 < n → ∀ C D : Five k, C.coeff ≠ 0 →
    ¬ Restricts (tensorProduct (tensorPowerFin n (S k q) ⊞ D) C)
      (tensorProduct (tensorPowerFin n (T k q) ⊞ D) C) ∧
    ¬ Restricts (tensorProduct (tensorPowerFin n (T k q) ⊞ D) C)
      (tensorProduct (tensorPowerFin n (S k q) ⊞ D) C)
end C5Spec

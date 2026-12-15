import Goal62
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

noncomputable section
namespace Five
abbrev Site := Fin 5
abbrev Bit := Fin 10
abbrev Word := Bit → Bool
abbrev Bias := Bit → ℝ
abbrev Events := Finset Site
abbrev Profile := Events → ℝ

/-- Which source bits a set of sites can read. The ten owner sets in order are
0,1,2,3,02,03,12,13,14,24. Reading a common bit twice gives the same observation. -/
def seen (A : Events) : Bit → Bool :=
  ![decide (0 ∈ A), decide (1 ∈ A), decide (2 ∈ A), decide (3 ∈ A),
    decide (0 ∈ A ∨ 2 ∈ A), decide (0 ∈ A ∨ 3 ∈ A), decide (1 ∈ A ∨ 2 ∈ A),
    decide (1 ∈ A ∨ 3 ∈ A), decide (1 ∈ A ∨ 4 ∈ A), decide (2 ∈ A ∨ 4 ∈ A)]

def bern (p : ℝ) (b : Bool) := if b then p else 1-p
def mass (p : Bias) (x : Word) : ℝ := ∏ k, bern (p k) (x k)
def cell (p : Bias) (A : Events) (x : Word) : ℝ :=
  ∑ y : Word, if ∀ k, seen A k = true → y k = x k then mass p y else 0
/-- Expected surprisal of the observed cell in bits. -/
def shannon (p : Bias) (A : Events) : ℝ :=
  (∑ x : Word, mass p x * (-Real.log (cell p A x))) / Real.log 2
def omega (H : Profile) :=
  3 * H Finset.univ + (∑ i : Site, H {i}) - ∑ i : Site, H (Finset.univ.erase i)
def vi (H : Profile) (i j : Site) := 2 * H {i,j} - H {i} - H {j}
def distances (H : Profile) : Net :=
  ⟨vi H 0 1,vi H 0 2,vi H 0 3,vi H 0 4,vi H 1 2,vi H 1 3,vi H 1 4,vi H 2 3,vi H 2 4,vi H 3 4⟩

def SourceRange : Prop := ∀ t s : ℝ, region t s ↔
  ∃ p : Bias, (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ (∀ x, 0 ≤ mass p x) ∧
  (∑ x, mass p x) = 1 ∧ omega (shannon p) = 0 ∧
  let d := distances (shannon p)
  d.metric ∧ diam d = 1 ∧ tval d = t ∧ score d = s
end Five

import Goal64
noncomputable section
namespace Axes
variable {n : ℕ}

def parity (s : S n) := ∏ i, if s i then (-1:ℝ) else 1
def binaryLines (r : S n → ℝ) :=
  ∀ i : Fin n, ∀ s, r (Function.update s i false) + r (Function.update s i true) = 0

def Binary : Prop := ∀ (k : ℕ) (r : S k → ℝ), binaryLines r ↔
  ∀ s, r s = r (fun _ => false) * parity s

def BinaryOrbit : Prop := ∀ (k : ℕ) (r g : S k → ℝ), binaryLines r →
  ∀ (σ : Equiv.Perm (Fin k)) (m : S k),
    (∑ s, r s * g (fun i => xor (s (σ i)) (m i))) = parity m * ∑ s, r s * g s
end Axes

import OAI.Computability.VPVNP.WireCATZero
import OAI.Hierarchy.FlatPrices

noncomputable section
namespace TestSix
open OAI.Computability.VPVNP.WireTensor
universe u

/-- K₄ instance of graph log-star-convexity, one vertex at a time. -/
def Anchor (k : Type u) [Field k] : Prop :=
  ∀ (F : SpectralPoint k (Fin 4)) (v : Fin 4) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ G : SpectralPoint k (Fin 4), ∀ i j, i ≠ j →
      G.wireDistance i j = (1-t)*F.wireDistance i j + t*(if i=v ∨ j=v then 1 else 0)

def Law (k : Type u) [Field k] : Prop :=
  ∀ d : Fin 4 → Fin 4 → ℝ,
  ((∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j, 0 ≤ d i j) ∧
   (∀ i j l, d i j ≤ d i l + d l j) ∧
   ∀ i j l n (a b c e : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → a+b = c+e →
      a*b*d i j^2 + c*e*d l n^2 ≤
        a*c*d i l^2 + a*e*d i n^2 + b*c*d j l^2 + b*e*d j n^2) ↔
  ∃ (F : SpectralPoint k (Fin 4)) (s : ℝ), 0 ≤ s ∧ ∀ i j, d i j = s * F.wireDistance i j
end TestSix

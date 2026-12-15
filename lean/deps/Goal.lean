import Target
import LimitTarget

namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor

def StarLaw (k : Type*) [Field k] : Prop :=
  ∀ (F : SpectralPoint k (Fin 4)) (v : Fin 4) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ G : SpectralPoint k (Fin 4), ∀ i j, i ≠ j →
      G.wireDistance i j = (1-t)*F.wireDistance i j + t*(if i=v ∨ j=v then 1 else 0)

def Both (k : Type*) [Field k] : Prop :=
  OAI.Hierarchy.HasSpectralFlat k 2 → TestSix.Law k ∧ TestSix.LimitLaw k
end AnchorProof

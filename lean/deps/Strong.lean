import OAI.Computability.VPVNP.TensorSpectralComparison
namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor

/-- The extension is bounded on every tensor and sharp on all old tensors and spokes. -/
def StrongLaw (k : Type*) [Field k] (J : Type) [Fintype J] [Nonempty J] : Prop :=
  ∀ (F : SpectralPoint k (Option J)) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ G : SpectralPoint k (Option J),
      (∀ T, (G.value T : ℝ) ≤ (F.value T : ℝ) ^ (1-t) *
        ((flatteningPoint none).value T : ℝ) ^ t) ∧
      (∀ T : Tensor.{_,0,0} k J, (G.value (embedOld T) : ℝ) =
        (F.value (embedOld T) : ℝ) ^ (1-t) *
        ((flatteningPoint none).value (embedOld T) : ℝ) ^ t) ∧
      (∀ j, G.wireDistance none (some j) = (1-t)*F.wireDistance none (some j) + t)
end AnchorProof

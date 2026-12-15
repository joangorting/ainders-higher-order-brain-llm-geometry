import OAI.Computability.VPVNP.WireSpectrum
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionMatrix
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero

/-! Transfer a normalized finite-site spectrum point to the coordinate model.
The two models orient local restriction in opposite orders. -/
noncomputable section
namespace RectangleSite
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.Computability.VPVNP.WireTensor
open scoped Classical
universe u
variable {k : Type u} [Field k] {I : Type} [Fintype I]

def raw (T : Tensor.{u,0,0} k I) : Raw.{0} I k := ⟨T.Basis, T.finiteBasis, T.coeff⟩

theorem order_iff (S T : Tensor.{u,0,0} k I) :
    Restricts S T ↔ ofRaw (raw T) ≤ ofRaw (raw S) := by
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L, fun x => ?_⟩
    exact (congrFun hL x).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ⟨L,hL⟩
    refine ⟨L, funext fun x => ?_⟩
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (hL x).symm

theorem raw_sum (S T : Tensor.{u,0,0} k I) :
    raw (directSum S T) = (raw S).add (raw T) := by
  unfold raw directSum Raw.add
  congr 1
  funext y
  simp only [Pi.add_apply, applyLocal, sumCoeff, pushCoeff,
    Fintype.prod_boole, ← funext_iff, ite_mul, one_mul, zero_mul]
  apply congrArg₂ (· + ·)
  all_goals
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> first | rfl | grind

variable [Nonempty I]
abbrev Point (k : Type u) [Field k] (I : Type) [Fintype I] [Nonempty I] :=
  normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I k → _ → Prop)

def convertPoint (φ : Point k I) : SpectralPoint k I where
  value T := φ.val (ofRaw (raw T))
  monotone h := φ.property.2.2.2.2 _ _ ((order_iff _ _).mp h)
  value_unit := φ.property.2.1
  value_zero T h := by rw [(ofRaw_eq_zero_iff (raw T)).mpr h]; exact φ.property.1
  value_directSum S T := by rw [raw_sum]; exact φ.property.2.2.1 (ofRaw (raw S)) (ofRaw (raw T))
  value_tensorProduct S T := φ.property.2.2.2.1 (ofRaw (raw S)) (ofRaw (raw T))

omit [Nonempty I] in
theorem wire_class (k : Type u) [Field k] (a b : I) (D : Type) [Fintype D] :
    ofRaw (raw (wire (k := k) a b D)) =
      ofRaw ((Raw.diagonal (Fin 2) k D).group ![a,b]) := by
  have h : raw (wire (k := k) a b D) =
      Raw.endpointMatrix a b D D (fun x y => if x = y then (1 : k) else 0) := by
    unfold raw wire Raw.endpointMatrix
    congr 1
    exact Subsingleton.elim _ _
  rw [h, Raw.ofRaw_endpointMatrix_diagonal]

omit [Nonempty I] in
theorem normalized_distances {X : Type*} [MetricSpace X]
    (P : SpectralPlacementPrices k X) [Nontrivial I] (p : I ↪ X) :
    ∃ F : SpectralPoint k I, ∀ a b : I,
      F.wireDistance a b = dist (p a) (p b) / P.price (Raw.diagonal I k (Fin 2)) p := by
  obtain ⟨φ,hpos,h⟩ := P.normalized_group p
  refine ⟨convertPoint φ, fun a b => ?_⟩
  have hn : (Raw.diagonal (Fin 2) k (Fin 2)).coeff ≠ 0 := by
    intro hz
    have hh := congrFun hz (fun _ => (0 : Fin 2))
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at hh
    simp at hh
    exact one_ne_zero hh
  have hd := h ![a,b] _ hn
  rw [P.wire, ← wire_class] at hd
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_comm]
  simpa only [Real.logb, SpectralPoint.wireDistance, SpectralPoint.wireDimension, convertPoint, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hd.symm

end RectangleSite
#print axioms RectangleSite.order_iff
#print axioms RectangleSite.raw_sum
#print axioms RectangleSite.wire_class
#print axioms RectangleSite.normalized_distances

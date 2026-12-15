import SiteBridge
import OAI.Hierarchy.FlatPrices
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw

/-! The two actual rectangle placements. Work with the upstream plane
hypothesis and derive the diagonal price from the flat law. -/
noncomputable section
namespace RectangleSite
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.Computability.VPVNP.WireTensor
open scoped Classical Pointwise
universe u
variable {k : Type u} [Field k]
abbrev Plane := EuclideanSpace ℝ (Fin 2)
local instance (priority := high) : DecidableEq Plane := fun a b => Classical.propDecidable (a = b)

/-- Ordinary joint convexity on the plane suffices for the diagonal law. -/
theorem plane_law (P : SpectralPlacementPrices k Plane)
    (S : Finset Plane) (hs : S.Nonempty) : P.diagonal S = meanWidth S hs := by
  apply flatDiagonalLaw (C := Set.univ) _ convex_univ S hs (Set.subset_univ _)
  refine ⟨P.diagonal_mono, P.intersectingSubmodular, ?_,
    fun a _ b _ => P.diagonal_pair a b,
    fun a _ b _ c _ => P.diagonal_triangle_le_half_perimeter a b c⟩
  intro T hn _ a b ha hb hab
  let : Nonempty T := hn.to_subtype
  have hc := (P.convexOn_price (Raw.diagonal T k (Fin 2))).2
    (x := fun t => t.val.1) (Set.mem_univ _)
    (y := fun t => t.val.2) (Set.mem_univ _) ha hb hab
  have him (f : Plane × Plane → Plane) :
      Finset.univ.image (fun p : T => f p.val) = T.image f := by
    ext x
    simp
  simp only [P.price_binaryDiagonal_eq, smul_eq_mul] at hc
  change P.diagonal (Finset.univ.image (fun p : T => a • p.val.1 + b • p.val.2)) ≤
    a * P.diagonal (Finset.univ.image (fun p : T => p.val.1)) +
    b * P.diagonal (Finset.univ.image (fun p : T => p.val.2)) at hc
  simpa only [him (fun p => a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using hc

def hvec : Plane := WithLp.toLp 2 ![(3:ℝ),0]
def vvec : Plane := WithLp.toLp 2 ![(0:ℝ),4]
def corners : Fin 4 → Plane := ![0, hvec, hvec + vvec, vvec]

theorem sides :
    dist (corners 0) (corners 1) = 3 ∧ dist (corners 2) (corners 3) = 3 ∧
    dist (corners 0) (corners 3) = 4 ∧ dist (corners 1) (corners 2) = 4 ∧
    dist (corners 0) (corners 2) = 5 ∧ dist (corners 1) (corners 3) = 5 := by
  norm_num [corners, EuclideanSpace.dist_eq, Fin.sum_univ_two, hvec, vvec, Real.dist_eq, EuclideanSpace.norm_eq]

def placement : Fin 4 ↪ Plane := ⟨corners, by
  intro a b h
  have h₀ := congrArg (fun x : Plane => x 0) h
  have h₁ := congrArg (fun x : Plane => x 1) h
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [corners,hvec,vvec] at h₀; done) | norm_num [corners,hvec,vvec] at h₁⟩

theorem corner_set :
    Finset.univ.image corners = ({0,hvec} : Finset Plane) + {0,vvec} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_add, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero, exists_eq_left, or_false,
    or_and_right, exists_or, add_zero, zero_add]
  simp [corners]
  grind

theorem rectangle_width (P : SpectralPlacementPrices k Plane) :
    P.price (Raw.diagonal (Fin 4) k (Fin 2)) placement = 7 := by
  rw [P.price_binaryDiagonal_eq]
  change P.diagonal (Finset.univ.image corners) = _
  rw [corner_set, plane_law P _ ((Finset.insert_nonempty _ _).add (Finset.insert_nonempty _ _)),
    meanWidth_add _ _ (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _), meanWidth_pair, meanWidth_pair]
  have hx : dist (0 : Plane) hvec = 3 := sides.1
  have hy : dist (0 : Plane) vvec = 4 := sides.2.2.1
  rw [hx,hy]
  norm_num

def shape (F : SpectralPoint k (Fin 4)) (x y : ℝ) : Prop :=
  F.wireDistance 0 1 = x ∧ F.wireDistance 2 3 = x ∧
  F.wireDistance 0 3 = y ∧ F.wireDistance 1 2 = y ∧
  F.wireDistance 0 2 = 5/7 ∧ F.wireDistance 1 3 = 5/7

set_option maxHeartbeats 600000 in
theorem both_rectangles (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    (∃ F : SpectralPoint k (Fin 4), shape F (3/7) (4/7)) ∧
    (∃ F : SpectralPoint k (Fin 4), shape F (4/7) (3/7)) := by
  obtain ⟨P⟩ := hp
  obtain ⟨F,hF⟩ := normalized_distances P placement
  let e := Equiv.swap (1 : Fin 4) 3
  let p := e.toEmbedding.trans placement
  obtain ⟨G,hG⟩ := normalized_distances P p
  have hw : P.price (Raw.diagonal (Fin 4) k (Fin 2)) p = 7 := by
    rw [P.price_binaryDiagonal_eq]
    change P.diagonal (Finset.univ.image (placement ∘ e)) = _
    rw [← Finset.image_image, Finset.image_univ_equiv, ← P.price_binaryDiagonal_eq]
    exact rectangle_width P
  obtain ⟨a,b,c,d,f,g⟩ := sides
  refine ⟨⟨F,?_⟩,⟨G,?_⟩⟩
  · have he : ∀ i, placement i = corners i := fun _ => rfl
    simp only [shape, hF, rectangle_width, he,
      a,b,c,d,f,g, and_self]
  · have hc : ∀ i, p i = corners (e i) := fun _ => rfl
    have e0 : e 0 = 0 := by decide
    have e1 : e 1 = 3 := by decide
    have e2 : e 2 = 2 := by decide
    have e3 : e 3 = 1 := by decide
    simp only [shape, hG, hw, hc, e0,e1,e2,e3,
      dist_comm (corners 2) (corners 1), dist_comm (corners 3) (corners 2),
      dist_comm (corners 3) (corners 1), a,b,c,d,f,g,and_self]

end RectangleSite
#print axioms RectangleSite.plane_law
#print axioms RectangleSite.sides
#print axioms RectangleSite.corner_set
#print axioms RectangleSite.rectangle_width
#print axioms RectangleSite.both_rectangles

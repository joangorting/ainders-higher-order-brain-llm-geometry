import Rectangle
import FiveGoal
import OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport

noncomputable section
namespace FiveProof
open C5Spec OAI.Computability.VPVNP.WireTensor RectangleSite
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical Pointwise
universe u
local instance (priority := high) : DecidableEq Plane := fun a b => Classical.propDecidable (a = b)
def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]
def sites : V → Plane := ![pt 0 0, pt 4 0, pt 9 0, pt 9 12, pt 0 12]
def edge : V ↪ Plane := ⟨sites, by
  intro i j h
  have a := congrArg (fun x : Plane => x 0) h
  have b := congrArg (fun x : Plane => x 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sites,pt] at a; done) | norm_num [sites,pt] at b⟩

theorem lengths :
    dist (sites 0) (sites 1) = 4 ∧ dist (sites 0) (sites 2) = 9 ∧
    dist (sites 0) (sites 3) = 15 ∧ dist (sites 0) (sites 4) = 12 ∧
    dist (sites 1) (sites 2) = 5 ∧ dist (sites 1) (sites 3) = 13 ∧
    dist (sites 1) (sites 4) = √160 ∧ dist (sites 2) (sites 3) = 12 ∧
    dist (sites 2) (sites 4) = 15 ∧ dist (sites 3) (sites 4) = 9 := by
  norm_num [sites,pt,EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq]

theorem width {k : Type u} [Field k] (P : SpectralPlacementPrices k Plane) :
    P.price (Raw.diagonal V k (Fin 2)) edge = 21 := by
  let A : Finset Plane := {sites 0,sites 2}
  let B : Finset Plane := {sites 0,sites 4}
  have ha : A.Nonempty := Finset.insert_nonempty _ _
  have hb : B.Nonempty := Finset.insert_nonempty _ _
  have e : sites 0 = 0 := by ext i; fin_cases i <;> simp [sites,pt]
  have f : sites 2 + sites 4 = sites 3 := by ext i; fin_cases i <;> norm_num [sites,pt]
  have he : Finset.univ.image sites = (A+B) ∪ {sites 1} := by
    ext x
    simp only [A,B,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_add,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_union,or_and_right,exists_or,exists_eq_left,e,add_zero,zero_add,f]
    rw [show (∃ i : V, sites i = x) ↔
      sites 0 = x ∨ sites 1 = x ∨ sites 2 = x ∨ sites 3 = x ∨ sites 4 = x from by
      constructor
      · rintro ⟨i,rfl⟩; fin_cases i <;> repeat' first | exact Or.inl rfl | rfl | right
      · rintro (rfl|rfl|rfl|rfl|rfl)
        exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨4,rfl⟩]]
    grind
  have ht : (↑({sites 1} : Finset Plane) : Set Plane) ⊆ convexHull ℝ (↑(A+B) : Set Plane) := by
    intro x hx
    have hh : x = sites 1 := Finset.mem_singleton.mp hx
    have h₀ : sites 0 ∈ A + B := by
      simpa only [e,add_zero] using Finset.add_mem_add (show sites 0 ∈ A by simp [A])
        (show sites 0 ∈ B by simp [B])
    have h₂ : sites 2 ∈ A + B := by
      simpa only [e,add_zero] using Finset.add_mem_add (show sites 2 ∈ A by simp [A])
        (show sites 0 ∈ B by simp [B])
    rw [hh]
    have m : sites 1 = (5/9:ℝ) • sites 0 + (4/9:ℝ) • sites 2 := by
      ext i; fin_cases i <;> norm_num [sites,pt]
    rw [m]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h₀) (subset_convexHull ℝ _ h₂)
      (by norm_num) (by norm_num) (by norm_num)
  rw [P.price_binaryDiagonal_eq]
  change P.diagonal (Finset.univ.image sites) = _
  rw [he,plane_law P _ ((ha.add hb).mono Finset.subset_union_left),
      meanWidth_union_of_subset_convexHull (ha.add hb) ht,meanWidth_add A B ha hb]
  dsimp only [A,B]
  rw [meanWidth_pair,meanWidth_pair,lengths.2.1,lengths.2.2.2.1]
  norm_num
end FiveProof
#print axioms FiveProof.lengths
#print axioms FiveProof.width

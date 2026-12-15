import Interpolate
import Goal
import Limit
import OAI.Computability.VPVNP.SpectralRelabel
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor RestrictionClass
open scoped Classical
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem old_wire (i j : J) :
    ofTensor (wire (k := k) (some i) (some j) (Fin 2)) =
      ofTensor (embedOld (wire i j (Fin 2))) := by
  let T := wire (k := k) (some i) (some j) (Fin 2)
  let U := embedOld (wire (k := k) i j (Fin 2))
  let p (l a : J) : (l=a → Fin 2) ≃ (some l=some a → Fin 2) :=
    ⟨fun f h => f (Option.some.inj h),fun f h => f (congrArg some h),fun _ => rfl,fun _ => rfl⟩
  let e (l : Option J) : U.Basis l ≃ T.Basis l :=
    match l with
    | none => ⟨fun _ => ((fun h => nomatch h), (fun h => nomatch h)),fun _ => PUnit.unit,
        fun _ => rfl,fun _ => Prod.ext (funext fun h => nomatch h) (funext fun h => nomatch h)⟩
    | some a => (p a i).prodCongr (p a j)
  exact (ofTensor_eq_iff _ _).mpr (restricts_of_reindex e (fun _ => rfl))

theorem option (F : SpectralPoint k (Option J)) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ G : SpectralPoint k (Option J), ∀ i j, i ≠ j →
      G.wireDistance i j = (1-t)*F.wireDistance i j + t * (if i=none ∨ j=none then 1 else 0) := by
  obtain ⟨G,_,old,sp⟩ := strong k J F t ht hu
  refine ⟨G,?_⟩
  rintro (_|i) (_|j) ne
  · contradiction
  · simpa using sp j
  · rw [G.wireDistance_comm,F.wireDistance_comm]; simpa using sp i
  have eq (H : SpectralPoint k (Option J)) : H.value (wire (some i) (some j) (Fin 2)) =
      H.value (embedOld (wire i j (Fin 2))) :=
    H.value_eq_of_mutual ((ofTensor_eq_iff _ _).mp (old_wire i j))
  have a := affine F G (some i) (some j) t (by rw [eq,eq,eq]; exact old _)
  rw [flatteningPoint_wireDistance] at a
  simpa using a

theorem interpolate {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V] (F : SpectralPoint k V) (v : V)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ G : SpectralPoint k V, ∀ i j, i ≠ j →
      G.wireDistance i j = (1-t)*F.wireDistance i j + t * (if i=v ∨ j=v then 1 else 0) := by
  let e := Equiv.optionSubtypeNe v
  obtain ⟨l,hl⟩ := exists_ne v
  let : Nonempty {i // i ≠ v} := ⟨⟨l,hl⟩⟩
  obtain ⟨G,hg⟩ := option (F.relabel e) t ht hu
  refine ⟨G.relabel e.symm,fun i j h => ?_⟩
  have he (x : V) : e.symm x = none ↔ x=v := by rw [Equiv.symm_apply_eq]; rfl
  rw [SpectralPoint.wireDistance_relabel,hg _ _ (e.symm.injective.ne h),
      SpectralPoint.wireDistance_relabel,e.apply_symm_apply,e.apply_symm_apply]
  simp only [he]

theorem check (k : Type u) [Field k] : StarLaw k := fun F v => interpolate F v
theorem anchor (k : Type u) [Field k] : TestSix.Anchor k := check k
theorem six (k : Type u) [Field k] (p : OAI.Hierarchy.HasSpectralFlat k 2) :
    TestSix.Law k := Six.check k p (anchor k)
theorem limit (k : Type u) [Field k] (p : OAI.Hierarchy.HasSpectralFlat k 2) :
    TestSix.LimitLaw k := Six.check_limit k p (anchor k)
theorem both (k : Type u) [Field k] : Both k := fun p => ⟨six k p,limit k p⟩
end AnchorProof
#print axioms AnchorProof.old_wire
#print axioms AnchorProof.option
#print axioms AnchorProof.interpolate
#print axioms AnchorProof.check
#print axioms AnchorProof.anchor
#print axioms AnchorProof.six
#print axioms AnchorProof.limit
#print axioms AnchorProof.both

import OAI.Computability.VPVNP.WireCATZero

/-! A half-dimension version of Vrana–Zuiddam Lemma 3.6. A finite orbit
suffices. No semisimplicity or assumption on the characteristic is needed. -/
noncomputable section
namespace AnchorProof
open Module
open scoped Classical
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
abbrev Space (k V : Type*) [Field k] [AddCommGroup V] [Module k V] := Submodule k V
def dim (X : Space k V) : ℤ := finrank k X

theorem best (p : Space k V → ℤ) (b : ℤ) (hb : ∀ X, p X ≤ b) :
    ∃ Z, (∀ X, p X ≤ p Z) ∧ ∀ X, p X = p Z → dim X ≤ dim Z := by
  obtain ⟨m,⟨Y,hy⟩,hm⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ X, p X = z)
    ⟨b,by rintro _ ⟨X,rfl⟩; apply hb⟩ ⟨p ⊥,⊥,rfl⟩
  obtain ⟨_,⟨Z,hz,rfl⟩,hd⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ X, p X = m ∧ dim X = z)
    ⟨finrank k V,by rintro _ ⟨X,_,rfl⟩; exact Int.ofNat_le.mpr X.finrank_le⟩ ⟨dim Y,Y,hy,rfl⟩
  exact ⟨Z, fun X => hz.symm ▸ hm _ ⟨X,rfl⟩,fun X h => hd _ ⟨X,h.trans hz,rfl⟩⟩

theorem halves (S : Finset (Space k V)) (hn : S.Nonempty)
    (small : ∀ W ∈ S, 2 * dim W ≤ (finrank k V : ℤ))
    (irr : ∀ Z : Space k V, (∀ g : V ≃ₗ[k] V, (∀ W ∈ S, W.map g.toLinearMap ∈ S) →
      ∀ x ∈ Z, g x ∈ Z) → Z = ⊥ ∨ Z = ⊤)
    (U : Space k V) : ∃ W ∈ S, 2 * dim (U ⊓ W) ≤ dim U := by
  let ψ := fun X : Space k V => ∑ W ∈ S, (2 * dim (X ⊓ W) - dim X)
  have sup (X Y : Space k V) : dim (X ⊔ Y) + dim (X ⊓ Y) = dim X + dim Y := by
    unfold dim; exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X Y
  have sm (X Y : Space k V) : ψ X + ψ Y ≤ ψ (X ⊔ Y) + ψ (X ⊓ Y) := by
    unfold ψ
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro W _
    have hl := Submodule.finrank_mono (show (X ⊓ W) ⊔ (Y ⊓ W) ≤ (X ⊔ Y) ⊓ W from
      sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
    have h := sup (X ⊓ W) (Y ⊓ W)
    rw [show (X ⊓ W) ⊓ (Y ⊓ W) = X ⊓ Y ⊓ W by simp only [inf_left_comm,inf_comm,inf_idem]] at h
    linarith only [sup X Y,h,show dim ((X ⊓ W) ⊔ (Y ⊓ W)) ≤ dim ((X ⊔ Y) ⊓ W) from Int.ofNat_le.mpr hl]
  obtain ⟨Z,hz,hd⟩ := best ψ (∑ _W ∈ S, (finrank k V : ℤ)) (fun X => by
    apply Finset.sum_le_sum
    intro W hw
    have le : dim (X ⊓ W) ≤ dim W := Int.ofNat_le.mpr (Submodule.finrank_mono inf_le_right)
    linarith [small W hw,show 0 ≤ dim X by unfold dim; positivity])
  have inv (g : V ≃ₗ[k] V) (hg : ∀ W ∈ S, W.map g.toLinearMap ∈ S) :
      ∀ x ∈ Z, g x ∈ Z := by
    let Y := Z.map g.toLinearMap
    have he : S.image (Submodule.map g.toLinearMap) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hg)
        (Finset.card_image_of_injective _ (Submodule.map_injective_of_injective g.injective)).ge
    have hy : ψ Y = ψ Z := by
      unfold ψ
      conv_lhs => rw [← he, Finset.sum_image (Submodule.map_injective_of_injective g.injective).injOn]
      apply Finset.sum_congr rfl
      intro W _
      unfold Y dim
      rw [← Submodule.map_inf _ g.injective, g.finrank_map_eq, g.finrank_map_eq]
    have eq := Submodule.eq_of_le_of_finrank_le (show Z ≤ Z ⊔ Y from le_sup_left)
      (Int.ofNat_le.mp (hd _ (by linarith only [hz (Z ⊔ Y), hz (Z ⊓ Y), sm Z Y, hy])))
    intro x hx
    exact (show Y ≤ Z from eq.symm ▸ (le_sup_right : Y ≤ Z ⊔ Y)) ⟨x,hx,rfl⟩
  have h : ψ Z ≤ 0 := by
    rcases irr Z inv with e|e <;> rw [e] <;> apply Finset.sum_nonpos <;> intro W hw
    · rw [bot_inf_eq]; simp [dim]
    · rw [top_inf_eq]; simpa [dim,sub_nonpos] using small W hw
  have hi := (hz U).trans h
  unfold ψ at hi
  rw [Finset.sum_sub_distrib,sub_nonpos] at hi
  exact Finset.exists_le_of_sum_le hn hi

omit [FiniteDimensional k V] in
theorem splitter (U W : Space k V) :
    ∃ P : V →ₗ[k] V, (∀ x ∈ U, P x ∈ U ⊓ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨C,hc⟩ := (U ⊓ W).exists_isCompl
  have hd : Disjoint W (U ⊓ C) := by
    apply Submodule.disjoint_def.mpr
    exact fun x hx h => Submodule.disjoint_def.mp hc.disjoint x ⟨h.1,hx⟩ h.2
  obtain ⟨D,hD⟩ := (W ⊔ U ⊓ C).exists_isCompl
  have h := hd.isCompl_sup_right_of_isCompl_sup_left hD
  refine ⟨W.projection _ h,?_,fun _ hx => Submodule.projection_apply_of_mem_left h hx⟩
  intro x hx
  let y := (U ⊓ W).projection C hc x
  have hy : y ∈ U ⊓ W := ((U ⊓ W).projectionOnto C hc x).property
  have hz : x-y ∈ (U ⊓ C) ⊔ D := Submodule.mem_sup_left ⟨U.sub_mem hx hy.1,Submodule.sub_projection_mem hc x⟩
  have he := Submodule.projection_apply_of_mem_right h hz
  rw [map_sub,Submodule.projection_apply_of_mem_left h hy.2,sub_eq_zero] at he
  rwa [he]
end AnchorProof
#print axioms AnchorProof.best
#print axioms AnchorProof.halves
#print axioms AnchorProof.splitter

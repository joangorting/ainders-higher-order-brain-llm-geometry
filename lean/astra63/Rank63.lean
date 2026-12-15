import Orbit63
import RankGoal63
noncomputable section
namespace Ternary

private lemma first_two (τ : Perm) (a : τ 0 = 0) (b : τ 1 = 1) :
    ∃ j, (τ : I → I) = rep j := by
  have E : ∀ i j k : I, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → k ≠ 0 → k ≠ 1 →
      i ≠ j → i ≠ k → j ≠ k → ∃ u : Fin 6, ∀ n : I, ![0,1,i,j,k] n = rep u n := by decide
  obtain ⟨u,h⟩ := E (τ 2) (τ 3) (τ 4)
    (a ▸ τ.injective.ne (by decide : (2:I) ≠ 0)) (b ▸ τ.injective.ne (by decide : (2:I) ≠ 1))
    (a ▸ τ.injective.ne (by decide : (3:I) ≠ 0)) (b ▸ τ.injective.ne (by decide : (3:I) ≠ 1))
    (a ▸ τ.injective.ne (by decide : (4:I) ≠ 0)) (b ▸ τ.injective.ne (by decide : (4:I) ≠ 1))
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
  use u
  rw [← funext h]
  funext n
  fin_cases n <;> first | rfl | exact a | exact b

private lemma rot (σ : Perm) (i : I) (g : Table) (hg : cyclic g) :
    reorder g ((shift i).trans σ) = reorder g σ := by
  funext x
  exact hg i (x ∘ σ)

private lemma norm_perm (τ : Perm) (a : τ 0 = 0) :
    ∃ j : Fin 6, (τ : I → I) = rep j ∨
      ⇑(star.trans τ) = rep j ∨ ⇑(star.trans (star.trans τ)) = rep j ∨
      ⇑(star.trans (star.trans (star.trans τ))) = rep j := by
  let k := τ.symm 1
  have h : τ k = 1 := τ.apply_symm_apply _
  have E : k = 0 ∨ k = 1 ∨ k = star 1 ∨ k = star (star 1) ∨ k = star (star (star 1)) := by
    exact (by decide : ∀ n : I, n = 0 ∨ n = 1 ∨ n = star 1 ∨ n = star (star 1) ∨ n = star (star (star 1))) k
  rcases E with e | e | e | e | e <;> rw [e] at h
  · rw [a] at h; contradiction
  · obtain ⟨j,hj⟩ := first_two τ a h
    exact ⟨j,Or.inl hj⟩
  · obtain ⟨j,hj⟩ := first_two (star.trans τ) a h
    exact ⟨j,Or.inr (Or.inl hj)⟩
  · obtain ⟨j,hj⟩ := first_two (star.trans (star.trans τ)) a h
    exact ⟨j,Or.inr (Or.inr (Or.inl hj))⟩
  · obtain ⟨j,hj⟩ := first_two (star.trans (star.trans (star.trans τ))) a h
    exact ⟨j,Or.inr (Or.inr (Or.inr hj))⟩

theorem six : Six := by
  intro σ
  let i := σ.symm 0
  let τ := (shift i).trans σ
  have e : τ 0 = 0 := by
    change σ (0 + σ.symm 0) = 0
    simp
  obtain ⟨j,h⟩ := norm_perm τ e
  have E (π : Perm) (hp : (π : I → I) = rep j) (g : Table) : col g j = reorder g π := by
    unfold col reorder
    rw [hp]
  use j
  rcases h with h | h | h | h
  · use true
    intro r g _ hg
    rw [E τ h, rot σ i g hg, ite_eq_left rfl]
  · use false
    intro r g hr hg
    rw [E _ h, ← rot σ i g hg, ite_eq_right (by decide)]
    linarith only [complement r g hr hg τ]
  · use true
    intro r g hr hg
    rw [E _ h, ← rot σ i g hg, ite_eq_left rfl]
    linarith only [complement r g hr hg τ, complement r g hr hg (star.trans τ)]
  · use false
    intro r g hr hg
    rw [E _ h, ← rot σ i g hg, ite_eq_right (by decide)]
    linarith only [complement r g hr hg τ, complement r g hr hg (star.trans τ),
      complement r g hr hg (star.trans (star.trans τ))]

private lemma col_cube (g : Table) (b : B) (j : Fin 6) :
    cube (col g j) b = cube g (b ∘ rep j) := by
  have E : ∀ j : Fin 6, ∀ i k : I, rep j i = rep j k → i = k := by decide
  let π := Equiv.ofBijective (rep j) (Finite.injective_iff_bijective.mp (fun _ _ => E j _ _))
  exact cube_perm g b π

theorem alternating : Alternating := by
  intro r g hr
  simp only [expand_score hr,← Finset.sum_add_distrib,← mul_add,col_cube]
  refine Finset.sum_congr rfl fun b _ => ?_
  have eq (j : Fin 6) : b ∘ rep j =
      ![b 0,b 1,b (rep j 2),b (rep j 3),b (rep j 4)] := by
    funext x; fin_cases j <;> fin_cases x <;> rfl
  have E (a c d : Bool) : a = c ∨ a = d ∨ c = d := by cases a <;> cases c <;> cases d <;> simp
  simp only [eq]
  let F (a c d : Bool) := cube g ![b 0,b 1,a,c,d]
  change _ * (F (b 2) (b 3) (b 4) + F (b 3) (b 4) (b 2) + F (b 4) (b 2) (b 3)) =
         _ * (F (b 2) (b 4) (b 3) + F (b 3) (b 2) (b 4) + F (b 4) (b 3) (b 2))
  rcases E (b 2) (b 3) (b 4) with h|h|h <;> rw [h] <;> ring

#print axioms six
#print axioms alternating
end Ternary

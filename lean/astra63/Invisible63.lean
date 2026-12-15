import Orbit63
noncomputable section
namespace Ternary

private lemma hit_turn (x : X) (i : I) (σ : Perm) :
    hit i (x ∘ σ) = hit (σ i) x := by
  unfold hit
  rw [show (∑ j, (x ∘ σ) j) = ∑ j, x j from Equiv.sum_comp σ x]
  rfl

theorem hit_line (i k : I) (x : X) : line (hit i) k x = 1 := by
  let c := ∑ j ∈ Finset.univ.erase k, x j
  have E (a : T) : (∑ j, Function.update x k a j) = a + c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have one (u : T) : (∑ a : T, if a + u + a = 0 then (1:ℝ) else 0) = 1 := by
    fin_cases u <;> norm_num <;> decide
  have two (u v : T) : (∑ a : T, if a + u + v = 0 then (1:ℝ) else 0) = 1 := by
    fin_cases u <;> fin_cases v <;> norm_num <;> decide
  simp only [line,hit,E]
  by_cases h : i = k
  · subst i
    simpa only [Function.update_self] using one c
  · simp only [Function.update_of_ne h]
    exact two _ _

private lemma move (i : I) (g : Table) (σ : Perm) :
    score (hit (σ i)) (reorder g σ) = score (hit i) g := by
  unfold score
  refine Fintype.sum_equiv (turn σ) _ _ ?_
  intro x
  change _ = hit i (x ∘ σ) * g (x ∘ σ)
  rw [hit_turn]
  rfl

theorem transitive (g : Table) (hg : cyclic g) (σ : Perm) (u v : I) :
    score (hit u) (reorder g σ) = score (hit v) (reorder g σ) := by
  have h (i : I) : score (hit i) (reorder g σ) = score (hit 0) g := by
    let j := σ.symm i
    have H := move 0 g (shift j)
    rw [show shift j 0 = j from zero_add j, show reorder g (shift j) = g from funext (hg j)] at H
    exact (by simpa only [j,Equiv.apply_symm_apply] using (move j g σ).trans H)
  exact (h u).trans (h v).symm

theorem score_model (t : ℝ) (g : Table) :
    score (model t) g =
      score flat g + t / 243 * (score (hit 0) g - score (hit 1) g) := by
  unfold score
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by unfold model flat; ring

theorem invisible : Invisible := by
  intro t ht hu
  have blind (g : Table) (hg : cyclic g) (σ : Perm) :
      score (model t) (reorder g σ) = score flat (reorder g σ) := by
    rw [score_model, transitive g hg σ 0 1, sub_self,mul_zero,add_zero]
  refine ⟨?_,?_,?_,?_,blind⟩
  · intro x
    unfold model hit
    split_ifs <;> linarith
  · have H := blind (fun _ => 1) (fun _ _ => rfl) (Equiv.refl I)
    norm_num [score,reorder,flat,Fintype.card_fun,I,T,X] at H
    exact H
  · intro h
    have H := congrFun h ![0,1,2,0,0]
    change (1 + t * ((1:ℝ) - 0))/243 = 1/243 at H
    linarith
  · intro i x
    simp only [line,model,← Finset.sum_div,Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    have h := hit_line 0 i x
    have e := hit_line 1 i x
    unfold line at h e
    rw [h,e]
    norm_num [T]

#print axioms hit_line
#print axioms transitive
#print axioms score_model
#print axioms invisible
end Ternary

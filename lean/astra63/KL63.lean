import Invisible63
noncomputable section
namespace Ternary
open Real

private def wins (i j : I) (x : X) : Prop :=
  (∑ k, x k) + x i = 0 ∧ (∑ k, x k) + x j ≠ 0
private instance (i j : I) (x : X) : Decidable (wins i j x) := by unfold wins; infer_instance

set_option maxHeartbeats 1500000 in
private lemma count : (Finset.univ.filter (wins 0 1)).card = 54 ∧
    (Finset.univ.filter (wins 1 0)).card = 54 := by decide

private lemma strict (z : ℝ) (hz : 0 < z) (hne : z ≠ 1) : z-1 < z * log z := by
  have E := log_lt_sub_one_of_pos (inv_pos.mpr hz) (by simpa using hne)
  rw [log_inv] at E
  have D := mul_lt_mul_of_pos_left E hz
  rw [mul_sub,mul_inv_cancel₀ hz.ne'] at D
  linarith

theorem divergence : Divergence := by
  intro t ht hu
  let f (z : ℝ) := z * log z / 243
  have E (x : X) : model t x * log (model t x / flat x) =
      (if wins 0 1 x then f (1+t) else 0) + (if wins 1 0 x then f (1-t) else 0) := by
    unfold wins model flat hit
    by_cases h : (∑ k, x k) + x 0 = 0 <;> by_cases e : (∑ k, x k) + x 1 = 0 <;>
      simp [h,e,f, sub_eq_add_neg] <;> ring
  have F : kl (model t) flat = (2/9)*((1+t)*log (1+t)+(1-t)*log (1-t)) := by
    simp only [kl,E,Finset.sum_add_distrib,← Finset.sum_filter,
      Finset.sum_const,count.1,count.2,nsmul_eq_mul,f]
    ring
  refine ⟨F,?_⟩
  rw [F]
  linarith only [strict (1+t) (by linarith) (by linarith), strict (1-t) (by linarith) (by linarith)]

#print axioms divergence
end Ternary

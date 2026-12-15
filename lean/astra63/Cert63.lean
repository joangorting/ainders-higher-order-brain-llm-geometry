import CertGoal63
noncomputable section
namespace Ternary
open Real

private lemma embed_inj : Function.Injective emb := by
  intro b c e
  have E := basis_at b c
  rw [← e,basis_at] at E
  by_contra h
  simp [h] at E

private lemma part (p : Table) (hp : law p) : ∑ b, p (emb b) ≤ 1 := by
  rw [← Finset.sum_image (f := p) (embed_inj.injOn), ← hp.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hp.1 x)

theorem divergence_nonneg (p q : Table) (hp : law p) (hq : law q) (h : ∀ x, 0 < q x) :
    0 ≤ kl p q := by
  have e : (0:ℝ) = ∑ x, (p x - q x) := by
    rw [Finset.sum_sub_distrib,hp.2,hq.2,sub_self]
  rw [e]
  apply Finset.sum_le_sum
  intro x _
  rcases (hp.1 x).eq_or_lt with he|he
  · rw [← he,zero_mul]; linarith [h x]
  have E := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos he (h x))) he.le
  rwa [inv_div,mul_sub,mul_one,mul_div_cancel₀ _ he.ne'] at E

theorem kl_entropy (p q : Table) (hp : law p) (h : ∀ x, 0 < q x) :
    kl p q = -entropy p - score p (log ∘ q) := by
  unfold entropy score kl
  rw [neg_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases (hp.1 x).eq_or_lt with he|he
  · simp [← he]
  rw [log_div he.ne' (h x).ne',mul_sub]
  rfl

theorem certificate : Certificate := by
  intro p y q hp hy hq h hr ε he hε
  have E : score (p-y) (log ∘ q) ≤ 2 * ε := by
    rw [expand_score hr]
    calc
      _ ≤ ∑ b, (p (emb b) + y (emb b)) * ε := by
        apply Finset.sum_le_sum
        intro b _
        simp only [Pi.sub_apply]
        have a := hp.1 (emb b)
        have u := hy.1 (emb b)
        rcases abs_le.mp (hε b) with ⟨hl,hu⟩
        nlinarith
      _ ≤ _ := by
        rw [← Finset.sum_mul,Finset.sum_add_distrib]
        apply mul_le_mul_of_nonneg_right _ he
        linarith [part p hp,part y hy]
  have C : score (p-y) (log ∘ q) = score p (log ∘ q) - score y (log ∘ q) := by
    simp only [score, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  linarith only [C,E,divergence_nonneg y q hy hq h,kl_entropy p q hp h,kl_entropy y q hy h]

#print axioms divergence_nonneg
#print axioms kl_entropy
#print axioms certificate
end Ternary

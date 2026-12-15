import Spread64
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
noncomputable section
namespace Axes
open Finset Real Set
variable {n : ℕ}

private lemma quad (r q : Table n) (h : ∀ x, 0 < q x) (t : ∑ x, q x = 1) :
    oneNorm r ^ 2 ≤ ∑ x, r x * (r x / q x) := by
  let L := oneNorm r
  have B (x) : 2*L*|r x| - L^2 * q x ≤ r x * (r x / q x) := by
    rw [← mul_div_assoc,le_div_iff₀ (h x)]
    nlinarith [sq_nonneg (|r x| - L * q x), sq_abs (r x)]
  have U := sum_le_sum (s := Finset.univ) fun x _ => B x
  rw [sum_sub_distrib,← mul_sum,← mul_sum,t] at U
  change 2*L*L - L^2 * 1 ≤ _ at U
  change L^2 ≤ _
  linarith

private lemma convex_step (p q : Table n) (hp : prob p) (hq : prob q)
    (h : ∀ x, 0 < q x) :
    oneNorm (p-q)^2 ≤ 2 * (-H p + H q - dot (p-q) (log ∘ q)) := by
  let r := p-q
  let L := oneNorm r ^ 2
  let a (x) (t : ℝ) := q x + t * r x
  let F (t : ℝ) := ∑ x, a x t * log (a x t)
  let G (t : ℝ) := ∑ x, r x * log (a x t)
  let J (t : ℝ) := ∑ x, r x * (r x / a x t)
  have Z : ∑ x, r x = 0 := by simp [r,sum_sub_distrib,hp.2,hq.2]
  have pos (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) (x) : 0 < a x t := by
    simp only [a,r,Pi.sub_apply]
    nlinarith [mul_pos (sub_pos.mpr ht.2) (h x),mul_nonneg ht.1 (hp.1 x)]
  have mass (t : ℝ) : ∑ x, a x t = 1 := by simp [a,sum_add_distrib,← mul_sum,Z,hq.2]
  have da (t : ℝ) (x) : HasDerivAt (a x) (r x) t := by
    simpa [a] using (((hasDerivAt_id' t).mul_const (r x)).const_add (q x))
  have dg (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : HasDerivAt G (J t) t := by
    exact HasDerivAt.fun_sum fun x _ => ((da t x).log (pos t ht x).ne').const_mul (r x)
  have df (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : HasDerivAt F (G t) t := by
    have B : G t = ∑ x, (r x * log (a x t) + a x t * (r x / a x t)) := by
      simp only [sum_add_distrib, mul_div_cancel₀ _ (pos t ht _).ne',Z,add_zero,G]
    rw [B]
    exact HasDerivAt.fun_sum fun x _ => (da t x).mul ((da t x).log (pos t ht x).ne')
  have mg : MonotoneOn (fun t => G t - t * L) (Ico (0:ℝ) 1) := by
    have D (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
        HasDerivAt (fun t => G t - t * L) (J t - L) t := by
      simpa using (dg t ht).fun_sub ((hasDerivAt_id' t).mul_const L)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => J t - L)
      (convex_Ico _ _) (fun t ht => (D t ht).continuousAt.continuousWithinAt)
      (fun t ht => (D t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact sub_nonneg.mpr (quad r (fun x => a x t) (pos t (interior_subset ht)) (mass t))
  have mf : MonotoneOn (fun t => F t - t * G 0 - (t*t)*(L/2)) (Icc (0:ℝ) 1) := by
    have C : Continuous F := by
      apply continuous_finsetSum
      intro x _
      exact continuous_mul_log.comp (show Continuous (a x) by unfold a; fun_prop)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => G t - G 0 - t * L)
      (convex_Icc _ _) (by fun_prop) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have A := hasDerivAt_id' t
      have B := ((df t (Ioo_subset_Ico_self ht)).sub (A.mul_const (G 0))).sub
        ((A.mul A).mul_const (L/2))
      convert B.hasDerivWithinAt using 1
      ring
    · intro t ht
      rw [interior_Icc] at ht
      have E := mg (show (0:ℝ) ∈ Set.Ico 0 1 by simp) (Ioo_subset_Ico_self ht) ht.1.le
      linarith
  have E := mf (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (show (1:ℝ) ∈ Set.Icc 0 1 by simp) zero_le_one
  have U : F 1 = -H p := by simp [F,H,dot,a,r]
  have V : F 0 = -H q := by simp [F,H,dot,a]
  have W : G 0 = dot (p-q) (log ∘ q) := by simp [G,dot,a,r]
  simp only [U,V,W] at E
  change L ≤ _
  linarith

theorem finite_kl (p q : Table n) (hp : prob p) (hq : prob q)
    (h : ∀ x, 0 < q x) : oneNorm (p-q)^2 ≤ 2 * kl p q := by
  have B : -H p + H q - dot (p-q) (log ∘ q) = kl p q := by
    simp only [H,dot,neg_neg,kl,Function.comp_apply,Pi.sub_apply,← sub_eq_add_neg,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases (hp.1 x).eq_or_lt with he|he
    · rw [← he]; ring
    rw [log_div he.ne' (h x).ne']; ring
  rw [← B]
  exact convex_step p q hp hq h

theorem strong : Strong := by
  intro k p q hp hq h hr
  exact le_trans (spread k _ hr) (finite_kl p q hp hq h)

theorem regret : Regret := by
  intro k y F L hy hf h hr hl
  have B : dot (y-F) L = dot (y-F) (log ∘ F) := by
    apply mul_left_cancel₀ (show (2:ℝ)^k ≠ 0 by positivity)
    rw [← dot_sum _ L hr, ← dot_sum _ (log ∘ F) hr]
    simp only [hl]
  have A := le_trans (spread k _ hr) (convex_step y F hy hf h)
  rw [← B] at A
  have C : 0 ≤ ((2:ℝ)^k)^2 * dot (y-F) (y-F) + 2 * 2^k * dot (y-F) L + dot L L := by
    simp only [dot, mul_sum, ← sum_add_distrib]
    apply sum_nonneg
    intro x _
    nlinarith only [sq_nonneg ((2:ℝ)^k * (y-F) x + L x)]
  linarith only [C,mul_le_mul_of_nonneg_left A (show (0:ℝ) ≤ 2^k by positivity)]

theorem stability : Stability := by
  intro k y F L hy hf h hr hl he
  have B : dot (y-F) L = dot (y-F) (log ∘ F) := by
    apply mul_left_cancel₀ (show (2:ℝ)^k ≠ 0 by positivity)
    rw [← dot_sum _ L hr, ← dot_sum _ (log ∘ F) hr]
    simp only [hl]
  have A := le_trans (spread k _ hr) (convex_step y F hy hf h)
  rw [← B] at A
  have C : 0 ≤ ((2:ℝ)^k)^2 * dot (y-F) (y-F) + 4 * 2^k * dot (y-F) L + 4 * dot L L := by
    simp only [dot, mul_sum, ← sum_add_distrib]
    apply sum_nonneg
    intro x _
    nlinarith only [sq_nonneg ((2:ℝ)^k * (y-F) x + 2 * L x)]
  have B' : (0:ℝ) ≤ 2^k := by positivity
  linarith only [C,mul_le_mul_of_nonneg_left A B', mul_le_mul_of_nonneg_left he B']

#print axioms finite_kl
#print axioms strong
#print axioms regret
#print axioms stability
end Axes

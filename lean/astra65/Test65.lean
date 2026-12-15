import TestGoal65
noncomputable section
namespace Bags
open Finset Real
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem gibbs (p q : X → ℝ) (hp : law p) (hq : law q) (pos : ∀ x, 0 < q x) :
    dot p (log ∘ q) ≤ -entropy p := by
  have term (x) : p x * log (q x) - p x * log (p x) ≤ q x - p x := by
    rcases (hp.1 x).eq_or_lt with h|h
    · rw [← h]
      simpa using (pos x).le
    · have hq' := pos x
      have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq' h)) h.le
      rw [log_div hq'.ne' h.ne',mul_sub,mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at h1
      exact h1
  have E := sum_le_sum (s:=univ) fun x _ => term x
  rw [sum_sub_distrib,sum_sub_distrib,hq.2,hp.2,sub_self] at E
  simpa only [entropy,neg_neg,dot,Function.comp_apply] using sub_nonpos.mp E

theorem jensen (p r : X → ℝ) (hp : law p) (hr : ∀ x, 0 < r x) :
    exp (dot p (log ∘ r)) ≤ dot p r := by
  let m := dot p (log ∘ r)
  have term (x) : p x * (log (r x) - m + 1) ≤ p x * r x / exp m := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hp.1 x)
    exact (add_one_le_exp _).trans_eq (by rw [exp_sub, exp_log (hr x)])
  have E := sum_le_sum (s:=univ) fun x _ => term x
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,
    hp.2,one_mul,← sum_div] at E
  change m - m + 1 ≤ dot p r / exp m at E
  rw [sub_self,zero_add,le_div_iff₀ (exp_pos m),one_mul] at E
  exact E

omit [Fintype Y] in
private lemma sum_dot (a : Fin n → Y → X → ℝ) (y : Fin n → Y) (g : X → ℝ) :
    dot (mass a y) g = ∑ i, dot (a i (y i)) g := by
  simp only [dot,mass,sum_mul]
  rw [sum_comm]

omit [Fintype Y] in
theorem pointwise (a : Fin n → Y → X → ℝ) (q r : X → ℝ)
    (W : (X → ℝ) → Prop) (F : (Fin n → Y) → X → ℝ)
    (ha : ∀ i y, law (a i y)) (hq : law q) (pq : ∀ x, 0 < q x)
    (hw : W (log ∘ q)) (pr : ∀ x, 0 < r x) (hf : agrees W a F)
    (y : Fin n → Y) :
    score a F r y ≤ ∏ i, dot (a i (y i)) (r/q) := by
  have pos (x) : 0 < (r/q) x := div_pos (pr x) (pq x)
  refine le_trans (b := exp (dot (mass a y) (log ∘ (r/q)))) ?_ ?_
  · apply exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left (gibbs (F y) q (hf y).1 hq pq)
        (Nat.cast_nonneg (α:=ℝ) n)
    rw [← (hf y).2 _ hw,mul_neg] at H
    have D : dot (mass a y) (log ∘ (r/q)) =
        dot (mass a y) (log ∘ r) - dot (mass a y) (log ∘ q) := by
      simp only [dot,Function.comp_apply,Pi.div_apply,log_div (pr _).ne' (pq _).ne',
        mul_sub,sum_sub_distrib]
    rw [D]
    linarith
  · rw [sum_dot,exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ =>
      jensen _ _ (ha i (y i)) pos

theorem budget (p : Fin n → Y → ℝ) (a : Fin n → Y → X → ℝ) (q r : X → ℝ)
    (h : pooled p a q) (pq : ∀ x, 0 < q x) (hr : law r) :
    (∑ i, ∑ y, p i y * dot (a i y) (r/q)) = n := by
  have E (i) : (∑ y, p i y * dot (a i y) (r/q)) =
      ∑ x, (∑ y, p i y * a i y x) * (r x / q x) := by
    simp only [dot,mul_sum,Pi.div_apply,sum_mul,mul_assoc]
    rw [sum_comm]
  simp only [E]
  rw [sum_comm]
  unfold pooled at h
  simp only [← sum_mul, h, mul_assoc, mul_div_cancel₀ _ (pq _).ne',← mul_sum, hr.2,mul_one]

theorem valid : Valid := by
  intro X Y _ _ n p a q r W F hp ha hq pq h hw hr pr hf
  let b (i : Fin n) (y : Y) := p i y * dot (a i y) (r/q)
  let c (i : Fin n) := ∑ y, b i y
  have pos (i y) : 0 ≤ b i y := by
    apply mul_nonneg ((hp i).1 y)
    exact sum_nonneg fun x _ => mul_nonneg ((ha i y).1 x) (div_pos (pr x) (pq x)).le
  calc
    _ ≤ ∑ y : Fin n → Y, ∏ i, b i (y i) := by
      refine sum_le_sum fun y _ => ?_
      unfold b
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (pointwise a q r W F ha hq pq hw pr hf y)
        (prod_nonneg fun i _ => (hp i).1 _)
    _ = ∏ i, c i := (Fintype.prod_sum b).symm
    _ ≤ ∏ i, exp (c i - 1) := by
      apply prod_le_prod₀ (fun i _ => sum_nonneg fun y _ => pos i y)
      intro i _
      simpa using add_one_le_exp (c i - 1)
    _ = 1 := by
      have L : ∑ i, c i = n := budget p a q r h pq hr
      rw [← exp_sum,sum_sub_distrib,L]
      simp

theorem threshold : Threshold := by
  intro Z _ p e hp he H t ht
  rw [le_div_iff₀ ht,sum_mul]
  refine le_trans (sum_le_sum ?_) H
  intro z _
  split
  · exact mul_le_mul_of_nonneg_left (by assumption) (hp z)
  · rw [zero_mul]; exact mul_nonneg (hp z) (he z)

theorem ceiling : Ceiling := by
  intro X Y _ n a F r P y hP h hr pr
  apply exp_le_exp.mpr
  have D : dot (mass a y) (log ∘ r) = n * dot P (log ∘ r) := by
    simp only [dot,h,mul_assoc,mul_sum]
  rw [D]
  linarith [mul_le_mul_of_nonneg_left (gibbs P r hP hr pr) (Nat.cast_nonneg (α:=ℝ) n)]

#print axioms gibbs
#print axioms jensen
#print axioms pointwise
#print axioms budget
#print axioms valid
#print axioms threshold
#print axioms ceiling
end Bags

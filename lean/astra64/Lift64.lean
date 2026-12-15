import Goal64
noncomputable section
namespace Axes
open Finset
variable {n : ℕ}

private def code (a : T) : ℝ := (if a = 2 then 1 else 0) - (if a = 0 then 1 else 0)
private def mag (p : ℝ) (b : Bool) : ℝ := if b then (2-p)/p else 1/2
private def mass (p : ℝ) (b : Bool) : ℝ :=
  if b then p^2/(4-3*p) else p - p^2/(4-3*p)

private lemma facts {p : ℝ} (h : 0 < p) (e : p ≤ 1) :
    (∀ b, 0 ≤ mass p b) ∧ (∀ b, 1/2 ≤ mag p b) ∧
    (∑ b, mass p b) = p ∧ (∑ b, mass p b * mag p b) = p ∧
    (∑ b, mass p b * mag p b * mag p b) = 1 := by
  have H : 0 < 4 - 3*p := by linarith
  have E := div_mul_cancel₀ (p^2) H.ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b
    cases b
    · simp only [mass, Bool.false_eq_true, ↓reduceIte,sub_nonneg]
      apply (div_le_iff₀ H).mpr
      nlinarith
    · simp only [mass,↓reduceIte]
      positivity
  · intro b
    cases b
    · exact le_rfl
    · exact (le_div_iff₀ h).mpr (by linarith)
  · simp [mass]
  · simp [mass,mag]; generalize p^2/(4-3*p) = q at E ⊢
    field_simp
    nlinarith [congrArg (fun z => z*p) E]
  · simp [mass,mag]; generalize p^2/(4-3*p) = q at E ⊢
    field_simp
    nlinarith [congrArg (fun z => z*p) E]

private lemma cancel (p : Table n) (hp : balanced p) (i : Fin n) :
    (∑ x, p x * code (x i)) = 0 := by
  simp only [code,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,hp.2.2,sub_self]

private def sq (i : Fin n) := ∑ x : X n, code (x i) * code (x i)
private lemma sq_pos (i : Fin n) : 0 < sq i := by
  refine sum_pos' (fun x _ => mul_self_nonneg _) ⟨fun _ => 0,mem_univ _,?_⟩
  norm_num [code]

private lemma cross (i j : Fin n) (h : i ≠ j) :
    (∑ x : X n, code (x i) * code (x j)) = 0 := by
  let f (x : X n) := Function.update x i (2 - x i)
  have R (u : T) : 2 - (2-u) = u := by abel
  have E : Function.Involutive f := by
    intro x
    simp [f,R]
  have C (u : T) : code (2-u) = -code u := by fin_cases u <;> norm_num [code]
  let g (x : X n) := code (x i) * code (x j)
  have A (x : X n) : g (f x) = -g x := by simp [g,f,Function.update_of_ne (Ne.symm h),C]
  have U := Equiv.sum_comp E.toPerm g
  change (∑ x, g (f x)) = ∑ x, g x at U
  simp only [A,sum_neg_distrib] at U
  change (∑ x, g x) = 0
  linarith

private lemma reads {a z : ℝ} (h : 0 < a) (e : 1/2 ≤ z) (u : T) :
    bin (a/4) (z * a * code u) = u := by
  have H : a/2 ≤ z*a := by nlinarith
  have P : a/4 < z*a := by linarith
  have Q : 0 < a/4 := by linarith
  fin_cases u
  · rw [bin,ite_eq_left]; · rfl
    norm_num [code]; linarith
  · rw [bin,ite_eq_right,ite_eq_right]; · rfl
    all_goals (norm_num [code]; linarith)
  · rw [bin,ite_eq_right,ite_eq_left]; · rfl
    all_goals (norm_num [code]; linarith)

theorem lift : Lift := by
  intro k p hp d hd
  have H (x : X k) := facts (hp.1 x)
    (show p x ≤ 1 by
      rw [← hp.2.1]
      exact single_le_sum (f := p) (fun z _ => (hp.1 z).le) (mem_univ x))
  let a (i : Fin k) := Real.sqrt (d i / sq i)
  have A (i) : 0 < a i := Real.sqrt_pos.mpr (div_pos (hd i) (sq_pos i))
  refine ⟨fun x => mass (p x), fun x b i => mag (p x) b * a i * code (x i),
    fun i => a i / 4, fun i => by have := A i; positivity, fun x => (H x).1,
    fun x => (H x).2.2.1, fun x b i => reads (A i) ((H x).2.1 b) _, ?_,?_⟩
  · intro i
    have L (x : X k) : (∑ b, mass (p x) b * (mag (p x) b * a i * code (x i))) =
        (p x * code (x i)) * a i := by
      conv_rhs => rw [← (H x).2.2.2.1, sum_mul,sum_mul]
      exact sum_congr rfl fun b _ => by ring
    simp only [L,← sum_mul,cancel p hp,zero_mul]
  · intro i j
    have L (x : X k) : (∑ b, mass (p x) b * (mag (p x) b * a i * code (x i)) *
        (mag (p x) b * a j * code (x j))) = code (x i) * code (x j) * (a i * a j) := by
      conv_rhs => rw [← one_mul (code (x i)),← (H x).2.2.2.2,sum_mul,sum_mul,sum_mul]
      exact sum_congr rfl fun b _ => by ring
    simp only [L,← sum_mul]
    split_ifs with h
    · subst j
      change sq i * (a i * a i) = d i
      rw [← pow_two, show a i ^ 2 = d i / Axes.sq i from
        Real.sq_sqrt (div_pos (hd i) (sq_pos i)).le, mul_div_cancel₀ _ (sq_pos i).ne']
    · rw [cross i j h,zero_mul]

#print axioms lift
end Axes

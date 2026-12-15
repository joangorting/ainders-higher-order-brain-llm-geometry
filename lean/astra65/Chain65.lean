import ChainGoal65
import Lag65
noncomputable section
namespace Ghost
open Finset

theorem stationary (w : S → ℝ) (hw : Bags.law w) : Bags.law (π w) := by
  constructor
  · intro h
    exact mul_nonneg (hw.1 _) (by split <;> norm_num)
  · rw [Fintype.sum_prod_type]
    have E (s) : ∑ b, π w (s,b) = w s := by simp [π]; ring
    simp only [E,hw.2]

theorem chain : Chain := by
  intro w hw a ha hb
  have H := stationary w hw
  refine ⟨H,?_,?_,?_⟩
  · intro h
    constructor
    · intro k
      exact add_nonneg (by split <;> simp [ha]) (mul_nonneg (sub_nonneg.mpr hb) (H.1 k))
    · simp [step,sum_add_distrib,← mul_sum,H.2]
  · intro k
    simp [step,mul_add,mul_ite,sum_add_distrib,← sum_mul,H.2]
    ring
  · intro n h k
    induction n generalizing k with
    | zero => simp [iter,step]
    | succ n ih =>
      simp only [iter]
      have E : (∑ j, step w (a^n) h j) = 1 := by
        simp [step,sum_add_distrib,← mul_sum,H.2]
      have D (j) : iter w a n h j * step w a j k =
          (if k = j then step w (a^n) h j * a else 0)
          + step w (a^n) h j * ((1-a)*π w k) := by
        rw [ih]
        unfold step
        simp only [mul_add,mul_ite,mul_zero]
      rw [sum_congr rfl fun j _ => D j,sum_add_distrib,← sum_mul,E]
      simp only [sum_ite_eq,mem_univ,ite_true,step,pow_succ]
      split <;> ring

theorem marginal (w : S → ℝ) (hw : Bags.law w) (x : X) :
    ∑ h, π w h * emit h x = u x := by
  have E (s) : ∑ b, π w (s,b) * emit (s,b) x = w s * u x := by
    rw [← one s x]
    simp [π]
    ring
  rw [Fintype.sum_prod_type]
  simp only [E,← sum_mul,hw.2,one_mul]

private lemma joint_eq (w : S → ℝ) (hw : Bags.law w) (a : ℝ) (x y : X) :
    (∑ h, ∑ k, π w h * step w a h k * emit h x * emit k y) =
      ∑ s, w s * joint s a x y := by
  let f (h) := π w h * a * emit h x * emit h y + (1-a) * (π w h * emit h x) * u y
  have E (h) : (∑ k, π w h * step w a h k * emit h x * emit k y) = f h := by
    have D (k) : π w h * step w a h k * emit h x * emit k y =
        (if k = h then π w h * a * emit h x * emit h y else 0) +
        ((1-a)*(π w h * emit h x)) * (π w k * emit k y) := by
      unfold step
      split
      · subst k; ring
      · ring
    rw [sum_congr rfl fun k _ => D k,sum_add_distrib,← mul_sum,marginal w hw]
    simp [f]
  simp only [E]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have L := one s x
  simp [f,π,joint]
  linear_combination ((1-a)*w s*u y)*L

theorem two : Two := by
  intro w hw a ha hb n
  have H := (chain w hw a ha hb).2.2.2 n
  simp only [H,joint_eq w hw]
  simp only [sum_mul,mul_assoc]
  have E (x) : (∑ y, ∑ s, w s * (joint s (a^n) x y * K x y)) =
      ∑ s, w s * (∑ y, joint s (a^n) x y * K x y) := by
    rw [sum_comm]
    simp only [mul_sum]
  simp only [E]
  rw [sum_comm]
  have F (s) := lag s (a^n)
  simp only [← mul_sum,F,← sum_mul,hw.2,one_mul]

#print axioms stationary
#print axioms chain
#print axioms marginal
#print axioms two
end Ghost

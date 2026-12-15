import BoundGoal64
import Sign64
noncomputable section
namespace Axes
open Finset
variable {n : ℕ}

private def test (x : X n) : Table n := fun y => ∏ i, if y i = x i then 1 else -1

private lemma calc_test (m : S n) (x : X n) : dot (φ m) (test x) = 2^n * φ m x := by
  have E (u : Bool) (a : T) : (∑ b : T, coord u b * (if b=a then 1 else -1)) =
      2 * coord u a := by cases u <;> fin_cases a <;> norm_num [Fin.sum_univ_succ,coord]
  simp only [dot,φ,test,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : T) => coord (m i) b * (if b=x i then 1 else -1))]
  simp only [E,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem max_cell (r : Table n) (hr : interaction r) (x : X n) :
    2^n * |r x| ≤ oneNorm r := by
  have E : 2^n * r x = dot r (test x) := by
    apply mul_left_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity)
    rw [← dot_sum r (test x) hr,← expansion r hr x,mul_sum]
    exact sum_congr rfl fun m _ => by rw [calc_test]; ring
  rw [← abs_of_pos (show (0:ℝ)<2^n by positivity),← abs_mul,E]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro y _
  have M (a b : T) : |(if a=b then (1:ℝ) else -1)| = 1 := by split <;> norm_num
  simp only [test,abs_mul,Finset.abs_prod,M,prod_const_one,mul_one,le_refl]

theorem spread : Spread := by
  intro k r hr
  rw [dot,mul_sum,pow_two,oneNorm,sum_mul]
  exact sum_le_sum fun x _ => by
    rw [← abs_mul_abs_self (r x),← mul_assoc,mul_comm |r x| (∑ x, |r x|)]
    exact mul_le_mul_of_nonneg_right (max_cell r hr x) (abs_nonneg _)

#print axioms max_cell
#print axioms spread
end Axes

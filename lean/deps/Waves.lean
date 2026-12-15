import Independence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace FiveProof
open Real Filter Topology

def wave (a x : ℝ) := exp (a*x)
def X (q x : ℝ) := q^2 * (wave 0 x + wave (4+√160) x + wave 8 x + wave 18 x +
  wave (4+√160) x + wave (-4+√160) x)
def Y (q x : ℝ) := q^2 * (wave (10+√160) x + wave 14 x + wave 6 x + wave (2+√160) x +
  wave (-8+√160) x + wave 6 x)

theorem analytic_wave (a x : ℝ) : AnalyticAt ℝ (wave a) x :=
  (analyticAt_const (v := a) |>.fun_mul analyticAt_id).rexp

theorem analytic_X (q x : ℝ) : AnalyticAt ℝ (X q) x := by
  unfold X
  apply AnalyticAt.fun_mul analyticAt_const
  repeat' first | apply AnalyticAt.fun_add | exact analytic_wave _ _

theorem analytic_Y (q x : ℝ) : AnalyticAt ℝ (Y q) x := by
  unfold Y
  apply AnalyticAt.fun_mul analyticAt_const
  repeat' first | apply AnalyticAt.fun_add | exact analytic_wave _ _

theorem decay {a b : ℝ} (h : a < b) :
    Tendsto (fun x => wave a x * exp (-b*x)) atTop (𝓝 0) := by
  simp only [wave,← exp_add,← add_mul,← sub_eq_add_neg]
  exact vanish h

theorem leading (a : ℝ) : Tendsto (fun x => wave a x * exp (-a*x)) atTop (𝓝 1) := by
  simp only [wave,← exp_add,← add_mul,add_neg_cancel,zero_mul,exp_zero]
  exact tendsto_const_nhds

theorem bounds : 12 < √160 ∧ √160 < 13 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem limit_X (q : ℝ) :
    Tendsto (fun x => X q x * exp (-18*x)) atTop (𝓝 (q^2)) := by
  have a := decay (show (0:ℝ) < 18 by norm_num)
  have b := decay (show 4+√160 < 18 by linarith [bounds.2])
  have c := decay (show (8:ℝ) < 18 by norm_num)
  have f := decay (show -4+√160 < 18 by linarith [bounds.2])
  have e := ((((a.add b).add c).add (leading 18)).add b).add f
  simp only [X,mul_assoc,add_mul]
  simpa only [zero_add,add_zero,mul_one] using e.const_mul (q^2)

theorem limit_Y (q : ℝ) :
    Tendsto (fun x => Y q x * exp (-(10+√160)*x)) atTop (𝓝 (q^2)) := by
  have b := decay (show 14 < 10+√160 by linarith [bounds.1])
  have c := decay (show 6 < 10+√160 by linarith [bounds.1])
  have d := decay (show 2+√160 < 10+√160 by linarith)
  have f := decay (show -8+√160 < 10+√160 by linarith)
  have e := (((((leading (10+√160)).add b).add c).add d).add f).add c
  simp only [Y,mul_assoc,add_mul]
  simpa only [add_zero,mul_one] using e.const_mul (q^2)

theorem no_relation {q L : ℝ} (hq : 0 < q) (hl : 0 < L)
    (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ)
    (h : ∀ x, 0 ≤ x → x ≤ L → ∑ i ∈ A, c i * X q x ^ i.1 * Y q x ^ i.2 = 0) :
    ∀ i ∈ A, c i = 0 :=
  independent distinguish (pow_ne_zero _ hq.ne') (pow_ne_zero _ hq.ne') (limit_X q) (limit_Y q)
    A c (continue_zero (analytic_sum (analytic_X q) (analytic_Y q) A c) hl h)

end FiveProof
#print axioms FiveProof.analytic_wave
#print axioms FiveProof.analytic_X
#print axioms FiveProof.analytic_Y
#print axioms FiveProof.decay
#print axioms FiveProof.leading
#print axioms FiveProof.bounds
#print axioms FiveProof.limit_X
#print axioms FiveProof.limit_Y
#print axioms FiveProof.no_relation

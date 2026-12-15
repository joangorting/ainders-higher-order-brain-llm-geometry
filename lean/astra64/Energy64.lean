import Sign64
noncomputable section
namespace Axes
open Finset
variable {n : ℕ}

theorem gram (m b : S n) :
    dot (φ m) (φ b) = if m = b then ∏ i, (if m i then (2:ℝ) else 6) else 0 := by
  have E (u v : Bool) : (∑ a : T, coord u a * coord v a) =
      if u=v then (if u then (2:ℝ) else 6) else 0 := by
    cases u <;> cases v <;> norm_num [Fin.sum_univ_succ,coord]
  simp only [dot,φ,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : T) => coord (m i) a * coord (b i) a)]
  simp only [E,prod_ite_zero]
  simp [funext_iff]

theorem coefficient (r : Table n) (hr : interaction r) (m : S n) :
    walsh (r ∘ extreme) m * dot (φ m) (φ m) = 2^n * dot (φ m) r := by
  have E := dot_sum r (φ m) hr
  simp only [gram,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte] at E
  have F : dot (φ m) r = dot r (φ m) := by simp [dot,mul_comm]
  rw [F,gram,ite_eq_left rfl,E]

theorem energy : Energy := by
  intro k r g hr hg
  simp only [diagonal k r g hr,mul_div_cancel_right₀ _ (hg _)]
  rw [pow_two ((2:ℝ)^k),mul_assoc,← dot_sum r r hr,mul_sum]
  exact sum_congr rfl fun m _ => by
    rw [pow_two,mul_assoc,coefficient r hr]
    ring

#print axioms gram
#print axioms coefficient
#print axioms energy
end Axes

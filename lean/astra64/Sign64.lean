import Basis64
noncomputable section
namespace Axes
open Finset
variable {n : ℕ}

private lemma turns (s : S n) : Function.Involutive (orient s) := by
  intro x
  funext i
  simp only [orient,rev]
  cases s i <;> simp

private lemma eigen (m s : S n) (x : X n) :
    φ m (orient s x) = χ m s * φ m x := by
  have E (u v : Bool) (a : T) : coord u (rev v a) = char1 u v * coord u a := by
    cases u <;> cases v <;> fin_cases a <;> norm_num [coord,rev,char1]
  simp only [φ,χ,orient,E,prod_mul_distrib]

private lemma shift_dot (m s : S n) (g : Table n) :
    dot (φ m) (g ∘ orient s) = χ m s * dot (φ m) g := by
  unfold dot
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (turns s).toPerm _ _ fun x => ?_
  change χ m s * (φ m x * g x) = φ m (orient s x) * g (orient s (orient s x))
  rw [turns s x,eigen,mul_assoc]

theorem dot_sum (r g : Table n) (hr : interaction r) :
    (∑ m, walsh (r ∘ extreme) m * dot (φ m) g) = 2^n * dot r g := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc,← expansion r hr,sum_mul]; simp [mul_assoc]

theorem diagonal : Diagonal := by
  intro k r g hr m
  let f (b : S k) := walsh (r ∘ extreme) b * dot (φ b) g
  have E (s : S k) : walsh f s = 2^k * Γ r g s := by
    rw [Γ,← dot_sum r _ hr]
    exact sum_congr rfl fun b _ => by rw [shift_dot,symmetric s b]; unfold f; ring
  apply mul_left_cancel₀ (show (2:ℝ)^k ≠ 0 by positivity)
  change _ = _ * f m
  rw [← inversion f m]
  simp only [E]
  rw [walsh,mul_sum]
  exact sum_congr rfl fun s _ => by rw [symmetric s m]; ring

theorem recovery : Recovery := by
  intro k r g hr hg x
  simp only [diagonal k r g hr,mul_div_cancel_right₀ _ (hg _)]
  exact expansion r hr x

theorem average : Average := by
  intro k r g hr
  let z : S k := fun _ => false
  have A : walsh (Γ r g) z = ∑ s, Γ r g s := by simp [walsh,z,χ,char1]
  have F (m : S k) : φ m (fun _ => 1) = if m=z then (-2:ℝ)^k else 0 := by
    have H (b : Bool) : coord b 1 = if b=false then -2 else 0 := by cases b <;> norm_num [coord]
    simp only [φ,H,prod_ite_zero]
    simp [z,funext_iff]
  have T := expansion r hr (fun _ => 1)
  simp only [F,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte] at T
  have W : walsh (r ∘ extreme) z = (-1:ℝ)^k * r (fun _ => 1) := by
    apply mul_right_cancel₀ (show (-2:ℝ)^k ≠ 0 by positivity)
    rw [T,mul_right_comm,← mul_pow]
    norm_num
  rw [← A,diagonal k r g hr,W]

#print axioms dot_sum
#print axioms diagonal
#print axioms recovery
#print axioms average
end Axes

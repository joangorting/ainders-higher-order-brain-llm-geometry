import TestGoal65
noncomputable section
namespace Bags
open Finset

theorem eliminate {A : Type} [Fintype A] (i : Fin 5) (f : (Fin 5 → A) → ℝ)
    (h : ∀ x, (∑ b, f (Function.update x i b)) = 0) : ∑ x, f x = 0 := by
  let e := Equiv.piSplitAt i fun _ => A
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun y _ => ?_
  cases isEmpty_or_nonempty A with
  | inl => simp
  | inr ha =>
    obtain ⟨a⟩ := ha
    let x := e.symm (a,y)
    have E (b : A) : e.symm (b,y) = Function.update x i b := by
      funext j
      by_cases hj : j = i
      · subst j; simp [e]
      · simp [x,e,hj]
    simp only [E]
    exact h x

theorem orth {A : Type} [Fintype A] (i : Fin 5) (f g : (Fin 5 → A) → ℝ)
    (h : ∀ x, (∑ b, f (Function.update x i b)) = 0)
    (hg : ∀ x b, g (Function.update x i b) = g x) :
    (∑ x, f x * g x) = 0 := by
  refine eliminate i _ fun x => ?_
  simp only [hg,← sum_mul,h,zero_mul]

theorem proper : Proper := by
  intro k u v huv g hg
  obtain ⟨h,E,H⟩ := hg
  apply sub_eq_zero.mp
  simp only [dot,E,mul_sum,← sum_sub_distrib,← sub_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => orth i (fun x => u x - v x) (h i) ?_ (H i)
  intro x
  rw [sum_sub_distrib,huv,sub_self]

#print axioms eliminate
#print axioms orth
#print axioms proper
end Bags

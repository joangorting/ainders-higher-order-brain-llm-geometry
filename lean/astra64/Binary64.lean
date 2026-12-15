import BinaryGoal64
noncomputable section
namespace Axes
open Finset
variable {n : ℕ}

private lemma toggle (i : Fin n) (s : S n) :
    parity (Function.update s i true) = -parity (Function.update s i false) := by
  let f (b : Bool) : ℝ := if b then -1 else 1
  have E (b : Bool) : parity (Function.update s i b) =
      f b * ∏ j ∈ univ.erase i, f (s j) := by
    unfold parity
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp [E,f]

theorem binary : Binary := by
  intro k r
  constructor
  · intro h
    let ones (s : S k) : Finset (Fin k) := {i | s i = true}
    suffices ∀ n : ℕ, ∀ s : S k, (ones s).card ≤ n → r s = r (fun _ => false) * parity s
      from fun s => this _ s le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      by_cases q : ∃ i, s i = true
      · obtain ⟨i,hi⟩ := q
        have sub : ones (Function.update s i false) ⊆ (ones s).erase i := by
          intro j hj
          simp only [ones,mem_filter,mem_univ,true_and] at hj
          have ne : j ≠ i := by rintro rfl; simp at hj
          rw [Function.update_of_ne ne] at hj
          exact mem_erase.mpr ⟨ne,by simpa [ones]⟩
        have E := ih _ (lt_of_lt_of_le (card_erase_lt_of_mem (by simp [ones,hi])) hs)
          _ (card_le_card sub)
        have eq : Function.update s i true = s := by nth_rw 1 [← hi]; simp
        have H := h i s
        have T := toggle i s
        rw [eq,E] at H
        rw [eq] at T
        rw [T,mul_neg]
        linarith
      · push Not at q
        have e : s = fun _ => false := by funext i; exact Bool.eq_false_iff.mpr (q i)
        simp [e,parity]
  · intro h i s
    rw [h (Function.update s i false),h (Function.update s i true),toggle,mul_neg,add_neg_cancel]

private def rotate (σ : Equiv.Perm (Fin n)) (m : S n) : Equiv.Perm (S n) where
  toFun s := fun i => xor (s (σ i)) (m i)
  invFun t := fun i => xor (t (σ.symm i)) (m (σ.symm i))
  left_inv s := by funext i; simp
  right_inv t := by funext i; simp

theorem binaryOrbit : BinaryOrbit := by
  intro k r g hr σ m
  have T (s : S k) : parity m * parity (rotate σ m s) = parity s := by
    have B (u v : Bool) : (if v then (-1:ℝ) else 1) * (if xor u v then (-1:ℝ) else 1) =
        if u then (-1:ℝ) else 1 := by cases u <;> cases v <;> norm_num
    unfold parity
    rw [← prod_mul_distrib]
    refine Eq.trans ?_ (Equiv.prod_comp σ (fun i => if s i then (-1:ℝ) else 1))
    exact prod_congr rfl fun i _ => B _ _
  rw [mul_sum]
  refine Fintype.sum_equiv (rotate σ m) _ _ fun s => ?_
  change r s * g (rotate σ m s) = _
  rw [(binary k r).mp hr s,(binary k r).mp hr (rotate σ m s),← T s]
  ring

#print axioms binary
#print axioms binaryOrbit
end Axes

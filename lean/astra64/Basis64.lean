import Goal64
noncomputable section
namespace Axes
open Finset
variable {n : ℕ}

theorem orthogonal (b c : S n) :
    (∑ s, χ b s * χ c s) = if b = c then (2:ℝ)^n else 0 := by
  have E (u v : Bool) : (∑ s, char1 u s * char1 v s) =
      if u = v then (2:ℝ) else 0 := by cases u <;> cases v <;> norm_num [char1]
  simp only [χ,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (s : Bool) => char1 (b i) s * char1 (c i) s)]
  simp only [E,prod_ite_zero]
  simp [funext_iff]

theorem symmetric (b c : S n) : χ b c = χ c b := by
  simp only [χ,char1,Bool.and_comm]

theorem inversion (f : S n → ℝ) (s : S n) :
    (∑ m, walsh f m * χ m s) = 2^n * f s := by
  simp only [walsh,sum_mul]
  rw [sum_comm]
  have F (t : S n) : (∑ m, χ m t * f t * χ m s) =
      (if t=s then (2:ℝ)^n else 0) * f t := by
    rw [← orthogonal,sum_mul]
    exact sum_congr rfl fun m _ => by rw [symmetric m t,symmetric m s]; ring
  simp [F,ite_mul]

private lemma endpoint (b s : S n) : φ b (extreme s) = χ b s := by
  refine prod_congr rfl fun i _ => ?_
  have E (u v : Bool) : coord u (if v then 2 else 0) = char1 u v := by
    cases u <;> cases v <;> norm_num [coord,char1]
  exact E _ _

theorem lines (m : S n) : interaction (φ m) := by
  intro i x
  have F (a : T) : φ m (Function.update x i a) =
      coord (m i) a * ∏ j ∈ univ.erase i, coord (m j) (x j) := by
    unfold φ
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [F,← sum_mul]
  cases m i <;> norm_num [Fin.sum_univ_succ,coord]

private lemma extend (r : Table n) (hr : interaction r) (hz : ∀ s, r (extreme s) = 0)
    (x : X n) : r x = 0 := by
  let mid (y : X n) : Finset (Fin n) := {i | y i = 1}
  suffices ∀ k : ℕ, ∀ y : X n, (mid y).card ≤ k → r y = 0 from this _ x le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy
    by_cases q : ∃ i, y i = 1
    · obtain ⟨i,hi⟩ := q
      have step (a : T) (ha : a ≠ 1) : r (Function.update y i a) = 0 := by
        have sub : mid (Function.update y i a) ⊆ (mid y).erase i := by
          intro j hj
          simp only [mid,mem_filter,mem_univ,true_and] at hj
          have ne : j ≠ i := by rintro rfl; exact ha (by simpa using hj)
          rw [Function.update_of_ne ne] at hj
          exact mem_erase.mpr ⟨ne,by simpa [mid]⟩
        exact ih _ (lt_of_lt_of_le (card_erase_lt_of_mem (by simp [mid,hi])) hy) _ (card_le_card sub)
      have er := hr i y
      have ey : Function.update y i (1:T) = y := by nth_rw 1 [← hi]; simp
      simp only [Fin.sum_univ_succ] at er
      change r (Function.update y i 0) + (r (Function.update y i 1) + (r (Function.update y i 2) + 0)) = 0 at er
      rw [ey,step 0 (by decide),step 2 (by decide)] at er
      simpa using er
    · push Not at q
      let s : S n := fun i => decide (y i = 2)
      have eq : extreme s = y := by
        funext i
        have F : ∀ a : T, a ≠ 1 → (if decide (a = 2) then (2 : T) else 0) = a := by decide
        exact F _ (q i)
      rw [← eq, hz]

theorem expansion (r : Table n) (hr : interaction r) (x : X n) :
    (∑ m, walsh (r ∘ extreme) m * φ m x) = 2^n * r x := by
  apply sub_eq_zero.mp
  apply extend (fun y => (∑ m, walsh (r ∘ extreme) m * φ m y) - 2^n * r y) _ _ x
  · intro i y
    rw [sum_sub_distrib,← mul_sum,hr,mul_zero,sub_zero,sum_comm]
    exact sum_eq_zero fun m _ => by rw [← mul_sum,lines m i y,mul_zero]
  · intro s
    simp only [endpoint,inversion,Function.comp_apply,sub_self]

#print axioms orthogonal
#print axioms symmetric
#print axioms inversion
#print axioms lines
#print axioms expansion
end Axes

import Goal63
noncomputable section
namespace Ternary
open Finset

private lemma single (b : B) (i : I) (x : X) (a : T) :
    basis b (Function.update x i a) =
      (if a = 2 then (-1:ℝ) else if a = digit (b i) then 1 else 0) *
        ∏ j ∈ univ.erase i, if x j = 2 then (-1:ℝ) else if x j = digit (b j) then 1 else 0 := by
  unfold basis
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem basis_line (b : B) : interaction (basis b) := by
  intro i x
  simp only [line, single, ← Finset.sum_mul]
  cases h : b i <;> norm_num [Fin.sum_univ_succ,digit]

theorem basis_at (b c : B) : basis b (emb c) = if b = c then 1 else 0 := by
  have E (i : I) : (if emb c i = 2 then (-1:ℝ) else if emb c i = digit (b i) then 1 else 0) =
      if b i = c i then 1 else 0 := by
    simp only [emb, Function.comp_apply]
    have D (u v : Bool) : (if digit v = 2 then (-1:ℝ) else if digit v = digit u then 1 else 0) =
        if u = v then 1 else 0 := by cases v <;> cases u <;> norm_num [digit]
    exact D (b i) (c i)
  simp only [basis,E,prod_ite_zero,prod_const_one]
  simp [funext_iff]

theorem synth (f : B → ℝ) : interaction (fun x => ∑ b, f b * basis b x) := by
  intro i x
  simp only [line]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  rw [← mul_sum, show (∑ a : T, basis b (Function.update x i a)) = 0 from basis_line b i x,
    mul_zero]

private lemma unique_table (r s : Table) (hr : interaction r) (hs : interaction s)
    (h : ∀ b, r (emb b) = s (emb b)) (x : X) : r x = s x := by
  let bad (y : X) : Finset I := {i | y i = 2}
  suffices ∀ n : ℕ, ∀ y : X, (bad y).card ≤ n → r y = s y from this _ x le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    by_cases q : ∃ i, y i = 2
    · obtain ⟨i,hi⟩ := q
      have step (a : T) (ha : a ≠ 2) :
          r (Function.update y i a) = s (Function.update y i a) := by
        have sub : bad (Function.update y i a) ⊆ (bad y).erase i := by
          intro j hj
          simp only [bad,mem_filter,mem_univ,true_and] at hj
          have ne : j ≠ i := by
            rintro rfl
            exact ha (by simpa using hj)
          rw [Function.update_of_ne ne] at hj
          exact mem_erase.mpr ⟨ne,by simpa [bad]⟩
        exact ih _ (lt_of_lt_of_le (card_erase_lt_of_mem (by simp [bad,hi])) hy) _ (card_le_card sub)
      have er := hr i y
      have es := hs i y
      have ey : Function.update y i (2:T) = y := by nth_rw 1 [← hi]; simp
      simp only [line,Fin.sum_univ_succ] at er es
      change r (Function.update y i 0) + (r (Function.update y i 1) + (r (Function.update y i 2) + 0)) = 0 at er
      change s (Function.update y i 0) + (s (Function.update y i 1) + (s (Function.update y i 2) + 0)) = 0 at es
      rw [ey,step 0 (by decide),step 1 (by decide)] at er
      rw [ey] at es
      linarith
    · push Not at q
      let b : B := fun i => decide (y i = 1)
      have eq : emb b = y := by
        funext i
        have qi := q i
        simp only [emb,Function.comp_apply,b]
        generalize y i = a at qi ⊢
        fin_cases a <;> first | rfl | contradiction
      rw [← eq, h]

theorem coordinates : Coordinates := by
  intro r
  let f (b : B) := r (emb b)
  constructor
  · intro hr
    apply unique_table r _ hr (synth f)
    intro c
    simp [basis_at,f]
  · intro h
    exact (funext h).symm ▸ synth f

#print axioms basis_line
#print axioms basis_at
#print axioms synth
#print axioms coordinates
end Ternary

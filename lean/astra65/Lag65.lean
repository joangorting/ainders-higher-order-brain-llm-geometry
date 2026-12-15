import Memory65
noncomputable section
namespace Ghost
open Finset

theorem shift (s : S) (f : Fin 5 → T → ℝ) (a : ℝ) :
    (∑ x, d s x * ∏ i, (f i (x i) + a)) =
    ∑ x, d s x * ∏ i, f i (x i) := by
  simp only [prod_add,mul_sum]
  rw [sum_comm,sum_eq_single_of_mem univ (by simp)]
  · simp
  intro t _ ht
  obtain ⟨i,_,hi⟩ := exists_of_ssubset (ssubset_univ_iff.mpr ht)
  refine Bags.orth i _ _ (vanish s i) ?_
  intro x b
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  rw [Function.update_of_ne ne]

theorem reproduce (s : S) (x : X) :
    (∑ y, d s y * K x y) = 243 * d s x := by
  let f (i : Fin 5) (b : T) : ℝ := if b = x i then 3 else 0
  have E (y) : K x y = ∏ i, (f i (y i) + -1) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases h : x i = y i
    · norm_num [h,f]
    · norm_num [h,Ne.symm h,f]
  simp only [E,shift]
  have F (y : X) : (∏ i, f i (y i)) = if y = x then 243 else 0 := by
    simp [f,prod_ite_zero,funext_iff]
    norm_num
  simp [F,mul_ite,mul_comm]

theorem centered (x : X) : ∑ y, K x y = 0 := by
  have C (z : T) : (∑ b : T, if z = b then (2:ℝ) else -1) = 0 := by
    have F (b : T) : (if z = b then (2:ℝ) else -1) =
        (if z = b then (3:ℝ) else 0) - 1 := by split <;> norm_num
    norm_num [F,sum_sub_distrib,ZMod.card,T]
  unfold K
  rw [← Fintype.prod_sum (fun i (b : T) => if x i = b then (2:ℝ) else -1)]
  simp [C]

theorem lag : Lag := by
  intro s a
  have F (x y) : joint s a x y * K x y =
      (1/243^2)*K x y + a * d s x / (2*243^2) * (d s y * K x y) := by
    simp [joint,emit,u,c]
    ring
  have E (x) : (∑ y, joint s a x y * K x y) =
      a / (2*243) * (2 + d s x) := by
    simp only [F,sum_add_distrib,← mul_sum,centered,mul_zero,zero_add,reproduce]
    unfold d
    split <;> ring
  simp only [E,← mul_sum,sum_add_distrib,zero]
  norm_num [size]

theorem power : Power := by
  intro n p hp a ha
  have E (i j : Fin n) : (∑ y, p y * K (y i) (y j)) =
      (if i = j then 32 else 0) + (if i = j then 0 else a i j) := by
    by_cases h : i = j
    · subst j
      norm_num [K,← sum_mul,hp.2]
    · simp [h,ha i j h]
  have D (y : Fin n → X) : p y * (∑ i, ∑ j, K (y i) (y j)) =
      (∑ i, ∑ j, p y * K (y i) (y j)) := by simp only [mul_sum]
  simp only [D]
  rw [sum_comm]
  have B (i : Fin n) : (∑ y, ∑ j, p y * K (y i) (y j)) =
      32 + ∑ j, if i=j then 0 else a i j := by
    rw [sum_comm]
    simp [E,sum_add_distrib]
  simp [B,sum_add_distrib,mul_comm]

#print axioms shift
#print axioms reproduce
#print axioms centered
#print axioms lag
#print axioms power
end Ghost

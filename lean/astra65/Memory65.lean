import MemoryGoal65
import Line65
noncomputable section
namespace Ghost
open Finset

private lemma offset (b : Bool) (a : T) : (∑ z : T,
    if twist b z + a = 0 then (2:ℝ) else -1) = 0 := by
  let e := (if b then Equiv.neg T else Equiv.refl T).trans (Equiv.addRight a)
  have E (z) : twist b z + a = e z := by cases b <;> rfl
  simp only [E]
  rw [e.sum_comp (fun z => if z = 0 then (2:ℝ) else -1)]
  have F (z : T) : (if z = 0 then (2:ℝ) else -1) =
      (if z = 0 then (3:ℝ) else 0) - 1 := by split <;> norm_num
  norm_num [F,sum_sub_distrib,ZMod.card,T]

theorem vanish (s : S) (i : Fin 5) (x : X) :
    (∑ b, d s (Function.update x i b)) = 0 := by
  have E (b) : phase s (Function.update x i b) =
      twist (s i) b + ∑ j ∈ univ.erase i, twist (s j) (x j) := by
    unfold phase
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [d,E]
  exact offset _ _

theorem zero (s : S) : ∑ x, d s x = 0 := Bags.eliminate 0 _ (vanish s 0)

theorem size : Fintype.card X = 243 := by simp [X,T,ZMod.card]

theorem channel : Channel := by
  intro h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    unfold emit c d
    split <;> split <;> norm_num
  · simp only [emit,← sum_div,sum_add_distrib,← mul_sum,zero,mul_zero,add_zero]
    norm_num [size]
  · intro i x
    simp only [emit,← sum_div,sum_add_distrib,← mul_sum,vanish,mul_zero,add_zero]
    norm_num [T,ZMod.card]

theorem one : One := by
  intro s x
  simp [emit,c,u]
  ring

theorem blind (h : State) (g : X → ℝ)
    (miss : ∃ i, ∀ x b, g (Function.update x i b) = g x) :
    (∑ x, emit h x * g x) = ∑ x, u x * g x := by
  obtain ⟨i,H⟩ := miss
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = (c h.2 / 243) * ∑ x, d h.1 x * g x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by unfold emit u; ring
    _ = 0 := by rw [Bags.orth i _ _ (vanish h.1 i) H,mul_zero]

theorem nine : Nine := by
  intro n p _ hm t g hg
  let w (j) := ∑ x, u x * g j x
  let a (h : Fin n → State) (j) := ∑ x, emit (h j) x * g j x
  have E (h) : (∏ j, a h j) = a h t * ∏ j ∈ univ.erase t, w j := by
    rw [← mul_prod_erase _ _ (mem_univ t)]
    congr 1
    exact prod_congr rfl fun j hj => blind _ _ (hg j (mem_erase.mp hj).1)
  have D : ∑ h, p h * a h t = w t := by
    simp only [a,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,hm,w]
  calc
    _ = ∑ h, p h * ∏ j, a h j := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      unfold a
      rw [Fintype.prod_sum (fun j x => emit (h j) x * g j x),mul_sum]
      exact sum_congr rfl fun y _ => by rw [prod_mul_distrib,mul_assoc]
    _ = ∏ j, w j := by
      simp only [E,← mul_assoc,← sum_mul,D]
      exact mul_prod_erase _ _ (mem_univ t)

#print axioms vanish
#print axioms zero
#print axioms size
#print axioms channel
#print axioms one
#print axioms blind
#print axioms nine
end Ghost

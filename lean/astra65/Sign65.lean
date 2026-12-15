import Lag65
noncomputable section
namespace Ghost
open Finset

private lemma inv (b : Bool) (x : T) : twist b (-x) = -twist b x := by
  cases b <;> rfl

private lemma oddmid (x : T) : mid (-x) = -mid x := by
  have E : ∀ z : T, z = 0 ∨ z = 1 ∨ z = -1 := by decide
  have H : (-1:T) ≠ 1 := by decide
  rcases E x with h|h|h <;> rw [h] <;> norm_num [mid,H]

theorem even (s : S) (x : X) : d s (-x) = d s x := by
  have E : phase s (-x) = -phase s x := by simp [phase,inv,sum_neg_distrib]
  unfold d
  by_cases hx : phase s x = 0 <;> simp [E,hx]

theorem odd (s b : S) : (∑ x, d s x * ∏ i, mid (twist (b i) (x i))) = 0 := by
  let f (x : X) := d s x * ∏ i, mid (twist (b i) (x i))
  have E (x) : f ((Equiv.neg X) x) = -f x := by
    change f (-x) = -f x
    norm_num [f,even,inv,oddmid,prod_neg]
  have H := Equiv.sum_comp (Equiv.neg X) f
  simp only [E,sum_neg_distrib] at H
  change (∑ x, f x) = 0
  linarith

theorem binary : Binary := by
  intro h b
  let f (i) (z) := mid (twist (b i) z)
  have C (i) : (∑ z, (f i z + 1)) = 3 := by
    have H := Equiv.sum_comp (Equiv.neg T) (f i)
    have E (z) : f i ((Equiv.neg T) z) = -f i z := by
      change f i (-z) = -f i z
      simp only [f,inv,oddmid]
    simp only [E,sum_neg_distrib] at H
    rw [sum_add_distrib]
    norm_num [T,ZMod.card] at *
    linarith
  have F (x) : bits b x = (∏ i, (f i (x i) + 1)) / 32 := by
    norm_num [bits,prod_div_distrib,f,add_comm]
  have H : (∑ x, d h.1 x * ∏ i, (f i (x i) + 1)) = 0 := by
    rw [shift]
    exact odd _ _
  have E : (∑ x : X, ∏ i, (f i (x i) + 1)) = 243 := by
    rw [← Fintype.prod_sum (fun i z => f i z + 1)]
    norm_num [C]
  have D (x : X) : emit h x * bits b x =
      (∏ i, (f i (x i) + 1))/(243*32) +
      (c h.2/(243*32)) * (d h.1 x * ∏ i, (f i (x i) + 1)) := by
    rw [F]
    unfold emit
    ring
  simp only [D,sum_add_distrib,← sum_div,← mul_sum,E,H]
  norm_num

#print axioms even
#print axioms odd
#print axioms binary
end Ghost

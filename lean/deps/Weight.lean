import Balanced
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP WireTensor RestrictionClass
open scoped Classical
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]
abbrev Spec (k : Type u) [Field k] (J : Type) [Fintype J] := RC k J →+* ℝ

theorem mono_rank : Monotone (rank k J) := fun _ _ h => Nat.cast_le.mpr (flatteningRankHom_monotone _ h)

theorem pos (f : Spec k J) (hf : Monotone f) {x : RC k J} (hx : x ≠ 0) : 0 < f x :=
  zero_lt_one.trans_le (by simpa using hf (orderBounds.one_le hx))

theorem nn (f : Spec k J) (hf : Monotone f) (x : RC k J) : 0 ≤ f x :=
  by simpa using hf (orderBounds.zero_le x)

theorem rank_spoke (j : J) : rank k J (spoke k j) = 2 := by
  let : DecidableEq (Option J) := fun a b => Classical.propDecidable (a=b)
  change ((flattening none (wire (k := k) none (some j) (Fin 2))).rank : ℝ) = _
  rw [flattening_rank_wire_endpoint (by simp)]
  simp

theorem spoke_ne (j : J) : spoke k j ≠ 0 := by
  intro h; have e := rank_spoke (k := k) j
  rw [h,map_zero] at e; norm_num at e

theorem hub_ne : hub k J ≠ 0 := by
  have p := hub_value (rank k J) mono_rank
  intro h
  rw [h,map_zero] at p
  exact (Finset.prod_pos (s := Finset.univ) (fun i _ => pos (rank k J) mono_rank (spoke_ne i))).ne p

def price (f : Spec k J) (hf : Monotone f) (t : ℝ) : RC k J →* ℝ where
  toFun x := f x ^ (1-t) * rank k J x ^ t
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul,Real.mul_rpow (nn f hf x) (nn f hf y),
      Real.mul_rpow (nn _ mono_rank x) (nn _ mono_rank y)]
    ring

variable (f : Spec k J) (hf : Monotone f) (t : ℝ)
theorem price_pos {x : RC k J} (hx : x ≠ 0) : 0 < price f hf t x :=
  mul_pos (Real.rpow_pos_of_pos (pos _ hf hx) _) (Real.rpow_pos_of_pos (pos _ mono_rank hx) _)

theorem price_nat {n : ℕ} (hn : 0 < n) : price f hf t n = (n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  change f n ^ (1-t) * rank k J n ^ t = _
  rw [map_natCast,map_natCast,← Real.rpow_add h,sub_add_cancel,Real.rpow_one]

theorem smaller (ht : 0 ≤ t) (hu : t ≤ 1) {A : RC k J} (ha : A ≠ 0) (z : RC k J) :
    f z / f A ≤ price f hf t z / price f hf t A ∨
    rank k J z / rank k J A ≤ price f hf t z / price f hf t A := by
  let a := f z / f A
  let b := rank k J z / rank k J A
  have pa : 0 ≤ a := div_nonneg (nn _ hf _) (pos _ hf ha).le
  have pb : 0 ≤ b := div_nonneg (nn _ mono_rank _) (pos _ mono_rank ha).le
  have eq : price f hf t z / price f hf t A = a^(1-t)*b^t := by
    unfold a b
    rw [Real.div_rpow (nn _ hf _) (nn _ hf _),Real.div_rpow (nn _ mono_rank _) (nn _ mono_rank _),
      div_mul_div_comm]; rfl
  rw [eq]
  rcases le_total a b with h|h
  · left
    rcases pa.eq_or_lt with he|he
    · change a ≤ _; rw [← he]; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pa h ht)
      (Real.rpow_nonneg pa (1-t)))
    rw [← Real.rpow_add he,sub_add_cancel,Real.rpow_one]
  · right
    rcases pb.eq_or_lt with he|he
    · change b ≤ _; rw [← he]; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow pb h (sub_nonneg.mpr hu))
      (Real.rpow_nonneg pb t))
    rw [← Real.rpow_add he,sub_add_cancel,Real.rpow_one]

theorem split_bill (ht : 0 ≤ t) (hu : t ≤ 1) {A : RC k J} (ha : A ≠ 0)
    {ι : Type*} [Fintype ι] (y : ι → RC k J) (z : RC k J) (n : ℕ) :
    ∃ X Y, X + Y = z * (∑ i, y i)^n ∧
      f X / f A + rank k J Y / rank k J A ≤
        price f hf t z * (∑ i, price f hf t (y i))^n / price f hf t A := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,mul_one,pow_zero,mul_one]
    rcases smaller f hf t ht hu ha z with h|h
    · exact ⟨z,0,by simp,by simpa using h⟩
    · exact ⟨0,z,by simp,by simpa using h⟩
  | succ n ih =>
    choose X Y he hl using fun i => ih (z * y i)
    refine ⟨∑ i, X i,∑ i, Y i,?_,?_⟩
    · simp only [← Finset.sum_add_distrib,he,pow_succ',← Finset.sum_mul,← Finset.mul_sum,mul_assoc]
    rw [map_sum,map_sum,Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib]
    apply le_trans (Finset.sum_le_sum fun i _ => hl i)
    simp only [map_mul,← Finset.sum_div,← Finset.sum_mul,← Finset.mul_sum,pow_succ',mul_assoc,le_refl]
end AnchorProof
#print axioms AnchorProof.mono_rank
#print axioms AnchorProof.pos
#print axioms AnchorProof.nn
#print axioms AnchorProof.rank_spoke
#print axioms AnchorProof.spoke_ne
#print axioms AnchorProof.hub_ne
#print axioms AnchorProof.price_pos
#print axioms AnchorProof.price_nat
#print axioms AnchorProof.smaller
#print axioms AnchorProof.split_bill

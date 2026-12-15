import Weight
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP WireTensor RestrictionClass Spectral Filter
open scoped Classical Topology
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

theorem pick {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (K B : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (B*n:ℕ) * ((K:ℝ) * r^n) < 1 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').const_mul ((B:ℝ)*K)
  rw [mul_zero] at h
  obtain ⟨n,hn,le⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))).exists
  refine ⟨n,hn,?_⟩
  rw [pow_one] at le
  push_cast
  linarith only [le]

theorem obstruct (f : Spec k J) (hf : Monotone f) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (d : RestrictionClass k J) (e L : ℕ) (he : 0 < e) (hL : 0 < L)
    {ι : Type*} [Fintype ι] (y : ι → RC k J)
    (A : RC k J) (eq : A = (L:RC k J) * (hub k J ^ e * embedOldClass d)) (ha : A ≠ 0)
    (cheap : ∑ i, price f hf t (y i) < price f hf t A)
    (dominates : ∀ g : Spec k J, Monotone g → g A < g (∑ i, y i)) : False := by
  let : CharZero (RC k J) := charZeroOfSpectralPoint (flatteningPoint none)
  have hy : ∑ i, y i ≠ 0 := by
    intro hz; have h := dominates f hf; rw [hz,map_zero] at h
    exact (pos f hf ha).not_gt h
  obtain ⟨K,hK,comp⟩ := strict_spectral_comparison orderBounds (flatteningRankHom none)
    (flatteningRankHom_monotone _) hy dominates
  let B := L + e * Fintype.card J + 2
  let w := price f hf t
  let r := (∑ i, w (y i)) / w A
  have wa : 0 < w A := price_pos _ _ _ ha
  have hr : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (nn _ hf (y i)) _) (Real.rpow_nonneg (nn _ mono_rank _) _)) wa.le
  obtain ⟨n,hn,lt⟩ := pick hr ((div_lt_one wa).mpr cheap) K B
  have hA := pow_ne_zero n ha
  obtain ⟨X,Y,eq',cost⟩ := split_bill f hf t ht hu hA y (K : RC k J) n
  have le : A^n ≤ X+Y := eq'.symm ▸ comp n
  have hcost : f X / f (A^n) + rank k J Y / rank k J (A^n) ≤ K * r^n := by
    unfold r w
    rw [div_pow,← mul_div_assoc]
    rw [price_nat _ _ _ hK,map_pow (price f hf t)] at cost
    exact cost
  have two : 2 ≤ B*n := by
    have h : B ≤ B*n := Nat.le_mul_of_pos_right _ hn
    unfold B at *; omega
  have sm : 2 * rank k J Y ≤ rank k J (A^n) := by
    have h2 : (2:ℝ) ≤ (B*n:ℕ) := by exact_mod_cast two
    have h : 0 ≤ f X / f (A^n) := div_nonneg (nn _ hf _) (pos f hf hA).le
    have h' : (2:ℝ)*(K*r^n) ≤ (B*n:ℕ)*(K*r^n) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h'' : rank k J Y / rank k J (A^n) ≤ 1/2 := by linarith only [h,h',hcost,lt]
    linarith only [(div_le_iff₀ (pos _ mono_rank hA)).mp h'']
  have size : L^n * (2^(e*n))^Fintype.card J < 2^(B*n) := calc
    _ ≤ (2^L)^n * (2^(e*n))^Fintype.card J :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ < _ := by
      rw [← pow_mul,← pow_mul,← pow_add]
      apply pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
      unfold B
      rw [add_mul,add_mul,mul_right_comm e n]
      omega
  have repaired : A^n ≤ ((B*n:ℕ):RC k J)*X := by
    have heq : A^n = ((L^n:ℕ):RC k J) * (hub k J ^ (e*n) * embedOldClass (d^n)) := by
      rw [eq,mul_pow,mul_pow,Nat.cast_pow,pow_mul,map_pow]
    rw [heq] at le sm ⊢
    exact balanced (d^n) (Nat.mul_pos he hn) X Y le sm _ size
  have h := hf repaired
  rw [map_mul,map_natCast] at h
  have q : 1 ≤ ((B*n:ℕ):ℝ) * (f X / f (A^n)) := by
    rw [← mul_div_assoc,le_div_iff₀ (pos f hf hA),one_mul]; exact h
  have h0 := div_nonneg (nn _ mono_rank Y) (pos _ mono_rank hA).le
  exact lt.not_ge (q.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right h0).trans hcost) (Nat.cast_nonneg _)))
end AnchorProof
#print axioms AnchorProof.pick
#print axioms AnchorProof.obstruct

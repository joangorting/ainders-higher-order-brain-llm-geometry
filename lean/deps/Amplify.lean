import Obstruction
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP WireTensor RestrictionClass Spectral
open scoped Classical
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

theorem amplify (f : Spec k J) (hf : Monotone f) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (d : RestrictionClass k J) (A : RC k J) (eq : A = hub k J * embedOldClass d)
    (ha : A ≠ 0) {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → RC k J) (hx : ∀ i, x i ≠ 0) (δ : ℝ) (hd : 0 < δ)
    (gap : ∀ g : Spec k J, Monotone g → ∃ i,
      (1+δ)*g A * price f hf t (x i) ≤ g (x i) * price f hf t A) : False := by
  let w := price f hf t
  let B : ℝ := 8 * Fintype.card ι
  have hc : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hB : 1 ≤ B := by unfold B; linarith
  have hbp := zero_lt_one.trans_le hB
  have wa : 0 < w A := price_pos _ _ _ ha
  have wx (i) : 0 < w (x i) := price_pos _ _ _ (hx i)
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt B (by linarith : 1 < 1+δ)
  have he' : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at he; linarith)
  obtain ⟨L,c,hL,hc',hcost⟩ := amplificationWeights (fun i => w (x i)^e)
    (fun i => pow_pos (wx i) e) (w A ^ e / B) (by positivity)
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  let Y := fun i => (c i : RC k J) * (x i)^e
  let Z := (L : RC k J) * A^e
  let : CharZero (RC k J) := charZeroOfSpectralPoint (flatteningPoint none)
  have hz : Z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hL.ne') (pow_ne_zero _ ha)
  have hz' : Z = (L:RC k J) * (hub k J ^ e * embedOldClass (d^e)) := by
    unfold Z; rw [eq,mul_pow,map_pow]
  apply obstruct f hf t ht hu (d^e) e L he' hL Y Z hz' hz
  · have h : ∑ i, w (Y i) < ∑ _ : ι, (L:ℝ)*(2*(w A^e/B)) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      unfold Y w
      rw [map_mul,price_nat _ _ _ (hc' i),map_pow]
      exact (hcost i).2
    refine h.trans ?_
    unfold Z w B
    rw [map_mul,price_nat _ _ _ hL,map_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hn : (0:ℝ) < Fintype.card ι := by linarith
    have hw : 0 < price f hf t A := wa
    field_simp
    norm_num
  intro g hg
  obtain ⟨i,hi⟩ := gap g hg
  have gp := pos _ hg ha
  have gx := pos _ hg (hx i)
  have ci : 0 < (c i:ℝ) := by exact_mod_cast hc' i
  have high : B * (g A)^e * w (x i)^e < g (x i)^e * w A^e := by
    have h := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) gp.le) (wx i).le) hi e
    simp only [mul_pow] at h
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he (pow_pos gp e))
      (pow_pos (wx i) e)).trans_le h
  have low : (L:ℝ)*w A^e < (c i:ℝ)*w (x i)^e*B := by
    rw [← div_lt_iff₀ hbp,mul_div_assoc]; exact (hcost i).1
  rw [map_sum]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => g (Y j))
    (fun j _ => nn _ hg _) (Finset.mem_univ i))
  unfold Z Y
  rw [map_mul,map_natCast,map_pow,map_mul,map_natCast,map_pow]
  apply lt_of_mul_lt_mul_right _ (pow_pos wa e).le
  linarith only [mul_lt_mul_of_pos_right low (pow_pos gp e),mul_lt_mul_of_pos_left high ci]
end AnchorProof
#print axioms AnchorProof.amplify

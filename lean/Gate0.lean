import PentagramTreeBlindness

/- Run ./check_lean.sh to expose two private cycle bounds in a scratch build.
   Δ t bounds the four-point violation away from t. No CAT(0) assumption. -/
namespace Gate0
open PentagramTreeBlindness PentagramOAI

def Envelope (d : Fin 5 → Fin 5 → ℝ) (Δ : Fin 5 → ℝ) : Prop :=
  ∀ a b c e t, a ≠ t → b ≠ t → c ≠ t → e ≠ t →
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c) + Δ t

private lemma tourBound (d : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, d a b = d b a)
    (Δ : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ Δ i) (env : Envelope d Δ)
    (v : Fin 5 → Fin 5) (inj : Function.Injective v) (M : ℝ)
    (s0 : len5 d ![v 0, v 2, v 1, v 3, v 4] ≤ M)
    (s1 : len5 d ![v 1, v 3, v 2, v 4, v 0] ≤ M)
    (s2 : len5 d ![v 2, v 4, v 3, v 0, v 1] ≤ M)
    (s3 : len5 d ![v 3, v 0, v 4, v 1, v 2] ≤ M)
    (s4 : len5 d ![v 4, v 1, v 0, v 2, v 3] ≤ M) :
    5 * (len5 d v - M) ≤ 2 * ∑ i, Δ i := by
  have perm : (∑ i, Δ (v i)) = ∑ i, Δ i :=
    Equiv.sum_comp (Equiv.ofBijective v inj.bijective_of_finite) Δ
  rw [← perm]
  have b0 := env (v 0) (v 1) (v 2) (v 3) (v 4)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have b1 := env (v 1) (v 2) (v 3) (v 4) (v 0)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have b2 := env (v 2) (v 3) (v 4) (v 0) (v 1)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have b3 := env (v 3) (v 4) (v 0) (v 1) (v 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have b4 := env (v 4) (v 0) (v 1) (v 2) (v 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  simp only [← max_add_add_right, le_max_iff] at b0 b1 b2 b3 b4
  have fin : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
      (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  obtain ⟨f0, f1, f2, f3, f4⟩ := fin
  simp only [len5, Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at s0 s1 s2 s3 s4 ⊢
  rw [sym (v 2) (v 1)] at s0
  rw [sym (v 3) (v 2)] at s1
  rw [sym (v 4) (v 3)] at s2
  rw [sym (v 0) (v 4)] at s3
  rw [sym (v 1) (v 0)] at s4
  -- Two consecutive fallback branches add up to the loss on a third swap.
  have p0 : d (v 0) (v 1) + d (v 1) (v 2) + d (v 2) (v 3) + d (v 3) (v 4) +
      d (v 4) (v 0) - M ≤ Δ (v 4) + Δ (v 0) := by
    rcases b0 with h | h
    · linarith only [h, s0, pos (v 0)]
    rcases b1 with k | k
    · linarith only [k, s1, pos (v 4)]
    linarith only [h, k, s3, sym (v 0) (v 3), sym (v 1) (v 4)]
  have p1 : d (v 0) (v 1) + d (v 1) (v 2) + d (v 2) (v 3) + d (v 3) (v 4) +
      d (v 4) (v 0) - M ≤ Δ (v 0) + Δ (v 1) := by
    rcases b1 with h | h
    · linarith only [h, s1, pos (v 1)]
    rcases b2 with k | k
    · linarith only [k, s2, pos (v 0)]
    linarith only [h, k, s4, sym (v 1) (v 4), sym (v 2) (v 0)]
  have p2 : d (v 0) (v 1) + d (v 1) (v 2) + d (v 2) (v 3) + d (v 3) (v 4) +
      d (v 4) (v 0) - M ≤ Δ (v 1) + Δ (v 2) := by
    rcases b2 with h | h
    · linarith only [h, s2, pos (v 2)]
    rcases b3 with k | k
    · linarith only [k, s3, pos (v 1)]
    linarith only [h, k, s0, sym (v 2) (v 0), sym (v 3) (v 1)]
  have p3 : d (v 0) (v 1) + d (v 1) (v 2) + d (v 2) (v 3) + d (v 3) (v 4) +
      d (v 4) (v 0) - M ≤ Δ (v 2) + Δ (v 3) := by
    rcases b3 with h | h
    · linarith only [h, s3, pos (v 3)]
    rcases b4 with k | k
    · linarith only [k, s4, pos (v 2)]
    linarith only [h, k, s1, sym (v 3) (v 1), sym (v 4) (v 2)]
  have p4 : d (v 0) (v 1) + d (v 1) (v 2) + d (v 2) (v 3) + d (v 3) (v 4) +
      d (v 4) (v 0) - M ≤ Δ (v 3) + Δ (v 4) := by
    rcases b4 with h | h
    · linarith only [h, s4, pos (v 4)]
    rcases b0 with k | k
    · linarith only [k, s0, pos (v 3)]
    linarith only [h, k, s2, sym (v 4) (v 2), sym (v 0) (v 3)]
  linarith only [p0, p1, p2, p3, p4]

private lemma oddInj (j : Fin 6) : Function.Injective (oddCycles j) := by
  unfold Function.Injective
  revert j
  decide

private lemma evenInj (j : Fin 6) : Function.Injective (evenCycles j) := by
  unfold Function.Injective
  revert j
  decide

theorem pentagram_quartet_bound (d : Fin 5 → Fin 5 → ℝ) (sym : ∀ a b, d a b = d b a)
    (Δ : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ Δ i) (env : Envelope d Δ) :
    5 * |evenMaxD d - oddMaxD d| ≤ 2 * ∑ i, Δ i := by
  have even : 5 * (evenMaxD d - oddMaxD d) ≤ 2 * ∑ i, Δ i := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 6 => len5 d (evenCycles j))
    unfold evenMaxD
    rw [hj]
    obtain ⟨h0,h1,h2,h3,h4,_⟩ := even_partners_le_oddMax d sym j
    have inj := evenInj j
    exact tourBound d sym Δ pos env _ inj _ h0 h1 h2 h3 h4
  have odd : 5 * (oddMaxD d - evenMaxD d) ≤ 2 * ∑ i, Δ i := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 6 => len5 d (oddCycles j))
    unfold oddMaxD
    rw [hj]
    obtain ⟨h0,h1,h2,h3,h4,_⟩ := odd_partners_le_evenMax d sym j
    have inj := oddInj j
    exact tourBound d sym Δ pos env _ inj _ h0 h1 h2 h3 h4
  rcases le_total (oddMaxD d) (evenMaxD d) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact even
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact odd

open OAI.Computability.VPVNP.WireTensor

/-- Both branches apply to the same spectral point in any characteristic. -/
theorem spectral_joint_bound {k : Type*} [Field k] (F : SpectralPoint k (Fin 5))
    (Δ : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ Δ i) (env : Envelope F.wireDistance Δ) :
    let E := evenMaxD F.wireDistance
    let O := oddMaxD F.wireDistance
    5 * |E - O| ≤ min ((3 - Real.sqrt 5) * max E O) (2 * ∑ i, Δ i) := by
  dsimp only
  refine le_min ?_ (pentagram_quartet_bound F.wireDistance F.wireDistance_comm Δ pos env)
  have he (j : Fin 6) : cycleCost F (evenCycles j) ≤ evenMaxD F.wireDistance :=
    Finset.le_sup' (fun i : Fin 6 => len5 F.wireDistance (evenCycles i)) (Finset.mem_univ j)
  have ho (j : Fin 6) : cycleCost F (oddCycles j) ≤ oddMaxD F.wireDistance :=
    Finset.le_sup' (fun i : Fin 6 => len5 F.wireDistance (oddCycles i)) (Finset.mem_univ j)
  rcases le_total (oddMaxD F.wireDistance) (evenMaxD F.wireDistance) with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 6 => cycleCost F (evenCycles j))
    change evenMaxD F.wireDistance = cycleCost F (evenCycles i) at hi
    have low := pentagram_oai_golden_floor_rev F _ ho i
    rw [← hi] at low
    linarith only [low]
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin 6 => cycleCost F (oddCycles j))
    change oddMaxD F.wireDistance = cycleCost F (oddCycles i) at hi
    have low := pentagram_oai_golden_floor F _ he i
    rw [← hi] at low
    linarith only [low]

/-- At the statistical layer, a balanced signed contrast gives an exact pair
    with identical control expectations and a different score expectation.
    The constant control supplies normalization. Positivity is an input. -/
theorem matched_pair {Ω C : Type} [Fintype Ω] (A : Ω → C → ℝ)
    (w p g : Ω → ℝ) (ε : ℝ) (hε : 0 < ε)
    (const : ∃ c, ∀ s, A s c = 1) (balance : ∀ c, ∑ s, w s * A s c = 0)
    (hp : ∑ s, p s = 1) (hg : 0 < ∑ s, w s * g s)
    (size : ∀ s, |ε * w s| < p s) :
    let plus := fun s => p s + ε * w s
    let minus := fun s => p s - ε * w s
    (∀ s, 0 < plus s ∧ 0 < minus s) ∧
    (∑ s, plus s) = 1 ∧ (∑ s, minus s) = 1 ∧
    (∀ c, ∑ s, plus s * A s c = ∑ s, minus s * A s c) ∧
    (∑ s, minus s * g s) < ∑ s, plus s * g s := by
  dsimp only
  obtain ⟨c, hc⟩ := const
  have hw : ∑ s, w s = 0 := by simpa only [hc, mul_one] using balance c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have h := abs_lt.mp (size s)
    constructor <;> linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hp, mul_zero, add_zero]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hp, mul_zero, sub_zero]
  · intro j
    simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, balance, mul_zero, add_zero, sub_zero]
  · simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    linarith only [mul_pos hε hg]

#print axioms pentagram_quartet_bound
#print axioms spectral_joint_bound
#print axioms matched_pair
end Gate0

import OAI.Computability.VPVNP.WireCATZero
import Mathlib.Tactic

/-!
# Berg–Nikolaev 4-Point CAT(0) Inequality & Ptolemy directly from `OAI.Computability.VPVNP.WireCATZero`

Bridges `OAI`'s `HasCATZeroSegments` directly into Paper 4's `PentagramSOS.lean`
with zero `sorry`, zero warnings, and exclusively `[propext, Classical.choice, Quot.sound]`:
1. `quadrilateral_sq_of_catZero`: `d(a,c)^2 + d(b,d)^2 ≤ d(a,b)^2 + d(b,c)^2 + d(c,d)^2 + d(d,a)^2`.
2. `berg_nikolaev_of_catZero`: `d(a,c)^2 + d(b,d)^2 - d(a,d)^2 - d(b,c)^2 ≤ 2·d(a,b)·d(c,d)`.
3. `ptolemy_of_catZero`: `d(a,c)·d(b,d) ≤ d(a,b)·d(c,d) + d(a,d)·d(b,c)`.
4. `bnPtol_of_catZero`: `(d(p0,p2) + d(p1,p3))^2 ≤ (d(p0,p1) + d(p2,p3))^2 + 4·d(p1,p2)·d(p0,p3)`.
-/

namespace PentagramC5

open OAI.Computability.VPVNP.SpectralGeometry

/-- Two-parameter weighted quadrilateral inequality directly from `HasCATZeroSegments`. -/
private lemma weighted_quad {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b c d : X) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u * (1 - u) * dist a c ^ 2 + v * (1 - v) * dist b d ^ 2 ≤
      (1 - u) * (1 - v) * dist a b ^ 2 + u * (1 - v) * dist b c ^ 2 +
      u * v * dist c d ^ 2 + (1 - u) * v * dist a d ^ 2 := by
  obtain ⟨p, hp⟩ := h a c u hu0 hu1
  obtain ⟨q, hq⟩ := h b d v hv0 hv1
  have h1 := hq p
  have h2 := hp b
  have h3 := hp d
  have h4 : 0 ≤ dist p q ^ 2 := sq_nonneg _
  rw [dist_comm p b, dist_comm p d] at h1
  rw [dist_comm b a] at h2
  rw [dist_comm d a, dist_comm d c] at h3
  nlinarith

/-- Standard CAT(0) quadrilateral inequality (`u = v = 1/2`). -/
theorem quadrilateral_sq_of_catZero {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have hw := weighted_quad h a b c d (u := 1 / 2) (v := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [dist_comm d a]
  linarith

private noncomputable def geoPt {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b : X) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : X :=
  (h a b t h0 h1).choose

private lemma geoPt_bound {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b z : X) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist z (geoPt h a b t h0 h1) ^ 2 ≤
      (1 - t) * dist z a ^ 2 + t * dist z b ^ 2 - t * (1 - t) * dist a b ^ 2 :=
  (h a b t h0 h1).choose_spec z

private lemma geoPt_dist_left {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b : X) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist a (geoPt h a b t h0 h1) = t * dist a b := by
  have ha := geoPt_bound h a b a t h0 h1
  have hb := geoPt_bound h a b b t h0 h1
  simp only [dist_self, sq, mul_zero, add_zero, zero_add] at ha hb
  rw [dist_comm b a] at hb
  have h1' : dist a (geoPt h a b t h0 h1) ≤ t * dist a b := by
    have : dist a (geoPt h a b t h0 h1) ^ 2 ≤ (t * dist a b) ^ 2 := by nlinarith
    have hnn : 0 ≤ t * dist a b := mul_nonneg h0 dist_nonneg
    nlinarith [sq_nonneg (dist a (geoPt h a b t h0 h1) - t * dist a b),
               dist_nonneg (x := a) (y := geoPt h a b t h0 h1)]
  have h2' : dist b (geoPt h a b t h0 h1) ≤ (1 - t) * dist a b := by
    have : dist b (geoPt h a b t h0 h1) ^ 2 ≤ ((1 - t) * dist a b) ^ 2 := by nlinarith
    have hnn : 0 ≤ (1 - t) * dist a b := mul_nonneg (by linarith) dist_nonneg
    nlinarith [sq_nonneg (dist b (geoPt h a b t h0 h1) - (1 - t) * dist a b),
               dist_nonneg (x := b) (y := geoPt h a b t h0 h1)]
  have htri : dist a b ≤ dist a (geoPt h a b t h0 h1) + dist (geoPt h a b t h0 h1) b := dist_triangle _ _ _
  rw [dist_comm (geoPt h a b t h0 h1) b] at htri
  linarith

private lemma geoPt_dist_right {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b : X) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    dist b (geoPt h a b t h0 h1) = (1 - t) * dist a b := by
  have hl := geoPt_dist_left h a b t h0 h1
  have hb := geoPt_bound h a b b t h0 h1
  simp only [dist_self, sq, mul_zero, add_zero] at hb
  rw [dist_comm b a] at hb
  have h2' : dist b (geoPt h a b t h0 h1) ≤ (1 - t) * dist a b := by
    have : dist b (geoPt h a b t h0 h1) ^ 2 ≤ ((1 - t) * dist a b) ^ 2 := by nlinarith
    have hnn : 0 ≤ (1 - t) * dist a b := mul_nonneg (by linarith) dist_nonneg
    nlinarith [sq_nonneg (dist b (geoPt h a b t h0 h1) - (1 - t) * dist a b),
               dist_nonneg (x := b) (y := geoPt h a b t h0 h1)]
  have htri : dist a b ≤ dist a (geoPt h a b t h0 h1) + dist (geoPt h a b t h0 h1) b := dist_triangle _ _ _
  rw [dist_comm (geoPt h a b t h0 h1) b] at htri
  linarith

private lemma geoPt_dist_le {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b : X) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hst : s ≤ t) :
    dist (geoPt h a b s hs0 hs1) (geoPt h a b t ht0 ht1) ≤ (t - s) * dist a b := by
  have hbound := geoPt_bound h a b (geoPt h a b s hs0 hs1) t ht0 ht1
  rw [dist_comm (geoPt h a b s hs0 hs1) a, geoPt_dist_left h a b s hs0 hs1,
      dist_comm (geoPt h a b s hs0 hs1) b, geoPt_dist_right h a b s hs0 hs1] at hbound
  have hsq : dist (geoPt h a b s hs0 hs1) (geoPt h a b t ht0 ht1) ^ 2 ≤ ((t - s) * dist a b) ^ 2 := by
    nlinarith
  have hnn : 0 ≤ (t - s) * dist a b := mul_nonneg (by linarith) dist_nonneg
  nlinarith [sq_nonneg (dist (geoPt h a b s hs0 hs1) (geoPt h a b t ht0 ht1) - (t - s) * dist a b),
             dist_nonneg (x := geoPt h a b s hs0 hs1) (y := geoPt h a b t ht0 ht1)]

private lemma finset_double_telescope (F : ℕ → ℕ → ℝ) (N M : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      (F i (j + 1) + F (i + 1) j - F i j - F (i + 1) (j + 1)) =
    F 0 M + F N 0 - F 0 0 - F N M := by
  have inner : ∀ i, ∑ j ∈ Finset.range M,
      (F i (j + 1) + F (i + 1) j - F i j - F (i + 1) (j + 1)) =
      (F i M - F i 0) - (F (i + 1) M - F (i + 1) 0) := by
    intro i
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  simp_rw [inner]
  clear inner
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma berg_nikolaev_rat {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b c d : X) (N M : ℕ) (hN : 0 < N) (hM : 0 < M) :
    dist a c ^ 2 + dist b d ^ 2 - dist a d ^ 2 - dist b c ^ 2 ≤
      ((M : ℝ) / N) * dist a b ^ 2 + ((N : ℝ) / M) * dist c d ^ 2 := by
  let p : ℕ → X := fun i =>
    if i = 0 then a
    else if hi : i < N then
      geoPt h a b ((i : ℝ) / N) (by positivity) ((div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast le_of_lt hi))
    else b
  let q : ℕ → X := fun j =>
    if j = 0 then d
    else if hj : j < M then
      geoPt h d c ((j : ℝ) / M) (by positivity) ((div_le_one (by exact_mod_cast hM)).2 (by exact_mod_cast le_of_lt hj))
    else c
  let F : ℕ → ℕ → ℝ := fun i j => dist (p i) (q j) ^ 2
  have hp0 : p 0 = a := by simp [p]
  have hpN : p N = b := by simp [p, Nat.ne_of_gt hN]
  have hq0 : q 0 = d := by simp [q]
  have hqM : q M = c := by simp [q, Nat.ne_of_gt hM]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hp_step : ∀ i < N, dist (p i) (p (i + 1)) ≤ dist a b / N := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [p, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      by_cases h1 : 1 < N
      · rw [dite_eq_left h1, geoPt_dist_left]; simp [div_eq_mul_inv, mul_comm]
      · have hN1 : N = 1 := by omega
        rw [dite_eq_right h1, hN1]; simp
    · have hi1 : i + 1 ≠ 0 := by omega
      simp only [p, hi0, hi1, ↓reduceIte, hi, dite_eq_left]
      by_cases h1 : i + 1 < N
      · rw [dite_eq_left h1]
        have hle : (i : ℝ) / N ≤ ((i + 1 : ℕ) : ℝ) / N := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hNpos); exact_mod_cast Nat.le_succ i
        have h := geoPt_dist_le h a b (by positivity) ((div_le_one hNpos).2 (by exact_mod_cast le_of_lt hi))
          (by positivity) ((div_le_one hNpos).2 (by exact_mod_cast le_of_lt h1)) hle
        have hsub : (((i + 1 : ℕ) : ℝ) / N - (i : ℝ) / N) * dist a b = dist a b / N := by
          push_cast; field_simp; ring
        linarith
      · rw [dite_eq_right h1, dist_comm, geoPt_dist_right]
        have hNi : N = i + 1 := by omega
        have hsub : (1 - (i : ℝ) / N) * dist a b = dist a b / N := by
          rw [hNi]; push_cast; field_simp; ring
        linarith
  have hq_step : ∀ j < M, dist (q j) (q (j + 1)) ≤ dist c d / M := by
    intro j hj
    rw [dist_comm c d]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [q, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      by_cases h1 : 1 < M
      · rw [dite_eq_left h1, geoPt_dist_left]; simp [div_eq_mul_inv, mul_comm]
      · have hM1 : M = 1 := by omega
        rw [dite_eq_right h1, hM1]; simp
    · have hj1 : j + 1 ≠ 0 := by omega
      simp only [q, hj0, hj1, ↓reduceIte, hj, dite_eq_left]
      by_cases h1 : j + 1 < M
      · rw [dite_eq_left h1]
        have hle : (j : ℝ) / M ≤ ((j + 1 : ℕ) : ℝ) / M := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hMpos); exact_mod_cast Nat.le_succ j
        have h := geoPt_dist_le h d c (by positivity) ((div_le_one hMpos).2 (by exact_mod_cast le_of_lt hj))
          (by positivity) ((div_le_one hMpos).2 (by exact_mod_cast le_of_lt h1)) hle
        have hsub : (((j + 1 : ℕ) : ℝ) / M - (j : ℝ) / M) * dist d c = dist d c / M := by
          push_cast; field_simp; ring
        linarith
      · rw [dite_eq_right h1, dist_comm, geoPt_dist_right]
        have hMj : M = j + 1 := by omega
        have hsub : (1 - (j : ℝ) / M) * dist d c = dist d c / M := by
          rw [hMj]; push_cast; field_simp; ring
        linarith
  have hcell : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range M,
      F i (j + 1) + F (i + 1) j - F i j - F (i + 1) (j + 1) ≤
      (dist a b / N) ^ 2 + (dist c d / M) ^ 2 := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have hquad := quadrilateral_sq_of_catZero h (p i) (p (i + 1)) (q (j + 1)) (q j)
    have hdp := hp_step i hi
    have hdq := hq_step j hj
    have hdp2 : dist (p i) (p (i + 1)) ^ 2 ≤ (dist a b / N) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdp 2
    have hdq2 : dist (q (j + 1)) (q j) ^ 2 ≤ (dist c d / M) ^ 2 := by
      rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hdq 2
    dsimp only [F]
    rw [dist_comm (q j) (p i)] at hquad
    linarith
  have hsum : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      (F i (j + 1) + F (i + 1) j - F i j - F (i + 1) (j + 1)) ≤
      ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range M, ((dist a b / N) ^ 2 + (dist c d / M) ^ 2) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hcell i hi j hj
  rw [finset_double_telescope] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  dsimp only [F] at hsum
  rw [hp0, hpN, hq0, hqM] at hsum
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hrhs : (N : ℝ) * ((M : ℝ) * ((dist a b / N) ^ 2 + (dist c d / M) ^ 2)) =
      ((M : ℝ) / N) * dist a b ^ 2 + ((N : ℝ) / M) * dist c d ^ 2 := by
    field_simp
  linarith

/-- Berg–Nikolaev (2008) 4-point CAT(0) inequality from `OAI`'s `HasCATZeroSegments`. -/
theorem berg_nikolaev_of_catZero {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 - dist a d ^ 2 - dist b c ^ 2 ≤
      2 * dist a b * dist c d := by
  set L := dist a c ^ 2 + dist b d ^ 2 - dist a d ^ 2 - dist b c ^ 2
  set A := dist a b
  set B := dist c d
  have hA : 0 ≤ A := dist_nonneg
  have hB : 0 ≤ B := dist_nonneg
  by_contra hlt
  push Not at hlt
  set δ := L - 2 * A * B
  have hδ : 0 < δ := by linarith
  by_cases hA0 : A = 0
  · obtain ⟨M, hM⟩ := exists_nat_gt (B ^ 2 / δ)
    have hMpos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := by omega
      rw [hM0] at hM
      have : 0 ≤ B ^ 2 / δ := by positivity
      linarith
    have hbound := berg_nikolaev_rat h a b c d 1 M (by norm_num) hMpos
    change L ≤ ((M : ℝ) / (1 : ℕ)) * A ^ 2 + ((1 : ℕ) / (M : ℝ)) * B ^ 2 at hbound
    rw [hA0] at hbound
    have hδ_eq : δ = L := by dsimp [δ]; rw [hA0]; ring
    have hMreal : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hlt2 : B ^ 2 / M < δ := (div_lt_iff₀ hMreal).2 (by linarith [(div_lt_iff₀ hδ).1 hM])
    simp only [Nat.cast_one, sq, mul_zero, zero_add, one_div] at hbound
    have : (M : ℝ)⁻¹ * B ^ 2 = B ^ 2 / M := by ring
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    by_cases hB0 : B = 0
    · obtain ⟨N, hN⟩ := exists_nat_gt (A ^ 2 / δ)
      have hNpos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0] at hN
        have : 0 ≤ A ^ 2 / δ := by positivity
        linarith
      have hbound := berg_nikolaev_rat h a b c d N 1 hNpos (by norm_num)
      change L ≤ ((1 : ℕ) / (N : ℝ)) * A ^ 2 + ((N : ℕ) / (1 : ℕ)) * B ^ 2 at hbound
      rw [hB0] at hbound
      have hδ_eq : δ = L := by dsimp [δ]; rw [hB0]; ring
      have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hlt2 : A ^ 2 / N < δ := (div_lt_iff₀ hNreal).2 (by linarith [(div_lt_iff₀ hδ).1 hN])
      simp only [Nat.cast_one, sq, mul_zero, add_zero, one_div] at hbound
      have : (N : ℝ)⁻¹ * A ^ 2 = A ^ 2 / N := by ring
      linarith
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      set r0 := B / A
      have hr0 : 0 < r0 := div_pos hBpos hApos
      set ε := min 1 (Real.sqrt (δ * r0) / (2 * A))
      have hε : 0 < ε := lt_min (by norm_num) (div_pos (Real.sqrt_pos.2 (mul_pos hδ hr0)) (by linarith))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r0 < r0 + ε by linarith)
      have hqpos : (0 : ℚ) < q := by
        have : (0 : ℝ) < (q : ℝ) := lt_trans hr0 hq1
        exact_mod_cast this
      have hnum : 0 < q.num := Rat.num_pos.2 hqpos
      let M : ℕ := q.num.toNat
      let N : ℕ := q.den
      have hMpos : 0 < M := by omega
      have hNpos : 0 < N := q.pos
      have hq_eq : (q : ℝ) = (M : ℝ) / (N : ℝ) := by
        rw [Rat.cast_def]
        have : (M : ℝ) = (q.num : ℝ) := by
          dsimp [M]; exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum)
        rw [this]
      have hbound := berg_nikolaev_rat h a b c d N M hNpos hMpos
      change L ≤ ((M : ℝ) / N) * A ^ 2 + ((N : ℝ) / M) * B ^ 2 at hbound
      rw [← hq_eq] at hbound
      have hinv : (N : ℝ) / M = ((q : ℝ))⁻¹ := by rw [hq_eq, inv_div]
      rw [hinv] at hbound
      have hqr : (0 : ℝ) < (q : ℝ) := lt_trans hr0 hq1
      have hident : (q : ℝ) * A ^ 2 + (q : ℝ)⁻¹ * B ^ 2 - 2 * A * B =
          ((q : ℝ) * A - B) ^ 2 / (q : ℝ) := by field_simp; ring
      have hdiff1 : 0 < (q : ℝ) * A - B := by
        have : B = r0 * A := by dsimp [r0]; field_simp
        nlinarith
      have hdiff2 : (q : ℝ) * A - B < ε * A := by
        have : B = r0 * A := by dsimp [r0]; field_simp
        nlinarith
      have hε2 : ε * A ≤ Real.sqrt (δ * r0) / 2 := by
        have hmin : ε ≤ Real.sqrt (δ * r0) / (2 * A) := min_le_right _ _
        have := mul_le_mul_of_nonneg_right hmin (le_of_lt hApos)
        calc ε * A ≤ Real.sqrt (δ * r0) / (2 * A) * A := this
          _ = Real.sqrt (δ * r0) / 2 := by field_simp
      have hδr0 : 0 < δ * r0 := mul_pos hδ hr0
      have hsq : ((q : ℝ) * A - B) ^ 2 < δ * r0 := by
        have h1 : ((q : ℝ) * A - B) ^ 2 < (Real.sqrt (δ * r0) / 2) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (δ * r0)]
        have h2 : (Real.sqrt (δ * r0) / 2) ^ 2 = (δ * r0) / 4 := by
          rw [div_pow, Real.sq_sqrt (le_of_lt hδr0)]; norm_num
        linarith
      have hdiv : ((q : ℝ) * A - B) ^ 2 / (q : ℝ) < δ := by
        rw [div_lt_iff₀ hqr]
        have : δ * r0 < δ * (q : ℝ) := mul_lt_mul_of_pos_left hq1 hδ
        linarith
      linarith

/-- Ptolemy inequality from `HasCATZeroSegments`. -/
theorem ptolemy_of_catZero {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  set x := dist a b; set y := dist b c; set z := dist c d; set w := dist a d
  set e := dist a c; set f := dist b d
  have hx : 0 ≤ x := dist_nonneg; have hy : 0 ≤ y := dist_nonneg
  have hz : 0 ≤ z := dist_nonneg; have hw0 : 0 ≤ w := dist_nonneg
  have he : 0 ≤ e := dist_nonneg; have hf : 0 ≤ f := dist_nonneg
  by_cases hxyzw : x * w * y * z = 0
  · rcases mul_eq_zero.mp hxyzw with hxyw | hz0
    · rcases mul_eq_zero.mp hxyw with hxw | hy0
      · rcases mul_eq_zero.mp hxw with hx0 | hwz
        · have heq1 : e = y := by
            have := dist_triangle a b c; have := dist_triangle b a c; rw [dist_comm b a] at *; linarith
          have heq2 : f = w := by
            have := dist_triangle b a d; have := dist_triangle a b d; rw [dist_comm b a] at *; linarith
          change e * f ≤ x * z + w * y; rw [heq1, heq2]; nlinarith
        · have heq1 : e = z := by
            have := dist_triangle a d c; have := dist_triangle d a c; rw [dist_comm d a, dist_comm d c] at *; linarith
          have heq2 : f = x := by
            have h1 := dist_triangle b a d
            have h2 := dist_triangle a d b
            rw [dist_comm b a] at h1
            rw [dist_comm d b] at h2
            change dist b d = dist a b
            have : dist a d = 0 := hwz
            linarith
          change e * f ≤ x * z + w * y; rw [heq1, heq2]; nlinarith
      · have heq1 : e = x := by
          have := dist_triangle a b c; have := dist_triangle a c b; rw [dist_comm c b] at *; linarith
        have heq2 : f = z := by
          have := dist_triangle b c d; have := dist_triangle c b d; rw [dist_comm c b] at *; linarith
        change e * f ≤ x * z + w * y; rw [heq1, heq2]; nlinarith
    · have heq1 : e = w := by
        have := dist_triangle a c d; have := dist_triangle a d c; rw [dist_comm d c] at *; linarith
      have heq2 : f = y := by
        have := dist_triangle b c d; have := dist_triangle b d c; rw [dist_comm d c] at *; linarith
      change e * f ≤ x * z + w * y; rw [heq1, heq2]; nlinarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx (fun h0 => hxyzw (by simp [← h0]))
    have hwpos : 0 < w := lt_of_le_of_ne hw0 (fun h0 => hxyzw (by simp [← h0]))
    have hypos : 0 < y := lt_of_le_of_ne hy (fun h0 => hxyzw (by simp [← h0]))
    have hzpos : 0 < z := lt_of_le_of_ne hz (fun h0 => hxyzw (by simp [← h0]))
    have h1pos : 0 < x * w + y * z := by positivity
    have h2pos : 0 < x * y + z * w := by positivity
    let u := (x * w) / (x * w + y * z)
    let v := (x * y) / (x * y + z * w)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := (div_le_one h1pos).2 (by nlinarith)
    have hv0 : 0 ≤ v := by positivity
    have hv1 : v ≤ 1 := (div_le_one h2pos).2 (by nlinarith)
    have hmain := weighted_quad h a b c d hu0 hu1 hv0 hv1
    have hAMGM : 2 * ((x * w * y * z) / ((x * w + y * z) * (x * y + z * w))) * e * f ≤
        u * (1 - u) * e ^ 2 + v * (1 - v) * f ^ 2 := by
      have hsq : 0 ≤ (e * (x * y + z * w) - f * (x * w + y * z)) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ (x * w * y * z) / ((x * w + y * z) ^ 2 * (x * y + z * w) ^ 2) := by positivity
      have hkey : u * (1 - u) * e ^ 2 + v * (1 - v) * f ^ 2 -
          2 * ((x * w * y * z) / ((x * w + y * z) * (x * y + z * w))) * e * f =
          ((x * w * y * z) / ((x * w + y * z) ^ 2 * (x * y + z * w) ^ 2)) *
            (e * (x * y + z * w) - f * (x * w + y * z)) ^ 2 := by
        dsimp [u, v]; field_simp; ring
      nlinarith
    have hRHS : (1 - u) * (1 - v) * x ^ 2 + u * (1 - v) * y ^ 2 + u * v * z ^ 2 + (1 - u) * v * w ^ 2 =
        2 * ((x * w * y * z) / ((x * w + y * z) * (x * y + z * w))) * (x * z + w * y) := by
      dsimp [u, v]; field_simp; ring
    have hcoef : 0 < 2 * ((x * w * y * z) / ((x * w + y * z) * (x * y + z * w))) := by positivity
    change e * f ≤ x * z + w * y
    nlinarith

/-- Combined `BN + 2·Ptol ≥ 0` inequality directly from `OAI`'s `HasCATZeroSegments`,
    feeding straight into `PentagramC5.pentagram_cat0_lower_bound`! -/
theorem bnPtol_of_catZero {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (p0 p1 p2 p3 : X) :
    (dist p0 p2 + dist p1 p3) ^ 2 ≤
      (dist p0 p1 + dist p2 p3) ^ 2 + 4 * dist p1 p2 * dist p0 p3 := by
  have hbn := berg_nikolaev_of_catZero h p0 p3 p2 p1
  rw [dist_comm p3 p1, dist_comm p3 p2, dist_comm p2 p1] at hbn
  have hpt := ptolemy_of_catZero h p0 p1 p2 p3
  linarith

#print axioms quadrilateral_sq_of_catZero
#print axioms berg_nikolaev_of_catZero
#print axioms ptolemy_of_catZero
#print axioms bnPtol_of_catZero

end PentagramC5

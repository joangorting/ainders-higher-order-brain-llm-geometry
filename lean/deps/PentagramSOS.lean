import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The Five-Party Golden-Ratio Pentagram Law (Core SOS & Rigidity Kernel Proof)

Proves in Lean 4.34.1 (0 warnings, 0 sorry, standard axioms only):
1. `pentagram_sos_identity`: Exact 9-square real-Fourier Q(√5) identity.
2. `pentagram_cat0_lower_bound`: For any nonnegative `u y : Fin 5 → ℝ` satisfying the 5
   cyclic CAT(0) inequalities `BN_i + 2·Ptol_i ≥ 0` and `E_i ≤ M`, we have
   `((2 + √5) / 5) * ∑ y ≤ M`.
3. `pentagram_rigidity`: Equality forces `u i = u 0` and `y i = ((1 + √5)/2) * u 0`
   for all `i : Fin 5` (unique regular-pentagon extremal rigidity).
-/

namespace PentagramC5

noncomputable def s5 : ℝ := Real.sqrt 5
noncomputable def phi : ℝ := (1 + s5) / 2
noncomputable def rGold : ℝ := (2 + s5) / 5

private lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma s5_gt_two : (2 : ℝ) < s5 := by
  rw [s5]
  have h : (2 : ℝ) = Real.sqrt 4 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma s5_lt_three : s5 < (3 : ℝ) := by
  rw [s5]
  have h : (3 : ℝ) = Real.sqrt 9 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma s5_pos : (0 : ℝ) < s5 := by linarith [s5_gt_two]
private lemma c1_pos : (0 : ℝ) < 3 * (s5 - 2) := by linarith [s5_gt_two]
private lemma c2_pos : (0 : ℝ) < (8 + s5) / 3 := by linarith [s5_pos]
private lemma c3_pos : (0 : ℝ) < (3 - s5) / 2 := by linarith [s5_lt_three]
private lemma c4_pos : (0 : ℝ) < (13 - s5) / 8 := by linarith [s5_lt_three]
private lemma w1_pos : (0 : ℝ) < (5 + s5) / 20 := by linarith [s5_pos]
private lemma w2_pos : (0 : ℝ) < (5 - s5) / 20 := by linarith [s5_lt_three]

noncomputable def S0 (v : Fin 5 → ℝ) : ℝ := v 0 + v 1 + v 2 + v 3 + v 4
noncomputable def C1 (v : Fin 5 → ℝ) : ℝ :=
  v 0 + ((s5 - 1) / 4) * (v 1 + v 4) - ((s5 + 1) / 4) * (v 2 + v 3)
noncomputable def S1 (v : Fin 5 → ℝ) : ℝ :=
  (v 1 - v 4) + ((s5 - 1) / 2) * (v 2 - v 3)
noncomputable def C2 (v : Fin 5 → ℝ) : ℝ :=
  v 0 - ((s5 + 1) / 4) * (v 1 + v 4) + ((s5 - 1) / 4) * (v 2 + v 3)
noncomputable def S2 (v : Fin 5 → ℝ) : ℝ :=
  (v 1 - v 4) - ((s5 + 1) / 2) * (v 2 - v 3)

noncomputable def q0 (U Y : ℝ) : ℝ := 4 * (U - ((s5 - 1) / 2) * Y) ^ 2
noncomputable def q1 (U Y : ℝ) : ℝ :=
  3 * (s5 - 2) * (U - ((s5 + 1) / 6) * Y) ^ 2 + ((8 + s5) / 3) * Y ^ 2
noncomputable def q2 (U Y : ℝ) : ℝ :=
  ((3 - s5) / 2) * (U - ((s5 - 1) / 4) * Y) ^ 2 + ((13 - s5) / 8) * Y ^ 2

noncomputable def bookSOS (u y : Fin 5 → ℝ) : ℝ :=
  (1 / 5 : ℝ) * q0 (S0 u) (S0 y)
  + (2 / 5 : ℝ) * q1 (C1 u) (C1 y)
  + ((5 + s5) / 20) * q1 (S1 u) (S1 y)
  + (2 / 5 : ℝ) * q2 (C2 u) (C2 y)
  + ((5 - s5) / 20) * q2 (S2 u) (S2 y)

noncomputable def bnPtol (u y : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (u (i + 2) + u (i + 4)) ^ 2 + 4 * u (i + 3) * y (i + 3) - (y i + y (i + 1)) ^ 2

noncomputable def evenCycle (u y : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (u (i + 4) + u (i + 1)) + (y (i + 4) + y i + y (i + 1))

noncomputable def weightW (u y : Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  (3 - s5) * u i + phi * (u (i + 4) + u (i + 1)) + (y (i + 4) + y (i + 1))

theorem bookSOS_nonneg (u y : Fin 5 → ℝ) : 0 ≤ bookSOS u y := by
  unfold bookSOS q0 q1 q2
  have h1 := c1_pos; have h2 := c2_pos; have h3 := c3_pos; have h4 := c4_pos
  have hw1 := w1_pos; have hw2 := w2_pos
  positivity

private lemma poly_identity_raw (u0 u1 u2 u3 u4 y0 y1 y2 y3 y4 t : ℝ) (ht : t ^ 2 = 5) :
    ((u2 + u4) ^ 2 + 4 * u3 * y3 - (y0 + y1) ^ 2)
    + ((u3 + u0) ^ 2 + 4 * u4 * y4 - (y1 + y2) ^ 2)
    + ((u4 + u1) ^ 2 + 4 * u0 * y0 - (y2 + y3) ^ 2)
    + ((u0 + u2) ^ 2 + 4 * u1 * y1 - (y3 + y4) ^ 2)
    + ((u1 + u3) ^ 2 + 4 * u2 * y2 - (y4 + y0) ^ 2)
    + (((2 + t) / 5) * (y0 + y1 + y2 + y3 + y4) - (u4 + u1 + y4 + y0 + y1))
        * ((3 - t) * u0 + ((1 + t) / 2) * (u4 + u1) + (y4 + y1))
    + (((2 + t) / 5) * (y0 + y1 + y2 + y3 + y4) - (u0 + u2 + y0 + y1 + y2))
        * ((3 - t) * u1 + ((1 + t) / 2) * (u0 + u2) + (y0 + y2))
    + (((2 + t) / 5) * (y0 + y1 + y2 + y3 + y4) - (u1 + u3 + y1 + y2 + y3))
        * ((3 - t) * u2 + ((1 + t) / 2) * (u1 + u3) + (y1 + y3))
    + (((2 + t) / 5) * (y0 + y1 + y2 + y3 + y4) - (u2 + u4 + y2 + y3 + y4))
        * ((3 - t) * u3 + ((1 + t) / 2) * (u2 + u4) + (y2 + y4))
    + (((2 + t) / 5) * (y0 + y1 + y2 + y3 + y4) - (u3 + u0 + y3 + y4 + y0))
        * ((3 - t) * u4 + ((1 + t) / 2) * (u3 + u0) + (y3 + y0))
    + (1 / 5 : ℝ) * (4 * ((u0 + u1 + u2 + u3 + u4) - ((t - 1) / 2) * (y0 + y1 + y2 + y3 + y4)) ^ 2)
    + (2 / 5 : ℝ) * (3 * (t - 2) * ((u0 + ((t - 1) / 4) * (u1 + u4) - ((t + 1) / 4) * (u2 + u3))
        - ((t + 1) / 6) * (y0 + ((t - 1) / 4) * (y1 + y4) - ((t + 1) / 4) * (y2 + y3))) ^ 2
        + ((8 + t) / 3) * (y0 + ((t - 1) / 4) * (y1 + y4) - ((t + 1) / 4) * (y2 + y3)) ^ 2)
    + ((5 + t) / 20) * (3 * (t - 2) * (((u1 - u4) + ((t - 1) / 2) * (u2 - u3))
        - ((t + 1) / 6) * ((y1 - y4) + ((t - 1) / 2) * (y2 - y3))) ^ 2
        + ((8 + t) / 3) * ((y1 - y4) + ((t - 1) / 2) * (y2 - y3)) ^ 2)
    + (2 / 5 : ℝ) * (((3 - t) / 2) * ((u0 - ((t + 1) / 4) * (u1 + u4) + ((t - 1) / 4) * (u2 + u3))
        - ((t - 1) / 4) * (y0 - ((t + 1) / 4) * (y1 + y4) + ((t - 1) / 4) * (y2 + y3))) ^ 2
        + ((13 - t) / 8) * (y0 - ((t + 1) / 4) * (y1 + y4) + ((t - 1) / 4) * (y2 + y3)) ^ 2)
    + ((5 - t) / 20) * (((3 - t) / 2) * (((u1 - u4) - ((t + 1) / 2) * (u2 - u3))
        - ((t - 1) / 4) * ((y1 - y4) - ((t + 1) / 2) * (y2 - y3))) ^ 2
        + ((13 - t) / 8) * ((y1 - y4) - ((t + 1) / 2) * (y2 - y3)) ^ 2)
    = 0 := by
  linear_combination ((11*t^4*(y2^2 - 2*y2*y3 + y3^2) + 10*t^3*(-12*u2*y2 + 12*u2*y3 + 12*u3*y2 - 12*u3*y3 + y1^2 - 4*y1*y3 + 2*y1*y4 + y2^2 + 2*y2*y3 - 4*y2*y4 + y3^2 + y4^2) + 2*t^2*(-72*u1*y1 + 144*u1*y3 - 72*u1*y4 + 168*u2^2 - 336*u2*u3 - 84*u2*y2 - 60*u2*y3 + 144*u2*y4 + 168*u3^2 + 144*u3*y1 - 60*u3*y2 - 84*u3*y3 - 72*u4*y1 + 144*u4*y2 - 72*u4*y4 + 88*y0*y1 - 88*y0*y2 - 88*y0*y3 + 88*y0*y4 + 15*y1^2 + 88*y1*y2 - 148*y1*y3 - 58*y1*y4 + 58*y2^2 + 32*y2*y3 - 148*y2*y4 + 58*y3^2 + 88*y3*y4 + 15*y4^2) + 10*t*(-96*u0*y1 + 96*u0*y2 + 96*u0*y3 - 96*u0*y4 + 48*u1^2 - 192*u1*u3 + 96*u1*u4 - 96*u1*y0 - 96*u1*y2 + 96*u1*y3 + 96*u1*y4 + 48*u2^2 + 96*u2*u3 - 192*u2*u4 + 96*u2*y0 - 96*u2*y1 + 12*u2*y2 - 108*u2*y3 + 96*u2*y4 + 48*u3^2 + 96*u3*y0 + 96*u3*y1 - 108*u3*y2 + 12*u3*y3 - 96*u3*y4 + 48*u4^2 - 96*u4*y0 + 96*u4*y1 + 96*u4*y2 - 96*u4*y3 + 16*y0^2 - 32*y0*y1 + 16*y0*y2 + 16*y0*y3 - 32*y0*y4 + 11*y1^2 - 32*y1*y2 + 36*y1*y3 + 6*y1*y4 + 11*y2^2 - 42*y2*y3 + 36*y2*y4 + 11*y3^2 - 32*y3*y4 + 11*y4^2) + 5376*u0*u1 - 5376*u0*u2 - 5376*u0*u3 + 5376*u0*u4 - 2304*u0*y0 + 2112*u0*y1 - 960*u0*y2 - 960*u0*y3 + 2112*u0*y4 - 864*u1^2 + 5376*u1*u2 - 1920*u1*u3 - 7104*u1*u4 + 2112*u1*y0 - 1776*u1*y1 + 2112*u1*y2 - 2016*u1*y3 - 432*u1*y4 - 2160*u2^2 + 6240*u2*u3 - 1920*u2*u4 - 960*u2*y0 + 2112*u2*y1 - 984*u2*y2 + 1848*u2*y3 - 2016*u2*y4 - 2160*u3^2 + 5376*u3*u4 - 960*u3*y0 - 2016*u3*y1 + 1848*u3*y2 - 984*u3*y3 + 2112*u3*y4 - 864*u4^2 + 2112*u4*y0 - 432*u4*y1 - 2016*u4*y2 + 2112*u4*y3 - 1776*u4*y4 + 2016*y0^2 + 4368*y0*y1 + 1296*y0*y2 + 1296*y0*y3 + 4368*y0*y4 + 2826*y1^2 + 4368*y1*y2 - 1944*y1*y3 + 2916*y1*y4 + 4041*y2^2 + 3558*y2*y3 - 1944*y2*y4 + 4041*y3^2 + 4368*y3*y4 + 2826*y4^2)/7680) * ht

/-- Core exact algebraic identity over Q(√5):
    ∑ (BN_i + 2·Ptol_i) + ∑ (rGold·∑y - E_i)·W_i + bookSOS(u, y) = 0. -/
theorem pentagram_sos_identity (u y : Fin 5 → ℝ) :
    (∑ i : Fin 5, bnPtol u y i)
    + (∑ i : Fin 5, (rGold * (∑ j : Fin 5, y j) - evenCycle u y i) * weightW u y i)
    + bookSOS u y = 0 := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
  dsimp only [bnPtol, evenCycle, weightW, bookSOS, q0, q1, q2, S0, C1, S1, C2, S2, rGold, phi]
  have hfin : (0 : Fin 5) + 1 = 1 ∧ (0 : Fin 5) + 2 = 2 ∧ (0 : Fin 5) + 3 = 3 ∧ (0 : Fin 5) + 4 = 4 ∧
      (1 : Fin 5) + 1 = 2 ∧ (1 : Fin 5) + 2 = 3 ∧ (1 : Fin 5) + 3 = 4 ∧ (1 : Fin 5) + 4 = 0 ∧
      (2 : Fin 5) + 1 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧ (2 : Fin 5) + 3 = 0 ∧ (2 : Fin 5) + 4 = 1 ∧
      (3 : Fin 5) + 1 = 4 ∧ (3 : Fin 5) + 2 = 0 ∧ (3 : Fin 5) + 3 = 1 ∧ (3 : Fin 5) + 4 = 2 ∧
      (4 : Fin 5) + 1 = 0 ∧ (4 : Fin 5) + 2 = 1 ∧ (4 : Fin 5) + 3 = 2 ∧ (4 : Fin 5) + 4 = 3 := by
    decide
  rcases hfin with ⟨h01, h02, h03, h04, h11, h12, h13, h14, h21, h22, h23, h24,
    h31, h32, h33, h34, h41, h42, h43, h44⟩
  simp only [h01, h02, h03, h04, h11, h12, h13, h14, h21, h22, h23, h24,
    h31, h32, h33, h34, h41, h42, h43, h44]
  have := poly_identity_raw (u 0) (u 1) (u 2) (u 3) (u 4) (y 0) (y 1) (y 2) (y 3) (y 4) s5 s5_sq
  linarith

/-- Main Golden-Ratio CAT(0) Lower Bound Theorem. -/
theorem pentagram_cat0_lower_bound (u y : Fin 5 → ℝ) (M : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hy : ∀ i, 0 ≤ y i)
    (hcat : ∀ i, 0 ≤ bnPtol u y i)
    (heven : ∀ i, evenCycle u y i ≤ M)
    (hpos : 0 < ∑ i : Fin 5, weightW u y i) :
    rGold * (∑ i : Fin 5, y i) ≤ M := by
  by_contra hlt
  push Not at hlt
  have hW_nonneg : ∀ i, 0 ≤ weightW u y i := by
    intro i
    unfold weightW phi
    have h3 : 0 ≤ 3 - s5 := by linarith [s5_lt_three]
    have hphi : 0 ≤ (1 + s5) / 2 := by linarith [s5_pos]
    have := hu i; have := hu (i + 4); have := hu (i + 1)
    have := hy (i + 4); have := hy (i + 1)
    nlinarith
  have h1 : 0 ≤ ∑ i : Fin 5, bnPtol u y i := Finset.sum_nonneg (fun i _ => hcat i)
  have h2 : 0 < ∑ i : Fin 5, (rGold * (∑ j : Fin 5, y j) - evenCycle u y i) * weightW u y i := by
    have hdiff : ∀ i, (rGold * (∑ j : Fin 5, y j) - M) * weightW u y i
        ≤ (rGold * (∑ j : Fin 5, y j) - evenCycle u y i) * weightW u y i := by
      intro i
      exact mul_le_mul_of_nonneg_right (by linarith [heven i]) (hW_nonneg i)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hdiff i)
    rw [← Finset.mul_sum] at hsum
    have hstrict : 0 < (rGold * (∑ j : Fin 5, y j) - M) * ∑ i : Fin 5, weightW u y i :=
      mul_pos (by linarith) hpos
    linarith
  have h3 := bookSOS_nonneg u y
  linarith [pentagram_sos_identity u y]

private lemma const_of_fourier_zero (v : Fin 5 → ℝ)
    (hc1 : C1 v = 0) (hs1 : S1 v = 0) (hc2 : C2 v = 0) (hs2 : S2 v = 0) :
    ∀ i : Fin 5, v i = v 0 := by
  unfold C1 at hc1; unfold S1 at hs1; unfold C2 at hc2; unfold S2 at hs2
  have hs : s5 ≠ 0 := ne_of_gt s5_pos
  have h23 : v 2 = v 3 := by
    have h : s5 * (v 2 - v 3) = 0 := by linarith
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hs
    · linarith
  have h14 : v 1 = v 4 := by linarith
  have h12 : v 1 = v 2 := by
    have h : s5 * (v 1 - v 2) = 0 := by linear_combination hc1 - hc2 + (s5 / 2) * h14 - (s5 / 2) * h23
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hs
    · linarith
  have h01 : v 0 = v 1 := by rw [← h14, ← h23, ← h12] at hc1; linarith
  intro i
  fin_cases i <;> dsimp <;> linarith

private lemma eq_zero_of_mul_sq_eq_zero {c x : ℝ} (hc : 0 < c) (h : c * x ^ 2 = 0) : x = 0 := by
  have hx2 : x ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hc)
  exact sq_eq_zero_iff.mp hx2

private lemma q_zero_imp {a b c U Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a * (U - c * Y) ^ 2 + b * Y ^ 2 = 0) : U = 0 ∧ Y = 0 := by
  have h1 : 0 ≤ a * (U - c * Y) ^ 2 := by positivity
  have h2 : 0 ≤ b * Y ^ 2 := by positivity
  have hY : Y = 0 := eq_zero_of_mul_sq_eq_zero hb (by linarith)
  rw [hY, mul_zero, sub_zero] at h
  have hU : U = 0 := eq_zero_of_mul_sq_eq_zero ha (by linarith)
  exact ⟨hU, hY⟩

/-- Extremal Rigidity: `bookSOS u y = 0` forces `u i = u 0` and `y i = phi * u 0`
    for all `i : Fin 5` (unique regular-pentagon metric up to scale). -/
theorem pentagram_rigidity (u y : Fin 5 → ℝ) (h0 : bookSOS u y = 0) :
    (∀ i : Fin 5, u i = u 0) ∧ (∀ i : Fin 5, y i = phi * u 0) := by
  have hc1 := c1_pos; have hc2 := c2_pos; have hc3 := c3_pos; have hc4 := c4_pos
  have hw1 := w1_pos; have hw2 := w2_pos
  have hq0 : 0 ≤ q0 (S0 u) (S0 y) := by unfold q0; positivity
  have hq1c : 0 ≤ q1 (C1 u) (C1 y) := by unfold q1; positivity
  have hq1s : 0 ≤ q1 (S1 u) (S1 y) := by unfold q1; positivity
  have hq2c : 0 ≤ q2 (C2 u) (C2 y) := by unfold q2; positivity
  have hq2s : 0 ≤ q2 (S2 u) (S2 y) := by unfold q2; positivity
  unfold bookSOS at h0
  have h_q0 : q0 (S0 u) (S0 y) = 0 := by nlinarith
  have h_q1c : q1 (C1 u) (C1 y) = 0 := by nlinarith
  have h_q1s : q1 (S1 u) (S1 y) = 0 := by nlinarith
  have h_q2c : q2 (C2 u) (C2 y) = 0 := by nlinarith
  have h_q2s : q2 (S2 u) (S2 y) = 0 := by nlinarith
  rcases q_zero_imp hc1 hc2 h_q1c with ⟨hC1u, hC1y⟩
  rcases q_zero_imp hc1 hc2 h_q1s with ⟨hS1u, hS1y⟩
  rcases q_zero_imp hc3 hc4 h_q2c with ⟨hC2u, hC2y⟩
  rcases q_zero_imp hc3 hc4 h_q2s with ⟨hS2u, hS2y⟩
  have hS0 : S0 u - ((s5 - 1) / 2) * S0 y = 0 :=
    eq_zero_of_mul_sq_eq_zero (by norm_num : (0 : ℝ) < 4) h_q0
  have hu_const := const_of_fourier_zero u hC1u hS1u hC2u hS2u
  have hy_const := const_of_fourier_zero y hC1y hS1y hC2y hS2y
  have hy0 : y 0 = phi * u 0 := by
    unfold S0 at hS0
    rw [hu_const 1, hu_const 2, hu_const 3, hu_const 4,
        hy_const 1, hy_const 2, hy_const 3, hy_const 4] at hS0
    unfold phi
    have hs := s5_sq
    linear_combination -((1 + s5) / 10) * hS0 - (y 0 / 4) * hs
  exact ⟨hu_const, fun i => by rw [hy_const i, hy0]⟩

/-- Regular pentagon realization: at `u i = 1`, `y i = phi`, all five 3-diagonal even cycles
    equal `rGold * (5 * phi)` and the perimeter cycle `5` is strictly smaller. -/
theorem pentagram_regular_ratio :
    (∀ i : Fin 5, evenCycle (fun _ => 1) (fun _ => phi) i = rGold * (∑ _j : Fin 5, phi)) ∧
    (∑ _i : Fin 5, (1 : ℝ)) < rGold * (∑ _j : Fin 5, phi) := by
  have hs := s5_sq
  have hgt := s5_gt_two
  constructor
  · intro i
    unfold evenCycle rGold phi
    rw [Fin.sum_univ_five]
    nlinarith
  · unfold rGold phi
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    nlinarith

#print axioms pentagram_sos_identity
#print axioms pentagram_cat0_lower_bound
#print axioms pentagram_rigidity
#print axioms pentagram_regular_ratio

end PentagramC5

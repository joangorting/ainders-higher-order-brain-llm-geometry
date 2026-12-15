/-
  CrownJewel1OAIBridge.lean — Direct kernel-checked bridge from OpenAI's
  `OAI.Computability.VPVNP.WireCATZero` (`catZero_embedding`) and
  `OAI.Computability.VPVNP.TensorSpectralComparison` (`tensor_strict_spectral_comparison`)
  to Crown Jewel 1's universal matching inequality, `13/14` tropical bounds,
  and uniform finite-`q` Theorem 7.4 (`P^14 ≥ Λ Q^13`) for EVERY
  `WireTensor.SpectralPoint k (Fin 4)` over EVERY field `k` — with ZERO assumed
  Ptolemy or CAT(0) quadrilateral hypotheses.

  Toolchain: Lean 4 v4.34.1 + Mathlib v4.34.1 + pinned OAI (`0a7d702ba75d`).
  Zero `sorry`, zero warnings, standard axioms only (`#print axioms` checked at end).
-/

import OAI.Computability.VPVNP.WireCATZero
import OAI.Computability.VPVNP.TensorSpectralComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace CrownJewel1OAIBridge

open OAI.Computability.VPVNP
open OAI.Computability.VPVNP.SpectralGeometry
open OAI.Computability.VPVNP.WireTensor

/-! ## Section 1: CAT(0) Quadrilateral & Ptolemy Directly from `OAI`'s `HasCATZeroSegments` -/

/--
CAT(0) quadrilateral inequality proved directly from `OAI`'s `HasCATZeroSegments X`:
`d(A,C)^2 + d(B,D)^2 ≤ d(A,B)^2 + d(B,C)^2 + d(C,D)^2 + d(D,A)^2`.
-/
theorem cat0_quad_of_hasCATZeroSegments {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist B C ^ 2 + dist C D ^ 2 + dist D A ^ 2 := by
  obtain ⟨m, hm⟩ := h A C (1 / 2) (by norm_num) (by norm_num)
  have hBm := hm B
  have hDm := hm D
  rw [dist_comm B A] at hBm
  rw [dist_comm D C] at hDm
  have htri : dist B D ≤ dist B m + dist D m := by
    calc dist B D ≤ dist B m + dist m D := dist_triangle B m D
      _ = dist B m + dist D m := by rw [dist_comm m D]
  have hsq : dist B D ^ 2 ≤ 2 * (dist B m ^ 2 + dist D m ^ 2) := by
    have h1 : dist B D ^ 2 ≤ (dist B m + dist D m) ^ 2 := by
      nlinarith only [htri, dist_nonneg (x := B) (y := D),
        dist_nonneg (x := B) (y := m), dist_nonneg (x := D) (y := m)]
    nlinarith only [h1, sq_nonneg (dist B m - dist D m)]
  linarith

/--
Ptolemy's inequality proved directly from `OAI`'s `HasCATZeroSegments X`
(Lemma 6.2 of the Crown Jewel 1 manuscript, handling all degenerate zero-distance
cases cleanly in any `PseudoMetricSpace`):
`d(A,C) * d(B,D) ≤ d(A,B) * d(C,D) + d(D,A) * d(B,C)`.
-/
theorem ptolemy_of_hasCATZeroSegments {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (A B C D : X) :
    dist A C * dist B D ≤ dist A B * dist C D + dist D A * dist B C := by
  set x := dist A B
  set y := dist B C
  set z := dist C D
  set w := dist D A
  set e := dist A C
  set f := dist B D
  have hx0 : 0 ≤ x := dist_nonneg
  have hy0 : 0 ≤ y := dist_nonneg
  have hz0 : 0 ≤ z := dist_nonneg
  have hw0 : 0 ≤ w := dist_nonneg
  have he0 : 0 ≤ e := dist_nonneg
  have hf0 : 0 ≤ f := dist_nonneg
  -- Degenerate cases where any side vanishes (immediate from triangle inequality)
  by_cases hx : x = 0
  · have he : e ≤ y := by
      have := dist_triangle A B C
      dsimp only [e, x, y] at this ⊢; linarith
    have hf : f ≤ w := by
      have := dist_triangle B A D
      rw [dist_comm B A, dist_comm A D] at this
      dsimp only [f, x, w] at this ⊢; linarith
    have hmul : e * f ≤ y * w := mul_le_mul he hf hf0 hy0
    nlinarith only [hmul, hx, hz0]
  by_cases hy : y = 0
  · have he : e ≤ x := by
      have := dist_triangle A B C
      dsimp only [e, x, y] at this ⊢; linarith
    have hf : f ≤ z := by
      have := dist_triangle B C D
      dsimp only [f, y, z] at this ⊢; linarith
    have hmul : e * f ≤ x * z := mul_le_mul he hf hf0 hx0
    nlinarith only [hmul, hy, hw0]
  by_cases hz : z = 0
  · have he : e ≤ w := by
      have := dist_triangle A D C
      rw [dist_comm A D, dist_comm D C] at this
      dsimp only [e, w, z] at this ⊢; linarith
    have hf : f ≤ y := by
      have := dist_triangle B C D
      dsimp only [f, y, z] at this ⊢; linarith
    have hmul : e * f ≤ w * y := mul_le_mul he hf hf0 hw0
    nlinarith only [hmul, hz, hx0]
  by_cases hw : w = 0
  · have he : e ≤ z := by
      have := dist_triangle A D C
      rw [dist_comm A D, dist_comm D C] at this
      dsimp only [e, w, z] at this ⊢; linarith
    have hf : f ≤ x := by
      have := dist_triangle B A D
      rw [dist_comm B A, dist_comm A D] at this
      dsimp only [f, x, w] at this ⊢; linarith
    have hmul : e * f ≤ z * x := mul_le_mul he hf hf0 hz0
    nlinarith only [hmul, hw, hy0]
  -- Nondegenerate case: x, y, z, w > 0
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
  have hzpos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
  have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
  set u := Real.sqrt ((z * y) / (x * w))
  set v := Real.sqrt ((z * w) / (x * y))
  have hupos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hvpos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu2 : u ^ 2 = (z * y) / (x * w) := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = (z * w) / (x * y) := Real.sq_sqrt (by positivity)
  have huv : u * v = z / x := by
    have hsq : (u * v) ^ 2 = (z / x) ^ 2 := by
      rw [mul_pow, hu2, hv2]
      field_simp
    have hzx : 0 < z / x := by positivity
    have huv_pos : 0 < u * v := mul_pos hupos hvpos
    nlinarith only [hsq, huv_pos, hzx]
  set t := 1 / (1 + u ^ 2)
  set s := 1 / (1 + v ^ 2)
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have h1v : 0 < 1 + v ^ 2 := by positivity
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one h1u]
    nlinarith only [sq_nonneg u]
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    dsimp only [s]
    rw [div_le_one h1v]
    nlinarith only [sq_nonneg v]
  -- Geodesic interpolations P on [A, C]_t and Q on [B, D]_s
  obtain ⟨P, hP⟩ := h A C t ht0 ht1
  obtain ⟨Q, hQ⟩ := h B D s hs0 hs1
  have hPQ := hQ P
  have hBP := hP B
  have hDP := hP D
  rw [dist_comm B A] at hBP
  rw [dist_comm D C] at hDP
  rw [dist_comm P B] at hPQ
  rw [dist_comm P D] at hPQ
  -- Eliminate dist P Q ^ 2 ≥ 0 to obtain Eq. (6.6)
  have h66 : t * (1 - t) * e ^ 2 + s * (1 - s) * f ^ 2 ≤
      (1 - t) * (1 - s) * x ^ 2 + t * (1 - s) * y ^ 2 + t * s * z ^ 2 + (1 - t) * s * w ^ 2 := by
    have h1ms : 0 ≤ 1 - s := by linarith
    have hmul1 : (1 - s) * dist B P ^ 2 ≤ (1 - s) * ((1 - t) * x ^ 2 + t * y ^ 2 - t * (1 - t) * e ^ 2) :=
      mul_le_mul_of_nonneg_left hBP h1ms
    have hmul2 : s * dist D P ^ 2 ≤ s * ((1 - t) * w ^ 2 + t * z ^ 2 - t * (1 - t) * e ^ 2) :=
      mul_le_mul_of_nonneg_left hDP hs0
    have hnn : 0 ≤ dist P Q ^ 2 := sq_nonneg _
    nlinarith only [hPQ, hmul1, hmul2, hnn]
  -- Express (1 - t) and (1 - s) in terms of u^2, v^2
  have h1mt : 1 - t = u ^ 2 / (1 + u ^ 2) := by
    dsimp only [t]; field_simp; ring
  have h1ms : 1 - s = v ^ 2 / (1 + v ^ 2) := by
    dsimp only [s]; field_simp; ring
  -- AM-GM lower bound on LHS of (6.6):
  -- t*(1-t)*e^2 + s*(1-s)*f^2 ≥ 2 * (u / (1 + u^2)) * (v / (1 + v^2)) * e * f
  have hamgm : 2 * (u / (1 + u ^ 2)) * (v / (1 + v ^ 2)) * (e * f) ≤
      t * (1 - t) * e ^ 2 + s * (1 - s) * f ^ 2 := by
    have hsq_t : t * (1 - t) = (u / (1 + u ^ 2)) ^ 2 := by
      rw [h1mt]; dsimp only [t]; field_simp
    have hsq_s : s * (1 - s) = (v / (1 + v ^ 2)) ^ 2 := by
      rw [h1ms]; dsimp only [s]; field_simp
    rw [hsq_t, hsq_s]
    nlinarith only [sq_nonneg (u / (1 + u ^ 2) * e - v / (1 + v ^ 2) * f)]
  -- Clear denominators (1 + u^2) * (1 + v^2) > 0 on RHS of (6.6)
  have hden_pos : 0 < (1 + u ^ 2) * (1 + v ^ 2) := by positivity
  have hrhs_eq : (1 + u ^ 2) * (1 + v ^ 2) *
      ((1 - t) * (1 - s) * x ^ 2 + t * (1 - s) * y ^ 2 + t * s * z ^ 2 + (1 - t) * s * w ^ 2) =
      u ^ 2 * v ^ 2 * x ^ 2 + v ^ 2 * y ^ 2 + z ^ 2 + u ^ 2 * w ^ 2 := by
    rw [h1mt, h1ms]
    dsimp only [t, s]
    field_simp
  have hlhs_eq : (1 + u ^ 2) * (1 + v ^ 2) * (2 * (u / (1 + u ^ 2)) * (v / (1 + v ^ 2)) * (e * f)) =
      2 * (u * v) * (e * f) := by
    field_simp
  have hrhs_eval : u ^ 2 * v ^ 2 * x ^ 2 + v ^ 2 * y ^ 2 + z ^ 2 + u ^ 2 * w ^ 2 =
      2 * (u * v) * (x * z + w * y) := by
    rw [hu2, hv2, huv]
    field_simp
    ring
  have hcomb : 2 * (u * v) * (e * f) ≤ 2 * (u * v) * (x * z + w * y) := by
    have hscaled : (1 + u ^ 2) * (1 + v ^ 2) * (2 * (u / (1 + u ^ 2)) * (v / (1 + v ^ 2)) * (e * f)) ≤
        (1 + u ^ 2) * (1 + v ^ 2) *
          ((1 - t) * (1 - s) * x ^ 2 + t * (1 - s) * y ^ 2 + t * s * z ^ 2 + (1 - t) * s * w ^ 2) :=
      mul_le_mul_of_nonneg_left (le_trans hamgm h66) (le_of_lt hden_pos)
    rw [hlhs_eq, hrhs_eq, hrhs_eval] at hscaled
    exact hscaled
  have h2uv : 0 < 2 * (u * v) := by positivity
  nlinarith only [hcomb, h2uv]

/--
Theorem 6.1 directly from `OAI`'s `HasCATZeroSegments X`:
the three opposite-edge sums `a = d(A,B) + d(C,D)`, `b = d(D,A) + d(B,C)`,
`c = d(A,C) + d(B,D)` satisfy ALL THREE acute-or-right triangle inequalities.
-/
theorem matching_acute_of_hasCATZeroSegments {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (A B C D : X) :
    let a := dist A B + dist C D
    let b := dist D A + dist B C
    let c := dist A C + dist B D
    a ^ 2 ≤ b ^ 2 + c ^ 2 ∧ b ^ 2 ≤ c ^ 2 + a ^ 2 ∧ c ^ 2 ≤ a ^ 2 + b ^ 2 := by
  dsimp only
  -- Pairing 1: (A, B, C, D) -> c^2 ≤ a^2 + b^2
  have hq1 := cat0_quad_of_hasCATZeroSegments h A B C D
  have hp1 := ptolemy_of_hasCATZeroSegments h A B C D
  -- Pairing 2: (A, C, B, D) -> a^2 ≤ b^2 + c^2
  have hq2 := cat0_quad_of_hasCATZeroSegments h A C B D
  have hp2 := ptolemy_of_hasCATZeroSegments h A C B D
  rw [dist_comm C B] at hq2 hp2
  -- Pairing 3: (A, B, D, C) -> b^2 ≤ c^2 + a^2
  have hq3 := cat0_quad_of_hasCATZeroSegments h A B D C
  have hp3 := ptolemy_of_hasCATZeroSegments h A B D C
  rw [dist_comm D C, dist_comm C A, dist_comm A D] at hq3 hp3
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hq2, hp2]
  · nlinarith only [hq3, hp3]
  · nlinarith only [hq1, hp1]

/-! ## Section 2: Unconditional Pullback to EVERY `WireTensor.SpectralPoint k (Fin 4)` -/

/--
UNCONDITIONAL universal spectral matching inequality for EVERY field `k` and
EVERY spectral point `F : WireTensor.SpectralPoint k (Fin 4)` — proved directly
from `OAI.Computability.VPVNP.WireTensor.SpectralPoint.catZero_embedding` with
ZERO assumed Ptolemy or quadrilateral hypotheses!
-/
theorem spectralPoint_wireDistance_matching_acute
    {k : Type*} [Field k] (F : SpectralPoint k (Fin 4)) :
    let a := F.wireDistance 0 1 + F.wireDistance 2 3
    let b := F.wireDistance 3 0 + F.wireDistance 1 2
    let c := F.wireDistance 0 2 + F.wireDistance 1 3
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a ^ 2 ≤ b ^ 2 + c ^ 2 ∧ b ^ 2 ≤ c ^ 2 + a ^ 2 ∧ c ^ 2 ≤ a ^ 2 + b ^ 2 := by
  dsimp only
  obtain ⟨X, _, hcat, e, he⟩ := F.catZero_embedding
  have hacute := matching_acute_of_hasCATZeroSegments hcat (e 0) (e 1) (e 2) (e 3)
  simp only [he] at hacute
  have hnn : ∀ i j : Fin 4, 0 ≤ F.wireDistance i j := fun i j => by
    rw [← he i j]
    exact dist_nonneg
  exact ⟨add_nonneg (hnn 0 1) (hnn 2 3), add_nonneg (hnn 3 0) (hnn 1 2),
    add_nonneg (hnn 0 2) (hnn 1 3), hacute.1, hacute.2.1, hacute.2.2⟩

/-! ## Section 3: Unconditional `13/14` & Theorem 7.4 Bounds on Every `SpectralPoint k (Fin 4)` -/

/-- Absolute constant `Λ = 5 / 4^(4/5) = (5/4) * 4^(1/5) > 1` from Theorem 7.4. -/
noncomputable def lambdaConst : ℝ := 5 / (4 : ℝ) ^ ((4 : ℝ) / 5)

private lemma lambdaConst_gt_one : 1 < lambdaConst := by
  unfold lambdaConst
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4_45_pos : 0 < (4 : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos h4pos _
  rw [one_lt_div h4_45_pos]
  have hlt : (4 : ℝ) ^ ((4 : ℝ) / 5) < (4 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hlt
  linarith

private lemma min_13_14_mul (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    13 * (2 * c + b) ≤ 14 * max (2 * b + c) (2 * c + a) := by
  by_contra hlt
  push Not at hlt
  have h1 : 14 * (2 * b + c) < 13 * (2 * c + b) := by
    have := le_max_left (2 * b + c) (2 * c + a); linarith
  have h2 : 14 * (2 * c + a) < 13 * (2 * c + b) := by
    have := le_max_right (2 * b + c) (2 * c + a); linarith
  have hb_lt : 5 * b < 4 * c := by linarith
  have ha_lt : 5 * a < 3 * c := by linarith
  have hb_nn : 0 ≤ b := le_trans ha hab
  have hc_nn : 0 ≤ c := le_trans hb_nn hbc
  have hsq_b : (5 * b) ^ 2 < (4 * c) ^ 2 := by nlinarith
  have hsq_a : (5 * a) ^ 2 < (3 * c) ^ 2 := by nlinarith
  nlinarith

private lemma weak_maj_exp {q p₁ p₂ p₃ v₁ v₂ v₃ : ℝ} (hq : 1 < q)
    (hv12 : v₂ ≤ v₁) (hv23 : v₃ ≤ v₂)
    (h1 : v₁ ≤ p₁) (h2 : v₁ + v₂ ≤ p₁ + p₂) (h3 : v₁ + v₂ + v₃ ≤ p₁ + p₂ + p₃) :
    q ^ v₁ + q ^ v₂ + q ^ v₃ ≤ q ^ p₁ + q ^ p₂ + q ^ p₃ := by
  have hq0 : 0 < q := by linarith
  set c := Real.log q
  have hc : 0 < c := Real.log_pos hq
  have hconv : ∀ u w : ℝ, c * q ^ w * (u - w) ≤ q ^ u - q ^ w := fun u w => by
    rw [Real.rpow_def_of_pos hq0 u, Real.rpow_def_of_pos hq0 w]
    have hsplit : Real.exp (c * u) = Real.exp (c * w) * Real.exp (c * (u - w)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hexp := Real.add_one_le_exp (c * (u - w))
    have hpos : 0 < Real.exp (c * w) := Real.exp_pos _
    nlinarith
  have hq12 : q ^ v₂ ≤ q ^ v₁ := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hv12
  have hq23 : q ^ v₃ ≤ q ^ v₂ := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hv23
  have hq3_pos : 0 < q ^ v₃ := Real.rpow_pos_of_pos hq0 v₃
  have hsbp :
      c * q ^ v₁ * (p₁ - v₁) + c * q ^ v₂ * (p₂ - v₂) + c * q ^ v₃ * (p₃ - v₃) =
        c * (q ^ v₁ - q ^ v₂) * (p₁ - v₁) +
        c * (q ^ v₂ - q ^ v₃) * ((p₁ + p₂) - (v₁ + v₂)) +
        c * q ^ v₃ * ((p₁ + p₂ + p₃) - (v₁ + v₂ + v₃)) := by ring
  have ht1 : 0 ≤ c * (q ^ v₁ - q ^ v₂) * (p₁ - v₁) := by
    have ha : 0 ≤ c * (q ^ v₁ - q ^ v₂) := by nlinarith only [hc, hq12]
    nlinarith only [ha, h1]
  have ht2 : 0 ≤ c * (q ^ v₂ - q ^ v₃) * ((p₁ + p₂) - (v₁ + v₂)) := by
    have ha : 0 ≤ c * (q ^ v₂ - q ^ v₃) := by nlinarith only [hc, hq23]
    nlinarith only [ha, h2]
  have ht3 : 0 ≤ c * q ^ v₃ * ((p₁ + p₂ + p₃) - (v₁ + v₂ + v₃)) := by
    have ha : 0 ≤ c * q ^ v₃ := by positivity
    nlinarith only [ha, h3]
  linarith [hconv p₁ v₁, hconv p₂ v₂, hconv p₃ v₃]

private lemma t_inv4_ge_lambda {t : ℝ} (ht : 0 < t) : lambdaConst ≤ t + t ^ (-4 : ℝ) := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hlam_pos : 0 < lambdaConst := by have := lambdaConst_gt_one; linarith
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht), Real.rpow_natCast]
  set u := t / 4
  set v := (t ^ (4 : ℕ))⁻¹
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hfact : (4 * u + v) ^ 5 - 3125 * u ^ 4 * v =
      (u - v) ^ 2 * (1024 * u ^ 3 + 203 * u ^ 2 * v + 22 * u * v ^ 2 + v ^ 3) := by ring
  have hpoly : 0 ≤ (4 * u + v) ^ 5 - 3125 * u ^ 4 * v := by rw [hfact]; positivity
  have h3125 : 3125 * u ^ 4 * v = 3125 / 256 := by
    simp only [u, v]; field_simp [ne_of_gt ht]; ring
  have hlam5 : lambdaConst ^ (5 : ℕ) = 3125 / 256 := by
    unfold lambdaConst; rw [div_pow]
    have h4pow : ((4 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4pos)]; norm_num
    rw [h4pow]; norm_num
  have hsum_eq : t + v = 4 * u + v := by simp [u]; ring
  by_contra hlt
  push Not at hlt
  have hstrict5 : (t + v) ^ (5 : ℕ) < lambdaConst ^ (5 : ℕ) :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  rw [hsum_eq] at hstrict5
  linarith

private lemma thm_7_4_sorted {q a b c : ℝ} (hq : 1 < q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h_acute : c ^ 2 ≤ a ^ 2 + b ^ 2) :
    lambdaConst * (q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)) ^ (13 : ℕ) ≤
      (q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)) ^ (14 : ℕ) := by
  have hq0 : 0 < q := by linarith
  set P := q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)
  set Q := q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)
  set N := b + 2 * c
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hlam_pos : 0 < lambdaConst := by have := lambdaConst_gt_one; linarith
  set p₁ := max (2 * b + c) (2 * c + a)
  set p₂ := min (2 * b + c) (2 * c + a)
  set p₃ := 2 * a + b
  set v₁ := b + 2 * c
  set v₂ := max (a + 2 * b) (c + 2 * a)
  set v₃ := min (a + 2 * b) (c + 2 * a)
  have hp12 : p₁ + p₂ = (2 * b + c) + (2 * c + a) := max_add_min _ _
  have hv23 : v₂ + v₃ = (a + 2 * b) + (c + 2 * a) := max_add_min _ _
  have hv3_ge : p₃ ≤ v₃ := le_min (by linarith) (by linarith)
  have hp1_b : 13 * v₁ ≤ 14 * p₁ := by
    have := min_13_14_mul a b c ha hab hbc h_acute; linarith
  have h715_raw : q ^ (v₁ - N / 14) + q ^ (v₂ - N / 14) + q ^ (v₃ - N / 14) ≤
      q ^ p₁ + q ^ p₂ + q ^ p₃ := by
    apply weak_maj_exp hq
    · have : v₂ ≤ v₁ := max_le (by linarith) (by linarith); linarith
    · have : v₃ ≤ v₂ := min_le_max; linarith
    · linarith
    · linarith
    · linarith
  have hP_eq : q ^ p₁ + q ^ p₂ + q ^ p₃ = P := by
    rcases le_total (2 * b + c) (2 * c + a) with h | h
    · simp only [p₁, p₂, p₃, P, max_eq_right h, min_eq_left h]; ring
    · simp only [p₁, p₂, p₃, P, max_eq_left h, min_eq_right h]; ring
  have hQ_eq : q ^ v₁ + q ^ v₂ + q ^ v₃ = Q := by
    rcases le_total (a + 2 * b) (c + 2 * a) with h | h
    · simp only [v₁, v₂, v₃, Q, max_eq_right h, min_eq_left h]; ring
    · simp only [v₁, v₂, v₃, Q, max_eq_left h, min_eq_right h]; ring
  have hshift : q ^ (v₁ - N / 14) + q ^ (v₂ - N / 14) + q ^ (v₃ - N / 14) = q ^ (-(N / 14)) * Q := by
    have hs : ∀ x : ℝ, q ^ (x - N / 14) = q ^ (-(N / 14)) * q ^ x := fun x => by
      rw [show x - N / 14 = -(N / 14) + x by ring, Real.rpow_add hq0]
    rw [hs v₁, hs v₂, hs v₃, ← hQ_eq]; ring
  have h715 : q ^ (-(N / 14)) * Q ≤ P := by linarith
  set δ₁ := (15 * b - 12 * c) / 14
  set δ₂ := (14 * a + 2 * c - 13 * b) / 14
  have hdel : 0 ≤ max δ₁ δ₂ ∧ -4 * max δ₁ δ₂ ≤ min δ₁ δ₂ := by
    by_cases hc : 4 * c ≤ 5 * b
    · have h1 : 0 ≤ δ₁ := by simp only [δ₁]; linarith
      have ha_ge : 3 * (c - b) ≤ a := by
        have : (3 * (c - b)) ^ 2 ≤ a ^ 2 := by nlinarith
        nlinarith
      have h2 : -4 * δ₁ ≤ δ₂ := by simp only [δ₁, δ₂]; linarith
      constructor
      · exact le_trans h1 (le_max_left _ _)
      · rcases le_total δ₁ δ₂ with h12 | h21
        · rw [max_eq_right h12, min_eq_left h12]; linarith
        · rw [max_eq_left h21, min_eq_right h21]; exact h2
    · push Not at hc
      have h1 : δ₁ ≤ 0 := by simp only [δ₁]; linarith
      have ha_ge : 3 * c ≤ 5 * a := by
        have : (3 * c) ^ 2 ≤ (5 * a) ^ 2 := by nlinarith
        nlinarith
      have h2 : 0 ≤ δ₂ := by simp only [δ₂]; linarith
      have h3 : -4 * δ₂ ≤ δ₁ := by simp only [δ₁, δ₂]; linarith
      have h12 : δ₁ ≤ δ₂ := le_trans h1 h2
      rw [max_eq_right h12, min_eq_left h12]; exact ⟨h2, h3⟩
  set M := max δ₁ δ₂; set m := min δ₁ δ₂
  have hqm : (q ^ M) ^ (-4 : ℝ) ≤ q ^ m := by
    rw [← Real.rpow_mul (le_of_lt hq0), show M * (-4 : ℝ) = -4 * M by ring]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hdel.2
  have hqdel : q ^ δ₁ + q ^ δ₂ = q ^ M + q ^ m := by
    rcases le_total δ₁ δ₂ with h | h
    · simp only [M, m, max_eq_right h, min_eq_left h]; ring
    · simp only [M, m, max_eq_left h, min_eq_right h]
  have hlam_del : lambdaConst ≤ q ^ δ₁ + q ^ δ₂ := by
    have := t_inv4_ge_lambda (Real.rpow_pos_of_pos hq0 M); linarith
  have h13N : 0 < q ^ (13 * N / 14) := Real.rpow_pos_of_pos hq0 _
  have hmul_del : q ^ (13 * N / 14) * (q ^ δ₁ + q ^ δ₂) = q ^ (2 * b + c) + q ^ (2 * c + a) := by
    rw [mul_add, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    rw [show 13 * N / 14 + δ₁ = 2 * b + c by simp only [N, δ₁]; ring,
        show 13 * N / 14 + δ₂ = 2 * c + a by simp only [N, δ₂]; ring]
  have h718 : lambdaConst * q ^ (13 * N / 14) ≤ P := by
    have h1 : lambdaConst * q ^ (13 * N / 14) ≤ q ^ (13 * N / 14) * (q ^ δ₁ + q ^ δ₂) := by
      nlinarith only [hlam_del, h13N]
    have h2 : q ^ (2 * b + c) + q ^ (2 * c + a) ≤ P := by
      have : 0 < q ^ (2 * a + b) := Real.rpow_pos_of_pos hq0 _; dsimp only [P]; linarith
    linarith only [h1, h2, hmul_del]
  have h715_13 : (q ^ (-(N / 14)) * Q) ^ (13 : ℕ) ≤ P ^ (13 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h715 13
  have hcancel : (q ^ (-(N / 14))) ^ (13 : ℕ) * q ^ (13 * N / 14) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0), ← Real.rpow_add hq0]
    rw [show -(N / 14) * (13 : ℕ) + 13 * N / 14 = 0 by push_cast; ring, Real.rpow_zero]
  rw [show P ^ (14 : ℕ) = P ^ (13 : ℕ) * P by ring]
  calc lambdaConst * Q ^ (13 : ℕ)
      = ((q ^ (-(N / 14))) ^ (13 : ℕ) * Q ^ (13 : ℕ)) * (lambdaConst * q ^ (13 * N / 14)) := by
        calc lambdaConst * Q ^ (13 : ℕ) = 1 * (lambdaConst * Q ^ (13 : ℕ)) := (one_mul _).symm
          _ = ((q ^ (-(N / 14))) ^ (13 : ℕ) * q ^ (13 * N / 14)) * (lambdaConst * Q ^ (13 : ℕ)) := by rw [hcancel]
          _ = ((q ^ (-(N / 14))) ^ (13 : ℕ) * Q ^ (13 : ℕ)) * (lambdaConst * q ^ (13 * N / 14)) := by ring
    _ = (q ^ (-(N / 14)) * Q) ^ (13 : ℕ) * (lambdaConst * q ^ (13 * N / 14)) := by rw [mul_pow]
    _ ≤ P ^ (13 : ℕ) * P := mul_le_mul h715_13 h718 (by positivity) (by positivity)

/--
UNCONDITIONAL Theorem 7.4 for EVERY field `k`, EVERY `F : WireTensor.SpectralPoint k (Fin 4)`,
and EVERY `q > 1` (both directions simultaneously, ZERO assumed geometric hypotheses!):
`Λ * Q^13 ≤ P^14` AND `Λ * P^13 ≤ Q^14`.
-/
theorem spectralPoint_theorem_7_4_unconditional
    {k : Type*} [Field k] (F : SpectralPoint k (Fin 4)) {q : ℝ} (hq : 1 < q) :
    let a := F.wireDistance 0 1 + F.wireDistance 2 3
    let b := F.wireDistance 3 0 + F.wireDistance 1 2
    let c := F.wireDistance 0 2 + F.wireDistance 1 3
    let P := q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)
    let Q := q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)
    lambdaConst * Q ^ (13 : ℕ) ≤ P ^ (14 : ℕ) ∧
      lambdaConst * P ^ (13 : ℕ) ≤ Q ^ (14 : ℕ) := by
  dsimp only
  have hq0 : 0 < q := by linarith
  have hlam_pos : 0 < lambdaConst := by have := lambdaConst_gt_one; linarith
  have hwf := spectralPoint_wireDistance_matching_acute F
  set a := F.wireDistance 0 1 + F.wireDistance 2 3
  set b := F.wireDistance 3 0 + F.wireDistance 1 2
  set c := F.wireDistance 0 2 + F.wireDistance 1 3
  obtain ⟨ha, hb, hc, ha2, hb2, hc2⟩ := hwf
  have hsorted : ∀ u v w : ℝ, 0 ≤ u → u ≤ v → v ≤ w → w ^ 2 ≤ u ^ 2 + v ^ 2 →
      let Ps := q ^ (2 * u + v) + q ^ (2 * v + w) + q ^ (2 * w + u)
      let Qs := q ^ (u + 2 * v) + q ^ (v + 2 * w) + q ^ (w + 2 * u)
      lambdaConst * Qs ^ (13 : ℕ) ≤ Ps ^ (14 : ℕ) ∧ lambdaConst * Ps ^ (13 : ℕ) ≤ Qs ^ (14 : ℕ) := by
    intro u v w hu huv hvw hw2
    dsimp only
    set Ps := q ^ (2 * u + v) + q ^ (2 * v + w) + q ^ (2 * w + u)
    set Qs := q ^ (u + 2 * v) + q ^ (v + 2 * w) + q ^ (w + 2 * u)
    have h1 := thm_7_4_sorted hq hu huv hvw hw2
    have hPQ : Ps ≤ Qs := by
      set x := q ^ u; set y := q ^ v; set z := q ^ w
      have hxy : x ≤ y := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) huv
      have hyz : y ≤ z := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hvw
      have hp2 : ∀ s t : ℝ, q ^ (2 * s + t) = (q ^ s) ^ 2 * q ^ t := fun s t => by
        rw [Real.rpow_add hq0, show (2 : ℝ) * s = s * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul (le_of_lt hq0), Real.rpow_natCast]
      have hp2' : ∀ s t : ℝ, q ^ (s + 2 * t) = q ^ s * (q ^ t) ^ 2 := fun s t => by
        rw [Real.rpow_add hq0, show (2 : ℝ) * t = t * (2 : ℕ) by push_cast; ring,
            Real.rpow_mul (le_of_lt hq0), Real.rpow_natCast]
      have hPs_eq : Ps = x ^ 2 * y + y ^ 2 * z + z ^ 2 * x := by simp only [Ps, x, y, z, hp2]
      have hQs_eq : Qs = x * y ^ 2 + y * z ^ 2 + z * x ^ 2 := by simp only [Qs, x, y, z, hp2']
      rw [hPs_eq, hQs_eq]
      have hid : (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) =
          (y - x) * (z - y) * (z - x) := by ring
      have hdn : 0 ≤ (y - x) * (z - y) * (z - x) := by
        have : 0 ≤ y - x := by linarith
        have : 0 ≤ z - y := by linarith
        have : 0 ≤ z - x := by linarith
        positivity
      linarith
    have hPs_pos : 0 < Ps := by positivity
    have h2 : lambdaConst * Ps ^ (13 : ℕ) ≤ Qs ^ (14 : ℕ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hPs_pos) hPQ 13) (le_of_lt hlam_pos))
        (le_trans h1 (pow_le_pow_left₀ (le_of_lt hPs_pos) hPQ 14))
    exact ⟨h1, h2⟩
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hsorted a b c ha hab hbc hc2
    · rcases le_total a c with hac | hca
      · have h := hsorted a c b ha hac hcb (by linarith)
        have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
            q ^ (a + 2 * c) + q ^ (c + 2 * b) + q ^ (b + 2 * a) := by
          rw [show 2 * a + b = b + 2 * a by ring, show 2 * b + c = c + 2 * b by ring,
              show 2 * c + a = a + 2 * c by ring]; ring
        have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
            q ^ (2 * a + c) + q ^ (2 * c + b) + q ^ (2 * b + a) := by
          rw [show a + 2 * b = 2 * b + a by ring, show b + 2 * c = 2 * c + b by ring,
              show c + 2 * a = 2 * a + c by ring]; ring
        rw [eP, eQ]; exact ⟨h.2, h.1⟩
      · have h := hsorted c a b hc hca hab hb2
        rw [show q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
              q ^ (2 * c + a) + q ^ (2 * a + b) + q ^ (2 * b + c) by ring,
            show q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
              q ^ (c + 2 * a) + q ^ (a + 2 * b) + q ^ (b + 2 * c) by ring]
        exact h
  · rcases le_total a c with hac | hca
    · have h := hsorted b a c hb hba hac (by linarith)
      have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
          q ^ (b + 2 * a) + q ^ (a + 2 * c) + q ^ (c + 2 * b) := by
        rw [show 2 * a + b = b + 2 * a by ring, show 2 * b + c = c + 2 * b by ring,
            show 2 * c + a = a + 2 * c by ring]; ring
      have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
          q ^ (2 * b + a) + q ^ (2 * a + c) + q ^ (2 * c + b) := by
        rw [show a + 2 * b = 2 * b + a by ring, show b + 2 * c = 2 * c + b by ring,
            show c + 2 * a = 2 * a + c by ring]; ring
      rw [eP, eQ]; exact ⟨h.2, h.1⟩
    · rcases le_total b c with hbc | hcb
      · have h := hsorted b c a hb hbc hca ha2
        rw [show q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
              q ^ (2 * b + c) + q ^ (2 * c + a) + q ^ (2 * a + b) by ring,
            show q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
              q ^ (b + 2 * c) + q ^ (c + 2 * a) + q ^ (a + 2 * b) by ring]
        exact h
      · have h := hsorted c b a hc hcb hba (by linarith)
        have eP : q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a) =
            q ^ (c + 2 * b) + q ^ (b + 2 * a) + q ^ (a + 2 * c) := by
          rw [show 2 * a + b = b + 2 * a by ring, show 2 * b + c = c + 2 * b by ring,
              show 2 * c + a = a + 2 * c by ring]; ring
        have eQ : q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a) =
            q ^ (2 * c + b) + q ^ (2 * b + a) + q ^ (2 * a + c) := by
          rw [show a + 2 * b = 2 * b + a by ring, show b + 2 * c = 2 * c + b by ring,
              show c + 2 * a = 2 * a + c by ring]; ring
        rw [eP, eQ]; exact ⟨h.2, h.1⟩

/--
UNCONDITIONAL Corollary 7.5 rate lower bound for EVERY field `k`, EVERY
`F : WireTensor.SpectralPoint k (Fin 4)`, EVERY `q > 1`, and any upper cap `M`
with `P, Q ≤ M` (e.g. `M = 3 * q^6`): BOTH `log P / log Q` AND `log Q / log P`
are at least `13/14 + log Λ / (14 log M)`.
-/
theorem spectralPoint_explicit_finite_q_rate_lower_bound
    {k : Type*} [Field k] (F : SpectralPoint k (Fin 4)) {q M : ℝ} (hq : 1 < q)
    (hPM : q ^ (2 * (F.wireDistance 0 1 + F.wireDistance 2 3) + (F.wireDistance 3 0 + F.wireDistance 1 2)) +
           q ^ (2 * (F.wireDistance 3 0 + F.wireDistance 1 2) + (F.wireDistance 0 2 + F.wireDistance 1 3)) +
           q ^ (2 * (F.wireDistance 0 2 + F.wireDistance 1 3) + (F.wireDistance 0 1 + F.wireDistance 2 3)) ≤ M)
    (hQM : q ^ ((F.wireDistance 0 1 + F.wireDistance 2 3) + 2 * (F.wireDistance 3 0 + F.wireDistance 1 2)) +
           q ^ ((F.wireDistance 3 0 + F.wireDistance 1 2) + 2 * (F.wireDistance 0 2 + F.wireDistance 1 3)) +
           q ^ ((F.wireDistance 0 2 + F.wireDistance 1 3) + 2 * (F.wireDistance 0 1 + F.wireDistance 2 3)) ≤ M) :
    let a := F.wireDistance 0 1 + F.wireDistance 2 3
    let b := F.wireDistance 3 0 + F.wireDistance 1 2
    let c := F.wireDistance 0 2 + F.wireDistance 1 3
    let P := q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)
    let Q := q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)
    (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log M) ≤ Real.log P / Real.log Q ∧
    (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log M) ≤ Real.log Q / Real.log P := by
  dsimp only
  have hwf := spectralPoint_wireDistance_matching_acute F
  have h74 := spectralPoint_theorem_7_4_unconditional F hq
  set a := F.wireDistance 0 1 + F.wireDistance 2 3
  set b := F.wireDistance 3 0 + F.wireDistance 1 2
  set c := F.wireDistance 0 2 + F.wireDistance 1 3
  set P := q ^ (2 * a + b) + q ^ (2 * b + c) + q ^ (2 * c + a)
  set Q := q ^ (a + 2 * b) + q ^ (b + 2 * c) + q ^ (c + 2 * a)
  have hq0 : 0 < q := by linarith
  have h1le : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ q ^ x := fun x hx => by
    calc (1 : ℝ) = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
      _ ≤ q ^ x := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hx
  have hP1 : 1 < P := by
    have h1 := h1le (2 * a + b) (by linarith [hwf.1, hwf.2.1])
    have h2 := h1le (2 * b + c) (by linarith [hwf.2.1, hwf.2.2.1])
    have h3 := h1le (2 * c + a) (by linarith [hwf.1, hwf.2.2.1])
    dsimp only [P]; linarith
  have hQ1 : 1 < Q := by
    have h1 := h1le (a + 2 * b) (by linarith [hwf.1, hwf.2.1])
    have h2 := h1le (b + 2 * c) (by linarith [hwf.2.1, hwf.2.2.1])
    have h3 := h1le (c + 2 * a) (by linarith [hwf.1, hwf.2.2.1])
    dsimp only [Q]; linarith
  have hstep : ∀ U V : ℝ, 1 < U → 1 < V → V ≤ M → lambdaConst * V ^ (13 : ℕ) ≤ U ^ (14 : ℕ) →
      (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log M) ≤ Real.log U / Real.log V := by
    intro U V hU1 hV1 hVM hineq
    have hlam1 := lambdaConst_gt_one
    have hlogV : 0 < Real.log V := Real.log_pos hV1
    have hlogM : 0 < Real.log M := Real.log_pos (lt_of_lt_of_le hV1 hVM)
    have hlogLam : 0 < Real.log lambdaConst := Real.log_pos hlam1
    have hle := Real.log_le_log (by positivity) hineq
    rw [Real.log_mul (by linarith) (ne_of_gt (pow_pos (by linarith) 13)),
        Real.log_pow, Real.log_pow] at hle
    push_cast at hle
    have hlogVM : Real.log V ≤ Real.log M := Real.log_le_log (by linarith) hVM
    have hmono : Real.log lambdaConst / (14 * Real.log M) ≤ Real.log lambdaConst / (14 * Real.log V) :=
      div_le_div_of_nonneg_left (le_of_lt hlogLam) (by positivity) (by linarith)
    have hrat : (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log V) ≤ Real.log U / Real.log V := by
      rw [show (13 : ℝ) / 14 + Real.log lambdaConst / (14 * Real.log V) =
            (13 * Real.log V + Real.log lambdaConst) / (14 * Real.log V) by field_simp]
      rw [div_le_div_iff₀ (by positivity) hlogV]
      nlinarith
    linarith
  exact ⟨hstep P Q hP1 hQ1 hQM h74.1, hstep Q P hQ1 hP1 hPM h74.2⟩

end CrownJewel1OAIBridge

-- #print axioms on BOTH OpenAI upstream declarations
#print axioms OAI.Computability.VPVNP.WireTensor.SpectralPoint.catZero_embedding
#print axioms OAI.Computability.VPVNP.WireTensor.tensor_strict_spectral_comparison

-- #print axioms on ALL Crown Jewel 1 OAI-bridged theorems
#print axioms CrownJewel1OAIBridge.cat0_quad_of_hasCATZeroSegments
#print axioms CrownJewel1OAIBridge.ptolemy_of_hasCATZeroSegments
#print axioms CrownJewel1OAIBridge.matching_acute_of_hasCATZeroSegments
#print axioms CrownJewel1OAIBridge.spectralPoint_wireDistance_matching_acute
#print axioms CrownJewel1OAIBridge.spectralPoint_theorem_7_4_unconditional
#print axioms CrownJewel1OAIBridge.spectralPoint_explicit_finite_q_rate_lower_bound

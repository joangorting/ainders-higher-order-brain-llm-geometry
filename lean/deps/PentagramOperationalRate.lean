/-
  PentagramOperationalRate.lean — Direct kernel-checked bridge from OpenAI's
  `OAI.Computability.VPVNP.WireCATZero` (`catZero_embedding`),
  `OAI.Computability.VPVNP.SpanningStar` (`one_le_sum_wireDistance`),
  `OAI.Computability.VPVNP.TensorSpectralComparison` (via `ExactRate.prop_5_2` in `Rate`),
  and `OAI.Hierarchy.FlatPrices` (`HasSpectralFlat k 2` via `RectangleSite.normalized_distances`)
  to the Five-Party Golden-Ratio Pentagram Law (`rGold = (2 + √5) / 5`).

  Proves in Lean 4 v4.34.1 (`-DwarningAsError=true`, 0 `sorry`, standard axioms only):
  1. `berg_nikolaev_of_hasCATZeroSegments` & `bnPtol_of_hasCATZeroSegments`:
     Direct proof of the Berg–Nikolaev 4-point inequality and combined
     `BN + 2·Ptol` inequality from `OAI`'s `HasCATZeroSegments`.
  2. `bnPtol_nonneg_of_spectralPoint` & `sum_weightW_pos_of_spectralPoint`:
     Every 5-party `OAI` `WireTensor.SpectralPoint k (Fin 5)` over every field `k`
     unconditionally satisfies all five cyclic `bnPtol ≥ 0` inequalities and strict
     positivity `∑ weightW > 0` under every vertex permutation `σ : Equiv.Perm (Fin 5)`.
  3. Concrete 5-party `OAI` tensors `S_C5 k q` (direct sum of the 6 even Hamiltonian
     5-cycles of `K_5`) and `T_C5 k q` (direct sum of the 6 odd Hamiltonian 5-cycles of `K_5`),
     with `suppliesTwo` for every `q ≥ 1`.
  4. `pentagram_spectral_lower_fwd`, `pentagram_spectral_lower_rev`, &
     `pentagram_operational_lower_window`:
     Unconditional (over EVERY field `k` and EVERY `q ≥ 2`, zero geometric hypotheses)
     two-sided lower bounds on the ordinary exact restriction rate `ExactRate.rate`:
       `rGold - (4 / 5) * rGold * Real.log 6 / Real.log q ≤ ExactRate.rate (S_C5 k q) (T_C5 k q)`
       `rGold - (4 / 5) * rGold * Real.log 6 / Real.log q ≤ ExactRate.rate (T_C5 k q) (S_C5 k q)`.
  5. `pentagram_two_party_merger_blind` & `pentagram_1d_line_blind`:
     Exact finite-`q` spectral blindness (`F.value (S_C5 k q) = F.value (T_C5 k q)` and
     `priceRatio = 1`) whenever ANY two of the 5 parties merge (`F.wireDistance a b = 0`,
     including the 10 two-party mergers), plus exact 1D line
     tropical blindness (`evenMax = oddMax` on every 5-point line metric).
  6. `pentagram_regular_upper_window` & `pentagram_exact_limit`:
     Conditional ONLY on `OAI.Hierarchy.HasSpectralFlat k 2` (explicit algebraic regular
     pentagon in `EuclideanSpace ℝ (Fin 2)` via `RectangleSite.normalized_distances`),
     uniform finite-`q` upper window `ExactRate.rate ≤ rGold + (4 / 5) * Real.log 6 / Real.log q`
     and exact sharp two-sided limiting rate:
       `Filter.Tendsto (fun q => ExactRate.rate (S_C5 k q) (T_C5 k q)) Filter.atTop (nhds rGold)`
       `Filter.Tendsto (fun q => ExactRate.rate (T_C5 k q) (S_C5 k q)) Filter.atTop (nhds rGold)`.
-/

import PentagramSOS
import CrownJewel1OAIBridge
import Rate
import SiteBridge
import OAI.Computability.VPVNP.SpanningStar
import OAI.Hierarchy.FlatPrices
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

noncomputable section

namespace PentagramOperationalRate

open OAI.Computability.VPVNP
open OAI.Computability.VPVNP.SpectralGeometry
open OAI.Computability.VPVNP.WireTensor
open OAI.Computability.VPVNP.WireTensor.RestrictionClass
open PentagramC5 ExactRate RectangleSite

universe u

abbrev Five (k : Type u) := Tensor.{u, 0, 0} k (Fin 5)

local infixl:70 " ⊠ " => tensorProduct
local infixl:65 " ⊞ " => directSum

/-- Normalize `F.wireDistance a b` to canonical order `a < b` without unused-simp warnings. -/
local macro "norm_wd" F:ident : tactic =>
  `(tactic| (
    try rw [($F).wireDistance_comm 1 0]
    try rw [($F).wireDistance_comm 2 0]
    try rw [($F).wireDistance_comm 3 0]
    try rw [($F).wireDistance_comm 4 0]
    try rw [($F).wireDistance_comm 2 1]
    try rw [($F).wireDistance_comm 3 1]
    try rw [($F).wireDistance_comm 4 1]
    try rw [($F).wireDistance_comm 3 2]
    try rw [($F).wireDistance_comm 4 2]
    try rw [($F).wireDistance_comm 4 3]))

/-! ## Section 0: Small Arithmetic Helpers for `√5`, `phi`, and `rGold` -/

private lemma s5_sq' : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma s5_gt_two' : (2 : ℝ) < s5 := by
  rw [s5]
  have h : (2 : ℝ) = Real.sqrt 4 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma s5_lt_three' : s5 < (3 : ℝ) := by
  rw [s5]
  have h : (3 : ℝ) = Real.sqrt 9 := by norm_num
  rw [h]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma phi_gt_one : (1 : ℝ) < phi := by
  unfold phi; linarith [s5_gt_two']

private lemma rGold_pos : (0 : ℝ) < rGold := by
  unfold rGold; linarith [s5_gt_two']

/-! ## Section 1: Berg–Nikolaev & `bnPtol` Directly from `OAI`'s `HasCATZeroSegments` -/

/--
Berg–Nikolaev 4-point inequality proved directly from `OAI`'s `HasCATZeroSegments X`
in any `PseudoMetricSpace X`:
`d(A, C)^2 + d(B, D)^2 ≤ d(A, B)^2 + d(C, D)^2 + 2 * d(B, C) * d(D, A)`.
-/
theorem berg_nikolaev_of_hasCATZeroSegments {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (A B C D : X) :
    dist A C ^ 2 + dist B D ^ 2 ≤
      dist A B ^ 2 + dist C D ^ 2 + 2 * dist B C * dist D A := by
  set x := dist A B
  set w := dist B C
  set z := dist C D
  set v := dist D A
  set p := dist A C
  set q := dist B D
  have hx0 : 0 ≤ x := dist_nonneg
  have hw0 : 0 ≤ w := dist_nonneg
  have hz0 : 0 ≤ z := dist_nonneg
  have hv0 : 0 ≤ v := dist_nonneg
  have hp0 : 0 ≤ p := dist_nonneg
  have hq0 : 0 ≤ q := dist_nonneg
  by_cases hw : w = 0
  · have hp : p ≤ x := by
      have htri := dist_triangle A B C
      dsimp only [p, x, w] at htri ⊢; linarith
    have hq : q ≤ z := by
      have htri := dist_triangle B C D
      dsimp only [q, w, z] at htri ⊢; linarith
    rw [hw]; nlinarith only [hp, hq, hp0, hq0, hx0, hz0]
  by_cases hv : v = 0
  · have hp : p ≤ z := by
      have htri := dist_triangle A D C
      rw [dist_comm A D, dist_comm D C] at htri
      dsimp only [p, v, z] at htri ⊢; linarith
    have hq : q ≤ x := by
      have htri := dist_triangle B A D
      rw [dist_comm B A, dist_comm A D] at htri
      dsimp only [q, x, v] at htri ⊢; linarith
    rw [hv]; nlinarith only [hp, hq, hp0, hq0, hx0, hz0]
  have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
  have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
  have hwvpos : 0 < w + v := by linarith
  set t := v / (w + v)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hwvpos]
    linarith
  have h1t : 1 - t = w / (w + v) := by
    dsimp only [t]
    field_simp [hwvpos.ne']
    ring
  obtain ⟨m1, hm1⟩ := h A C t ht0 ht1
  obtain ⟨m2, hm2⟩ := h B D (1 - t) (by linarith) (by linarith)
  have hBm1 : dist B m1 ^ 2 ≤ (1 - t) * x ^ 2 + t * w ^ 2 - t * (1 - t) * p ^ 2 := by
    have h0 := hm1 B
    rw [dist_comm B A] at h0
    exact h0
  have hDm1 : dist D m1 ^ 2 ≤ (1 - t) * v ^ 2 + t * z ^ 2 - t * (1 - t) * p ^ 2 := by
    have h0 := hm1 D
    rw [dist_comm D C] at h0
    exact h0
  have hm1m2 : (0 : ℝ) ≤ t * dist B m1 ^ 2 + (1 - t) * dist D m1 ^ 2 - t * (1 - t) * q ^ 2 := by
    have h0 := hm2 m1
    have hnn : 0 ≤ dist m1 m2 ^ 2 := sq_nonneg _
    rw [dist_comm m1 B, dist_comm m1 D] at h0
    have h1 : 1 - (1 - t) = t := by ring
    rw [h1] at h0
    linarith
  have hcomb :
      t * (1 - t) * (p ^ 2 + q ^ 2) ≤
        t * (1 - t) * (x ^ 2 + z ^ 2) + t ^ 2 * w ^ 2 + (1 - t) ^ 2 * v ^ 2 := by
    nlinarith only [hBm1, hDm1, hm1m2, ht0, ht1]
  have hscaled :
      w * v * (p ^ 2 + q ^ 2) ≤ w * v * (x ^ 2 + z ^ 2 + 2 * w * v) := by
    have htwv : t * (w + v) = v := div_mul_cancel₀ v hwvpos.ne'
    have h1twv : (1 - t) * (w + v) = w := by rw [h1t]; exact div_mul_cancel₀ w hwvpos.ne'
    have hmul := mul_le_mul_of_nonneg_right hcomb (sq_nonneg (w + v))
    have hL : t * (1 - t) * (p ^ 2 + q ^ 2) * (w + v) ^ 2 = w * v * (p ^ 2 + q ^ 2) := by
      calc t * (1 - t) * (p ^ 2 + q ^ 2) * (w + v) ^ 2
          = (t * (w + v)) * ((1 - t) * (w + v)) * (p ^ 2 + q ^ 2) := by ring
        _ = v * w * (p ^ 2 + q ^ 2) := by rw [htwv, h1twv]
        _ = w * v * (p ^ 2 + q ^ 2) := by ring
    have hR : (t * (1 - t) * (x ^ 2 + z ^ 2) + t ^ 2 * w ^ 2 + (1 - t) ^ 2 * v ^ 2) * (w + v) ^ 2
        = w * v * (x ^ 2 + z ^ 2 + 2 * w * v) := by
      calc (t * (1 - t) * (x ^ 2 + z ^ 2) + t ^ 2 * w ^ 2 + (1 - t) ^ 2 * v ^ 2) * (w + v) ^ 2
          = (t * (w + v)) * ((1 - t) * (w + v)) * (x ^ 2 + z ^ 2)
            + (t * (w + v)) ^ 2 * w ^ 2 + ((1 - t) * (w + v)) ^ 2 * v ^ 2 := by ring
        _ = v * w * (x ^ 2 + z ^ 2) + v ^ 2 * w ^ 2 + w ^ 2 * v ^ 2 := by rw [htwv, h1twv]
        _ = w * v * (x ^ 2 + z ^ 2 + 2 * w * v) := by ring
    linarith
  nlinarith only [hscaled, mul_pos hwpos hvpos]

/--
Combined Berg–Nikolaev + 2·Ptolemy inequality directly from `HasCATZeroSegments`:
`(d(A, C) + d(B, D))^2 ≤ (d(A, B) + d(C, D))^2 + 4 * d(B, C) * d(D, A)`.
-/
theorem bnPtol_of_hasCATZeroSegments {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (A B C D : X) :
    (dist A C + dist B D) ^ 2 ≤
      (dist A B + dist C D) ^ 2 + 4 * dist B C * dist D A := by
  have hbn := berg_nikolaev_of_hasCATZeroSegments h A B C D
  have hpt := CrownJewel1OAIBridge.ptolemy_of_hasCATZeroSegments h A B C D
  nlinarith only [hbn, hpt]

/-- Relabeled cyclic side lengths `u_σ(i) = d(σ(i+3), σ(i+4))` for a 5-party spectral point. -/
def uOf {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5))
    (i : Fin 5) : ℝ :=
  F.wireDistance (σ (i + 3)) (σ (i + 4))

/-- Relabeled cyclic diagonal lengths `y_σ(i) = d(σ(i), σ(i+2))` for a 5-party spectral point. -/
def yOf {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5))
    (i : Fin 5) : ℝ :=
  F.wireDistance (σ i) (σ (i + 2))

theorem uOf_nonneg {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5))
    (i : Fin 5) : 0 ≤ uOf F σ i :=
  F.wireDistance_nonneg _ _

theorem yOf_nonneg {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5))
    (i : Fin 5) : 0 ≤ yOf F σ i :=
  F.wireDistance_nonneg _ _

/--
Unconditional CAT(0) `bnPtol` nonnegativity for EVERY 5-party `OAI` `SpectralPoint k (Fin 5)`
over EVERY field `k` and EVERY vertex permutation `σ : Equiv.Perm (Fin 5)`.
-/
theorem bnPtol_nonneg_of_spectralPoint {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    0 ≤ PentagramC5.bnPtol (uOf F σ) (yOf F σ) i := by
  obtain ⟨X, _, hcat, e, he⟩ := F.catZero_embedding
  have h := bnPtol_of_hasCATZeroSegments hcat
    (e (σ i)) (e (σ (i + 1))) (e (σ (i + 2))) (e (σ (i + 3)))
  simp only [he] at h
  have h1 : i + 2 + 3 = i := by fin_cases i <;> decide
  have h2 : i + 2 + 4 = i + 1 := by fin_cases i <;> decide
  have h3 : i + 3 + 3 = i + 1 := by fin_cases i <;> decide
  have h4 : i + 3 + 4 = i + 2 := by fin_cases i <;> decide
  have h5 : i + 4 + 3 = i + 2 := by fin_cases i <;> decide
  have h6 : i + 4 + 4 = i + 3 := by fin_cases i <;> decide
  have h7 : i + 3 + 2 = i := by fin_cases i <;> decide
  have h8 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
  unfold PentagramC5.bnPtol uOf yOf
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  linarith

/--
Sum of all 10 pairwise wire distances of any 5-party spectral point is at least `5 / 2`
(from `OAI.Computability.VPVNP.SpanningStar.one_le_sum_wireDistance` summed over all 5 vertices).
-/
theorem five_div_two_le_sum_uy {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5)) :
    (5 : ℝ) / 2 ≤ (∑ i : Fin 5, uOf F σ i) + (∑ i : Fin 5, yOf F σ i) := by
  have hstar (j : Fin 5) : (1 : ℝ) ≤ ∑ l : Fin 5, F.wireDistance (σ j) (σ l) := by
    have h0 := F.one_le_sum_wireDistance (σ j)
    rw [← Equiv.sum_comp σ (fun x => F.wireDistance (σ j) x)] at h0
    exact h0
  have htot : (5 : ℝ) ≤ ∑ j : Fin 5, ∑ l : Fin 5, F.wireDistance (σ j) (σ l) := by
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hstar j)
    simpa [Finset.sum_const, Finset.card_univ] using hs
  have hsym : ∀ a b : Fin 5, F.wireDistance (σ a) (σ b) = F.wireDistance (σ b) (σ a) :=
    fun a b => F.wireDistance_comm (σ a) (σ b)
  have hself : ∀ a : Fin 5, F.wireDistance (σ a) (σ a) = 0 :=
    fun a => F.wireDistance_self (σ a)
  have hfin : (0 : Fin 5) + 2 = 2 ∧ (0 : Fin 5) + 3 = 3 ∧ (0 : Fin 5) + 4 = 4 ∧
      (1 : Fin 5) + 2 = 3 ∧ (1 : Fin 5) + 3 = 4 ∧ (1 : Fin 5) + 4 = 0 ∧
      (2 : Fin 5) + 2 = 4 ∧ (2 : Fin 5) + 3 = 0 ∧ (2 : Fin 5) + 4 = 1 ∧
      (3 : Fin 5) + 2 = 0 ∧ (3 : Fin 5) + 3 = 1 ∧ (3 : Fin 5) + 4 = 2 ∧
      (4 : Fin 5) + 2 = 1 ∧ (4 : Fin 5) + 3 = 2 ∧ (4 : Fin 5) + 4 = 3 := by
    decide
  rcases hfin with ⟨h02, h03, h04, h12, h13, h14, h22, h23, h24, h32, h33, h34, h42, h43, h44⟩
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [uOf, yOf, h02, h03, h04, h12, h13, h14, h22, h23, h24, h32, h33, h34, h42, h43, h44]
  simp only [Fin.sum_univ_five, hself, hsym 1 0, hsym 2 0, hsym 3 0, hsym 4 0,
    hsym 2 1, hsym 3 1, hsym 4 1, hsym 3 2, hsym 4 2, hsym 4 3] at htot
  simp only [hsym 3 0, hsym 4 0, hsym 4 1]
  linarith

/-- Strict positivity `0 < ∑ weightW` holds unconditionally for EVERY 5-party spectral point. -/
theorem sum_weightW_pos_of_spectralPoint {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5)) :
    0 < ∑ i : Fin 5, PentagramC5.weightW (uOf F σ) (yOf F σ) i := by
  have hsum :
      ∑ i : Fin 5, PentagramC5.weightW (uOf F σ) (yOf F σ) i =
        4 * (∑ i : Fin 5, uOf F σ i) + 2 * (∑ i : Fin 5, yOf F σ i) := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp only [PentagramC5.weightW, PentagramC5.phi]
    have hfin : (0 : Fin 5) + 1 = 1 ∧ (0 : Fin 5) + 4 = 4 ∧
        (1 : Fin 5) + 1 = 2 ∧ (1 : Fin 5) + 4 = 0 ∧
        (2 : Fin 5) + 1 = 3 ∧ (2 : Fin 5) + 4 = 1 ∧
        (3 : Fin 5) + 1 = 4 ∧ (3 : Fin 5) + 4 = 2 ∧
        (4 : Fin 5) + 1 = 0 ∧ (4 : Fin 5) + 4 = 3 := by
      decide
    rcases hfin with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
    ring
  have hu : 0 ≤ ∑ i : Fin 5, uOf F σ i := Finset.sum_nonneg (fun i _ => uOf_nonneg F σ i)
  have htot := five_div_two_le_sum_uy F σ
  linarith

/-! ## Section 2: Concrete 5-Party `OAI` Tensors `S_C5` (6 Even Cycles) & `T_C5` (6 Odd Cycles) -/

/-- A 5-cycle wire tensor on vertices `(v0, v1, v2, v3, v4)` with bond dimension `q`. -/
def cycleTensor (k : Type u) [Field k] (q : ℕ) (v0 v1 v2 v3 v4 : Fin 5) : Five k :=
  wire v0 v1 (Fin q) ⊠ wire v1 v2 (Fin q) ⊠ wire v2 v3 (Fin q) ⊠
    wire v3 v4 (Fin q) ⊠ wire v4 v0 (Fin q)

/-- Cycle length (sum of the 5 wire distances along `(v0, v1, v2, v3, v4)`). -/
def cycleCost {k : Type u} [Field k] (F : SpectralPoint k (Fin 5))
    (v0 v1 v2 v3 v4 : Fin 5) : ℝ :=
  F.wireDistance v0 v1 + F.wireDistance v1 v2 + F.wireDistance v2 v3 +
    F.wireDistance v3 v4 + F.wireDistance v4 v0

theorem value_cycleTensor {k : Type u} [Field k] (F : SpectralPoint k (Fin 5))
    {q : ℕ} (hq : 0 < q) (v0 v1 v2 v3 v4 : Fin 5) :
    (F.value (cycleTensor k q v0 v1 v2 v3 v4) : ℝ) =
      (q : ℝ) ^ (cycleCost F v0 v1 v2 v3 v4) := by
  have hpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  simp only [cycleTensor, cycleCost, F.value_tensorProduct, NNReal.coe_mul,
    F.value_wire_eq_rpow _ _ hq, ← Real.rpow_add hpos]

/-- The 6 even Hamiltonian 5-cycles of `K_5` (perimeter + 5 three-diagonal even cycles). -/
def evenCyc (k : Type u) [Field k] (q : ℕ) : Fin 6 → Five k
  | 0 => cycleTensor k q 0 1 2 3 4
  | 1 => cycleTensor k q 0 2 3 1 4
  | 2 => cycleTensor k q 1 3 4 2 0
  | 3 => cycleTensor k q 2 4 0 3 1
  | 4 => cycleTensor k q 3 0 1 4 2
  | 5 => cycleTensor k q 4 1 2 0 3

/-- The 6 odd Hamiltonian 5-cycles of `K_5` (pentagram + 5 two-diagonal odd cycles). -/
def oddCyc (k : Type u) [Field k] (q : ℕ) : Fin 6 → Five k
  | 0 => cycleTensor k q 0 2 4 1 3
  | 1 => cycleTensor k q 0 1 3 2 4
  | 2 => cycleTensor k q 1 2 4 3 0
  | 3 => cycleTensor k q 2 3 0 4 1
  | 4 => cycleTensor k q 3 4 1 0 2
  | 5 => cycleTensor k q 4 0 2 1 3

/-- Spectral costs of the 6 even Hamiltonian 5-cycles. -/
def evenCost {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) : Fin 6 → ℝ
  | 0 => cycleCost F 0 1 2 3 4
  | 1 => cycleCost F 0 2 3 1 4
  | 2 => cycleCost F 1 3 4 2 0
  | 3 => cycleCost F 2 4 0 3 1
  | 4 => cycleCost F 3 0 1 4 2
  | 5 => cycleCost F 4 1 2 0 3

/-- Spectral costs of the 6 odd Hamiltonian 5-cycles. -/
def oddCost {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) : Fin 6 → ℝ
  | 0 => cycleCost F 0 2 4 1 3
  | 1 => cycleCost F 0 1 3 2 4
  | 2 => cycleCost F 1 2 4 3 0
  | 3 => cycleCost F 2 3 0 4 1
  | 4 => cycleCost F 3 4 1 0 2
  | 5 => cycleCost F 4 0 2 1 3

/-- Concrete 5-party tensor `S_C5 k q`: direct sum of the 6 even Hamiltonian 5-cycles. -/
def S_C5 (k : Type u) [Field k] (q : ℕ) : Five k :=
  evenCyc k q 0 ⊞ evenCyc k q 1 ⊞ evenCyc k q 2 ⊞
    evenCyc k q 3 ⊞ evenCyc k q 4 ⊞ evenCyc k q 5

/-- Concrete 5-party tensor `T_C5 k q`: direct sum of the 6 odd Hamiltonian 5-cycles. -/
def T_C5 (k : Type u) [Field k] (q : ℕ) : Five k :=
  oddCyc k q 0 ⊞ oddCyc k q 1 ⊞ oddCyc k q 2 ⊞
    oddCyc k q 3 ⊞ oddCyc k q 4 ⊞ oddCyc k q 5

theorem value_S_C5 {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) {q : ℕ} (hq : 0 < q) :
    (F.value (S_C5 k q) : ℝ) = ∑ j : Fin 6, (q : ℝ) ^ (evenCost F j) := by
  simp only [S_C5, Fin.sum_univ_six, F.value_directSum, NNReal.coe_add,
    evenCyc, evenCost, value_cycleTensor F hq]

theorem value_T_C5 {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) {q : ℕ} (hq : 0 < q) :
    (F.value (T_C5 k q) : ℝ) = ∑ j : Fin 6, (q : ℝ) ^ (oddCost F j) := by
  simp only [T_C5, Fin.sum_univ_six, F.value_directSum, NNReal.coe_add,
    oddCyc, oddCost, value_cycleTensor F hq]

private lemma one_le_ofTensor_cycle {k : Type u} [Field k] {q : ℕ} (hq : 1 ≤ q)
    (v0 v1 v2 v3 v4 : Fin 5) :
    (1 : RestrictionClass k (Fin 5)) ≤ ofTensor (cycleTensor k q v0 v1 v2 v3 v4) := by
  have hw (a b : Fin 5) : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor (wire a b (Fin q)) := by
    rw [← ofTensor_unit]
    exact (ofTensor_le_iff _ _).mpr ((wire_restricts_of_le a b hq).trans (wire_one a b).2)
  have hmul {x y : RestrictionClass k (Fin 5)} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y := by
    calc (1 : RestrictionClass k (Fin 5)) = 1 * 1 := (one_mul 1).symm
      _ ≤ 1 * y := orderBounds.mul_mono 1 hy
      _ = y * 1 := mul_comm 1 y
      _ ≤ y * x := orderBounds.mul_mono y hx
      _ = x * y := mul_comm y x
  simp only [cycleTensor, ofTensor_tensorProduct]
  exact hmul (hmul (hmul (hmul (hw v0 v1) (hw v1 v2)) (hw v2 v3)) (hw v3 v4)) (hw v4 v0)

private lemma suppliesTwo_of_six_cycles {k : Type u} [Field k] {A0 A1 A2 A3 A4 A5 : Five k}
    (h0 : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor A0)
    (h1 : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor A1)
    (h2 : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor A2)
    (h3 : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor A3)
    (h4 : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor A4)
    (h5 : (1 : RestrictionClass k (Fin 5)) ≤ ofTensor A5) :
    suppliesTwo (A0 ⊞ A1 ⊞ A2 ⊞ A3 ⊞ A4 ⊞ A5) := by
  have hsum : (6 : RestrictionClass k (Fin 5)) ≤
      ofTensor (A0 ⊞ A1 ⊞ A2 ⊞ A3 ⊞ A4 ⊞ A5) := by
    simp only [ofTensor_directSum]
    have h6 : (6 : RestrictionClass k (Fin 5)) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [h6]
    exact orderBounds.add_mono (orderBounds.add_mono (orderBounds.add_mono
      (orderBounds.add_mono (orderBounds.add_mono h0 h1) h2) h3) h4) h5
  have h26 : (2 : RestrictionClass k (Fin 5)) ≤ (6 : RestrictionClass k (Fin 5)) := by
    have hadd : (2 : RestrictionClass k (Fin 5)) + 4 = 6 := by norm_num
    simpa only [add_zero, hadd] using
      orderBounds.add_mono (le_refl (2 : RestrictionClass k (Fin 5)))
        (orderBounds.zero_le (4 : RestrictionClass k (Fin 5)))
  exact (ofTensor_le_iff _ _).mp (h26.trans hsum)

theorem suppliesTwo_S_C5 (k : Type u) [Field k] {q : ℕ} (hq : 1 ≤ q) :
    suppliesTwo (S_C5 k q) :=
  suppliesTwo_of_six_cycles (one_le_ofTensor_cycle hq _ _ _ _ _)
    (one_le_ofTensor_cycle hq _ _ _ _ _) (one_le_ofTensor_cycle hq _ _ _ _ _)
    (one_le_ofTensor_cycle hq _ _ _ _ _) (one_le_ofTensor_cycle hq _ _ _ _ _)
    (one_le_ofTensor_cycle hq _ _ _ _ _)

theorem suppliesTwo_T_C5 (k : Type u) [Field k] {q : ℕ} (hq : 1 ≤ q) :
    suppliesTwo (T_C5 k q) :=
  suppliesTwo_of_six_cycles (one_le_ofTensor_cycle hq _ _ _ _ _)
    (one_le_ofTensor_cycle hq _ _ _ _ _) (one_le_ofTensor_cycle hq _ _ _ _ _)
    (one_le_ofTensor_cycle hq _ _ _ _ _) (one_le_ofTensor_cycle hq _ _ _ _ _)
    (one_le_ofTensor_cycle hq _ _ _ _ _)

/-! ## Section 3: Unconditional Spectral & Operational Finite-`q` Lower Windows (Both Directions) -/

/-- Tropical peak of the 6 even Hamiltonian 5-cycles at `F`. -/
def evenMax {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (evenCost F)

/-- Tropical peak of the 6 odd Hamiltonian 5-cycles at `F`. -/
def oddMax {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (oddCost F)

private lemma evenCost_le_evenMax {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) (j : Fin 6) :
    evenCost F j ≤ evenMax F :=
  Finset.le_sup' (evenCost F) (Finset.mem_univ j)

private lemma oddCost_le_oddMax {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) (j : Fin 6) :
    oddCost F j ≤ oddMax F :=
  Finset.le_sup' (oddCost F) (Finset.mem_univ j)

/-- Helper: apply `PentagramC5.pentagram_cat0_lower_bound` to any relabeled `σ : Equiv.Perm (Fin 5)`. -/
private lemma rGold_sum_yOf_le {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5)) (M : ℝ)
    (heven : ∀ i : Fin 5, PentagramC5.evenCycle (uOf F σ) (yOf F σ) i ≤ M) :
    rGold * (∑ i : Fin 5, yOf F σ i) ≤ M :=
  PentagramC5.pentagram_cat0_lower_bound (uOf F σ) (yOf F σ) M
    (uOf_nonneg F σ) (yOf_nonneg F σ)
    (bnPtol_nonneg_of_spectralPoint F σ)
    heven
    (sum_weightW_pos_of_spectralPoint F σ)

/-- Even permutation `σ₀ = (1 2)(3 4) ∈ A₅` sending the pentagram `(0,2,4,1,3)` to `(0,1,3,2,4)`. -/
private def sigma0 : Equiv.Perm (Fin 5) :=
  Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4

/-- Even permutation `σᵢ(x) = σ₀(x) + i ∈ A₅` sending the pentagram to odd cycle `i + 1`. -/
private def sigmaRot (r : Fin 5) : Equiv.Perm (Fin 5) :=
  sigma0.trans (Equiv.addRight r)

/-- Odd permutation `τ = (2 3) ∈ S₅ \ A₅` swapping even and odd Hamiltonian 5-cycles bijectively. -/
private def tauSwap : Equiv.Perm (Fin 5) :=
  Equiv.swap (2 : Fin 5) 3

/-- Helper to simplify `evenCycle (uOf F σ) (yOf F σ) i` directly into `cycleCost` form. -/
private lemma evenCycle_of_perm_eq {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    PentagramC5.evenCycle (uOf F σ) (yOf F σ) i =
      cycleCost F (σ i) (σ (i + 2)) (σ (i + 3)) (σ (i + 1)) (σ (i + 4)) := by
  unfold PentagramC5.evenCycle uOf yOf cycleCost
  have h1 : i + 4 + 3 = i + 2 := by fin_cases i <;> decide
  have h2 : i + 4 + 4 = i + 3 := by fin_cases i <;> decide
  have h3 : i + 1 + 3 = i + 4 := by fin_cases i <;> decide
  have h4 : i + 1 + 4 = i := by fin_cases i <;> decide
  have h5 : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
  have h6 : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
  rw [h1, h2, h3, h4, h5, h6, F.wireDistance_comm (σ (i + 3)) (σ (i + 1)),
    F.wireDistance_comm (σ (i + 1)) (σ (i + 4))]
  ring

/-- Helper to simplify `∑ yOf F σ` directly into `cycleCost` of the permuted pentagram. -/
private lemma sum_yOf_eq_pentagram {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5)) :
    ∑ i : Fin 5, yOf F σ i =
      cycleCost F (σ 0) (σ 2) (σ 4) (σ 1) (σ 3) := by
  rw [Fin.sum_univ_five]
  unfold yOf cycleCost
  have hfin : (0 : Fin 5) + 2 = 2 ∧ (1 : Fin 5) + 2 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧
      (3 : Fin 5) + 2 = 0 ∧ (4 : Fin 5) + 2 = 1 := by decide
  rcases hfin with ⟨h0, h1, h2, h3, h4⟩
  simp only [h0, h1, h2, h3, h4]
  ring

/-- Helper: any of the 6 even permutations `id` or `sigmaRot r` keeps every `evenCycle` ≤ `evenMax`. -/
private lemma evenCycle_sigma_le_evenMax {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5))
    (hσ : σ = 1 ∨ ∃ r : Fin 5, σ = sigmaRot r) (i : Fin 5) :
    PentagramC5.evenCycle (uOf F σ) (yOf F σ) i ≤ evenMax F := by
  rw [evenCycle_of_perm_eq]
  have hle := evenCost_le_evenMax F
  have hmem : ∀ a b c d e : Fin 5,
      (∃ j : Fin 6, cycleCost F a b c d e = evenCost F j) →
      cycleCost F a b c d e ≤ evenMax F := by
    rintro a b c d e ⟨j, hj⟩; rw [hj]; exact hle j
  rcases hσ with rfl | ⟨r, rfl⟩
  · fin_cases i
    · exact hmem _ _ _ _ _ ⟨1, by unfold evenCost; rfl⟩
    · exact hmem _ _ _ _ _ ⟨2, by unfold evenCost; rfl⟩
    · exact hmem _ _ _ _ _ ⟨3, by unfold evenCost; rfl⟩
    · exact hmem _ _ _ _ _ ⟨4, by unfold evenCost; rfl⟩
    · exact hmem _ _ _ _ _ ⟨5, by unfold evenCost; rfl⟩
  · fin_cases r <;> fin_cases i <;>
      (first
      | (refine hmem _ _ _ _ _ ⟨0, ?_⟩; dsimp only; unfold evenCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨1, ?_⟩; dsimp only; unfold evenCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨2, ?_⟩; dsimp only; unfold evenCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨3, ?_⟩; dsimp only; unfold evenCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨4, ?_⟩; dsimp only; unfold evenCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨5, ?_⟩; dsimp only; unfold evenCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith)))

/--
Unconditional Golden-Ratio Spectral Lower Bound (Forward Direction):
for EVERY 5-party `OAI` `SpectralPoint k (Fin 5)` over EVERY field `k`,
`((2 + √5) / 5) * oddMax F ≤ evenMax F`.
-/
theorem pentagram_spectral_lower_fwd {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) :
    rGold * oddMax F ≤ evenMax F := by
  have hodd : ∀ j : Fin 6, rGold * oddCost F j ≤ evenMax F := by
    intro j
    fin_cases j
    · have h := rGold_sum_yOf_le F 1 (evenMax F) (evenCycle_sigma_le_evenMax F 1 (Or.inl rfl))
      rw [sum_yOf_eq_pentagram] at h
      simpa only [oddCost, Equiv.Perm.coe_one, id_eq] using h
    · have h := rGold_sum_yOf_le F (sigmaRot 0) (evenMax F)
        (evenCycle_sigma_le_evenMax F (sigmaRot 0) (Or.inr ⟨0, rfl⟩))
      rw [sum_yOf_eq_pentagram] at h
      have heq : cycleCost F (sigmaRot 0 0) (sigmaRot 0 2) (sigmaRot 0 4) (sigmaRot 0 1) (sigmaRot 0 3) =
          oddCost F 1 := by
        unfold oddCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]
      rwa [heq] at h
    · have h := rGold_sum_yOf_le F (sigmaRot 1) (evenMax F)
        (evenCycle_sigma_le_evenMax F (sigmaRot 1) (Or.inr ⟨1, rfl⟩))
      rw [sum_yOf_eq_pentagram] at h
      have heq : cycleCost F (sigmaRot 1 0) (sigmaRot 1 2) (sigmaRot 1 4) (sigmaRot 1 1) (sigmaRot 1 3) =
          oddCost F 2 := by
        unfold oddCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]
      rwa [heq] at h
    · have h := rGold_sum_yOf_le F (sigmaRot 2) (evenMax F)
        (evenCycle_sigma_le_evenMax F (sigmaRot 2) (Or.inr ⟨2, rfl⟩))
      rw [sum_yOf_eq_pentagram] at h
      have heq : cycleCost F (sigmaRot 2 0) (sigmaRot 2 2) (sigmaRot 2 4) (sigmaRot 2 1) (sigmaRot 2 3) =
          oddCost F 3 := by
        unfold oddCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]
      rwa [heq] at h
    · have h := rGold_sum_yOf_le F (sigmaRot 3) (evenMax F)
        (evenCycle_sigma_le_evenMax F (sigmaRot 3) (Or.inr ⟨3, rfl⟩))
      rw [sum_yOf_eq_pentagram] at h
      have heq : cycleCost F (sigmaRot 3 0) (sigmaRot 3 2) (sigmaRot 3 4) (sigmaRot 3 1) (sigmaRot 3 3) =
          oddCost F 4 := by
        unfold oddCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]
      rwa [heq] at h
    · have h := rGold_sum_yOf_le F (sigmaRot 4) (evenMax F)
        (evenCycle_sigma_le_evenMax F (sigmaRot 4) (Or.inr ⟨4, rfl⟩))
      rw [sum_yOf_eq_pentagram] at h
      have heq : cycleCost F (sigmaRot 4 0) (sigmaRot 4 2) (sigmaRot 4 4) (sigmaRot 4 1) (sigmaRot 4 3) =
          oddCost F 5 := by
        unfold oddCost cycleCost sigmaRot sigma0; simp [Equiv.swap_apply_def]
      rwa [heq] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (oddCost F)
  change oddMax F = oddCost F j at hj
  rw [hj]
  exact hodd j

/-- Helper: odd permutations `σ.trans tauSwap` send every `evenCycle` to one of the 6 odd cycles. -/
private lemma evenCycle_tau_le_oddMax {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) (σ : Equiv.Perm (Fin 5))
    (hσ : σ = 1 ∨ ∃ r : Fin 5, σ = sigmaRot r) (i : Fin 5) :
    PentagramC5.evenCycle (uOf F (σ.trans tauSwap)) (yOf F (σ.trans tauSwap)) i ≤ oddMax F := by
  rw [evenCycle_of_perm_eq]
  have hle := oddCost_le_oddMax F
  have hmem : ∀ a b c d e : Fin 5,
      (∃ j : Fin 6, cycleCost F a b c d e = oddCost F j) →
      cycleCost F a b c d e ≤ oddMax F := by
    rintro a b c d e ⟨j, hj⟩; rw [hj]; exact hle j
  rcases hσ with rfl | ⟨r, rfl⟩
  · fin_cases i <;>
      (first
      | (refine hmem _ _ _ _ _ ⟨0, ?_⟩; dsimp only; unfold oddCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨1, ?_⟩; dsimp only; unfold oddCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; done)
      | (refine hmem _ _ _ _ _ ⟨2, ?_⟩; dsimp only; unfold oddCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; done)
      | (refine hmem _ _ _ _ _ ⟨3, ?_⟩; dsimp only; unfold oddCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨4, ?_⟩; dsimp only; unfold oddCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨5, ?_⟩; dsimp only; unfold oddCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith)))
  · fin_cases r <;> fin_cases i <;>
      (first
      | (refine hmem _ _ _ _ _ ⟨0, ?_⟩; dsimp only; unfold oddCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨1, ?_⟩; dsimp only; unfold oddCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨2, ?_⟩; dsimp only; unfold oddCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨3, ?_⟩; dsimp only; unfold oddCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨4, ?_⟩; dsimp only; unfold oddCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hmem _ _ _ _ _ ⟨5, ?_⟩; dsimp only; unfold oddCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith)))

/--
Unconditional Golden-Ratio Spectral Lower Bound (Reverse Direction):
for EVERY 5-party `OAI` `SpectralPoint k (Fin 5)` over EVERY field `k`,
`((2 + √5) / 5) * evenMax F ≤ oddMax F`.
-/
theorem pentagram_spectral_lower_rev {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) :
    rGold * evenMax F ≤ oddMax F := by
  have heven : ∀ j : Fin 6, rGold * evenCost F j ≤ oddMax F := by
    intro j
    have hstep (σ : Equiv.Perm (Fin 5)) (hσ : σ = 1 ∨ ∃ r : Fin 5, σ = sigmaRot r)
        (heq : cycleCost F (tauSwap (σ 0)) (tauSwap (σ 2)) (tauSwap (σ 4))
          (tauSwap (σ 1)) (tauSwap (σ 3)) = evenCost F j) :
        rGold * evenCost F j ≤ oddMax F := by
      have h := rGold_sum_yOf_le F (σ.trans tauSwap) (oddMax F) (evenCycle_tau_le_oddMax F σ hσ)
      rw [sum_yOf_eq_pentagram] at h
      simpa only [Equiv.trans_apply, heq] using h
    fin_cases j <;>
      (first
      | (refine hstep 1 (Or.inl rfl) ?_; dsimp only; unfold evenCost cycleCost tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hstep (sigmaRot 0) (Or.inr ⟨0, rfl⟩) ?_; dsimp only; unfold evenCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; done)
      | (refine hstep (sigmaRot 1) (Or.inr ⟨1, rfl⟩) ?_; dsimp only; unfold evenCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; done)
      | (refine hstep (sigmaRot 2) (Or.inr ⟨2, rfl⟩) ?_; dsimp only; unfold evenCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hstep (sigmaRot 3) (Or.inr ⟨3, rfl⟩) ?_; dsimp only; unfold evenCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith))
      | (refine hstep (sigmaRot 4) (Or.inr ⟨4, rfl⟩) ?_; dsimp only; unfold evenCost cycleCost sigmaRot sigma0 tauSwap; simp [Equiv.swap_apply_def]; all_goals (norm_wd F; linarith)))
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (evenCost F)
  change evenMax F = evenCost F j at hj
  rw [hj]
  exact heven j

/-- Every 5-party spectral point has `5 / 4 ≤ evenMax F` and `5 / 4 ≤ oddMax F`. -/
theorem five_div_four_le_peaks {k : Type u} [Field k] (F : SpectralPoint k (Fin 5)) :
    (5 : ℝ) / 4 ≤ evenMax F ∧ (5 : ℝ) / 4 ≤ oddMax F := by
  have htot := five_div_two_le_sum_uy F 1
  have hfin : (0 : Fin 5) + 2 = 2 ∧ (0 : Fin 5) + 3 = 3 ∧ (0 : Fin 5) + 4 = 4 ∧
      (1 : Fin 5) + 2 = 3 ∧ (1 : Fin 5) + 3 = 4 ∧ (1 : Fin 5) + 4 = 0 ∧
      (2 : Fin 5) + 2 = 4 ∧ (2 : Fin 5) + 3 = 0 ∧ (2 : Fin 5) + 4 = 1 ∧
      (3 : Fin 5) + 2 = 0 ∧ (3 : Fin 5) + 3 = 1 ∧ (3 : Fin 5) + 4 = 2 ∧
      (4 : Fin 5) + 2 = 1 ∧ (4 : Fin 5) + 3 = 2 ∧ (4 : Fin 5) + 4 = 3 := by decide
  rcases hfin with ⟨h02, h03, h04, h12, h13, h14, h22, h23, h24, h32, h33, h34, h42, h43, h44⟩
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at htot
  simp only [uOf, yOf, Equiv.Perm.coe_one, id_eq,
    h02, h03, h04, h12, h13, h14, h22, h23, h24, h32, h33, h34, h42, h43, h44] at htot
  have hsumE : ∑ j : Fin 6, evenCost F j =
      3 * (F.wireDistance 3 4 + F.wireDistance 4 0 + F.wireDistance 0 1 +
           F.wireDistance 1 2 + F.wireDistance 2 3 + F.wireDistance 0 2 +
           F.wireDistance 1 3 + F.wireDistance 2 4 + F.wireDistance 3 0 +
           F.wireDistance 4 1) := by
    rw [Fin.sum_univ_six]
    unfold evenCost cycleCost
    norm_wd F
    ring
  have hsumO : ∑ j : Fin 6, oddCost F j =
      3 * (F.wireDistance 3 4 + F.wireDistance 4 0 + F.wireDistance 0 1 +
           F.wireDistance 1 2 + F.wireDistance 2 3 + F.wireDistance 0 2 +
           F.wireDistance 1 3 + F.wireDistance 2 4 + F.wireDistance 3 0 +
           F.wireDistance 4 1) := by
    rw [Fin.sum_univ_six]
    unfold oddCost cycleCost
    norm_wd F
    ring
  have hE6 : ∑ j : Fin 6, evenCost F j ≤ 6 * evenMax F := by
    calc ∑ j : Fin 6, evenCost F j
        ≤ ∑ _j : Fin 6, evenMax F := Finset.sum_le_sum (fun j _ => evenCost_le_evenMax F j)
      _ = 6 * evenMax F := by simp [Finset.sum_const, Finset.card_univ]
  have hO6 : ∑ j : Fin 6, oddCost F j ≤ 6 * oddMax F := by
    calc ∑ j : Fin 6, oddCost F j
        ≤ ∑ _j : Fin 6, oddMax F := Finset.sum_le_sum (fun j _ => oddCost_le_oddMax F j)
      _ = 6 * oddMax F := by simp [Finset.sum_const, Finset.card_univ]
  constructor <;> linarith

private lemma log_sum_rpow_bounds {q : ℕ} (hq : 2 ≤ q) (f : Fin 6 → ℝ) :
    let M := Finset.univ.sup' Finset.univ_nonempty f
    M * Real.log (q : ℝ) ≤ Real.log (∑ j : Fin 6, (q : ℝ) ^ (f j)) ∧
    Real.log (∑ j : Fin 6, (q : ℝ) ^ (f j)) ≤ M * Real.log (q : ℝ) + Real.log 6 := by
  intro M
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans zero_lt_one hq1
  have hrpow_pos (j : Fin 6) : 0 < (q : ℝ) ^ (f j) := Real.rpow_pos_of_pos hqpos (f j)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  change M = f j0 at hj0
  have hlow : (q : ℝ) ^ M ≤ ∑ j : Fin 6, (q : ℝ) ^ (f j) := by
    rw [hj0]
    exact Finset.single_le_sum (fun j _ => le_of_lt (hrpow_pos j)) (Finset.mem_univ j0)
  have hhi : ∑ j : Fin 6, (q : ℝ) ^ (f j) ≤ 6 * (q : ℝ) ^ M := by
    calc ∑ j : Fin 6, (q : ℝ) ^ (f j)
        ≤ ∑ _j : Fin 6, (q : ℝ) ^ M :=
          Finset.sum_le_sum (fun j _ =>
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hq1) (Finset.le_sup' f (Finset.mem_univ j)))
      _ = 6 * (q : ℝ) ^ M := by simp [Finset.sum_const, Finset.card_univ]
  have hsum_pos : 0 < ∑ j : Fin 6, (q : ℝ) ^ (f j) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hqpos M) hlow
  constructor
  · have h1 := Real.log_le_log (Real.rpow_pos_of_pos hqpos M) hlow
    rwa [Real.log_rpow hqpos] at h1
  · have h2 := Real.log_le_log hsum_pos hhi
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hqpos M).ne', Real.log_rpow hqpos] at h2
    linarith

private lemma ratio_lower_of_bounds {r A B L6 Lq B_S B_T : ℝ}
    (hr : 0 < r) (hL6 : 0 ≤ L6) (hLq : 0 < Lq) (hB : (5 : ℝ) / 4 ≤ B)
    (hAB : r * B ≤ A) (hlogS : A * Lq ≤ B_S) (hlogT : B_T ≤ B * Lq + L6) (hBT_pos : 0 < B_T) :
    r - (4 / 5 : ℝ) * r * L6 / Lq ≤ B_S / B_T := by
  have hBpos : 0 < B := by linarith
  have hBLq : 0 < B * Lq := mul_pos hBpos hLq
  have hden : 0 < B * Lq + L6 := by linarith
  have hstep1 : (r * B * Lq) / (B * Lq + L6) ≤ B_S / B_T := by
    have hnum : r * B * Lq ≤ B_S := by nlinarith only [hAB, hlogS, hLq]
    have h1 : (r * B * Lq) / (B * Lq + L6) ≤ B_S / (B * Lq + L6) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden)
    have hBS_nn : 0 ≤ B_S := by
      have : 0 < r * B * Lq := by positivity
      linarith
    have h2 : B_S / (B * Lq + L6) ≤ B_S / B_T :=
      div_le_div_of_nonneg_left hBS_nn hBT_pos hlogT
    exact h1.trans h2
  have hstep2 : r - r * L6 / (B * Lq) ≤ (r * B * Lq) / (B * Lq + L6) := by
    rw [le_div_iff₀ hden]
    have hmul : (r * L6 / (B * Lq)) * (B * Lq) = r * L6 := div_mul_cancel₀ _ hBLq.ne'
    have hnn : 0 ≤ (r * L6 / (B * Lq)) * L6 := by positivity
    nlinarith only [hmul, hnn]
  have hstep3 : r * L6 / (B * Lq) ≤ (4 / 5 : ℝ) * r * L6 / Lq := by
    rw [div_le_div_iff₀ hBLq hLq]
    have hmul : 0 ≤ r * L6 * Lq := by positivity
    nlinarith only [hB, hmul]
  linarith

/--
Unconditional Operational Finite-`q` Lower Window (BOTH Directions):
for EVERY field `k` and EVERY `q ≥ 2` (with ZERO Euclidean or flat assumptions),
  `rGold - (4 / 5) * rGold * Real.log 6 / Real.log q ≤ ExactRate.rate (S_C5 k q) (T_C5 k q)`
  `rGold - (4 / 5) * rGold * Real.log 6 / Real.log q ≤ ExactRate.rate (T_C5 k q) (S_C5 k q)`.
-/
theorem pentagram_operational_lower_window (k : Type u) [Field k] {q : ℕ} (hq : 2 ≤ q) :
    rGold - (4 / 5 : ℝ) * rGold * Real.log 6 / Real.log (q : ℝ) ≤
      ExactRate.rate (S_C5 k q) (T_C5 k q) ∧
    rGold - (4 / 5 : ℝ) * rGold * Real.log 6 / Real.log (q : ℝ) ≤
      ExactRate.rate (T_C5 k q) (S_C5 k q) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hS := suppliesTwo_S_C5 k hq1
  have hT := suppliesTwo_T_C5 k hq1
  have hLq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hL6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  constructor
  · apply ExactRate.lower hS hT
    intro F
    have hE := log_sum_rpow_bounds hq (evenCost F)
    have hO := log_sum_rpow_bounds hq (oddCost F)
    have hpk := five_div_four_le_peaks F
    have hBT_pos : 0 < Real.log (F.value (T_C5 k q) : ℝ) :=
      Real.log_pos (ExactRate.value_gt_one hT F)
    rw [value_T_C5 F hq0] at hBT_pos
    unfold ExactRate.priceRatio
    rw [value_S_C5 F hq0, value_T_C5 F hq0]
    exact ratio_lower_of_bounds rGold_pos hL6 hLq hpk.2 (pentagram_spectral_lower_fwd F)
      hE.1 hO.2 hBT_pos
  · apply ExactRate.lower hT hS
    intro F
    have hE := log_sum_rpow_bounds hq (evenCost F)
    have hO := log_sum_rpow_bounds hq (oddCost F)
    have hpk := five_div_four_le_peaks F
    have hBS_pos : 0 < Real.log (F.value (S_C5 k q) : ℝ) :=
      Real.log_pos (ExactRate.value_gt_one hS F)
    rw [value_S_C5 F hq0] at hBS_pos
    unfold ExactRate.priceRatio
    rw [value_S_C5 F hq0, value_T_C5 F hq0]
    exact ratio_lower_of_bounds rGold_pos hL6 hLq hpk.1 (pentagram_spectral_lower_rev F)
      hO.1 hE.2 hBS_pos

/-! ## Section 4: Exact Blindness Under All 10 Two-Party Mergers & Every 1D Line Metric -/

/--
If two parties `a, b` merge (`F.wireDistance a b = 0`), swapping `a` and `b` preserves
every pairwise wire distance of `F`.
-/
private lemma wireDistance_swap_of_zero {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) {a b : Fin 5} (hab : F.wireDistance a b = 0)
    (x y : Fin 5) :
    F.wireDistance (Equiv.swap a b x) (Equiv.swap a b y) = F.wireDistance x y := by
  have hpt (z : Fin 5) : F.wireDistance (Equiv.swap a b z) z = 0 := by
    by_cases hza : z = a
    · subst hza; rw [Equiv.swap_apply_left, F.wireDistance_comm, hab]
    · by_cases hzb : z = b
      · subst hzb; rw [Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb, F.wireDistance_self]
  have hle1 : F.wireDistance (Equiv.swap a b x) (Equiv.swap a b y) ≤ F.wireDistance x y := by
    have t1 := F.wireDistance_triangle (Equiv.swap a b x) x (Equiv.swap a b y)
    have t2 := F.wireDistance_triangle x y (Equiv.swap a b y)
    rw [hpt x] at t1
    rw [F.wireDistance_comm y (Equiv.swap a b y), hpt y] at t2
    linarith
  have hle2 : F.wireDistance x y ≤ F.wireDistance (Equiv.swap a b x) (Equiv.swap a b y) := by
    have t1 := F.wireDistance_triangle x (Equiv.swap a b x) y
    have t2 := F.wireDistance_triangle (Equiv.swap a b x) (Equiv.swap a b y) y
    rw [F.wireDistance_comm x (Equiv.swap a b x), hpt x] at t1
    rw [hpt y] at t2
    linarith
  linarith

/--
Exact finite-`q` spectral blindness for a coincident pair. Grouped restriction
classes for all 51 non-discrete partitions are treated separately in `FiveProof.merge`.
In particular, whenever `F : SpectralPoint k (Fin 5)` has `F.wireDistance a b = 0` for ANY `a ≠ b`,
`F.value (S_C5 k q) = F.value (T_C5 k q)` identically for every `q ≥ 1`, and
`ExactRate.priceRatio (S_C5 k q) (T_C5 k q) F = 1`.
-/
theorem pentagram_two_party_merger_blind {k : Type u} [Field k]
    (F : SpectralPoint k (Fin 5)) {a b : Fin 5} (hne : a ≠ b)
    (hab : F.wireDistance a b = 0) {q : ℕ} (hq : 1 ≤ q) :
    F.value (S_C5 k q) = F.value (T_C5 k q) ∧
    ExactRate.priceRatio (S_C5 k q) (T_C5 k q) F = 1 := by
  have hq0 : 0 < q := by omega
  have hsw := wireDistance_swap_of_zero F hab
  have hval : (F.value (S_C5 k q) : ℝ) = (F.value (T_C5 k q) : ℝ) := by
    rw [value_S_C5 F hq0, value_T_C5 F hq0, Fin.sum_univ_six, Fin.sum_univ_six]
    have hcyc (v0 v1 v2 v3 v4 : Fin 5) :
        cycleCost F (Equiv.swap a b v0) (Equiv.swap a b v1) (Equiv.swap a b v2)
          (Equiv.swap a b v3) (Equiv.swap a b v4) = cycleCost F v0 v1 v2 v3 v4 := by
      unfold cycleCost; simp only [hsw]
    fin_cases a <;> fin_cases b <;> dsimp only at hne hcyc ⊢
    all_goals first
      | exact absurd rfl hne
      | (have h0 := hcyc 0 1 2 3 4
         have h1 := hcyc 0 2 3 1 4
         have h2 := hcyc 1 3 4 2 0
         have h3 := hcyc 2 4 0 3 1
         have h4 := hcyc 3 0 1 4 2
         have h5 := hcyc 4 1 2 0 3
         unfold evenCost oddCost
         rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
         unfold cycleCost
         simp only [Equiv.swap_apply_def]
         norm_num
         norm_wd F
         ring_nf)
  have hval_nn : F.value (S_C5 k q) = F.value (T_C5 k q) := NNReal.coe_injective hval
  refine ⟨hval_nn, ?_⟩
  unfold ExactRate.priceRatio
  rw [hval]
  have hpos : Real.log (F.value (T_C5 k q) : ℝ) ≠ 0 :=
    (Real.log_pos (ExactRate.value_gt_one (suppliesTwo_T_C5 k hq) F)).ne'
  exact div_self hpos

/--
Exact 1D Line Blindness (symbolic tropical identity on every ordered 5-point line):
for any `0 ≤ a, b, c, d` with sorted positions `0, a, a+b, a+b+c, a+b+c+d`,
BOTH the even cycle `(0, 2, 3, 1, 4)` and the odd cycle `(0, 2, 4, 1, 3)` attain the exact
global maximum `2a + 4b + 4c + 2d` over all 12 Hamiltonian 5-cycles (so `evenMax = oddMax`).
-/
theorem pentagram_1d_line_blind (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    let pos : Fin 5 → ℝ := ![0, a, a + b, a + b + c, a + b + c + d]
    let d1 (i j : Fin 5) : ℝ := |pos i - pos j|
    let cyc (v0 v1 v2 v3 v4 : Fin 5) : ℝ :=
      d1 v0 v1 + d1 v1 v2 + d1 v2 v3 + d1 v3 v4 + d1 v4 v0
    let M : ℝ := 2 * a + 4 * b + 4 * c + 2 * d
    cyc 0 2 3 1 4 = M ∧ cyc 0 2 4 1 3 = M ∧
    (cyc 0 1 2 3 4 ≤ M ∧ cyc 0 2 3 1 4 ≤ M ∧ cyc 1 3 4 2 0 ≤ M ∧
     cyc 2 4 0 3 1 ≤ M ∧ cyc 3 0 1 4 2 ≤ M ∧ cyc 4 1 2 0 3 ≤ M) ∧
    (cyc 0 2 4 1 3 ≤ M ∧ cyc 0 1 3 2 4 ≤ M ∧ cyc 1 2 4 3 0 ≤ M ∧
     cyc 2 3 0 4 1 ≤ M ∧ cyc 3 4 1 0 2 ≤ M ∧ cyc 4 0 2 1 3 ≤ M) := by
  intro pos d1 cyc M
  have h01 : d1 0 1 = a := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zero_sub, abs_neg, abs_of_nonneg ha]
  have h02 : d1 0 2 = a + b := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_zero, Matrix.cons_val]
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have h03 : d1 0 3 = a + b + c := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_zero, Matrix.cons_val]
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have h04 : d1 0 4 = a + b + c + d := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_zero, Matrix.cons_val]
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  have h12 : d1 1 2 = b := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_one, Matrix.cons_val]
    rw [show a - (a + b) = -b by ring, abs_neg, abs_of_nonneg hb]
  have h13 : d1 1 3 = b + c := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_one, Matrix.cons_val]
    rw [show a - (a + b + c) = -(b + c) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have h14 : d1 1 4 = b + c + d := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val_one, Matrix.cons_val]
    rw [show a - (a + b + c + d) = -(b + c + d) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have h23 : d1 2 3 = c := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val]
    rw [show a + b - (a + b + c) = -c by ring, abs_neg, abs_of_nonneg hc]
  have h24 : d1 2 4 = c + d := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val]
    rw [show a + b - (a + b + c + d) = -(c + d) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have h34 : d1 3 4 = d := by
    dsimp only [d1, pos]; simp only [Matrix.cons_val]
    rw [show a + b + c - (a + b + c + d) = -d by ring, abs_neg, abs_of_nonneg hd]
  have hsym (i j : Fin 5) : d1 i j = d1 j i := abs_sub_comm (pos i) (pos j)
  dsimp only [cyc, M]
  simp only [hsym 1 0, hsym 2 0, hsym 3 0, hsym 4 0, hsym 2 1, hsym 3 1,
    hsym 4 1, hsym 3 2, hsym 4 2, hsym 4 3,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  refine ⟨by ring, by ring, ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-! ## Section 5: Explicit Regular Pentagon in `ℝ^2` & Exact Sharp Limit Under `HasSpectralFlat k 2` -/

private def pc1 : ℝ := (s5 - 1) / 4
private def ps1 : ℝ := Real.sqrt ((5 + s5) / 8)
private def pc2 : ℝ := -(s5 + 1) / 4
private def ps2 : ℝ := Real.sqrt ((5 - s5) / 8)
private def sideLen : ℝ := Real.sqrt ((5 - s5) / 2)
private def diagLen : ℝ := Real.sqrt ((5 + s5) / 2)

private lemma ps1_sq : ps1 ^ 2 = (5 + s5) / 8 :=
  Real.sq_sqrt (by linarith [s5_gt_two'])

private lemma ps2_sq : ps2 ^ 2 = (5 - s5) / 8 :=
  Real.sq_sqrt (by linarith [s5_lt_three'])

private lemma ps1_mul_ps2 : ps1 * ps2 = s5 / 4 := by
  have h12 : 0 ≤ ps1 * ps2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ s5 / 4 := by linarith [s5_gt_two']
  have hsq : (ps1 * ps2) ^ 2 = (s5 / 4) ^ 2 := by
    rw [mul_pow, ps1_sq, ps2_sq]
    have hs := s5_sq'
    nlinarith
  nlinarith

private lemma sideLen_pos : 0 < sideLen :=
  Real.sqrt_pos.mpr (by linarith [s5_lt_three'])

private lemma diagLen_eq_phi_sideLen : diagLen = phi * sideLen := by
  have h1 : 0 ≤ diagLen := Real.sqrt_nonneg _
  have h2 : 0 ≤ phi * sideLen := mul_nonneg (by linarith [phi_gt_one]) (le_of_lt sideLen_pos)
  have hsq : diagLen ^ 2 = (phi * sideLen) ^ 2 := by
    rw [mul_pow, diagLen, sideLen, Real.sq_sqrt (by linarith [s5_gt_two']),
      Real.sq_sqrt (by linarith [s5_lt_three'])]
    unfold phi
    have hs := s5_sq'
    nlinarith
  nlinarith

/-- Explicit algebraic coordinates of the unit-radius regular pentagon in `ℝ^2`. -/
def pentagonVerts : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![pc1, ps1]
  | 2 => WithLp.toLp 2 ![pc2, ps2]
  | 3 => WithLp.toLp 2 ![pc2, -ps2]
  | 4 => WithLp.toLp 2 ![pc1, -ps1]

private lemma dist_sq_plane (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

private lemma dist_eq_of_sq {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = r ^ 2) : dist x y = r := by
  have h1 : dist x y ^ 2 = r ^ 2 := (dist_sq_plane x y).trans h
  have h2 : 0 ≤ dist x y := dist_nonneg
  nlinarith

private lemma sideLen_sq : sideLen ^ 2 = (5 - s5) / 2 :=
  Real.sq_sqrt (by linarith [s5_lt_three'])

private lemma diagLen_sq : diagLen ^ 2 = (5 + s5) / 2 :=
  Real.sq_sqrt (by linarith [s5_gt_two'])

/-- All 5 sides equal `sideLen` and all 5 diagonals equal `phi * sideLen`. -/
theorem pentagon_distances :
    (dist (pentagonVerts 0) (pentagonVerts 1) = sideLen ∧
     dist (pentagonVerts 1) (pentagonVerts 2) = sideLen ∧
     dist (pentagonVerts 2) (pentagonVerts 3) = sideLen ∧
     dist (pentagonVerts 3) (pentagonVerts 4) = sideLen ∧
     dist (pentagonVerts 4) (pentagonVerts 0) = sideLen) ∧
    (dist (pentagonVerts 0) (pentagonVerts 2) = phi * sideLen ∧
     dist (pentagonVerts 1) (pentagonVerts 3) = phi * sideLen ∧
     dist (pentagonVerts 2) (pentagonVerts 4) = phi * sideLen ∧
     dist (pentagonVerts 3) (pentagonVerts 0) = phi * sideLen ∧
     dist (pentagonVerts 4) (pentagonVerts 1) = phi * sideLen) := by
  have hs := s5_sq'
  have hp1 := ps1_sq
  have hp2 := ps2_sq
  have hp12 := ps1_mul_ps2
  have hsl := sideLen_sq
  have hdl := diagLen_sq
  have hnnS : 0 ≤ sideLen := le_of_lt sideLen_pos
  have hnnD : 0 ≤ diagLen := Real.sqrt_nonneg _
  rw [← diagLen_eq_phi_sideLen]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact dist_eq_of_sq hnnS (by dsimp [pentagonVerts, pc1]; nlinarith)
  · exact dist_eq_of_sq hnnS (by dsimp [pentagonVerts, pc1, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnS (by dsimp [pentagonVerts, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnS (by dsimp [pentagonVerts, pc1, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnS (by dsimp [pentagonVerts, pc1]; nlinarith)
  · exact dist_eq_of_sq hnnD (by dsimp [pentagonVerts, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnD (by dsimp [pentagonVerts, pc1, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnD (by dsimp [pentagonVerts, pc1, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnD (by dsimp [pentagonVerts, pc2]; nlinarith)
  · exact dist_eq_of_sq hnnD (by dsimp [pentagonVerts, pc1]; nlinarith)

/-- The regular pentagon embedding `Fin 5 ↪ EuclideanSpace ℝ (Fin 2)`. -/
def pentagonPlacement : Fin 5 ↪ EuclideanSpace ℝ (Fin 2) :=
  ⟨pentagonVerts, by
    intro a b hab
    have hd : dist (pentagonVerts a) (pentagonVerts b) = 0 := by rw [hab, dist_self]
    have hs : 0 < sideLen := sideLen_pos
    have hphi : 0 < phi * sideLen := mul_pos (by linarith [phi_gt_one]) sideLen_pos
    obtain ⟨⟨s01, s12, s23, s34, s40⟩, ⟨d02, d13, d24, d30, d41⟩⟩ := pentagon_distances
    have hne : ∀ x y : Fin 5, x ≠ y → 0 < dist (pentagonVerts x) (pentagonVerts y) := by
      intro x y hxy
      match x, y with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => exact absurd rfl hxy
      | 0, 1 => rwa [s01]
      | 1, 0 => rw [dist_comm, s01]; exact hs
      | 1, 2 => rwa [s12]
      | 2, 1 => rw [dist_comm, s12]; exact hs
      | 2, 3 => rwa [s23]
      | 3, 2 => rw [dist_comm, s23]; exact hs
      | 3, 4 => rwa [s34]
      | 4, 3 => rw [dist_comm, s34]; exact hs
      | 4, 0 => rwa [s40]
      | 0, 4 => rw [dist_comm, s40]; exact hs
      | 0, 2 => rwa [d02]
      | 2, 0 => rw [dist_comm, d02]; exact hphi
      | 1, 3 => rwa [d13]
      | 3, 1 => rw [dist_comm, d13]; exact hphi
      | 2, 4 => rwa [d24]
      | 4, 2 => rw [dist_comm, d24]; exact hphi
      | 3, 0 => rwa [d30]
      | 0, 3 => rw [dist_comm, d30]; exact hphi
      | 4, 1 => rwa [d41]
      | 1, 4 => rw [dist_comm, d41]; exact hphi
    by_contra hxy
    linarith [hne a b hxy]⟩

/--
Under `OAI.Hierarchy.HasSpectralFlat k 2`, there exist spectral points `F_fwd` and `F_rev`
realizing the regular pentagon metric (up to a positive scale factor `a > 0`) in both orientations,
giving `evenMax F_fwd = rGold * oddMax F_fwd` and `oddMax F_rev = rGold * evenMax F_rev`.
-/
theorem regular_pentagon_spectral_points {k : Type u} [Field k]
    (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    (∃ F : SpectralPoint k (Fin 5), evenMax F = rGold * oddMax F) ∧
    (∃ G : SpectralPoint k (Fin 5), oddMax G = rGold * evenMax G) := by
  obtain ⟨P⟩ := hp
  obtain ⟨⟨s01, s12, s23, s34, s40⟩, ⟨d02, d13, d24, d30, d41⟩⟩ := pentagon_distances
  have hratio : ∀ a : ℝ, (2 + 3 * phi) * a = rGold * (5 * phi * a) := by
    intro a
    rw [← mul_assoc]
    have hc : (2 + 3 * phi : ℝ) = rGold * (5 * phi) := by
      unfold rGold phi; have hs := s5_sq'; nlinarith
    rw [hc]
  have hperim_le : ∀ a : ℝ, 0 ≤ a → 5 * a ≤ (2 + 3 * phi) * a := by
    intro a ha; nlinarith [phi_gt_one]
  have hodd_le : ∀ a : ℝ, 0 ≤ a → (3 + 2 * phi) * a ≤ 5 * phi * a := by
    intro a ha; nlinarith [phi_gt_one]
  constructor
  · obtain ⟨F, hF⟩ := RectangleSite.normalized_distances P pentagonPlacement
    refine ⟨F, ?_⟩
    set a : ℝ := sideLen / P.price (OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.diagonal (Fin 5) k (Fin 2)) pentagonPlacement
    have ha0 : 0 ≤ a := by
      have h01 := hF 0 1
      change F.wireDistance 0 1 = dist (pentagonVerts 0) (pentagonVerts 1) / _ at h01
      rw [s01] at h01
      linarith [F.wireDistance_nonneg 0 1]
    have hside (x y : Fin 5) (hxy : dist (pentagonVerts x) (pentagonVerts y) = sideLen) :
        F.wireDistance x y = a := by
      have := hF x y
      change F.wireDistance x y = dist (pentagonVerts x) (pentagonVerts y) / _ at this
      rw [hxy] at this
      exact this
    have hdiag (x y : Fin 5) (hxy : dist (pentagonVerts x) (pentagonVerts y) = phi * sideLen) :
        F.wireDistance x y = phi * a := by
      have := hF x y
      change F.wireDistance x y = dist (pentagonVerts x) (pentagonVerts y) / _ at this
      rw [hxy, mul_div_assoc] at this
      exact this
    have f01 := hside 0 1 s01
    have f12 := hside 1 2 s12
    have f23 := hside 2 3 s23
    have f34 := hside 3 4 s34
    have f04 : F.wireDistance 0 4 = a := by rw [F.wireDistance_comm]; exact hside 4 0 s40
    have f02 := hdiag 0 2 d02
    have f13 := hdiag 1 3 d13
    have f24 := hdiag 2 4 d24
    have f03 : F.wireDistance 0 3 = phi * a := by rw [F.wireDistance_comm]; exact hdiag 3 0 d30
    have f14 : F.wireDistance 1 4 = phi * a := by rw [F.wireDistance_comm]; exact hdiag 4 1 d41
    have hE_eq : evenMax F = (2 + 3 * phi) * a := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        fin_cases j <;> unfold evenCost cycleCost <;> norm_wd F <;>
          simp only [f01, f12, f23, f34, f04, f02, f13, f24, f03, f14]
        · linarith [hperim_le a ha0]
        · linarith
        · linarith
        · linarith
        · linarith
        · linarith
      · have h1 := evenCost_le_evenMax F 1
        unfold evenCost cycleCost at h1
        rw [F.wireDistance_comm 3 1, F.wireDistance_comm 4 0] at h1
        rw [f02, f23, f13, f14, f04] at h1
        linarith
    have hO_eq : oddMax F = 5 * phi * a := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        fin_cases j <;> unfold oddCost cycleCost <;> norm_wd F <;>
          simp only [f01, f12, f23, f34, f04, f02, f13, f24, f03, f14]
        · linarith
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
      · have h0 := oddCost_le_oddMax F 0
        unfold oddCost cycleCost at h0
        rw [F.wireDistance_comm 4 1, F.wireDistance_comm 3 0] at h0
        rw [f02, f24, f14, f13, f03] at h0
        linarith
    rw [hE_eq, hO_eq, hratio a]
  · let pRev : Fin 5 ↪ EuclideanSpace ℝ (Fin 2) := tauSwap.toEmbedding.trans pentagonPlacement
    obtain ⟨G, hG⟩ := RectangleSite.normalized_distances P pRev
    refine ⟨G, ?_⟩
    set a : ℝ := sideLen / P.price (OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw.diagonal (Fin 5) k (Fin 2)) pRev
    have ha0 : 0 ≤ a := by
      have h01 := hG 0 1
      change G.wireDistance 0 1 = dist (pentagonVerts (tauSwap 0)) (pentagonVerts (tauSwap 1)) / _ at h01
      have ht0 : tauSwap 0 = 0 := by decide
      have ht1 : tauSwap 1 = 1 := by decide
      rw [ht0, ht1, s01] at h01
      linarith [G.wireDistance_nonneg 0 1]
    have hside (x y : Fin 5) (hxy : dist (pentagonVerts (tauSwap x)) (pentagonVerts (tauSwap y)) = sideLen) :
        G.wireDistance x y = a := by
      have := hG x y
      change G.wireDistance x y = dist (pentagonVerts (tauSwap x)) (pentagonVerts (tauSwap y)) / _ at this
      rw [hxy] at this
      exact this
    have hdiag (x y : Fin 5) (hxy : dist (pentagonVerts (tauSwap x)) (pentagonVerts (tauSwap y)) = phi * sideLen) :
        G.wireDistance x y = phi * a := by
      have := hG x y
      change G.wireDistance x y = dist (pentagonVerts (tauSwap x)) (pentagonVerts (tauSwap y)) / _ at this
      rw [hxy, mul_div_assoc] at this
      exact this
    have g01 : G.wireDistance 0 1 = a := hside 0 1 (by simpa [tauSwap, Equiv.swap_apply_def] using s01)
    have g13 : G.wireDistance 1 3 = a := hside 1 3 (by simpa [tauSwap, Equiv.swap_apply_def] using s12)
    have g23 : G.wireDistance 2 3 = a := hside 2 3 (by simpa [tauSwap, Equiv.swap_apply_def, dist_comm] using s23)
    have g24 : G.wireDistance 2 4 = a := hside 2 4 (by simpa [tauSwap, Equiv.swap_apply_def] using s34)
    have g04 : G.wireDistance 0 4 = a := by
      rw [G.wireDistance_comm]; exact hside 4 0 (by simpa [tauSwap, Equiv.swap_apply_def] using s40)
    have g03 : G.wireDistance 0 3 = phi * a := hdiag 0 3 (by simpa [tauSwap, Equiv.swap_apply_def] using d02)
    have g12 : G.wireDistance 1 2 = phi * a := hdiag 1 2 (by simpa [tauSwap, Equiv.swap_apply_def] using d13)
    have g34 : G.wireDistance 3 4 = phi * a := hdiag 3 4 (by simpa [tauSwap, Equiv.swap_apply_def] using d24)
    have g02 : G.wireDistance 0 2 = phi * a := by
      rw [G.wireDistance_comm]; exact hdiag 2 0 (by simpa [tauSwap, Equiv.swap_apply_def] using d30)
    have g14 : G.wireDistance 1 4 = phi * a := by
      rw [G.wireDistance_comm]; exact hdiag 4 1 (by simpa [tauSwap, Equiv.swap_apply_def] using d41)
    have hO_eq : oddMax G = (2 + 3 * phi) * a := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        fin_cases j <;> unfold oddCost cycleCost <;> norm_wd G <;>
          simp only [g01, g13, g23, g24, g04, g03, g12, g34, g02, g14]
        · linarith
        · linarith [hperim_le a ha0]
        · linarith
        · linarith
        · linarith
        · linarith
      · have h0 := oddCost_le_oddMax G 0
        unfold oddCost cycleCost at h0
        rw [G.wireDistance_comm 4 1, G.wireDistance_comm 3 0] at h0
        rw [g02, g24, g14, g13, g03] at h0
        linarith
    have hE_eq : evenMax G = 5 * phi * a := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro j _
        fin_cases j <;> unfold evenCost cycleCost <;> norm_wd G <;>
          simp only [g01, g13, g23, g24, g04, g03, g12, g34, g02, g14]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith [hodd_le a ha0]
        · linarith
      · have h5 := evenCost_le_evenMax G 5
        unfold evenCost cycleCost at h5
        rw [G.wireDistance_comm 4 1, G.wireDistance_comm 2 0] at h5
        rw [g14, g12, g02, g03, g34] at h5
        linarith
    rw [hO_eq, hE_eq, hratio a]

private lemma ratio_upper_of_bounds {r A B L6 Lq B_S B_T : ℝ}
    (hr : 0 < r) (hL6 : 0 ≤ L6) (hLq : 0 < Lq) (hB : (5 : ℝ) / 4 ≤ B)
    (hAB : A = r * B) (hlogS : B_S ≤ A * Lq + L6) (hlogT : B * Lq ≤ B_T) :
    B_S / B_T ≤ r + (4 / 5 : ℝ) * L6 / Lq := by
  have hBpos : 0 < B := by linarith
  have hBLq : 0 < B * Lq := mul_pos hBpos hLq
  have hBT_pos : 0 < B_T := lt_of_lt_of_le hBLq hlogT
  have hstep1 : B_S / B_T ≤ (r * B * Lq + L6) / (B * Lq) := by
    have hnum : B_S ≤ r * B * Lq + L6 := by rwa [← hAB]
    have h1 : B_S / B_T ≤ (r * B * Lq + L6) / B_T :=
      div_le_div_of_nonneg_right hnum (le_of_lt hBT_pos)
    have hrnn : 0 ≤ r * B * Lq + L6 := by positivity
    have h2 : (r * B * Lq + L6) / B_T ≤ (r * B * Lq + L6) / (B * Lq) :=
      div_le_div_of_nonneg_left hrnn hBLq hlogT
    exact h1.trans h2
  have hstep2 : (r * B * Lq + L6) / (B * Lq) = r + L6 / (B * Lq) := by
    field_simp [hBLq.ne']
  have hstep3 : L6 / (B * Lq) ≤ (4 / 5 : ℝ) * L6 / Lq := by
    rw [div_le_div_iff₀ hBLq hLq]
    have hmul : 0 ≤ L6 * Lq := by positivity
    nlinarith only [hB, hmul]
  linarith

/--
Conditional Operational Finite-`q` Upper Window (BOTH Directions, under `HasSpectralFlat k 2`):
for EVERY field `k` with `OAI.Hierarchy.HasSpectralFlat k 2` and EVERY `q ≥ 2`,
  `ExactRate.rate (S_C5 k q) (T_C5 k q) ≤ rGold + (4 / 5) * Real.log 6 / Real.log q`
  `ExactRate.rate (T_C5 k q) (S_C5 k q) ≤ rGold + (4 / 5) * Real.log 6 / Real.log q`.
-/
theorem pentagram_regular_upper_window {k : Type u} [Field k]
    (hp : OAI.Hierarchy.HasSpectralFlat k 2) {q : ℕ} (hq : 2 ≤ q) :
    ExactRate.rate (S_C5 k q) (T_C5 k q) ≤
      rGold + (4 / 5 : ℝ) * Real.log 6 / Real.log (q : ℝ) ∧
    ExactRate.rate (T_C5 k q) (S_C5 k q) ≤
      rGold + (4 / 5 : ℝ) * Real.log 6 / Real.log (q : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hS := suppliesTwo_S_C5 k hq1
  have hT := suppliesTwo_T_C5 k hq1
  have hLq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hL6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  obtain ⟨⟨F, hF⟩, ⟨G, hG⟩⟩ := regular_pentagon_spectral_points hp
  constructor
  · have hrate : ExactRate.rate (S_C5 k q) (T_C5 k q) ≤
        ExactRate.priceRatio (S_C5 k q) (T_C5 k q) F :=
      (ExactRate.prop_5_2 hS hT).2 (Set.mem_range_self F)
    have hE := log_sum_rpow_bounds hq (evenCost F)
    have hO := log_sum_rpow_bounds hq (oddCost F)
    have hpk := five_div_four_le_peaks F
    have hup : ExactRate.priceRatio (S_C5 k q) (T_C5 k q) F ≤
        rGold + (4 / 5 : ℝ) * Real.log 6 / Real.log (q : ℝ) := by
      unfold ExactRate.priceRatio
      rw [value_S_C5 F hq0, value_T_C5 F hq0]
      exact ratio_upper_of_bounds rGold_pos hL6 hLq hpk.2 hF hE.2 hO.1
    exact hrate.trans hup
  · have hrate : ExactRate.rate (T_C5 k q) (S_C5 k q) ≤
        ExactRate.priceRatio (T_C5 k q) (S_C5 k q) G :=
      (ExactRate.prop_5_2 hT hS).2 (Set.mem_range_self G)
    have hE := log_sum_rpow_bounds hq (evenCost G)
    have hO := log_sum_rpow_bounds hq (oddCost G)
    have hpk := five_div_four_le_peaks G
    have hup : ExactRate.priceRatio (T_C5 k q) (S_C5 k q) G ≤
        rGold + (4 / 5 : ℝ) * Real.log 6 / Real.log (q : ℝ) := by
      unfold ExactRate.priceRatio
      rw [value_S_C5 G hq0, value_T_C5 G hq0]
      exact ratio_upper_of_bounds rGold_pos hL6 hLq hpk.1 hG hO.2 hE.1
    exact hrate.trans hup

/--
Exact Two-Sided Sharp Limiting Rate Theorem (under `OAI.Hierarchy.HasSpectralFlat k 2`):
the ordinary exact restriction rate `ExactRate.rate` between `S_C5 k q` and `T_C5 k q`
converges to `rGold = (2 + √5) / 5` in BOTH directions as `q → ∞`.
-/
theorem pentagram_exact_limit {k : Type u} [Field k]
    (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    Filter.Tendsto (fun q : ℕ => ExactRate.rate (S_C5 k q) (T_C5 k q))
      Filter.atTop (nhds rGold) ∧
    Filter.Tendsto (fun q : ℕ => ExactRate.rate (T_C5 k q) (S_C5 k q))
      Filter.atTop (nhds rGold) := by
  have hlog : Filter.Tendsto (fun q : ℕ => Real.log (q : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Filter.Tendsto
      (fun q : ℕ => rGold - (4 / 5 : ℝ) * rGold * Real.log 6 / Real.log (q : ℝ))
      Filter.atTop (nhds rGold) := by
    have h0 : Filter.Tendsto
        (fun q : ℕ => (4 / 5 : ℝ) * rGold * Real.log 6 / Real.log (q : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hhi : Filter.Tendsto
      (fun q : ℕ => rGold + (4 / 5 : ℝ) * Real.log 6 / Real.log (q : ℝ))
      Filter.atTop (nhds rGold) := by
    have h0 : Filter.Tendsto
        (fun q : ℕ => (4 / 5 : ℝ) * Real.log 6 / Real.log (q : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog
    simpa only [add_zero] using tendsto_const_nhds.add h0
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.eventually_atTop.mpr ⟨2, fun q hq => (pentagram_operational_lower_window k hq).1⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun q hq => (pentagram_regular_upper_window hp hq).1⟩)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.eventually_atTop.mpr ⟨2, fun q hq => (pentagram_operational_lower_window k hq).2⟩)
      (Filter.eventually_atTop.mpr ⟨2, fun q hq => (pentagram_regular_upper_window hp hq).2⟩)

#print axioms berg_nikolaev_of_hasCATZeroSegments
#print axioms bnPtol_of_hasCATZeroSegments
#print axioms bnPtol_nonneg_of_spectralPoint
#print axioms pentagram_spectral_lower_fwd
#print axioms pentagram_spectral_lower_rev
#print axioms pentagram_operational_lower_window
#print axioms pentagram_two_party_merger_blind
#print axioms pentagram_1d_line_blind
#print axioms pentagram_regular_upper_window
#print axioms pentagram_exact_limit

end PentagramOperationalRate

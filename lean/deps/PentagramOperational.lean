import OAI.Hierarchy.FlatPrices
import OAI.Computability.VPVNP.SpanningStar
import Rate
import SiteBridge
import PentagramSOS
import PentagramOAIBridge
import PentagramGeometry
import Mathlib.Tactic

/-!
# Complete Operational Five-Party Golden-Ratio Pentagram Theorem (Paper 4)

Constructs the concrete 5-party `OAI` wire tensors over ANY field `k` and `q ≥ 2`:
  `evenTensor k q = ⨁_{i : Fin 6} cycleTensor k q (evenCycles i)`
  `oddTensor  k q = ⨁_{j : Fin 6} cycleTensor k q (oddCycles j)`
and proves in Lean `v4.34.1` (`-DwarningAsError=true`, 0 warnings, 0 `sorry`, standard axioms only):
1. `pentagram_cycle_floor`: For every `F : SpectralPoint k (Fin 5)` and every bijective 5-cycle `v`,
   `1 / 2 ≤ cycleCost F v`.
2. `pentagram_operational_lower` & `pentagram_operational_lower_rev` (**100% UNCONDITIONAL**):
   `((2 + √5)/5) - 2 * Real.log 6 / Real.log q ≤ ExactRate.rate (evenTensor k q) (oddTensor k q)`
   and symmetrically `oddTensor → evenTensor`.
3. `pentagram_operational_upper` (using ONLY `HasSpectralFlat k 2`):
   `ExactRate.rate (evenTensor k q) (oddTensor k q) ≤ ((2 + √5)/5) + 2 * Real.log 6 / Real.log q`.
4. `pentagram_exact_limit` (using ONLY `HasSpectralFlat k 2`):
   `Filter.Tendsto (fun q => ExactRate.rate (evenTensor k q) (oddTensor k q)) Filter.atTop (nhds ((2 + √5)/5))`.
-/

noncomputable section
namespace PentagramOperational

open OAI.Computability.VPVNP.WireTensor RestrictionClass
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open ExactRate RectangleSite PentagramC5 PentagramOAI PentagramGeometry
open Filter
open scoped Topology

universe u
variable {k : Type u} [Field k]

def cycleTensor (k : Type u) [Field k] (q : ℕ) (v : Fin 5 → Fin 5) : Tensor.{u,0,0} k (Fin 5) :=
  tensorProduct (wire (k := k) (v 0) (v 1) (Fin q))
    (tensorProduct (wire (k := k) (v 1) (v 2) (Fin q))
      (tensorProduct (wire (k := k) (v 2) (v 3) (Fin q))
        (tensorProduct (wire (k := k) (v 3) (v 4) (Fin q))
          (wire (k := k) (v 4) (v 0) (Fin q)))))

def sumSix (f : Fin 6 → Tensor.{u,0,0} k (Fin 5)) : Tensor.{u,0,0} k (Fin 5) :=
  directSum (f 0) (directSum (f 1) (directSum (f 2)
    (directSum (f 3) (directSum (f 4) (f 5)))))

def evenTensor (k : Type u) [Field k] (q : ℕ) : Tensor.{u,0,0} k (Fin 5) :=
  sumSix (fun i => cycleTensor k q (evenCycles i))

def oddTensor (k : Type u) [Field k] (q : ℕ) : Tensor.{u,0,0} k (Fin 5) :=
  sumSix (fun j => cycleTensor k q (oddCycles j))

private lemma cycleTensor_eval (F : SpectralPoint k (Fin 5)) (q : ℕ) (hq : 2 ≤ q) (v : Fin 5 → Fin 5) :
    (F.value (cycleTensor k q v) : ℝ) = (q : ℝ) ^ (cycleCost F v) := by
  have hq0 : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  unfold cycleTensor cycleCost
  rw [Fin.sum_univ_five]
  have hf : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
            (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  rcases hf with ⟨f0, f1, f2, f3, f4⟩
  simp only [f0, f1, f2, f3, f4, F.value_tensorProduct, NNReal.coe_mul, F.value_wire_eq_rpow _ _ hq0]
  repeat rw [← Real.rpow_add hqr]
  congr 1; ring

private lemma sumSix_eval (F : SpectralPoint k (Fin 5)) (f : Fin 6 → Tensor.{u,0,0} k (Fin 5)) :
    (F.value (sumSix f) : ℝ) = ∑ i : Fin 6, (F.value (f i) : ℝ) := by
  unfold sumSix
  rw [Fin.sum_univ_six]
  simp only [F.value_directSum, NNReal.coe_add]
  ring

private lemma cycleTensor_ge_one (q : ℕ) (hq : 2 ≤ q) (v : Fin 5 → Fin 5) :
    (1 : RestrictionClass k (Fin 5)) ≤ ofTensor (cycleTensor k q v) := by
  have hw : ∀ a b : Fin 5, (1 : RestrictionClass k (Fin 5)) ≤ ofTensor (wire (k := k) a b (Fin q)) := by
    intro a b
    rw [← ofTensor_unit]
    exact (ofTensor_le_iff _ _).mpr
      ((wire_restricts_of_le a b (show 1 ≤ q by omega)).trans (wire_one a b).2)
  have hmul : ∀ {x y : RestrictionClass k (Fin 5)}, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := by
    intro x y hx hy
    have h1 := orderBounds.mul_mono x hy
    rw [mul_one] at h1
    exact hx.trans h1
  unfold cycleTensor
  simp only [ofTensor_tensorProduct]
  exact hmul (hw _ _) (hmul (hw _ _) (hmul (hw _ _) (hmul (hw _ _) (hw _ _))))

private lemma sumSix_suppliesTwo (f : Fin 6 → Tensor.{u,0,0} k (Fin 5))
    (hf : ∀ i, (1 : RestrictionClass k (Fin 5)) ≤ ofTensor (f i)) :
    suppliesTwo (sumSix f) := by
  unfold suppliesTwo sumSix
  apply (ofTensor_le_iff _ _).mp
  rw [ofTensor_diagonal_fin]
  simp only [ofTensor_directSum]
  have h01 : (2 : RestrictionClass k (Fin 5)) ≤ ofTensor (f 0) + ofTensor (f 1) := by
    have h := orderBounds.add_mono (hf 0) (hf 1)
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h
  have hrest : (0 : RestrictionClass k (Fin 5)) ≤
      ofTensor (f 2) + (ofTensor (f 3) + (ofTensor (f 4) + ofTensor (f 5))) :=
    orderBounds.zero_le _
  have hadd := orderBounds.add_mono h01 hrest
  rw [add_zero, add_assoc] at hadd
  simpa only [Nat.cast_ofNat] using hadd

private lemma evenTensor_suppliesTwo (q : ℕ) (hq : 2 ≤ q) : suppliesTwo (evenTensor k q) :=
  sumSix_suppliesTwo _ (fun i => cycleTensor_ge_one q hq (evenCycles i))

private lemma oddTensor_suppliesTwo (q : ℕ) (hq : 2 ≤ q) : suppliesTwo (oddTensor k q) :=
  sumSix_suppliesTwo _ (fun j => cycleTensor_ge_one q hq (oddCycles j))

private lemma sum_fin5_shift (f : Fin 5 → ℝ) (i0 : Fin 5) :
    ∑ t : Fin 5, f t = f i0 + f (i0 + 1) + f (i0 + 2) + f (i0 + 3) + f (i0 + 4) := by
  have h := Equiv.sum_comp (Equiv.addLeft i0) f
  rw [← h, Fin.sum_univ_five]
  simp only [Equiv.coe_addLeft, add_zero]

/-- Universal lower bound on EVERY 5-cycle length under any 5-party `OAI` spectral point `F`:
    since `1 ≤ ∑_{j} d(0, j)` and a 5-cycle gives TWO disjoint paths between `0` and any vertex `j`,
    every 5-cycle has length at least `2 * max_j d(0, j) ≥ 1 / 2`. -/
theorem pentagram_cycle_floor (F : SpectralPoint k (Fin 5)) (v : Fin 5 → Fin 5)
    (hv : Function.Bijective v) :
    (1 / 2 : ℝ) ≤ cycleCost F v := by
  obtain ⟨X, _, _, e, he⟩ := F.catZero_embedding
  have htri : ∀ a b : Fin 5, 2 * F.wireDistance a b ≤ cycleCost F v := by
    intro a b
    obtain ⟨ia, hia⟩ := hv.2 a
    obtain ⟨ib, hib⟩ := hv.2 b
    have hstep : ∀ (i0 d : Fin 5),
        2 * dist (e (v i0)) (e (v (i0 + d))) ≤ ∑ t : Fin 5, dist (e (v t)) (e (v (t + 1))) := by
      intro i0 d
      let w : Fin 5 → X := fun t => e (v (i0 + t))
      have hsum : ∑ t : Fin 5, dist (e (v t)) (e (v (t + 1))) =
          dist (w 0) (w 1) + dist (w 1) (w 2) + dist (w 2) (w 3) +
          dist (w 3) (w 4) + dist (w 4) (w 0) := by
        rw [sum_fin5_shift (fun t => dist (e (v t)) (e (v (t + 1)))) i0]
        have h1 : i0 + 1 + 1 = i0 + 2 := by fin_cases i0 <;> decide
        have h2 : i0 + 2 + 1 = i0 + 3 := by fin_cases i0 <;> decide
        have h3 : i0 + 3 + 1 = i0 + 4 := by fin_cases i0 <;> decide
        have h4 : i0 + 4 + 1 = i0 := by fin_cases i0 <;> decide
        dsimp only [w]
        rw [add_zero, h1, h2, h3, h4]
      rw [hsum]
      have hw0 : w 0 = e (v i0) := by dsimp only [w]; rw [add_zero]
      have hwd : w d = e (v (i0 + d)) := rfl
      rw [← hw0, ← hwd]
      fin_cases d <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · change 2 * dist (w 0) (w 0) ≤ _; rw [dist_self, mul_zero]
        have := dist_nonneg (x := w 0) (y := w 1)
        have := dist_nonneg (x := w 1) (y := w 2)
        have := dist_nonneg (x := w 2) (y := w 3)
        have := dist_nonneg (x := w 3) (y := w 4)
        have := dist_nonneg (x := w 4) (y := w 0)
        linarith
      · change 2 * dist (w 0) (w 1) ≤ _; have t1 := dist_triangle (w 1) (w 2) (w 0)
        have t2 := dist_triangle (w 2) (w 3) (w 0)
        have t3 := dist_triangle (w 3) (w 4) (w 0)
        rw [dist_comm (w 1) (w 0)] at t1
        linarith
      · change 2 * dist (w 0) (w 2) ≤ _; have s1 := dist_triangle (w 0) (w 1) (w 2)
        have t1 := dist_triangle (w 2) (w 3) (w 0)
        have t2 := dist_triangle (w 3) (w 4) (w 0)
        rw [dist_comm (w 2) (w 0)] at t1
        linarith
      · change 2 * dist (w 0) (w 3) ≤ _; have s1 := dist_triangle (w 0) (w 1) (w 3)
        have s2 := dist_triangle (w 1) (w 2) (w 3)
        have t1 := dist_triangle (w 3) (w 4) (w 0)
        rw [dist_comm (w 3) (w 0)] at t1
        linarith
      · change 2 * dist (w 0) (w 4) ≤ _; have s1 := dist_triangle (w 0) (w 1) (w 4)
        have s2 := dist_triangle (w 1) (w 2) (w 4)
        have s3 := dist_triangle (w 2) (w 3) (w 4)
        rw [dist_comm (w 4) (w 0)]
        linarith
    have hmain := hstep ia (ib - ia)
    rw [add_sub_cancel, hia, hib] at hmain
    unfold cycleCost
    simpa only [← he] using hmain
  have hmass := F.one_le_sum_wireDistance 0
  rw [Fin.sum_univ_five, F.wireDistance_self] at hmass
  have h1 := htri 0 1; have h2 := htri 0 2; have h3 := htri 0 3; have h4 := htri 0 4
  linarith

private lemma evenCycles_bij : ∀ i : Fin 6, Function.Bijective (evenCycles i) := by
  intro i
  exact (Finite.injective_iff_bijective).1 (by revert i; decide)

private lemma oddCycles_bij : ∀ j : Fin 6, Function.Bijective (oddCycles j) := by
  intro j
  exact (Finite.injective_iff_bijective).1 (by revert j; decide)

private lemma log_sumSix_bounds (F : SpectralPoint k (Fin 5)) (q : ℕ) (hq : 2 ≤ q)
    (cs : Fin 6 → (Fin 5 → Fin 5)) :
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (cs i))
    M * Real.log q ≤ Real.log (F.value (sumSix (fun i => cycleTensor k q (cs i)))) ∧
    Real.log (F.value (sumSix (fun i => cycleTensor k q (cs i)))) ≤ M * Real.log q + Real.log 6 := by
  intro M
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  have heval : (F.value (sumSix (fun i => cycleTensor k q (cs i))) : ℝ) =
      ∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i)) := by
    rw [sumSix_eval]
    exact Finset.sum_congr rfl (fun i _ => cycleTensor_eval F q hq (cs i))
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (cs i))
  have hpos_term : ∀ i : Fin 6, 0 < (q : ℝ) ^ (cycleCost F (cs i)) := fun i => Real.rpow_pos_of_pos hq0 _
  have hge : (q : ℝ) ^ M ≤ ∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i)) := by
    rw [show M = cycleCost F (cs i0) from hi0]
    exact Finset.single_le_sum (fun i _ => le_of_lt (hpos_term i)) (Finset.mem_univ i0)
  have hle : ∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i)) ≤ 6 * (q : ℝ) ^ M := by
    calc ∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i))
        ≤ ∑ _i : Fin 6, (q : ℝ) ^ M :=
          Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow_of_exponent_le (le_of_lt hqr)
            (Finset.le_sup' (fun j : Fin 6 => cycleCost F (cs j)) (Finset.mem_univ i)))
      _ = 6 * (q : ℝ) ^ M := by simp
  have hsum_pos : 0 < ∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hq0 M) hge
  rw [heval]
  constructor
  · calc M * Real.log q = Real.log ((q : ℝ) ^ M) := (Real.log_rpow hq0 M).symm
      _ ≤ Real.log (∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i))) :=
        Real.log_le_log (Real.rpow_pos_of_pos hq0 M) hge
  · calc Real.log (∑ i : Fin 6, (q : ℝ) ^ (cycleCost F (cs i)))
        ≤ Real.log (6 * (q : ℝ) ^ M) := Real.log_le_log hsum_pos hle
      _ = Real.log 6 + Real.log ((q : ℝ) ^ M) := Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hq0 M))
      _ = M * Real.log q + Real.log 6 := by rw [Real.log_rpow hq0 M]; ring

/-- **Paper 4 Operational Lower Bound (100% UNCONDITIONAL, Forward Direction):** -/
theorem pentagram_operational_lower (q : ℕ) (hq : 2 ≤ q) :
    ((2 + Real.sqrt 5) / 5) - 2 * Real.log 6 / Real.log q ≤
      rate (evenTensor k q) (oddTensor k q) := by
  apply ExactRate.lower (evenTensor_suppliesTwo q hq) (oddTensor_suppliesTwo q hq)
  intro F
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log q := Real.log_pos hqr
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  let ME := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (evenCycles i))
  let MO := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => cycleCost F (oddCycles j))
  have hE : ME * Real.log q ≤ Real.log (F.value (evenTensor k q)) :=
    (log_sumSix_bounds F q hq evenCycles).1
  have hO : Real.log (F.value (oddTensor k q)) ≤ MO * Real.log q + Real.log 6 :=
    (log_sumSix_bounds F q hq oddCycles).2
  have hden_lb : MO * Real.log q ≤ Real.log (F.value (oddTensor k q)) :=
    (log_sumSix_bounds F q hq oddCycles).1
  have hO_floor : (1 / 2 : ℝ) ≤ MO :=
    le_trans (pentagram_cycle_floor F (oddCycles 0) (oddCycles_bij 0))
      (Finset.le_sup' (fun j : Fin 6 => cycleCost F (oddCycles j)) (Finset.mem_univ 0))
  have hgold : ((2 + Real.sqrt 5) / 5) * MO ≤ ME := by
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin 6 => cycleCost F (oddCycles j))
    rw [show MO = cycleCost F (oddCycles j0) from hj0]
    exact pentagram_oai_golden_floor F ME (fun i => Finset.le_sup' (fun t : Fin 6 => cycleCost F (evenCycles t)) (Finset.mem_univ i)) j0
  have hden_pos : 0 < Real.log (F.value (oddTensor k q)) :=
    Real.log_pos (ExactRate.value_gt_one (oddTensor_suppliesTwo q hq) F)
  have hr_le_one : (2 + Real.sqrt 5) / 5 ≤ 1 := by
    have hlt : Real.sqrt 5 < 3 := by
      have : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hr_nonneg : 0 ≤ (2 + Real.sqrt 5) / 5 := by
    have := Real.sqrt_nonneg 5; linarith
  unfold priceRatio
  rw [le_div_iff₀ hden_pos]
  have h1 : ((2 + Real.sqrt 5) / 5) * Real.log (F.value (oddTensor k q)) ≤
      Real.log (F.value (evenTensor k q)) + Real.log 6 := by
    have ha : ((2 + Real.sqrt 5) / 5) * Real.log (F.value (oddTensor k q)) ≤
        ((2 + Real.sqrt 5) / 5) * (MO * Real.log q + Real.log 6) :=
      mul_le_mul_of_nonneg_left hO hr_nonneg
    have hb : ((2 + Real.sqrt 5) / 5) * (MO * Real.log q) ≤ ME * Real.log q := by
      have := mul_le_mul_of_nonneg_right hgold (le_of_lt hlogq); linarith
    have hc : ((2 + Real.sqrt 5) / 5) * Real.log 6 ≤ Real.log 6 := by nlinarith
    linarith
  have h2 : Real.log 6 ≤ (2 * Real.log 6 / Real.log q) * Real.log (F.value (oddTensor k q)) := by
    have ha : (2 * Real.log 6 / Real.log q) * (MO * Real.log q) ≤
        (2 * Real.log 6 / Real.log q) * Real.log (F.value (oddTensor k q)) :=
      mul_le_mul_of_nonneg_left hden_lb (by positivity)
    have hb : (2 * Real.log 6 / Real.log q) * (MO * Real.log q) = 2 * MO * Real.log 6 := by
      field_simp
    nlinarith
  linarith

/-- **Paper 4 Operational Lower Bound (100% UNCONDITIONAL, Reverse Direction):** -/
theorem pentagram_operational_lower_rev (q : ℕ) (hq : 2 ≤ q) :
    ((2 + Real.sqrt 5) / 5) - 2 * Real.log 6 / Real.log q ≤
      rate (oddTensor k q) (evenTensor k q) := by
  apply ExactRate.lower (oddTensor_suppliesTwo q hq) (evenTensor_suppliesTwo q hq)
  intro F
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log q := Real.log_pos hqr
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  let ME := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (evenCycles i))
  let MO := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => cycleCost F (oddCycles j))
  have hO : MO * Real.log q ≤ Real.log (F.value (oddTensor k q)) :=
    (log_sumSix_bounds F q hq oddCycles).1
  have hE : Real.log (F.value (evenTensor k q)) ≤ ME * Real.log q + Real.log 6 :=
    (log_sumSix_bounds F q hq evenCycles).2
  have hden_lb : ME * Real.log q ≤ Real.log (F.value (evenTensor k q)) :=
    (log_sumSix_bounds F q hq evenCycles).1
  have hE_floor : (1 / 2 : ℝ) ≤ ME :=
    le_trans (pentagram_cycle_floor F (evenCycles 0) (evenCycles_bij 0))
      (Finset.le_sup' (fun i : Fin 6 => cycleCost F (evenCycles i)) (Finset.mem_univ 0))
  have hgold : ((2 + Real.sqrt 5) / 5) * ME ≤ MO := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (evenCycles i))
    rw [show ME = cycleCost F (evenCycles i0) from hi0]
    exact pentagram_oai_golden_floor_rev F MO (fun j => Finset.le_sup' (fun t : Fin 6 => cycleCost F (oddCycles t)) (Finset.mem_univ j)) i0
  have hden_pos : 0 < Real.log (F.value (evenTensor k q)) :=
    Real.log_pos (ExactRate.value_gt_one (evenTensor_suppliesTwo q hq) F)
  have hr_le_one : (2 + Real.sqrt 5) / 5 ≤ 1 := by
    have hlt : Real.sqrt 5 < 3 := by
      have : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hr_nonneg : 0 ≤ (2 + Real.sqrt 5) / 5 := by
    have := Real.sqrt_nonneg 5; linarith
  unfold priceRatio
  rw [le_div_iff₀ hden_pos]
  have h1 : ((2 + Real.sqrt 5) / 5) * Real.log (F.value (evenTensor k q)) ≤
      Real.log (F.value (oddTensor k q)) + Real.log 6 := by
    have ha : ((2 + Real.sqrt 5) / 5) * Real.log (F.value (evenTensor k q)) ≤
        ((2 + Real.sqrt 5) / 5) * (ME * Real.log q + Real.log 6) :=
      mul_le_mul_of_nonneg_left hE hr_nonneg
    have hb : ((2 + Real.sqrt 5) / 5) * (ME * Real.log q) ≤ MO * Real.log q := by
      have := mul_le_mul_of_nonneg_right hgold (le_of_lt hlogq); linarith
    have hc : ((2 + Real.sqrt 5) / 5) * Real.log 6 ≤ Real.log 6 := by nlinarith
    linarith
  have h2 : Real.log 6 ≤ (2 * Real.log 6 / Real.log q) * Real.log (F.value (evenTensor k q)) := by
    have ha : (2 * Real.log 6 / Real.log q) * (ME * Real.log q) ≤
        (2 * Real.log 6 / Real.log q) * Real.log (F.value (evenTensor k q)) :=
      mul_le_mul_of_nonneg_left hden_lb (by positivity)
    have hb : (2 * Real.log 6 / Real.log q) * (ME * Real.log q) = 2 * ME * Real.log 6 := by
      field_simp
    nlinarith
  linarith

private lemma placement5 (P : SpectralPlacementPrices k (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 5 → EuclideanSpace ℝ (Fin 2)) (hne : ∃ i j, p i ≠ p j) :
    ∃ (F : SpectralPoint k (Fin 5)) (s : ℝ), 0 < s ∧ ∀ i j, dist (p i) (p j) = s * F.wireDistance i j := by
  let J := Set.range p
  let q : Fin 5 → J := Set.rangeFactorization p
  let v : J ↪ EuclideanSpace ℝ (Fin 2) := Function.Embedding.subtype _
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨i, j, hij⟩ := hne
  let : Nontrivial J := ⟨q i, q j, fun h => hij (congrArg v h)⟩
  have hs : Function.Surjective q := Set.rangeFactorization_surjective
  obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
  let ψ : Point k (Fin 5) := groupSpectralPoint q hs φ
  refine ⟨convertPoint ψ, _, hpos, fun a b => ?_⟩
  have hn : (Raw.diagonal (Fin 2) k (Fin 2)).coeff ≠ 0 := by
    intro hz
    have hh := congrFun hz (fun _ => (0 : Fin 2))
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at hh
    simp at hh
    exact one_ne_zero hh
  have hd := hφ q _ (((Raw.diagonal (Fin 2) k (Fin 2)).group_ne_zero_iff ![a, b]).mpr hn)
  rw [← P.group, P.wire, ← groupClass_ofRaw, ← wire_class] at hd
  exact hd

private lemma pentPt_pair_dist (a b : Fin 5) :
    dist (pentPt a) (pentPt b) =
      if a = b then 0 else if b = a + 1 ∨ a = b + 1 then 2 else 2 * phi := by
  have s0 : dist (pentPt 0) (pentPt 1) = 2 := by simpa using pentPt_side 0
  have s1 : dist (pentPt 1) (pentPt 2) = 2 := by simpa using pentPt_side 1
  have s2 : dist (pentPt 2) (pentPt 3) = 2 := by simpa using pentPt_side 2
  have s3 : dist (pentPt 3) (pentPt 4) = 2 := by simpa using pentPt_side 3
  have s4 : dist (pentPt 4) (pentPt 0) = 2 := by simpa using pentPt_side 4
  have d0 : dist (pentPt 0) (pentPt 2) = 2 * phi := by simpa using pentPt_diag 0
  have d1 : dist (pentPt 1) (pentPt 3) = 2 * phi := by simpa using pentPt_diag 1
  have d2 : dist (pentPt 2) (pentPt 4) = 2 * phi := by simpa using pentPt_diag 2
  have d3 : dist (pentPt 3) (pentPt 0) = 2 * phi := by simpa using pentPt_diag 3
  have d4 : dist (pentPt 4) (pentPt 1) = 2 * phi := by simpa using pentPt_diag 4
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    first | (rw [ite_eq_left rfl]; exact dist_self _)
          | (rw [ite_eq_right (by decide), ite_eq_left (by decide)]; first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4 | (rw [dist_comm]; first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4))
          | (rw [ite_eq_right (by decide), ite_eq_right (by decide)]; first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | (rw [dist_comm]; first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4))

/-- **Paper 4 Operational Upper Bound (via Regular Pentagon + `HasSpectralFlat k 2`):** -/
theorem pentagram_operational_upper (hp : OAI.Hierarchy.HasSpectralFlat k 2) (q : ℕ) (hq : 2 ≤ q) :
    rate (evenTensor k q) (oddTensor k q) ≤
      ((2 + Real.sqrt 5) / 5) + 2 * Real.log 6 / Real.log q := by
  obtain ⟨P⟩ := hp
  have hne : ∃ i j : Fin 5, pentPt i ≠ pentPt j := by
    refine ⟨0, 1, ?_⟩
    intro heq
    have h := pentPt_side 0
    rw [show (0 : Fin 5) + 1 = 1 by decide, heq, dist_self] at h
    norm_num at h
  obtain ⟨F, s, hs, hF⟩ := placement5 P pentPt hne
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log q := Real.log_pos hqr
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hcost_eq : ∀ v : Fin 5 → Fin 5,
      s * cycleCost F v = ∑ t : Fin 5, dist (pentPt (v t)) (pentPt (v (t + 1))) := by
    intro v
    unfold cycleCost
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => (hF (v t) (v (t + 1))).symm)
  have hf : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
            (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  rcases hf with ⟨f0, f1, f2, f3, f4⟩
  have hodd4 : s * cycleCost F (oddCycles 4) = 10 * phi := by
    rw [hcost_eq, Fin.sum_univ_five]
    unfold oddCycles
    simp only [f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
               pentPt_pair_dist]
    norm_num; ring
  have heven_le : ∀ i : Fin 6, s * cycleCost F (evenCycles i) ≤ 6 * phi + 4 := by
    intro i
    have hphi_ge1 : (1 : ℝ) ≤ phi := by
      unfold phi s5
      have hgt : (2 : ℝ) < Real.sqrt 5 := by
        have : (2 : ℝ) = Real.sqrt 4 := by norm_num
        rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [hcost_eq, Fin.sum_univ_five]
    fin_cases i <;>
    · unfold evenCycles
      simp only [f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                 pentPt_pair_dist]
      norm_num; linarith
  have hME_le : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (evenCycles i)) ≤
      ((2 + Real.sqrt 5) / 5) * cycleCost F (oddCycles 4) := by
    apply Finset.sup'_le
    intro i _
    have h1 := heven_le i
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hrel : 6 * phi + 4 = ((2 + Real.sqrt 5) / 5) * (10 * phi) := by
      unfold phi s5; nlinarith
    rw [hrel, ← hodd4] at h1
    nlinarith
  have hMO_ge : cycleCost F (oddCycles 4) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => cycleCost F (oddCycles j)) :=
    Finset.le_sup' (fun j : Fin 6 => cycleCost F (oddCycles j)) (Finset.mem_univ 4)
  have hMO_floor : (1 / 2 : ℝ) ≤ cycleCost F (oddCycles 4) :=
    pentagram_cycle_floor F (oddCycles 4) (oddCycles_bij 4)
  have hup := ExactRate.upper (evenTensor k q) (oddTensor_suppliesTwo q hq) F
  have hrate_le : rate (evenTensor k q) (oddTensor k q) ≤ priceRatio (evenTensor k q) (oddTensor k q) F :=
    csSup_le ⟨0, ExactRate.zero_mem (evenTensor_suppliesTwo q hq) _⟩ hup
  have hE_ub : Real.log (F.value (evenTensor k q)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (evenCycles i)) * Real.log q + Real.log 6 :=
    (log_sumSix_bounds F q hq evenCycles).2
  have hO_lb : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => cycleCost F (oddCycles j)) * Real.log q ≤
      Real.log (F.value (oddTensor k q)) :=
    (log_sumSix_bounds F q hq oddCycles).1
  have hden_pos : 0 < Real.log (F.value (oddTensor k q)) :=
    Real.log_pos (ExactRate.value_gt_one (oddTensor_suppliesTwo q hq) F)
  have hpr_le : priceRatio (evenTensor k q) (oddTensor k q) F ≤
      ((2 + Real.sqrt 5) / 5) + 2 * Real.log 6 / Real.log q := by
    unfold priceRatio
    rw [div_le_iff₀ hden_pos]
    set ME := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => cycleCost F (evenCycles i))
    set MO := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => cycleCost F (oddCycles j))
    have hMO_ge_half : (1 / 2 : ℝ) ≤ MO := le_trans hMO_floor hMO_ge
    have hr_nn : 0 ≤ (2 + Real.sqrt 5) / 5 := by have := Real.sqrt_nonneg 5; linarith
    have hME_MO : ME ≤ ((2 + Real.sqrt 5) / 5) * MO :=
      le_trans hME_le (mul_le_mul_of_nonneg_left hMO_ge hr_nn)
    have h1 : ME * Real.log q ≤ ((2 + Real.sqrt 5) / 5) * (MO * Real.log q) := by
      have := mul_le_mul_of_nonneg_right hME_MO (le_of_lt hlogq); linarith
    have h2 : ((2 + Real.sqrt 5) / 5) * (MO * Real.log q) ≤
        ((2 + Real.sqrt 5) / 5) * Real.log (F.value (oddTensor k q)) :=
      mul_le_mul_of_nonneg_left hO_lb hr_nn
    have h3 : Real.log 6 ≤ (2 * Real.log 6 / Real.log q) * Real.log (F.value (oddTensor k q)) := by
      have ha : (2 * Real.log 6 / Real.log q) * (MO * Real.log q) ≤
          (2 * Real.log 6 / Real.log q) * Real.log (F.value (oddTensor k q)) :=
        mul_le_mul_of_nonneg_left hO_lb (by positivity)
      have hb : (2 * Real.log 6 / Real.log q) * (MO * Real.log q) = 2 * MO * Real.log 6 := by
        field_simp
      nlinarith
    linarith
  exact le_trans hrate_le hpr_le

/-- **Paper 4 Main Operational Limit Theorem (`lim_{q→∞} R_k(S_q → T_q) = (2 + √5) / 5`):** -/
theorem pentagram_exact_limit (hp : OAI.Hierarchy.HasSpectralFlat k 2) :
    Tendsto (fun q : ℕ => rate (evenTensor k q) (oddTensor k q)) atTop (𝓝 ((2 + Real.sqrt 5) / 5)) := by
  have hlog : Tendsto (fun q : ℕ => 2 * Real.log 6 / Real.log q) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun q : ℕ => (2 * Real.log 6) * (Real.log (q : ℝ))⁻¹) atTop (𝓝 0) := by
      have hm := (tendsto_const_nhds (x := 2 * Real.log 6)).mul (tendsto_inv_atTop_zero.comp h1)
      rw [mul_zero] at hm
      exact hm
    exact h2.congr (fun q => (div_eq_mul_inv _ _).symm)
  have hlo : Tendsto (fun q : ℕ => ((2 + Real.sqrt 5) / 5) - 2 * Real.log 6 / Real.log q) atTop (𝓝 ((2 + Real.sqrt 5) / 5)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlog
  have hhi : Tendsto (fun q : ℕ => ((2 + Real.sqrt 5) / 5) + 2 * Real.log 6 / Real.log q) atTop (𝓝 ((2 + Real.sqrt 5) / 5)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with q hq
    exact pentagram_operational_lower q hq
  · filter_upwards [eventually_ge_atTop 2] with q hq
    exact pentagram_operational_upper hp q hq

#print axioms pentagram_cycle_floor
#print axioms pentagram_operational_lower
#print axioms pentagram_operational_lower_rev
#print axioms pentagram_operational_upper
#print axioms pentagram_exact_limit

end PentagramOperational

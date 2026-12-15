import OAI.Computability.VPVNP.TensorSpectralComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Ordinary (no ancillary diagonal) exact restriction rates, equations (2.1) and (5.1).
The strict comparison theorem gives the same K for every power. K extra supply
copies suffice, even though a logarithmic overhead in K is also possible. -/

noncomputable section
namespace ExactRate

open OAI.Computability.VPVNP WireTensor RestrictionClass
universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nontrivial J]
variable {S T : Tensor.{u,v,0} k J}

def ratios (S T : Tensor.{u,v,0} k J) : Set ℝ :=
  {z | ∃ n m : ℕ, 0 < n ∧ Restricts (tensorPowerFin n S) (tensorPowerFin m T) ∧
                  z = (m : ℝ) / n}

def rate (S T : Tensor.{u,v,0} k J) : ℝ := sSup (ratios S T)

def priceRatio (S T : Tensor.{u,v,0} k J) (F : SpectralPoint k J) : ℝ :=
  Real.log (F.value S) / Real.log (F.value T)

def suppliesTwo (S : Tensor.{u,v,0} k J) : Prop :=
  Restricts S (diagonal (Fin 2))

theorem value_gt_one (h : suppliesTwo S) (F : SpectralPoint k J) :
    1 < (F.value S : ℝ) := by
  have H := ofSpectralPoint_monotone F (show (2 : RestrictionClass k J) ≤ ofTensor S from
    (ofTensor_le_iff (diagonal (Fin 2)) S).mpr h)
  rw [map_ofNat, ofSpectralPoint_ofTensor] at H
  exact lt_of_lt_of_le (by norm_num) H

/-- K ancilla labels are available from K copies. -/
theorem supply_labels (hS : suppliesTwo S) (K : ℕ) :
    (K : RestrictionClass k J) ≤ ofTensor S ^ K := by
  have h2 : (2 : RestrictionClass k J) ≤ ofTensor S :=
    (ofTensor_le_iff (diagonal (Fin 2)) S).mpr hS
  have aux (n : ℕ) : (n : RestrictionClass k J) ≤ ofTensor S ^ n ∧
      1 ≤ ofTensor S ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, Nat.cast_zero]
      exact ⟨orderBounds.zero_le _, le_rfl⟩
    | succ n ih =>
      have hd := orderBounds.mul_mono (ofTensor S ^ n) h2
      rw [mul_two, ← pow_succ] at hd
      rw [Nat.cast_succ]
      exact ⟨(orderBounds.add_mono ih.1 ih.2).trans hd,
        ih.2.trans ((show _ ≤ _ from by
          simpa using orderBounds.add_mono (le_refl (ofTensor S ^ n))
            (orderBounds.zero_le (ofTensor S ^ n))).trans hd)⟩
  exact (aux K).1

/-- Each rational strictly below all spectral ratios has constant input overhead. -/
theorem blocks (hS : suppliesTwo S) (hT : suppliesTwo T) {p r : ℕ}
    (h : ∀ F : SpectralPoint k J, (p : ℝ) < priceRatio S T F * r) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
      Restricts (tensorPowerFin (r*m + K) S) (tensorPowerFin (p*m) T) := by
  have strict (F : SpectralPoint k J) :
      F.value (tensorPowerFin p T) < F.value (tensorPowerFin r S) := by
    have hs := value_gt_one hS F
    have ht := value_gt_one hT F
    have hh := h F
    rw [priceRatio, div_mul_eq_mul_div, lt_div_iff₀ (Real.log_pos ht)] at hh
    apply NNReal.coe_lt_coe.mp
    rw [← ofSpectralPoint_ofTensor, ← ofSpectralPoint_ofTensor F (tensorPowerFin r S),
        ofTensor_tensorPowerFin, ofTensor_tensorPowerFin, map_pow, map_pow,
        ofSpectralPoint_ofTensor, ofSpectralPoint_ofTensor]
    rw [← Real.log_lt_log_iff (pow_pos (by linarith) _) (pow_pos (by linarith) _),
        Real.log_pow, Real.log_pow]
    linarith
  let F₀ := flatteningPoint (k := k) (Classical.arbitrary J)
  have hn : (tensorPowerFin r S).coeff ≠ 0 := by
    intro hz
    have hlt := strict F₀
    rw [F₀.value_zero _ hz] at hlt
    exact (not_lt_of_ge (bot_le)) hlt
  obtain ⟨K, hK, hpow⟩ := tensor_strict_spectral_comparison hn strict
  refine ⟨K, hK, fun m => (ofTensor_le_iff _ _).mp ?_⟩
  have hh := (ofTensor_le_iff _ _).mpr (hpow m)
  simp only [ofTensor_tensorProduct, ofTensor_diagonal_fin, ofTensor_tensorPowerFin,
    ← pow_mul] at hh
  rw [ofTensor_tensorPowerFin, ofTensor_tensorPowerFin, pow_add]
  rw [mul_comm (K : RestrictionClass k J)] at hh
  exact hh.trans (orderBounds.mul_mono _ (supply_labels hS K))

theorem upper (S : Tensor.{u,v,0} k J) (hT : suppliesTwo T) (F : SpectralPoint k J) :
    priceRatio S T F ∈ upperBounds (ratios S T) := by
  rintro _ ⟨n,m,hn,hr,rfl⟩
  have hx := ofSpectralPoint_monotone F ((ofTensor_le_iff _ _).mpr hr)
  rw [ofTensor_tensorPowerFin, ofTensor_tensorPowerFin, map_pow, map_pow,
    ofSpectralPoint_ofTensor, ofSpectralPoint_ofTensor] at hx
  have ht := value_gt_one hT F
  have hy := Real.log_le_log (pow_pos (lt_trans zero_lt_one ht) _) hx
  rw [Real.log_pow, Real.log_pow] at hy
  rw [priceRatio, div_le_div_iff₀ (by exact_mod_cast hn) (Real.log_pos ht)]
  linarith

theorem zero_mem (hS : suppliesTwo S) (T : Tensor.{u,v,0} k J) : 0 ∈ ratios S T := by
  refine ⟨1,0,by decide,(ofTensor_le_iff _ _).mp ?_, by norm_num⟩
  rw [ofTensor_tensorPowerFin, ofTensor_tensorPowerFin, pow_zero, pow_one]
  simpa using supply_labels hS 1

/-- The difficult direction in the supremum formulation.
Take p = floor(R*r)+1 and choose r so the putative gap exceeds 1/r. -/
theorem lower (hS : suppliesTwo S) (hT : suppliesTwo T) {L : ℝ}
    (h : ∀ F : SpectralPoint k J, L ≤ priceRatio S T F) : L ≤ rate S T := by
  have bdd : BddAbove (ratios S T) :=
    ⟨_, upper S hT (flatteningPoint (Classical.arbitrary J))⟩
  have hn : 0 ≤ rate S T := le_csSup bdd (zero_mem hS T)
  by_contra! hgap
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (L - rate S T))
  have hr' := (div_lt_iff₀ (sub_pos.mpr hgap)).mp hr
  let p := ⌊rate S T * (r : ℝ)⌋₊ + 1
  have hp : rate S T * (r : ℝ) < p := by
    simpa only [p, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (rate S T * r)
  have hp' : (p : ℝ) < L * r := by
    dsimp only [p]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (mul_nonneg hn (Nat.cast_nonneg (α := ℝ) r))]
  obtain ⟨K,hK,hpow⟩ := blocks (p := p) (r := r) hS hT
    (fun F => hp'.trans_le (mul_le_mul_of_nonneg_right (h F) (Nat.cast_nonneg r)))
  obtain ⟨m, hm⟩ := exists_nat_gt (rate S T * K / ((p : ℝ) - rate S T * r))
  have hm' := (div_lt_iff₀ (sub_pos.mpr hp)).mp hm
  have hden : 0 < r*m + K := by omega
  have hh : ((p*m : ℕ) : ℝ) / ((r*m+K : ℕ) : ℝ) ≤ rate S T :=
    le_csSup bdd (show _ ∈ ratios S T from ⟨_,_,hden,hpow m,rfl⟩)
  rw [div_le_iff₀ (by exact_mod_cast hden)] at hh
  push_cast at hh
  linarith

/-- Proposition 5.2, including attainment, for any finite nontrivial party set. -/
theorem prop_5_2 (hS : suppliesTwo S) (hT : suppliesTwo T) :
    IsLeast (Set.range (priceRatio S T)) (rate S T) := by
  let C := Spectral.spectrumValues (RestrictionClass k J)
  let f (g : RestrictionClass k J → ℝ) := Real.log (g (ofTensor S)) / Real.log (g (ofTensor T))
  have hc : IsCompact C := Spectral.spectrumValues_isCompact orderBounds
  have hmem (F : SpectralPoint k J) : ⇑(ofSpectralPoint F) ∈ C :=
    ⟨_, ofSpectralPoint_monotone F, rfl⟩
  have hne : C.Nonempty := ⟨_, hmem (flatteningPoint (Classical.arbitrary J))⟩
  have pos (X : Tensor.{u,v,0} k J) (hx : suppliesTwo X) : ∀ g ∈ C, 1 < g (ofTensor X) := by
    rintro _ ⟨g,hg,rfl⟩
    exact value_gt_one hx (toSpectralPoint g hg)
  have hlog (X : Tensor.{u,v,0} k J) (hx : suppliesTwo X) :
      ContinuousOn (fun g => Real.log (g (ofTensor X))) C :=
    (continuous_apply _).continuousOn.log (fun g hg => (zero_lt_one.trans (pos X hx g hg)).ne')
  have hf : ContinuousOn f C := (hlog S hS).div (hlog T hT)
    (fun g hg => (Real.log_pos (pos T hT g hg)).ne')
  obtain ⟨_,⟨g,hg,rfl⟩,hmin⟩ := hc.exists_isMinOn hne hf
  have hle (F : SpectralPoint k J) : rate S T ≤ priceRatio S T F :=
    csSup_le ⟨_,zero_mem hS T⟩ (upper S hT F)
  refine ⟨⟨toSpectralPoint g hg, le_antisymm (lower hS hT ?_) (hle _)⟩, ?_⟩
  · exact fun F => hmin (hmem F)
  · rintro _ ⟨F, rfl⟩
    exact hle F

end ExactRate

#print axioms ExactRate.value_gt_one
#print axioms ExactRate.supply_labels
#print axioms ExactRate.blocks
#print axioms ExactRate.upper
#print axioms ExactRate.zero_mem
#print axioms ExactRate.lower
#print axioms ExactRate.prop_5_2

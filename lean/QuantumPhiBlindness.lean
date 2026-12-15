/-
  QuantumPhiBlindness.lean — Unconditional Lean 4.34.1 Foundations for Track B:
  5-Point Pairwise-Distance Tree-Likeness Defect (`pentagramSynergy` / `pentagramTreeDefect`),
  Merger Blindness of 5-Party Strassen Spectral Points on `S_C5` vs `T_C5`, and
  Complex-Hilbert-Space Transversal-Cut Interference Obstruction (`N = 2^1024`).

  Scope note (incorporating Fable 5.2 red-team #2446):
  - `pentagramSynergy` (= `pentagramTreeDefect`) is a 5-point pairwise-distance tree-likeness
    and CAT(0) curvature statistic, NOT a higher-order interaction / XOR-synergy measure.
  - `merger_blind_pentagram_spectral_value` is a theorem on Strassen spectral points of
    `S_C5 k q` and `T_C5 k q` under two-party mergers, NOT a theorem about IIT's
    transition-probability `Phi`.
  - Zero biological or quantum-brain claims.

  Zero `sorry`, zero warnings (`-DwarningAsError=true`), exclusively
  `[propext, Classical.choice, Quot.sound]`.
-/

import PentagramSOS
import PentagramOAIBridge
import PentagramOperationalRate
import PentagramTreeBlindness
import HarmonicPremises

noncomputable section

namespace TrackBConsciousness

open Real PentagramC5 PentagramOAI PentagramOperationalRate PentagramTreeBlindness
open OAI.Computability.VPVNP.WireTensor

/-! ## Section 1: Computable 5-Node Pentagram Non-Tree Synergy Index -/

/-- Raw Pentagram parity asymmetry `|evenMaxD d - oddMaxD d|` on any 5-node
empirical distance or dissimilarity matrix `d : Fin 5 → Fin 5 → ℝ`. -/
def pentagramAsym (d : Fin 5 → Fin 5 → ℝ) : ℝ :=
  |evenMaxD d - oddMaxD d|

/-- Scale-invariant Pentagram Synergy Index in `[0, 1]`:
`1 - min(evenMaxD d, oddMaxD d) / max(evenMaxD d, oddMaxD d)`.
Computable in O(1) operations on any 5-region empirical neural/connectome/quantum
information-distance matrix. -/
def pentagramSynergy (d : Fin 5 → Fin 5 → ℝ) : ℝ :=
  1 - min (evenMaxD d) (oddMaxD d) / max (evenMaxD d) (oddMaxD d)

/-- Exact CAT(0) golden-ratio synergy ceiling:
`1 - (2 + √5)/5 = (3 - √5)/5 ≈ 0.1527864045`. -/
def goldSynergyCap : ℝ := (3 - √5) / 5

lemma goldSynergyCap_eq : goldSynergyCap = 1 - rGold := by
  unfold goldSynergyCap rGold s5; ring

lemma goldSynergyCap_pos : 0 < goldSynergyCap := by
  unfold goldSynergyCap
  have h5 : √5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **Theorem B1 (Zero False Positives on ALL Buneman 4-Point Tree Models):**
On every 5-point Buneman 4-point tree metric (hence every weighted hierarchical tree
with arbitrary Steiner/latent nodes and arbitrary vertex labelings), both `pentagramAsym`
and `pentagramSynergy` vanish identically. -/
theorem tree_zero_pentagram_synergy (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ i j, d i j = d j i)
    (h4 : IsBuneman d)
    (hpos : 0 < max (evenMaxD d) (oddMaxD d)) :
    pentagramAsym d = 0 ∧ pentagramSynergy d = 0 := by
  have heq : evenMaxD d = oddMaxD d := pentagram_buneman_tree_blind d hsym h4
  refine ⟨?_, ?_⟩
  · unfold pentagramAsym; rw [heq, sub_self, abs_zero]
  · unfold pentagramSynergy
    rw [heq, min_self, max_self]
    have hne : oddMaxD d ≠ 0 := by
      rw [heq, max_self] at hpos; exact hpos.ne'
    rw [div_self hne, sub_self]

/-- **Theorem B2 (Zero False Positives on ALL Ultrametrics / Hierarchical Clusterings):** -/
theorem ultrametric_zero_pentagram_synergy (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ i j, d i j = d j i)
    (hult : ∀ a b c : Fin 5, d a c ≤ max (d a b) (d b c))
    (hpos : 0 < max (evenMaxD d) (oddMaxD d)) :
    pentagramAsym d = 0 ∧ pentagramSynergy d = 0 := by
  have heq : evenMaxD d = oddMaxD d := pentagram_ultrametric_blind d hsym hult
  refine ⟨?_, ?_⟩
  · unfold pentagramAsym; rw [heq, sub_self, abs_zero]
  · unfold pentagramSynergy
    rw [heq, min_self, max_self]
    have hne : oddMaxD d ≠ 0 := by
      rw [heq, max_self] at hpos; exact hpos.ne'
    rw [div_self hne, sub_self]

/-- **Theorem B3 (Zero False Positives on ALL 1D Linear Hierarchies):** -/
theorem line_zero_pentagram_synergy (x : Fin 5 → ℝ)
    (hpos : 0 < max (evenMaxD (fun i j => |x i - x j|)) (oddMaxD (fun i j => |x i - x j|))) :
    pentagramAsym (fun i j => |x i - x j|) = 0 ∧
      pentagramSynergy (fun i j => |x i - x j|) = 0 := by
  have heq := pentagram_line_metric_blind x
  refine ⟨?_, ?_⟩
  · unfold pentagramAsym; rw [heq, sub_self, abs_zero]
  · unfold pentagramSynergy
    rw [heq, min_self, max_self]
    have hne : oddMaxD (fun i j => |x i - x j|) ≠ 0 := by
      rw [heq, max_self] at hpos; exact hpos.ne'
    rw [div_self hne, sub_self]

/-- **Theorem B4 (Sharp CAT(0) Synergy Ceiling on EVERY 5-Party Spectral Point):**
For EVERY field `k` and EVERY 5-party Strassen spectral point `F : SpectralPoint k (Fin 5)`
with positive peak cycle length (which holds for every spectral point via `five_div_four_le_peaks`),
the Pentagram Synergy Index satisfies `0 ≤ pentagramSynergy F.wireDistance ≤ (3 - √5)/5`.
Equivalently, any empirical 5-node distance matrix exceeding `(3 - √5)/5 ≈ 0.1527864` is
mathematically certified to lie strictly outside the CAT(0) / spectral wire cone. -/
theorem cat0_spectral_synergy_le_goldCap {k : Type*} [Field k]
    (F : SpectralPoint k (Fin 5))
    (hpos : 0 < max (evenMaxD F.wireDistance) (oddMaxD F.wireDistance)) :
    0 ≤ pentagramSynergy F.wireDistance ∧
      pentagramSynergy F.wireDistance ≤ goldSynergyCap := by
  have hlen_eq : ∀ v : Fin 5 → Fin 5, len5 F.wireDistance v =
      ∑ t : Fin 5, F.wireDistance (v t) (v (t + 1)) := fun _ => rfl
  have heven_le : ∀ i : Fin 6, len5 F.wireDistance (evenCycles i) ≤ evenMaxD F.wireDistance :=
    fun i => Finset.le_sup' (f := fun j => len5 F.wireDistance (evenCycles j)) (Finset.mem_univ i)
  have hodd_le : ∀ i : Fin 6, len5 F.wireDistance (oddCycles i) ≤ oddMaxD F.wireDistance :=
    fun i => Finset.le_sup' (f := fun j => len5 F.wireDistance (oddCycles j)) (Finset.mem_univ i)
  have hrpos : 0 < rGold := by
    unfold rGold s5; have : 0 < √5 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hfwd : rGold * oddMaxD F.wireDistance ≤ evenMaxD F.wireDistance := by
    have h1 : ∀ j : Fin 6, rGold * len5 F.wireDistance (oddCycles j) ≤ evenMaxD F.wireDistance :=
      fun j => pentagram_oai_golden_floor F (evenMaxD F.wireDistance) heven_le j
    have hsup : oddMaxD F.wireDistance ≤ evenMaxD F.wireDistance / rGold := by
      apply Finset.sup'_le
      intro j _
      exact (le_div_iff₀' hrpos).mpr (h1 j)
    exact (le_div_iff₀' hrpos).mp hsup
  have hrev : rGold * evenMaxD F.wireDistance ≤ oddMaxD F.wireDistance := by
    have h1 : ∀ j : Fin 6, rGold * len5 F.wireDistance (evenCycles j) ≤ oddMaxD F.wireDistance :=
      fun j => pentagram_oai_golden_floor_rev F (oddMaxD F.wireDistance) hodd_le j
    have hsup : evenMaxD F.wireDistance ≤ oddMaxD F.wireDistance / rGold := by
      apply Finset.sup'_le
      intro j _
      exact (le_div_iff₀' hrpos).mpr (h1 j)
    exact (le_div_iff₀' hrpos).mp hsup
  have hmin_ge : rGold * max (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) ≤
      min (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) := by
    rcases le_total (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) with hle | hge
    · rw [max_eq_right hle, min_eq_left hle]; exact hfwd
    · rw [max_eq_left hge, min_eq_right hge]; exact hrev
  unfold pentagramSynergy
  constructor
  · have hle1 : min (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) /
        max (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) ≤ 1 :=
      (div_le_one hpos).mpr (min_le_max)
    linarith
  · rw [goldSynergyCap_eq]
    have hge : rGold ≤ min (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) /
        max (evenMaxD F.wireDistance) (oddMaxD F.wireDistance) :=
      (le_div_iff₀ hpos).mpr hmin_ge
    linarith

/-- **Theorem B5 (Exact Attainment on the Regular Pentagon Metric — Strictly Positive Detection):**
Define the regular unit-edge pentagon distance matrix `dReg : Fin 5 → Fin 5 → ℝ`
(`0` on diagonal, `1` on perimeter edges of `C_5`, `φ = (1 + √5)/2` on diagonals).
Then `pentagramSynergy dReg = goldSynergyCap = (3 - √5)/5 > 0`, proving our computable
index cleanly separates non-tree 2D cyclic architecture from every tree/ultrametric/1D model. -/
def dReg (i j : Fin 5) : ℝ :=
  if i = j then 0
  else if j = i + 1 ∨ i = j + 1 then 1
  else (1 + √5) / 2

theorem regular_pentagon_synergy_eq_goldCap :
    evenMaxD dReg = 2 + 3 * ((1 + √5) / 2) ∧
    oddMaxD dReg = 5 * ((1 + √5) / 2) ∧
    pentagramSynergy dReg = goldSynergyCap := by
  have hs5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hgt1 : (1 : ℝ) < (1 + √5) / 2 := by
    have : (2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hE : ∀ i : Fin 6, len5 dReg (evenCycles i) ≤ 2 + 3 * ((1 + √5) / 2) := by
    intro i
    fin_cases i <;>
      (dsimp only [evenCycles, len5, dReg]; simp only [Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num; linarith)
  have hE_hit : len5 dReg (evenCycles 1) = 2 + 3 * ((1 + √5) / 2) := by
    dsimp only [evenCycles, len5, dReg]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hEvenEq : evenMaxD dReg = 2 + 3 * ((1 + √5) / 2) := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => hE i)
    · rw [← hE_hit]
      exact Finset.le_sup' (f := fun i => len5 dReg (evenCycles i)) (Finset.mem_univ (1 : Fin 6))
  have hO : ∀ i : Fin 6, len5 dReg (oddCycles i) ≤ 5 * ((1 + √5) / 2) := by
    intro i
    fin_cases i <;>
      (dsimp only [oddCycles, len5, dReg]; simp only [Fin.sum_univ_five, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num; linarith)
  have hO_hit : len5 dReg (oddCycles 4) = 5 * ((1 + √5) / 2) := by
    dsimp only [oddCycles, len5, dReg]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hOddEq : oddMaxD dReg = 5 * ((1 + √5) / 2) := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => hO i)
    · rw [← hO_hit]
      exact Finset.le_sup' (f := fun i => len5 dReg (oddCycles i)) (Finset.mem_univ (4 : Fin 6))
  refine ⟨hEvenEq, hOddEq, ?_⟩
  unfold pentagramSynergy goldSynergyCap
  rw [hEvenEq, hOddEq]
  have hle : 2 + 3 * ((1 + √5) / 2) ≤ 5 * ((1 + √5) / 2) := by linarith
  rw [min_eq_left hle, max_eq_right hle]
  have hden : 5 * ((1 + √5) / 2) ≠ 0 := by linarith
  field_simp [hden]
  nlinarith [hs5]

/-! ## Section 2: Unconditional Bipartition/Grouping Blindness & Quantum Transversal Coherence -/

/-- **Theorem B6 (Merger Blindness of 5-Party Strassen Spectral Points on `S_C5` vs `T_C5`):**
For every field `k`, every bond dimension `q ≥ 1`, and ANY 5-party Strassen spectral point `F`
merging at least two parties (`F.wireDistance a b = 0` for some `a ≠ b`, covering all 15
bipartition cuts and all 50 proper groupings), `F.value (S_C5 k q) = F.value (T_C5 k q)`
identically — while their exact bidirectional operational conversion rate is `(2 + √5)/5 < 1`
(under `HasSpectralFlat k 2`). Note: this is a theorem on Strassen spectral points in the
tensor restriction semiring, NOT on IIT transition-probability `Phi`. -/
theorem merger_blind_pentagram_spectral_value
    (k : Type*) [Field k] (q : ℕ) (hq : 1 ≤ q)
    (F : SpectralPoint k (Fin 5))
    {a b : Fin 5} (hab : a ≠ b) (hmerge : F.wireDistance a b = 0) :
    F.value (S_C5 k q) = F.value (T_C5 k q) :=
  (pentagram_two_party_merger_blind F hab hmerge hq).1

/-- **Theorem B7 (Complex-Hilbert-Space Transversal-Cut Interference Obstruction at `N = 2^1024`):**
Unconditional `𝕜 = ℂ` specialization of `HarmonicPremises.unconditional_finite_harmonic_2pow1024`:
for any complex `2^1024 × 2^1024` operators `A, B` over `ℂ` with `rank(A) ≤ 2^1024`,
`rank(partialTranspose B) ≤ 2^1024`, and `‖A + B‖_F = 1`, low interference cancellation
(`‖A‖_F + ‖B‖_F ≤ 2^128` or `≤ 2^136`) strictly caps squared overlap `f` at `0.7184155` and
`0.7300795` respectively — strictly below the exact rational coherent-interference lower bound
`f > 0.730085` — with ZERO undischarged scalar premises. -/
theorem quantum_coherence_cancellation_gap_2pow1024
    (A B : Matrix (Fin (2 ^ 1024) × Fin (2 ^ 1024)) (Fin (2 ^ 1024) × Fin (2 ^ 1024)) ℂ) :
    let H := ∑ i : Fin (2 ^ 1024), (1 : ℝ) / (i.val + 1 : ℝ)
    let u := fun p : Fin (2 ^ 1024) × Fin (2 ^ 1024) =>
      √((1 / (p.1.val + 1 : ℝ)) * (1 / (p.2.val + 1 : ℝ)))
    let magnitude := fun X : Matrix (Fin (2 ^ 1024) × Fin (2 ^ 1024)) (Fin (2 ^ 1024) × Fin (2 ^ 1024)) ℂ =>
      √(∑ j, ∑ i, ‖X i j‖ ^ 2)
    let f := ‖∑ p, star (↑(u p / H) : ℂ) * (A + B) p p‖ ^ 2
    A.rank ≤ 2 ^ 1024 →
    (Matrix.of fun p q : Fin (2 ^ 1024) × Fin (2 ^ 1024) => B (p.1, q.2) (q.1, p.2)).rank ≤ 2 ^ 1024 →
    magnitude (A + B) = 1 →
    (magnitude A + magnitude B ≤ (2 : ℝ) ^ 128 → f ≤ 7184155 / 10000000) ∧
    (magnitude A + magnitude B ≤ (2 : ℝ) ^ 136 → f ≤ 7300795 / 10000000) :=
  HarmonicPremises.unconditional_finite_harmonic_2pow1024 (𝕜 := ℂ) A B

#print axioms tree_zero_pentagram_synergy
#print axioms ultrametric_zero_pentagram_synergy
#print axioms line_zero_pentagram_synergy
#print axioms cat0_spectral_synergy_le_goldCap
#print axioms regular_pentagon_synergy_eq_goldCap
#print axioms merger_blind_pentagram_spectral_value
#print axioms quantum_coherence_cancellation_gap_2pow1024

end TrackBConsciousness

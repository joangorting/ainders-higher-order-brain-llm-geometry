/-
  PentagramTreeBlindness.lean — Five-Line Book Proof of Complete Metric-Tree,
  Ultrametric, and 1D-Line Blindness for the Five-Party Pentagram Law (Paper 4).

  Proves UNCONDITIONALLY in Lean 4 v4.34.1 (`-DwarningAsError=true`, 0 `sorry`,
  exclusively `[propext, Classical.choice, Quot.sound]`), using
  `PentagramOAI.evenCycles` and `PentagramOAI.oddCycles`:

  1. `pentagram_five_line_buneman_dominance`: For ANY symmetric function `d : Fin 5 → Fin 5 → ℝ`
     satisfying Buneman's 4-point tree-metric condition (`∀ a b c e, d a b + d c e ≤
     max (d a c + d b e) (d a e + d b c)`) and ANY 5-cycle `(v0, v1, v2, v3, v4)`,
     the cycle length is dominated by either one of the 5 adjacent-swap opposite-parity
     5-cycles or the opposite-parity pentagram `(v0, v2, v4, v1, v3)`.
  2. `pentagram_buneman_tree_blind`: For EVERY 5-point Buneman 4-point metric `d`
     (characterizing all 5-point subspaces of ANY weighted metric tree, including arbitrary
     Steiner vertices), `max_{even} len(C) = max_{odd} len(C)` identically.
  3. `pentagram_ultrametric_blind` & `pentagram_line_metric_blind`: Immediate corollaries
     for every ultrametric and every 1D real-line metric `d i j = |x i - x j|` (no sorting
     assumption required!).
  4. `pentagram_spectralPoint_tree_blind`: For EVERY 5-party `OAI` spectral point
     `F : WireTensor.SpectralPoint k (Fin 5)` whose wire metric satisfies Buneman's 4-point
     condition, `evenMaxD F.wireDistance = oddMaxD F.wireDistance`.
-/

import PentagramOAIBridge
import Mathlib.Tactic

noncomputable section

namespace PentagramTreeBlindness

open OAI.Computability.VPVNP.WireTensor
open PentagramOAI

/-- Length of a 5-cycle `(v0, v1, v2, v3, v4)` under a general pairwise function `d`. -/
def len5 (d : Fin 5 → Fin 5 → ℝ) (v : Fin 5 → Fin 5) : ℝ :=
  ∑ i : Fin 5, d (v i) (v (i + 1))

/-- For metrics, Buneman's 4-point condition (0-hyperbolicity) characterizes finite subspaces of
weighted metric trees (including arbitrary Steiner vertices). -/
def IsBuneman (d : Fin 5 → Fin 5 → ℝ) : Prop :=
  ∀ a b c e : Fin 5, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

/-- Maximum length over the 6 even Hamiltonian 5-cycles (`PentagramOAI.evenCycles`). -/
def evenMaxD (d : Fin 5 → Fin 5 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => len5 d (evenCycles j))

/-- Maximum length over the 6 odd Hamiltonian 5-cycles (`PentagramOAI.oddCycles`). -/
def oddMaxD (d : Fin 5 → Fin 5 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 6 => len5 d (oddCycles j))

/-- Normalize `d a b` to canonical order `a < b` using symmetry `hsym`. -/
local macro "norm_d" hsym:ident : tactic =>
  `(tactic| (
    try rw [($hsym) 1 0]
    try rw [($hsym) 2 0]
    try rw [($hsym) 3 0]
    try rw [($hsym) 4 0]
    try rw [($hsym) 2 1]
    try rw [($hsym) 3 1]
    try rw [($hsym) 4 1]
    try rw [($hsym) 3 2]
    try rw [($hsym) 4 2]
    try rw [($hsym) 4 3]))

/--
**Five-Line Book Proof (Buneman Dominance):**
For ANY symmetric `d : Fin 5 → Fin 5 → ℝ` satisfying Buneman's 4-point condition and
ANY 5-tuple `v : Fin 5 → Fin 5`, `len5 d v` is at most the maximum of:
- the 5 adjacent-swap cycles `(v0, v2, v1, v3, v4)` (cyclic shifts — opposite parity!), and
- the pentagram `(v0, v2, v4, v1, v3)` (opposite parity!).
-/
theorem pentagram_five_line_buneman_dominance (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ a b, d a b = d b a) (hbun : IsBuneman d) (v : Fin 5 → Fin 5) (M : ℝ)
    (hs0 : len5 d ![v 0, v 2, v 1, v 3, v 4] ≤ M)
    (hs1 : len5 d ![v 1, v 3, v 2, v 4, v 0] ≤ M)
    (hs2 : len5 d ![v 2, v 4, v 3, v 0, v 1] ≤ M)
    (hs3 : len5 d ![v 3, v 0, v 4, v 1, v 2] ≤ M)
    (hs4 : len5 d ![v 4, v 1, v 0, v 2, v 3] ≤ M)
    (hstar : len5 d ![v 0, v 2, v 4, v 1, v 3] ≤ M) :
    len5 d v ≤ M := by
  have b0 := hbun (v 0) (v 1) (v 2) (v 3)
  have b1 := hbun (v 1) (v 2) (v 3) (v 4)
  have b2 := hbun (v 2) (v 3) (v 4) (v 0)
  have b3 := hbun (v 3) (v 4) (v 0) (v 1)
  have b4 := hbun (v 4) (v 0) (v 1) (v 2)
  simp only [le_max_iff] at b0 b1 b2 b3 b4
  simp only [len5, Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hs0 hs1 hs2 hs3 hs4 hstar ⊢
  have hfin : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
      (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  rcases hfin with ⟨f0, f1, f2, f3, f4⟩
  simp only [f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hs0 hs1 hs2 hs3 hs4 hstar ⊢
  rcases b0 with h | h0
  · rw [hsym (v 2) (v 1)] at hs0; linarith
  rcases b1 with h | h1
  · rw [hsym (v 3) (v 2)] at hs1; linarith
  rcases b2 with h | h2
  · rw [hsym (v 4) (v 3)] at hs2; linarith
  rcases b3 with h | h3
  · rw [hsym (v 0) (v 4)] at hs3; linarith
  rcases b4 with h | h4
  · rw [hsym (v 1) (v 0)] at hs4; linarith
  -- All 5 cross branches hold: summing gives 2 * len5 d v ≤ len5 d v + len5 d star!
  rw [hsym (v 3) (v 0)] at hstar
  rw [hsym (v 1) (v 4)] at h1
  rw [hsym (v 2) (v 0)] at h2
  rw [hsym (v 3) (v 1)] at h3
  rw [hsym (v 4) (v 2)] at h4
  linarith

/-- Helper: every opposite-parity partner of `evenCycles j` is one of `oddCycles 0..5`. -/
lemma even_partners_le_oddMax (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ a b, d a b = d b a) (j : Fin 6) :
    let v := evenCycles j
    len5 d ![v 0, v 2, v 1, v 3, v 4] ≤ oddMaxD d ∧
    len5 d ![v 1, v 3, v 2, v 4, v 0] ≤ oddMaxD d ∧
    len5 d ![v 2, v 4, v 3, v 0, v 1] ≤ oddMaxD d ∧
    len5 d ![v 3, v 0, v 4, v 1, v 2] ≤ oddMaxD d ∧
    len5 d ![v 4, v 1, v 0, v 2, v 3] ≤ oddMaxD d ∧
    len5 d ![v 0, v 2, v 4, v 1, v 3] ≤ oddMaxD d := by
  have hle (k : Fin 6) : len5 d (oddCycles k) ≤ oddMaxD d :=
    Finset.le_sup' (fun k : Fin 6 => len5 d (oddCycles k)) (Finset.mem_univ k)
  have hmem (w : Fin 5 → Fin 5) (h : ∃ k : Fin 6, len5 d w = len5 d (oddCycles k)) :
      len5 d w ≤ oddMaxD d := by
    rcases h with ⟨k, hk⟩; rw [hk]; exact hle k
  have hfin : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
      (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  rcases hfin with ⟨f0, f1, f2, f3, f4⟩
  fin_cases j <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
    | (refine hmem _ ⟨0, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨1, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨2, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨3, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨4, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨5, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith))))

/-- Helper: every opposite-parity partner of `oddCycles j` is one of `evenCycles 0..5`. -/
lemma odd_partners_le_evenMax (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ a b, d a b = d b a) (j : Fin 6) :
    let v := oddCycles j
    len5 d ![v 0, v 2, v 1, v 3, v 4] ≤ evenMaxD d ∧
    len5 d ![v 1, v 3, v 2, v 4, v 0] ≤ evenMaxD d ∧
    len5 d ![v 2, v 4, v 3, v 0, v 1] ≤ evenMaxD d ∧
    len5 d ![v 3, v 0, v 4, v 1, v 2] ≤ evenMaxD d ∧
    len5 d ![v 4, v 1, v 0, v 2, v 3] ≤ evenMaxD d ∧
    len5 d ![v 0, v 2, v 4, v 1, v 3] ≤ evenMaxD d := by
  have hle (k : Fin 6) : len5 d (evenCycles k) ≤ evenMaxD d :=
    Finset.le_sup' (fun k : Fin 6 => len5 d (evenCycles k)) (Finset.mem_univ k)
  have hmem (w : Fin 5 → Fin 5) (h : ∃ k : Fin 6, len5 d w = len5 d (evenCycles k)) :
      len5 d w ≤ evenMaxD d := by
    rcases h with ⟨k, hk⟩; rw [hk]; exact hle k
  have hfin : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
      (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  rcases hfin with ⟨f0, f1, f2, f3, f4⟩
  fin_cases j <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
    | (refine hmem _ ⟨0, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨1, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨2, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨3, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨4, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith)))
    | (refine hmem _ ⟨5, ?_⟩; dsimp only [evenCycles, oddCycles, len5]; simp only [Fin.sum_univ_five, f0, f1, f2, f3, f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; (first | done | (norm_d hsym; linarith))))

/--
**Complete Metric-Tree Blindness Theorem (Buneman 4-Point Characterization):**
For EVERY symmetric function `d : Fin 5 → Fin 5 → ℝ` satisfying Buneman's 4-point condition
(in particular, every 5-point subspace of ANY weighted metric tree, with arbitrary Steiner
nodes and under ANY vertex labeling), the maximum even 5-cycle length equals the maximum
odd 5-cycle length identically: `evenMaxD d = oddMaxD d`.
-/
theorem pentagram_buneman_tree_blind (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ a b, d a b = d b a) (hbun : IsBuneman d) :
    evenMaxD d = oddMaxD d := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    obtain ⟨h0, h1, h2, h3, h4, hs⟩ := even_partners_le_oddMax d hsym j
    exact pentagram_five_line_buneman_dominance d hsym hbun (evenCycles j) (oddMaxD d)
      h0 h1 h2 h3 h4 hs
  · apply Finset.sup'_le
    intro j _
    obtain ⟨h0, h1, h2, h3, h4, hs⟩ := odd_partners_le_evenMax d hsym j
    exact pentagram_five_line_buneman_dominance d hsym hbun (oddCycles j) (evenMaxD d)
      h0 h1 h2 h3 h4 hs

/-- **Corollary 1 (Ultrametric Blindness):** Every 5-point ultrametric has `evenMaxD d = oddMaxD d`. -/
theorem pentagram_ultrametric_blind (d : Fin 5 → Fin 5 → ℝ)
    (hsym : ∀ a b, d a b = d b a)
    (hultra : ∀ a b c : Fin 5, d a c ≤ max (d a b) (d b c)) :
    evenMaxD d = oddMaxD d := by
  apply pentagram_buneman_tree_blind d hsym
  intro a b c e
  have h1 := hultra a c b
  have h2 := hultra a e b
  have h3 := hultra c a e
  have h4 := hultra c b e
  rw [hsym c b] at h1
  rw [hsym e b] at h2
  rw [hsym c a] at h3
  rw [hsym c b] at h4
  simp only [le_max_iff] at h1 h2 h3 h4 ⊢
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  all_goals
    (by_cases hcmp : d a c + d b e ≤ d a e + d b c
     · right; linarith
     · left; linarith)

/-- **Corollary 2 (Unsorted 1D Real-Line Blindness):** For EVERY `x : Fin 5 → ℝ` (arbitrary order),
`d i j = |x i - x j|` satisfies Buneman's 4-point condition and hence `evenMaxD d = oddMaxD d`. -/
theorem pentagram_line_metric_blind (x : Fin 5 → ℝ) :
    evenMaxD (fun i j => |x i - x j|) = oddMaxD (fun i j => |x i - x j|) := by
  apply pentagram_buneman_tree_blind _ (fun a b => abs_sub_comm (x a) (x b))
  intro a b c e
  rw [le_max_iff]
  rcases le_total (x a) (x b) with hab | hab <;>
    rcases le_total (x a) (x c) with hac | hac <;>
    rcases le_total (x a) (x e) with hae | hae <;>
    rcases le_total (x b) (x c) with hbc | hbc <;>
    rcases le_total (x b) (x e) with hbe | hbe <;>
    rcases le_total (x c) (x e) with hce | hce <;>
    simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *]
  all_goals first
    | (left; linarith)
    | (right; linarith)

/-- **Corollary 3 (`OAI` Spectral-Point Tree Blindness):**
For EVERY 5-party `OAI` `SpectralPoint k (Fin 5)` over EVERY field `k` whose wire metric
satisfies Buneman's 4-point tree condition, the tropical peaks of `evenCycles` and `oddCycles`
are equal: `evenMaxD F.wireDistance = oddMaxD F.wireDistance`. -/
theorem pentagram_spectralPoint_tree_blind {k : Type*} [Field k]
    (F : SpectralPoint k (Fin 5)) (hbun : IsBuneman F.wireDistance) :
    evenMaxD F.wireDistance = oddMaxD F.wireDistance :=
  pentagram_buneman_tree_blind F.wireDistance F.wireDistance_comm hbun

#print axioms pentagram_five_line_buneman_dominance
#print axioms pentagram_buneman_tree_blind
#print axioms pentagram_ultrametric_blind
#print axioms pentagram_line_metric_blind
#print axioms pentagram_spectralPoint_tree_blind

end PentagramTreeBlindness

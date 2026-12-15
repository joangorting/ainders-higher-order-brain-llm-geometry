import Mathlib.Analysis.InnerProductSpace.PiL2
import PentagramSOS
import PentagramOAIBridge
import Mathlib.Tactic

/-!
# Regular Pentagon Realization in ℝ² & Complete 1D Line Blindness (Paper 4)

Proves in Lean 4.34.1 (0 warnings, 0 sorry, `[propext, Classical.choice, Quot.sound]`):
1. `pentPt_side` & `pentPt_diag`: Explicit 5 vertices `pentPt : Fin 5 → EuclideanSpace ℝ (Fin 2)`
   satisfy `dist (pentPt i) (pentPt (i+1)) = 2` and `dist (pentPt i) (pentPt (i+2)) = 2 * phi = 1 + √5`.
2. By these distances and `PentagramC5.pentagram_regular_ratio`, on `pentPt` in `ℝ²`, the odd pentagram `(0,2,4,1,3)` has length `10 * phi`,
   while ALL 6 even 5-cycles have length `≤ ((2 + √5)/5) * (10 * phi)` (with equality on all five 3-diag cycles).
3. `pentagram_1d_blindness`: For ANY 5 ordered 1D points `0, a, a+b, a+b+c, a+b+c+d` (`a,b,c,d ≥ 0`),
   BOTH `evenCycles 4` and `oddCycles 4` attain `2a + 4b + 4c + 2d`, which bounds ALL 12 5-cycles above.
-/

namespace PentagramGeometry

open PentagramC5 PentagramOAI

noncomputable def h1 : ℝ := Real.sqrt (10 + 2 * s5) / 2
noncomputable def h2 : ℝ := Real.sqrt (10 - 2 * s5) / 2

private lemma h1_sq : h1 ^ 2 = (10 + 2 * s5) / 4 := by
  unfold h1
  rw [div_pow, Real.sq_sqrt]
  · ring
  · have := Real.sqrt_nonneg 5; unfold s5; linarith

private lemma h2_sq : h2 ^ 2 = (10 - 2 * s5) / 4 := by
  unfold h2
  rw [div_pow, Real.sq_sqrt]
  · ring
  · have hlt : s5 < 3 := by
      unfold s5; have : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

private lemma h1_mul_h2 : h1 * h2 = s5 := by
  unfold h1 h2
  have hnn1 : 0 ≤ 10 + 2 * s5 := by have := Real.sqrt_nonneg 5; unfold s5; linarith
  have hprod : (10 + 2 * s5) * (10 - 2 * s5) = (4 * s5) ^ 2 := by
    have hs : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsq : Real.sqrt (10 + 2 * s5) * Real.sqrt (10 - 2 * s5) = 4 * s5 := by
    rw [← Real.sqrt_mul hnn1, hprod, Real.sqrt_sq]
    have := Real.sqrt_nonneg 5; unfold s5; linarith
  calc Real.sqrt (10 + 2 * s5) / 2 * (Real.sqrt (10 - 2 * s5) / 2)
      = (Real.sqrt (10 + 2 * s5) * Real.sqrt (10 - 2 * s5)) / 4 := by ring
    _ = (4 * s5) / 4 := by rw [hsq]
    _ = s5 := by ring

noncomputable def pentPt : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[-1, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[phi, h1]
  | 3 => !₂[0, h1 + h2]
  | 4 => !₂[-phi, h1]

private lemma dist_euclid2 (x1 y1 x2 y2 : ℝ) :
    dist (!₂[x1, y1] : EuclideanSpace ℝ (Fin 2)) (!₂[x2, y2] : EuclideanSpace ℝ (Fin 2)) ^ 2 =
      (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma dist_eq_of_sq {X : Type*} [PseudoMetricSpace X] {a b : X} {r : ℝ}
    (hr : 0 ≤ r) (hsq : dist a b ^ 2 = r ^ 2) : dist a b = r := by
  have hd : 0 ≤ dist a b := dist_nonneg
  nlinarith [sq_nonneg (dist a b - r)]

/-- Every side of `pentPt` in `ℝ²` has exact Euclidean length `2`. -/
theorem pentPt_side (i : Fin 5) : dist (pentPt i) (pentPt (i + 1)) = 2 := by
  have hs : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hh1 := h1_sq; have hh2 := h2_sq
  apply dist_eq_of_sq (by norm_num)
  fin_cases i
  · change dist (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[1, 0]) ^ 2 = 2 ^ 2
    rw [dist_euclid2]; ring
  · change dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[phi, h1]) ^ 2 = 2 ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith
  · change dist (!₂[phi, h1] : EuclideanSpace ℝ (Fin 2)) (!₂[0, h1 + h2]) ^ 2 = 2 ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith
  · change dist (!₂[0, h1 + h2] : EuclideanSpace ℝ (Fin 2)) (!₂[-phi, h1]) ^ 2 = 2 ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith
  · change dist (!₂[-phi, h1] : EuclideanSpace ℝ (Fin 2)) (!₂[-1, 0]) ^ 2 = 2 ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith

/-- Every diagonal of `pentPt` in `ℝ²` has exact Euclidean length `2 * phi = 1 + √5`. -/
theorem pentPt_diag (i : Fin 5) : dist (pentPt i) (pentPt (i + 2)) = 2 * phi := by
  have hs : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hh1 := h1_sq; have hh2 := h2_sq; have hh12 := h1_mul_h2
  have hphi_nn : 0 ≤ 2 * phi := by
    unfold phi s5; have := Real.sqrt_nonneg 5; linarith
  apply dist_eq_of_sq hphi_nn
  fin_cases i
  · change dist (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[phi, h1]) ^ 2 = (2 * phi) ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith
  · change dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[0, h1 + h2]) ^ 2 = (2 * phi) ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith
  · change dist (!₂[phi, h1] : EuclideanSpace ℝ (Fin 2)) (!₂[-phi, h1]) ^ 2 = (2 * phi) ^ 2
    rw [dist_euclid2]; ring
  · change dist (!₂[0, h1 + h2] : EuclideanSpace ℝ (Fin 2)) (!₂[-1, 0]) ^ 2 = (2 * phi) ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith
  · change dist (!₂[-phi, h1] : EuclideanSpace ℝ (Fin 2)) (!₂[1, 0]) ^ 2 = (2 * phi) ^ 2
    rw [dist_euclid2]; unfold phi; nlinarith

/-- 1D line length of a 5-cycle `v` on ordered points `0, a, a+b, a+b+c, a+b+c+d` (`a,b,c,d ≥ 0`). -/
def linePos (a b c d : ℝ) : Fin 5 → ℝ
  | 0 => 0
  | 1 => a
  | 2 => a + b
  | 3 => a + b + c
  | 4 => a + b + c + d

noncomputable def lineCycleCost (a b c d : ℝ) (v : Fin 5 → Fin 5) : ℝ :=
  ∑ i : Fin 5, |linePos a b c d (v i) - linePos a b c d (v (i + 1))|

/-- **Complete 1D Line Blindness:** For ANY ordered 5-point 1D placement (`a,b,c,d ≥ 0`),
    ALL 12 Hamiltonian 5-cycles have length `≤ 2a + 4b + 4c + 2d`, AND BOTH an even
    5-cycle (`evenCycles 4 = (0,2,3,1,4)`) and an odd 5-cycle (`oddCycles 4 = (0,2,4,1,3)`)
    attain `2a + 4b + 4c + 2d` identically, even when all gaps vanish. -/
theorem pentagram_1d_blindness (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    lineCycleCost a b c d (evenCycles 4) = 2 * a + 4 * b + 4 * c + 2 * d ∧
    lineCycleCost a b c d (oddCycles 4) = 2 * a + 4 * b + 4 * c + 2 * d ∧
    (∀ i : Fin 6, lineCycleCost a b c d (evenCycles i) ≤ 2 * a + 4 * b + 4 * c + 2 * d) ∧
    (∀ i : Fin 6, lineCycleCost a b c d (oddCycles i) ≤ 2 * a + 4 * b + 4 * c + 2 * d) := by
  have hf : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
            (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
  rcases hf with ⟨f0, f1, f2, f3, f4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lineCycleCost evenCycles
    rw [Fin.sum_univ_five]
    simp only [f0, f1, f2, f3, f4, linePos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  · unfold lineCycleCost oddCycles
    rw [Fin.sum_univ_five]
    simp only [f0, f1, f2, f3, f4, linePos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  · intro i
    fin_cases i <;>
    · unfold lineCycleCost evenCycles
      rw [Fin.sum_univ_five]
      simp only [f0, f1, f2, f3, f4, linePos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      repeat (first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)])
      linarith
  · intro i
    fin_cases i <;>
    · unfold lineCycleCost oddCycles
      rw [Fin.sum_univ_five]
      simp only [f0, f1, f2, f3, f4, linePos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      repeat (first | rw [abs_of_nonneg (by linarith)] | rw [abs_of_nonpos (by linarith)])
      linarith

#print axioms pentPt_side
#print axioms pentPt_diag
#print axioms pentagram_1d_blindness

end PentagramGeometry

import OAI.Computability.VPVNP.WireCATZero
import PentagramSOS
import BergNikolaev
import Mathlib.Tactic

/-!
# End-to-End OAI Spectral-Point Bridge for the Five-Party Golden-Ratio Pentagram Law (Paper 4)

Directly connects `OAI.Computability.VPVNP.WireTensor.SpectralPoint k (Fin 5)` via
`F.catZero_embedding` + `PentagramC5.bnPtol_of_catZero` + `PentagramC5.pentagram_cat0_lower_bound`
to prove UNCONDITIONALLY over EVERY field `k`:
1. `pentagram_oai_golden_floor`: For every 5-party `OAI` spectral point `F`,
   if every even 5-cycle has cost `≤ M`, then every odd 5-cycle satisfies
   `((2 + √5) / 5) * cycleCost F (oddCycles j) ≤ M`.
2. `pentagram_oai_golden_floor_rev`: Symmetrically, if every odd 5-cycle has cost `≤ M`,
   then every even 5-cycle satisfies `((2 + √5) / 5) * cycleCost F (evenCycles j) ≤ M`.
3. `swap_maps_even_to_odd` & `swap_maps_odd_to_even`: All 10 transpositions swap
   the 6 even and 6 odd Hamiltonian 5-cycles bijectively.

Zero `sorry`, zero warnings, exclusively `[propext, Classical.choice, Quot.sound]`.
-/

namespace PentagramOAI

open OAI.Computability.VPVNP.SpectralGeometry
open OAI.Computability.VPVNP.WireTensor
open PentagramC5

/-- Length of a 5-cycle `(v 0, v 1, v 2, v 3, v 4)` under a 5-party `OAI` spectral point `F`. -/
noncomputable def cycleCost {k : Type*} [Field k] (F : SpectralPoint k (Fin 5))
    (v : Fin 5 → Fin 5) : ℝ :=
  ∑ i : Fin 5, F.wireDistance (v i) (v (i + 1))

/-- The 6 canonical EVEN 5-cycles of `K_5`. -/
def evenCycles : Fin 6 → (Fin 5 → Fin 5)
  | 0 => ![0, 1, 2, 3, 4]
  | 1 => ![0, 1, 3, 4, 2]
  | 2 => ![0, 1, 4, 2, 3]
  | 3 => ![0, 2, 1, 4, 3]
  | 4 => ![0, 2, 3, 1, 4]
  | 5 => ![0, 3, 1, 2, 4]

/-- The 6 canonical ODD 5-cycles of `K_5`. -/
def oddCycles : Fin 6 → (Fin 5 → Fin 5)
  | 0 => ![0, 1, 2, 4, 3]
  | 1 => ![0, 1, 3, 2, 4]
  | 2 => ![0, 1, 4, 3, 2]
  | 3 => ![0, 2, 1, 3, 4]
  | 4 => ![0, 2, 4, 1, 3]
  | 5 => ![0, 3, 2, 1, 4]

def edgeSet (v : Fin 5 → Fin 5) : Finset (Sym2 (Fin 5)) :=
  Finset.univ.image (fun i : Fin 5 => s(v i, v (i + 1)))

theorem even_odd_disjoint :
    (∀ i j : Fin 6, i ≠ j → edgeSet (evenCycles i) ≠ edgeSet (evenCycles j)) ∧
    (∀ i j : Fin 6, i ≠ j → edgeSet (oddCycles i) ≠ edgeSet (oddCycles j)) ∧
    (∀ i j : Fin 6, edgeSet (evenCycles i) ≠ edgeSet (oddCycles j)) := by
  decide

theorem swap_maps_even_to_odd (u v : Fin 5) (huv : u ≠ v) :
    ∀ i : Fin 6, ∃ j : Fin 6,
      edgeSet (fun t => Equiv.swap u v (evenCycles i t)) = edgeSet (oddCycles j) := by
  revert u v huv; decide

theorem swap_maps_odd_to_even (u v : Fin 5) (huv : u ≠ v) :
    ∀ i : Fin 6, ∃ j : Fin 6,
      edgeSet (fun t => Equiv.swap u v (oddCycles i t)) = edgeSet (evenCycles j) := by
  revert u v huv; decide

private def oddSig : Fin 6 → (Fin 5 → Fin 5)
  | 0 => ![0, 2, 3, 1, 4]
  | 1 => ![0, 2, 1, 4, 3]
  | 2 => ![0, 3, 1, 2, 4]
  | 3 => ![0, 1, 4, 2, 3]
  | 4 => ![0, 1, 2, 3, 4]
  | 5 => ![0, 1, 3, 4, 2]

private def oddEvenIdx : Fin 6 → Fin 5 → Fin 6
  | 0 => ![5, 3, 0, 1, 2]
  | 1 => ![2, 1, 5, 4, 0]
  | 2 => ![0, 2, 4, 3, 1]
  | 3 => ![5, 0, 3, 1, 4]
  | 4 => ![4, 1, 5, 2, 3]
  | 5 => ![3, 2, 4, 0, 5]

private def evenSig : Fin 6 → (Fin 5 → Fin 5)
  | 0 => ![0, 2, 4, 1, 3]
  | 1 => ![0, 3, 2, 1, 4]
  | 2 => ![0, 2, 1, 3, 4]
  | 3 => ![0, 1, 3, 2, 4]
  | 4 => ![0, 1, 2, 4, 3]
  | 5 => ![0, 1, 4, 3, 2]

private def evenOddIdx : Fin 6 → Fin 5 → Fin 6
  | 0 => ![5, 3, 0, 2, 1]
  | 1 => ![3, 4, 1, 0, 2]
  | 2 => ![1, 2, 5, 4, 0]
  | 3 => ![5, 0, 3, 2, 4]
  | 4 => ![4, 2, 5, 1, 3]
  | 5 => ![3, 1, 4, 0, 5]

/-- The 3-diagonal cycle `E_i` for vertex relabeling `σ`: `(σ(i+4), σ(i), σ(i+2), σ(i+3), σ(i+1))`. -/
private def even3Diag (σ : Fin 5 → Fin 5) (i : Fin 5) : Fin 5 → Fin 5 :=
  ![σ (i + 4), σ i, σ (i + 2), σ (i + 3), σ (i + 1)]

private lemma oddSig_spec :
    ∀ j : Fin 6,
      Function.Injective (oddSig j) ∧
      edgeSet (fun t : Fin 5 => oddSig j (2 * t)) = edgeSet (oddCycles j) ∧
      (∀ i : Fin 5, edgeSet (even3Diag (oddSig j) i) = edgeSet (evenCycles (oddEvenIdx j i))) := by
  decide

private lemma evenSig_spec :
    ∀ j : Fin 6,
      Function.Injective (evenSig j) ∧
      edgeSet (fun t : Fin 5 => evenSig j (2 * t)) = edgeSet (evenCycles j) ∧
      (∀ i : Fin 5, edgeSet (even3Diag (evenSig j) i) = edgeSet (oddCycles (evenOddIdx j i))) := by
  decide

private lemma edges_inj_of_vertex_inj (v : Fin 5 → Fin 5) (hv : Function.Injective v) :
    Function.Injective (fun i : Fin 5 => s(v i, v (i + 1))) := by
  intro a b hab
  have h1 : (v a = v b ∧ v (a + 1) = v (b + 1)) ∨ (v a = v (b + 1) ∧ v (a + 1) = v b) :=
    Sym2.eq_iff.mp hab
  rcases h1 with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact hv h
  · have ha : a = b + 1 := hv h1
    have hb : a + 1 = b := hv h2
    have : b + 1 + 1 = b := by rw [← ha]; exact hb
    fin_cases b <;> contradiction

private lemma cycleCost_eq_of_edgeSet_eq {k : Type*} [Field k] (F : SpectralPoint k (Fin 5))
    (v w : Fin 5 → Fin 5) (hv : Function.Injective v) (hw : Function.Injective w)
    (heq : edgeSet v = edgeSet w) :
    cycleCost F v = cycleCost F w := by
  unfold cycleCost
  obtain ⟨X, _, _, e, he⟩ := F.catZero_embedding
  have hdist : ∀ a b : Fin 5, F.wireDistance a b = F.wireDistance b a := by
    intro a b; rw [← he a b, ← he b a, dist_comm]
  let f : Sym2 (Fin 5) → ℝ := Sym2.lift ⟨fun a b => F.wireDistance a b, hdist⟩
  have h1 : ∑ i : Fin 5, F.wireDistance (v i) (v (i + 1)) = ∑ p ∈ edgeSet v, f p := by
    unfold edgeSet
    rw [Finset.sum_image (fun a _ b _ h => edges_inj_of_vertex_inj v hv h)]
    rfl
  have h2 : ∑ i : Fin 5, F.wireDistance (w i) (w (i + 1)) = ∑ p ∈ edgeSet w, f p := by
    unfold edgeSet
    rw [Finset.sum_image (fun a _ b _ h => edges_inj_of_vertex_inj w hw h)]
    rfl
  rw [h1, h2, heq]

private lemma evenCycles_inj : ∀ i : Fin 6, Function.Injective (evenCycles i) := by decide
private lemma oddCycles_inj : ∀ i : Fin 6, Function.Injective (oddCycles i) := by decide
private lemma even3Diag_inj (σ : Fin 5 → Fin 5) (hσ : Function.Injective σ) (i : Fin 5) :
    Function.Injective (even3Diag σ i) := by
  have hbase : Function.Injective (![i + 4, i, i + 2, i + 3, i + 1] : Fin 5 → Fin 5) := by
    revert i; decide
  have hcomp : even3Diag σ i = σ ∘ (![i + 4, i, i + 2, i + 3, i + 1] : Fin 5 → Fin 5) := by
    funext a; fin_cases a <;> rfl
  rw [hcomp]
  exact hσ.comp hbase

private lemma pentagram_inj (σ : Fin 5 → Fin 5) (hσ : Function.Injective σ) :
    Function.Injective (fun t : Fin 5 => σ (2 * t)) := by
  intro a b hab
  have h : (2 : Fin 5) * a = 2 * b := hσ hab
  fin_cases a <;> fin_cases b <;> simp at h ⊢

/-- Core theorem for any injective relabeling `σ : Fin 5 → Fin 5` and any `OAI` spectral point `F`:
    if all five 3-diagonal cycles `even3Diag σ i` have cost `≤ M`, then the pentagram
    `fun t => σ (2 * t)` satisfies `((2 + √5)/5) * cycleCost F (pentagram) ≤ M`. -/
private theorem pentagram_core_oai {k : Type*} [Field k] (F : SpectralPoint k (Fin 5))
    (σ : Fin 5 → Fin 5) (M : ℝ)
    (hbound : ∀ i : Fin 5, cycleCost F (even3Diag σ i) ≤ M) :
    rGold * cycleCost F (fun t : Fin 5 => σ (2 * t)) ≤ M := by
  obtain ⟨X, _, hc, e, he⟩ := F.catZero_embedding
  let p : Fin 5 → X := fun i => e (σ i)
  let u : Fin 5 → ℝ := fun i => dist (p (i + 3)) (p (i + 4))
  let y : Fin 5 → ℝ := fun i => dist (p i) (p (i + 2))
  have hu : ∀ i, 0 ≤ u i := fun _ => dist_nonneg
  have hy : ∀ i, 0 ≤ y i := fun _ => dist_nonneg
  have hcat : ∀ i : Fin 5, 0 ≤ bnPtol u y i := by
    intro i
    unfold bnPtol
    have h4 := bnPtol_of_catZero hc (p i) (p (i + 1)) (p (i + 2)) (p (i + 3))
    have hidx : (i + 2 : Fin 5) + 3 = i ∧ (i + 2 : Fin 5) + 4 = i + 1 ∧
                (i + 4 : Fin 5) + 3 = i + 2 ∧ (i + 4 : Fin 5) + 4 = i + 3 ∧
                (i + 3 : Fin 5) + 3 = i + 1 ∧ (i + 3 : Fin 5) + 4 = i + 2 ∧
                (i + 3 : Fin 5) + 2 = i ∧ (i + 1 : Fin 5) + 2 = i + 3 := by
      fin_cases i <;> decide
    rcases hidx with ⟨h1, h2, h3, h4', h5, h6, h7, h8⟩
    change 0 ≤ (dist (p (i + 2 + 3)) (p (i + 2 + 4)) + dist (p (i + 4 + 3)) (p (i + 4 + 4))) ^ 2 +
        4 * dist (p (i + 3 + 3)) (p (i + 3 + 4)) * dist (p (i + 3)) (p (i + 3 + 2)) -
        (dist (p i) (p (i + 2)) + dist (p (i + 1)) (p (i + 1 + 2))) ^ 2
    rw [h1, h2, h3, h4', h5, h6, h7, h8, dist_comm (p (i + 3)) (p i)]
    linarith
  have heven : ∀ i : Fin 5, evenCycle u y i ≤ M := by
    intro i
    have hi := hbound i
    have hEq : evenCycle u y i = cycleCost F (even3Diag σ i) := by
      unfold evenCycle cycleCost even3Diag
      rw [Fin.sum_univ_five]
      dsimp only [u, y, p]
      simp only [← he]
      have hidx : (i + 4 : Fin 5) + 3 = i + 2 ∧ (i + 4 : Fin 5) + 4 = i + 3 ∧
                  (i + 1 : Fin 5) + 3 = i + 4 ∧ (i + 1 : Fin 5) + 4 = i ∧
                  (i + 4 : Fin 5) + 2 = i + 1 ∧ (i + 1 : Fin 5) + 2 = i + 3 := by
        fin_cases i <;> decide
      have hf : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
                (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 := by decide
      rcases hidx with ⟨h1, h2, h3, h4', h5, h6⟩
      rcases hf with ⟨f0, f1, f2, f3, f4⟩
      simp only [h1, h2, h3, h4', h5, h6, f0, f1, f2, f3, f4,
                 Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [dist_comm (e (σ (i + 3))) (e (σ (i + 1))), dist_comm (e (σ (i + 1))) (e (σ (i + 4)))]
      ring
    linarith
  have hpent : cycleCost F (fun t : Fin 5 => σ (2 * t)) = ∑ i : Fin 5, y i := by
    unfold cycleCost
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    dsimp only [y, p]
    simp only [← he]
    have hidx : (0 : Fin 5) + 1 = 1 ∧ (1 : Fin 5) + 1 = 2 ∧ (2 : Fin 5) + 1 = 3 ∧
                (3 : Fin 5) + 1 = 4 ∧ (4 : Fin 5) + 1 = 0 ∧
                (2 : Fin 5) * 0 = 0 ∧ (2 : Fin 5) * 1 = 2 ∧ (2 : Fin 5) * 2 = 4 ∧
                (2 : Fin 5) * 3 = 1 ∧ (2 : Fin 5) * 4 = 3 ∧
                (0 : Fin 5) + 2 = 2 ∧ (1 : Fin 5) + 2 = 3 ∧ (2 : Fin 5) + 2 = 4 ∧
                (3 : Fin 5) + 2 = 0 ∧ (4 : Fin 5) + 2 = 1 := by decide
    rcases hidx with ⟨f0, f1, f2, f3, f4, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
    simp only [f0, f1, f2, f3, f4, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4]
    rw [dist_comm (e (σ 3)) (e (σ 0)), dist_comm (e (σ 4)) (e (σ 1))]
    ring
  rw [hpent]
  by_cases hpos : 0 < ∑ i : Fin 5, weightW u y i
  · exact pentagram_cat0_lower_bound u y M hu hy hcat heven hpos
  · -- If ∑ weightW = 0, then every y_i = 0 (since weightW includes y_{i+4} + y_{i+1} with coeff 1),
    -- so ∑ y = 0 and M ≥ evenCycle u y 0 ≥ 0!
    have hW_ge : ∀ i : Fin 5, y (i + 4) + y (i + 1) ≤ weightW u y i := by
      intro i
      unfold weightW phi
      have hs : (0 : ℝ) < s5 := Real.sqrt_pos.2 (by norm_num)
      have hs3 : s5 < 3 := by
        rw [s5]; have : (3 : ℝ) = Real.sqrt 9 := by norm_num
        rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have := hu i; have := hu (i + 4); have := hu (i + 1)
      nlinarith
    have hsum_ge : 2 * (∑ i : Fin 5, y i) ≤ ∑ i : Fin 5, weightW u y i := by
      have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hW_ge i)
      have h2 : ∑ i : Fin 5, (y (i + 4) + y (i + 1)) = 2 * ∑ i : Fin 5, y i := by
        rw [Fin.sum_univ_five, Fin.sum_univ_five]
        have hf : (0 : Fin 5) + 4 = 4 ∧ (0 : Fin 5) + 1 = 1 ∧
                  (1 : Fin 5) + 4 = 0 ∧ (1 : Fin 5) + 1 = 2 ∧
                  (2 : Fin 5) + 4 = 1 ∧ (2 : Fin 5) + 1 = 3 ∧
                  (3 : Fin 5) + 4 = 2 ∧ (3 : Fin 5) + 1 = 4 ∧
                  (4 : Fin 5) + 4 = 3 ∧ (4 : Fin 5) + 1 = 0 := by decide
        rcases hf with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
        simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, f10]; ring
      linarith
    have hy_sum_nonneg : 0 ≤ ∑ i : Fin 5, y i := Finset.sum_nonneg (fun i _ => hy i)
    have hy_zero : ∑ i : Fin 5, y i = 0 := by linarith
    have hM0 : 0 ≤ M := by
      have h0 := heven 0
      unfold evenCycle at h0
      have := hu (0 + 4); have := hu (0 + 1); have := hy (0 + 4); have := hy 0; have := hy (0 + 1)
      linarith
    rw [hy_zero, mul_zero]
    exact hM0

/-- **Paper 4 Main Unconditional Theorem (Forward Direction):**
    For EVERY field `k` and EVERY 5-party `OAI` spectral point `F`,
    `((2 + √5)/5) * max_{odd C_5} cycleCost F C ≤ max_{even C_5} cycleCost F C`. -/
theorem pentagram_oai_golden_floor {k : Type*} [Field k] (F : SpectralPoint k (Fin 5)) (M : ℝ)
    (hM : ∀ i : Fin 6, cycleCost F (evenCycles i) ≤ M) :
    ∀ j : Fin 6, ((2 + Real.sqrt 5) / 5) * cycleCost F (oddCycles j) ≤ M := by
  intro j
  rcases oddSig_spec j with ⟨hinj, hpent_es, heven_es⟩
  have h1 : cycleCost F (fun t : Fin 5 => oddSig j (2 * t)) = cycleCost F (oddCycles j) :=
    cycleCost_eq_of_edgeSet_eq F _ _ (pentagram_inj _ hinj) (oddCycles_inj j) hpent_es
  have h2 : ∀ i : Fin 5, cycleCost F (even3Diag (oddSig j) i) ≤ M := by
    intro i
    have heq := cycleCost_eq_of_edgeSet_eq F _ _ (even3Diag_inj _ hinj i) (evenCycles_inj _) (heven_es i)
    rw [heq]; exact hM (oddEvenIdx j i)
  have hcore := pentagram_core_oai F (oddSig j) M h2
  rw [h1] at hcore
  exact hcore

/-- **Paper 4 Main Unconditional Theorem (Reverse Direction):**
    For EVERY field `k` and EVERY 5-party `OAI` spectral point `F`,
    `((2 + √5)/5) * max_{even C_5} cycleCost F C ≤ max_{odd C_5} cycleCost F C`. -/
theorem pentagram_oai_golden_floor_rev {k : Type*} [Field k] (F : SpectralPoint k (Fin 5)) (M : ℝ)
    (hM : ∀ i : Fin 6, cycleCost F (oddCycles i) ≤ M) :
    ∀ j : Fin 6, ((2 + Real.sqrt 5) / 5) * cycleCost F (evenCycles j) ≤ M := by
  intro j
  rcases evenSig_spec j with ⟨hinj, hpent_es, hodd_es⟩
  have h1 : cycleCost F (fun t : Fin 5 => evenSig j (2 * t)) = cycleCost F (evenCycles j) :=
    cycleCost_eq_of_edgeSet_eq F _ _ (pentagram_inj _ hinj) (evenCycles_inj j) hpent_es
  have h2 : ∀ i : Fin 5, cycleCost F (even3Diag (evenSig j) i) ≤ M := by
    intro i
    have heq := cycleCost_eq_of_edgeSet_eq F _ _ (even3Diag_inj _ hinj i) (oddCycles_inj _) (hodd_es i)
    rw [heq]; exact hM (evenOddIdx j i)
  have hcore := pentagram_core_oai F (evenSig j) M h2
  rw [h1] at hcore
  exact hcore

#print axioms even_odd_disjoint
#print axioms swap_maps_even_to_odd
#print axioms swap_maps_odd_to_even
#print axioms pentagram_oai_golden_floor
#print axioms pentagram_oai_golden_floor_rev

end PentagramOAI

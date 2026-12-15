import SourceGoal62
noncomputable section
namespace Five
open Real

theorem normalized (p : Bias) : (∑ x, mass p x) = 1 := by
  have E := Fintype.prod_sum (κ:=fun _ : Bit => Bool) (fun i b => bern (p i) b)
  unfold mass
  rw [← E]
  simp [bern]

theorem cell_eq (p : Bias) (A : Events) (x : Word) :
    cell p A x = ∏ k, if seen A k then bern (p k) (x k) else 1 := by
  let f (k : Bit) (b : Bool) := if seen A k = true → b = x k then bern (p k) b else 0
  calc
    cell p A x = ∑ y : Word, ∏ k, f k (y k) := by
      unfold cell
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [f,Finset.prod_ite_zero,Finset.mem_univ,true_implies,mass]
    _ = ∏ k, ∑ b, f k b := (Fintype.prod_sum (κ:=fun _ : Bit => Bool) f).symm
    _ = _ := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool]
      dsimp only [f]
      cases seen A k <;> cases x k <;> simp [bern]

private lemma marginal (p : Bias) (k : Bit) (f : Bool → ℝ) :
    (∑ x, mass p x * f (x k)) = ∑ b, bern (p k) b * f b := by
  let g (i : Bit) (b : Bool) := bern (p i) b * if k = i then f b else 1
  calc
    _ = ∑ x : Word, ∏ i, g i (x i) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [g,Finset.prod_mul_distrib,Fintype.prod_ite_eq,mass]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum (κ:=fun _ : Bit => Bool) g).symm
    _ = _ := by
      rw [Finset.prod_eq_single k]
      · simp only [g,ite_true]
      · intro i _ h
        simp [g,Ne.symm h,bern]
      · simp

def bitH (u : ℝ) := binEntropy u / log 2
def table (w : Bias) (A : Events) := ∑ k, if seen A k then w k else 0

theorem shannon_eq (p : Bias) : shannon p = table (fun k => bitH (p k)) := by
  funext A
  let f (k : Bit) (b : Bool) := -log (if seen A k then bern (p k) b else 1)
  have expand (x : Word) : mass p x * -log (cell p A x) =
      ∑ k, mass p x * f k (x k) := by
    by_cases h : mass p x = 0
    · simp [h]
    have hn : ∀ k ∈ Finset.univ, (if seen A k then bern (p k) (x k) else 1) ≠ 0 := by
      intro k hk
      split
      · exact Finset.prod_ne_zero_iff.mp h k hk
      · exact one_ne_zero
    rw [cell_eq,log_prod hn,← Finset.sum_neg_distrib,Finset.mul_sum]
  unfold shannon table
  simp_rw [expand]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [marginal p k (f k), Fintype.sum_bool]
  dsimp only [f,bitH]
  cases seen A k <;> simp [bern,binEntropy,log_inv]

lemma bitSurj {w : ℝ} (h : 0 ≤ w) (u : w ≤ 1) :
    ∃ p : ℝ, (0 ≤ p ∧ p ≤ 1) ∧ bitH p = w := by
  have c : Continuous bitH := binEntropy_continuous.div_const _
  have s : w ∈ Set.Icc (bitH 0) (bitH (2⁻¹)) := by
    simpa [bitH, (log_pos (by norm_num : (1:ℝ) < 2)).ne'] using
      (show w ∈ Set.Icc (0:ℝ) 1 from ⟨h,u⟩)
  obtain ⟨r,⟨a,b⟩,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2⁻¹) c.continuousOn s
  exact ⟨r,⟨a,by linarith⟩,e⟩

#print axioms normalized
#print axioms cell_eq
#print axioms shannon_eq
#print axioms bitSurj
end Five

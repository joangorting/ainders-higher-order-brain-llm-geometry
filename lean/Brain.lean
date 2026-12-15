import DiagonalLaw
import Gate0

/- Three interfaces. Grouping forgets labels inside a block. The visibility
   statement uses normalized branch intensities. The statistical statement
   uses a single common length scale for the entire outcome alphabet. -/
noncomputable section
namespace Brain
open C5Spec OAI.LinearAlgebra.SpectralBooks.SiteTensor
universe u v

/-- Extensionality of a score on the recorded grouped restriction classes.
No continuity or linearity assumption. -/
def Factors (k : Type u) [Field k] {β : Type v}
    (score : TensorClass.{0} (Fin 5) k → β) : Prop :=
  ∀ x y, (∀ (J : Type) [Fintype J] (p : Fin 5 → J), Function.Surjective p →
    ¬Function.Injective p → groupClass p x = groupClass p y) → score x = score y

theorem grouped_score (k : Type u) [Field k] (q : ℕ) (hq : 2 ≤ q)
    (flat : OAI.Hierarchy.HasSpectralFlat k 2)
    {β : Type v} (score : TensorClass.{0} (Fin 5) k → β) (factor : Factors k score)
    (A : Finset (ℕ × ℕ)) (c d : ℕ × ℕ → ℕ)
    (same : ∀ n : ℕ, (∑ ij ∈ A with ij.1 + ij.2 = n, c ij) =
                       ∑ ij ∈ A with ij.1 + ij.2 = n, d ij)
    (diff : ∃ ij ∈ A, c ij ≠ d ij) :
    build k q A c ≠ build k q A d ∧ score (build k q A c) = score (build k q A d) := by
  refine ⟨?_, factor _ _ ((FiveProof.quotient k q hq A c d).mpr same)⟩
  intro eq
  obtain ⟨i, hi, hne⟩ := diff
  exact hne ((FiveProof.free k q flat hq A c d).mp eq i hi)

/-- Two branches with norms a,b relative to their coherent sum. v is
    visibility and D is the incoherent fidelity ceiling. Gain is positive.
    Cross multiplication avoids dividing by the incoherent power. -/
theorem visibility (a b v D gain f h : ℝ)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hg : 0 < gain) (hf : f ≤ 1) (hh : h ≤ D)
    (hit : (D + gain) * (v + (1 - v) * (a^2 + b^2)) ≤
           v * f + (1 - v) * (a^2 + b^2) * h) :
    gain * (1 - v) * (a+b)^2 ≤ 2 * v * (1-D-gain) := by
  have ha := mul_nonneg (sub_nonneg.mpr hv1) (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have hi := mul_le_mul_of_nonneg_left hh ha
  have hc := mul_le_mul_of_nonneg_left hf hv
  have hs := mul_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hv1)) (sq_nonneg (a-b))
  linarith only [hit, hi, hc, hs]

set_option maxHeartbeats 1500000 in
/-- Strip endpoint factors from the cycle sums. The diagonal is never read. -/
theorem pendant_collapse (w c : V → V → ℝ) (u : V → ℝ)
    (p : V → V) (hp : ¬ Function.Injective p) (sym : ∀ i j, c i j = c j i)
    (eq : ∀ i j, i ≠ j → w i j = u i * u j * c (p i) (p j)) :
    FiveProof.even w = FiveProof.odd w := by
  let r := fun i j => c (p i) (p j)
  let z := (u 0 * u 1 * u 2 * u 3 * u 4)^2
  have he : FiveProof.even w = z * FiveProof.even r := by
    simp (disch := decide) only [FiveProof.even, FiveProof.tour, eq, r, z]
    ring
  have ho : FiveProof.odd w = z * FiveProof.odd r := by
    simp (disch := decide) only [FiveProof.odd, FiveProof.tour, eq, r, z]
    ring
  have hr : FiveProof.even r = FiveProof.odd r := FiveProof.collide c sym p hp
  rw [he,ho,hr]

/-- Every five-point symmetric Buneman array has identical finite parity sums.
    No spectral-flat assumption or nondegeneracy is needed. -/
theorem buneman_partition_function (d : V → V → ℝ) (sym : ∀ i j, d i j = d j i)
    (tree : ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c))
    (q : ℝ) (hq : 0 < q) :
    FiveProof.even (fun i j => q ^ d i j) = FiveProof.odd (fun i j => q ^ d i j) := by
  let R := fun a b => d a b - d a 0 - d b 0
  have rs (a b) : R a b = R b a := by dsimp [R]; linarith only [sym a b]
  let pairs := Finset.univ.filter (fun t : V × V => t.1 ≠ t.2)
  have hne : pairs.Nonempty := ⟨(0,1), by decide⟩
  obtain ⟨⟨i,j⟩,hij',hmin⟩ := Finset.exists_min_image pairs (fun t => R t.1 t.2) hne
  have hij : i ≠ j := (Finset.mem_filter.mp hij').2
  have twin (k : V) (hi : i ≠ k) (hj : j ≠ k) : R i k = R j k := by
    have a : R i j ≤ R i k := hmin (i,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have b : R i j ≤ R j k := hmin (j,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    dsimp [R] at a b ⊢
    have t := tree i k j 0
    have t' := tree j k i 0
    rcases le_max_iff.mp t with h|h <;> rcases le_max_iff.mp t' with h'|h' <;>
      linarith only [a,b,h,h',sym i j,sym i k,sym j k]
  let p := fun a => if a = j then i else a
  have hp : ¬ Function.Injective p := fun h => hij (h (by simp [p]))
  let c := fun a b => if a = b then R i j else R a b
  have cs (a b) : c a b = c b a := by
    by_cases h : a = b
    · rw [h]
    · simp [c,h,Ne.symm h,rs a b]
  have hc (a b) (h : a ≠ b) : c (p a) (p b) = R a b := by
    by_cases ha : a = j
    · subst a
      by_cases hi : i = b
      · subst b
        simp [p,c,rs i j]
      · simp [p,c,Ne.symm h,hi,twin b hi h]
    by_cases hb : b = j
    · subst b
      by_cases hi : i = a
      · subst a
        simp [p,c]
      · simp only [p,ite_eq_right ha,ite_eq_left rfl]
        rw [cs,rs a j]
        simp [c,hi,twin a hi (Ne.symm ha)]
    simp [p,c,ha,hb,h]
  refine pendant_collapse _ (fun a b => q ^ c a b) (fun a => q ^ d a 0) p hp
    (fun a b => by rw [cs]) ?_
  intro a b hab
  rw [hc a b hab, ← Real.rpow_add hq, ← Real.rpow_add hq]
  congr 1
  dsimp [R]
  ring

open OAI.Computability.VPVNP.WireTensor

/-- Finite-bond equality at tree-valued spectral points on the actual C5 pair. -/
theorem spectral_tree {k : Type u} [Field k] (F : SpectralPoint k V) (q : ℕ) (hq : 0 < q)
    (tree : ∀ a b c e, F.wireDistance a b + F.wireDistance c e ≤
      max (F.wireDistance a c + F.wireDistance b e) (F.wireDistance a e + F.wireDistance b c)) :
    (F.value (S k q) : ℝ) = (F.value (T k q) : ℝ) := by
  rw [(FiveProof.values F hq).1,(FiveProof.values F hq).2]
  exact buneman_partition_function F.wireDistance F.wireDistance_comm tree q (by exact_mod_cast hq)

#print axioms spectral_tree
#print axioms pendant_collapse
#print axioms buneman_partition_function

open PentagramTreeBlindness
variable {Ω : Type} [Fintype Ω]

def gap (d : Fin 5 → Fin 5 → ℝ) : ℝ := |evenMaxD d - oddMaxD d|

/-- A common mean quartet envelope bounds the absolute response of the
    gap, without charging that envelope twice. -/
theorem matched_budget (d : Ω → Fin 5 → Fin 5 → ℝ) (Δ : Ω → Fin 5 → ℝ)
    (sym : ∀ x a b, d x a b = d x b a) (pos : ∀ x i, 0 ≤ Δ x i)
    (env : ∀ x, Gate0.Envelope (d x) (Δ x))
    (p q : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (matchQ : ∑ x, p x * (∑ i, Δ x i) = ∑ x, q x * (∑ i, Δ x i)) :
    5 * |(∑ x, p x * gap (d x)) - ∑ x, q x * gap (d x)| ≤
        2 * ∑ x, p x * (∑ i, Δ x i) := by
  have bound (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
      0 ≤ ∑ x, w x * gap (d x) ∧
      5 * (∑ x, w x * gap (d x)) ≤ 2 * ∑ x, w x * (∑ i, Δ x i) := by
    refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (abs_nonneg _), ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [mul_left_comm (5:ℝ), mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (Gate0.pentagram_quartet_bound (d x) (sym x) (Δ x) (pos x) (env x)) (hw x)
  obtain ⟨p0,p1⟩ := bound p hp
  obtain ⟨q0,q1⟩ := bound q hq
  rw [← matchQ] at q1
  rcases le_total (∑ x, q x * gap (d x)) (∑ x, p x * gap (d x)) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [q0,p1]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [p0,q1]

/-- Apply after removing any matched nuisance and centering the residual
    at its midrange. R is the residual range. -/
theorem residual_tv (p q g r : Ω → ℝ) (R : ℝ)
    (hr : ∀ x, 2 * |r x| ≤ R)
    (hm : ∑ x, (p x - q x) * g x = ∑ x, (p x - q x) * r x) :
    2 * |∑ x, (p x - q x) * g x| ≤ R * ∑ x, |p x - q x| := by
  rw [hm]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul, mul_left_comm, mul_comm R]
  exact mul_le_mul_of_nonneg_left (hr x) (abs_nonneg _)

/-- Scalar separation. The integer counts are checked by two external recurrences. -/
theorem finite_2048 :
    (75273 : ℝ) / 100000 < 3163380 / 2050 ^ 2 ∧
    (Real.sqrt (1 - (1104841 : ℝ) / 2050 ^ 2) + 2 / 2048) ^ 2 < 73878 / 100000 := by
  constructor
  · norm_num
  · have hb : Real.sqrt (1 - (1104841 : ℝ) / 2050 ^ 2) < 8585448 / 10000000 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - (1104841 : ℝ) / 2050 ^ 2 by norm_num)
    nlinarith only [hb,hs]

/-- Statistical corollary conditional on Pinsker and the entropy projection identity. -/
theorem entropy_cost (z R tv kl omegaP omegaQ : ℝ)
    (bound : |z| ≤ R * tv) (pinsker : 2 * tv^2 ≤ kl)
    (projection : omegaQ - omegaP = 3 * kl) :
    6 * z^2 ≤ R^2 * (omegaQ - omegaP) := by
  have sq := pow_le_pow_left₀ (abs_nonneg z) bound 2
  rw [sq_abs, mul_pow] at sq
  rw [projection]
  linarith only [sq, mul_le_mul_of_nonneg_left pinsker (sq_nonneg R)]

#print axioms finite_2048
#print axioms entropy_cost
#print axioms grouped_score
#print axioms visibility
#print axioms matched_budget
#print axioms residual_tv
end Brain

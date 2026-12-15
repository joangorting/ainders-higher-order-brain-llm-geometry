import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith

/-! No spectral assumptions here. Analytic uniqueness upgrades a relation on a short
interval to an identity on the real line. The point at infinity then reads off
a unique dominant coefficient. -/
noncomputable section
namespace FiveProof
open Filter Topology Real

def weight (a b : ℝ) (i : ℕ × ℕ) := (i.1 : ℝ) * a + (i.2 : ℝ) * b

theorem distinguish : Function.Injective (weight 18 (10 + √160)) := by
  rintro ⟨i,j⟩ ⟨l,m⟩ h
  simp only [weight] at h
  by_cases e : j = m
  · subst m
    have hij : (i:ℝ) = l := by linarith
    have : i = l := by exact_mod_cast hij
    rw [this]
  have hi : Irrational (√160) := by norm_num
  have ne : (j:ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
  exfalso
  apply hi.ne_rat ((18 * ((l:ℚ)-i) - 10 * (j-m)) / (j-m))
  push_cast
  apply (eq_div_iff ne).mpr
  linarith

theorem continue_zero {H : ℝ → ℝ} (ha : ∀ x, AnalyticAt ℝ H x)
    {L : ℝ} (hl : 0 < L) (hz : ∀ x, 0 ≤ x → x ≤ L → H x = 0) : ∀ x, H x = 0 := by
  have h : AnalyticOnNhd ℝ H Set.univ := fun x _ => ha x
  have h' : H =ᶠ[𝓝 (L/2)] 0 :=
    Filter.mem_of_superset (Icc_mem_nhds (show (0:ℝ) < L/2 by linarith) (show L/2 < L by linarith))
      fun {x} hx => hz x hx.1 hx.2
  intro x
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) h' (Set.mem_univ x)

theorem analytic_sum {X Y : ℝ → ℝ} (hx : ∀ x, AnalyticAt ℝ X x)
    (hy : ∀ x, AnalyticAt ℝ Y x) (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) (z : ℝ) :
    AnalyticAt ℝ (fun x => ∑ i ∈ A, c i * X x ^ i.1 * Y x ^ i.2) z := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((analyticAt_const.fun_mul ((hx z).fun_pow i.1)).fun_mul ((hy z).fun_pow i.2)).fun_add ih

theorem vanish {a b : ℝ} (h : a < b) :
    Tendsto (fun x : ℝ => exp ((a-b)*x)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h))

theorem rescale (c X Y a b M x : ℝ) (i : ℕ × ℕ) :
    c * X^i.1 * Y^i.2 * exp (-M*x) =
      c * (X * exp (-a*x))^i.1 * (Y * exp (-b*x))^i.2 * exp ((weight a b i-M)*x) := by
  rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  have e : -M*x = (i.1:ℝ)*(-a*x) + (i.2:ℝ)*(-b*x) + (weight a b i-M)*x := by
    unfold weight; ring
  rw [e,exp_add,exp_add]
  ring

theorem independent {X Y : ℝ → ℝ} {a b r s : ℝ}
    (hi : Function.Injective (weight a b))
    (hr : r ≠ 0) (hs : s ≠ 0)
    (hx : Tendsto (fun x => X x * exp (-a*x)) atTop (𝓝 r))
    (hy : Tendsto (fun x => Y x * exp (-b*x)) atTop (𝓝 s))
    (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ)
    (h : ∀ x, ∑ i ∈ A, c i * X x ^ i.1 * Y x ^ i.2 = 0) :
    ∀ i ∈ A, c i = 0 := by
  classical
  by_contra! hne
  obtain ⟨j,hj,hc⟩ := hne
  let B := A.filter (fun i => c i ≠ 0)
  have he : B.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hc⟩⟩
  obtain ⟨m,hm,hmax⟩ := B.exists_max_image (weight a b) he
  let M := weight a b m
  have allzero (x : ℝ) : ∑ i ∈ B, c i * X x ^ i.1 * Y x ^ i.2 * exp (-M*x) = 0 := by
    rw [← Finset.sum_mul,Finset.sum_subset (show B ⊆ A from Finset.filter_subset _ _)
      (fun i hA hn => by
        have hci : c i = 0 := by by_contra e; exact hn (Finset.mem_filter.mpr ⟨hA,e⟩)
        rw [hci,zero_mul,zero_mul]),h,zero_mul]
  have ht : Tendsto (fun x => ∑ i ∈ B, c i * X x ^ i.1 * Y x ^ i.2 * exp (-M*x))
      atTop (𝓝 (∑ i ∈ B, if i = m then c m * r^m.1 * s^m.2 else 0)) := by
    apply tendsto_finsetSum
    intro i hB
    simp only [rescale (c i) _ _ a b M]
    have hlim := ((tendsto_const_nhds (x := c i)).mul (hx.pow i.1)).mul (hy.pow i.2)
    by_cases e : i = m
    · subst i; simpa [M] using hlim
    have lt : weight a b i < M := lt_of_le_of_ne (hmax _ hB) (fun he => e (hi he))
    simp only [e,↓reduceIte]
    simpa only [mul_zero] using hlim.mul (vanish lt)
  simp only [allzero,Finset.sum_ite_eq',hm,↓reduceIte] at ht
  have h0 := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0:ℝ)))
  exact (mul_ne_zero (mul_ne_zero (Finset.mem_filter.mp hm).2 (pow_ne_zero _ hr))
    (pow_ne_zero _ hs)) h0

end FiveProof
#print axioms FiveProof.distinguish
#print axioms FiveProof.continue_zero
#print axioms FiveProof.analytic_sum
#print axioms FiveProof.vanish
#print axioms FiveProof.rescale
#print axioms FiveProof.independent

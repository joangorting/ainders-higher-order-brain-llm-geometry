import Amplify
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP WireTensor RestrictionClass Spectral
open scoped Classical
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

abbrev Query (k : Type u) [Field k] (J : Type) [Fintype J] :=
  {z : RC k J // z ≠ 0} × {d : RestrictionClass k J // d ≠ 0}

theorem old_ne {d : RestrictionClass k J} (hd : d ≠ 0) : embedOldClass d ≠ 0 :=
  fun h => hd (embedOldClass_injective (h.trans (map_zero _).symm))

theorem select (f : Spec k J) (hf : Monotone f) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ g : Spec k J, Monotone g ∧ ∀ z : RC k J, z ≠ 0 →
      ∀ d : RestrictionClass k J, d ≠ 0 →
        g z * price f hf t (hub k J * embedOldClass d) ≤
          g (hub k J * embedOldClass d) * price f hf t z := by
  let w := price f hf t
  let y (i : Query k J) := hub k J * embedOldClass i.2.val
  have yn (i) : y i ≠ 0 := mul_ne_zero hub_ne (old_ne i.2.property)
  let rel (i : Query k J) (g : RC k J → ℝ) :=
    max 1 (g i.1.val * w (y i) / (max 1 (g (y i)) * w i.1.val))
  have hs (g : Spec k J) (hg : Monotone g) (i : Query k J) :
      rel i g = max 1 (g i.1.val * w (y i) / (g (y i) * w i.1.val)) := by
    have e : 1 ≤ g (y i) := by simpa using hg (orderBounds.one_le (yn i))
    unfold rel; rw [max_eq_right e]
  have hw (i : Query k J) : 0 < w i.1.val := price_pos _ _ _ i.1.property
  have hc (i) : Continuous (rel i) := by
    have h : ∀ g : RC k J → ℝ, max 1 (g (y i)) * w i.1.val ≠ 0 := fun _ =>
      (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (hw i)).ne'
    exact continuous_const.max (((continuous_apply _).mul continuous_const).div
      ((continuous_const.max (continuous_apply _)).mul continuous_const) h)
  by_contra bad
  push Not at bad
  have miss : ∀ g ∈ spectrumValues (RC k J), ∃ i, rel i g ≠ 1 := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,d,hd,lt⟩ := bad g hg
    let i : Query k J := (⟨z,hz⟩,⟨d,hd⟩)
    refine ⟨i,?_⟩
    rw [hs g hg]
    exact (lt_max_of_lt_right ((one_lt_div (mul_pos (pos _ hg (yn i)) (hw i))).mpr lt)).ne'
  obtain ⟨s,_,δ,hδ,all⟩ := compact_finite_generator_gap (spectrumValues_isCompact orderBounds)
    rel (fun _ => 1) hc (fun _ => zero_lt_one) (fun _ _ _ => zero_lt_one.trans_le (le_max_left _ _))
    miss ∅
  have : Nonempty s := by
    obtain ⟨i,hi,_⟩ := all f ⟨f,hf,rfl⟩
    exact ⟨⟨i,hi⟩⟩
  let D (i : Query k J) := i.2.val
  let d := ∏ i ∈ s, D i
  let A := hub k J * embedOldClass d
  let b (i : s) := embedOldClass (∏ j ∈ s.erase i.val, D j)
  let x (i : s) := i.val.1.val * b i
  have ha : A ≠ 0 := mul_ne_zero hub_ne (old_ne
    (Finset.prod_ne_zero_iff.mpr fun i _ => i.2.property))
  have hb (i : s) : b i ≠ 0 := old_ne (Finset.prod_ne_zero_iff.mpr fun j _ => j.2.property)
  have he (i : s) : A = y i.val * b i := by
    unfold A y d b
    rw [mul_assoc,← map_mul,← Finset.mul_prod_erase s D i.property]
  apply amplify f hf t ht hu d A rfl ha x (fun i => mul_ne_zero i.val.1.property (hb i)) δ hδ
  intro g hg
  obtain ⟨i,hi,gap⟩ := all g ⟨g,hg,rfl⟩
  have h : 1 + δ ≤ rel i g := by
    rcases gap with h|h
    · simpa using h
    · have h1 : 1 ≤ rel i g := le_max_left _ _
      have h2 := (one_div_le_one_div_of_le zero_lt_one h1)
      linarith
  rw [hs g hg] at h
  have low := (le_div_iff₀ (mul_pos (pos _ hg (yn i)) (hw i))).mp
    ((le_max_iff.mp h).resolve_left (by linarith))
  let a : s := ⟨i,hi⟩
  refine ⟨a,?_⟩
  rw [he a]
  change (1+δ)*g (y i * b a) * w (i.1.val * b a) ≤ g (i.1.val * b a) * w (y i * b a)
  simp only [map_mul]
  linarith only [mul_le_mul_of_nonneg_right low
    (mul_nonneg (pos _ hg (hb a)).le (price_pos f hf t (hb a)).le)]
end AnchorProof
#print axioms AnchorProof.old_ne
#print axioms AnchorProof.select

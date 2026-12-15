import Source62
noncomputable section
namespace Five

theorem matching (x : Net) (h : x.metric) :
    ∃ p : Bias, (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ (∀ y, 0 ≤ mass p y) ∧
      (∑ y, mass p y) = 1 ∧ omega (shannon p) = 0 ∧
      let d := distances (shannon p)
      d.metric ∧ diam d = 1 ∧ tval d = tval x ∧ score d = score x :=
  (sourceRange _ _).mp (upper x h)

theorem branches {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) :
    ceiling t = if t ≤ 1/2 then t/(1+3*t) else
                if t ≤ 4/5 then (2-t)/(8-t) else (4-3*t)/(16-8*t) := by
  have p : 0 < 1+3*t := by linarith
  have q : 0 < 8-t := by linarith
  have r : 0 < 16-8*t := by linarith
  have h : t/(1+3*t) ≤ (2-t)/(8-t) ↔ t ≤ 1/2 := by
    rw [div_le_div_iff₀ p q]
    constructor
    · intro l
      by_contra! e
      nlinarith
    · intro l
      nlinarith
  have k : (2-t)/(8-t) ≤ (4-3*t)/(16-8*t) ↔ t ≤ 4/5 := by
    rw [div_le_div_iff₀ q r]
    constructor
    · intro l
      by_contra! e
      nlinarith
    · intro l
      nlinarith
  unfold ceiling
  split_ifs with u v
  · rw [min_eq_left (k.mpr (by linarith)), min_eq_left (h.mpr u)]
  · rw [min_eq_left (k.mpr v), min_eq_right (not_le.mp (mt h.mp u)).le]
  · have s := (not_le.mp (mt k.mp v)).le
    rw [min_eq_right s,min_eq_right (s.trans (not_le.mp (mt h.mp u)).le)]

theorem maximum {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) :
    ceiling t ≤ 1/5 ∧ (ceiling t = 1/5 ↔ t = 1/2) := by
  have l : ceiling t ≤ t/(1+3*t) := min_le_left _ _
  have r : ceiling t ≤ (2-t)/(8-t) := (min_le_right _ _).trans (min_le_left _ _)
  have g : 1/5 ≤ ceiling t → t = 1/2 := by
    intro w
    have e := (le_div_iff₀ (by linarith : 0 < 1+3*t)).mp (w.trans l)
    have f := (le_div_iff₀ (by linarith : 0 < 8-t)).mp (w.trans r)
    linarith
  have s : t = 1/2 → ceiling t = 1/5 := by
    rintro rfl
    norm_num [ceiling]
  exact ⟨le_of_not_gt (fun e => e.ne (s (g e.le)).symm),fun e => g e.ge,s⟩

#print axioms matching
#print axioms branches
#print axioms maximum
end Five

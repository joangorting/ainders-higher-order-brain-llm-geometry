import Plane
noncomputable section
namespace Six
abbrev Idx := Fin 4
def Rules (d : Idx → Idx → ℝ) : Prop :=
  (∀ i, d i i = 0) ∧ (∀ i j, d i j = d j i) ∧ (∀ i j, 0 ≤ d i j) ∧
  (∀ i j l, d i j ≤ d i l + d l j) ∧
  ∀ i j l n (a b c e : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → a+b = c+e →
      a*b*d i j^2 + c*e*d l n^2 ≤
        a*c*d i l^2 + a*e*d i n^2 + b*c*d j l^2 + b*e*d j n^2

theorem obstruction {d : Idx → Idx → ℝ} (h : Rules d) (i j k l : Idx)
    (nf : ¬Fit (d i j) (d i k) (d i l) (d j k) (d j l) (d k l)) :
    let E := energy (d i j) (d i k) (d i l) (d j k) (d j l) (d k l)
    (∃ a b c e, a+b+c+e=0 ∧ 0 < E a b c e) ∧
    ∀ b c e, 0 ≤ b → 0 ≤ c → 0 ≤ e → E (-b-c-e) b c e ≤ 0 := by
  obtain ⟨_,sym,p,tr,_⟩ := h
  have th (a b c : Idx) : tri (d a b) (d a c) (d b c) :=
    ⟨p b c,by linarith only [tr a b c,sym b c],tr a c b,by linarith only [tr b c a,sym a b]⟩
  intro E
  have g : ¬ ((∃ a b c e, a+b+c+e=0 ∧ 0 < E a b c e) →
      ∃ b c e, 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 < E (-b-c-e) b c e) := by
    intro ht
    exact nf (realize (p i k) (p i l) (p k l) (flatten (p i j) (p i k) (p i l)
      (th i j k) (th i j l) (th i k l) ht))
  push Not at g
  exact g

set_option maxHeartbeats 1500000 in
/-- For either specified pair of labels, one endpoint suffices. -/
theorem normal {d : Idx → Idx → ℝ} (h : Rules d) (i j k l : Idx) :
    Fit (d i j) (d i k) (d i l) (d j k) (d j l) (d k l) ∨
    Fit (d j i) (d j k) (d j l) (d i k) (d i l) (d k l) := by
  have sym := h.2.1
  have box := h.2.2.2.2
  by_contra! hno
  obtain ⟨⟨a,b,c,e,eq,g⟩,A⟩ := obstruction h i j k l hno.1
  have B := (obstruction h j i k l hno.2).2
  have C := (obstruction h k j i l (by
    rw [sym k j,sym k i,sym j i]; exact fun u => hno.1 (swapAC u))).2
  have D := (obstruction h l j k i (by
    rw [sym l j,sym l k,sym l i,sym j i,sym k i]; exact fun u => hno.1 (swapAD u))).2
  unfold energy at A B C D g
  rw [sym j i] at B
  rw [sym k j,sym k i,sym j i] at C
  rw [sym l j,sym l k,sym l i,sym j i,sym k i] at D
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc <;> rcases le_total 0 e with he|he
  · have ea : a=0 := by linarith only [eq,ha,hb,hc,he]
    have eb : b=0 := by linarith only [eq,ha,hb,hc,he]
    have ec : c=0 := by linarith only [eq,ha,hb,hc,he]
    have ee : e=0 := by linarith only [eq,ha,hb,hc,he]
    simp [ea,eb,ec,ee] at g
  · have hh := D b c a hb hc ha
    rw [show e = -b-c-a by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := C b a e hb ha he
    rw [show c = -b-a-e by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := box i j k l a b (-c) (-e) ha hb (neg_nonneg.mpr hc) (neg_nonneg.mpr he) (by linarith only [eq])
    linarith only [g,hh]
  · have hh := B a c e ha hc he
    rw [show b = -a-c-e by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := box i k j l a c (-b) (-e) ha hc (neg_nonneg.mpr hb) (neg_nonneg.mpr he) (by linarith only [eq])
    rw [sym k j] at hh
    linarith only [g,hh]
  · have hh := box i l j k a e (-b) (-c) ha he (neg_nonneg.mpr hb) (neg_nonneg.mpr hc) (by linarith only [eq])
    rw [sym l j,sym l k] at hh
    linarith only [g,hh]
  · have hh := A (-b) (-c) (-e) (neg_nonneg.mpr hb) (neg_nonneg.mpr hc) (neg_nonneg.mpr he)
    rw [show a = -b-c-e by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := A b c e hb hc he
    rw [show a = -b-c-e by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := box j k i l b c (-a) (-e) hb hc (neg_nonneg.mpr ha) (neg_nonneg.mpr he) (by linarith only [eq])
    rw [sym j i,sym k i] at hh
    linarith only [g,hh]
  · have hh := box j l i k b e (-a) (-c) hb he (neg_nonneg.mpr ha) (neg_nonneg.mpr hc) (by linarith only [eq])
    rw [sym j i,sym l i,sym l k] at hh
    linarith only [g,hh]
  · have hh := B (-a) (-c) (-e) (neg_nonneg.mpr ha) (neg_nonneg.mpr hc) (neg_nonneg.mpr he)
    rw [show b = -a-c-e by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := box k l i j c e (-a) (-b) hc he (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (by linarith only [eq])
    rw [sym k i,sym k j,sym l i,sym l j] at hh
    linarith only [g,hh]
  · have hh := C (-b) (-a) (-e) (neg_nonneg.mpr hb) (neg_nonneg.mpr ha) (neg_nonneg.mpr he)
    rw [show c = -b-a-e by linarith only [eq]] at g
    linarith only [g,hh]
  · have hh := D (-b) (-c) (-a) (neg_nonneg.mpr hb) (neg_nonneg.mpr hc) (neg_nonneg.mpr ha)
    rw [show e = -b-c-a by linarith only [eq]] at g
    linarith only [g,hh]
  · have ea : a=0 := by linarith only [eq,ha,hb,hc,he]
    have eb : b=0 := by linarith only [eq,ha,hb,hc,he]
    have ec : c=0 := by linarith only [eq,ha,hb,hc,he]
    have ee : e=0 := by linarith only [eq,ha,hb,hc,he]
    simp [ea,eb,ec,ee] at g
end Six
#print axioms Six.obstruction
#print axioms Six.normal

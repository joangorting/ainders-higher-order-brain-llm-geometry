import Goal62
noncomputable section
namespace Five
set_option maxHeartbeats 900000
def R (x : Net) : Net := ⟨x.e, x.f, x.g, x.a, x.h, x.i, x.b, x.j, x.c, x.d⟩
def S (x : Net) : Net := ⟨x.a, x.e, x.f, x.g, x.b, x.c, x.d, x.h, x.i, x.j⟩
def T (x : Net) : Net := ⟨x.b, x.d, x.a, x.c, x.i, x.e, x.h, x.g, x.j, x.f⟩
def tour (x : Net) := x.a+x.d+x.e+x.h+x.j

def Same (x y : Net) : Prop :=
  (x.metric → y.metric) ∧ diam y = diam x ∧ Q y = Q x
private lemma rotate (x : Net) : Same x (R x) ∧ E (R x) = E x ∧ O (R x) = O x ∧
    tour (R x) = tour x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Net.metric, tri, R, add_comm, and_imp]
    intros
    repeat' first | assumption | constructor
  all_goals dsimp only [R, Q, diam, topGap, tour, E, O]; ac_rfl

private lemma swap (x : Net) : Same x (S x) ∧ E (S x) = O x ∧ O (S x) = E x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Net.metric, tri, S, add_comm, and_imp]
    intros
    repeat' first | assumption | constructor
  all_goals dsimp only [S, Q, diam, topGap, tour, E, O]; ac_rfl

private lemma star (x : Net) : Same x (T x) ∧ E (T x) = O x ∧ O (T x) = E x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Net.metric, tri, T, add_comm, and_imp]
    intros
    repeat' first | assumption | constructor
  all_goals dsimp only [T, Q, diam, topGap, tour, E, O]; ac_rfl

structure Best (x : Net) (p m D q : ℝ) : Prop where
  met : x.metric
  diameter : diam x = D
  quartet : Q x = q
  champion : tour x = p
  other : O x = p-m
  gap : 0 ≤ m

lemma Best.shift {x : Net} {p m D q : ℝ} (h : Best x p m D q) : Best (R x) p m D q :=
  ⟨(rotate x).1.1 h.met, (rotate x).1.2.1.trans h.diameter,
   (rotate x).1.2.2.trans h.quartet, (rotate x).2.2.2.trans h.champion,
   (rotate x).2.2.1.trans h.other, h.gap⟩

private lemma re (x : Net) : E (R x) = E x := (rotate x).2.1
private lemma ro (x : Net) : O (R x) = O x := (rotate x).2.2.1
private lemma oddChoice (x : Net) (hm : x.metric) (ho : E x ≤ O x) :
    ∃ y, Best y (O x) (O x - E x) (diam x) (Q x) := by
  have pick (f : Net → Net) (h : Same x (f x)) (e : O (f x) = E x)
      (w : tour (f x) = O x) : ∃ y, Best y (O x) (O x - E x) (diam x) (Q x) :=
    ⟨f x, h.1 hm, h.2.1, h.2.2, w, by rw [e]; ring, by linarith⟩
  have aux (z : Net) (u : Same x z) (v : E z = E x) (w : tour (S z) = O x) :
      ∃ y, Best y (O x) (O x - E x) (diam x) (Q x) := by
    obtain ⟨⟨a,b,c⟩,_,d⟩ := swap z
    exact pick (fun _ => S z) ⟨a ∘ u.1, b.trans u.2.1, c.trans u.2.2⟩ (d.trans v) w
  have step (z : Net) (u : Same x z) : Same x (R z) :=
    ⟨(rotate z).1.1 ∘ u.1, (rotate z).1.2.1.trans u.2.1, (rotate z).1.2.2.trans u.2.2⟩
  have h0 : Same x x := ⟨id,rfl,rfl⟩
  have h1 := step x h0
  have h2 := step _ h1
  have h3 := step _ h2
  have h4 := step _ h3
  have w : O x ≤ max (tour (S x)) (max (tour (S (R x))) (max (tour (S (R (R x))))
      (max (tour (S (R (R (R x))))) (max (tour (S (R (R (R (R x)))))) (tour (T x)))) )) := by
    apply le_of_eq
    dsimp only [O, tour, S, R, T]
    ac_rfl
  have hS (z : Net) (v : O z = O x) : tour (S z) ≤ O x := by
    rw [← v, ← (swap z).2.1]
    exact le_max_left _ _
  have hT : tour (T x) ≤ O x := by
    rw [← (star x).2.1]
    exact le_max_left _ _
  simp only [le_max_iff] at w
  rcases w with w|w|w|w|w|w
  · exact aux _ h0 rfl (le_antisymm (hS _ rfl) w)
  · apply aux _ h1
    · simp only [re]
    · exact le_antisymm (hS _ (by simp only [ro])) w
  · apply aux _ h2
    · simp only [re]
    · exact le_antisymm (hS _ (by simp only [ro])) w
  · apply aux _ h3
    · simp only [re]
    · exact le_antisymm (hS _ (by simp only [ro])) w
  · apply aux _ h4
    · simp only [re]
    · exact le_antisymm (hS _ (by simp only [ro])) w
  · exact pick T (star x).1 (star x).2.2 (le_antisymm hT w)

theorem orient (x : Net) (hm : x.metric) :
    ∃ y, Best y (peak x) (raw x) (diam x) (Q x) := by
  unfold peak raw
  rcases le_total (E x) (O x) with h|h
  · rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact oddChoice x hm h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    obtain ⟨⟨a,b,c⟩,d,e⟩ := swap x
    have g := oddChoice (S x) (a hm) (by rwa [d,e])
    rwa [b,c,d,e] at g

#print axioms Best.shift
#print axioms orient
end Five

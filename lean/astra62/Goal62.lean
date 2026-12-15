import Mathlib.Tactic

/-! Exact joint range of the two normalized statistics on a five-point metric.
Coordinates are in lexicographic order 01,02,03,04,12,13,14,23,24,34.
The diagonal is zero, and each coordinate is used in both directions. -/
noncomputable section
namespace Five
structure Net where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ

def tri (u v w : ℝ) : Prop := u ≤ v+w ∧ v ≤ u+w ∧ w ≤ u+v
def Net.metric (x : Net) : Prop :=
  (0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ 0 < x.e ∧
   0 < x.f ∧ 0 < x.g ∧ 0 < x.h ∧ 0 < x.i ∧ 0 < x.j) ∧
  tri x.a x.b x.e ∧ tri x.a x.c x.f ∧ tri x.a x.d x.g ∧ tri x.b x.c x.h ∧
  tri x.b x.d x.i ∧ tri x.c x.d x.j ∧ tri x.e x.f x.h ∧ tri x.e x.g x.i ∧
  tri x.f x.g x.j ∧ tri x.h x.i x.j

def diam (x : Net) :=
  max x.a (max x.b (max x.c (max x.d (max x.e
  (max x.f (max x.g (max x.h (max x.i x.j))))))))

/-- Largest matching sum minus the second largest, including ties. -/
def topGap (u v w : ℝ) := max (u-max v w) (max (v-max u w) (w-max u v))
def Q (x : Net) :=
  max (topGap (x.a+x.h) (x.b+x.f) (x.c+x.e))
  (max (topGap (x.e+x.j) (x.f+x.i) (x.g+x.h))
  (max (topGap (x.d+x.h) (x.c+x.i) (x.b+x.j))
  (max (topGap (x.a+x.j) (x.c+x.g) (x.d+x.f))
       (topGap (x.d+x.e) (x.b+x.g) (x.a+x.i)))))

/-- The two parity classes in the order of the Paper 4 tables. -/
def E (x : Net) :=
  max (x.a+x.d+x.e+x.h+x.j) (max (x.a+x.b+x.f+x.i+x.j)
 (max (x.a+x.c+x.g+x.h+x.i) (max (x.b+x.c+x.e+x.g+x.j)
 (max (x.b+x.d+x.f+x.g+x.h) (x.c+x.d+x.e+x.f+x.i)))))
def O (x : Net) :=
  max (x.a+x.c+x.e+x.i+x.j) (max (x.a+x.d+x.f+x.h+x.i)
 (max (x.a+x.b+x.g+x.h+x.j) (max (x.b+x.d+x.e+x.f+x.j)
 (max (x.b+x.c+x.f+x.g+x.i) (x.c+x.d+x.e+x.g+x.h)))))
def peak (x : Net) := max (E x) (O x)
def raw (x : Net) := |E x - O x|
def score (x : Net) := 1 - min (E x) (O x) / peak x
/-- Twice Gromov's four-point delta divided by diameter. -/
def tval (x : Net) := Q x / diam x

def ceiling (t : ℝ) :=
  min (t / (1 + 3*t)) (min ((2-t)/(8-t)) ((4-3*t)/(16-8*t)))
def region (t s : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ ceiling t

/-- Singleton cuts 0,1,2,3 followed by doubleton cuts 02,03,12,13,14,24.
All unspecified weights are zero. -/
structure Weights where
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ
  l : ℝ
  k : ℝ
  r : ℝ
  s : ℝ
  y : ℝ
  b : ℝ
def positive (a : Weights) : Prop :=
  0 ≤ a.u ∧ 0 ≤ a.v ∧ 0 ≤ a.w ∧ 0 ≤ a.z ∧ 0 ≤ a.l ∧
  0 ≤ a.k ∧ 0 ≤ a.r ∧ 0 ≤ a.s ∧ 0 ≤ a.y ∧ 0 ≤ a.b
def cut (a : Weights) : Net :=
  ⟨a.u + a.v + a.l + a.k + a.r + a.s + a.y,
   a.u + a.w + a.k + a.r + a.b,
   a.u + a.z + a.l + a.s,
   a.u + a.l + a.k + a.y + a.b,
   a.v + a.w + a.l + a.s + a.y + a.b,
   a.v + a.z + a.k + a.r + a.y,
   a.v + a.r + a.s + a.b,
   a.w + a.z + a.l + a.k + a.r + a.s + a.b,
   a.w + a.l + a.r + a.y,
   a.z + a.k + a.s + a.y + a.b⟩

def Bounds : Prop := ∀ x : Net, x.metric →
  raw x ≤ 2*Q x ∧ 2*diam x + 3*raw x ≤ peak x ∧
  4*raw x + 2*Q x ≤ peak x ∧ 3*raw x + 2*Q x ≤ 4*diam x ∧
  2*raw x + 3*Q x ≤ 4*diam x

def Upper : Prop := ∀ x : Net, x.metric → region (tval x) (score x)

def Sharp : Prop := ∀ t s : ℝ, region t s ↔
  ∃ a : Weights, positive a ∧ (cut a).metric ∧ diam (cut a) = 1 ∧
    tval (cut a) = t ∧ score (cut a) = s

end Five

import TestGoal65
noncomputable section
namespace Ghost
abbrev T := ZMod 3
abbrev X := Fin 5 → T
abbrev S := Fin 5 → Bool
abbrev State := S × Bool

def twist (b : Bool) (x : T) := if b then -x else x
def phase (s : S) (x : X) := ∑ i, twist (s i) (x i)
def d (s : S) (x : X) : ℝ := if phase s x = 0 then 2 else -1
def c (b : Bool) : ℝ := if b then 1 else -1/2
def u : X → ℝ := fun _ => 1/243
def emit (h : State) (x : X) := (1 + c h.2 * d h.1 x)/243
def K (x y : X) := ∏ i, (if x i = y i then (2:ℝ) else -1)
def mid (x : T) : ℝ := if x = 0 then 0 else if x = 1 then 1 else -1
def bits (b : S) (x : X) := ∏ i, (1 + mid (twist (b i) (x i))) / 2

def Channel : Prop := ∀ (h : State), Bags.law (emit h) ∧
  ∀ i x, (∑ b, emit h (Function.update x i b)) = 1/81

def One : Prop := ∀ (s : S) (x : X),
  (emit (s,true) x + 2 * emit (s,false) x)/3 = u x

def Binary : Prop := ∀ (h : State) (b : S),
  (∑ x, emit h x * bits b x) = 1/32

/-- An arbitrary finite distribution of hidden paths. Conditional on it,
emissions are independent. At most one test can see every coordinate. -/
def Nine : Prop := ∀ (n : ℕ) (p : (Fin n → State) → ℝ), Bags.law p →
  (∀ t x, (∑ h, p h * emit (h t) x) = u x) →
  ∀ (t : Fin n) (g : Fin n → X → ℝ),
  (∀ j, j ≠ t → ∃ i, ∀ x b, g j (Function.update x i b) = g j x) →
  (∑ y : Fin n → X, (∑ h, p h * ∏ j, emit (h j) (y j)) * ∏ j, g j (y j)) =
    ∏ j, ∑ x, u x * g j x

def joint (s : S) (a : ℝ) (x y : X) :=
  a * ((emit (s,true) x * emit (s,true) y +
    2 * emit (s,false) x * emit (s,false) y)/3) + (1-a) * u x * u y

def Lag : Prop := ∀ (s : S) (a : ℝ),
  (∑ x, ∑ y, joint s a x y * K x y) = a

def Power : Prop := ∀ (n : ℕ) (p : (Fin n → X) → ℝ), Bags.law p →
  ∀ a : Fin n → Fin n → ℝ,
  (∀ i j, i ≠ j → (∑ y, p y * K (y i) (y j)) = a i j) →
  (∑ y, p y * (∑ i, ∑ j, K (y i) (y j))) =
    32 * n + ∑ i, ∑ j, if i = j then 0 else a i j
end Ghost

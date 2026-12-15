import MemoryGoal65
noncomputable section
namespace Ghost
def π (w : S → ℝ) (h : State) := w h.1 * (if h.2 then 1/3 else 2/3)
def step (w : S → ℝ) (a : ℝ) (h k : State) :=
  (if k = h then a else 0) + (1-a) * π w k

def iter (w : S → ℝ) (a : ℝ) : ℕ → State → State → ℝ
  | 0 => fun h k => if k = h then 1 else 0
  | n+1 => fun h k => ∑ j, iter w a n h j * step w a j k

def Chain : Prop := ∀ w : S → ℝ, Bags.law w → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
  Bags.law (π w) ∧ (∀ h, Bags.law (step w a h)) ∧
  (∀ k, (∑ h, π w h * step w a h k) = π w k) ∧
  (∀ n h k, iter w a n h k = step w (a^n) h k)

def Two : Prop := ∀ w : S → ℝ, Bags.law w → ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
  ∀ n : ℕ, (∑ x, ∑ y,
    (∑ h, ∑ k, π w h * iter w a n h k * emit h x * emit k y) * K x y) = a^n
end Ghost

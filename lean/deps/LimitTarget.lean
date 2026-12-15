import Target
noncomputable section
namespace TestSix
open OAI.Computability.VPVNP.WireTensor Filter
open scoped Topology
universe u

abbrev Graph := List (Fin 4 × Fin 4)
abbrev Four (k : Type u) := Tensor.{u,0,0} k (Fin 4)
def wires (k : Type u) [Field k] (q : ℕ) : Graph → Four k
  | [] => diagonal (Fin 1)
  | (i,j)::g => tensorProduct (wire i j (Fin q)) (wires k q g)
def flags (k : Type u) [Field k] (q : ℕ) : (m : ℕ) → (Fin m → Graph) → Four k
  | 0, _ => diagonal (Fin 0)
  | m+1, S => directSum (wires k q (S 0)) (flags k q m (fun i => S i.succ))

def LimitLaw (k : Type u) [Field k] : Prop :=
  ∀ (m n : ℕ) (_ : 2 ≤ m) (_ : 2 ≤ n) (S : Fin m → Graph) (T : Fin n → Graph),
  let adj := fun a b => a=b ∨ ∃ j, (a,b) ∈ T j ∨ (b,a) ∈ T j
  (∀ i, ∃ a b, adj 0 a ∧ adj a b ∧ adj b i) →
  let D := {r : ℝ | ∀ d : Fin 4 → Fin 4 → ℝ,
    (∀ i, d i i = 0) → (∀ i j, d i j = d j i) → (∀ i j, 0 ≤ d i j) →
    (∀ i j l, d i j ≤ d i l + d l j) →
    (∀ i j l n (a b c e : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → a+b = c+e →
      a*b*d i j^2 + c*e*d l n^2 ≤
        a*c*d i l^2 + a*e*d i n^2 + b*c*d j l^2 + b*e*d j n^2) →
    ∀ j, ∃ i, r * ((T j).map (fun p => d p.1 p.2)).sum ≤ ((S i).map (fun p => d p.1 p.2)).sum}
  let R := fun q : ℕ => sSup {z : ℝ | ∃ l j : ℕ, 0 < l ∧
    Restricts (tensorPowerFin l (flags k q m S)) (tensorPowerFin j (flags k q n T)) ∧ z = (j:ℝ)/l}
  IsGreatest D (sSup D) ∧ Tendsto R atTop (𝓝 (sSup D))
end TestSix

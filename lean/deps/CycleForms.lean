import FiveGoal
import OAI.Computability.VPVNP.SpectralRelabel
noncomputable section
namespace FiveProof
open C5Spec OAI.Computability.VPVNP.WireTensor
open OAI.LinearAlgebra.SpectralBooks.SiteTensor RectangleSite
universe u

variable {R : Type*} [CommSemiring R]
def tour (w : V → V → R) (a b c d e : V) := w a b * w b c * w c d * w d e * w e a
def even (w : V → V → R) := tour w 0 1 2 3 4 + tour w 0 2 3 1 4 + tour w 1 3 4 2 0 +
  tour w 2 4 0 3 1 + tour w 3 0 1 4 2 + tour w 4 1 2 0 3
def odd (w : V → V → R) := tour w 0 2 4 1 3 + tour w 0 1 3 2 4 + tour w 1 2 4 3 0 +
  tour w 2 3 0 4 1 + tour w 3 4 1 0 2 + tour w 4 0 2 1 3

theorem swap (w : V → V → R) (hs : ∀ i j, w i j = w j i) :
    let v := fun i j => w (Equiv.swap 0 1 i) (Equiv.swap 0 1 j)
    even v = odd w ∧ odd v = even w := by
  have a : Equiv.swap (0:V) 1 0 = 1 := by decide
  have b : Equiv.swap (0:V) 1 1 = 0 := by decide
  have c : Equiv.swap (0:V) 1 2 = 2 := by decide
  have d : Equiv.swap (0:V) 1 3 = 3 := by decide
  have e : Equiv.swap (0:V) 1 4 = 4 := by decide
  dsimp only [even,odd,tour]
  simp only [a,b,c,d,e,hs 1 0,hs 2 0,hs 3 0,hs 4 0,hs 2 1,hs 3 1,hs 4 1,hs 3 2,hs 4 2,hs 4 3]
  constructor <;> ring

set_option maxHeartbeats 1400000 in
theorem collide {J : Type} (w : J → J → R) (hs : ∀ i j, w i j = w j i)
    (p : V → J) (h : ¬ Function.Injective p) :
    even (fun i j => w (p i) (p j)) = odd (fun i j => w (p i) (p j)) := by
  have ex : ∃ i j, i < j ∧ p i = p j := by
    by_contra! hh
    apply h
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => hh j i h e.symm) (le_of_not_gt fun h => hh i j h e)
  obtain ⟨i,j,hij,e⟩ := ex
  dsimp only [even,odd,tour]
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
  all_goals
    first
    | change p 0 = p 1 at e
    | change p 0 = p 2 at e
    | change p 0 = p 3 at e
    | change p 0 = p 4 at e
    | change p 1 = p 2 at e
    | change p 1 = p 3 at e
    | change p 1 = p 4 at e
    | change p 2 = p 3 at e
    | change p 2 = p 4 at e
    | change p 3 = p 4 at e
    rw [e]
    simp only [hs]
    ring

variable {k : Type u} [Field k] {q : ℕ}

theorem forms (μ : Five k → R)
    (ha : ∀ A B, μ (directSum A B) = μ A + μ B)
    (hm : ∀ A B, μ (tensorProduct A B) = μ A * μ B)
    (w : V → V → R) (hw : ∀ i j, μ (wire i j (Fin q)) = w i j) :
    μ (S k q) = even w ∧ μ (T k q) = odd w := by
  simp only [S,T,cycle,ha,hm,hw,even,odd,tour,and_self]

theorem merge (k : Type u) [Field k] (q : ℕ) : Merge k q := by
  intro J _ p hp hn
  let : Nonempty J := ⟨p 0⟩
  let ρ := groupRingHom.{0} (K := k) p hp
  let μ : Five k → TensorClass.{0} J k := fun A => ρ (ofRaw (raw A))
  let w (a b : J) := ofRaw ((Raw.diagonal (Fin 2) k (Fin q)).group ![a,b])
  have hw (i j : V) : μ (wire i j (Fin q)) = w (p i) (p j) := by
    dsimp only [μ]
    rw [wire_class]
    apply ofRaw_eq_iff.mpr
    have e : p ∘ ![i,j] = ![p i,p j] := by funext l; fin_cases l <;> rfl
    simpa only [e] using (Raw.diagonal (Fin 2) k (Fin q)).group_group_equivalent ![i,j] p
  have ha (A B : Five k) : μ (directSum A B) = μ A + μ B := by
    simp only [μ,raw_sum,ofRaw_add,map_add]
  have hm (A B : Five k) : μ (tensorProduct A B) = μ A * μ B :=
    map_mul ρ (ofRaw (raw A)) (ofRaw (raw B))
  obtain ⟨x,y⟩ := forms μ ha hm (fun i j => w (p i) (p j)) hw
  apply ofRaw_eq_iff.mp
  change μ (S k q) = μ (T k q)
  rw [x,y]
  exact collide w (fun a b => ofRaw_eq_iff.mpr (Raw.grouped_wire_symm k (Fin q) a b)) p hn

theorem values (F : SpectralPoint k V) (hq : 0 < q) :
    (F.value (S k q) : ℝ) = even (fun i j => (q:ℝ)^F.wireDistance i j) ∧
    (F.value (T k q) : ℝ) = odd (fun i j => (q:ℝ)^F.wireDistance i j) :=
  forms (fun A => (F.value A : ℝ)) (fun A B => by rw [F.value_directSum,NNReal.coe_add])
    (fun A B => by rw [F.value_tensorProduct,NNReal.coe_mul]) _
    (fun i j => F.value_wire_eq_rpow i j hq)

theorem exchange (F : SpectralPoint k V) (hq : 0 < q) :
    ∃ G : SpectralPoint k V, (G.value (S k q) : ℝ) = F.value (T k q) ∧
      (G.value (T k q) : ℝ) = F.value (S k q) := by
  let G := F.relabel (Equiv.swap (0:V) 1)
  refine ⟨G,?_⟩
  rw [(values G hq).1,(values G hq).2,(values F hq).1,(values F hq).2]
  simp only [G,SpectralPoint.wireDistance_relabel]
  exact swap (fun i j => (q:ℝ)^F.wireDistance i j) (fun i j => by rw [F.wireDistance_comm])
end FiveProof
#print axioms FiveProof.swap
#print axioms FiveProof.collide
#print axioms FiveProof.forms
#print axioms FiveProof.merge
#print axioms FiveProof.values
#print axioms FiveProof.exchange

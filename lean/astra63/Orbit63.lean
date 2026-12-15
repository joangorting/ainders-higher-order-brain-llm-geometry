import Basis63
noncomputable section
namespace Ternary

def cube (g : Table) (b : B) : ℝ := score (basis b) g
def weight (b : B) : ℕ := ∑ i, (b i).toNat
def canonical (b : B) : B := fun i => decide (i.val < weight b)

def same (b c : B) : Prop := ∃ i : I, ∀ j : I, b (shift i j) = c j
instance (b c : B) : Decidable (same b c) := by unfold same; infer_instance

private def neck (b : B) : Prop :=
  (same b (canonical b) ∧ same (b ∘ star) (canonical b ∘ star)) ∨
  (same b (canonical b ∘ star) ∧ same (b ∘ star) (canonical b))
private instance (b : B) : Decidable (neck b) := by unfold neck; infer_instance

set_option maxHeartbeats 1500000 in
private lemma classify (b : B) : neck b := by
  have E : ∀ a c d e f : Bool, neck ![a,c,d,e,f] := by decide
  have h : b = ![b 0, b 1, b 2, b 3, b 4] := by funext i; fin_cases i <;> rfl
  rw [h]
  exact E _ _ _ _ _

def turn (σ : Perm) : Equiv.Perm X where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem cube_perm (g : Table) (b : B) (σ : Perm) :
    cube (reorder g σ) b = cube g (b ∘ σ) := by
  unfold cube score
  refine Fintype.sum_equiv (turn σ) _ _ ?_
  intro x
  change basis b x * g (x ∘ σ) = basis (b ∘ σ) (x ∘ σ) * g (x ∘ σ)
  congr 1
  unfold basis
  exact (Equiv.prod_comp σ _).symm

private lemma eq_rot (g : Table) (h : cyclic g) (b c : B) (e : same b c) :
    cube g b = cube g c := by
  obtain ⟨i,hi⟩ := e
  have E : b ∘ shift i = c := funext hi
  rw [← E, ← cube_perm, show reorder g (shift i) = g from funext (h i)]

private lemma paired (g : Table) (h : cyclic g) (b : B) :
    cube g b + cube g (b ∘ star) = cube g (canonical b) + cube g (canonical b ∘ star) := by
  rcases classify b with ⟨e,f⟩|⟨e,f⟩
  · rw [eq_rot g h _ _ e, eq_rot g h _ _ f]
  · rw [eq_rot g h _ _ e, eq_rot g h _ _ f,add_comm]

theorem expand_score {r : Table} (hr : interaction r) (g : Table) :
    score r g = ∑ b, r (emb b) * cube g b := by
  unfold score
  conv_lhs =>
    arg 2
    ext x
    rw [(coordinates r).mp hr x, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [cube,score,Finset.mul_sum,mul_assoc]

theorem complement : Complement := by
  intro r g hr hg σ
  simp only [expand_score hr,← Finset.sum_add_distrib,← mul_add,cube_perm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have N : weight (b ∘ σ) = weight b := Equiv.sum_comp σ (fun i => (b i).toNat)
  have hc : canonical (b ∘ σ) = canonical b := by unfold canonical; simp only [N]
  change _ * (cube g (b ∘ σ) + cube g ((b ∘ σ) ∘ star)) = _
  rw [paired g hg (b ∘ σ),hc,← paired g hg]

#print axioms cube_perm
#print axioms expand_score
#print axioms complement
end Ternary

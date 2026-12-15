import Moves
noncomputable section
namespace AnchorProof
open scoped Classical
open Function
variable {k : Type*} [Field k] {M J I : Type} [Nontrivial I]
  [Fintype M] [Fintype J] [Fintype I] [Nonempty J]

theorem simple (Z : Sub k (Row M J I))
    (ha : ∀ j (g : M → Auto k I), (∀ m, Safe (g m)) → ∀ x ∈ Z, axis j g x ∈ Z)
    (hb : ∀ p : M ≃ M, ∀ x ∈ Z, block p x ∈ Z) : Z = ⊥ ∨ Z = ⊤ := by
  by_cases hz : Z = ⊥
  · exact Or.inl hz
  rw [Submodule.eq_bot_iff] at hz
  push Not at hz
  obtain ⟨x,hx,he⟩ := hz
  obtain ⟨⟨m,r⟩,hne⟩ := Function.ne_iff.mp he
  change x (m,r) ≠ 0 at hne
  have one (u : J → I) : Pi.single (m,u) (1:k) ∈ Z := by
    let mask (s : Finset J) (p : Row M J I) :=
      if (s.Nonempty → p.1=m) ∧ (∀ j ∈ s, p.2 j = u j)
      then x (p.1,fun j => if j ∈ s then r j else p.2 j) else 0
    have ind (s : Finset J) : mask s ∈ Z := by
      induction s using Finset.induction_on with
      | empty => simpa [mask,Prod.eta] using hx
      | @insert j s hj ih =>
        convert units Z j (ha j) m (u j) (r j) _ ih using 1
        ext ⟨l,a⟩
        by_cases hl : l=m
        · subst l
          have hf : (fun i => if i ∈ insert j s then r i else a i) =
              (fun i => if i ∈ s then r i else update a j (r j) i) := by
            ext i
            by_cases h : i=j <;> simp [h]
          have he' : (∀ i ∈ s, update a j (r j) i = u i) ↔ (∀ i ∈ s, a i=u i) :=
            forall_congr' fun i => forall_congr' fun hi =>
              by rw [update_of_ne (show i ≠ j by rintro rfl; contradiction)]
          simp only [mask,unitOp,hf,he',Finset.forall_mem_insert]
          by_cases h : a j = u j <;> simp [h]
        · simp [hl,mask,unitOp]
    apply (Z.smul_mem_iff hne).mp
    convert ind Finset.univ using 1
    ext ⟨l,a⟩
    simp [Pi.single_apply,mask]; by_cases hl : l=m <;> simp [hl,funext_iff]
  right
  apply Submodule.eq_top_iff'.mpr
  intro y
  have all (p : Row M J I) : (Pi.basisFun k (Row M J I)) p ∈ Z := by
    obtain ⟨l,a⟩ := p
    rw [Pi.basisFun_apply]
    convert hb (Equiv.swap m l) _ (one a) using 1
    ext ⟨b,c⟩
    change _ = (Pi.single (m,a) (1:k) : Row M J I → k) (Equiv.swap m l b,c)
    simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
  rw [← (Pi.basisFun k _).sum_repr y]
  exact Z.sum_mem (fun i _ => Z.smul_mem _ (all i))

end AnchorProof
#print axioms AnchorProof.simple

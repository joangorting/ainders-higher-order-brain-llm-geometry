import Average
noncomputable section
namespace AnchorProof
open Module
open scoped Classical
variable {k : Type*} [Field k] {R : Type} [Fintype R]
abbrev Sub (k : Type*) [Field k] (R : Type) := Space k (R → k)
abbrev Auto (k : Type*) [Field k] (R : Type) := (R → k) ≃ₗ[k] (R → k)
def colors (k : Type*) [Field k] : Set k := {0, 1, -1}
def Safe (g : Auto k R) : Prop := ∀ x : R → k, (∀ r, x r ∈ colors k) → ∀ r, g x r ∈ colors k

theorem finite_safe : Set.Finite {g : Auto k R | Safe g} := by
  let f := fun (g : Auto k R) (i : R) => g (Pi.single i (1:k))
  have hi : Function.Injective f := by
    intro g h e
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun k R).ext
    intro i
    rw [Pi.basisFun_apply]
    exact congrFun e i
  apply Set.Finite.of_finite_image _ hi.injOn
  have hc : (colors k).Finite := by unfold colors; simp
  have hh : Set.Finite {x : R → k | ∀ i, x i ∈ colors k} := Set.Finite.pi' (fun _ => hc)
  apply (show Set.Finite {p : R → R → k | ∀ i j, p i j ∈ colors k} from
    Set.Finite.pi' (fun _ => hh)).subset
  rintro _ ⟨g,hg,rfl⟩ i
  apply hg
  intro j
  simp only [Pi.single_apply]
  split <;> simp [colors]

theorem repair (C : ℕ → Sub k R → Prop) (start : C 0 ⊤)
    (join : ∀ n U W, C n U → C 1 W → C (n+1) (U ⊓ W))
    (W : Sub k R) (hw : C 1 W) (hs : 2 * finrank k W ≤ Fintype.card R)
    (irr : ∀ Z : Sub k R, (∀ g : Auto k R, Safe g →
      (∀ U, C 1 U → C 1 (U.map g.toLinearMap)) → ∀ x ∈ Z, g x ∈ Z) → Z = ⊥ ∨ Z = ⊤)
    (n : ℕ) (hn : Fintype.card R < 2 ^ n) : C n ⊥ := by
  let orbit := {U : Sub k R | C 1 U ∧ ∃ g : Auto k R, Safe g ∧ W.map g.toLinearMap = U}
  have fin : orbit.Finite := by
    apply (finite_safe.image (fun g : Auto k R => W.map g.toLinearMap)).subset
    rintro U ⟨_,g,hg,rfl⟩
    exact ⟨g,hg,rfl⟩
  let S := fin.toFinset
  have mem (U : Sub k R) : U ∈ S ↔ U ∈ orbit := fin.mem_toFinset
  have ne : S.Nonempty := ⟨W,(mem _).mpr ⟨hw,LinearEquiv.refl k _,fun _ h => h,Submodule.map_id _⟩⟩
  have small (U : Sub k R) (hu : U ∈ S) : 2 * dim U ≤ (finrank k (R → k) : ℤ) := by
    obtain ⟨_,g,_,rfl⟩ := (mem _).mp hu
    unfold dim
    rw [g.finrank_map_eq,Module.finrank_pi]
    exact_mod_cast hs
  have step (U : Sub k R) : ∃ Z : Sub k R, C 1 Z ∧ 2 * finrank k ↥(U ⊓ Z) ≤ finrank k U := by
    have help (Z : Sub k R) (hz : ∀ g : Auto k R, (∀ A ∈ S, A.map g.toLinearMap ∈ S) →
        ∀ x ∈ Z, g x ∈ Z) : Z = ⊥ ∨ Z = ⊤ := by
      apply irr
      intro g hs' hC
      apply hz
      intro A hA
      obtain ⟨ha,f,hf,rfl⟩ := (mem _).mp hA
      refine (mem _).mpr ⟨hC _ ha,f.trans g,fun x hx => hs' _ (hf x hx),?_⟩
      exact (Submodule.map_comp f.toLinearMap g.toLinearMap W)
    obtain ⟨Z,hz,he⟩ := halves S ne small help U
    unfold dim at he
    exact ⟨Z,((mem _).mp hz).1,by exact_mod_cast he⟩
  have run (m : ℕ) : ∃ U, C m U ∧ 2^m * finrank k U ≤ Fintype.card R := by
    induction m with
    | zero => exact ⟨⊤,start,by simp⟩
    | succ m ih =>
      obtain ⟨U,hu,le⟩ := ih
      obtain ⟨Z,hz,h⟩ := step U
      exact ⟨_,join m U Z hu hz,by rw [pow_succ,mul_assoc]; exact (Nat.mul_le_mul_left _ h).trans le⟩
  obtain ⟨U,hu,h⟩ := run n
  have he : finrank k U = 0 := by
    by_contra! hp
    exact hn.not_ge ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp)).trans h)
  rwa [Submodule.finrank_eq_zero.mp he] at hu
end AnchorProof
#print axioms AnchorProof.finite_safe
#print axioms AnchorProof.repair

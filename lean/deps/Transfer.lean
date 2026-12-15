import Columns
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor RestrictionClass Function
open scoped Classical
universe u
variable {k : Type u} [Field k] {R M J I : Type} {B : J → Type}
  [Fintype M] [Fintype I] [Fintype J] [∀ j, Fintype (B j)]
abbrev Leaf (M I : Type) {J : Type} (B : J → Type) (j : J) := M × I × B j
def network (M I : Type) (D : Tensor.{u,0,0} k J) :
    Col k (Row M J I) (Leaf M I D.Basis) :=
  fun x r => if (∀ j, (x j).1=r.1) ∧ r.2 = fun j => (x j).2.1
    then D.coeff (fun j => (x j).2.2) else 0

omit [Fintype M] [Fintype I] in
theorem leaf (T : Col k R B) (j : J) [Fintype I] (w : B j → I → k) (v : B j → I → B j) :
    ∃ L, ∀ x, act L T x = ∑ i, w (x j) i • T (update x j (v (x j) i)) := by
  let L (l : J) (a b : B l) : k := if e : l = j then
    ∑ i, w (e ▸ a) i * if v (e ▸ a) i = (e ▸ b) then 1 else 0
    else if a=b then 1 else 0
  refine ⟨L,fun x => ?_⟩
  have eq (y : ∀ l, B l) : (∏ l, L l (x l) (y l)) = ∑ i, w (x j) i *
      (∏ l, if update x j (v (x j) i) l = y l then 1 else 0) := by
    rw [Fintype.prod_eq_mul_prod_compl j]
    simp only [L,dite_eq_left rfl,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.prod_eq_mul_prod_compl j,update_self,mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro l hl
    have ne : l ≠ j := by simpa using hl
    simp [ne]
  simp only [act,eq,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Fintype.prod_boole,← funext_iff,mul_ite,ite_smul]

variable (D : Tensor.{u,0,0} k J)
theorem axis_transfer (j : J) (g : M → Auto k I) :
    ∃ L, ∀ x, axis j g (act L (network M I D) x) = network M I D x := by
  let w (a : Leaf M I D.Basis j) (i : I) := LinearMap.toMatrix' (g a.1).symm.toLinearMap i a.2.1
  let v (a : Leaf M I D.Basis j) (i : I) : Leaf M I D.Basis j := (a.1,i,a.2.2)
  obtain ⟨L,hL⟩ := leaf (network M I D) j w v
  refine ⟨L,fun x => ?_⟩
  have eq : act L (network M I D) x = axisMap j (fun m => (g m).symm) (network M I D x) := by
    rw [hL]
    ext ⟨m,r⟩
    let a := fun l => (x l).2.1
    let b := fun l => (x l).2.2
    have one (i : I) (l : J) : (update x j (v (x j) i) l).1 = (x l).1 := by
      by_cases h : l=j; · subst l; simp [v];
      simp [h,v]
    have two (i : I) : (fun l => (update x j (v (x j) i) l).2.2) = b := by
      funext l; by_cases h : l=j; · subst l; simp [v,b]
      simp [h,v,b]
    have three (i : I) : (fun l => (update x j (v (x j) i) l).2.1) = update a j i := by
      funext l; by_cases h : l=j; · subst l; simp [v];
      simp [h,v,a]
    change _ = (g m).symm (fun i => network M I D x (m,update r j i)) (r j)
    rw [← LinearEquiv.coe_coe,← LinearMap.toMatrix'_mulVec]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,network,one,two,three,
      Matrix.mulVec,dotProduct]
    by_cases h : ∀ l, (x l).1=m
    · have h₁ (i : I) : r = update a j i ↔ i = r j ∧ update r j (a j) = a := by
        constructor
        · intro e; rw [e]; simp
        · rintro ⟨rfl,e⟩
          conv_rhs => rw [← e,update_idem,update_eq_self]
      have h₂ (i : I) : update r j i = a ↔ i = a j ∧ update r j (a j) = a := by
        constructor
        · intro e; rw [← e,update_self]; simp
        · rintro ⟨rfl,e⟩; exact e
      change (∑ i, w (x j) i * (if (∀ l, (x l).1=m) ∧ r=update a j i then D.coeff b else 0)) =
        ∑ i, _ * (if (∀ l, (x l).1=m) ∧ update r j i = a then D.coeff b else 0)
      rw [Finset.sum_eq_single (r j), Finset.sum_eq_single (a j)]
      · simp only [h₁ (r j)]; simp [w,h,a]
      · intro i _ ne
        rw [ite_eq_right (fun e => ne ((h₂ i).mp e.2).1),mul_zero]
      · simp
      · intro i _ ne
        rw [ite_eq_right (fun e => ne ((h₁ i).mp e.2).1),mul_zero]
      · simp
    · simp [h]
  rw [eq]
  exact undo j _ _ (fun m => (g m).apply_symm_apply) _

theorem block_transfer (p : M ≃ M) :
    ∃ L, ∀ x, block p (act L (network M I D) x) = network M I D x := by
  let f (j : J) (x : Leaf M I D.Basis j) : Leaf M I D.Basis j := (p x.1,x.2)
  let L (j : J) (a b : Leaf M I D.Basis j) : k := if f j a=b then 1 else 0
  refine ⟨L,fun x => ?_⟩
  have eq : act L (network M I D) x = network M I D (fun j => f j (x j)) := by
    simp [act,L,Fintype.prod_boole,← funext_iff,ite_smul]
  rw [eq]
  ext ⟨m,r⟩
  change network M I D _ (p m,r) = network M I D x (m,r)
  simp [network,f]

theorem remove [Nonempty J] [Nontrivial I] (X Y : RC k J) (n : ℕ)
    (h : ofTensor (pack (network M I D)) ≤ X + Y)
    (small : 2 * flatteningRankHom none Y ≤ Fintype.card (Row M J I))
    (size : Fintype.card (Row M J I) < 2 ^ n) :
    ofTensor (pack (network M I D)) ≤ (n : RC k J) * X := by
  let T := network M I D
  obtain ⟨W,hw,hs⟩ := first T X Y h
  have c : Can T X n ⊥ := by
    refine repair (Can T X) (init T X) (joinCan T X) W hw ((Nat.mul_le_mul_left 2 hs).trans small) ?_ n size
    intro Z hz
    apply simple
    · intro j g hg
      obtain ⟨L,hl⟩ := axis_transfer D j g
      exact hz _ (fun x hx r => hg r.1 _ (fun _ => hx _) _) (moved T X _ L hl)
    · intro p
      obtain ⟨L,hl⟩ := block_transfer (I := I) D p
      exact hz _ (fun _ hx _ => hx _) (moved T X _ L hl)
  obtain ⟨A,ha,e⟩ := c
  have et : T = A := funext fun x => sub_eq_zero.mp (e x)
  rw [← et] at ha; exact ha
end AnchorProof
#print axioms AnchorProof.leaf
#print axioms AnchorProof.axis_transfer
#print axioms AnchorProof.block_transfer
#print axioms AnchorProof.remove

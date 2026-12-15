import Cover
noncomputable section
namespace AnchorProof
open scoped Classical
open Function
variable {k : Type*} [Field k] {M J I : Type}
abbrev Row (M J I : Type) := M × (J → I)
def block (p : M ≃ M) : Auto k (Row M J I) :=
  LinearEquiv.funCongrLeft k k (p.prodCongr (Equiv.refl _))

def axisMap (j : J) (g : M → Auto k I) :
    (Row M J I → k) →ₗ[k] (Row M J I → k) where
  toFun x r := g r.1 (fun i => x (r.1, update r.2 j i)) (r.2 j)
  map_add' x y := by funext r; exact congrFun (map_add (g r.1)
    (fun i => x (r.1, update r.2 j i)) (fun i => y (r.1, update r.2 j i))) _
  map_smul' c x := by funext r; exact congrFun (map_smul (g r.1) c
    (fun i => x (r.1, update r.2 j i))) _

theorem undo (j : J) (g h : M → Auto k I) (e : ∀ m x, h m (g m x) = x)
    (x : Row M J I → k) : axisMap j h (axisMap j g x) = x := by
  ext ⟨m,r⟩
  change h m (fun i => g m (fun l => x (m,update (update r j i) j l)) (update r j i j)) (r j) = _
  simp only [update_idem,update_self,e,update_eq_self]

def axis (j : J) (g : M → Auto k I) : Auto k (Row M J I) :=
  { axisMap j g with
    invFun := axisMap j (fun m => (g m).symm)
    left_inv := undo _ _ _ (fun m => (g m).symm_apply_apply)
    right_inv := undo _ _ _ (fun m => (g m).apply_symm_apply) }

def shear (a b : I) (h : a ≠ b) : Auto k I :=
  let f : (I → k) →ₗ[k] I → k := {
    toFun x i := if i=a then x b - x a else x i
    map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> ring
    map_smul' c x := by ext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split <;> ring }
  LinearEquiv.ofInvolutive f (by
    intro x; ext i; by_cases e : i=a <;> simp [f,e,h.symm])

def signAt (a : I) : Auto k I :=
  let f : (I → k) →ₗ[k] I → k := {
    toFun x i := if i=a then -x i else x i
    map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> ring
    map_smul' c x := by ext i; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; split <;> ring }
  LinearEquiv.ofInvolutive f (by intro x; ext i; by_cases e : i=a <;> simp [f,e])

def unitOp (m : M) (j : J) (a b : I) (x : Row M J I → k) (r : Row M J I) : k :=
  if r.1=m ∧ r.2 j=a then x (m,update r.2 j b) else 0

variable [Nontrivial I]
theorem units (Z : Sub k (Row M J I)) (j : J)
    (hz : ∀ g : M → Auto k I, (∀ m, Safe (g m)) → ∀ x ∈ Z, axis j g x ∈ Z)
    (m : M) (a b : I) (x : Row M J I → k) (hx : x ∈ Z) : unitOp m j a b x ∈ Z := by
  have move (g : Auto k I) (hg : Safe g) (y : Row M J I → k) (hy : y ∈ Z) :
      (fun r : Row M J I => if r.1=m then g (fun i => y (m,update r.2 j i)) (r.2 j) else y r) ∈ Z := by
    convert hz (fun l => if l=m then g else LinearEquiv.refl k _)
      (by intro l; split; exact hg; exact fun _ h => h) y hy using 1
    ext ⟨l,r⟩
    change (if l=m then _ else _) = (if l=m then g else LinearEquiv.refl k _)
      (fun i => y (l,update r j i)) (r j)
    by_cases h : l=m <;> simp [h]
  by_cases h : (2:k) = 0
  · have off (c d : I) (e : c ≠ d) (y : Row M J I → k) (hy : y ∈ Z) :
        unitOp m j c d y ∈ Z := by
      have neg (t : k) : -t = t := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,h,zero_mul])
      have safe : Safe (shear (k := k) c d e) := by
        intro z hz' i
        change (if i=c then z d - z c else z i) ∈ colors k
        split
        · have u := hz' c
          have v := hz' d
          simp [colors,neg] at u v ⊢
          rcases u with u|u <;> rcases v with v|v <;> simp [u,v,neg]
        · exact hz' i
      convert Z.sub_mem (move _ safe y hy) hy using 1
      ext ⟨l,r⟩
      change _ = (if l=m then (if r j=c then y (m,update r j d)-y (m,update r j c)
        else y (m,update r j (r j))) else y (l,r)) - y (l,r)
      by_cases hl : l=m
      · subst l
        by_cases he : r j=c
        · subst c; simp [unitOp,sub_eq_add_neg,neg,add_assoc,← two_mul,h]
        · simp [unitOp,he]
      · simp [unitOp,hl]
    by_cases e : a=b
    · subst b
      obtain ⟨d,hd⟩ := exists_ne a
      convert off a d hd.symm _ (off d a hd _ hx) using 1
      ext ⟨l,r⟩
      by_cases hl : l=m <;> by_cases hr : r j=a <;> simp [unitOp,hl,hr]
    exact off a b e _ hx
  have safe : Safe (signAt (k := k) a) := by
    intro z hz' i
    change (if i=a then -z i else z i) ∈ colors k
    have hh := hz' i
    split
    · simp [colors] at hh ⊢; rcases hh with t|t|t <;> simp [t]
    exact hh
  have pm := move (LinearEquiv.funCongrLeft k k (Equiv.swap a b)) (fun _ h' _ => h' _) x hx
  apply (Z.smul_mem_iff h).mp
  convert Z.sub_mem pm (move _ safe _ pm) using 1
  ext ⟨l,r⟩
  by_cases hl : l=m
  · subst l
    by_cases hr : r j=a
    · subst a
      simp [signAt,unitOp,LinearEquiv.ofInvolutive,LinearEquiv.funCongrLeft, two_mul]
    · simp [signAt,unitOp,hr,LinearEquiv.ofInvolutive]
  · simp [hl,unitOp]
end AnchorProof
#print axioms AnchorProof.undo
#print axioms AnchorProof.units

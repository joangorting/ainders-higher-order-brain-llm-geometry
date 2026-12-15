import Simple
import OAI.Computability.VPVNP.TensorSpectralComparison
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor RestrictionClass Module
open scoped Classical
universe u
variable {k : Type u} [Field k] {R J : Type} {B : J → Type}
abbrev Col (k : Type u) (R : Type) {J : Type} (B : J → Type) := ((j : J) → B j) → R → k
def format (R : Type) {J : Type} (B : J → Type) : Option J → Type
  | none => R
  | some j => B j
variable [Fintype R] [∀ j, Fintype (B j)]
def pack (T : Col k R B) : Tensor.{u,0,0} k (Option J) where
  Basis := format R B
  finiteBasis
  | none => inferInstanceAs (Fintype R)
  | some j => inferInstanceAs (Fintype (B j))
  coeff x := T (fun j => x (some j)) (x none)

variable [Fintype J]
abbrev RC (k : Type u) [Field k] (J : Type) [Fintype J] := RestrictionClass k (Option J)
def act (L : ∀ j, B j → B j → k) (T : Col k R B) : Col k R B :=
  fun x => ∑ y, (∏ j, L j (x j) (y j)) • T y

theorem transform (T : Col k R B) (P : (R → k) →ₗ[k] (R → k))
    (L : ∀ j, B j → B j → k) :
    ofTensor (pack (fun x => P (act L T x) : Col k R B)) ≤ ofTensor (pack T) := by
  let A : ∀ j, format R B j → format R B j → k
    | none => fun i j => LinearMap.toMatrix' P i j
    | some j => L j
  apply (ofTensor_le_iff _ _).mpr
  refine ⟨A,?_⟩
  ext x
  let : ∀ j, Fintype (format R B j) := (pack T).finiteBasis
  let : DecidableEq (Option J) := fun a b => Classical.propDecidable (a=b)
  let f (z : ∀ j, format R B j) := (∏ j, A j (x j) (z j)) * T (fun j => z (some j)) (z none)
  change ∑ z, f z = P (act L T (fun j => x (some j))) (x none)
  rw [← (Equiv.piOptionEquivProd (β := format R B)).symm.sum_comp f,Fintype.sum_prod_type,
    ← LinearMap.toMatrix'_mulVec]
  simp only [Matrix.mulVec,dotProduct,act,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  unfold f
  rw [Fintype.prod_option,mul_assoc]
  rfl

theorem central (T : Col k R B) (P : (R → k) →ₗ[k] (R → k)) :
    ofTensor (pack (fun x => P (T x) : Col k R B)) ≤ ofTensor (pack T) := by
  let L (j : J) (a b : B j) : k := if a=b then 1 else 0
  have he : act L T = T := by
    funext x
    simp [act,L,Fintype.prod_boole,← funext_iff,ite_smul]
  simpa only [he] using transform T P L

theorem add_col (T U : Col k R B) :
    ofTensor (pack (T + U)) ≤ ofTensor (pack T) + ofTensor (pack U) :=
  directSum_restricts_add (pack T).coeff (pack U).coeff

def Can (T : Col k R B) (X : RC k J) (n : ℕ) (U : Sub k R) : Prop :=
  ∃ A : Col k R B, ofTensor (pack A) ≤ (n : RC k J) * X ∧ ∀ x, T x - A x ∈ U

theorem init (T : Col k R B) (X : RC k J) : Can T X 0 ⊤ := by
  refine ⟨0,?_,fun _ => trivial⟩
  rw [Nat.cast_zero,zero_mul, (ofTensor_eq_zero_iff _).mpr (by rfl)]

theorem joinCan (T : Col k R B) (X : RC k J) (n : ℕ) (U W : Sub k R)
    (hu : Can T X n U) (hw : Can T X 1 W) : Can T X (n+1) (U ⊓ W) := by
  obtain ⟨A,ha,ea⟩ := hu
  obtain ⟨D,hd,ed⟩ := hw
  obtain ⟨P,hp,he⟩ := splitter U W
  let Q := LinearMap.id (R := k) (M := R → k) - P
  refine ⟨(fun x => P (A x) : Col k R B) + (fun x => Q (D x) : Col k R B),?_,?_⟩
  · rw [Nat.cast_add,add_mul]
    exact (add_col _ _).trans (orderBounds.add_mono ((central A P).trans ha) ((central D Q).trans hd))
  intro x
  have h := he _ (ed x)
  rw [map_sub] at h
  convert hp _ (ea x) using 1
  simp only [Pi.add_apply,Q,LinearMap.sub_apply, LinearMap.id_apply,map_sub]
  rw [show P (D x) = P (T x) - (T x - D x) by rw [← h,sub_sub_cancel]]
  abel

theorem moved (T : Col k R B) (X : RC k J) (g : Auto k R)
    (L : ∀ j, B j → B j → k) (hg : ∀ x, g (act L T x) = T x)
    (U : Sub k R) (hu : Can T X 1 U) : Can T X 1 (U.map g.toLinearMap) := by
  obtain ⟨A,ha,ea⟩ := hu
  refine ⟨_,(transform A g.toLinearMap L).trans ha,fun x => ?_⟩
  refine ⟨act L T x - act L A x,?_,by rw [map_sub]; exact congrArg (· - g (act L A x)) (hg x)⟩
  rw [act,act,← Finset.sum_sub_distrib]
  exact U.sum_mem (fun y _ => by rw [← smul_sub]; exact U.smul_mem _ (ea y))

theorem first [Nonempty J] (T : Col k R B) (X Y : RC k J) (le : ofTensor (pack T) ≤ X + Y) :
    ∃ W, Can T X 1 W ∧ finrank k W ≤ flatteningRankHom none Y := by
  obtain ⟨A,rfl⟩ := ofTensor_surjective X
  obtain ⟨D,rfl⟩ := ofTensor_surjective Y
  obtain ⟨L,h⟩ := (ofTensor_le_iff (pack T) (directSum A D)).mp le
  let a := applyLocal (C := format R B) (fun j c b => L j c (.inl b)) A.coeff
  let b := applyLocal (C := format R B) (fun j c i => L j c (.inr i)) D.coeff
  let C : Col k R B := fun y i => a (withCenter (B := format R B) i y)
  let E : Col k R B := fun y i => b (withCenter (B := format R B) i y)
  have he (z : ∀ j, format R B j) : withCenter (B := format R B) (z none) (fun j => z (some j)) = z :=
    by funext j; cases j <;> rfl
  have ha : ofTensor (pack C) ≤ ofTensor A := by
    refine ⟨(fun j c i => L j c (.inl i)),?_⟩
    funext z
    exact congrArg a (he z).symm
  have hb : ofTensor (pack E) ≤ ofTensor D := by
    refine ⟨(fun j c i => L j c (.inr i)),?_⟩
    funext z
    exact congrArg b (he z).symm
  let : DecidableEq (Option J) := fun a b => Classical.propDecidable (a=b)
  have hr := flatteningRankHom_monotone none hb
  rw [flatteningRankHom_ofTensor,Matrix.rank_eq_finrank_span_cols] at hr
  refine ⟨_,⟨C,by simpa using ha,?_⟩,hr⟩
  intro x
  have h := (applyLocal_directSum (C := format R B) A D L).symm.trans h
  have eq : T x - C x = E x := sub_eq_iff_eq_add'.mpr
    (funext fun i => (congrFun h (withCenter (B := format R B) i x)).symm)
  rw [eq]
  refine Submodule.subset_span (R := k) (s := Set.range (flattening none (pack E)).col) ?_
  let y (j : {j : Option J // j ≠ none}) : (pack T).Basis j :=
    match j with
    | ⟨some l,_⟩ => x l
  refine ⟨y,?_⟩
  funext i
  change (pack E).coeff (joinBasis none i y) = _
  have ej : joinBasis (B := format R B) none i y = withCenter (B := format R B) i x := by
    funext j
    cases j with
    | none => exact joinBasis_self _ _ _
    | some j => exact joinBasis_other none i y ⟨some j,by simp⟩
  exact congrArg (pack E).coeff ej
end AnchorProof
#print axioms AnchorProof.transform
#print axioms AnchorProof.central
#print axioms AnchorProof.add_col
#print axioms AnchorProof.init
#print axioms AnchorProof.joinCan
#print axioms AnchorProof.moved
#print axioms AnchorProof.first

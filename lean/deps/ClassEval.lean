import Separate
import AlgebraGoal

noncomputable section
namespace FiveProof
open C5Spec RectangleSite OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Computability.VPVNP.WireTensor
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

def coord (A : Raw.{0} J k) : Tensor.{u,0,0} k J := ⟨A.Leg,A.finiteLeg,A.coeff⟩

def price (F : SpectralPoint k J) : TensorClass.{0} J k →+* ℝ where
  toFun := Quotient.lift (fun A => (F.value (coord A) : ℝ)) fun A B h => by
    have e : ofRaw A = ofRaw B := ofRaw_eq_iff.mpr h
    exact congrArg (fun y : NNReal => (y : ℝ)) (F.value_eq_of_mutual
      ⟨(order_iff (coord A) (coord B)).mpr e.ge,(order_iff (coord B) (coord A)).mpr e.le⟩)
  map_zero' := by
    change (F.value (coord (Raw.zero J k)) : ℝ) = 0
    rw [F.value_zero _ rfl,NNReal.coe_zero]
  map_one' := by
    change (F.value unit : ℝ) = 1
    rw [F.value_unit,NNReal.coe_one]
  map_mul' := by
    intro x y
    induction x using Quotient.inductionOn with | _ A =>
      induction y using Quotient.inductionOn with | _ B =>
        change (F.value (tensorProduct (coord A) (coord B)) : ℝ) = _
        rw [F.value_tensorProduct,NNReal.coe_mul]
        rfl
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with | _ A =>
      induction y using Quotient.inductionOn with | _ B =>
        change (F.value (coord (A.add B)) : ℝ) = _
        have e : A.add B = raw (directSum (coord A) (coord B)) := (raw_sum (coord A) (coord B)).symm
        rw [e]
        change (F.value (directSum (coord A) (coord B)) : ℝ) = _
        rw [F.value_directSum,NNReal.coe_add]
        rfl

theorem price_raw (F : SpectralPoint k J) (A : Tensor.{u,0,0} k J) :
    price F (ofRaw (raw A)) = (F.value A : ℝ) := rfl

theorem free (k : Type u) [Field k] (q : ℕ) (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    (hq : 2 ≤ q) : Free k q := by
  intro A c d
  constructor
  · intro h
    have same := dense k q hp hq A (fun ij => (c ij : ℝ) - d ij) (by
      intro F
      have hh := congrArg (price F) h
      simp only [build,map_sum,map_mul,map_natCast,map_pow,price_raw] at hh
      simp only [sub_mul,Finset.sum_sub_distrib,hh,sub_self])
    intro ij hij
    exact_mod_cast sub_eq_zero.mp (same ij hij)
  · intro h
    exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem eval_group {q : ℕ} (p : V → J) (hp : Function.Surjective p)
    (F : SpectralPoint k J) (hq : 0 < q) :
    price F (groupClass p (ofRaw (raw (S k q)))) =
      even (fun i j => (q:ℝ)^F.wireDistance (p i) (p j)) := by
  let ρ := (price F).comp (groupRingHom.{0} (K := k) p hp)
  let μ : Five k → ℝ := fun A => ρ (ofRaw (raw A))
  have hw (i j : V) : μ (wire i j (Fin q)) = (q:ℝ)^F.wireDistance (p i) (p j) := by
    have e : p ∘ ![i,j] = ![p i,p j] := by funext l; fin_cases l <;> rfl
    have hu := ofRaw_eq_iff.mpr ((Raw.diagonal (Fin 2) k (Fin q)).group_group_equivalent ![i,j] p)
    change price F (groupClass p (ofRaw (raw (wire i j (Fin q))))) = _
    rw [wire_class,groupClass_ofRaw,hu,e,← wire_class,price_raw,F.value_wire_eq_rpow _ _ hq]
  have ha (A B : Five k) : μ (directSum A B) = μ A + μ B := by
    simp only [μ,raw_sum,ofRaw_add,map_add]
  have hm (A B : Five k) : μ (tensorProduct A B) = μ A * μ B :=
    map_mul ρ (ofRaw (raw A)) (ofRaw (raw B))
  exact (forms μ ha hm (fun i j => (q:ℝ)^F.wireDistance (p i) (p j)) hw).1

def triple : V → Fin 3 := ![0,0,1,1,2]
theorem onto : Function.Surjective triple := by
  intro i
  fin_cases i
  exacts [⟨0,rfl⟩,⟨2,rfl⟩,⟨4,rfl⟩]
theorem proper : ¬Function.Injective triple :=
  fun h => (by decide : (0:V) ≠ 1) (h (show triple 0 = triple 1 by rfl))

def z (q : ℕ) (t : ℝ) : ℝ := 3 * (q:ℝ)^2 + 3 * (q:ℝ)^(4-2*t)

theorem triple_value (k : Type u) [Field k] {q : ℕ} (hq : 2 ≤ q)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ F : SpectralPoint k (Fin 3),
      price F (groupClass triple (ofRaw (raw (S k q)))) = z q t := by
  obtain ⟨F,hF⟩ := AnchorProof.interpolate (flatteningPoint (k := k) (0:Fin 3)) 2 t ht.1 ht.2
  have hn : 0 < q := by omega
  have h : 0 < (q:ℝ) := by exact_mod_cast hn
  have a : F.wireDistance 0 1 = 1-t := by
    rw [hF 0 1 (by decide),flatteningPoint_wireDistance]; norm_num
  have b : F.wireDistance 0 2 = 1 := by
    rw [hF 0 2 (by decide),flatteningPoint_wireDistance]; norm_num
  have d : F.wireDistance 1 2 = t := by
    rw [hF 1 2 (by decide),flatteningPoint_wireDistance]; norm_num
  refine ⟨F,?_⟩
  rw [eval_group triple onto F hn]
  have t0 : triple 0 = 0 := rfl
  have t1 : triple 1 = 0 := rfl
  have t2 : triple 2 = 1 := rfl
  have t3 : triple 3 = 1 := rfl
  have t4 : triple 4 = 2 := rfl
  simp only [even,tour,t0,t1,t2,t3,t4,F.wireDistance_self,F.wireDistance_comm 1 0,
    F.wireDistance_comm 2 0,F.wireDistance_comm 2 1,a,b,d,← Real.rpow_add h,z]
  rw [← Real.rpow_natCast (q:ℝ) 2]
  push_cast
  ring_nf

end FiveProof
#print axioms FiveProof.price_raw
#print axioms FiveProof.free
#print axioms FiveProof.eval_group
#print axioms FiveProof.onto
#print axioms FiveProof.proper
#print axioms FiveProof.triple_value

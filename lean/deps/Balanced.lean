import Transfer
import OAI.Computability.VPVNP.FlatteningWires
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP.WireTensor RestrictionClass
open scoped Classical
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

def hub (k : Type u) [Field k] (J : Type) [Fintype J] : RC k J :=
  ofTensor (starTensor fun _ : J => Fin 2)
def spoke (k : Type u) [Field k] (j : J) : RC k J := ofTensor (wire none (some j) (Fin 2))
def rank (k : Type u) [Field k] (J : Type) [Fintype J] [Nonempty J] : RC k J →+* ℝ :=
  (Nat.castRingHom ℝ).comp (flatteningRankHom none)

theorem hub_value (f : RC k J →+* ℝ) (hf : Monotone f) :
    f (hub k J) = ∏ j, f (spoke k j) := by
  let G := toSpectralPoint f hf
  have h := (G.value_eq_of_mutual (starTensor_wireNetwork (fun _ => Fin 2))).symm.trans
    (G.value_wireNetwork (fun _ => none) some (fun _ => Fin 2))
  exact (congrArg (fun x : NNReal => (x:ℝ)) h).trans (NNReal.coe_prod _ _)

theorem rep (n : ℕ) (I : Type) [Fintype I] (D : Tensor.{u,0,0} k J) :
    ofTensor (pack (network (Fin n) I D)) = (n:RC k J) *
      (ofTensor (starTensor fun _ : J => I) * embedOldClass (ofTensor D)) := by
  let a := tensorProduct (diagonal (Fin n)) (tensorProduct (starTensor fun _ : J => I) (embedOld D))
  let b := pack (network (Fin n) I D)
  change ofTensor b = ofTensor a
  symm
  apply (ofTensor_eq_iff _ _).mpr
  let e (l : Option J) : b.Basis l ≃ a.Basis l :=
    match l with
    | none => Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _).symm
    | some _ => Equiv.refl _
  apply restricts_of_reindex e
  intro x
  have iff : (∃ i, ∀ j, (e j (x j)).1 = i) ↔ ∀ j, (x (some j)).1 = (x none).1 := by
    constructor
    · rintro ⟨i,h⟩ j; exact (h (some j)).trans (h none).symm
    · exact fun h => ⟨(x none).1,fun j => by cases j with
        | none => rfl
        | some l => exact h l⟩
  simp only [b,pack,network,a,tensorProduct,diagonal,starTensor,embedOld,ite_and,
    ite_mul,one_mul,zero_mul]
  split_ifs <;> first | rfl | contradiction | exact (by exfalso; tauto)

theorem balanced (d : RestrictionClass k J) {L e : ℕ} (he : 0 < e)
    (X Y : RC k J) (le : (L:RC k J) * (hub k J ^ e * embedOldClass d) ≤ X + Y)
    (small : 2 * rank k J Y ≤ rank k J ((L:RC k J) * (hub k J ^ e * embedOldClass d)))
    (n : ℕ) (size : L * (2^e)^Fintype.card J < 2 ^ n) :
    (L:RC k J) * (hub k J ^ e * embedOldClass d) ≤ (n:RC k J)*X := by
  obtain ⟨D,rfl⟩ := ofTensor_surjective d
  let I := Fin e → Fin 2
  have : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  have eq : ofTensor (starTensor (k := k) fun _ : J => I) = hub k J ^ e :=
    ((ofTensor_eq_iff _ _).mpr (starTensor_powerFin (fun _ : J => Fin 2) e)).symm.trans
      (ofTensor_tensorPowerFin _ _)
  rw [← eq,← rep] at le small ⊢
  let : DecidableEq (Option J) := fun a b => Classical.propDecidable (a=b)
  have hc : Fintype.card (Row (Fin L) J I) = L * (2^e)^Fintype.card J := by
    simp [Row,I]
  apply remove D X Y n le _ (hc ▸ size)
  have hh : 2 * flatteningRankHom none Y ≤ flatteningRankHom none (ofTensor (pack (network (Fin L) I D))) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]; exact small
  exact hh.trans (Matrix.rank_le_card_height (flattening none (pack (network (Fin L) I D))))
end AnchorProof
#print axioms AnchorProof.hub_value
#print axioms AnchorProof.rep
#print axioms AnchorProof.balanced

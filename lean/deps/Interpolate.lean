import Select
import Strong
noncomputable section
namespace AnchorProof
open OAI.Computability.VPVNP WireTensor RestrictionClass
open scoped Classical
universe u
variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nonempty J]

theorem hub_price (f : Spec k J) (hf : Monotone f) (t : ℝ) :
    price f hf t (hub k J) = ∏ j, price f hf t (spoke k j) := by
  change f (hub k J) ^ (1-t) * rank k J (hub k J) ^ t = _
  rw [hub_value f hf,hub_value _ mono_rank]
  change ((∏ j, f (spoke k j)) ^ (1-t)) * ((∏ j, rank k J (spoke k j)) ^ t) =
    ∏ j, (f (spoke k j) ^ (1-t) * rank k J (spoke k j) ^ t)
  rw [Finset.prod_mul_distrib]
  have e (g : Spec k J) (hg : Monotone g) (r : ℝ) (s : Finset J) :
      (∏ j ∈ s, g (spoke k j)) ^ r = ∏ j ∈ s, g (spoke k j)^r := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,
        Real.mul_rpow (nn g hg _) (Finset.prod_nonneg (fun _ _ => nn _ hg _)),ih]
  rw [e f hf,e _ mono_rank]

theorem simultaneous (f : Spec k J) (hf : Monotone f) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ g : Spec k J, Monotone g ∧ (∀ z, g z ≤ price f hf t z) ∧
      (∀ d : RestrictionClass k J, g (embedOldClass d) = price f hf t (embedOldClass d)) ∧
      ∀ j, g (spoke k j) = price f hf t (spoke k j) := by
  obtain ⟨g,hg,h⟩ := select f hf t ht hu
  let w := price f hf t
  have tight (d : RestrictionClass k J) (hd : d ≠ 0) :
      g (hub k J * embedOldClass d) = w (hub k J * embedOldClass d) := by
    let a := hub k J * embedOldClass d
    have ha : a ≠ 0 := mul_ne_zero hub_ne (old_ne hd)
    have h₁ := h 1 one_ne_zero d hd
    rw [map_one,map_one,one_mul,mul_one] at h₁
    have h₂ : g (a*a) * w a ≤ g a * w (a*a) := h _ (mul_ne_zero ha ha) _ hd
    rw [map_mul g a a,map_mul w a a,mul_assoc] at h₂
    exact le_antisymm ((mul_le_mul_iff_left₀ (price_pos f hf t ha)).mp
      ((mul_le_mul_iff_right₀ (pos _ hg ha)).mp h₂)) h₁
  have hh : g (hub k J) = w (hub k J) := by simpa using tight 1 one_ne_zero
  have zero : w 0 = 0 := by
    change f 0 ^ (1-t) * rank k J 0 ^ t = _
    rw [map_zero,map_zero]
    rcases ht.eq_or_lt with he|he
    · simp [← he]
    rw [Real.zero_rpow he.ne',mul_zero]
  have bound (z : RC k J) : g z ≤ w z := by
    by_cases hz : z = 0
    · rw [hz,map_zero,zero]
    have aux := h z hz 1 one_ne_zero
    rw [map_one,mul_one,← hh,mul_comm (g (hub k J))] at aux
    exact (mul_le_mul_iff_left₀ (pos g hg hub_ne)).mp aux
  refine ⟨g,hg,bound,?_,?_⟩
  · intro d
    by_cases hd : d=0
    · rw [hd,map_zero,map_zero]; exact zero.symm
    have u := tight d hd
    rw [map_mul,map_mul,← hh] at u
    exact mul_left_cancel₀ (pos g hg hub_ne).ne' u
  intro j
  have eq : ∏ i, g (spoke k i) = ∏ i, w (spoke k i) :=
    (hub_value g hg).symm.trans (hh.trans (hub_price f hf t))
  apply (bound _).eq_of_not_lt
  intro lt
  have hb : ∏ i ∈ Finset.univ.erase j, g (spoke k i) ≤ ∏ i ∈ Finset.univ.erase j, w (spoke k i) :=
    Finset.prod_le_prod₀ (fun _ _ => nn _ hg _) (fun _ _ => bound _)
  have lh := mul_lt_mul_of_pos_right lt (Finset.prod_pos
    (s := Finset.univ.erase j) (fun i _ => pos g hg (spoke_ne i)))
  have le := lh.trans_le (mul_le_mul_of_nonneg_left hb (price_pos f hf t (spoke_ne j)).le)
  rw [Finset.mul_prod_erase _ (fun i => g (spoke k i)) (Finset.mem_univ j),
    Finset.mul_prod_erase _ (fun i => w (spoke k i)) (Finset.mem_univ j)] at le
  exact le.ne eq

theorem affine (F G : SpectralPoint k (Option J)) (a b : Option J) (t : ℝ)
    (e : (G.value (wire a b (Fin 2)) : ℝ) = (F.value (wire a b (Fin 2)) : ℝ)^(1-t) *
      ((flatteningPoint (k := k) none).value (wire a b (Fin 2)) : ℝ)^t) :
    G.wireDistance a b = (1-t)*F.wireDistance a b +
      t * (flatteningPoint (k := k) none).wireDistance a b := by
  have p (H : SpectralPoint k (Option J)) : 0 < (H.value (wire a b (Fin 2)) : ℝ) :=
    zero_lt_one.trans_le (H.one_le_wireDimension a b (by decide : 0 < 2))
  have val (H : SpectralPoint k (Option J)) : H.wireDistance a b =
      Real.log (H.value (wire a b (Fin 2))) / Real.log 2 := rfl
  rw [val,val,val]
  rw [e,Real.log_mul (Real.rpow_pos_of_pos (p _) _).ne' (Real.rpow_pos_of_pos (p _) _).ne',
    Real.log_rpow (p _),Real.log_rpow (p _)]
  ring

theorem strong (k : Type u) [Field k] (J : Type) [Fintype J] [Nonempty J] : StrongLaw k J := by
  intro F t ht hu
  obtain ⟨g,hg,b,old,sp⟩ := simultaneous _ (ofSpectralPoint_monotone F) t ht hu
  let G := toSpectralPoint g hg
  refine ⟨G,fun T => b (ofTensor T),fun T => old (ofTensor T),fun j => ?_⟩
  rw [affine F G none (some j) t (sp j),flatteningPoint_wireDistance]
  simp
end AnchorProof
#print axioms AnchorProof.hub_price
#print axioms AnchorProof.simultaneous
#print axioms AnchorProof.affine
#print axioms AnchorProof.strong

import TraceCurve

noncomputable section
namespace FiveProof
open C5Spec OAI.Computability.VPVNP.WireTensor RestrictionClass ExactRate
universe u
variable {k : Type u} [Field k] {q : ℕ}

theorem available (k : Type u) [Field k] (hq : 0 < q) :
    suppliesTwo (S k q) ∧ suppliesTwo (T k q) := by
  let w (a b : V) := ofTensor (wire (k := k) a b (Fin q))
  have hw (a b : V) : 1 ≤ w a b := by
    rw [← ofTensor_unit]
    exact (ofTensor_le_iff _ _).mpr
      ((wire_restricts_of_le a b hq).trans (wire_one a b).2)
  have hm {x y : RestrictionClass k V} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x * y :=
    hx.trans (by simpa only [mul_one] using orderBounds.mul_mono x hy)
  have ht (a b c d e : V) : 1 ≤ tour w a b c d e :=
    hm (hm (hm (hm (hw a b) (hw b c)) (hw c d)) (hw d e)) (hw e a)
  have plus {x y : RestrictionClass k V} (h : 2 ≤ x) : 2 ≤ x + y := by
    simpa only [add_zero] using orderBounds.add_mono h (orderBounds.zero_le y)
  have start {x y : RestrictionClass k V} (a : 1 ≤ x) (b : 1 ≤ y) : 2 ≤ x+y := by
    rw [← one_add_one_eq_two]; exact orderBounds.add_mono a b
  obtain ⟨x,y⟩ := forms (q := q) ofTensor ofTensor_directSum ofTensor_tensorProduct w
    (fun _ _ => rfl)
  constructor <;> apply (ofTensor_le_iff _ _).mp
  · rw [ofTensor_diagonal_fin,x,even]
    exact plus (plus (plus (plus (start (ht ..) (ht ..)))))
  · rw [ofTensor_diagonal_fin,y,odd]
    exact plus (plus (plus (plus (start (ht ..) (ht ..)))))

theorem symmetric (k : Type u) [Field k] (q : ℕ) (hq : 0 < q) : EqualRates k q := by
  obtain ⟨hs,ht⟩ := available k hq
  have he : Set.range (priceRatio (S k q) (T k q)) = Set.range (priceRatio (T k q) (S k q)) := by
    ext z
    constructor <;> rintro ⟨F,rfl⟩ <;> obtain ⟨G,g,h⟩ := exchange F hq <;>
      exact ⟨G, by rw [priceRatio,priceRatio,g,h]⟩
  have a := prop_5_2 hs ht
  rw [he] at a
  exact a.unique (prop_5_2 ht hs)

theorem ordered (h : Dense k q) (hq : 0 < q) :
    ∃ F : SpectralPoint k V, (F.value (S k q) : ℝ) < F.value (T k q) := by
  by_contra! hle
  have eq (F : SpectralPoint k V) : (F.value (S k q) : ℝ) = F.value (T k q) := by
    obtain ⟨G,g,t⟩ := exchange F hq
    have rev := hle G
    rw [g,t] at rev
    exact le_antisymm rev (hle F)
  let c (ij : ℕ × ℕ) : ℝ := if ij.1 = 1 then 1 else -1
  have bad := h {(1,0),(0,1)} c (by intro F; simp [c,eq F]) (1,0) (by simp)
  norm_num [c] at bad

theorem obstruction {A B : Five k} (F : SpectralPoint k V)
    (hlt : (F.value A : ℝ) < F.value B) (n : ℕ) (hn : 0 < n) (C D : Five k)
    (hc : C.coeff ≠ 0) :
    ¬ Restricts (tensorProduct (directSum (tensorPowerFin n A) D) C)
      (tensorProduct (directSum (tensorPowerFin n B) D) C) := by
  intro h
  have he (P : Five k) : (F.value (tensorProduct (directSum (tensorPowerFin n P) D) C) : ℝ)
      = ((F.value P : ℝ)^n + F.value D) * F.value C := by
    rw [F.value_tensorProduct,F.value_directSum,NNReal.coe_mul,NNReal.coe_add,
      ← ofSpectralPoint_ofTensor,ofTensor_tensorPowerFin,map_pow,ofSpectralPoint_ofTensor]
  have hw : (0:ℝ) < F.value C := zero_lt_one.trans_le (F.one_le_value C hc)
  have hs := NNReal.coe_le_coe.mpr (F.monotone h)
  rw [he,he] at hs
  exact (not_lt_of_ge hs) (mul_lt_mul_of_pos_right (add_lt_add_left
    (pow_lt_pow_left₀ hlt (F.value A).coe_nonneg hn.ne') _) hw)

theorem strict (k : Type u) [Field k] (q : ℕ) (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    (hq : 2 ≤ q) : Strict k q := by
  have hn : 0 < q := by omega
  obtain ⟨hs,ht⟩ := available k hn
  obtain ⟨F,hF⟩ := ordered (dense k q hp hq) hn
  obtain ⟨G,g,t⟩ := exchange F hn
  have hG : (G.value (T k q) : ℝ) < G.value (S k q) := by rwa [g,t]
  have h : rate (S k q) (T k q) < 1 := by
    apply lt_of_le_of_lt ((prop_5_2 hs ht).2 (Set.mem_range_self F))
    exact (div_lt_one (Real.log_pos (value_gt_one ht F))).mpr
      (Real.log_lt_log (zero_lt_one.trans (value_gt_one hs F)) hF)
  exact ⟨h,(show rate (S k q) (T k q) = _ from symmetric k q hn) ▸ h,
    fun n hN C D hc => ⟨obstruction F hF n hN C D hc,obstruction G hG n hN C D hc⟩⟩

end FiveProof
#print axioms FiveProof.available
#print axioms FiveProof.symmetric
#print axioms FiveProof.ordered
#print axioms FiveProof.obstruction
#print axioms FiveProof.strict

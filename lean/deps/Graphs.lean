import Wire
import LimitTarget
import Rate
import OAI.Computability.VPVNP.SpanningStar

noncomputable section
namespace Six
open TestSix OAI.Computability.VPVNP.WireTensor RestrictionClass ExactRate
universe u
variable {k : Type u} [Field k] {m n q : ℕ}

abbrev Map4 := Idx → Idx → ℝ
abbrev Rows (m : ℕ) := Fin m → Graph
def cost (d : Map4) (g : Graph) := (g.map (fun p => d p.1 p.2)).sum
def peak [NeZero m] (S : Rows m) (d : Map4) :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => cost d (S i))
def high [NeZero m] (S : Rows m) (F : Pt k) := peak S F.wireDistance

theorem actual (F : Pt k) : Rules F.wireDistance := by simpa using necessary F 1 zero_le_one

theorem value (F : Pt k) (g : Graph) (hq : 2 ≤ q) :
    (F.value (wires k q g) : ℝ) = (q:ℝ)^(cost F.wireDistance g) := by
  have hn : 0 < q := by omega
  have h : 0 < (q:ℝ) := by exact_mod_cast hn
  induction g with
  | nil => simp [wires,F.value_diagonal_fin,cost]
  | cons p g ih =>
    obtain ⟨i,j⟩ := p
    rw [wires,F.value_tensorProduct,NNReal.coe_mul,ih,F.value_wire_eq_rpow i j hn]
    simp [cost,Real.rpow_add h]

theorem eval (F : Pt k) (S : Rows m) (hq : 2 ≤ q) :
    (F.value (flags k q m S) : ℝ) = ∑ i, (q:ℝ)^(cost F.wireDistance (S i)) := by
  induction m with
  | zero => simp [flags,F.value_diagonal_fin]
  | succ n ih =>
    rw [flags,F.value_directSum,NNReal.coe_add,value F _ hq,ih,Fin.sum_univ_succ]

theorem available (k : Type u) [Field k] (g : Graph) (hq : 2 ≤ q) :
    1 ≤ ofTensor (wires k q g) := by
  induction g with
  | nil => rw [wires,ofTensor_diagonal_fin,Nat.cast_one]
  | cons p g ih =>
    obtain ⟨i,j⟩ := p
    have e : 1 ≤ ofTensor (wire (k := k) i j (Fin q)) := by
      rw [← ofTensor_unit]
      exact (ofTensor_le_iff _ _).mpr
        ((wire_restricts_of_le i j (show 1 ≤ q by omega)).trans (wire_one i j).2)
    rw [wires,ofTensor_tensorProduct]
    exact e.trans (by simpa only [mul_one] using orderBounds.mul_mono (ofTensor (wire i j (Fin q))) ih)

theorem supplies (k : Type u) [Field k] (S : Rows m) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    suppliesTwo (flags k q m S) := by
  have aux {l : ℕ} (T : Rows l) : (l : RestrictionClass k Idx) ≤ ofTensor (flags k q l T) := by
    induction l with
    | zero => rw [Nat.cast_zero]; exact orderBounds.zero_le _
    | succ n ih =>
      rw [flags,ofTensor_directSum,Nat.cast_succ,add_comm]
      exact orderBounds.add_mono (available k (T 0) hq) (ih fun i => T i.succ)
  apply (ofTensor_le_iff _ _).mp
  rw [ofTensor_diagonal_fin]
  apply le_trans _ (aux S)
  have he := orderBounds.add_mono (le_refl ((2:ℕ) : RestrictionClass k Idx))
    (orderBounds.zero_le ((m-2:ℕ) : RestrictionClass k Idx))
  rw [add_zero,← Nat.cast_add, Nat.add_sub_of_le hm] at he
  exact he

theorem cost_pos {d : Map4} (h : Rules d) (g : Graph) : 0 ≤ cost d g :=
  List.sum_nonneg (by intro a ha; obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha; exact h.2.2.1 _ _)

theorem at_peak [NeZero m] (S : Rows m) (d : Map4) :
    ∃ i, peak S d = cost d (S i) := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => cost d (S i))
  exact ⟨i,h⟩

theorem le_peak [NeZero m] (S : Rows m) (d : Map4) (i : Fin m) :
    cost d (S i) ≤ peak S d :=
  Finset.le_sup' (fun j => cost d (S j)) (Finset.mem_univ i)

def adj (T : Rows n) (a b : Idx) := a=b ∨ ∃ j, (a,b) ∈ T j ∨ (b,a) ∈ T j
def cover (T : Rows n) := ∀ i, ∃ a b, adj T 0 a ∧ adj T a b ∧ adj T b i

theorem floor [NeZero n] (T : Rows n) (ht : cover T) (F : Pt k) :
    1/9 ≤ high T F := by
  have ed (i j : Idx) (g : Graph) (hg : (i,j) ∈ g) : F.wireDistance i j ≤ cost F.wireDistance g := by
    induction g with
    | nil => simp at hg
    | cons p g ih =>
      rw [show cost F.wireDistance (p::g)=F.wireDistance p.1 p.2 + cost F.wireDistance g by simp [cost]]
      rcases List.mem_cons.mp hg with e|e
      · subst p; exact le_add_of_nonneg_right (cost_pos (actual F) g)
      · exact le_add_of_nonneg_of_le (F.wireDistance_nonneg _ _) (ih e)
  have bound (i j : Idx) (h : adj T i j) : F.wireDistance i j ≤ high T F := by
    rcases h with rfl|⟨k,g|g⟩
    · rw [F.wireDistance_self]
      exact (cost_pos (actual F) (T 0)).trans (le_peak T _ 0)
    · exact (ed i j _ g).trans (le_peak T _ k)
    · rw [F.wireDistance_comm]; exact (ed j i _ g).trans (le_peak T _ k)
  have path (i : Idx) : F.wireDistance 0 i ≤ 3 * high T F := by
    obtain ⟨a,b,x,y,z⟩ := ht i
    linarith only [F.wireDistance_triangle 0 a i,F.wireDistance_triangle a b i,
      bound _ _ x,bound _ _ y,bound _ _ z]
  have h := F.one_le_sum_wireDistance 0
  simp only [Fin.sum_univ_succ, F.wireDistance_self, Finset.univ_eq_empty, Finset.sum_empty] at h
  change 1 ≤ 0 + (F.wireDistance 0 1 + (F.wireDistance 0 2 + (F.wireDistance 0 3 + 0))) at h
  linarith only [h,path 1,path 2,path 3]

theorem logs [NeZero m] (F : Pt k) (S : Rows m) (hq : 2 ≤ q) :
    high S F * Real.log q ≤ Real.log (F.value (flags k q m S)) ∧
    Real.log (F.value (flags k q m S)) ≤ high S F * Real.log q + Real.log m := by
  have h : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have h0 := zero_lt_one.trans h
  have hp := Real.rpow_pos_of_pos h0 (high S F)
  have low : (q:ℝ)^(high S F) ≤ (F.value (flags k q m S) : ℝ) := by
    obtain ⟨i,hi⟩ := at_peak S F.wireDistance
    rw [eval F S hq,high,hi]
    exact Finset.single_le_sum (f := fun j => (q:ℝ)^(cost F.wireDistance (S j)))
      (fun j _ => (Real.rpow_pos_of_pos h0 _).le) (Finset.mem_univ i)
  have up : (F.value (flags k q m S) : ℝ) ≤ (m:ℝ) * (q:ℝ)^(high S F) := by
    rw [eval F S hq]
    apply le_trans (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Real.rpow_le_rpow_of_exponent_le h.le (le_peak S F.wireDistance i)))
    simp [high]
  have hl := Real.log_le_log hp low
  have hu := Real.log_le_log (hp.trans_le low) up
  rw [Real.log_mul (by exact_mod_cast (NeZero.ne m)) hp.ne',Real.log_rpow h0,add_comm] at hu
  rw [Real.log_rpow h0] at hl
  exact ⟨hl,hu⟩

end Six
#print axioms Six.actual
#print axioms Six.value
#print axioms Six.eval
#print axioms Six.available
#print axioms Six.supplies
#print axioms Six.cost_pos
#print axioms Six.at_peak
#print axioms Six.le_peak
#print axioms Six.floor
#print axioms Six.logs

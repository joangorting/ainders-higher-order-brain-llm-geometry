import Split
import Target
import SiteBridge
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
noncomputable section
namespace Six
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.Computability.VPVNP SpectralGeometry WireTensor RectangleSite
open scoped Classical
universe u
variable {k : Type u} [Field k]
abbrev Pt (k : Type u) [Field k] := SpectralPoint k (Fin 4)

theorem weighted {X : Type*} [MetricSpace X] (h : HasCATZeroSegments X)
    (A B C D : X) (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (eq : a+b=c+e) :
    a*b*dist A B^2+c*e*dist C D^2 ≤
    a*c*dist A C^2+a*e*dist A D^2+b*c*dist B C^2+b*e*dist B D^2 := by
  let L := a+b
  rcases (add_nonneg ha hb).eq_or_lt with hz|hp
  · rw [show a = 0 by linarith,show b=0 by linarith,show c=0 by linarith,show e=0 by linarith]
    norm_num
  have hl : 0 < L := hp
  obtain ⟨P,u⟩ := h A B (b/L) (by positivity) ((div_le_one hl).mpr (by unfold L; linarith))
  obtain ⟨Q,v⟩ := h C D (e/L) (by positivity) ((div_le_one hl).mpr (by unfold L; linarith))
  have p := u C
  have q := u D
  have r := v P
  have ea : 1-b/L=a/L := by field_simp; unfold L; ring
  have ec : 1-e/L=c/L := by field_simp; unfold L; linarith
  rw [ea,dist_comm C A,dist_comm C B,dist_comm C P] at p
  rw [ea,dist_comm D A,dist_comm D B,dist_comm D P] at q
  rw [ec] at r
  field_simp at p q r
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_left p hc,mul_le_mul_of_nonneg_left q he,
    mul_le_mul_of_nonneg_left r hl.le,mul_nonneg hl.le (mul_nonneg (sq_nonneg L)
    (sq_nonneg (dist P Q))),show (c+e)*a*b*dist A B^2=L*a*b*dist A B^2 by rw [← eq]]

theorem necessary (F : Pt k) (s : ℝ) (hs : 0 ≤ s) :
    Rules (fun i j => s*F.wireDistance i j) := by
  refine ⟨fun i => by dsimp; rw [F.wireDistance_self,mul_zero],fun i j => by dsimp; rw [F.wireDistance_comm i j],
    fun i j => mul_nonneg hs (F.wireDistance_nonneg i j),?_,?_⟩
  · intro i j l; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (F.wireDistance_triangle i l j) hs
  intro i j l n a b c e ha hb hc he eq
  obtain ⟨X,_,h,f,hf⟩ := F.catZero_embedding
  have m := weighted h (f i) (f j) (f l) (f n) a b c e ha hb hc he eq
  simp only [hf] at m
  linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg s)]

def Ray (k : Type u) [Field k] (d : Idx → Idx → ℝ) :=
  ∃ (F : Pt k) (s : ℝ), 0 ≤ s ∧ ∀ i j, d i j = s*F.wireDistance i j

theorem plane (hp : OAI.Hierarchy.HasSpectralFlat k 2) (p : Idx → Plane) :
    Ray k (fun i j => dist (p i) (p j)) := by
  obtain ⟨P⟩ := hp
  by_cases hne : ∃ i j, p i ≠ p j
  · let J := Set.range p
    let q : Idx → J := Set.rangeFactorization p
    let v : J ↪ Plane := Function.Embedding.subtype _
    let : Fintype J := Fintype.ofFinite J
    obtain ⟨i,j,hij⟩ := hne
    let : Nontrivial J := ⟨q i, q j, fun h => hij (congrArg v h)⟩
    have hs : Function.Surjective q := Set.rangeFactorization_surjective
    obtain ⟨φ,hpos,hφ⟩ := P.normalized_group v
    let ψ : Point k Idx := groupSpectralPoint q hs φ
    refine ⟨convertPoint ψ,_,hpos.le, fun a b => ?_⟩
    have hn : (Raw.diagonal (Fin 2) k (Fin 2)).coeff ≠ 0 := by
      intro hz
      have hh := congrFun hz (fun _ => (0 : Fin 2))
      rw [Raw.diagonal_coeff_at (0 : Fin 2)] at hh
      simp at hh
      exact one_ne_zero hh
    have hd := hφ q _ (((Raw.diagonal (Fin 2) k (Fin 2)).group_ne_zero_iff ![a,b]).mpr hn)
    rw [← P.group, P.wire, ← groupClass_ofRaw, ← wire_class] at hd
    exact hd
  push Not at hne
  exact ⟨flatteningPoint 0,0,le_rfl,fun i j => by dsimp; rw [hne i j,dist_self,zero_mul]⟩

theorem attach (hp : OAI.Hierarchy.HasSpectralFlat k 2) (ha : TestSix.Anchor k)
    {d : Idx → Idx → ℝ} (hd : ∀ i, d i i = 0) (p : Idx → Plane)
    (v : Idx) (l : ℝ) (hl : 0 ≤ l)
    (e : ∀ i j, i ≠ j → d i j = dist (p i) (p j) + l*(if i=v ∨ j=v then 1 else 0)) :
    Ray k d := by
  obtain ⟨F,s,hs,h⟩ := plane hp p
  dsimp only at h
  rcases (add_nonneg hs hl).eq_or_lt with hz|hz
  · refine ⟨F,0,le_rfl,fun i j => ?_⟩
    by_cases hn : i=j
    · rw [hn,hd,zero_mul]
    rw [e i j hn,h,show s=0 by linarith,show l=0 by linarith]; ring
  obtain ⟨G,hG⟩ := ha F v (l/(s+l)) (div_nonneg hl hz.le) ((div_le_one hz).mpr (by linarith))
  refine ⟨G,s+l,hz.le,fun i j => ?_⟩
  by_cases hn : i=j
  · rw [hn,hd,G.wireDistance_self,mul_zero]
  rw [e i j hn,h,hG i j hn]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
theorem sufficient (hp : OAI.Hierarchy.HasSpectralFlat k 2) (ha : TestSix.Anchor k)
    (d : Idx → Idx → ℝ) (h : Rules d) : Ray k d := by
  have sym := h.2.1
  rcases normal h 0 1 2 3 with
    ⟨A,B,C,D,l,hl,r,s,t,u,v,w⟩|⟨B,A,C,D,l,hl,r,u,v,s,t,w⟩
  · apply attach hp ha h.1 ![A,B,C,D] 1 l hl
    intro i j hn
    fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | skip
    all_goals norm_num
    all_goals first | assumption | rwa [sym,dist_comm]
  · apply attach hp ha h.1 ![A,B,C,D] 0 l hl
    intro i j hn
    fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | skip
    all_goals norm_num
    all_goals first | assumption | rwa [sym,dist_comm]

theorem check (k : Type u) [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    (ha : TestSix.Anchor k) : TestSix.Law k := by
  intro d
  refine ⟨sufficient hp ha d,?_⟩
  rintro ⟨F,s,hs,h⟩
  rw [show d = fun i j => s*F.wireDistance i j from funext (fun i => funext (h i))]
  exact necessary F s hs
end Six
#print axioms Six.weighted
#print axioms Six.necessary
#print axioms Six.plane
#print axioms Six.attach
#print axioms Six.sufficient
#print axioms Six.check

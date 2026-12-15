import CycleForms
import FiveSites
import Waves
import Discharge

noncomputable section
namespace FiveProof
open Real C5Spec OAI.Computability.VPVNP.WireTensor RectangleSite
open OAI.LinearAlgebra.SpectralBooks SiteTensor
universe u

theorem single_exp {q x r a : ℝ} (hq : 0 < q)
    (h : log q * r = 2 * log q + a*x) : q^r = q^2 * wave a x := by
  rw [rpow_def_of_pos hq,h,exp_add,two_mul,exp_add,exp_log hq,sq,wave]

set_option maxHeartbeats 1300000 in
theorem evaluate {k : Type u} [Field k] {q : ℕ} (hq : 2 ≤ q) (G : SpectralPoint k V)
    (x t : ℝ) (ht : x = (1-t) * log q / 21)
    (hg : ∀ i j : V, i ≠ j → G.wireDistance i j = (1-t)*(dist (sites i) (sites j)/21) +
      t*(if i=0 ∨ j=0 then 1 else 0)) :
    (G.value (S k q) : ℝ) = X q x ∧ (G.value (T k q) : ℝ) = Y q x := by
  have hn : 0 < q := by omega
  have h : 0 < (q:ℝ) := by exact_mod_cast hn
  obtain ⟨a,b,c,d,e,f,g,i,j,l⟩ := lengths
  have sym := G.wireDistance_comm
  rw [(values G hn).1,(values G hn).2]
  simp only [even,odd,tour,sym 1 0,sym 2 0,sym 3 0,sym 4 0,sym 2 1,sym 3 1,sym 4 1,
    sym 3 2,sym 4 2,sym 4 3, ← Real.rpow_add h]
  simp only [hg 0 1 (by decide),hg 0 2 (by decide),hg 0 3 (by decide),hg 0 4 (by decide),
    hg 1 2 (by decide),hg 1 3 (by decide),hg 1 4 (by decide),hg 2 3 (by decide),
    hg 2 4 (by decide),hg 3 4 (by decide),a,b,c,d,e,f,g,i,j,l,X,Y,mul_add]
  norm_num only [show (1:V) ≠ 0 by decide, show (2:V) ≠ 0 by decide,
    show (3:V) ≠ 0 by decide, show (4:V) ≠ 0 by decide, true_or, false_or, ↓reduceIte]
  subst x
  constructor <;> repeat' first | apply congrArg₂ (· + ·) | (apply single_exp h; ring)

theorem realize {k : Type u} [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    {q : ℕ} (hq : 2 ≤ q) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ log q / 21) :
    ∃ G : SpectralPoint k V, (G.value (S k q) : ℝ) = X q x ∧
      (G.value (T k q) : ℝ) = Y q x := by
  obtain ⟨P⟩ := hp
  obtain ⟨F,hF⟩ := normalized_distances P edge
  have hl : 0 < log q := log_pos (by exact_mod_cast (show 1 < q by omega))
  let t := 1 - 21*x/log q
  have hlower : 0 ≤ t := sub_nonneg.mpr ((div_le_iff₀ hl).mpr (by linarith))
  have hupper : t ≤ 1 := sub_le_self _ (by positivity)
  have he : x = (1-t)*log q/21 := by unfold t; field_simp; ring
  obtain ⟨G,hG⟩ := AnchorProof.interpolate F 0 t hlower hupper
  refine ⟨G,evaluate hq G x t he (fun i j ne => ?_)⟩
  rw [hG i j ne,hF,width]
  rfl

theorem dense (k : Type u) [Field k] (q : ℕ) (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    (hq : 2 ≤ q) : Dense k q := by
  intro A c h
  have ht : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  apply no_relation (zero_lt_one.trans ht) (div_pos (log_pos ht) (by norm_num : (0:ℝ) < 21)) A c
  intro x hx hu
  obtain ⟨G,hx,hy⟩ := realize hp hq x hx hu
  simpa only [hx,hy] using h G

end FiveProof
#print axioms FiveProof.single_exp
#print axioms FiveProof.evaluate
#print axioms FiveProof.realize
#print axioms FiveProof.dense

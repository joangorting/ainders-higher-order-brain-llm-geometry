import Entropy62
import Realize62
noncomputable section
namespace Five
def bits (a : Weights) : Bias := ![a.u,a.v,a.w,a.z,a.l,a.k,a.r,a.s,a.y,a.b]

set_option maxHeartbeats 1100000 in
theorem zero (w : Bias) : omega (table w) = 0 := by
  unfold omega
  simp only [Fin.sum_univ_five]
  norm_num [table,Fin.sum_univ_succ,seen]
  ring

set_option maxHeartbeats 1500000 in
theorem bridge (a : Weights) : distances (table (bits a)) = cut a := by
  unfold distances cut
  congr 1 <;> norm_num [vi,table,Fin.sum_univ_succ,seen,bits] <;> ring

private lemma unit {a : Weights} (ha : positive a) (hd : diam (cut a) = 1) :
    ∀ k, 0 ≤ bits a k ∧ bits a k ≤ 1 := by
  have H := hd.le
  simp only [diam,cut,max_le_iff] at H
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := ha
  obtain ⟨b0,b1,b2,_,_,_,_,_,_,_⟩ := H
  intro k
  fin_cases k <;> norm_num [bits] <;> constructor <;> linarith

theorem sourceRange : SourceRange := by
  intro t s
  constructor
  · intro h
    obtain ⟨a,ha,hm,hd,ht,hs⟩ := realize h
    choose p hp ep using fun k => bitSurj (unit ha hd k).1 (unit ha hd k).2
    have nonneg (x : Word) : 0 ≤ mass p x := by
      apply Finset.prod_nonneg
      intro k _
      unfold bern
      split
      · exact (hp k).1
      · exact sub_nonneg.mpr (hp k).2
    refine ⟨p,hp,nonneg,normalized p,?_⟩
    rw [shannon_eq,funext ep,zero]
    exact ⟨rfl,by rw [bridge]; exact ⟨hm,hd,ht,hs⟩⟩
  · rintro ⟨p,_,_,_,_,h⟩
    dsimp only at h
    obtain ⟨hm,_,rfl,rfl⟩ := h
    exact upper _ hm

#print axioms zero
#print axioms bridge
#print axioms sourceRange
end Five

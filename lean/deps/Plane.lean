import Flatten
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
namespace Six

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

theorem length (a b c d t : ℝ) (ht : 0 ≤ t) (h : (a-c)^2+(b-d)^2=t^2) :
    dist (pt a b) (pt c d) = t := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, h, Real.sqrt_sq ht]

theorem sine {x y z : ℝ} (hx : unit x) (hy : unit y) (hd : det x y z=0) :
    ∃ a b : ℝ, a^2=1-x^2 ∧ b^2=1-y^2 ∧ a*b=z-x*y := by
  have he : (√(1-x^2)*√(1-y^2))^2 = (z-x*y)^2 := by
    rw [mul_pow,Real.sq_sqrt (unit_sq hx),Real.sq_sqrt (unit_sq hy)]
    unfold det at hd; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨_,_,Real.sq_sqrt (unit_sq hx),Real.sq_sqrt (unit_sq hy),h⟩
  · exact ⟨_, -√(1-y^2), Real.sq_sqrt (unit_sq hx),
      by rw [neg_sq,Real.sq_sqrt (unit_sq hy)], by rw [mul_neg,h,neg_neg]⟩

def Fit (r s t u v w : ℝ) : Prop :=
  ∃ (A B C D : Plane) (l : ℝ), 0 ≤ l ∧
    r=dist A B+l ∧ s=dist A C ∧ t=dist A D ∧ u=dist B C+l ∧ v=dist B D+l ∧ w=dist C D

theorem realize {r s t u v w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (h : Short r s t u v w) : Fit r s t u v w := by
  obtain ⟨l,hl,hr,hu,hv,x,y,z,hx,hy,_,hd,eu,ev,ew⟩ := h
  obtain ⟨a,b,ha,hb,e⟩ := sine hx hy hd
  refine ⟨pt 0 0,pt (r-l) 0,pt (s*x) (s*a),pt (t*y) (t*b),l,hl,?_,?_,?_,?_,?_,?_⟩
  · rw [← sub_eq_iff_eq_add]
    exact (length _ _ _ _ _ hr (by ring)).symm
  · symm; apply length _ _ _ _ _ hs
    linarith only [congrArg (fun q => s^2*q) ha]
  · symm; apply length _ _ _ _ _ ht
    linarith only [congrArg (fun q => t^2*q) hb]
  · rw [← sub_eq_iff_eq_add]; symm; apply length _ _ _ _ _ hu
    unfold law at eu; linarith only [eu,congrArg (fun q => s^2*q) ha]
  · rw [← sub_eq_iff_eq_add]; symm; apply length _ _ _ _ _ hv
    unfold law at ev; linarith only [ev,congrArg (fun q => t^2*q) hb]
  · symm; apply length _ _ _ _ _ hw
    unfold law at ew; linarith only [ew,congrArg (fun q => s^2*q) ha,
      congrArg (fun q => t^2*q) hb,congrArg (fun q => s*t*q) e]

theorem swapAC {r s t u v w : ℝ} (h : Fit u s w r v t) : Fit r s t u v w := by
  obtain ⟨A,B,C,D,l,hl,hu,hs,hw,hr,hv,ht⟩ := h
  exact ⟨C,B,A,D,l,hl,by rw [dist_comm,hr],by rw [dist_comm,hs],ht,by rw [dist_comm,hu],hv,hw⟩

theorem swapAD {r s t u v w : ℝ} (h : Fit v w t u r s) : Fit r s t u v w := by
  obtain ⟨A,B,C,D,l,hl,hv,hw,ht,hu,hr,hs⟩ := h
  exact ⟨D,B,C,A,l,hl,by rw [dist_comm,hr],by rw [dist_comm,hs],by rw [dist_comm,ht],
    hu,by rw [dist_comm,hv],by rw [dist_comm,hw]⟩

end Six
#print axioms Six.length
#print axioms Six.sine
#print axioms Six.realize
#print axioms Six.swapAC
#print axioms Six.swapAD

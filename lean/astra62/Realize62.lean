import Interpolate62
noncomputable section
namespace Five
variable {t p m : ℝ}

private lemma c0 : Cert 0 2 0 := by
  refine ⟨⟨1,0,0,0,0,0,0,0,0,0⟩,?_⟩
  norm_num [positive,chart,strip,cut]
private lemma c1 : Cert (1/2) 5 1 := by
  refine ⟨⟨0,0,0,0,1/4,1/4,0,1/4,1/4,1/4⟩,?_⟩
  norm_num [positive,chart,strip,cut]
private lemma c2 : Cert (4/5) (24/5) (4/5) := by
  refine ⟨⟨0,0,0,0,1/5,2/5,0,1/5,1/5,1/5⟩,?_⟩
  norm_num [positive,chart,strip,cut]
private lemma c3 : Cert 1 4 (1/2) := by
  refine ⟨⟨0,0,0,0,1/4,1/2,0,1/4,0,0⟩,?_⟩
  norm_num [positive,chart,strip,cut]
private lemma z0 : Cert 0 4 0 := by
  refine ⟨⟨1/2,1/2,1/2,1/2,0,0,0,0,0,0⟩,?_⟩
  norm_num [positive,chart,strip,cut]
private lemma z1 : Cert 1 (7/2) 0 := by
  refine ⟨⟨0,0,0,0,1/4,1/4,1/4,1/4,0,0⟩,?_⟩
  norm_num [positive,chart,strip,cut]

lemma lowEdge (ht : 0 ≤ t) (hu : t ≤ 1) : Cert t (4-t/2) 0 := by
  convert interpolate ht hu z1 z0 using 1 <;> unfold blend <;> ring

lemma highEdge (ht : 0 < t) (hu : t ≤ 1) :
    ∃ p m : ℝ, 0 < p ∧ 0 < m ∧ Cert t p m ∧ ceiling t ≤ m/p := by
  rcases le_total t (1/2) with a|a
  · refine ⟨2+6*t,2*t,by linarith,by linarith,?_,?_⟩
    · convert interpolate (u:=2*t) (by linarith) (by linarith) c1 c0 using 1 <;>
        unfold blend <;> ring
    · apply le_trans (min_le_left _ _)
      rw [div_le_div_iff₀ (by linarith : 0 < 1+3*t) (by linarith : 0 < 2+6*t)]
      exact le_of_eq (by ring)
  rcases le_total t (4/5) with b|b
  · refine ⟨(16-2*t)/3,(4-2*t)/3,by linarith,by linarith,?_,?_⟩
    · convert interpolate (u:=(10*t-5)/3) (by linarith) (by linarith) c2 c1 using 1 <;>
        unfold blend <;> ring
    · apply le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [div_le_div_iff₀ (by linarith : 0 < 8-t) (by linarith : 0 < (16-2*t)/3)]
      exact le_of_eq (by ring)
  · refine ⟨8-4*t,(4-3*t)/2,by linarith,by linarith,?_,?_⟩
    · convert interpolate (u:=5*t-4) (by linarith) (by linarith) c3 c2 using 1 <;>
        unfold blend <;> ring
    · apply le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [div_le_div_iff₀ (by linarith : 0 < 16-8*t) (by linarith : 0 < 8-4*t)]
      exact le_of_eq (by ring)

private lemma checkStrip {u v w : ℝ} (ht : 0 ≤ t) (l : strip t u v w) : topGap u v w ≤ t := by
  obtain ⟨a,b,c⟩ := l
  unfold topGap
  rw [max_le_iff,max_le_iff]
  exact ⟨by linarith [le_max_right v w],by linarith [le_max_left u w],
         by linarith [le_max_left u v]⟩

private lemma certificate {x : Net} (h : chart x t p m) (ht : 0 ≤ t) (hp : 0 < p)
    (hm : 0 ≤ m) : diam x = 1 ∧ tval x = t ∧ score x = m/p := by
  obtain ⟨_,⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj⟩,⟨u,v⟩,⟨k,l,n,r⟩,A,B⟩ := h
  have H : diam x = 1 := by
    unfold diam
    rw [ha,max_eq_left]
    simp only [max_le_iff]
    exact ⟨hb,hc,hd,he,hf,hg,hh,hi,hj⟩
  have q : topGap (x.a+x.h) (x.b+x.f) (x.c+x.e) = t := by
    unfold topGap
    rw [max_eq_right v,max_eq_left (show x.c+x.e ≤ x.a+x.h by linarith),
        max_eq_left (show x.b+x.f ≤ x.a+x.h by linarith),max_eq_left]
    · linarith
    · exact max_le (by linarith) (by linarith)
  have heq : E x = p := by
    unfold E
    rw [A.1,max_eq_left]
    simp only [max_le_iff]
    exact A.2
  have hoq : O x = p-m := by
    unfold O
    obtain ⟨e0,e1,e2,e3,e4,e5⟩ := B
    rw [e2,max_eq_left (max_le e3 (max_le e4 e5)),max_eq_right e1,max_eq_right e0]
  refine ⟨H,?_,?_⟩
  · unfold tval Q
    rw [H,div_one,q,max_eq_left]
    exact max_le (checkStrip ht k) (max_le (checkStrip ht l)
      (max_le (checkStrip ht n) (checkStrip ht r)))
  · unfold score peak
    rw [heq,hoq,ratio_eq (lt_of_lt_of_le hp (le_max_left _ _)), max_eq_left (by linarith),
        sub_sub_cancel,abs_of_nonneg hm]

private lemma genuine {a : Weights} (ha : positive a) (h : chart (cut a) t p m)
    (ht : 0 < t) : (cut a).metric := by
  constructor
  · obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := h.1
    have d : 0 < t/4 := by linarith
    exact ⟨d.trans_le a0,d.trans_le a1,d.trans_le a2,d.trans_le a3,d.trans_le a4,
      d.trans_le a5,d.trans_le a6,d.trans_le a7,d.trans_le a8,d.trans_le a9⟩
  · obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := ha
    dsimp only [cut,tri]
    repeat' constructor
    all_goals linarith

theorem realize {s : ℝ} (h : region t s) :
    ∃ a : Weights, positive a ∧ (cut a).metric ∧ diam (cut a) = 1 ∧
    tval (cut a) = t ∧ score (cut a) = s := by
  obtain ⟨ht,hu,hs,hb⟩ := h
  rcases ht.eq_or_lt with g|g
  · subst t
    have e : s = 0 := by norm_num [ceiling] at hb; linarith
    subst s
    let a : Weights := ⟨1/2,1/2,1/2,1/2,0,0,0,0,0,0⟩
    have d : chart (cut a) 0 4 0 := by norm_num [chart,strip,cut,a]
    have c := certificate d le_rfl (by norm_num) le_rfl
    rw [zero_div] at c
    exact ⟨a,by norm_num [positive,a],by norm_num [Net.metric,tri,cut,a],c⟩
  obtain ⟨p,m,hp,hm,C,H⟩ := highEdge g hu
  let z := 4-t/2
  have hz : 0 < z := by unfold z; linarith
  have hs' := (le_div_iff₀ hp).mp (hb.trans H)
  let r := m - s*p + s*z
  have hr : 0 < r := by
    unfold r
    rcases hs.eq_or_lt with l|l
    · rw [← l]; linarith
    · linarith [mul_pos l hz]
  let u := s*z/r
  have u0 : 0 ≤ u := div_nonneg (mul_nonneg hs hz.le) hr.le
  have u1 : u ≤ 1 := (div_le_one hr).mpr (by unfold r; linarith)
  have cc := interpolate u0 u1 C (lowEdge ht hu)
  rw [bself] at cc
  obtain ⟨a,ha,ca⟩ := cc
  have pp : 0 < blend u p z := by
    unfold blend
    rcases u0.eq_or_lt with l|l
    · rw [← l]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos l hp) (mul_nonneg (sub_nonneg.mpr u1) hz.le)
  have mm : 0 ≤ blend u m 0 := by
    unfold blend; rw [mul_zero,add_zero]; exact mul_nonneg u0 hm.le
  have eq : blend u m 0 / blend u p z = s := by
    rw [div_eq_iff pp.ne']
    have A : u*r = s*z := div_mul_cancel₀ _ hr.ne'
    unfold r at A
    unfold blend
    linarith
  have d := certificate ca ht pp mm
  rw [eq] at d
  exact ⟨a,ha,genuine ha ca g,d⟩

theorem sharp : Sharp := by
  intro t s
  refine ⟨realize,?_⟩
  rintro ⟨a,_,hm,_,rfl,rfl⟩
  exact upper _ hm

#print axioms lowEdge
#print axioms highEdge
#print axioms realize
#print axioms sharp
end Five

import Orient62
noncomputable section
namespace Five
variable {x : Net} {p m D q : ℝ}

private def g (x : Net) := topGap (x.a+x.h) (x.b+x.f) (x.c+x.e)

private lemma topCases (u v w : ℝ) (h : v ≤ u) :
    (topGap u v w = u - max v w ∧ max v w ≤ u) ∨
    (topGap u v w = w - u ∧ u ≤ w) := by
  unfold topGap
  rcases le_total w u with a|a
  · have b := max_le h a
    left
    rw [max_eq_left h, max_eq_left a, max_eq_left]
    · exact ⟨rfl,b⟩
    · exact max_le (by linarith) (by linarith)
  · right
    rw [max_eq_left h, max_eq_right (h.trans a), max_eq_right a, max_eq_right (by linarith : v-w ≤ w-u),
      max_eq_right (by linarith : u-w ≤ w-u)]
    exact ⟨rfl,a⟩

private lemma swapGap (h : Best x p m D q) : m ≤ (x.a+x.h) - (x.b+x.f) := by
  have hh : O x ≤ p-m := h.other.le
  simp only [O, max_le_iff] at hh
  have ht := h.champion
  unfold tour at ht
  linarith [hh.2.2.2.1]

private lemma cross (h : Best x p m D q) (hs : q < m) : x.a+x.h-(x.c+x.e) ≤ q := by
  have u : g x ≤ q := le_trans (le_max_left _ _) h.quartet.le
  have v : x.a+x.h-max (x.b+x.f) (x.c+x.e) ≤ q := le_trans (le_max_left _ _) u
  rcases le_total (x.b+x.f) (x.c+x.e) with a|a
  · rwa [max_eq_right a] at v
  · rw [max_eq_left a] at v
    linarith [swapGap h]

private lemma factor (h : Best x p m D q) : m ≤ 2*q := by
  by_cases a : q < m
  · have h2 := cross h.shift.shift a
    have h3 := cross h.shift.shift.shift a
    dsimp only [R] at h2 h3
    linarith [swapGap h]
  · linarith [h.gap]

private def facets (p m D q : ℝ) :=
  q ≤ D ∧ 4*m + 2*q ≤ p ∧ 3*m + 2*q ≤ 4*D ∧ 2*m + 3*q ≤ 4*D

set_option maxHeartbeats 900000 in
private lemma localFaces (h : Best x p m D q) :
    x.a ≤ (p-3*m)/2 ∧ x.b ≤ (p-3*m)/2 ∧ facets p m D (g x) := by
  have ht := h.champion
  unfold tour at ht
  have ho : O x ≤ p-m := h.other.le
  have hd : diam x ≤ D := h.diameter.le
  have hm := h.met
  have hn := h.gap
  simp only [Net.metric, tri] at hm
  simp only [O, diam, max_le_iff] at ho hd
  obtain ⟨⟨ha,hb,hc,hd0,he,hf,hg,hh,hi,hj⟩,⟨t0,t3,t12⟩,⟨t1,t6,t15⟩,⟨t2,t9,t18⟩,⟨t4,t7,t21⟩,⟨t5,t10,t24⟩,
    ⟨t8,t11,t27⟩,⟨t13,t16,t22⟩,⟨t14,t19,t25⟩,⟨t17,t20,t28⟩,⟨t23,t26,t29⟩⟩ := hm
  obtain ⟨s0,s1,s2,s3,_,s5⟩ := ho
  obtain ⟨da,db,dc,dd,de,df,dg,dh,di,dj⟩ := hd
  refine ⟨by linarith only [ht,t1,t10,t14,s0,s1,s2],
          by linarith only [ht,t1,t14,t28,s1,s2,s3,s5,hn], ?_⟩
  have huv : x.b+x.f ≤ x.a+x.h := by linarith only [ht,s3,hn]
  unfold g
  rcases topCases (x.a+x.h) (x.b+x.f) (x.c+x.e) huv with ⟨eq,_⟩|⟨eq,_⟩
  · rw [eq]
    have r := le_max_right (x.b+x.f) (x.c+x.e)
    have l := le_max_left (x.b+x.f) (x.c+x.e)
    exact ⟨by linarith only [t0,t1,t21,t22,r,l,da,dh],
           by linarith only [ht,t1,t10,t14,t21,t28,s1,s2,r],
           by linarith only [ht,t1,t10,t21,t28,s1,s2,s3,r,da,dh],
           by linarith only [ht,t1,t10,t21,t28,s1,s2,r,l,da,dh]⟩
  · rw [eq]
    exact ⟨by linarith only [dc,de,t6,t7,t12,t13,huv],
           by linarith only [ha,hb,hc,hd0,he,hf,hg,hh,hi,hj,ht,t10,t13,t14,t21,t28,s0,s3,s5,hn,t12],
           by linarith only [ha,hb,hc,hd0,he,hf,hg,hh,hi,hj,ht,t1,t28,s3,s5,dc,de],
           by linarith only [ha,hb,hc,hd0,he,hf,hg,hh,hi,hj,ht,t10,t13,s0,s3,dc,de]⟩

private lemma join {a b : ℝ} (ha : facets p m D a) (hb : facets p m D b) :
    facets p m D (max a b) := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private lemma allFaces (h : Best x p m D q) : q ≤ D ∧ 2*D + 3*m ≤ p ∧
    4*m + 2*q ≤ p ∧ 3*m + 2*q ≤ 4*D ∧ 2*m + 3*q ≤ 4*D := by
  obtain ⟨a,b,u⟩ := localFaces h
  obtain ⟨e,f,v⟩ := localFaces h.shift
  obtain ⟨i1,i2,w⟩ := localFaces h.shift.shift
  obtain ⟨j1,j2,y⟩ := localFaces h.shift.shift.shift
  obtain ⟨k1,k2,z⟩ := localFaces h.shift.shift.shift.shift
  have hd : diam x ≤ (p-3*m)/2 := by
    simp only [diam,max_le_iff]
    exact ⟨a,b,j2,k1,e,f,k2,i1,i2,j1⟩
  rw [h.diameter] at hd
  have hq : facets p m D (Q x) := by
    have l := join u (join v (join w (join y z)))
    dsimp only [g,R] at l
    unfold Q
    convert l using 1
    ac_rfl
  rw [h.quartet] at hq
  exact ⟨hq.1,by linarith,hq.2⟩

theorem bounds : Bounds := by
  intro x hm
  obtain ⟨y,h⟩ := orient x hm
  exact ⟨factor h, (allFaces h).2⟩
#print axioms bounds

lemma ratio_eq {e o : ℝ} (h : 0 < max e o) :
    1 - min e o / max e o = |e-o| / max e o := by
  rw [← div_self h.ne', ← sub_div, max_sub_min_eq_abs, abs_sub_comm o e]
 
private lemma scalar (hm : 0 ≤ m) (hd : 0 < D) (hq : q ≤ D)
    (a : m ≤ 2*q) (b : 2*D + 3*m ≤ p) (c : 4*m + 2*q ≤ p)
    (d : 3*m + 2*q ≤ 4*D) (e : 2*m + 3*q ≤ 4*D) : region (q/D) (m/p) := by
  have hp : 0 < p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have ht := div_nonneg hq0 hd.le
  have hu : q/D ≤ 1 := (div_le_one hd).mpr hq
  refine ⟨ht,hu,div_nonneg hm hp.le,le_min ?_ (le_min ?_ ?_)⟩
  · rw [div_le_div_iff₀ hp (by linarith : 0 < 1+3*(q/D))]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right a hd.le, mul_le_mul_of_nonneg_right b hq0]
  · have u := sub_nonneg.mpr (show q ≤ 2*D by linarith)
    rw [div_le_div_iff₀ hp (by linarith : 0 < 8-q/D)]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right c u, mul_le_mul_of_nonneg_right d hq0]
  · have u := sub_nonneg.mpr (show 3*q ≤ 4*D by linarith)
    rw [div_le_div_iff₀ hp (by linarith : 0 < 16-8*(q/D))]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right c u, mul_le_mul_of_nonneg_right e hq0]

theorem upper : Upper := by
  intro x hm
  obtain ⟨a,b,c,d,e⟩ := bounds x hm
  have hd : 0 < diam x := lt_of_lt_of_le hm.1.1 (le_max_left _ _)
  have hn := abs_nonneg (E x-O x)
  change 0 ≤ raw x at hn
  have hp : 0 < peak x := by linarith
  obtain ⟨y,h⟩ := orient x hm
  have he : score x = raw x / peak x := ratio_eq hp
  rw [he]
  exact scalar hn hd (allFaces h).1 a b c d e

#print axioms ratio_eq
#print axioms upper
end Five

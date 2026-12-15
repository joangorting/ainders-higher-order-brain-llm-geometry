import Angles
noncomputable section
namespace Six

def tri (r s u : ℝ) : Prop := 0 ≤ u ∧ r ≤ s+u ∧ s ≤ r+u ∧ u ≤ r+s
def law (r s u x : ℝ) : Prop := u^2 = r^2+s^2-2*r*s*x
def energy (r s t u v w a b c e : ℝ) :=
  a*b*r^2 + a*c*s^2 + a*e*t^2 + b*c*u^2 + b*e*v^2 + c*e*w^2

theorem cosine {r s u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : tri r s u) :
    ∃ x, unit x ∧ law r s u x := by
  obtain ⟨hu,e,f,g⟩ := h
  rcases hr.eq_or_lt with he|he
  · exact ⟨0,⟨by norm_num,by norm_num⟩,by unfold law; rw [← he,show u=s by linarith]; ring⟩
  rcases hs.eq_or_lt with he'|he'
  · exact ⟨0,⟨by norm_num,by norm_num⟩,by unfold law; rw [← he',show u=r by linarith]; ring⟩
  have hp : 0 < 2*r*s := by positivity
  refine ⟨(r^2+s^2-u^2)/(2*r*s),⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]
    linarith only [mul_nonneg (show 0 ≤ u+r-s by linarith) (show 0 ≤ u+s-r by linarith)]
  · unfold law; rw [mul_div_cancel₀ _ hp.ne']; ring

theorem translate {r s t u v w x y z : ℝ}
    (hu : law r s u x) (hv : law r t v y) (hw : law s t w z)
    (a b c e : ℝ) (he : a+b+c+e=0) :
    energy r s t u v w a b c e = -form x y z (r*b) (s*c) (t*e) := by
  unfold energy form
  rw [show a = -b-c-e by linarith,hu,hv,hw]
  ring

theorem adjust {r s u x : ℝ} (hr : 0 < r) (hs : 0 < s) (h : tri r s u)
    (e : law r s u x) (hx : x < 1) :
    ∃ X : ℝ, 0 ≤ X ∧ (X=0 → u=r+s) ∧ ∀ v : ℝ, 0 ≤ v → x+X*v ≤ 1 →
      let l := r-r/(1+v)
      0 ≤ u-l ∧ law (r-l) s (u-l) (x+X*v) := by
  obtain ⟨_,ha,_,hb⟩ := h
  have hl : r < s+u := by
    refine lt_of_le_of_ne ha (fun h => ?_)
    unfold law at e
    rw [show u=r-s by linarith] at e
    linarith only [e,mul_pos (mul_pos hr hs) (sub_pos.mpr hx)]
  let X := x+(u-r)/s
  have id : 2*r*s*X=(s+u-r)*(s-u+r) := by
    unfold X; unfold law at e
    rw [mul_add,mul_assoc (2*r) s ((u-r)/s),mul_div_cancel₀ _ hs.ne']; linarith
  have hh : 0 < s+u-r := by linarith
  refine ⟨X,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 2*r*s by positivity)
    rw [id]; exact mul_nonneg hh.le (by linarith)
  · intro h0; rw [h0,mul_zero] at id
    have := (mul_eq_zero.mp id.symm).resolve_left hh.ne'
    linarith
  intro v hv hX l
  have den : 0 < 1+v := by positivity
  have eq : (r-l)*(1+v)=r := by unfold l; rw [sub_sub_cancel,div_mul_cancel₀ _ den.ne']
  have hp : 0 < r-l := by unfold l; rw [sub_sub_cancel]; positivity
  have hh' : s*X=s*x+(u-r) := by unfold X; rw [mul_add,mul_div_cancel₀ _ hs.ne']
  have el : l=(r-l)*v := by linarith
  have et : law (r-l) s (u-l) (x+X*v) := by
    unfold law at *
    linarith only [e,congrArg (fun q => 2*(r-l)*v*q) hh',congrArg (fun q => 2*(s*x+u-r)*q) el]
  refine ⟨?_,et⟩
  by_contra! hneg
  unfold law at et
  linarith only [et,
    mul_nonneg (mul_pos hp hs).le (sub_nonneg.mpr hX),
    mul_pos hh (show 0 < s-(r-l)-(u-l) by linarith)]

def Flat (r s t u v w : ℝ) : Prop :=
  ∃ x y z, unit x ∧ unit y ∧ unit z ∧ det x y z = 0 ∧
    law r s u x ∧ law r t v y ∧ law s t w z

def Short (r s t u v w : ℝ) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧ 0 ≤ r-l ∧ 0 ≤ u-l ∧ 0 ≤ v-l ∧ Flat (r-l) s t (u-l) (v-l) w

theorem uncut {r s t u v w : ℝ} (hr : 0 ≤ r) (hu : tri r s u) (hv : tri r t v)
    (h : Flat r s t u v w) : Short r s t u v w :=
  ⟨0,le_rfl,by simpa,by simpa using hu.1,by simpa using hv.1,by simpa⟩

theorem flatten {r s t u v w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : tri r s u) (hv : tri r t v) (hw : tri s t w)
    (test : (∃ a b c e, a+b+c+e=0 ∧ 0 < energy r s t u v w a b c e) →
      ∃ b c e, 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 < energy r s t u v w (-b-c-e) b c e) :
    Short r s t u v w := by
  obtain ⟨x,hx,ex⟩ := cosine hr hs hu
  obtain ⟨y,hy,ey⟩ := cosine hr ht hv
  obtain ⟨z,hz,ez⟩ := cosine hs ht hw
  have h1 : unit 1 := ⟨by norm_num,le_rfl⟩
  rcases hr.eq_or_lt with h|hr
  · apply uncut hr hu hv
    refine ⟨1,z,z,h1,hz,hz,by unfold det; ring,?_,?_,ez⟩ <;>
      unfold law at * <;> simp only [← h] at ex ey ez ⊢ <;> linarith
  rcases hs.eq_or_lt with h|hs
  · apply uncut hr.le hu hv
    refine ⟨1,y,y,h1,hy,hy,by unfold det; ring,?_,ey,?_⟩ <;>
      unfold law at * <;> simp only [← h] at ex ey ez ⊢ <;> linarith
  rcases ht.eq_or_lt with h|ht
  · apply uncut hr.le hu hv
    refine ⟨x,1,x,hx,h1,hx,by unfold det; ring,ex,?_,?_⟩ <;>
      unfold law at * <;> simp only [← h] at ex ey ez ⊢ <;> linarith
  have bad (d : det x y z < 0) : x+y < 0 ∧ x+z < 0 ∧ y+z < 0 := by
    obtain ⟨a,b,c,h⟩ := indefinite hx d
    have he : 0 < energy r s t u v w (-a/r-b/s-c/t) (a/r) (b/s) (c/t) := by
      rw [translate ex ey ez _ _ _ _ (by ring),mul_div_cancel₀ _ hr.ne',
        mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ ht.ne']
      exact neg_pos.mpr h
    obtain ⟨i,j,k,hi,hj,hk,g⟩ := test ⟨-a/r-b/s-c/t,a/r,b/s,c/t,by ring,he⟩
    rw [translate ex ey ez _ _ _ _ (by ring),neg_pos] at g
    have p := mul_nonneg hr.le hi
    have q := mul_nonneg hs.le hj
    have l := mul_nonneg ht.le hk
    refine ⟨opposite hx hz p q l g,opposite hx hy q p l ?_,opposite hy hx l p q ?_⟩ <;>
      unfold form at * <;> linarith only [g]
  by_cases e : det x y z = 0
  · exact uncut hr.le hu hv ⟨x,y,z,hx,hy,hz,e,ex,ey,ez⟩
  have hxy : x < 1 ∧ y < 1 := by
    rcases lt_or_gt_of_ne e with hh|hh
    · have h := (bad hh).1
      constructor <;> linarith [hx.1,hy.1]
    unfold det at hh
    exact ⟨hx.2.lt_of_ne (by intro h; rw [h] at hh; nlinarith [sq_nonneg (y-z)]),
      hy.2.lt_of_ne (by intro h; rw [h] at hh; nlinarith [sq_nonneg (x-z)])⟩
  obtain ⟨X,hX,eX,fX⟩ := adjust hr hs hu ex hxy.1
  obtain ⟨Y,hY,eY,fY⟩ := adjust hr ht hv ey hxy.2
  rcases eq_or_lt_of_le (add_nonneg hX hY) with h|h
  · rw [eX (by linarith),eY (by linarith)]
    refine ⟨r,hr.le,by linarith,by linarith,by linarith,1,z,z,h1,hz,hz,by unfold det; ring,?_,?_,ez⟩ <;>
      unfold law <;> ring
  obtain ⟨j,hj,hf,hg,hd⟩ := hit hx hy hz hX hY h bad
  let l := r-r/(1+j)
  obtain ⟨p,hp⟩ := fX j hj hf.2
  obtain ⟨q,hq⟩ := fY j hj hg.2
  refine ⟨l,sub_nonneg.mpr (div_le_self hr.le (by linarith)),?_,p,q,_,_,_,hf,hg,hz,hd,hp,hq,ez⟩
  unfold l
  rw [sub_sub_cancel]; positivity
end Six
#print axioms Six.cosine
#print axioms Six.translate
#print axioms Six.adjust
#print axioms Six.uncut
#print axioms Six.flatten

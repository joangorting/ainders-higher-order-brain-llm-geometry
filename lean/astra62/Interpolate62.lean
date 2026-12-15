import Bound62
noncomputable section
namespace Five

/-- Linear conditions for diameter witnessed by 01, quartet gap at 0123,
and parity maxima witnessed by the first even and third odd tours. -/
def strip (t u v w : ℝ) : Prop := v ≤ u ∧ u ≤ w+t ∧ w ≤ u+t
def chart (x : Net) (t p m : ℝ) : Prop :=
  (t/4 ≤ x.a ∧ t/4 ≤ x.b ∧ t/4 ≤ x.c ∧ t/4 ≤ x.d ∧ t/4 ≤ x.e ∧
   t/4 ≤ x.f ∧ t/4 ≤ x.g ∧ t/4 ≤ x.h ∧ t/4 ≤ x.i ∧ t/4 ≤ x.j) ∧
  (x.a = 1 ∧ x.b ≤ 1 ∧ x.c ≤ 1 ∧ x.d ≤ 1 ∧ x.e ≤ 1 ∧
   x.f ≤ 1 ∧ x.g ≤ 1 ∧ x.h ≤ 1 ∧ x.i ≤ 1 ∧ x.j ≤ 1) ∧
  (x.a+x.h = x.c+x.e+t ∧ x.b+x.f ≤ x.c+x.e) ∧
  (strip t (x.e+x.j) (x.f+x.i) (x.g+x.h) ∧ strip t (x.d+x.h) (x.c+x.i) (x.b+x.j) ∧
   strip t (x.a+x.j) (x.c+x.g) (x.d+x.f) ∧ strip t (x.d+x.e) (x.b+x.g) (x.a+x.i)) ∧
  (x.a+x.d+x.e+x.h+x.j = p ∧ x.a+x.b+x.f+x.i+x.j ≤ p ∧
   x.a+x.c+x.g+x.h+x.i ≤ p ∧ x.b+x.c+x.e+x.g+x.j ≤ p ∧
   x.b+x.d+x.f+x.g+x.h ≤ p ∧ x.c+x.d+x.e+x.f+x.i ≤ p) ∧
  (x.a+x.c+x.e+x.i+x.j ≤ p-m ∧ x.a+x.d+x.f+x.h+x.i ≤ p-m ∧
   x.a+x.b+x.g+x.h+x.j = p-m ∧ x.b+x.d+x.e+x.f+x.j ≤ p-m ∧
   x.b+x.c+x.f+x.g+x.i ≤ p-m ∧ x.c+x.d+x.e+x.g+x.h ≤ p-m)

def Cert (t p m : ℝ) : Prop := ∃ a : Weights, positive a ∧ chart (cut a) t p m

def blend (u a b : ℝ) := u*a + (1-u)*b

private lemma badd (u a b c d : ℝ) : blend u a b + blend u c d = blend u (a+c) (b+d) := by
  unfold blend; ring
private lemma bsub (u a b c d : ℝ) : blend u a b - blend u c d = blend u (a-c) (b-d) := by
  unfold blend; ring
private lemma bdiv (u a b : ℝ) : blend u a b / 4 = blend u (a/4) (b/4) := by
  unfold blend; ring
lemma bself (u a : ℝ) : blend u a a = a := by unfold blend; ring

private def mix (u : ℝ) (a b : Weights) : Weights :=
  ⟨blend u a.u b.u,blend u a.v b.v,blend u a.w b.w,blend u a.z b.z,blend u a.l b.l,
   blend u a.k b.k,blend u a.r b.r,blend u a.s b.s,blend u a.y b.y,blend u a.b b.b⟩

set_option maxHeartbeats 1300000 in
theorem interpolate {t p m t' p' m' u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (h : Cert t p m) (k : Cert t' p' m') :
    Cert (blend u t t') (blend u p p') (blend u m m') := by
  obtain ⟨a,ha,xa⟩ := h
  obtain ⟨b,hb,xb⟩ := k
  have cmp {r s v w : ℝ} (j : r ≤ v) (l : s ≤ w) : blend u r s ≤ blend u v w :=
    add_le_add (mul_le_mul_of_nonneg_left j hu) (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hv))
  have eq {r s v w : ℝ} (j : r = v) (l : s = w) : blend u r s = blend u v w := by rw [j,l]
  have low {r s : ℝ} (j : 0 ≤ r) (l : 0 ≤ s) : 0 ≤ blend u r s := by
    simpa only [bself] using cmp j l
  have high {r s : ℝ} (j : r ≤ 1) (l : s ≤ 1) : blend u r s ≤ 1 := by
    simpa only [bself] using cmp j l
  have hit {r s : ℝ} (j : r = 1) (l : s = 1) : blend u r s = 1 := by rw [j,l,bself]
  refine ⟨mix u a b,?_⟩
  simp only [positive, chart, strip, cut, mix, badd, bsub, bdiv] at ha hb xa xb ⊢
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hb
  obtain ⟨⟨aa,ab,ac,ad,ae,af,ag,ah,ai,aj⟩,⟨ak,al,am,an,ao,ap,aq,ar,as',at'⟩,⟨au,av⟩,
    ⟨⟨aw,ax,ay⟩,⟨az,aA,aB⟩,⟨aC,aD,aE⟩,aF,aG,aH⟩,
    ⟨aI,aJ,aK,aL,aM,aN⟩,aO,aP,aQ,aR,aS,aT⟩ := xa
  obtain ⟨⟨ba,bb,bc,bd,be,bf,bg,bh,bi,bj⟩,⟨bk,bl,bm,bn,bo,bp,bq,br,bs',bt'⟩,⟨bu,bv⟩,
    ⟨⟨bw,bx,by'⟩,⟨bz,bA,bB⟩,⟨bC,bD,bE⟩,bF,bG,bH⟩,
    ⟨bI,bJ,bK,bL,bM,bN⟩,bO,bP,bQ,bR,bS,bT⟩ := xb
  exact ⟨⟨low a0 b0,low a1 b1,low a2 b2,low a3 b3,low a4 b4,low a5 b5,low a6 b6,
           low a7 b7,low a8 b8,low a9 b9⟩,
         ⟨cmp aa ba,cmp ab bb,cmp ac bc,cmp ad bd,cmp ae be,cmp af bf,cmp ag bg,
           cmp ah bh,cmp ai bi,cmp aj bj⟩,
         ⟨hit ak bk,high al bl,high am bm,high an bn,high ao bo,high ap bp,high aq bq,
           high ar br,high as' bs',high at' bt'⟩,
         ⟨eq au bu,cmp av bv⟩,
         ⟨⟨cmp aw bw,cmp ax bx,cmp ay by'⟩,⟨cmp az bz,cmp aA bA,cmp aB bB⟩,
           ⟨cmp aC bC,cmp aD bD,cmp aE bE⟩,cmp aF bF,cmp aG bG,cmp aH bH⟩,
         ⟨eq aI bI,cmp aJ bJ,cmp aK bK,cmp aL bL,cmp aM bM,cmp aN bN⟩,
         cmp aO bO,cmp aP bP,eq aQ bQ,cmp aR bR,cmp aS bS,cmp aT bT⟩

#print axioms bself
#print axioms interpolate
end Five

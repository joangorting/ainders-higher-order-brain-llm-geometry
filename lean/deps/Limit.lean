import Graphs
noncomputable section
namespace Six
open TestSix OAI.Computability.VPVNP.WireTensor ExactRate Filter
open scoped Topology
universe u
variable {k : Type u} [Field k] {m n q : ℕ} [NeZero m] [NeZero n]

def domain (S : Rows m) (T : Rows n) := {r : ℝ | ∀ d : Map4,
    (∀ i, d i i = 0) → (∀ i j, d i j = d j i) → (∀ i j, 0 ≤ d i j) →
    (∀ i j l, d i j ≤ d i l + d l j) →
    (∀ i j l n (a b c e : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e → a+b = c+e →
      a*b*d i j^2 + c*e*d l n^2 ≤
        a*c*d i l^2 + a*e*d i n^2 + b*c*d j l^2 + b*e*d j n^2) →
    ∀ j, ∃ i, r * cost d (T j) ≤ cost d (S i)}

theorem compare (S : Rows m) (T : Rows n) {r : ℝ} (hr : r ∈ domain S T)
    {d : Map4} (h : Rules d) : r * peak T d ≤ peak S d := by
  obtain ⟨j,hj⟩ := at_peak T d
  obtain ⟨a,b,c,e,f⟩ := h
  obtain ⟨i,hi⟩ := hr d a b c e f j
  rw [hj]
  exact hi.trans (le_peak S d i)

theorem greatest (S : Rows m) (T : Rows n) (ht : cover T) :
    IsGreatest (domain S T) (sSup (domain S T)) ∧ 0 ≤ sSup (domain S T) := by
  have zero : 0 ∈ domain S T := by
    intro d a b c e f j
    exact ⟨0,by rw [zero_mul]; exact cost_pos ⟨a,b,c,e,f⟩ _⟩
  have bdd : BddAbove (domain S T) := by
    let F : Pt ℚ := flatteningPoint 0
    have pos : 0 < high T F := lt_of_lt_of_le (by norm_num) (floor T ht F)
    exact ⟨high S F / high T F, fun _ hh => (le_div_iff₀ pos).mpr (compare S T hh (actual F))⟩
  refine ⟨⟨?_,fun _ h => le_csSup bdd h⟩,le_csSup bdd zero⟩
  intro d a b c e f j
  obtain ⟨i,hi⟩ := at_peak S d
  refine ⟨i,?_⟩
  rw [← hi]
  rcases (cost_pos ⟨a,b,c,e,f⟩ (T j)).eq_or_lt with he|he
  · rw [← he,mul_zero,hi]; exact cost_pos ⟨a,b,c,e,f⟩ _
  rw [← le_div_iff₀ he]
  apply csSup_le ⟨0,zero⟩
  intro r hr
  obtain ⟨l,hl⟩ := hr d a b c e f j
  exact (le_div_iff₀ he).mpr (hl.trans (le_peak S d l))

theorem admissible (hp : OAI.Hierarchy.HasSpectralFlat k 2) (ha : Anchor k)
    (S : Rows m) (T : Rows n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ F : Pt k, r * high T F ≤ high S F) : r ∈ domain S T := by
  intro d a b c e f j
  obtain ⟨F,u,hu,eq⟩ := sufficient hp ha d ⟨a,b,c,e,f⟩
  obtain ⟨i,hi⟩ := at_peak S F.wireDistance
  have he := (mul_le_mul_of_nonneg_left (le_peak T F.wireDistance j) hr).trans (h F)
  rw [high,hi] at he
  have hh (g : Graph) : cost d g = u*cost F.wireDistance g := by
    induction g with
    | nil => simp [cost]
    | cons p g ih =>
      unfold cost at *
      simp only [List.map_cons,List.sum_cons,ih,mul_add]
      rw [eq]
  refine ⟨i,?_⟩
  rw [hh,hh]
  linarith only [mul_le_mul_of_nonneg_left he hu]

def R (k : Type u) [Field k] (S : Rows m) (T : Rows n) (q : ℕ) :=
  rate (flags k q m S) (flags k q n T)
def limit (S : Rows m) (T : Rows n) := sSup (domain S T)

theorem lower_window (k : Type u) [Field k] (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T) (hq : 2 ≤ q) :
    limit S T - (9*limit S T*Real.log n)/Real.log q ≤ R k S T q := by
  apply lower (supplies k S hm hq) (supplies k T hn hq)
  intro F
  have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  obtain ⟨g,hr⟩ := greatest S T ht
  have hr' : 0 ≤ limit S T := hr
  have hl := (logs F S hq).1
  obtain ⟨hx,hy⟩ := logs F T hq
  have hh : limit S T * high T F ≤ high S F := compare S T g.1 (actual F)
  have he : 1/9 ≤ high T F := floor T ht F
  have ht' : 1/9 * Real.log q ≤ Real.log (F.value (flags k q n T)) :=
    (mul_le_mul_of_nonneg_right he lq.le).trans hx
  have pos : 0 < Real.log (F.value (flags k q n T)) := lt_of_lt_of_le (by positivity) ht'
  have ln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  let e := (9*limit S T*Real.log n)/Real.log q
  have en : 0 ≤ e := by unfold e; positivity
  have eq : e*Real.log q = 9*limit S T*Real.log n := div_mul_cancel₀ _ lq.ne'
  rw [priceRatio,le_div_iff₀ pos]
  change (limit S T - e) * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hy hr',mul_le_mul_of_nonneg_right hh lq.le,hl,
    mul_le_mul_of_nonneg_left ht' en,eq]

theorem upper_window (hp : OAI.Hierarchy.HasSpectralFlat k 2) (ha : Anchor k) (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T) (hq : 2 ≤ q) :
    R k S T q ≤ limit S T + 9*Real.log m/Real.log q := by
  rw [← sub_le_iff_le_add]
  obtain ⟨g,hr⟩ := greatest S T ht
  let r := R k S T q - 9*Real.log m/Real.log q
  by_cases e : 0 ≤ r
  · apply g.2
    apply admissible hp ha S T e
    intro F
    have lq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
    have ln : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have he : 1/9 ≤ high T F := floor T ht F
    have h := (prop_5_2 (supplies k S hm hq) (supplies k T hn hq)).2 (Set.mem_range_self F)
    rw [priceRatio,le_div_iff₀ (Real.log_pos (value_gt_one (supplies k T hn hq) F))] at h
    change R k S T q * _ ≤ _ at h
    have hR : 0 ≤ R k S T q := by unfold r at e; linarith [show 0 ≤ 9*Real.log m/Real.log q by positivity]
    apply le_of_mul_le_mul_right _ lq
    unfold r
    rw [sub_mul,sub_mul,mul_right_comm (9*Real.log m/Real.log q),div_mul_cancel₀ _ lq.ne']
    linarith only [h,mul_le_mul_of_nonneg_left (logs F T hq).1 hR,
      (logs F S hq).2,mul_le_mul_of_nonneg_right he ln]
  · exact (le_of_not_ge e).trans hr

theorem convergence (hp : OAI.Hierarchy.HasSpectralFlat k 2) (ha : Anchor k) (S : Rows m) (T : Rows n)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (ht : cover T) :
    IsGreatest (domain S T) (limit S T) ∧ Tendsto (R k S T) atTop (𝓝 (limit S T)) := by
  refine ⟨(greatest S T ht).1,?_⟩
  have hl : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u (a : ℝ) : Tendsto (fun q : ℕ => limit S T+a/Real.log q) atTop (𝓝 (limit S T)) :=
    by simpa using ((tendsto_const_nhds (x := limit S T)).add ((tendsto_const_nhds (x := a)).div_atTop hl))
  have l (a : ℝ) : Tendsto (fun q : ℕ => limit S T-a/Real.log q) atTop (𝓝 (limit S T)) :=
    by simpa using ((tendsto_const_nhds (x := limit S T)).sub ((tendsto_const_nhds (x := a)).div_atTop hl))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (l (9*limit S T*Real.log n)) (u (9*Real.log m))
  · exact (eventually_ge_atTop 2).mono fun _ hq => lower_window k S T hm hn ht hq
  · exact (eventually_ge_atTop 2).mono fun _ hq => upper_window hp ha S T hm hn ht hq

theorem check_limit (k : Type u) [Field k] (hp : OAI.Hierarchy.HasSpectralFlat k 2)
    (ha : Anchor k) : LimitLaw k := by
  intro m n hm hn S T _ ht
  let : NeZero m := ⟨by omega⟩
  let : NeZero n := ⟨by omega⟩
  exact convergence hp ha S T hm hn ht
end Six
#print axioms Six.compare
#print axioms Six.greatest
#print axioms Six.admissible
#print axioms Six.lower_window
#print axioms Six.upper_window
#print axioms Six.convergence
#print axioms Six.check_limit

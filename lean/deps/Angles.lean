import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Six

def det (x y z : ℝ) := 1 + 2*x*y*z - x^2 - y^2 - z^2
def form (x y z a b c : ℝ) := a^2+b^2+c^2+2*x*a*b+2*y*a*c+2*z*b*c
def unit (x : ℝ) := -1 ≤ x ∧ x ≤ 1

theorem unit_sq {x : ℝ} (h : unit x) : 0 ≤ 1-x^2 := by
  nlinarith [h.1,h.2]

theorem indefinite {x y z : ℝ} (hx : unit x) (h : det x y z < 0) :
    ∃ a b c, form x y z a b c < 0 := by
  let d := 1-x^2
  have hd : 0 ≤ d := unit_sq hx
  have key (b c : ℝ) :
      form x y z (-x*b-y*c) b c = d*b^2+2*(z-x*y)*b*c+(1-y^2)*c^2 := by
    unfold form d; ring
  rcases hd.eq_or_lt with he|he
  · have nz : z-x*y ≠ 0 := by
      intro e
      have hh : det x y z = d*(1-y^2)-(z-x*y)^2 := by unfold det d; ring
      rw [← he,e] at hh
      linarith
    let b := -1/(z-x*y)
    refine ⟨-x*b-y*1,b,1,?_⟩
    rw [key,← he]
    have hb : (z-x*y)*b = -1 := mul_div_cancel₀ _ nz
    nlinarith only [hb,sq_nonneg y]
  · refine ⟨-x*(x*y-z)-y*d,x*y-z,d,?_⟩
    rw [key,show d*(x*y-z)^2+2*(z-x*y)*(x*y-z)*d+(1-y^2)*d^2 = d*det x y z by
      unfold d det; ring]
    exact mul_neg_of_pos_of_neg he h

theorem opposite {x y z a b c : ℝ} (hx : unit x) (hz : unit z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : form x y z a b c < 0) : x+y < 0 := by
  by_contra! he
  unfold form at h
  linarith only [h, sq_nonneg (a+x*(b-c)),mul_nonneg (unit_sq hx) (sq_nonneg (b-c)),
    mul_nonneg he (mul_nonneg ha hc),mul_nonneg (show 0 ≤ z+1 by linarith [hz.1]) (mul_nonneg hb hc)]

theorem boundary {x y z : ℝ} (hz : unit z) (e : x+y=0) (a : x+z ≤ 0) (b : y+z ≤ 0) :
    0 ≤ det x y z := by
  have c : 0 ≤ 1-z-2*x^2 := by
    linarith only [a,b,e,unit_sq hz,mul_nonneg (show 0 ≤ -z-x by linarith)
      (show 0 ≤ -z+x by linarith),hz.1,hz.2,
      mul_nonneg (show 0 ≤ 1+z by linarith [hz.1]) (show 0 ≤ 1-2*z by linarith)]
  rw [show y = -x by linarith]
  unfold det
  linarith only [mul_nonneg (show 0 ≤ 1+z by linarith [hz.1]) c]

theorem hit {x y z X Y : ℝ} (hx : unit x) (hy : unit y) (hz : unit z)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hp : 0 < X+Y)
    (bad : det x y z < 0 → x+y < 0 ∧ x+z < 0 ∧ y+z < 0) :
    ∃ v : ℝ, 0 ≤ v ∧ unit (x+X*v) ∧ unit (y+Y*v) ∧ det (x+X*v) (y+Y*v) z = 0 := by
  let f := fun v : ℝ => x+X*v
  let g := fun v : ℝ => y+Y*v
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have cd : Continuous (fun v => det (f v) (g v) z) := by unfold det; fun_prop
  have aux (w : ℝ) (_hw : 0 ≤ w) (hf : f w ≤ 1) (hg : g w ≤ 1)
      (root : ∃ v ∈ Set.Icc (0:ℝ) w, det (f v) (g v) z = 0) :
      ∃ v : ℝ, 0 ≤ v ∧ unit (f v) ∧ unit (g v) ∧ det (f v) (g v) z = 0 := by
    obtain ⟨v,⟨hv,hle⟩,eq⟩ := root
    unfold f g at *
    exact ⟨v,hv,⟨by linarith [hx.1,mul_nonneg hX hv],by linarith [mul_le_mul_of_nonneg_left hle hX]⟩,
      ⟨by linarith [hy.1,mul_nonneg hY hv],by linarith [mul_le_mul_of_nonneg_left hle hY]⟩,eq⟩
  rcases lt_or_ge (det x y z) 0 with hn|hn
  · obtain ⟨h1,h2,h3⟩ := bad hn
    let M := fun v => max (f v + g v) (max (f v+z) (g v+z))
    let l := -(x+y)/(X+Y)
    have hl : 0 ≤ l := div_nonneg (by linarith) hp.le
    have e : (X+Y)*l = -(x+y) := mul_div_cancel₀ _ hp.ne'
    have hM : Continuous M := by unfold M; fun_prop
    have low : M 0 ≤ 0 := by simp [M,f,g,h1.le,h2.le,h3.le]
    have high : 0 ≤ M l := le_max_of_le_left (by unfold f g; linarith)
    obtain ⟨w,⟨hw,_⟩,ew⟩ := intermediate_value_Icc hl hM.continuousOn ⟨low,high⟩
    obtain ⟨a,b,c⟩ := (show f w+g w ≤ 0 ∧ f w+z ≤ 0 ∧ g w+z ≤ 0 by
      simpa only [M,max_le_iff] using ew.le)
    have hf : unit (f w) := ⟨by unfold f; linarith [hx.1,mul_nonneg hX hw],by linarith [hz.1]⟩
    have hg : unit (g w) := ⟨by unfold g; linarith [hy.1,mul_nonneg hY hw],by linarith [hz.1]⟩
    have hi : 0 ≤ det (f w) (g w) z := by
      unfold M at ew
      rcases le_total (g w+z) (f w+z) with he|he
      · rw [max_eq_left he] at ew
        rcases max_choice (f w+g w) (f w+z) with h|h <;> rw [h] at ew
        · exact boundary hz ew b c
        · have r := boundary hg ew a (by linarith)
          unfold det at *; linarith only [r]
      · rw [max_eq_right he] at ew
        rcases max_choice (f w+g w) (g w+z) with h|h <;> rw [h] at ew
        · exact boundary hz ew b c
        · have r := boundary hf ew (by linarith) (by linarith)
          unfold det at *; linarith only [r]
    exact aux w hw hf.2 hg.2 (intermediate_value_Icc hw cd.continuousOn
      ⟨by simpa [f,g] using hn.le,hi⟩)
  · let M := fun v => max (f v) (g v)
    let l := (2-x-y)/(X+Y)
    have hl : 0 ≤ l := div_nonneg (by linarith [hx.2,hy.2]) hp.le
    have e : (X+Y)*l = 2-x-y := mul_div_cancel₀ _ hp.ne'
    have hM : Continuous M := cf.max cg
    have low : M 0 ≤ 1 := by simp [M,f,g,hx.2,hy.2]
    have high : 1 ≤ M l := by
      unfold M f g
      rcases le_total (x+X*l) (y+Y*l) with h|h
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
    obtain ⟨w,⟨hw,_⟩,ew⟩ := intermediate_value_Icc hl hM.continuousOn ⟨low,high⟩
    obtain ⟨hf,hg⟩ := max_le_iff.mp ew.le
    have hi : det (f w) (g w) z ≤ 0 := by
      unfold M at ew
      rcases max_choice (f w) (g w) with h|h <;> rw [h] at ew
      · rw [ew]; unfold det; linarith only [sq_nonneg (g w-z)]
      · rw [ew]; unfold det; linarith only [sq_nonneg (f w-z)]
    exact aux w hw hf hg (intermediate_value_Icc' hw cd.continuousOn
      ⟨hi,by simpa [f,g] using hn⟩)
end Six
#print axioms Six.unit_sq
#print axioms Six.indefinite
#print axioms Six.opposite
#print axioms Six.boundary
#print axioms Six.hit

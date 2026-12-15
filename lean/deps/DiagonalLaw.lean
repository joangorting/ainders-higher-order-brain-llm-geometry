import ClassEval

noncomputable section
namespace FiveProof
open C5Spec RectangleSite OAI.LinearAlgebra.SpectralBooks.SiteTensor
universe u
variable {k : Type u} [Field k] {q : ℕ}

abbrev Term := ℕ × ℕ
def deg (i : Term) := i.1+i.2
def mass (A : Finset Term) (c : Term → ℕ) (n : ℕ) := ∑ i ∈ A with deg i = n, c i

theorem collapse (k : Type u) [Field k] (q : ℕ) {J : Type} [Fintype J] [Nonempty J]
    (p : V → J) (hp : Function.Surjective p) (hn : ¬Function.Injective p)
    (A : Finset Term) (c : Term → ℕ) :
    groupClass p (build k q A c) =
      ∑ n ∈ A.image deg, (mass A c n : TensorClass.{0} J k) *
        groupClass p (ofRaw (raw (S k q))) ^ n := by
  let G := groupRingHom.{0} (K := k) p hp
  have he : G (ofRaw (raw (T k q))) = G (ofRaw (raw (S k q))) :=
    (ofRaw_eq_iff.mpr (merge k q J p hp hn)).symm
  change G (build k q A c) = ∑ n ∈ A.image deg, (mass A c n : TensorClass.{0} J k) *
    G (ofRaw (raw (S k q))) ^ n
  simp only [build,map_sum,map_pow,map_mul,map_natCast,he,mul_assoc,← pow_add]
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ i ∈ A, deg i ∈ A.image deg from fun i hi => Finset.mem_image_of_mem deg hi)]
  apply Finset.sum_congr rfl
  intro n _
  rw [mass,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show i.1+i.2=n from (Finset.mem_filter.mp hi).2]

theorem merge_by_degree {A : Finset Term} {c d : Term → ℕ} (h : ∀ n, mass A c n = mass A d n)
    (k : Type u) [Field k] (q : ℕ) (J : Type) [Fintype J] (p : V → J)
    (hp : Function.Surjective p) (hn : ¬Function.Injective p) :
    groupClass p (build k q A c) = groupClass p (build k q A d) := by
  let : Nonempty J := ⟨p 0⟩
  rw [collapse k q p hp hn,collapse k q p hp hn]
  exact Finset.sum_congr rfl fun n _ => by rw [h n]

def diagPoly (A : Finset Term) (c : Term → ℕ) : Polynomial ℝ :=
  ∑ n ∈ A.image deg, Polynomial.monomial n (mass A c n : ℝ)

theorem read_mass (A : Finset Term) (c : Term → ℕ) (n : ℕ) :
    (diagPoly A c).coeff n = (mass A c n : ℝ) := by
  simp only [diagPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    have e : mass A c n = 0 := Finset.sum_eq_zero fun i hi =>
      False.elim (h (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩))
    rw [e,Nat.cast_zero]

theorem eval_diag (k : Type u) [Field k] {q : ℕ} (hq : 2 ≤ q)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ f : TensorClass.{0} (Fin 3) k →+* ℝ, ∀ (A : Finset Term) (c : Term → ℕ),
      f (groupClass triple (build k q A c)) = (diagPoly A c).eval (z q t) := by
  obtain ⟨F,hF⟩ := triple_value k hq t ht
  refine ⟨price F,fun A c => ?_⟩
  rw [collapse k q triple onto proper]
  simp only [map_sum,map_mul,map_pow,map_natCast,hF,diagPoly,Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]

theorem three (k : Type u) [Field k] (q : ℕ) (hq : 2 ≤ q) : Three k q := by
  intro A c d
  constructor
  · intro h
    have hm : StrictAnti (z q) := by
      intro a b hab
      have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
      have := Real.rpow_lt_rpow_of_exponent_lt hq' (show 4-2*b < 4-2*a by linarith)
      unfold z; linarith
    have he : diagPoly A c = diagPoly A d := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Infinite.image hm.injective.injOn (Set.Icc_infinite (show (0:ℝ)<1 by norm_num))).mono
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨f,hf⟩ := eval_diag k hq t ht
      exact (hf A c).symm.trans ((congrArg f h).trans (hf A d))
    intro n
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff n) he
    change (diagPoly A c).coeff n = (diagPoly A d).coeff n at hc
    rw [read_mass,read_mass] at hc
    exact_mod_cast hc
  · exact fun h => merge_by_degree h k q _ triple onto proper

theorem quotient (k : Type u) [Field k] (q : ℕ) (hq : 2 ≤ q) : QuotientLaw k q := by
  intro A c d
  exact ⟨fun h => (three k q hq A c d).mp (h _ triple onto proper),
    fun h => merge_by_degree h k q⟩

end FiveProof
#print axioms FiveProof.collapse
#print axioms FiveProof.merge_by_degree
#print axioms FiveProof.read_mass
#print axioms FiveProof.eval_diag
#print axioms FiveProof.three
#print axioms FiveProof.quotient

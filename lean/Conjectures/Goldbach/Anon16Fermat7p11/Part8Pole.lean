import Conjectures.Goldbach.Anon16Fermat7p11.Part8Infinity

noncomputable section
namespace F711.Infinity
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : IsDedekindDomain (Coord d0) :=
  coord_dedekind (by rw [LocalD0.deg]; decide) LocalD0.irred.separable.squarefree

def test (v : K) : Coord d0 := ⟨(C piC*X)^5,C v⟩

theorem test_mem {x y v : K} (hv : (piC*x)^5 = v*y) :
    test v ∈ conjIdeal (D0.pairIdeal d0 (X-C x) (C y)) := by
  apply conj_mem.mpr
  have h : X-C x ∣ (C piC*X)^5-C v*C y := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simp [hv]
  obtain ⟨a,ha⟩ := h
  have e : star (test v) = base d0 a * base d0 (X-C x) +
      base d0 (-C v)*D0.sectionY d0 (C y) := by
    apply QuadraticAlgebra.ext
    · change (C piC*X)^5+0*C v = a*(X-C x)+d0*0*0+(-C v*(-C y)+d0*0*1)
      linear_combination ha
    · change -(C v) = a*0+0*(X-C x)+0*0*0+(-C v*1+0*(-C y)+0*0*1)
      ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by
    exact Set.mem_insert _ _))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem test_degree (v : K) : (test v).norm.natDegree ≤ 11 := by
  rw [norm_formula]
  change (((C piC*X)^5)^2-d0*C v^2).natDegree ≤ 11
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow,natDegree_pow,natDegree_C_mul pi_ne,natDegree_X]
    decide
  · apply (natDegree_mul_le).trans
    rw [LocalD0.deg,natDegree_pow,natDegree_C]

theorem principal_data {x y v : K} (on : OnD x y) (hv : (piC*x)^5 = v*y)
    (ht : Torsion (abel d0 x y)) :
    ∃ (n : ℕ) (z : Coord d0), 0 < n ∧ z ≠ 0 ∧
      (X-C x)^n ∣ z.norm ∧ z.norm.natDegree ≤ n ∧
      (X-C x)^n ∣ (z*test v^n).im := by
  let I := D0.pairIdeal d0 (X-C x) (C y)
  have hi : I ≠ 0 := D0.pair_ne _ _ _
  have hd : X-C x ∣ d0-(C y)^2 := by
    rw [dvd_iff_isRoot,IsRoot.def]
    simp [d0]
    unfold OnD at on
    linear_combination -on/7
  have hc : IsCoprime d0 (X-C x) := by
    apply LocalD0.irred.coprime_iff_not_dvd.mpr
    intro hdv
    have hl := natDegree_le_of_dvd hdv (X_sub_C_ne_zero x)
    rw [LocalD0.deg,natDegree_X_sub_C] at hl
    omega
  have hI : I * conjIdeal I = Ideal.span {base d0 (X-C x)} := pair_product hc hd
  obtain ⟨n,hn,ht⟩ := ht
  have pow_cls (k : ℕ) : cls (I^k) = k • abel d0 x y := by
    induction k with
    | zero => simpa using cls_principal (1:Coord d0)
    | succ k ih =>
      rw [pow_succ,cls_mul (pow_ne_zero _ hi) hi,ih,succ_nsmul]
      rfl
  obtain ⟨z,hz,he⟩ := LocalD0.principal (I := I^n) (pow_ne_zero _ hi) ((pow_cls n).trans ht)
  have hp : I^n * conjIdeal (I^n) = Ideal.span {base d0 ((X-C x)^n)} := by
    rw [conj_map,Ideal.map_pow,← conj_map,← mul_pow,hI,Ideal.span_singleton_pow,map_pow]
  have eq := hp
  rw [he,principal_product] at eq
  refine ⟨n,z,hn,hz,base_dvd (p := d0) (Ideal.span_singleton_le_span_singleton.mp eq.le),
    ?_,?_⟩
  · have hdv := base_dvd (p := d0) (Ideal.span_singleton_le_span_singleton.mp eq.ge)
    have hl := natDegree_le_of_dvd hdv (pow_ne_zero _ (X_sub_C_ne_zero x))
    simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using hl
  · have hm : z ∈ I^n := by rw [he]; exact Ideal.mem_span_singleton_self _
    have ht' : test v^n ∈ conjIdeal (I^n) := by
      rw [conj_map,Ideal.map_pow,← conj_map]
      exact Ideal.pow_mem_pow (test_mem hv) _
    have h := Ideal.mul_mem_mul hm ht'
    rw [hp,Ideal.mem_span_singleton] at h
    obtain ⟨g,hg⟩ := h
    exact ⟨g.im,by rw [hg]; exact (J4.scalar _ _).2⟩


def substX := compRingHom (C piC⁻¹*X)

theorem subst_deg (a : K[X]) : (substX a).natDegree = a.natDegree := by
  change (a.comp _).natDegree = _
  rw [natDegree_comp,natDegree_C_mul (inv_ne_zero pi_ne),natDegree_X,mul_one]

theorem subst_ne {a : K[X]} (ha : a ≠ 0) : substX a ≠ 0 := by
  intro h
  have h0 := subst_deg a
  rw [h,natDegree_zero] at h0
  rw [eq_C_of_natDegree_eq_zero h0.symm] at h ha
  exact ha (by simpa [substX,compRingHom] using h)

theorem subst_C (x : K) : substX (C x) = C x := C_comp
theorem subst_X : substX X = C piC⁻¹*X := X_comp

theorem power {p : R[X]} {v : K} (hp : p.map inc = C v^2*substX d0) (n : ℕ) :
    substX (test v ^ n).re = (Hx p ^ n).re.map inc ∧
    substX (test v ^ n).im = C v * (Hx p ^ n).im.map inc := by
  induction n with
  | zero => simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | succ n ih =>
    have h1 : substX (test v).re = X^5 := by
      change substX ((C piC*X)^5) = _
      rw [map_pow,map_mul,subst_C,subst_X,← mul_assoc,← map_mul,mul_inv_cancel₀ pi_ne,map_one,one_mul]
    have h2 : substX (test v).im = C v := subst_C v
    rw [pow_succ,pow_succ]
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,map_add,
      map_mul,ih.1,ih.2,h1,h2,Polynomial.map_add,Polynomial.map_mul,hp]
    change _ = _ * (X^5 : R[X]).map inc + _ * _ * (1 : R[X]).map inc ∧
      _ = C v * (_ * (1 : R[X]).map inc + _ * (X^5 : R[X]).map inc)
    rw [Polynomial.map_pow,map_X,Polynomial.map_one]
    constructor <;> ring

theorem norm_degree {z : Coord d0} {n : ℕ} (hz : z.norm.natDegree ≤ n) (v : K)
    (hne : (z*test v^n).im ≠ 0) : 11+2*(z*test v^n).im.natDegree ≤ 12*n := by
  apply ((J4.norm_bounds LocalD0.deg _).2 hne).trans
  rw [map_mul,map_pow]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  have := Nat.mul_le_mul_left n (test_degree v)
  omega

end F711.Infinity
end

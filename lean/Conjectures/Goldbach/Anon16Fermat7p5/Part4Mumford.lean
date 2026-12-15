import Conjectures.Goldbach.Anon16Fermat7p5.Part4Parity

noncomputable section
namespace Fermat75
open Polynomial

def Target (p : K[X]) : Prop := p = c3 ∨ p = d2 ∨ p = d4

/-- Reduced Mumford representatives, including the identity polynomial. -/
def Represents (p u : K[X]) : Prop :=
  u.Monic ∧ u.natDegree ≤ 2 ∧ IsCoprime u p ∧ ∃ v : K[X], u ∣ p - v^2

/-- The leading coefficient corrects the change to a monic quintic. -/
def value (p u : K[X]) : AdjoinRoot p :=
  AdjoinRoot.mk p (C ((-p.leadingCoeff)^u.natDegree) * u)

def Same (p u v : K[X]) : Prop :=
  ∃ w : AdjoinRoot p, value p u = value p v * w^2

def TwoClasses (p : K[X]) : Prop :=
  ∀ u v : K[X], Represents p u → Represents p v →
    Same p u 1 ∨ Same p v 1 ∨ Same p u v

namespace Descent

/- Field computations and the norm criterion adapted from the local
Anon16Fermat7p11 draft, Part5Field and Part5Ideals. -/
/-- The valuation at 2 of the absolute norm. -/
def v (a : K) : ℤ := padicValRat 2 (Algebra.norm ℚ a)

theorem v_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    v (a*b) = v a + v b := by
  unfold v
  rw [map_mul, padicValRat.mul (Algebra.norm_ne_zero_iff.mpr ha)
    (Algebra.norm_ne_zero_iff.mpr hb)]

theorem v_pow (a : K) (n : ℕ) : v (a^n) = n * v a := by
  unfold v
  rw [map_pow, padicValRat.pow]

theorem v_nat (n : ℕ) : v (n : K) = 3 * padicValRat 2 (n : ℚ) := by
  unfold v
  rw [Algebra.norm_natCast, Fermat75.degree, padicValRat.pow]
  norm_num

theorem v_int {a : K} (ha : IsIntegral ℤ a) : 0 ≤ v a := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ ha)
  unfold v
  rw [← hz, algebraMap_int_eq, Int.coe_castRingHom, padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem v_unit {a b : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (h : a*b = 1) : v a = 0 := by
  have h' : a*b ≠ 0 := h ▸ one_ne_zero
  have he := v_mul (left_ne_zero_of_mul h') (right_ne_zero_of_mul h')
  rw [h, show v 1 = 0 by simp [v]] at he
  linarith [v_int ha, v_int hb]

/-- Applies to all three binomials, without assuming integral coefficients. -/
theorem binomial {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : ¬ (5 : ℤ) ∣ v b - v a) :
    Irreducible (C a * X^5 - C b) := by
  have hu : IsUnit (C a) := (isUnit_iff_ne_zero.mpr ha).map C
  rw [show C a * X^5 - C b = C a * (X^5 - C (b/a)) by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ b ha], irreducible_isUnit_mul hu]
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro x hx
  have he : a*x^5 = b := by rw [hx, mul_div_cancel₀ b ha]
  have hn : a*x^5 ≠ 0 := he ▸ hb
  have h := v_mul ha (right_ne_zero_of_mul hn)
  rw [he, v_pow] at h
  apply hv
  exact ⟨v x, by norm_num at h; linarith⟩

def uC : K := t^2 + 3*t + 2
def uD : K := 20*t^2 + 11*t - 45

theorem invC : uC * (-2*t^2+t+2) = 1 := by
  unfold uC
  linear_combination (-2*t-3)*cubic

theorem invD : uD * (t^2-4*t-2) = 1 := by
  unfold uD
  linear_combination (20*t-89)*cubic

private theorem v4 : v 4 = 6 := by
  have hv := v_nat 4
  norm_num at hv
  have h : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
  rw [hv, show (4:ℚ) = 2^2 by norm_num, padicValRat.pow, h]
  norm_num

private theorem v_neg_one : v (-1) = 0 := by
  exact v_unit isIntegral_one.neg isIntegral_one.neg (by norm_num)

theorem c3_irreducible : Irreducible c3 := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have hv : v uC = 0 := by
    apply v_unit _ _ invC
    · exact ((t_int.pow 2).add ((isIntegral_natCast 3).mul t_int)).add (isIntegral_natCast 2)
    · exact ((((isIntegral_natCast 2).neg.mul (t_int.pow 2))).add t_int).add (isIntegral_natCast 2)
  rw [show c3 = C (4*uC)*X^5 - C (-1) by simp [c3,uC,add_comm]]
  apply binomial (mul_ne_zero (by norm_num) hu) (by norm_num)
  rw [v_mul (by norm_num) hu, hv, v4, v_neg_one]
  decide

theorem d4_irreducible : Irreducible d4 := by
  have hu : uD ≠ 0 := left_ne_zero_of_mul (invD ▸ one_ne_zero :
      uD * (t^2-4*t-2) ≠ 0)
  have hv : v uD = 0 := by
    apply v_unit _ _ invD
    · exact (((isIntegral_natCast 20).mul (t_int.pow 2)).add
        ((isIntegral_natCast 11).mul t_int)).sub (isIntegral_natCast 45)
    · exact ((t_int.pow 2).sub ((isIntegral_natCast 4).mul t_int)).sub (isIntegral_natCast 2)
  rw [show d4 = -(C (4*uD)*X^5 - C 1) by simp [d4,uD], ← neg_one_mul, irreducible_isUnit_mul isUnit_one.neg]
  apply binomial (mul_ne_zero (by norm_num) hu) one_ne_zero
  rw [v_mul (by norm_num) hu, hv, v4, show v 1 = 0 by simp [v]]
  decide

theorem d2_irreducible : Irreducible d2 := by
  let a := -t^2+4*t+3
  have he : a*(-3*t^2-t+7) = 7 := by unfold a; linear_combination (3*t-14)*cubic
  have hn : a*(-3*t^2-t+7) ≠ 0 := by rw [he]; norm_num
  have ha := left_ne_zero_of_mul hn
  have hv := v_mul ha (right_ne_zero_of_mul hn)
  have h7 : v 7 = 0 := by
    have h := v_nat 7
    norm_num at h
    have hh := padicValRat.of_nat (p := 2) (n := 7)
    rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2:ℕ) ∣ 7)] at hh
    norm_num at hh
    rw [h, hh, mul_zero]
  rw [he, h7] at hv
  have hz : v a = 0 := by
    have h1 : IsIntegral ℤ a :=
      ((t_int.pow 2).neg.add ((isIntegral_natCast 4).mul t_int)).add (isIntegral_natCast 3)
    have h2 : IsIntegral ℤ (-3*t^2-t+7) :=
      ((((isIntegral_natCast 3).neg.mul (t_int.pow 2))).sub t_int).add (isIntegral_natCast 7)
    linarith [v_int h1, v_int h2]
  have hb := div_ne_zero ha (by norm_num : (7:K)^3 ≠ 0)
  have hm := v_mul hb (by norm_num : (7:K)^3 ≠ 0)
  rw [div_mul_cancel₀ _ (by norm_num), v_pow, hz, h7] at hm
  rw [show d2 = -(C (4*(a/7^3))*X^5 - C 1) by simp [d2,a],
    ← neg_one_mul, irreducible_isUnit_mul isUnit_one.neg]
  apply binomial (mul_ne_zero (by norm_num) hb) one_ne_zero
  rw [v_mul (by norm_num) hb, v4, show v 1 = 0 by simp [v]]
  have hz1 : v (a/7^3) = 0 := by linarith
  rw [hz1]
  decide

variable {p : K[X]}

theorem irreducible (h : Target p) : Irreducible p := by
  rcases h with rfl|rfl|rfl
  · exact c3_irreducible
  · exact d2_irreducible
  · exact d4_irreducible

theorem quintic (h : Target p) : p.natDegree = 5 := by
  have aux (a : K) (ha : Irreducible (1 + C a * X^5)) :
      (1+C a*X^5).natDegree = 5 := by
    have hn : a ≠ 0 := fun e => ha.not_isUnit (by simp [e])
    compute_degree!
  have hs (a : K) : 1-C a*X^5 = 1+C (-a)*X^5 := by simp [sub_eq_add_neg]
  have hi := irreducible h
  rcases h with rfl|rfl|rfl
  · exact aux _ hi
  · unfold d2 at *; rw [hs] at hi ⊢; exact aux _ hi
  · unfold d4 at *; rw [hs] at hi ⊢; exact aux _ hi

theorem odd (h : Target p) : Odd p.natDegree := by rw [quintic h]; decide

theorem norm_formula (x : Coord p) :
    x.norm = x.re^2 - p*x.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem norm_ne (ho : Odd p.natDegree) {x : Coord p} (hx : x ≠ 0) :
    x.norm ≠ 0 := by
  intro h
  rw [norm_formula, sub_eq_zero] at h
  have hi : x.im ≠ 0 := by
    intro e
    have hr : x.re = 0 := by simpa [e] using h
    exact hx (QuadraticAlgebra.ext hr e)
  have hp : p ≠ 0 := by rintro rfl; simp at ho
  have hh := congrArg natDegree h
  rw [natDegree_mul hp (pow_ne_zero _ hi), natDegree_pow, natDegree_pow] at hh
  obtain ⟨n,hn⟩ := ho
  omega

theorem coord_domain (ho : Odd p.natDegree) : IsDomain (Coord p) := by
  let : NoZeroDivisors (Coord p) := by
    constructor
    intro x y e
    by_contra! hn
    apply mul_ne_zero (norm_ne ho hn.1) (norm_ne ho hn.2)
    rw [← map_mul, e, QuadraticAlgebra.norm_zero]
  exact NoZeroDivisors.to_isDomain _

/- Hermite decomposition, complementary ideals and polynomial Legendre descent
adapted from cavendish1026, Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite,
Chunks 001, 003, 004, 044 and 045. -/
-- FaltMumfordHermiteContentDraft
section

variable {R : Type*} [CommRing R] [IsDomain R]
def HermiteFrame (M : Set (R × R)) (u v w : R) : Prop :=
  ∀ a b, (a,b) ∈ M ↔ ∃ r s : R, a=r*u+s*v ∧ b=s*w
theorem hermite_content_remove (M : Set (R × R)) (f u v w : R)
    (hu : u ≠ 0) (hw : w ≠ 0) (hframe : HermiteFrame M u v w)
    (hy : ∀ a b, (a,b) ∈ M → (f*b,a) ∈ M) :
    ∃ u₀ v₀ : R, u₀ ≠ 0 ∧ u=w*u₀ ∧ v=w*v₀ ∧ u₀ ∣ (f-v₀^2) ∧
      ∀ a b, (a,b) ∈ M ↔ ∃ r s : R, a=w*(r*u₀+s*v₀) ∧ b=w*s := by
  have huM : (u,0) ∈ M :=
    (hframe u 0).2 ⟨1,0,by ring,by ring⟩
  have hyu : (0,u) ∈ M := by simpa only [mul_zero] using hy u 0 huM
  obtain ⟨r,s,hzero,hus⟩ := (hframe 0 u).1 hyu
  have hs : s ≠ 0 := by
    intro e
    exact hu (by simpa only [e,zero_mul] using hus)
  have hv : v=w*(-r) := by
    apply mul_left_cancel₀ hs
    calc
      s*v = -(r*u) := by linear_combination -hzero
      _ = s*(w*(-r)) := by rw [hus]; ring
  have hvw : (v,w) ∈ M :=
    (hframe v w).2 ⟨0,1,by ring,by ring⟩
  obtain ⟨k,l,hA,hB⟩ := (hframe (f*w) v).1 (hy v w hvw)
  have hl : l = -r := by
    apply mul_right_cancel₀ hw
    exact hB.symm.trans (hv.trans (mul_comm _ _))
  have hF : f*w = w*(k*s+(-r)^2) := by
    calc
      _ = k*u+l*v := hA
      _ = _ := by rw [hus,hv,hl]; ring
  have hFd : f = k*s+(-r)^2 := by
    apply mul_right_cancel₀ hw
    exact hF.trans (mul_comm _ _)
  refine ⟨s,-r,hs,hus.trans (mul_comm _ _),hv,⟨k,?_⟩,?_⟩
  · rw [hFd]
    ring
  · intro a b
    constructor
    · intro hb
      obtain ⟨r',s',hr',hs'⟩ := (hframe a b).1 hb
      refine ⟨r',s',?_,hs'.trans (mul_comm _ _)⟩
      rw [hr',hus,hv]
      ring
    · rintro ⟨r',s',hr',hs'⟩
      refine (hframe a b).2 ⟨r',s',?_,hs'.trans (mul_comm _ _)⟩
      rw [hr',hus,hv]
      ring
open Polynomial
omit [IsDomain R] in
theorem squarefree_complement_common_unit (f u v u' a : R)
    (hf : Squarefree f) (h : f-v^2=u*u')
    (hu : a ∣ u) (hu' : a ∣ u') (hv : a ∣ v) : IsUnit a := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨s,hs⟩ := hu'
  obtain ⟨t,ht⟩ := hv
  apply hf a
  refine ⟨r*s+t^2,?_⟩
  rw [show f=u*u'+v^2 by linear_combination h, hr,hs,ht]
  ring
theorem complementary_support_degree_lt {K : Type*} [Field K]
    (g : ℕ) (f u v u' : K[X]) (hf : f.natDegree = 2*g+1)
    (h : f-v^2=u*u') (hu : u ≠ 0) (hu' : u' ≠ 0)
    (hg : g < u.natDegree) (hv : v.natDegree < u.natDegree) :
    u'.natDegree < u.natDegree := by
  have hB : (v^2).natDegree ≤ 2*v.natDegree := Polynomial.natDegree_pow_le
  have hC : u.natDegree+u'.natDegree ≤ max (2*g+1) (2*v.natDegree) := by
    calc
      _ = (u*u').natDegree := (Polynomial.natDegree_mul hu hu').symm
      _ = (f-v^2).natDegree := congrArg Polynomial.natDegree h.symm
      _ ≤ max f.natDegree (v^2).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ _ := by rw [hf]; exact max_le_max_left _ hB
  rcases le_total (2*g+1) (2*v.natDegree) with he|he
  · rw [max_eq_right he] at hC
    omega
  · rw [max_eq_left he] at hC
    omega

end

-- FaltQuadraticIdealHermiteDraft
section

variable {R : Type*} [CommRing R]
abbrev Quad (f : R) := QuadraticAlgebra R f 0
def quadIdealPairs {f : R} (I : Ideal (Quad f)) : Set (R × R) :=
  {p | (⟨p.1,p.2⟩ : Quad f) ∈ I}
def realContraction {f : R} (I : Ideal (Quad f)) : Ideal R :=
  I.comap (algebraMap R (Quad f))
def imagImage {f : R} (I : Ideal (Quad f)) : Ideal R :=
  (I.restrictScalars R).map (QuadraticAlgebra.imₗ f 0)
theorem quadIdealPairs_y_stable {f : R} (I : Ideal (Quad f))
    (a b : R) (h : (a,b) ∈ quadIdealPairs I) :
    (f*b,a) ∈ quadIdealPairs I := by
  change (⟨a,b⟩ : Quad f) ∈ I at h
  change (⟨f*b,a⟩ : Quad f) ∈ I
  have hm := I.mul_mem_left (QuadraticAlgebra.omega : Quad f) h
  simpa only [QuadraticAlgebra.omega_mul_mk,zero_mul,add_zero] using hm
theorem quadratic_ideal_hermite_frame [IsDomain R] [IsPrincipalIdealRing R]
    (f : R) [IsDomain (Quad f)] (I : Ideal (Quad f))
    (hI : ∃ z ∈ I, z ≠ 0) :
    ∃ u v w : R, u ≠ 0 ∧ w ≠ 0 ∧ HermiteFrame (quadIdealPairs I) u v w := by
  let C := realContraction I
  let W := imagImage I
  let u := Submodule.IsPrincipal.generator C
  let w := Submodule.IsPrincipal.generator W
  have hC : Ideal.span ({u} : Set R) = C := Ideal.span_singleton_generator C
  have hW : Ideal.span ({w} : Set R) = W := Ideal.span_singleton_generator W
  have huC : u ∈ C := Submodule.IsPrincipal.generator_mem C
  have huI : (algebraMap R (Quad f)) u ∈ I := huC
  obtain ⟨z,hz,hz0⟩ := hI
  have hnC : QuadraticAlgebra.norm z ∈ C := by
    change (algebraMap R (Quad f)) (QuadraticAlgebra.norm z) ∈ I
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact I.mul_mem_right _ hz
  have hzn : star z ≠ 0 := by
    intro h
    apply hz0
    simpa only [star_star,star_zero] using congrArg star h
  have hn0 : QuadraticAlgebra.norm z ≠ 0 := by
    intro h
    apply mul_ne_zero hz0 hzn
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,h,map_zero]
  have hu0 : u ≠ 0 := by
    intro hu
    rw [← hC,hu] at hnC
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hnC
    exact hn0 (by simpa only [zero_mul] using ha)
  have huw : u ∈ W := by
    change u ∈ (I.restrictScalars R).map (QuadraticAlgebra.imₗ f 0)
    have h := I.mul_mem_left (QuadraticAlgebra.omega : Quad f) huI
    refine Submodule.mem_map.mpr ⟨_,h,?_⟩
    change (QuadraticAlgebra.omega * (algebraMap R (Quad f)) u).im = u
    simp [QuadraticAlgebra.im_mul]
  have hw0 : w ≠ 0 := by
    intro hw
    rw [← hW,hw] at huw
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp huw
    exact hu0 (by simpa only [zero_mul] using ha)
  have hwW : w ∈ W := Submodule.IsPrincipal.generator_mem W
  obtain ⟨z',hz',hzim⟩ := Submodule.mem_map.mp hwW
  change z' ∈ I at hz'
  change z'.im = w at hzim
  let v := z'.re
  have hvw : (⟨v,w⟩ : Quad f) ∈ I := by
    convert hz' using 1
    ext
    · rfl
    · exact hzim.symm
  refine ⟨u,v,w,hu0,hw0,?_⟩
  intro a b
  change (⟨a,b⟩ : Quad f) ∈ I ↔ ∃ r s : R, a=r*u+s*v ∧ b=s*w
  constructor
  · intro hab
    have hb : b ∈ W := Submodule.mem_map.mpr ⟨(⟨a,b⟩ : Quad f),hab,rfl⟩
    rw [← hW] at hb
    obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp hb
    have hs' : b=s*w := hs.trans (mul_comm _ _)
    have haC : a-s*v ∈ C := by
      change (algebraMap R (Quad f)) (a-s*v) ∈ I
      have he : (⟨a,b⟩ : Quad f) - (algebraMap R (Quad f)) s * ⟨v,w⟩ =
          (algebraMap R (Quad f)) (a-s*v) := by
        ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hs']
      rw [← he]
      exact I.sub_mem hab (I.mul_mem_left _ hvw)
    rw [← hC] at haC
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp haC
    refine ⟨r,s,?_,hs'⟩
    exact (sub_eq_iff_eq_add.mp hr).trans (by rw [mul_comm u r])
  · rintro ⟨r,s,ha,hb⟩
    have he : (algebraMap R (Quad f)) r*(algebraMap R (Quad f)) u +
        (algebraMap R (Quad f)) s*(⟨v,w⟩ : Quad f) = ⟨a,b⟩ := by
      ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,ha,hb]
    rw [← he]
    exact I.add_mem (I.mul_mem_left _ huI) (I.mul_mem_left _ hvw)
theorem quadratic_ideal_primitive_frame [IsDomain R] [IsPrincipalIdealRing R]
    (f : R) [IsDomain (Quad f)] (I : Ideal (Quad f))
    (hI : ∃ z ∈ I, z ≠ 0) :
    ∃ w u v : R, w ≠ 0 ∧ u ≠ 0 ∧ u ∣ (f-v^2) ∧
      ∀ a b, (⟨a,b⟩ : Quad f) ∈ I ↔ ∃ r s : R, a=w*(r*u+s*v) ∧ b=w*s := by
  obtain ⟨u,v,w,hu,hw,hframe⟩ := quadratic_ideal_hermite_frame f I hI
  obtain ⟨u₀,v₀,hu₀,_,_,hcon,hmem⟩ := hermite_content_remove (quadIdealPairs I)
    f u v w hu hw hframe (quadIdealPairs_y_stable I)
  exact ⟨w,u₀,v₀,hw,hu₀,hcon,hmem⟩

end

theorem frame_factor_ideal {R B : Type*} [CommRing R] [CommRing B]
    (i : R →+* B) (y : B) (I : Ideal B)
    (hcoord : ∀ z : B, ∃ a b : R, z = i a+i b*y)
    (w u v : R)
    (hframe : ∀ a b : R, i a+i b*y ∈ I ↔
      ∃ r s : R, a=w*(r*u+s*v) ∧ b=w*s) :
    I = Ideal.span {i w} * Ideal.span {i u,i v+y} := by
  have hU : i w*i u ∈ I := by
    have h := (hframe (w*u) 0).mpr ⟨1,0,by ring,by ring⟩
    simpa only [map_mul,map_zero,zero_mul,add_zero] using h
  have hV : i w*(i v+y) ∈ I := by
    have h := (hframe (w*v) w).mpr ⟨0,1,by ring,by ring⟩
    simpa only [map_mul,mul_add] using h
  apply le_antisymm
  · intro z hz
    obtain ⟨a,b,hz'⟩ := hcoord z
    rw [hz'] at hz
    obtain ⟨r,s,ha,hb⟩ := (hframe a b).mp hz
    have hS : i r*i u+i s*(i v+y) ∈ (Ideal.span {i u,i v+y} : Ideal B) :=
      Ideal.mem_span_pair.mpr ⟨i r,i s,rfl⟩
    refine Ideal.mem_span_singleton_mul.mpr ⟨_,hS,?_⟩
    rw [hz',ha,hb,map_mul,map_add,map_mul,map_mul,map_mul]
    ring
  · intro z hz
    obtain ⟨q,hq,hz'⟩ := Ideal.mem_span_singleton_mul.mp hz
    obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hq
    rw [← hz', ← hab, show i w*(a*i u+b*(i v+y)) = a*(i w*i u)+b*(i w*(i v+y)) by ring]
    exact I.add_mem (I.mul_mem_left a hU) (I.mul_mem_left b hV)
theorem opposite_mumford_product_of_bezout {B : Type*} [CommRing B]
    (p q z y a b d : B) (hq : y^2-z^2=p*q)
    (hbez : a*p+b*q+d*(2*z)=1) :
    Ideal.span ({p,y+z} : Set B)*Ideal.span {p,y-z} = Ideal.span {p} := by
  rw [Ideal.span_pair_mul_span_pair]
  let J : Ideal B := Ideal.span {p*p,p*(y-z),(y+z)*p,(y+z)*(y-z)}
  change J = Ideal.span ({p} : Set B)
  have hlast : (y+z)*(y-z)=p*q := by linear_combination hq
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    apply Ideal.mem_span_singleton.mpr
    rcases ht with h|h|h|h
    · exact ⟨p,h⟩
    · exact ⟨y-z,h⟩
    · exact ⟨y+z,h.trans (mul_comm _ _)⟩
    · exact ⟨q,h.trans hlast⟩
  · apply Ideal.span_le.mpr
    intro t ht
    have ht' := Set.mem_singleton_iff.mp ht
    subst t
    have hp : p*p ∈ J := Ideal.subset_span (by simp)
    have hl : p*(y-z) ∈ J := Ideal.subset_span (by simp)
    have hr : (y+z)*p ∈ J := Ideal.subset_span (by simp)
    have hq' : (y+z)*(y-z) ∈ J := Ideal.subset_span (by simp)
    rw [hlast] at hq'
    have hd : p*(2*z) ∈ J := by
      rw [show p*(2*z)=(y+z)*p-p*(y-z) by ring]
      exact J.sub_mem hr hl
    have hcomb := J.add_mem (J.add_mem (J.mul_mem_left a hp) (J.mul_mem_left b hq'))
      (J.mul_mem_left d hd)
    have he : a*(p*p)+b*(p*q)+d*(p*(2*z))=p := by
      calc
        _ = p*(a*p+b*q+d*(2*z)) := by ring
        _ = _ := by rw [hbez,mul_one]
    exact he ▸ hcomb
theorem squarefree_mumford_bezout {R : Type*} [EuclideanDomain R]
    (f u q z : R) (hf : Squarefree f) (h : f-z^2=u*q)
    (h2 : IsUnit (2:R)) :
    ∃ a b d : R, a*u+b*q+d*(2*z)=1 := by
  classical
  let G := EuclideanDomain.gcd u q
  let H := EuclideanDomain.gcd G z
  have hG : G=u*EuclideanDomain.gcdA u q+q*EuclideanDomain.gcdB u q :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  have hH : H=G*EuclideanDomain.gcdA G z+z*EuclideanDomain.gcdB G z :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  have hu : IsUnit H := squarefree_complement_common_unit f u z q H hf h
    ((EuclideanDomain.gcd_dvd_left G z).trans (EuclideanDomain.gcd_dvd_left u q))
    ((EuclideanDomain.gcd_dvd_left G z).trans (EuclideanDomain.gcd_dvd_right u q))
    (EuclideanDomain.gcd_dvd_right G z)
  let e := hu.unit
  let t := h2.unit
  have he : (e : R)=H := hu.unit_spec
  have ht : (t : R)=2 := h2.unit_spec
  have he' : (↑e⁻¹ : R)*H=1 := by rw [← he,Units.inv_mul]
  have ht' : (↑t⁻¹ : R)*2=1 := by rw [← ht,Units.inv_mul]
  refine ⟨(↑e⁻¹ : R)*EuclideanDomain.gcdA u q*EuclideanDomain.gcdA G z,
    (↑e⁻¹ : R)*EuclideanDomain.gcdB u q*EuclideanDomain.gcdA G z,
    (↑e⁻¹ : R)*EuclideanDomain.gcdB G z*(↑t⁻¹ : R),?_⟩
  calc
    _ = (↑e⁻¹ : R)*((u*EuclideanDomain.gcdA u q+q*EuclideanDomain.gcdB u q)*
        EuclideanDomain.gcdA G z+z*EuclideanDomain.gcdB G z*((↑t⁻¹ :R)*2)) := by ring
    _ = (↑e⁻¹ : R)*H := by rw [← hG,ht',mul_one,hH]
    _ = 1 := he'
theorem same_sign_mumford_product_of_bezout {B : Type*} [CommRing B]
    (p q z y a b d : B) (hq : y^2-z^2=p*q)
    (hbez : a*p+b*q+d*(2*z)=1) :
    Ideal.span ({p,y+z} : Set B)*Ideal.span {q,y+z} = Ideal.span {y+z} := by
  rw [Ideal.span_pair_mul_span_pair]
  let J : Ideal B := Ideal.span {p*q,p*(y+z),(y+z)*q,(y+z)*(y+z)}
  change J = Ideal.span ({y+z} : Set B)
  have hfirst : p*q=(y+z)*(y-z) := by linear_combination -hq
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    apply Ideal.mem_span_singleton.mpr
    rcases ht with h|h|h|h
    · exact ⟨y-z,h.trans hfirst⟩
    · exact ⟨p,h.trans (mul_comm _ _)⟩
    · exact ⟨q,h⟩
    · exact ⟨y+z,h⟩
  · apply Ideal.span_le.mpr
    intro t ht
    have ht' := Set.mem_singleton_iff.mp ht
    subst t
    have hn : p*q ∈ J := Ideal.subset_span (by simp)
    have hp : p*(y+z) ∈ J := Ideal.subset_span (by simp)
    have hq' : (y+z)*q ∈ J := Ideal.subset_span (by simp)
    have hyy : (y+z)*(y+z) ∈ J := Ideal.subset_span (by simp)
    rw [hfirst] at hn
    have hd : (y+z)*(2*z) ∈ J := by
      rw [show (y+z)*(2*z)=(y+z)*(y+z)-(y+z)*(y-z) by ring]
      exact J.sub_mem hyy hn
    have hcomb := J.add_mem (J.add_mem (J.mul_mem_left a hp) (J.mul_mem_left b hq'))
      (J.mul_mem_left d hd)
    have he : a*(p*(y+z))+b*((y+z)*q)+d*((y+z)*(2*z))=y+z := by
      calc
        _ = (y+z)*(a*p+b*q+d*(2*z)) := by ring
        _ = _ := by rw [hbez,mul_one]
    exact he ▸ hcomb
-- FaltPolynomialLegendreTuple
section
open Polynomial
noncomputable section

variable {K : Type*} [Field K]
abbrev Triple (R S T : ℕ) (K : Type*) [Field K] :=
  degreeLT K R × (degreeLT K S × degreeLT K T)
def congruenceMap (R S T : ℕ) (u f v w : K[X]) :
    Triple R S T K →ₗ[K] (AdjoinRoot u × AdjoinRoot f) :=
  let r := (degreeLT K R).subtype.comp
    (LinearMap.fst K (degreeLT K R) (degreeLT K S × degreeLT K T))
  let s := (degreeLT K S).subtype.comp
    ((LinearMap.fst K (degreeLT K S) (degreeLT K T)).comp
      (LinearMap.snd K (degreeLT K R) (degreeLT K S × degreeLT K T)))
  let t := (degreeLT K T).subtype.comp
    ((LinearMap.snd K (degreeLT K S) (degreeLT K T)).comp
      (LinearMap.snd K (degreeLT K R) (degreeLT K S × degreeLT K T)))
  ((AdjoinRoot.mkₐ u).toLinearMap.comp (r - (LinearMap.mulLeft K v).comp s)).prod
    ((AdjoinRoot.mkₐ f).toLinearMap.comp (r - (LinearMap.mulLeft K w).comp t))
theorem finrank_degreeLT (n : ℕ) :
    Module.finrank K (degreeLT K n) = n := by
  rw [Module.finrank_eq_card_basis (degreeLT.basis K n), Fintype.card_fin]
theorem exists_tuple_of_size (R S T : ℕ) (u f v w : K[X])
    (hu : u ≠ 0) (hf : f ≠ 0)
    (hsize : u.natDegree+f.natDegree < R+(S+T)) :
    ∃ r s t : K[X], r.degree < (R : WithBot ℕ) ∧ s.degree < (S : WithBot ℕ) ∧
      t.degree < (T : WithBot ℕ) ∧ ¬ (r = 0 ∧ s = 0 ∧ t = 0) ∧
      u ∣ r-v*s ∧ f ∣ r-w*t := by
  let : FiniteDimensional K (AdjoinRoot u) := (AdjoinRoot.powerBasis hu).finite
  let : FiniteDimensional K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf).finite
  let L := congruenceMap R S T u f v w
  have hr : Module.finrank K (Triple R S T K) = R+(S+T) := by
    unfold Triple
    rw [Module.finrank_prod, Module.finrank_prod, finrank_degreeLT, finrank_degreeLT,
      finrank_degreeLT]
  have hc : Module.finrank K (AdjoinRoot u × AdjoinRoot f) = u.natDegree+f.natDegree := by
    rw [Module.finrank_prod, (AdjoinRoot.powerBasis hu).finrank, (AdjoinRoot.powerBasis hf).finrank]
    rfl
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rwa [hc,hr])
  obtain ⟨z,hz,hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  rcases z with ⟨r,s,t⟩
  have hzero := LinearMap.mem_ker.mp hz
  change (AdjoinRoot.mk u ((r : K[X])-v*(s : K[X])),
    AdjoinRoot.mk f ((r : K[X])-w*(t : K[X]))) = (0,0) at hzero
  refine ⟨r,s,t,Polynomial.mem_degreeLT.mp r.property,Polynomial.mem_degreeLT.mp s.property,
    Polynomial.mem_degreeLT.mp t.property, ?_, AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hzero),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hzero)⟩
  rintro ⟨hr₀,hs₀,ht₀⟩
  exact hz₀ (Prod.ext (Subtype.ext hr₀) (Prod.ext (Subtype.ext hs₀) (Subtype.ext ht₀)))
theorem exists_legendre_tuple (u f v w : K[X]) (hu : u ≠ 0) (hf : f ≠ 0)
    (ho : Odd f.natDegree) :
    let d := f.natDegree
    let m := u.natDegree
    ∃ r s t : K[X],
      r.degree < (((d+m+1)/2 : ℕ) : WithBot ℕ) ∧
      s.degree < (((m+1)/2 : ℕ) : WithBot ℕ) ∧
      t.degree < (((d+1)/2 : ℕ) : WithBot ℕ) ∧
      ¬ (r = 0 ∧ s = 0 ∧ t = 0) ∧ u ∣ r-v*s ∧ f ∣ r-w*t := by
  dsimp only
  apply exists_tuple_of_size _ _ _ u f v w hu hf
  obtain ⟨k,hk⟩ := ho
  omega

end
end

def principalNorm {L : Type*} [Field L] (f r s : L[X]) := r^2-f*s^2
theorem polynomial_legendre_from_small_congruences
    {K : Type*} [Field K] (f u v w r s t : K[X]) (e : K)
    (hf : f ≠ 0) (hu : u ≠ 0) (hodd : Odd f.natDegree)
    (hcop : IsCoprime u f)
    (hv : u ∣ f-v^2) (hw : f ∣ C e*u-w^2)
    (hr₁ : u ∣ r-v*s) (hr₂ : f ∣ r-w*t)
    (hdegree₁ : 2*r.natDegree < f.natDegree+u.natDegree)
    (hdegree₂ : f.natDegree+2*s.natDegree < f.natDegree+u.natDegree)
    (hdegree₃ : u.natDegree+2*t.natDegree < f.natDegree+u.natDegree)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    t ≠ 0 ∧ principalNorm f r s = C e*u*t^2 := by
  let P := r^2-f*s^2-C e*u*t^2
  have hPu : u ∣ P := by
    have heq : P = (r-v*s)*(r+v*s) - (f-v^2)*s^2 - u*(C e*t^2) := by
      dsimp [P]
      ring
    rw [heq]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hr₁ _) (dvd_mul_of_dvd_left hv _)) (dvd_mul_right ..)
  have hPf : f ∣ P := by
    have heq : P = (r-w*t)*(r+w*t) - (C e*u-w^2)*t^2 - f*s^2 := by
      dsimp [P]
      ring
    rw [heq]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hr₂ _) (dvd_mul_of_dvd_left hw _)) (dvd_mul_right ..)
  have hdiv : u*f ∣ P := hcop.mul_dvd hPu hPf
  have hdegree : P.natDegree < f.natDegree+u.natDegree := by
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · apply (natDegree_sub_le _ _).trans_lt
      apply max_lt
      · simpa only [natDegree_pow] using hdegree₁
      · exact natDegree_mul_le.trans_lt (by simpa only [natDegree_pow] using hdegree₂)
    · exact natDegree_mul_le.trans_lt (by
        have hconstant : (C e*u).natDegree ≤ u.natDegree := by
          exact natDegree_mul_le.trans (by simp)
        rw [natDegree_pow]
        omega)
  have hzero : P = 0 := by
    by_contra hp
    have hlarge := natDegree_le_of_dvd hdiv hp
    rw [natDegree_mul hu hf] at hlarge
    omega
  have hnorm : principalNorm f r s = C e*u*t^2 := by
    exact sub_eq_zero.mp hzero
  refine ⟨?_,hnorm⟩
  intro ht
  have heq : r^2 = f*s^2 := by
    apply sub_eq_zero.mp
    simpa only [principalNorm, ht, zero_pow (by decide : 2 ≠ 0), mul_zero] using hnorm
  by_cases hs : s = 0
  · have hr : r = 0 := by
      by_contra hR
      exact (pow_ne_zero 2 hR) (by simpa only [hs,zero_pow (by decide : 2 ≠ 0),mul_zero] using heq)
    exact hne.elim (fun h => h hr) (fun h => h.elim (fun j => j hs) (fun j => j ht))
  · have hh := congrArg natDegree heq
    rw [natDegree_pow,natDegree_mul hf (pow_ne_zero _ hs),natDegree_pow] at hh
    obtain ⟨k,hk⟩ := hodd
    omega

abbrev base (p : K[X]) := algebraMap K[X] (Coord p)
abbrev Y (p : K[X]) : Coord p := QuadraticAlgebra.omega

def mum (p u z : K[X]) : Ideal (Coord p) :=
  Ideal.span {base p u, base p z + Y p}

def cls (I : Ideal (Coord p)) : Jac p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of I)

theorem cls_principal (x : Coord p) : cls (Ideal.span {x}) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure (Or.inr ⟨x,rfl⟩)

theorem cls_mul {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    cls (I * J) = cls I + cls J := by
  rw [← sub_eq_zero, ← sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (AddSubgroup.subset_closure (Or.inl ⟨I,J,hi,hj,rfl⟩))

theorem base_ne {u : K[X]} (hu : u ≠ 0) : base p u ≠ 0 :=
  fun e => hu (congrArg QuadraticAlgebra.re e)

theorem mum_ne (p u z : K[X]) : mum p u z ≠ ⊥ := by
  intro he
  have hm : base p z + Y p ∈ mum p u z := Ideal.subset_span (by simp)
  rw [he, Ideal.mem_bot] at hm
  have h := congrArg QuadraticAlgebra.im hm
  simp [base, Y] at h

theorem frame (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥) :
    ∃ w u z : K[X], w ≠ 0 ∧ u ≠ 0 ∧ u ∣ p-z^2 ∧
      I = Ideal.span {base p w} * mum p u z := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  obtain ⟨w,u,z,hw,hu,hz,hmem⟩ := quadratic_ideal_primitive_frame p I
    (Submodule.exists_mem_ne_zero_of_ne_bot hi)
  have he (a b : K[X]) : base p a + base p b * Y p = ⟨a,b⟩ := by
    ext <;> simp [base, Y, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  refine ⟨w,u,z,hw,hu,hz,frame_factor_ideal (base p) (Y p) I
    (fun x => ⟨x.re,x.im,(he _ _).symm⟩) w u z ?_⟩
  intro a b
  rw [he]
  exact hmem a b

theorem products (h : Target p) (u z q : K[X]) (e : p-z^2 = u*q) :
    mum p u z * mum p u (-z) = Ideal.span {base p u} ∧
    mum p u z * mum p q z = Ideal.span {base p z + Y p} := by
  let i := base p
  let y := Y p
  have htwo : IsUnit (2:K[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:K) ≠ 0)).map C
  obtain ⟨a,b,d,hbez⟩ := squarefree_mumford_bezout p u q z
    (irreducible h).separable.squarefree e htwo
  have hbez' : i a*i u+i b*i q+i d*(2*i z)=1 := by
    simpa only [map_add,map_mul,map_ofNat,map_one] using congrArg i hbez
  have hq : y^2-(i z)^2=i u*i q := by
    have hy : y^2=i p := by
      ext <;> simp [sq, y, i, base, Y, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    rw [hy]
    simpa only [map_sub,map_pow,map_mul] using congrArg i e
  unfold mum
  rw [map_neg, add_comm (base p z), add_comm (-(base p z)), ← sub_eq_add_neg]
  exact ⟨opposite_mumford_product_of_bezout _ _ _ _ _ _ _ hq hbez',
    same_sign_mumford_product_of_bezout _ _ _ _ _ _ _ hq hbez'⟩

theorem neg_mum (h : Target p) (u z : K[X]) (hz : u ∣ p-z^2) :
    cls (mum p u (-z)) = -cls (mum p u z) := by
  obtain ⟨q,hq⟩ := hz
  have e := cls_mul (mum_ne p u z) (mum_ne p u (-z))
  rw [(products h u z q hq).1, cls_principal] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem primitive (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥) :
    ∃ u z : K[X], u ≠ 0 ∧ u ∣ p-z^2 ∧ cls (mum p u z) = cls I := by
  obtain ⟨w,u,z,hw,hu,hz,rfl⟩ := frame h I hi
  refine ⟨u,z,hu,hz,?_⟩
  rw [cls_mul (mt Ideal.span_singleton_eq_bot.mp (base_ne hw)) (mum_ne _ _ _),
    cls_principal, zero_add]

theorem mum_congr (u z r : K[X]) (hd : u ∣ z-r) : mum p u z = mum p u r := by
  obtain ⟨q,hq⟩ := hd
  have he : base p z + Y p = base p r + Y p + base p q * base p u := by
    rw [sub_eq_iff_eq_add.mp hq, map_add, map_mul]; ring
  unfold mum
  rw [he]
  ext x
  simp only [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a+b*base p q,b,by rw [← e]; ring⟩
  · rintro ⟨a,b,e⟩
    exact ⟨a-b*base p q,b,by rw [← e]; ring⟩

theorem mum_norm (h : Target p) (u z : K[X]) : mum p (normalize u) z = mum p u z := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  unfold mum
  rw [Ideal.span_insert, Ideal.span_insert]
  rw [Ideal.span_singleton_eq_span_singleton.mpr ((normalize_associated u).map (base p))]

theorem reduce_mum (h : Target p) (u z : K[X]) (hu : u ≠ 0) (hz : u ∣ p-z^2) :
    ∃ a b : K[X], a ≠ 0 ∧ a.natDegree ≤ 2 ∧ a ∣ p-b^2 ∧
      cls (mum p a b) = cls (mum p u z) := by
  by_cases hd : u.natDegree ≤ 2
  · exact ⟨u,z,hu,hd,hz,rfl⟩
  let r := z % u
  have hr : u ∣ z-r := ⟨z/u, by
    dsimp [r]
    linear_combination -(EuclideanDomain.mod_add_div z u)⟩
  have he : u ∣ p-r^2 := by
    rw [show p-r^2 = p-z^2 + (z-r)*(z+r) by ring]
    exact dvd_add hz (dvd_mul_of_dvd_left hr _)
  obtain ⟨q,hq⟩ := he
  have hq0 : q ≠ 0 := by
    intro e
    rw [e,mul_zero,sub_eq_zero] at hq
    have hdeg := quintic h
    rw [hq,natDegree_pow] at hdeg
    omega
  have hlt : q.natDegree < u.natDegree := complementary_support_degree_lt 2 p u r q
    (quintic h) hq hu hq0 (by omega) (natDegree_mod_lt z (by omega))
  have hqr : q ∣ p-r^2 := ⟨u,hq.trans (mul_comm _ _)⟩
  have hqr' : q ∣ p-(-r)^2 := by simpa using hqr
  obtain ⟨a,b,ha,hb,hv,hc⟩ := reduce_mum h q (-r) hq0 hqr'
  refine ⟨a,b,ha,hb,hv,?_⟩
  rw [hc, neg_mum h q r hqr, mum_congr u z r hr]
  have e := cls_mul (mum_ne p u r) (mum_ne p q r)
  rw [(products h u r q hq).2, cls_principal] at e
  exact (eq_neg_of_add_eq_zero_left e.symm).symm
termination_by u.natDegree

theorem rep_ideal (h : Target p) (P : Jac p) : ∃ I : Ideal (Coord p), I ≠ ⊥ ∧ cls I = P := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  have h0 : ∃ I : Ideal (Coord p), I ≠ ⊥ ∧ cls I = 0 :=
    ⟨Ideal.span {1},mt Ideal.span_singleton_eq_bot.mp one_ne_zero,cls_principal 1⟩
  induction P using QuotientAddGroup.induction_on with
  | _ D =>
    induction D using FreeAbelianGroup.induction_on with
    | zero => exact h0
    | of I =>
      by_cases hi : I = ⊥
      · change ∃ J : Ideal (Coord p), J ≠ ⊥ ∧ cls J = cls I
        rw [show cls I = 0 by rw [hi, ← Ideal.span_singleton_eq_bot.mpr (rfl : (0 : Coord p) = 0), cls_principal]]
        exact h0
      · exact ⟨I,hi,rfl⟩
    | neg I ih =>
      obtain ⟨J,hj,he⟩ := ih
      obtain ⟨u,z,_,hz,hc⟩ := primitive h J hj
      exact ⟨_,mum_ne p u (-z), (neg_mum h u z hz).trans (congrArg Neg.neg (hc.trans he))⟩
    | add A B ha hb =>
      obtain ⟨I,hi,he⟩ := ha
      obtain ⟨J,hj,hf⟩ := hb
      exact ⟨I*J,mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hi,hj⟩),
        (cls_mul hi hj).trans (congrArg₂ (· + ·) he hf)⟩

theorem reduced (h : Target p) (P : Jac p) :
    ∃ a : K[X], (P = 0 → a = 1) ∧ Represents p a ∧
      ∃ b : K[X], a ∣ p-b^2 ∧ cls (mum p a b) = P := by
  by_cases hp : P = 0
  · subst P
    refine ⟨1,fun _ => rfl,⟨monic_one,by simp,isCoprime_one_left,0,one_dvd _⟩,0,one_dvd _,?_⟩
    have he : mum p 1 0 = Ideal.span {1} := by
      simp [mum,Ideal.span_insert]
    rw [he,cls_principal]
  obtain ⟨I,hi,rfl⟩ := rep_ideal h P
  obtain ⟨u,z,hu,hz,he⟩ := primitive h I hi
  obtain ⟨a,b,ha,hd,hb,hc⟩ := reduce_mum h u z hu hz
  have hda : (normalize a).natDegree ≤ 2 := by simpa using hd
  have hba : normalize a ∣ p-b^2 := normalize_dvd_iff.mpr hb
  refine ⟨normalize a,fun e => (hp e).elim,⟨monic_normalize ha,hda,?_,b,hba⟩,b,hba,?_⟩
  · apply IsCoprime.symm
    apply (irreducible h).coprime_iff_not_dvd.mpr
    intro e
    have := natDegree_le_of_dvd e (monic_normalize ha).ne_zero
    rw [quintic h] at this
    omega
  · rw [mum_norm h,hc,he]

def bar (I : Ideal (Coord p)) : Ideal (Coord p) :=
  Ideal.map (QuadraticAlgebra.starAlgEquiv : Coord p ≃ₐ[K[X]] Coord p) I

theorem bar_mul (I J : Ideal (Coord p)) : bar (I*J) = bar I * bar J :=
  Ideal.map_mul _ _ _

theorem bar_add (I J : Ideal (Coord p)) : bar (I+J) = bar I + bar J := by
  rw [Ideal.add_eq_sup,Ideal.add_eq_sup]
  exact Ideal.map_sup _ _ _

theorem bar_span (x : Coord p) : bar (Ideal.span {x}) = Ideal.span {star x} := by
  rw [bar, Ideal.map_span, Set.image_singleton]
  rfl

theorem bar_base (w : K[X]) : bar (Ideal.span {base p w}) = Ideal.span {base p w} := by
  rw [bar_span]
  have e : star (base p w) = base p w := by
    change star (⟨w,0⟩ : Coord p) = _
    rw [QuadraticAlgebra.star_mk,zero_mul,add_zero,neg_zero]
    rfl
  rw [e]

theorem bar_mum (h : Target p) (u z : K[X]) : bar (mum p u z) = mum p u (-z) := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  have e : star (base p z + Y p) = -(base p (-z) + Y p) := by
    change star (⟨z+0,0+1⟩ : Coord p) = _
    rw [QuadraticAlgebra.star_mk]
    ext <;> simp [base,Y]
  rw [mum,Ideal.span_insert, ← Ideal.add_eq_sup,bar_add,bar_base,bar_span,e,
    Ideal.span_singleton_neg,Ideal.add_eq_sup, ← Ideal.span_insert]
  rfl

theorem norm_mum (h : Target p) (u z : K[X]) (hz : u ∣ p-z^2) :
    mum p u z * bar (mum p u z) = Ideal.span {base p u} := by
  obtain ⟨q,hq⟩ := hz
  rw [bar_mum h]
  exact (products h u z q hq).1

theorem norm_mul {I J : Ideal (Coord p)} {u a : K[X]}
    (hi : I * bar I = Ideal.span {base p u})
    (hj : J * bar J = Ideal.span {base p a}) :
    (I*J) * bar (I*J) = Ideal.span {base p (u*a)} := by
  rw [bar_mul,mul_mul_mul_comm,hi,hj,Ideal.span_singleton_mul_span_singleton,map_mul]

theorem norm_frame (h : Target p) (w u z : K[X]) (hz : u ∣ p-z^2) :
    let I := Ideal.span {base p w} * mum p u z
    I * bar I = Ideal.span {base p (w^2*u)} := by
  apply norm_mul _ (norm_mum h u z hz)
  rw [bar_base, Ideal.span_singleton_mul_span_singleton, sq, map_mul]

theorem cls_bar (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥) :
    bar I ≠ ⊥ ∧ cls (bar I) = -cls I := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  obtain ⟨w,u,z,hw,hu,hz,rfl⟩ := frame h I hi
  have hb : Ideal.span {base p w} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (base_ne hw)
  rw [bar_mul,bar_base,bar_mum h,cls_mul hb (mum_ne _ _ _),cls_mul hb (mum_ne _ _ _),
    cls_principal,zero_add,zero_add,neg_mum h u z hz]
  exact ⟨mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hb,mum_ne _ _ _⟩),rfl⟩

/-- An ideal form of the quadratic norm-one argument. When the norm of I is
the square of a scalar ideal L, the ideal I + L gives a half of the class of I. -/
theorem square_half (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥)
    (w : K[X]) (hw : w ≠ 0) (hn : I * bar I = Ideal.span {base p (w^2)}) :
    ∃ T : Jac p, cls I = (2:ℕ) • T := by
  let L := Ideal.span {base p w}
  let J := I + L
  have hl : L ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (base_ne hw)
  have hj : J ≠ ⊥ := by
    rw [show J = I ⊔ L from Ideal.add_eq_sup]
    exact fun e => hi (bot_unique (le_sup_left.trans e.le))
  have e : I * bar J = L * J := by
    dsimp only [J,L]
    rw [bar_add,bar_base,mul_add,hn,sq,map_mul,← Ideal.span_singleton_mul_span_singleton,
      mul_add,add_comm,mul_comm I]
  obtain ⟨hb,hc⟩ := cls_bar h J hj
  have he := congrArg cls e
  rw [cls_mul hi hb,cls_mul hl hj,hc,show cls L = 0 from cls_principal _,zero_add] at he
  exact ⟨cls J,by rw [two_smul]; exact sub_eq_iff_eq_add.mp he⟩
private theorem natDegree_lt_of_degree_lt_pos (p : K[X]) (n : ℕ) (hn : 0 < n)
    (h : p.degree < (n : WithBot ℕ)) : p.natDegree < n := by
  by_cases hp : p = 0
  · simpa [hp] using hn
  · rwa [degree_eq_natDegree hp, Nat.cast_lt] at h

theorem legendre (h : Target p) (u z : K[X]) (hu : u ≠ 0) (hd : 0 < u.natDegree)
    (hz : u ∣ p-z^2) (hc : IsCoprime u p) (a : K) (ha : a ≠ 0)
    (hs : ∃ x : AdjoinRoot p, AdjoinRoot.mk p (C a*u) = x^2) :
    ∃ (x : Coord p) (t : K[X]), x ≠ 0 ∧ t ≠ 0 ∧ x.norm = C a*u*t^2 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨w,hw⟩ := (AdjoinRoot.mk_surjective (g := p)) x
  have he : p ∣ C a*u-w^2 := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub,map_pow,hw,hx,sub_self]
  have hp := (irreducible h).ne_zero
  have ho := odd h
  obtain ⟨r,s,t,hr,hS,ht,hne,h1,h2⟩ := exists_legendre_tuple u p z w hu hp ho
  have hdf : 0 < p.natDegree := by rw [quintic h]; decide
  have d₁ := natDegree_lt_of_degree_lt_pos r _ (by omega) hr
  have d₂ := natDegree_lt_of_degree_lt_pos s _ (by omega) hS
  have d₃ := natDegree_lt_of_degree_lt_pos t _ (by omega) ht
  have hnon : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 := by tauto
  obtain ⟨ht0,hn⟩ := polynomial_legendre_from_small_congruences p u z w r s t
    a hp hu ho hc hz he h1 h2 (by omega) (by omega) (by omega) hnon
  have hn' : (⟨r,s⟩ : Coord p).norm = C a*u*t^2 := (norm_formula _).trans hn
  refine ⟨⟨r,s⟩,t,?_,ht0,hn'⟩
  intro h0
  have hR : C a*u*t^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) hu) (pow_ne_zero _ ht0)
  exact hR (by rw [← hn',h0,QuadraticAlgebra.norm_zero])

theorem kernel_mum (h : Target p) (u z : K[X]) (hu : u ≠ 0)
    (hz : u ∣ p-z^2) (hc : IsCoprime u p) (a : K) (ha : a ≠ 0)
    (hs : ∃ x : AdjoinRoot p, AdjoinRoot.mk p (C a*u) = x^2) :
    ∃ T : Jac p, cls (mum p u z) = (2:ℕ) • T := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  by_cases hd : u.natDegree = 0
  · have he : mum p u z = Ideal.span {1} := by
      have hun : IsUnit u := Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hu, hd]; rfl)
      rw [mum,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr (hun.map (base p)),
        top_sup_eq,Ideal.span_singleton_one]
    exact ⟨0,by rw [he,cls_principal,smul_zero]⟩
  obtain ⟨x,t,hx,ht,hn⟩ := legendre h u z hu (Nat.pos_of_ne_zero hd) hz hc a ha hs
  have hn' : Ideal.span {x} * bar (Ideal.span {x}) = Ideal.span {base p (u*t^2)} := by
    rw [bar_span,Ideal.span_singleton_mul_span_singleton,
      ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,mul_assoc,map_mul,
      ← Ideal.span_singleton_mul_span_singleton]
    have hu' := ((isUnit_iff_ne_zero.mpr ha).map C).map (base p)
    rw [Ideal.span_singleton_eq_top.mpr hu', ← Ideal.one_eq_top,one_mul]
  have H := norm_mul (norm_mum h u z hz) hn'
  rw [show u*(u*t^2) = (u*t)^2 by ring] at H
  have hx' := mt Ideal.span_singleton_eq_bot.mp hx
  have hm := mum_ne p u z
  have hv := square_half h _ (mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hm,hx'⟩)) _
    (mul_ne_zero hu ht) H
  rwa [cls_mul hm hx',cls_principal,add_zero] at hv

theorem assoc_base (u a : K[X])
    (he : Ideal.span {base p u} = Ideal.span {base p a}) :
    Associated u a := by
  have aux (x y : K[X]) (hx : Ideal.span {base p x} ≤ Ideal.span {base p y}) : y ∣ x := by
    obtain ⟨z,hz⟩ := Ideal.span_singleton_le_span_singleton.mp hx
    refine ⟨z.re,?_⟩
    simpa [base,QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hz
  exact associated_of_dvd_dvd (aux a u he.ge) (aux u a he.le)

theorem kernel (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥) (m : K[X])
    (hn : I * bar I = Ideal.span {base p m}) (hc : IsCoprime m p)
    (a : K) (ha : a ≠ 0)
    (hs : ∃ x : AdjoinRoot p, AdjoinRoot.mk p (C a*m) = x^2) :
    ∃ T : Jac p, cls I = (2:ℕ) • T := by
  obtain ⟨w,u,z,hw,hu,hz,rfl⟩ := frame h I hi
  have hass := assoc_base _ _ ((norm_frame h w u z hz).symm.trans hn)
  have hcop := hc.of_isCoprime_of_dvd_left hass.dvd
  have hcu := hcop.of_isCoprime_of_dvd_left (dvd_mul_left u (w^2))
  have hcw := hcop.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self w (by decide : 2 ≠ 0)) u)
  obtain ⟨e,he⟩ := hass
  obtain ⟨b,hb,hbe⟩ := Polynomial.isUnit_iff.mp e.isUnit
  rw [cls_mul (mt Ideal.span_singleton_eq_bot.mp (base_ne hw)) (mum_ne _ _ _),
    cls_principal,zero_add]
  apply kernel_mum h u z hu hz hcu (a*b) (mul_ne_zero ha hb.ne_zero)
  obtain ⟨x,hx⟩ := hs
  let : Fact (Irreducible p) := ⟨irreducible h⟩
  have hw0 : AdjoinRoot.mk p w ≠ 0 :=
    mt AdjoinRoot.mk_eq_zero.mp ((irreducible h).coprime_iff_not_dvd.mp hcw.symm)
  refine ⟨x / AdjoinRoot.mk p w,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 hw0),← hx,← map_pow,← map_mul,
    ← he,← hbe,map_mul]
  simp only [map_mul,map_pow]
  ring

theorem same_double (h : Target p) (u z a b : K[X])
    (hu : IsCoprime u p) (ha : IsCoprime a p) (hz : u ∣ p-z^2) (hb : a ∣ p-b^2)
    (hs : Same p u a) :
    ∃ T : Jac p, cls (mum p u z) = cls (mum p a b) + (2:ℕ) • T := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  have hm := mum_ne p u z
  have hm' := mum_ne p a (-b)
  have hn := norm_mul (norm_mum h u z hz) (norm_mum h a (-b) (by simpa using hb))
  have hi := mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hm,hm'⟩)
  have hlc := neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr (irreducible h).ne_zero)
  let c := (-p.leadingCoeff)^(u.natDegree+a.natDegree)
  have he : AdjoinRoot.mk p (C c*(u*a)) = value p u * value p a := by
    unfold value c
    simp only [pow_add,map_mul]
    ring
  obtain ⟨w,hw⟩ := hs
  obtain ⟨T,hT⟩ := kernel h _ hi _ hn (hu.mul_left ha) c (pow_ne_zero _ hlc)
    ⟨value p a * w,by rw [he,hw]; ring⟩
  rw [cls_mul hm hm', neg_mum h a b hb, ← sub_eq_add_neg] at hT
  exact ⟨T,by rw [add_comm]; exact sub_eq_iff_eq_add.mp hT⟩

end Descent

/-- Odd-degree two-descent with the point at infinity as origin. -/
theorem kummer {p : K[X]} (h : Target p) :
    ∃ r : Jac p → K[X], r 0 = 1 ∧ (∀ P, Represents p (r P)) ∧
      ∀ P Q, Same p (r P) (r Q) → ∃ T : Jac p, P = Q + (2:ℕ) • T := by
  choose r hr using Descent.reduced h
  refine ⟨r,(hr 0).1 rfl,fun P => (hr P).2.1,?_⟩
  intro P Q hs
  obtain ⟨z,hz,hP⟩ := (hr P).2.2
  obtain ⟨b,hb,hQ⟩ := (hr Q).2.2
  rw [← hP,← hQ]
  exact Descent.same_double h _ z _ b (hr P).2.1.2.2.1 (hr Q).2.1.2.2.1 hz hb hs

namespace Descent
open DotFaltMumford DotFaltSquareClasses
open scoped NumberField nonZeroDivisors Classical

variable {p : K[X]}

theorem binomial_shape (h : Target p) : ∃ a : K, p = 1 + C a * X^5 := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,rfl⟩
  · exact ⟨-(4*((-t^2+4*t+3)/7^3)),by simp [d2, sub_eq_add_neg]⟩
  · exact ⟨-(4*(20*t^2+11*t-45)),by simp [d4, sub_eq_add_neg]⟩

section
variable [Fact (Irreducible p)]

/-- Over the root field, x = -α X carries the branch point α to -1. -/
def transportPoly (p : K[X]) (u : K[X]) : (AdjoinRoot p)[X] :=
  (u.map (algebraMap K (AdjoinRoot p))).comp (C (-AdjoinRoot.root p) * X)

theorem transport_shape (h : Target p) :
    AdjoinRoot.root p ≠ 0 ∧ transportPoly p p = X^5+1 := by
  obtain ⟨a,he⟩ := binomial_shape h
  have he' : 1 + algebraMap K (AdjoinRoot p) a * AdjoinRoot.root p ^ 5 = 0 := by
    have e := congrArg (AdjoinRoot.mk p) he.symm
    rw [AdjoinRoot.mk_self] at e
    rw [map_add,map_one,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at e
    exact e
  constructor
  · intro e
    simp [e] at he'
  · have hm : (p.map (algebraMap K (AdjoinRoot p))) =
        1 + C (algebraMap K (AdjoinRoot p) a) * X^5 := by
      exact (congrArg (Polynomial.map (algebraMap K (AdjoinRoot p))) he).trans
        (by rw [Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
          Polynomial.map_pow,Polynomial.map_X])
    rw [transportPoly,hm,add_comp,one_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,show algebraMap K (AdjoinRoot p) a *
        (-AdjoinRoot.root p)^5 = 1 by linear_combination -he',map_one,one_mul,add_comm]

theorem transport_dvd (h : Target p) (u z : K[X]) (hz : u ∣ p-z^2) :
    transportPoly p u ∣ X^5 + 1 - (transportPoly p z)^2 := by
  obtain ⟨q,hq⟩ := hz
  refine ⟨transportPoly p q,?_⟩
  rw [← (transport_shape h).2]
  have he := congrArg (transportPoly p) hq
  simpa only [transportPoly,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
    sub_comp,pow_comp,mul_comp] using he

def normalizedSupport (p u : K[X]) [Fact (Irreducible p)] : (AdjoinRoot p)[X] :=
  C (((-AdjoinRoot.root p)^u.natDegree)⁻¹) * transportPoly p u

theorem support_monic (h : Target p) (u : K[X]) (hu : u.Monic) :
    (normalizedSupport p u).Monic := by
  have hn := neg_ne_zero.mpr (transport_shape h).1
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [transportPoly,leadingCoeff_comp (by rw [natDegree_C_mul_X _ hn]; decide),
    leadingCoeff_C_mul_X,(hu.map _).leadingCoeff,hu.natDegree_map,one_mul]
  exact inv_mul_cancel₀ (pow_ne_zero _ hn)

theorem support_eval (u : K[X]) :
    (normalizedSupport p u).eval (-1) =
      ((-AdjoinRoot.root p)^u.natDegree)⁻¹ * AdjoinRoot.mk p u := by
  rw [normalizedSupport,eval_mul,eval_C,transportPoly,eval_comp,eval_mul,eval_C,eval_X,
    mul_neg_one,neg_neg,eval_map,← aeval_def,AdjoinRoot.aeval_eq]

theorem support_ne (h : Target p) {u : K[X]} (hu : Represents p u) :
    (normalizedSupport p u).eval (-1) ≠ 0 := by
  rw [support_eval]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (transport_shape h).1)))
    (mt AdjoinRoot.mk_eq_zero.mp ((irreducible h).coprime_iff_not_dvd.mp hu.2.2.1.symm))

theorem support_dvd (h : Target p) {u : K[X]} (hu : Represents p u) :
    ∃ z, normalizedSupport p u ∣ X^5 + 1 - z^2 := by
  obtain ⟨z,hz⟩ := hu.2.2.2
  have hn := neg_ne_zero.mpr (transport_shape h).1
  have hc := (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero u.natDegree hn))).map C
  exact ⟨_, (mul_dvd_mul (hc.dvd : _ ∣ (1 : (AdjoinRoot p)[X])) (dvd_refl (transportPoly p u))).trans (by rw [one_mul]; exact transport_dvd h u z hz)⟩

theorem support_same (h : Target p) {u a : K[X]} (hd : u.natDegree = a.natDegree)
    (hs : ∃ w : AdjoinRoot p, (normalizedSupport p u).eval (-1) =
      (normalizedSupport p a).eval (-1) * w^2) : Same p u a := by
  obtain ⟨w,hw⟩ := hs
  rw [support_eval,support_eval,hd,mul_assoc] at hw
  have he := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    (transport_shape h).1))) hw
  exact ⟨w,by rw [value,value,map_mul,map_mul,hd,he,mul_assoc]⟩
end

/-- Equal degree and equal square class in the root field suffice to agree modulo doubles. -/
theorem finite_labels (h : Target p) :
    ∃ (A : Type) (_ : Finite A) (l : {u // Represents p u} → A),
      ∀ u v, l u = l v → Same p u.val v.val := by
  let : Fact (Irreducible p) := ⟨irreducible h⟩
  let : NumberField K := supportRootNumberField Fermat75.f
  let L := AdjoinRoot p
  let : NumberField L := supportRootNumberField p
  let : Finite (allowed L) := allowed_finite L
  let φ (u : {u // Represents p u}) : allowed L :=
    ⟨label _ (support_ne h u.property),by
      obtain ⟨z,hz⟩ := support_dvd h u.property
      exact label_allowed _ z (support_monic h u.val u.property.1) hz _⟩
  let l (u : {u // Represents p u}) : Fin 3 × allowed L :=
    (⟨u.val.natDegree,Nat.lt_succ_of_le u.property.2.1⟩,φ u)
  refine ⟨_,inferInstanceAs (Finite (Fin 3 × allowed L)),l,?_⟩
  intro u v he
  exact support_same h (congrArg (fun z => z.1.val) he)
    (label_eq (hx := support_ne h u.property) (hy := support_ne h v.property) (congrArg (fun z => z.2.val) he))

end Descent

theorem index_of_labels {G A : Type} [AddCommGroup G] [Finite A] (l : G → A)
    (hl : ∀ x y, l x = l y → ∃ t, x = y + (2:ℕ) • t) :
    (nsmulAddMonoidHom (α := G) 2).range.FiniteIndex := by
  classical
  let N := (nsmulAddMonoidHom (α := G) 2).range
  let q : G → G ⧸ N := QuotientAddGroup.mk
  have hsur : Function.Surjective q := QuotientAddGroup.mk_surjective
  let s := Function.surjInv hsur
  apply AddSubgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective (fun x : G ⧸ N => l (s x))
  intro x y he
  obtain ⟨T,hT⟩ := hl (s x) (s y) he
  have hh : (2:ℕ) • T ∈ N := ⟨T,rfl⟩
  have heq : q (s x) = q (s y) := by
    rw [hT]
    unfold q
    rw [QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff _).mpr hh,add_zero]
  exact (Function.surjInv_eq hsur x).symm.trans (heq.trans (Function.surjInv_eq hsur y))

set_option maxHeartbeats 700000 in
theorem weakMordellWeil {p : K[X]} (h : Target p) :
    (nsmulAddMonoidHom (α := Jac p) 2).range.FiniteIndex := by
  obtain ⟨A,hA,l,hl⟩ := Descent.finite_labels h
  obtain ⟨r,_,hr,hk⟩ := kummer h
  exact index_of_labels (G := Jac p) (A := A) (fun P => l ⟨r P,hr P⟩) fun P Q he =>
    hk P Q (hl ⟨r P,hr P⟩ ⟨r Q,hr Q⟩ he)

end Fermat75
end

noncomputable section
namespace Fermat75.Descent
open Polynomial
open scoped nonZeroDivisors Classical
variable {p : K[X]}
theorem nonzero_mul (h : Target p) {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    I*J ≠ ⊥ := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  exact mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hi,hj⟩)

theorem scalar_norm (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥) :
    ∃ w : K[X], w ≠ 0 ∧ I * bar I = Ideal.span {base p w} := by
  obtain ⟨w,u,z,hw,hu,hz,rfl⟩ := frame h I hi
  exact ⟨_,mul_ne_zero (pow_ne_zero _ hw) hu,norm_frame h w u z hz⟩

open FractionalIdeal in
theorem dedekind (h : Target p) : IsDedekindDomain (Coord p) := by
  let : IsDomain (Coord p) := coord_domain (odd h)
  let F := FractionRing (Coord p)
  apply (isDedekindDomain_iff_mul_inv_cancel (K := F)).mpr
  intro I hi
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit F).mpr
  obtain ⟨a,J,ha,hJ⟩ := exists_eq_spanSingleton_mul I
  have hj : J ≠ ⊥ := by
    intro e
    apply hi
    rw [hJ,e,coeIdeal_bot,mul_zero]
    rfl
  obtain ⟨d,hd,he⟩ := scalar_norm h J hj
  have hu (r : Coord p) (hr : r ≠ 0) : IsUnit (algebraMap (Coord p) F r) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hr)
  rw [hJ]
  refine IsUnit.mul (((hu a ha).inv).map (spanSingleton (Coord p)⁰)) ?_
  apply isUnit_of_mul_isUnit_left (y := (bar J : FractionalIdeal (Coord p)⁰ F))
  rw [← coeIdeal_mul, he, coeIdeal_span_singleton]
  exact (hu _ (base_ne hd)).map (spanSingleton (Coord p)⁰)

theorem principal_of_zero (h : Target p) (I : Ideal (Coord p)) (hi : I ≠ ⊥)
    (he : cls I = 0) : ∃ x : Coord p, I = Ideal.span {x} := by
  let : IsDedekindDomain (Coord p) := dedekind h
  let A := Coord p
  let F (J : Ideal A) : Additive (ClassGroup A) :=
    if hj : J ≠ ⊥ then Additive.ofMul (ClassGroup.mk0 ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩)
    else 0
  let φ := FreeAbelianGroup.lift F
  have hf : relations p ≤ φ.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro D (⟨J,L,hj,hl,rfl⟩|⟨a,rfl⟩)
    · apply AddMonoidHom.mem_ker.mpr
      rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add]
      simp only [φ, FreeAbelianGroup.lift_apply_of,F,dite_eq_left hj,dite_eq_left hl,
        dite_eq_left (nonzero_mul h hj hl)]
      rw [add_comm]
      exact congrArg Additive.ofMul (map_mul ClassGroup.mk0
        (⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩ : (Ideal A)⁰)
        ⟨L,mem_nonZeroDivisors_iff_ne_zero.mpr hl⟩)
    · apply AddMonoidHom.mem_ker.mpr
      simp only [φ,FreeAbelianGroup.lift_apply_of,F]
      split
      · rename_i hn
        exact congrArg Additive.ofMul ((ClassGroup.mk0_eq_one_iff
          (mem_nonZeroDivisors_iff_ne_zero.mpr hn)).mpr (by infer_instance))
      · rfl
  have ht := congrArg (QuotientAddGroup.lift (relations p) φ hf) he
  rw [cls,QuotientAddGroup.lift_mk',map_zero] at ht
  simp only [φ,FreeAbelianGroup.lift_apply_of,F,dite_eq_left hi] at ht
  exact (Submodule.isPrincipal_iff _).mp ((ClassGroup.mk0_eq_one_iff
    (mem_nonZeroDivisors_iff_ne_zero.mpr hi)).mp ht)

theorem re_mem (u z : K[X]) (hz : u ∣ p-z^2) (a : Coord p) :
    a ∈ mum p u z ↔ u ∣ a.re - z*a.im := by
  constructor
  · intro ha
    obtain ⟨x,y,hxy⟩ := Ideal.mem_span_pair.mp ha
    rw [← hxy]
    have e : ((x * base p u + y * (base p z + Y p))).re -
        z * ((x * base p u + y * (base p z + Y p))).im =
        (x.re-z*x.im)*u + y.im*(p-z^2) := by
      simp [base,Y,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
      ring
    rw [e]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hz _)
  · rintro ⟨r,hr⟩
    apply Ideal.mem_span_pair.mpr
    refine ⟨base p r,base p a.im,?_⟩
    apply QuadraticAlgebra.ext <;> simp [base,Y,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination -hr

theorem norm_degree (h : Target p) (x : Coord p) (hx : x.im ≠ 0) :
    5 ≤ x.norm.natDegree := by
  have hp := (irreducible h).ne_zero
  have hd : (p*x.im^2).natDegree = 5 + 2*x.im.natDegree := by
    rw [natDegree_mul hp (pow_ne_zero _ hx),quintic h,natDegree_pow]
  have hr := natDegree_pow x.re 2
  rw [norm_formula]
  rcases lt_or_gt_of_ne (show (x.re^2).natDegree ≠ (p*x.im^2).natDegree by omega) with hl|hl
  · rw [natDegree_sub_eq_right_of_natDegree_lt hl]; omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hl]; omega

theorem unique_mum (h : Target p) (u z a b : K[X]) (hu : u.Monic) (ha : a.Monic)
    (hdu : u.natDegree ≤ 2) (hda : a.natDegree ≤ 2) (hz : u ∣ p-z^2) (hb : a ∣ p-b^2)
    (he : cls (mum p u z) = cls (mum p a b)) :
    u = a ∧ u ∣ z-b := by
  let : IsDedekindDomain (Coord p) := dedekind h
  have hn := nonzero_mul h (mum_ne p u z) (mum_ne p a (-b))
  have hnb : a ∣ p-(-b)^2 := by simpa using hb
  obtain ⟨x,hx⟩ := principal_of_zero h _ hn (by
    rw [cls_mul (mum_ne _ _ _) (mum_ne _ _ _),neg_mum h a b hb,he,add_neg_cancel])
  have hd := norm_mul (norm_mum h u z hz) (norm_mum h a (-b) hnb)
  rw [hx,bar_span,Ideal.span_singleton_mul_span_singleton,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hd
  have hh := (assoc_base _ _ hd).dvd
  have hi : x.im = 0 := by
    by_contra e
    have hl := norm_degree h x e
    have le := natDegree_le_of_dvd hh (mul_ne_zero hu.ne_zero ha.ne_zero)
    rw [natDegree_mul hu.ne_zero ha.ne_zero] at le
    omega
  have hw : x = base p x.re := QuadraticAlgebra.ext rfl hi
  have hpair : Ideal.span {base p a} * mum p u z = Ideal.span {base p x.re} * mum p a b := by
    have hw' := congrArg (fun a : Coord p => Ideal.span {a}) hw
    rw [← show Ideal.span {x} = Ideal.span {base p x.re} from hw']
    rw [← hx,← norm_mum h a b hb,bar_mum h]
    ac_rfl
  have aux (r s v w : K[X]) (J : Ideal (Coord p))
      (e : Ideal.span {base p r} * mum p v w = Ideal.span {base p s} * J) : s ∣ r := by
    have hmem : base p w + Y p ∈ mum p v w := Ideal.subset_span (by simp)
    have hmul := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (base p r)) hmem
    rw [e] at hmul
    obtain ⟨y,_,hy⟩ := Ideal.mem_span_singleton_mul.mp hmul
    exact ⟨y.im, by simpa [base,Y,QuadraticAlgebra.im_mul] using congrArg QuadraticAlgebra.im hy.symm⟩
  have heq : Ideal.span {base p x.re} = Ideal.span {base p a} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact map_dvd _ (aux _ _ _ _ _ hpair.symm)
    · exact map_dvd _ (aux _ _ _ _ _ hpair)
  rw [heq] at hpair
  have hh' : mum p u z = mum p a b :=
    mul_left_cancel₀ (mt Ideal.span_singleton_eq_bot.mp (base_ne ha.ne_zero)) hpair
  have hdv (r s v w : K[X]) (hv : r ∣ p-v^2) (e : mum p r v = mum p s w) : r ∣ s := by
    have hem : base p s ∈ mum p r v := by rw [e]; exact Ideal.subset_span (by simp)
    simpa [base] using (re_mem r v hv _).mp hem
  have heua := eq_of_monic_of_associated hu ha (associated_of_dvd_dvd
    (hdv u a z b hz hh') (hdv a u b z hb hh'.symm))
  have hv : base p z + Y p ∈ mum p a b := by
    rw [← hh']; exact Ideal.subset_span (by simp)
  exact ⟨heua,by simpa [base,Y,heua] using (re_mem a b hb _).mp hv⟩

end Fermat75.Descent
end

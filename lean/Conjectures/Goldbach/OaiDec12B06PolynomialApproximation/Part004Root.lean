import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Minpoly
section

/-!
# Naive height

For an algebraic number the height used for approximation is
the maximum absolute coefficient of the primitive integer version
of the minimal polynomial.
-/

section
noncomputable section
open Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

variable {K : Type*} [Field K] [CharZero K]

structure IsPrimitiveMinpoly (x : K) (P : ℤ[X]) : Prop where
  primitive : P.IsPrimitive
  lc_pos : 0 < P.leadingCoeff
  assoc : Associated (P.map (algebraMap ℤ ℚ)) (minpoly ℚ x)

variable {x : K} {P Q : ℤ[X]}

theorem exists_isPrimitiveMinpoly (hx : IsAlgebraic ℚ x) : ∃ P, IsPrimitiveMinpoly x P := by
  obtain ⟨b, hb, hb'⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ x)
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ x) = P at hb'
  have hP : Associated (P.map (algebraMap ℤ ℚ)) (minpoly ℚ x) := by
    rw [hb', ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul, mul_comm]
    apply associated_mul_unit_left
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb))).map C
  have hP0 : P ≠ 0 := by
    intro h
    exact hP.ne_zero_iff.mpr (minpoly.ne_zero hx.isIntegral) (by rw [h, Polynomial.map_zero])
  have hQ : Associated (P.primPart.map (algebraMap ℤ ℚ)) (minpoly ℚ x) := by
    refine .trans (.symm ?_) hP
    conv_lhs => rw [P.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C, mul_comm]
    apply associated_mul_unit_left
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hP0))).map C
  rcases (leadingCoeff_ne_zero.mpr P.isPrimitive_primPart.ne_zero).lt_or_gt with h | h
  · exact ⟨-P.primPart, fun a ha ↦ P.isPrimitive_primPart a (dvd_neg.mp ha),
      by rwa [leadingCoeff_neg, neg_pos], by rw [Polynomial.map_neg]; exact hQ.neg_left⟩
  · exact ⟨P.primPart, P.isPrimitive_primPart, h, hQ⟩

theorem IsPrimitiveMinpoly.unique (hp : IsPrimitiveMinpoly x P)
    (hq : IsPrimitiveMinpoly x Q) : P = Q := by
  have hm := hp.assoc.trans hq.assoc.symm
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd
    ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P Q hp.primitive).mpr hm.dvd)
    ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q P hq.primitive).mpr hm.symm.dvd)
  obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hau] at hu
  rcases Int.isUnit_iff.mp ha with rfl | rfl
  · simpa using hu
  · exact ((by simpa [← hu] using hq.lc_pos : P.leadingCoeff < 0).asymm hp.lc_pos).elim

open Classical in
/-- The primitive integral minimal polynomial of an algebraic number,
normalized to have positive leading coefficient. -/
def primitiveMinpoly (x : K) : ℤ[X] :=
  if hx : IsAlgebraic ℚ x then (exists_isPrimitiveMinpoly hx).choose else 0

theorem primitiveMinpoly_spec (hx : IsAlgebraic ℚ x) :
    IsPrimitiveMinpoly x (primitiveMinpoly x) := by
  rw [primitiveMinpoly, dite_eq_left hx]
  exact (exists_isPrimitiveMinpoly hx).choose_spec

/-- Naive height (not logarithmic). -/
def naiveHeight (x : K) : ℝ := (primitiveMinpoly x).supNorm

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Height
section

/-!
# Polynomials, coefficient vectors and naive heights

Support for approximation in fixed degree, including finite sets of bounded
height, and a height bound at a root via Mahler measure.
-/

section
noncomputable section
open Polynomial

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

/-! ## Coefficient vectors -/

abbrev Vec (d : ℕ) (R : Type*) := Fin (d+1) → R

variable {d : ℕ}

section
variable {R S : Type*} [Semiring R] [Semiring S]

open scoped Classical in
/-- `ofFn (d+1)`, hiding the `DecidableEq` instance. -/
def ofVec : Vec d R →ₗ[R] R[X] := ofFn (d+1)

open scoped Classical

lemma ofVec_injective (d : ℕ) : Function.Injective (ofVec (d := d) (R := R)) :=
  injective_ofFn _

lemma ofVec_eq_zero {v : Vec d R} : ofVec v = 0 ↔ v = 0 :=
  map_eq_zero_iff _ (ofVec_injective d)

lemma natDegree_ofVec_le (v : Vec d R) : (ofVec v).natDegree ≤ d :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v)

lemma toFn_apply (f : R[X]) {n : ℕ} (i : Fin n) : toFn n f i = f.coeff i := rfl

@[simp] lemma toFn_ofVec (v : Vec d R) : toFn (d+1) (ofVec v) = v :=
  toFn_comp_ofFn_eq_id _ v

lemma ofVec_toFn {f : R[X]} (hf : f.natDegree ≤ d) : ofVec (toFn (d+1) f) = f :=
  ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hf)

@[simp] lemma coeff_ofVec (v : Vec d R) (i : Fin (d+1)) :
    (ofVec v).coeff i = v i := congrFun (toFn_ofVec v) i

lemma ofVec_sum (v : Vec d R) : ofVec v = ∑ i, monomial i.val (v i) :=
  ofFn_eq_sum_monomial v

lemma map_ofVec (v : Vec d R) (f : R →+* S) :
    (ofVec v).map f = ofVec (fun i ↦ f (v i)) := by
  simp [ofVec_sum, Polynomial.map_sum]

lemma toFn_map (f : R[X]) (g : R →+* S) (n : ℕ) :
    toFn n (f.map g) = fun i ↦ g (toFn n f i) := by
  ext i
  exact coeff_map _ _

end

lemma aeval_ofVec {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (x : S) (v : Vec d R) :
    aeval x (ofVec v) = ∑ i, algebraMap R S (v i) * x ^ i.val := by
  simp [ofVec_sum]

/-! ## supNorm -/

section
variable {R : Type*} [NormedRing R]

lemma supNorm_le_iff {f : R[X]} {C : ℝ} : f.supNorm ≤ C ↔ ∀ i, ‖f.coeff i‖ ≤ C := by
  refine ⟨fun h i ↦ (f.le_supNorm i).trans h, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := f.exists_eq_supNorm
  exact hi.trans_le (h i)

lemma supNorm_pos {f : R[X]} (hf : f ≠ 0) : 0 < f.supNorm :=
  f.supNorm_nonneg.lt_of_ne' (mt f.supNorm_eq_zero_iff.mp hf)

lemma supNorm_add_le (f g : R[X]) : (f+g).supNorm ≤ f.supNorm + g.supNorm := by
  refine supNorm_le_iff.mpr fun i ↦ ?_
  rw [coeff_add]
  exact (norm_add_le ..).trans (add_le_add (f.le_supNorm i) (g.le_supNorm i))

lemma supNorm_smul [NormMulClass R] (a : R) (f : R[X]) :
    (a • f).supNorm = ‖a‖ * f.supNorm := by
  refine le_antisymm (supNorm_le_iff.mpr fun i ↦ ?_) ?_
  · rw [Polynomial.coeff_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (f.le_supNorm i) (norm_nonneg _)
  · obtain ⟨i, hi⟩ := f.exists_eq_supNorm
    rw [hi, ← norm_mul, ← smul_eq_mul, ← Polynomial.coeff_smul]
    exact le_supNorm _ _

lemma supNorm_map {S : Type*} [NormedRing S] (f : R[X]) (g : R →+* S)
    (hg : ∀ x, ‖g x‖ = ‖x‖) : (f.map g).supNorm = f.supNorm := by
  simp only [supNorm_eq_iSup, coeff_map, hg]

lemma supNorm_map_int [NormSMulClass ℤ R] [NormOneClass R] (f : ℤ[X]) :
    (f.map (algebraMap ℤ R)).supNorm = f.supNorm := by
  refine supNorm_map _ _ fun x ↦ ?_
  change ‖(x : R)‖ = _
  rw [norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one, Int.cast_abs, Int.norm_eq_abs]

lemma norm_toFn_le (f : R[X]) (n : ℕ) : ‖toFn n f‖ ≤ f.supNorm :=
  (pi_norm_le_iff_of_nonneg f.supNorm_nonneg).mpr fun i ↦ f.le_supNorm i

lemma norm_toFn {f : R[X]} (hf : f.natDegree ≤ d) :
    ‖toFn (d+1) f‖ = f.supNorm := by
  refine (norm_toFn_le ..).antisymm (supNorm_le_iff.mpr fun i ↦ ?_)
  by_cases hi : i < d+1
  · exact norm_le_pi_norm (toFn (d+1) f) ⟨i, hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega), norm_zero]
    exact norm_nonneg _

@[simp] lemma supNorm_ofVec (v : Vec d R) : (ofVec v).supNorm = ‖v‖ := by
  rw [← norm_toFn (natDegree_ofVec_le v), toFn_ofVec]

end

lemma one_le_supNorm {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ f.supNorm := by
  refine le_trans ?_ (f.le_supNorm f.natDegree)
  change _ ≤ ‖f.leadingCoeff‖
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf)

lemma finite_supNorm_le (d : ℕ) (H : ℝ) :
    {f : ℤ[X] | f.natDegree ≤ d ∧ f.supNorm ≤ H}.Finite :=
  (((isCompact_closedBall (0 : Vec d ℤ) H).finite_of_discrete).image ofVec).subset <| by
    rintro f ⟨hd, hH⟩
    exact ⟨toFn _ f, by simpa [Metric.mem_closedBall, norm_toFn hd], ofVec_toFn hd⟩

/-! ### Height bounds for divisors -/

def heightFactor (d : ℕ) : ℝ := 2 ^ d * (d+1 : ℝ)

lemma heightFactor_pos (d : ℕ) : 0 < heightFactor d := by
  unfold heightFactor
  positivity

lemma supNorm_le_of_dvd {f g : ℤ[X]} (hfg : f ∣ g) (hg : g ≠ 0) (hd : g.natDegree ≤ d) :
    f.supNorm ≤ heightFactor d * g.supNorm := by
  let α := algebraMap ℤ ℂ
  have hm : (f.map α).mahlerMeasure ≤ (g.map α).mahlerMeasure := by
    obtain ⟨q, rfl⟩ := hfg
    rw [Polynomial.map_mul, mahlerMeasure_mul]
    refine le_mul_of_one_le_right (mahlerMeasure_nonneg _) ?_
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective (show Function.Injective α from Int.cast_injective)]
    change (1 : ℝ) ≤ ‖(q.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul hg))
  rw [← supNorm_map_int (R := ℂ) f, ← supNorm_map_int (R := ℂ) g, heightFactor, mul_assoc]
  refine (supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure _).trans
    (mul_le_mul ?_ (hm.trans ?_) (mahlerMeasure_nonneg _) (by positivity))
  · have hfd : (f.map α).natDegree ≤ d :=
      natDegree_map_le.trans ((natDegree_le_of_dvd hfg hg).trans hd)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hfd)
  · refine (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (supNorm_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    exact (add_le_add_left (Nat.cast_le.mpr (natDegree_map_le.trans hd)) 1).trans
      (le_self_pow₀ (by simp) (by decide))

/-! ## primitiveMinpoly -/

variable {K : Type*} [Field K] [CharZero K] {x : K}

lemma primitiveMinpoly_ne_zero (hx : IsAlgebraic ℚ x) : primitiveMinpoly x ≠ 0 :=
  (primitiveMinpoly_spec hx).primitive.ne_zero

lemma one_le_naiveHeight (hx : IsAlgebraic ℚ x) : 1 ≤ naiveHeight x :=
  one_le_supNorm (primitiveMinpoly_ne_zero hx)

lemma aeval_primitiveMinpoly (hx : IsAlgebraic ℚ x) : aeval x (primitiveMinpoly x) = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  exact minpoly.dvd_iff.mp (primitiveMinpoly_spec hx).assoc.symm.dvd

lemma primitiveMinpoly_natDegree (hx : IsAlgebraic ℚ x) :
    (primitiveMinpoly x).natDegree = (minpoly ℚ x).natDegree := by
  have h := (primitiveMinpoly_spec hx).assoc
  have h0 := minpoly.ne_zero hx.isIntegral
  rw [← natDegree_map_eq_of_injective
    (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)]
  exact (natDegree_le_of_dvd h.dvd h0).antisymm
    (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr h0))

lemma primitiveMinpoly_dvd (hx : IsAlgebraic ℚ x) {f : ℤ[X]} (h : aeval x f = 0) :
    primitiveMinpoly x ∣ f := by
  rw [← aeval_map_algebraMap ℚ] at h
  have hp := primitiveMinpoly_spec hx
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp.primitive).mpr
  exact hp.assoc.dvd.trans (minpoly.dvd ℚ x h)

lemma primitiveMinpoly_integral (hx : IsIntegral ℤ x) :
    primitiveMinpoly x = minpoly ℤ x := by
  apply (primitiveMinpoly_spec (hx.tower_top (A := ℚ)).isAlgebraic).unique
  exact ⟨(minpoly.monic hx).isPrimitive, by rw [(minpoly.monic hx).leadingCoeff]; decide,
    by rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx]⟩

lemma primitiveMinpoly_monic (hx : IsIntegral ℤ x) : (primitiveMinpoly x).Monic := by
  rw [primitiveMinpoly_integral hx]
  exact minpoly.monic hx

lemma map_primitiveMinpoly_integral (hx : IsIntegral ℤ x) :
    (primitiveMinpoly x).map (algebraMap ℤ ℚ) = minpoly ℚ x := by
  rw [primitiveMinpoly_integral hx, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx]

lemma intMap_injective : Function.Injective (algebraMap ℤ K) := Int.cast_injective

lemma map_int_ne_zero {f : ℤ[X]} (hf : f ≠ 0) : f.map (algebraMap ℤ K) ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_map_of_injective intMap_injective,
    map_ne_zero_iff _ intMap_injective]
  exact leadingCoeff_ne_zero.mpr hf

lemma natDegree_map_int (f : ℤ[X]) :
    (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective intMap_injective _

lemma isAlgebraic_of_aeval_eq_zero {f : ℤ[X]} (hf : f ≠ 0) (h : aeval x f = 0) :
    IsAlgebraic ℚ x :=
  ⟨f.map (algebraMap ℤ ℚ), map_int_ne_zero hf, by rw [aeval_map_algebraMap]; exact h⟩

/-- Degree and height control even in case of a reducible polynomial. -/
lemma bounds_of_root {f : ℤ[X]} (hf : f ≠ 0) (h : aeval x f = 0) (hd : f.natDegree ≤ d) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ d ∧
      naiveHeight x ≤ heightFactor d * f.supNorm := by
  have hx := isAlgebraic_of_aeval_eq_zero hf h
  have hdvd := primitiveMinpoly_dvd hx h
  rw [← primitiveMinpoly_natDegree hx]
  exact ⟨hx, (natDegree_le_of_dvd hdvd hf).trans hd, supNorm_le_of_dvd hdvd hf hd⟩

lemma associated_minpoly_of_root {f : ℤ[X]} (h : aeval x f = 0)
    (hi : Irreducible (f.map (algebraMap ℤ ℚ))) :
    Associated (f.map (algebraMap ℤ ℚ)) (minpoly ℚ x) := by
  rw [← aeval_map_algebraMap ℚ] at h
  have hx : IsAlgebraic ℚ x := ⟨_, hi.ne_zero, h⟩
  have hdvd := minpoly.dvd ℚ x h
  exact associated_of_dvd_dvd ((minpoly.irreducible hx.isIntegral).dvd_symm hi hdvd) hdvd

lemma primitiveMinpoly_eq_of_root {f : ℤ[X]} (h : aeval x f = 0)
    (hi : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hp : f.IsPrimitive) (hl : 0 < f.leadingCoeff) :
    primitiveMinpoly x = f :=
  (primitiveMinpoly_spec (isAlgebraic_of_aeval_eq_zero hp.ne_zero h)).unique
    ⟨hp, hl, associated_minpoly_of_root h hi⟩

theorem finite_naiveHeight_le (d : ℕ) (H : ℝ) :
    {x : K | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ d ∧ naiveHeight x ≤ H}.Finite :=
  ((finite_supNorm_le d H).biUnion (fun f _ ↦ (f.rootSet K).toFinite)).subset <| by
    rintro x ⟨hx, hd, hH⟩
    rw [← primitiveMinpoly_natDegree hx] at hd
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨hd, hH⟩, (mem_rootSet_of_ne (primitiveMinpoly_ne_zero hx)).mpr
      (aeval_primitiveMinpoly hx)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Root
section

/-!
# Root test

A sufficient and a necessary test on the evaluation, for a polynomial
to have a root over the given complete field in a small ball.
Their difference is second-order in the radius, uniformly in degree
bounded by d after scaling by the height.

Also proves persistence of a simple root under perturbation with bounded
degree, and local constancy of all-real rootedness on the regular locus
allowing the degree to drop by one. Includes a polynomial test via the
resultant to detect this locus.
-/

section
noncomputable section

open Filter Metric Polynomial
open scoped Topology

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

variable {K : Type*} [NontriviallyNormedField K] {d : ℕ}

lemma pow_difference_bound {x y : K} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * R ^ (n-1) * ‖x - y‖ := by
  have hR := (norm_nonneg _).trans hx
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  suffices _ ≤ ∑ _i ∈ Finset.range n, R ^ (n-1) by simpa
  apply norm_sum_le_of_le
  intro i hi
  rw [norm_mul, norm_pow, norm_pow]
  rw [Finset.mem_range] at hi
  calc
    _ ≤ R ^ i * R ^ (n-1-i) := by gcongr
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]

/-- Uniform bounds for evaluation, derivative evaluation, and
difference from linearization. -/
structure RootConstant (d : ℕ) (ξ : K) where
  c : ℝ
  pos : 0 < c
  eval {f : K[X]} (hf : f.natDegree ≤ d) : ‖f.eval ξ‖ ≤ c * f.supNorm
  deriv {f : K[X]} (hf : f.natDegree ≤ d) : ‖(derivative f).eval ξ‖ ≤ c * f.supNorm
  error {f : K[X]} (hf : f.natDegree ≤ d) {R : ℝ} (hR : R ≤ 1)
      {x y : K} (hx : dist x ξ ≤ R) (hy : dist y ξ ≤ R) :
    ‖f.eval x - f.eval y - (derivative f).eval ξ * (x-y)‖ ≤
      c * f.supNorm * R * dist x y

private lemma error_eq (ξ x y : K) {f : K[X]} (hf : f.natDegree ≤ d) :
    f.eval x - f.eval y - (derivative f).eval ξ * (x-y) =
      ∑ i ∈ Finset.range d, (taylor ξ f).coeff (i+2) *
        ((x-ξ) ^ (i+2) - (y-ξ) ^ (i+2)) := by
  have e (x : K) : f.eval x = (taylor ξ f).eval (x-ξ) := by
    rw [taylor_eval, sub_add_cancel]
  have h : (taylor ξ f).natDegree < d+2 := by rw [natDegree_taylor]; omega
  rw [e x, e y, eval_eq_sum_range' h, eval_eq_sum_range' h, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp

lemma nonempty_rootConstant [CompleteSpace K] (d : ℕ) (ξ : K) :
    Nonempty (RootConstant d ξ) := by
  let L := ((toFn (d+1)).comp ((taylor ξ).comp ofVec) :
      Vec d K →ₗ[K] Vec d K).toContinuousLinearMap
  have b {f : K[X]} (hf : f.natDegree ≤ d) (i : ℕ) :
      ‖(taylor ξ f).coeff i‖ ≤ ‖L‖ * f.supNorm := by
    refine ((taylor ξ f).le_supNorm i).trans ?_
    have hl := L.le_opNorm (toFn (d+1) f)
    change ‖toFn _ (taylor ξ (ofVec (toFn _ f)))‖ ≤ _ at hl
    rwa [ofVec_toFn hf, norm_toFn (by simpa), norm_toFn hf] at hl
  let c : ℝ := ∑ i ∈ Finset.range d, ‖L‖ * (i+2 : ℕ)
  obtain ⟨C, hc, hC⟩ : ∃ C > c, ‖L‖ < C := by
    obtain ⟨C,h⟩ := exists_gt (max c ‖L‖)
    exact ⟨C, max_lt_iff.mp h⟩
  refine ⟨C, (norm_nonneg _).trans_lt hC, fun {f} hf ↦ ?_, fun {f} hf ↦ ?_, ?_⟩
  · rw [← taylor_coeff_zero]
    exact (b hf 0).trans (mul_le_mul_of_nonneg_right hC.le f.supNorm_nonneg)
  · rw [← taylor_coeff_one]
    exact (b hf 1).trans (mul_le_mul_of_nonneg_right hC.le f.supNorm_nonneg)
  intro f hf R hR x y hx hy
  have hR0 := dist_nonneg.trans hx
  have hs := f.supNorm_nonneg
  apply le_trans _ (show c * _ * _ * _ ≤ _ by gcongr)
  rw [error_eq ξ x y hf]
  simp only [c, Finset.sum_mul]
  apply norm_sum_le_of_le
  intro i _
  rw [dist_eq_norm] at hx hy
  rw [norm_mul]
  refine (mul_le_mul (b hf _) (pow_difference_bound hx hy _) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
  calc
    _ ≤ ‖L‖ * f.supNorm * ((i+2 : ℕ) * R * dist x y) := by
      gcongr
      exact pow_le_of_le_one hR0 hR (by omega)
    _ = _ := by ring

variable {ξ : K} {f : K[X]} {R : ℝ}

namespace RootConstant

lemma necessary (A : RootConstant d ξ) (hf : f.natDegree ≤ d)
    (hR : R ≤ 1) {x : K} (hx : dist x ξ ≤ R) (h : f.eval x = 0) :
    ‖f.eval ξ‖ ≤ (‖(derivative f).eval ξ‖ + A.c * f.supNorm * R) * R := by
  have hR0 := dist_nonneg.trans hx
  have he := A.error hf hR (x := ξ) (by simpa) hx
  rw [h, sub_zero, dist_comm] at he
  rw [add_comm, add_mul]
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add (he.trans <| mul_le_mul_of_nonneg_left hx
    (mul_nonneg (mul_nonneg A.pos.le f.supNorm_nonneg) hR0))
  rw [norm_mul, ← dist_eq_norm, dist_comm]
  gcongr

lemma sufficient [CompleteSpace K] (A : RootConstant d ξ) (hf : f.natDegree ≤ d)
    (hR0 : 0 ≤ R) (hR : R ≤ 1)
    (h : ‖f.eval ξ‖ < (‖(derivative f).eval ξ‖ - A.c * f.supNorm * R) * R) :
    ∃ x, dist x ξ ≤ R ∧ f.eval x = 0 := by
  let a := (derivative f).eval ξ
  let c : NNReal := ⟨_, mul_nonneg (mul_nonneg A.pos.le f.supNorm_nonneg) hR0⟩
  have ha : a ≠ 0 := by
    have : 0 < ‖a‖ - c :=
      pos_of_mul_pos_left ((norm_nonneg _).trans_lt h) hR0
    exact norm_pos_iff.mp (c.coe_nonneg.trans_lt (sub_pos.mp this))
  let L := a • ContinuousLinearMap.id K K
  have hL : ApproximatesLinearOn (fun x ↦ f.eval x) L (closedBall ξ R) c := by
    intro x hx y hy
    rw [← dist_eq_norm x y]
    exact A.error hf hR hx hy
  let L' : L.NonlinearRightInverse :=
    ⟨fun x ↦ a⁻¹ * x, ⟨‖a‖⁻¹, by positivity⟩,
      fun x ↦ by rw [norm_mul, norm_inv]; exact le_rfl, fun x ↦ by simp [L, ha]⟩
  apply hL.surjOn_closedBall_of_nonlinearRightInverse L' hR0 (Set.Subset.refl _)
  rw [mem_closedBall, dist_zero_left]
  change ‖f.eval ξ‖ ≤ (‖a‖⁻¹⁻¹ - c) * R
  rw [inv_inv]
  exact h.le

/-- Root distance controls the evaluation; the same is true for a distance
truncated from above at one. -/
lemma eval_le (A : RootConstant d ξ) (hf : f.natDegree ≤ d) {D : ℝ}
    (hD : 1 ≤ D ∨ ∃ x, dist ξ x ≤ D ∧ f.eval x = 0) :
    ‖f.eval ξ‖ ≤ (2 * A.c) * f.supNorm * D := by
  have hc := A.pos
  have hs := f.supNorm_nonneg
  rw [mul_assoc 2 A.c, two_mul]
  by_cases h : 1 ≤ D
  · exact (A.eval hf).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) h))
  obtain ⟨x, hx, h0⟩ := hD.resolve_left h
  rw [dist_comm] at hx
  have hD' := (lt_of_not_ge h).le
  exact (A.necessary hf hD' hx h0).trans (mul_le_mul_of_nonneg_right
    (add_le_add (A.deriv hf) (mul_le_of_le_one_right (by positivity) hD'))
    (dist_nonneg.trans hx))

end RootConstant

/-! ## Persistence of simple roots -/

lemma continuous_ofVec_comp [CompleteSpace K] (d : ℕ) (L : K[X] →ₗ[K] K) :
    Continuous (fun v : Vec d K ↦ L (ofVec v)) :=
  (L.comp ofVec).continuous_of_finiteDimensional

section
variable [CompleteSpace K] {v : Vec d K}

lemma persists (hr : (ofVec v).eval ξ = 0) (hs : (derivative (ofVec v)).eval ξ ≠ 0)
    {U : Set K} (hU : U ∈ 𝓝 ξ) :
    ∀ᶠ w in 𝓝 v, ∃ x ∈ U, (ofVec w).eval x = 0 := by
  obtain ⟨A⟩ := nonempty_rootConstant d ξ
  obtain ⟨r, hr0, hU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨s, hs0, hs⟩ := exists_pos_mul_lt (norm_pos_iff.mpr hs) (A.c * ‖v‖)
  let R := min (min 1 r) s
  have hR : 0 < R := by unfold R; positivity
  have he : ∀ᶠ w in 𝓝 v, ‖(ofVec w).eval ξ‖ <
      (‖(derivative (ofVec w)).eval ξ‖ - A.c * ‖w‖ * R) * R := by
    apply (isOpen_lt _ _).mem_nhds
    · rw [Set.mem_ofPred_eq, hr, norm_zero]
      refine mul_pos (sub_pos.mpr (lt_of_le_of_lt ?_ hs)) hR
      exact mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg A.pos.le (norm_nonneg _))
    · exact (continuous_ofVec_comp d (leval ξ)).norm
    · exact (((continuous_ofVec_comp d ((leval ξ).comp derivative)).norm).sub
        ((continuous_const.mul continuous_norm).mul continuous_const)).mul continuous_const
  filter_upwards [he] with w hw
  obtain ⟨x,hx,hx0⟩ := A.sufficient (natDegree_ofVec_le w) hR.le
    ((min_le_left ..).trans (min_le_left ..)) (by simpa)
  exact ⟨x,hU (hx.trans ((min_le_left ..).trans (min_le_right ..))), hx0⟩

lemma persists_of_separable (h : (ofVec v).Separable) (hr : (ofVec v).eval ξ = 0)
    {U : Set K} (hU : U ∈ 𝓝 ξ) :
    ∀ᶠ w in 𝓝 v, ∃ x ∈ U, (ofVec w).eval x = 0 := by
  refine persists hr (fun h0 ↦ ?_) hU
  simpa [hr, h0] using IsCoprime.map h (evalRingHom ξ)

end

lemma splits_of_many_roots {F : Type*} [Field F] {g : F[X]} (h : g.natDegree ≤ g.roots.card + 1) :
    g.Splits := by
  by_cases hg : g = 0
  · subst g; exact Splits.zero
  obtain ⟨f, hf⟩ := prod_multiset_X_sub_C_dvd g
  rw [hf] at hg ⊢
  conv_lhs at h => rw [hf, natDegree_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg),
    natDegree_multiset_prod_X_sub_C_eq_card]
  refine .mul (.multisetProd ?_)
    (.of_degree_le_one (degree_le_of_natDegree_le (show f.natDegree ≤ 1 by omega)))
  intro p hp
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hp
  exact Splits.X_sub_C _

lemma splits_persists [CompleteSpace K] {v : Vec d K} (h : (ofVec v).Splits)
    (hs : (ofVec v).Separable) (hd : d ≤ (ofVec v).natDegree + 1) :
    ∀ᶠ w in 𝓝 v, (ofVec w).Splits := by
  classical
  let s := (ofVec v).roots.toFinset
  have he : ∀ᶠ w in 𝓝 v, ∀ x : s, ∃ y : K,
      (∀ z : s, x ≠ z → dist y x < dist y z) ∧ (ofVec w).eval y = 0 := by
    rw [eventually_all]
    intro x
    apply persists_of_separable hs (ξ := (x : K))
      (U := {y | ∀ z : s, x ≠ z → dist y x < dist y z})
    · exact (mem_roots'.mp (Multiset.mem_toFinset.mp x.property)).2
    · refine eventually_all.mpr fun z ↦ eventually_all.mpr fun hne ↦ ?_
      exact (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).mem_nhds
          (by simp [show (x : K) ≠ z from fun e ↦ hne (Subtype.ext e)])
  filter_upwards [he] with w hw
  choose y hy hy0 using hw
  by_cases hw0 : ofVec w = 0
  · rw [hw0]; exact Splits.zero
  have hcard : s.card ≤ (ofVec w).roots.toFinset.card := by
    rw [← Finset.card_attach]
    apply Finset.card_le_card_of_injOn y
    · exact fun x _ ↦ Multiset.mem_toFinset.mpr ((mem_roots hw0).mpr (hy0 x))
    · intro x _ z _ heq
      by_contra hne
      exact (hy x z hne).asymm (by rw [heq]; exact hy z x (Ne.symm hne))
  rw [h.natDegree_eq_card_roots, ← Multiset.toFinset_card_of_nodup (nodup_roots hs)] at hd
  exact splits_of_many_roots ((natDegree_ofVec_le w).trans
    (hd.trans (Nat.succ_le_succ (hcard.trans (Multiset.toFinset_card_le _)))))

/-- On the simple locus of degree at least d-1 the all-real criterion is locally constant. -/
lemma eventually_splits_iff {v : Vec d ℝ} (hs : (ofVec v).Separable)
    (hd : d ≤ (ofVec v).natDegree + 1) :
    ∀ᶠ w in 𝓝 v, (ofVec w).Splits ↔ (ofVec v).Splits := by
  by_cases hv : (ofVec v).Splits
  · exact (splits_persists hv hs hd).mono fun _ hw ↦ iff_of_true hw hv
  let e := Complex.ofRealHom
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ ((ofVec v).map e).roots, x ∉ e.range := by
    by_contra! h
    exact hv (Splits.of_splits_map e (IsAlgClosed.splits _) h)
  rw [map_ofVec] at hx
  let g : Vec d ℝ → Vec d ℂ := fun w i ↦ w i
  have hg : Continuous g :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have hsep : (ofVec (g v)).Separable := by
    have h := hs.map (f := e)
    rwa [map_ofVec] at h
  have hU : (Set.range e)ᶜ ∈ 𝓝 x :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds hxe
  have hv0 : v ≠ 0 := mt ofVec_eq_zero.mpr hs.ne_zero
  filter_upwards [(hg.tendsto v).eventually
    (persists_of_separable hsep (mem_roots'.mp hx).2 hU), eventually_ne_nhds hv0] with w hw hw0
  refine iff_of_false (fun hs ↦ ?_) hv
  obtain ⟨y,hy,hy0⟩ := hw
  have h : y ∈ ((ofVec w).map e).roots := by
    refine (mem_roots (Polynomial.map_ne_zero (mt ofVec_eq_zero.mp hw0))).mpr ?_
    rw [map_ofVec]
    exact hy0
  rw [hs.roots_map] at h
  obtain ⟨a,-,ha⟩ := Multiset.mem_map.mp h
  exact hy ⟨a,ha⟩

/-! ## A separability test allowing limit roots at infinity -/

def secondPartial (d : ℕ) (f : ℝ[X]) := C (d : ℝ) * f - X * derivative f

/-- Resultant of the two coordinate derivatives of the homogenization,
setting the homogenizing variable to 1. We use this in place of a
discriminant test. The resultant is a polynomial function even when
the degree drops. -/
def sepTest (d : ℕ) (f : ℝ[X]) : ℝ :=
  resultant (derivative f) (secondPartial d f) (d-1) (d-1)

lemma coeff_secondPartial (d : ℕ) (f : ℝ[X]) (i : ℕ) :
    (secondPartial d f).coeff i = (d-i : ℝ) * f.coeff i := by
  rw [secondPartial, coeff_sub, coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    ring

private lemma resultant_not_zero {f g : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) (h : f.coeff n ≠ 0 ∨ g.coeff n ≠ 0) :
    resultant f g n n ≠ 0 ↔ IsCoprime f g := by
  wlog hf0 : f.coeff n ≠ 0 generalizing f g
  · rw [resultant_comm, mul_ne_zero_iff, and_iff_right (by positivity),
      this hg hf h.symm (h.resolve_left hf0), isCoprime_comm]
  have hn := natDegree_eq_of_le_of_coeff_ne_zero hf hf0
  have hfz : f ≠ 0 := by rintro rfl; simp at hf0
  have hr := resultant_add_right_deg f g f.natDegree g.natDegree (n-g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at hr
  conv_lhs => lhs; congr; skip; skip; rw [← hn]
  rw [hr, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by rwa [hn])),
    Ne, resultant_eq_zero_iff, and_iff_right (Or.inl hfz), not_not]

lemma sepTest_ne_zero_iff (hd : 0 < d) {f : ℝ[X]} (hf : f.natDegree ≤ d)
    (hg : f.coeff d ≠ 0 ∨ f.coeff (d-1) ≠ 0) :
    sepTest d f ≠ 0 ↔ f.Separable := by
  have h₁ : (derivative f).natDegree ≤ d-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have h₂ : (secondPartial d f).natDegree ≤ d-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_secondPartial]
    by_cases h : i = d
    · simp [h]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have h₃ : (derivative f).coeff (d-1) ≠ 0 ∨ (secondPartial d f).coeff (d-1) ≠ 0 := by
    rcases hg with h|h
    · left; rw [coeff_derivative, Nat.sub_add_cancel hd]; exact mul_ne_zero h (by positivity)
    · right; simpa [coeff_secondPartial, Nat.cast_sub (show 1 ≤ d from hd)] using h
  rw [sepTest, resultant_not_zero h₁ h₂ h₃, secondPartial, sub_eq_add_neg, ← neg_mul,
    Separable, isCoprime_comm (x := f), ← isCoprime_mul_unit_left_right
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (show (d : ℝ) ≠ 0 by positivity))) (derivative f) f]
  exact ⟨IsCoprime.of_add_mul_right_right, fun h ↦ h.add_mul_right_right _⟩

lemma sepTest_det (d : ℕ) :
    ∃ L : ℝ[X] →ₗ[ℝ] Matrix (Fin ((d-1)+(d-1))) (Fin ((d-1)+(d-1))) ℝ,
      ∀ f, sepTest d f = (L f).det := by
  refine ⟨⟨⟨fun f ↦ sylvester (derivative f) (secondPartial d f) _ _, ?_⟩, ?_⟩, fun _ ↦ rfl⟩
  · intro f g
    ext i j
    induction j using Fin.addCases <;>
      simp only [Matrix.add_apply, sylvester, Matrix.of_apply, Fin.addCases_left,
        Fin.addCases_right, map_add, coeff_add, coeff_secondPartial, mul_add] <;>
      split_ifs <;> simp
  · intro a f
    ext i j
    induction j using Fin.addCases <;>
      simp only [Matrix.smul_apply, sylvester, Matrix.of_apply,
        Fin.addCases_left, Fin.addCases_right] <;>
      simp [coeff_secondPartial, smul_eq_mul, mul_left_comm a]

lemma continuous_sepTest (d : ℕ) : Continuous (fun v : Vec d ℝ ↦ sepTest d (ofVec v)) := by
  obtain ⟨L,hL⟩ := sepTest_det d
  simp only [hL]
  exact (L.comp ofVec).continuous_of_finiteDimensional.matrix_det

def Regular (d : ℕ) (f : ℝ[X]) : Prop :=
  (f.coeff d ≠ 0 ∨ f.coeff (d-1) ≠ 0) ∧ sepTest d f ≠ 0

lemma Regular.separable (hd : 0 < d) {f : ℝ[X]} (h : Regular d f) (hf : f.natDegree ≤ d) :
    f.Separable := (sepTest_ne_zero_iff hd hf h.1).mp h.2

lemma Regular.lower {f : ℝ[X]} (h : Regular d f) : d ≤ f.natDegree + 1 := by
  by_contra! he
  rcases h.1 with h' | h' <;> exact h' (coeff_eq_zero_of_natDegree_lt (by omega))

lemma splits_iff_on_connected (hd : 0 < d) {U : Set (Vec d ℝ)} (hU : IsPreconnected U)
    (hreg : ∀ v ∈ U, Regular d (ofVec v))
    {v w} (hv : v ∈ U) (hw : w ∈ U) :
    (ofVec v).Splits ↔ (ofVec w).Splits := by
  classical
  let P (v : Vec d ℝ) := decide (ofVec v).Splits
  have hP : ContinuousOn P U := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := P x)).congr_of_eventuallyEq
    have h := hreg x hx
    filter_upwards [eventually_splits_iff (h.separable hd (natDegree_ofVec_le x)) h.lower]
      with y hy
    simp [P, hy]
  simpa [P] using hU.constant hP hv hw

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx

end
end
end

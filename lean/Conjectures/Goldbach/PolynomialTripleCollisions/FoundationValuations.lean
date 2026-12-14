import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.WithTopology

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Modified for version 4.36. The proofs use grouped files and standard declarations.
Scope, names, explicit constructors and proof steps have been adjusted as needed.
Original paths appear before each component. See the accompanying LICENSE.
-/

-- Source: lean/OAI/MeasureTheory/WeakLimit.lean
section
/-!
# Ultralimits of probability laws on varying spaces

A limit map assigns a point of a compact Hausdorff space to each family of samples.
Riesz extension and representation give a probability measure whose integral agrees
with the ultralimit of the expectations for every continuous observable that converges
along all families. Its support lies in the closure of the limits of allowed samples.
-/

noncomputable section

open MeasureTheory Filter Topology

namespace OAI.MeasureTheory.WeakLimit

section

variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)

include cone_pos cone_some

variable [CompactSpace Y]

private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) := {
    toAddSubmonoid := ⟨⟨{f | ∀ z, f z = f y},
      fun p q z => congrArg₂ (· + ·) (p z) (q z)⟩, fun _ => rfl⟩
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported

private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]

end

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

section

/-- Expectation, with a notion of allowed samples (e.g. membership in support). -/
structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z

/-- The varying observables converge along every family of samples. -/
def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))

/-- The desired transfer of all observable moments. -/
def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))

end

variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)

/-- Cone of functions to require to have nonnegative expectation. -/
private def cone : PointedCone ℝ C(Y, ℝ) where
  toAddSubmonoid := ⟨⟨{f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}, by
    rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m, n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_, p, t⟩ := r x hx
      obtain ⟨_, q, u⟩ := s x hx
      exact ⟨_, add_le_add p q, t.add u⟩⟩,
      ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, m, r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_, p, t⟩ := r x hx
      exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩

private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩

private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩

variable [CompactSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

omit [T2Space Y] in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Realize all observable moments with a single probability measure.
Support stays in any closed set containing the preferred limits
of all good samples. -/
theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h

end OAI.MeasureTheory.WeakLimit
end
end

-- Source: lean/OAI/NumberTheory/Transcendence/Deep/Gauss/Core.lean
section
/-!
# Gauss fields: basics

Tools for vertical estimates in sections V, N, R (paper 1).

* `OAI.NumberTheory.Transcendence.IsGauss`: a variable inside a normed field having
  the Gauss property over a smaller field.
* `OAI.NumberTheory.Transcendence.gaussAbs`: absolute value on a rational function
  field.

The input field need not carry normed-field instances (e.g. using
different places of one number field).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Polynomial

namespace Gauss

open scoped NNReal

section Fractions

variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)

include hv in
/-- The valuation associated to a nonarchimedean absolute value. -/
def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b

@[simp] theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl

theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))

variable {L : Type*} [Field L]

/-- A nonnegative-real-valued valuation as an absolute value. -/
def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ :=
  ⟨⟨fun x => w x, fun _ _ => congrArg NNReal.toReal (w.map_mul _ _)⟩,
    fun _ => NNReal.coe_nonneg _, fun _ => NNReal.coe_eq_zero.trans w.zero_iff,
    fun x y => NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self))⟩

theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)

variable (L) [Algebra A L] [IsFractionRing A L]

/-- Extend a nonarchimedean absolute value to the fraction field. -/
def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)

theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _

@[simp] theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)

end Fractions

section Polynomial

variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)

theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i

variable (hv : IsNonarchimedean v)

/-- Bundled Gauss norm (nonarchimedean). -/
def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)

theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one

end Polynomial
end Gauss

variable {k : Type*} [Field k]

section

variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)

/-- The Gauss absolute value of a rational function. -/
def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)

theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _

@[simp] theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _

@[simp] theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]

@[simp] theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a

@[simp] theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp

@[simp] theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f

end

variable {Ω : Type*} [NormedField Ω]

/-- Says evaluation at `x` realizes the unit Gauss norm over `ι`. -/
structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖

namespace Gauss

variable {ι : k →+* Ω} {x : Ω}

/-- Absolute value induced by a normed-field embedding. -/
def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ :=
  ⟨⟨fun a => ‖ι a‖, fun a b => by simp⟩, fun _ => norm_nonneg _, fun a => by simp,
    fun a b => by simpa using norm_add_le (ι a) (ι b)⟩

@[simp] theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl

variable [IsUltrametricDist Ω]

theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)

theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)

end Gauss

namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx

theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this

omit hx in
theorem transcendental [Algebra k Ω] (hx : IsGauss (algebraMap k Ω) x) :
    Transcendental k x :=
  transcendental_iff_injective.2 hx.eval_injective

theorem ne_zero : x ≠ 0 := norm_pos_iff.mp (hx.norm_eq_one.symm ▸ zero_lt_one)

/-- Rational evaluation at a Gauss variable. -/
def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective

@[simp] theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _

@[simp] theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]

@[simp] theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]

@[simp] theorem evalRat_algebraMap (a : k) :
    hx.evalRat (algebraMap k (RatFunc k) a) = ι a :=
  hx.evalRat_C a

variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']

theorem restrict (j : k' →+* k) : IsGauss (ι.comp j) x := by
  refine ⟨hx.norm_eq_one, fun f i ↦ ?_⟩
  simpa only [coeff_map, eval₂_map, RingHom.comp_apply] using hx.norm_coeff_le (f.map j) i

omit hx in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩

theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx

variable [IsUltrametricDist Ω]

theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩

theorem norm_eval (f : k[X]) (v : AbsoluteValue k ℝ) (he : ∀ a, ‖ι a‖ = v a) :
    ‖f.eval₂ ι x‖ = f.gaussNorm v 1 :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [hx.norm_eval_le_iff, Gauss.gaussNorm_le_iff, he]

theorem norm_evalRat (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (he : ∀ a, ‖ι a‖ = v a) (f : RatFunc k) : ‖hx.evalRat f‖ = gaussAbs v hv f := by
  rw [← f.num_div_denom]
  simp only [map_div₀, evalRat_polynomial, gaussAbs_polynomial, norm_div, hx.norm_eval _ v he]

omit hx in
/-- Test enough multiples of nonzero polynomials for equality in the Gauss inequality. -/
theorem of_multiples (h : ‖x‖ = 1)
    (hgood : ∀ f : k[X], f ≠ 0 → ∃ g : k[X], g ≠ 0 ∧ f ∣ g ∧
      ∀ i, ‖ι (g.coeff i)‖ ≤ ‖g.eval₂ ι x‖) :
    IsGauss ι x := by
  refine ⟨h, fun f i ↦ ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, hne, ⟨g, rfl⟩, hfg⟩ := hgood f hf
  let v := Gauss.polyAbs (Gauss.pullAbs ι) Gauss.nonarch_pullAbs
  have hv (p : k[X]) := (Gauss.gaussNorm_le_iff (Gauss.pullAbs ι) (f := p)).mp le_rfl
  apply le_trans (hv f i)
  apply le_of_mul_le_mul_right _ (v.pos (right_ne_zero_of_mul hne))
  change v f * v g ≤ _
  rw [← map_mul]
  apply le_trans ((Gauss.gaussNorm_le_iff (Gauss.pullAbs ι)).mpr hfg)
  rw [eval₂_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (Gauss.norm_eval_le h.le g (hv g)) (norm_nonneg _)

/-- A Gauss variable stays Gauss over algebraic extensions of the
field of constants. -/
theorem extend [Algebra k k'] [Algebra.IsAlgebraic k k']
    (j : k' →+* Ω) (hj : j.comp (algebraMap k k') = ι) : IsGauss j x := by
  subst ι
  apply of_multiples hx.norm_eq_one
  intro f hf
  obtain ⟨g, hg, h⟩ := exists_dvd_map_of_isAlgebraic (R := k) hf
  refine ⟨_, ?_, h, fun i ↦ ?_⟩
  · exact Polynomial.map_ne_zero hg
  · rw [coeff_map, eval₂_map]
    exact hx.norm_coeff_le g i

omit [IsUltrametricDist Ω] in
theorem pow {n : ℕ} (hn : 0 < n) : IsGauss ι (x ^ n) := by
  refine ⟨by simp [norm_pow, hx.norm_eq_one], fun f i ↦ ?_⟩
  have h := hx.norm_coeff_le (expand k n f) (i * n)
  rw [coeff_expand hn, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ hn] at h
  change ‖ι _‖ ≤ ‖(f.comp (X ^ n)).eval₂ ι x‖ at h
  rwa [eval₂_comp, eval₂_pow, eval₂_X] at h

omit hx in
theorem of_pow {n : ℕ} (hx : IsGauss ι (x ^ n)) (hn : 0 < n) : IsGauss ι x := by
  have h := hx.norm_eq_one
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h
  apply of_multiples h
  intro f hf
  have ha : IsAlgebraic k (AdjoinRoot.root f) :=
    ⟨f, hf, (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self⟩
  obtain ⟨g, hg, hĝ⟩ := ha.pow n
  refine ⟨expand k n g, (expand_ne_zero hn).2 hg, ?_, fun i ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    change (aeval (AdjoinRoot.root f)) (g.comp (X ^ n)) = 0
    rwa [aeval_comp, map_pow, aeval_X]
  · rw [coeff_expand hn]
    split
    · change ‖ι _‖ ≤ ‖(g.comp (X ^ n)).eval₂ ι x‖
      rw [eval₂_comp, eval₂_pow, eval₂_X]
      exact hx.norm_coeff_le _ _
    · simp

omit [IsUltrametricDist Ω] in
theorem inv : IsGauss ι x⁻¹ := by
  refine ⟨by simp [hx.norm_eq_one], fun f i ↦ ?_⟩
  let := invertibleOfNonzero (inv_ne_zero hx.ne_zero)
  rw [← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, norm_mul, norm_pow, norm_inv,
    hx.norm_eq_one, inv_one, one_pow, mul_one]
  simpa only [coeff_reverse, revAt_invol] using
    hx.norm_coeff_le f.reverse (revAt f.natDegree i)

end IsGauss

theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i

namespace Gauss

/-- Expanding and interleaving a finite block of polynomials. -/
theorem coeff_interleave {A : Type*} [CommSemiring A] {n : ℕ} (f : Fin n → A[X])
    (i : Fin n) (m : ℕ) :
    (∑ j, expand A n (f j) * X ^ (j : ℕ)).coeff (m * n + i) = (f i).coeff m := by
  have hn : 0 < n := i.pos
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, coeff_expand hn, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ hn]
  · intro j _ h
    rw [coeff_mul_X_pow']
    split
    case isTrue hj =>
      rw [coeff_expand hn, ite_eq_right]
      rintro ⟨q, hq⟩
      have h' : m * n + (i : ℕ) = q * n + j := by
        rw [Nat.mul_comm q, ← hq, Nat.sub_add_cancel hj]
      have := congrArg (· % n) h'
      simp [Nat.mod_eq_of_lt] at this
      exact h (Fin.ext this.symm)
    case isFalse => rfl
  · simp

end Gauss

namespace IsGauss
variable [IsUltrametricDist Ω] {ι : k →+* Ω} {x : Ω} {n : ℕ}

theorem norm_component_polynomial_le
    (hx : IsGauss ι x) (g : Fin n → k[X]) (i : Fin n) :
    ‖(g i).eval₂ ι (x ^ n)‖ ≤ ‖∑ j, (g j).eval₂ ι (x ^ n) * x ^ (j : ℕ)‖ := by
  rw [(hx.pow i.pos).norm_eval_le_iff]
  intro m
  rw [← Gauss.coeff_interleave g]
  refine le_trans (hx.norm_coeff_le _ _) (le_of_eq (congrArg norm ?_))
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval₂_mul, eval₂_pow, eval₂_X]
  congr 1
  change ((g j).comp (X ^ n)).eval₂ ι x = _
  rw [eval₂_comp, eval₂_pow, eval₂_X]

theorem norm_component_rat_le
    (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → RatFunc k) (i : Fin n) :
    ‖(hx.pow hn).evalRat (g i)‖ ≤
      ‖∑ j, (hx.pow hn).evalRat (g j) * x ^ (j : ℕ)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
  choose f hf using hb
  have hmul (j : Fin n) :
      b.1.eval₂ ι (x ^ n) * (hx.pow hn).evalRat (g j) = (f j).eval₂ ι (x ^ n) := by
    rw [← (hx.pow hn).evalRat_polynomial, ← (hx.pow hn).evalRat_polynomial,
      hf, Algebra.smul_def, map_mul]
  have hpos : 0 < ‖b.1.eval₂ ι (x ^ n)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (hx.pow hn).eval_injective).mpr
      (nonZeroDivisors.ne_zero b.property))
  apply le_of_mul_le_mul_left _ hpos
  rw [← norm_mul, ← norm_mul, hmul, Finset.mul_sum]
  simp_rw [← mul_assoc, hmul]
  exact hx.norm_component_polynomial_le f i

/-- Orthogonality of powers over the closed field generated by `x^n`. -/
theorem norm_component_le (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → Ω)
    (hg : ∀ j, g j ∈ closure (Set.range (hx.pow hn).evalRat)) (i : Fin n) :
    ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖ := by
  have h : g ∈ closure (Set.univ.pi fun _ ↦ Set.range (hx.pow hn).evalRat) := by
    rw [closure_pi_set]
    exact fun j _ ↦ hg j
  refine closure_minimal
    (t := {g : Fin n → Ω | ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖})
    ?_ (isClosed_le (continuous_apply i).norm
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).norm) h
  rintro c hc
  choose u hu using fun j ↦ hc j trivial
  show ‖c i‖ ≤ _
  simp_rw [← hu]
  exact hx.norm_component_rat_le hn u i

end IsGauss

theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX

theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X

end OAI.NumberTheory.Transcendence
end
end
end

-- Source: lean/OAI/NumberTheory/Transcendence/Geo/Spectral/Basic.lean
section
/-!
# Spectral spaces via ultrafilters

Helpers for spectral spaces and their inverse limits. In a spectral space each
ultrafilter has a unique limit in the patch (constructible) topology, characterized
by compact opens. Conversely one can show a space is spectral by exhibiting would-be
patch limits satisfying this characterization at least on a subbasis.

This elementwise presentation is also handy to show a patch-closed subset or an
inverse limit is spectral. We offer a basic API for patch-closed sets, always on the
same carrier to limit the amount of type-changing.

We work primarily over spectral spaces (can localize on the base first).
-/

section
noncomputable section

open Topology TopologicalSpace Set Filter

namespace OAI.NumberTheory.Transcendence.Spectral

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The patch-topology limit. -/
def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)

theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [constructibleTopology, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff, Ultrafilter.mem_coe]
  constructor
  · rintro h s ⟨hx, (⟨ho, hc⟩|⟨ho, hc⟩)⟩
    · exact (h ho hc).1 hx
    · simpa using Ultrafilter.compl_mem_iff_notMem.mpr ((h ho.isOpen_compl hc).not.mp (not_not.mpr hx))
  · intro h s ho hc
    refine ⟨fun hx => h s ⟨hx, .inl ⟨ho, hc⟩⟩, not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h _ ⟨hx, .inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩⟩)

theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx

theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))

theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq

theorem IsLimit.map {u : Ultrafilter X} {x : X} (h : IsLimit u x) {f : X → Y}
    (hf : IsSpectralMap f) : IsLimit (u.map f) (f x) :=
  fun _ ho hc => h (ho.preimage hf.continuous) (hf.isCompact_preimage_of_isOpen ho hc)

theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)

/-- Patch-topology limit. -/
def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u

theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)

theorem lim_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (u : Ultrafilter X) : lim (u.map f) = f (lim u) :=
  (isLimit_lim _).unique ((isLimit_lim _).map hf)

theorem irreducible_ultrafilter {S : Set X} (h : IsIrreducible S) :
    ∃ u : Ultrafilter X, S ∈ u ∧ ∀ x ∈ S, (u : Filter X) ≤ 𝓝 x := by
  have hn : (S ∩ univ).Nonempty := by simpa using h.1
  let F : Filter X :=
    { sets := {s | ∃ V, IsOpen V ∧ (S ∩ V).Nonempty ∧ S ∩ V ⊆ s}
      univ_sets := ⟨_, isOpen_univ, hn, subset_univ _⟩
      sets_of_superset := fun ⟨_, ho, hV, hsub⟩ hh => ⟨_, ho, hV, hsub.trans hh⟩
      inter_sets := fun ⟨_, ho, hV, hs⟩ ⟨_, ho', hV', hs'⟩ =>
        ⟨_, ho.inter ho', h.2 _ _ ho ho' hV hV', fun _ ⟨hx, hx₁, hx₂⟩ =>
          ⟨hs ⟨hx, hx₁⟩, hs' ⟨hx, hx₂⟩⟩⟩ }
  have : F.NeBot := ⟨fun h => by
    obtain ⟨_, _, ⟨_, hx⟩, hsub⟩ := empty_mem_iff_bot.mpr h
    exact hsub hx⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨_, isOpen_univ, hn, inter_subset_left⟩,
    fun x hx _ hs => ?_⟩
  obtain ⟨t, ht, ho, hxt⟩ := mem_nhds_iff.mp hs
  exact Ultrafilter.of_le F ⟨_, ho, ⟨_, hx, hxt⟩, inter_subset_right.trans ht⟩

theorem spectralSpace_of_prespectral [T0Space X] [PrespectralSpace X]
    (h : ∀ u : Ultrafilter X, ∃ x, IsLimit u x) : SpectralSpace X where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun u _ =>
    let ⟨x, hx⟩ := h u
    ⟨x, trivial, hx.le_nhds⟩
  inter_isCompact _ _ hU hc hV hc' :=
    isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
      let ⟨x, hx⟩ := h u
      let ⟨h₁, h₂⟩ := inter_mem_iff.mp (le_principal_iff.mp hu)
      ⟨x, ⟨(hx hU hc).mpr h₁, (hx hV hc').mpr h₂⟩, hx.le_nhds⟩
  sober hw hc := by
    obtain ⟨u, hu, hwu⟩ := irreducible_ultrafilter hw
    obtain ⟨x, hx⟩ := h u
    have hmem := isClosed_iff_ultrafilter.mp hc x u hx.le_nhds hu
    exact ⟨x, isGenericPoint_iff_specializes.mpr fun y =>
      ⟨fun hs => hs.mem_closed hc hmem, fun hy => hx.specializes (hwu _ hy)⟩⟩

theorem isLimit_of_generic {u : Ultrafilter X} {x : X}
    (h : (u : Filter X) ≤ 𝓝 x) (h' : ∀ y, (u : Filter X) ≤ 𝓝 y → x ⤳ y) :
    IsLimit u x := by
  intro s ho hc
  refine ⟨fun hx => h (ho.mem_nhds hx), fun hs => ?_⟩
  obtain ⟨y, hy, hh⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc u (le_principal_iff.mpr hs)
  exact (h' y hh).mem_open ho hy

section subbasis

variable {B : Set (Set X)}

theorem le_nhds_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff]
  exact ⟨fun h s hs hx => h s ⟨hx, hs⟩, fun h s ⟨hx, hs⟩ => h s hs hx⟩

theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s :=
  ⟨fun h s hs => h.mem_open (by rw [hB]; exact isOpen_generateFrom_of_mem hs),
   fun h => (le_nhds_iff_subbasis hB).mpr fun s hs hy =>
    (le_nhds_iff_subbasis hB).mp le_rfl s hs (h s hs hy)⟩

theorem isLimit_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {u : Ultrafilter X} {x : X} (h : ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    IsLimit u x :=
  isLimit_of_generic ((le_nhds_iff_subbasis hB).mpr fun s hs => (h s hs).mp)
    fun _ hy => (specializes_iff_subbasis hB).mpr fun s hs hym =>
      (h s hs).mpr ((le_nhds_iff_subbasis hB).mp hy s hs hym)

theorem isCompact_sInter_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {f : Set (Set X)} (hf : f ⊆ B) : IsCompact (⋂₀ f) :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    let ⟨x, hx⟩ := h u
    ⟨x, mem_sInter.mpr fun s hs => (hx s (hf hs)).mpr
      (mem_of_superset (le_principal_iff.mp hu) (sInter_subset_of_mem hs)),
      (le_nhds_iff_subbasis hB).mpr fun s hs => (hx s hs).mp⟩

theorem isCompact_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {s : Set X} (hs : s ∈ B) : IsCompact s := by
  simpa using isCompact_sInter_of_subbasis hB h (singleton_subset_iff.mpr hs)

theorem spectralSpace_of_subbasis [T0Space X]
    (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    SpectralSpace X := by
  have : PrespectralSpace X :=
    .of_isTopologicalBasis (isTopologicalBasis_of_subbasis hB) (by
      rintro _ ⟨_, ⟨-, hf⟩, rfl⟩
      exact isCompact_sInter_of_subbasis hB h hf)
  exact spectralSpace_of_prespectral fun u =>
    let ⟨x, hx⟩ := h u
    ⟨x, isLimit_of_subbasis hB hx⟩

end subbasis

theorem isSpectralMap_of_basis {f : X → Y} {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f :=
  ⟨hB.continuous_iff.mpr fun s hs => (h s hs).1, fun t ho hc => by
    obtain ⟨F, hF, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (Subtype.val : B → Set Y) (by simpa) t hc ho
    rw [preimage_iUnion₂]
    exact hF.isCompact_biUnion fun s _ => (h _ s.2).2⟩

theorem isSpectralMap_of_subbasis [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X → Y} {B : Set (Set Y)} (hB : ‹TopologicalSpace Y› = generateFrom B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f := by
  refine isSpectralMap_of_basis (isTopologicalBasis_of_subbasis hB) ?_
  rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩
  change IsOpen (f ⁻¹' ⋂₀ F) ∧ _
  rw [preimage_sInter]
  refine ⟨hf.isOpen_biInter fun s hs => (h _ (hF hs)).1, ?_⟩
  rw [← sInter_image]
  apply QuasiSeparatedSpace.isCompact_sInter (hf.image _)
  · rintro _ ⟨_, hs, rfl⟩; exact .inl (h _ (hF hs)).1
  · rintro _ ⟨_, hs, rfl⟩; exact (h _ (hF hs)).2

theorem isSpectralMap_of_comp [PrespectralSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsInducing g) (h : IsSpectralMap (g ∘ f)) : IsSpectralMap f := by
  refine isSpectralMap_of_basis (hg.isTopologicalBasis PrespectralSpace.isTopologicalBasis) ?_
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  exact ⟨ho.preimage h.continuous, h.isCompact_preimage_of_isOpen ho hc⟩

/-! ## Patch-closed sets -/

/-- Closed for the constructible topology. -/
def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s

theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)

theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩

theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds

theorem isPatchClosed_of_isOpen {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    IsPatchClosed s := isPatchClosed_iff.mpr fun _ _ hx => (hx ho hc).mpr

theorem isPatchClosed_univ : IsPatchClosed (univ : Set X) :=
  @isClosed_univ _ (constructibleTopology X)

theorem isPatchClosed_empty : IsPatchClosed (∅ : Set X) :=
  @isClosed_empty _ (constructibleTopology X)

theorem isPatchClosed_iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, IsPatchClosed (s i)) :
    IsPatchClosed (⋂ i, s i) :=
  @isClosed_iInter _ _ (constructibleTopology X) _ h

theorem IsPatchClosed.inter {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology X) hs ht

theorem IsPatchClosed.union {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology X) hs ht

theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu

theorem IsPatchClosed.isCompact [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsCompact s :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    ⟨lim u, isPatchClosed_iff_lim.mp hs u (le_principal_iff.mp hu), (isLimit_lim u).le_nhds⟩

theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim

theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf

theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs

theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)

theorem isPatchClosed_range [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {f : X → Y} (hf : IsSpectralMap f) : IsPatchClosed (range f) :=
  image_univ ▸ isPatchClosed_univ.image hf

theorem isPatchClosed_eq [PrespectralSpace Y] [T0Space Y] {f g : X → Y}
    (hf : IsSpectralMap f) (hg : IsSpectralMap g) :
    IsPatchClosed {x | f x = g x} :=
  @isClosed_eq _ _ (constructibleTopology Y) (constructibleTopology X)
    t2Space_constructibleTopology _ _ (continuous_patch hf) (continuous_patch hg)

theorem isSpectralMap_of_isInducing [SpectralSpace Y] {f : X → Y}
    (hf : IsInducing f) (hr : IsPatchClosed (range f)) : IsSpectralMap f :=
  ⟨hf.continuous, fun _ ho hc => by
    rw [hf.isCompact_iff, image_preimage_eq_inter_range]
    exact ((isPatchClosed_of_isOpen ho hc).inter hr).isCompact⟩

theorem spectralSpace_of_isEmbedding [SpectralSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hr : IsPatchClosed (range f)) : SpectralSpace X := by
  have := hf.t0Space
  refine spectralSpace_of_subbasis
    (hf.isInducing.isTopologicalBasis PrespectralSpace.isTopologicalBasis).eq_generateFrom fun u => ?_
  obtain ⟨x, hx⟩ := isPatchClosed_iff_lim.mp hr (u.map f) range_mem_map
  refine ⟨x, ?_⟩
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  change f x ∈ s ↔ s ∈ u.map f
  rw [hx]
  exact isLimit_lim _ ho hc

theorem IsPatchClosed.isSpectralMap [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsSpectralMap (Subtype.val : s → X) :=
  isSpectralMap_of_isInducing .subtypeVal (by rwa [Subtype.range_val])

theorem IsPatchClosed.spectralSpace [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    SpectralSpace s :=
  spectralSpace_of_isEmbedding .subtypeVal (by rwa [Subtype.range_val])

theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)

theorem IsPatchClosed.isClosed [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    (hh : StableUnderSpecialization s) : IsClosed s := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨_, hy, h⟩ := hs.mem_closure_iff.mp hx
  exact hh h hy

/-- Any compact set stable under generalization (e.g. a space of generalizations) is
patch-closed; this also works prespectrally. -/
theorem isPatchClosed_of_isCompact [PrespectralSpace X] {s : Set X} (hs : IsCompact s)
    (hh : StableUnderGeneralization s) : IsPatchClosed s := by
  refine isPatchClosed_iff.mpr fun x u hx hu => ?_
  obtain ⟨y, hy, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs u (le_principal_iff.mpr hu)
  exact hh (hx.specializes h) hy

theorem isPatchClosed_generalizations [PrespectralSpace X] (x : X) :
    IsPatchClosed {y | y ⤳ x} :=
  isPatchClosed_iff.mpr fun _ _ hy h => hy.specializes fun _ hs =>
    mem_of_superset h fun _ hz => mem_of_mem_nhds (hz hs)

theorem isEmbedding_of_specializes [SpectralSpace X] [PrespectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) (h : ∀ x y, f x ⤳ f y → x ⤳ y) :
    IsEmbedding f := by
  refine (isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (hf.continuous.tendsto x))
    (le_iff_ultrafilter.mpr fun u hu => ?_)).isEmbedding
  exact (isLimit_lim u).le_nhds.trans (h _ _ (((isLimit_lim u).map hf).specializes
    (map_le_iff_le_comap.mpr hu)))

theorem subbasis_of_specializes [SpectralSpace X] {B : Set (Set X)}
    (hB : ∀ s ∈ B, IsOpen s ∧ IsCompact s)
    (h : ∀ x y, (∀ s ∈ B, y ∈ s → x ∈ s) → x ⤳ y) :
    ‹TopologicalSpace X› = generateFrom B := by
  refine ext_nhds fun x => ?_
  rw [nhds_generateFrom]
  refine le_antisymm (le_iInf₂ fun s ⟨hx, hs⟩ => le_principal_iff.mpr ((hB s hs).1.mem_nhds hx))
    (le_iff_ultrafilter.mpr fun u hu => (isLimit_lim u).le_nhds.trans (h _ _ fun s hs hx => ?_))
  exact (isLimit_lim u (hB s hs).1 (hB s hs).2).mpr
    (le_principal_iff.mp ((le_iInf₂_iff.mp hu) s ⟨hx, hs⟩))

end OAI.NumberTheory.Transcendence.Spectral
end
end
end

-- Source: lean/OAI/NumberTheory/Transcendence/Deep/RZ/Basic.lean
section
/-!
# Riemann–Zariski space of a field extension

Points are all valuation subrings; the membership predicates form an open subbasis.
We also consider the subspace over an arbitrary set of elements (valuation subrings
containing them). This is spectral, e.g. directly by ultrafilters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Filter Topology TopologicalSpace Spectral

/-- Absolute Riemann–Zariski space. -/

structure RZ (K : Type*) [Field K] where
  ring : ValuationSubring K

namespace RZ

variable {K L M : Type*} [Field K] [Field L] [Field M]

theorem ext {u v : RZ K} (h : u.ring = v.ring) : u = v := by
  cases u; cases v; cases h; rfl

def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩

/-- The set `|x| ≤ 1`. -/
def basic (x : K) : Set (RZ K) := {v | x ∈ v.1}

instance : TopologicalSpace (RZ K) := generateFrom (range basic)

@[simp] theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.1 := Iff.rfl

theorem isOpen_basic (x : K) : IsOpen (basic x) :=
  isOpen_generateFrom_of_mem (mem_range_self _)

/-- Relative Riemann–Zariski space: valuation rings containing `S`. -/
def over (S : Set K) : Set (RZ K) := {v | S ⊆ v.1}

theorem mem_over {S : Set K} {v : RZ K} : v ∈ over S ↔ S ⊆ v.1 := Iff.rfl

theorem subbasis :
    (instTopologicalSpace : TopologicalSpace (RZ K)) = generateFrom (range basic) := rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  rw [subbasis, continuous_generateFrom_iff, forall_mem_range]

theorem specializes_iff {v w : RZ K} : v ⤳ w ↔ w.1 ≤ v.1 := by
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩

instance : T0Space (RZ K) := (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))

theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.1.mem_or_inv_mem x

private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { toSubsemiring := Subsemiring.mk' {x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}
        ⟨⟨{x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}, by
          simp only [Set.mem_ofPred]
          exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.mul_mem x y h.1 h.2⟩,
          show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.1 from .of_forall fun v => v.1.one_mem⟩ rfl
        ⟨⟨{x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}, by
          simp only [Set.mem_ofPred]
          exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.add_mem x y h.1 h.2⟩,
          show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.1 from .of_forall fun v => v.1.zero_mem⟩ rfl
      neg_mem' := by
        intro x hx
        change ∀ᶠ (v : RZ K) in u, x ∈ v.1 at hx
        exact hx.mono fun v h => v.1.neg_mem x h
      mem_or_inv_mem' := fun x => show basic x ∈ u ∨ basic x⁻¹ ∈ u from Ultrafilter.union_mem_iff.mp <| by
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl

instance : SpectralSpace (RZ K) := spectralSpace_of_subbasis subbasis ufp

theorem isCompact_basic (x : K) : IsCompact (basic x) :=
  isCompact_of_subbasis subbasis ufp (mem_range_self x)

theorem isPatchClosed_basic (x : K) : IsPatchClosed (basic x) :=
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)

theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩

/-! ## The relative space -/

theorem over_eq (S : Set K) : over S = ⋂ x ∈ S, basic x :=
  Set.ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl

theorem isPatchClosed_over (S : Set K) : IsPatchClosed (over S) := by
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x

instance (S : Set K) : SpectralSpace (over S) := (isPatchClosed_over S).spectralSpace

theorem isCompact_over (S : Set K) : IsCompact (over S) :=
  (isPatchClosed_over S).isCompact

theorem isOpen_over {S : Set K} (hS : S.Finite) : IsOpen (over S) := by
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x

@[simp] theorem over_empty : over (∅ : Set K) = univ :=
  Set.ext fun _ => iff_of_true (empty_subset _) trivial

@[simp] theorem over_singleton (x : K) : over {x} = basic x :=
  Set.ext fun _ => singleton_subset_iff

theorem over_union (S T : Set K) : over (S ∪ T) = over S ∩ over T :=
  Set.ext fun _ => union_subset_iff

theorem over_insert (x : K) (S : Set K) : over (insert x S) = basic x ∩ over S :=
  Set.ext fun _ => insert_subset_iff

theorem over_anti : Antitone (over (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv

theorem over_stableUnderGeneralization (S : Set K) : StableUnderGeneralization (over S) :=
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)

theorem basis : IsTopologicalBasis (over '' {S : Set K | S.Finite}) := by
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩

theorem hasBasis_nhds (v : RZ K) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ over S) over := by
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩

theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.1 ∈ over S) (fun S => Subtype.val ⁻¹' over S) := by
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _

def generic : RZ K := ⟨⊤⟩

theorem generic_spec (v : RZ K) : generic ⤳ v :=
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)

instance : IrreducibleSpace (RZ K) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible

def genericOver (S : Set K) : over S := ⟨generic, fun _ _ => trivial⟩

theorem genericOver_spec {S : Set K} (v : over S) : genericOver S ⤳ v :=
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.1)

instance (S : Set K) : IrreducibleSpace (over S) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible

/-! ## Functoriality -/

/-- Restriction of valuations. -/
def restrict (f : K →+* L) : C(RZ L, RZ K) where
  toFun v := ⟨v.1.comap f⟩
  continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x))

@[simp] theorem restrict_ring (f : K →+* L) (v : RZ L) :
    (restrict f v).1 = v.1.comap f := rfl

@[simp] theorem restrict_id : restrict (RingHom.id K) = ContinuousMap.id (RZ K) := rfl

@[simp] theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    restrict (g.comp f) = (restrict f).comp (restrict g) := rfl

@[simp] theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    restrict f ⁻¹' basic x = basic (f x) := rfl

@[simp] theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    restrict f ⁻¹' over S = over (f '' S) :=
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl

theorem isSpectralMap_restrict (f : K →+* L) : IsSpectralMap (restrict f) :=
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩

def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    C(over T, over S) where
  toFun v := ⟨restrict f v.1, fun _ hx => v.2 (h hx)⟩
  continuous_toFun := ((restrict f).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : over T) : (map f h v).1 = restrict f v.1 := rfl

theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    IsSpectralMap (map f h) :=
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)

section

open ValuationSubring

variable {A : ValuationSubring K} {B : ValuationSubring L}

theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

/-- A ring map between valuation subrings over a field embedding is local iff the source
is precisely the restriction of the target. -/
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 1 4
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx

def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)

@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl

instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl

theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end

theorem restrict_surjective (f : K →+* L) : Function.Surjective (restrict f) := fun v =>
  let ⟨W, h⟩ := exists_extension f v.1
  ⟨⟨W⟩, equiv.injective h⟩

theorem map_surjective (f : K →+* L) (S : Set K) :
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.1
  have : w ∈ over (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.2
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩

/-! ## Everywhere regular functions -/

/-- The elements of `K` belonging to all valuations in `U`. -/
def regular (U : Set (RZ K)) : Subring K where
  toSubsemiring := Subsemiring.mk' {x | ∀ v ∈ U, x ∈ v.1}
    ⟨⟨{x | ∀ v ∈ U, x ∈ v.1}, fun ha hb v hv =>
      v.1.mul_mem _ _ (ha v hv) (hb v hv)⟩, fun v _ => v.1.one_mem⟩ rfl
    ⟨⟨{x | ∀ v ∈ U, x ∈ v.1}, fun ha hb v hv =>
      v.1.add_mem _ _ (ha v hv) (hb v hv)⟩, fun v _ => v.1.zero_mem⟩ rfl
  neg_mem' ha v hv := v.1.neg_mem _ (ha v hv)

theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.1 := Iff.rfl

theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)

theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ over S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩

theorem subset_regular_over (S : Set K) : S ⊆ regular (over S) :=
  over_regular.mp subset_rfl

theorem over_regular_over (S : Set K) : over (regular (over S) : Set K) = over S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)

@[simp] theorem over_closure (S : Set K) :
    over (Subring.closure S : Set K) = over S :=
  Set.ext fun v => Subring.closure_le (t := v.1.toSubring)

theorem regular_over_eq (S : Set K) :
    regular (over S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.1⟩ v.2, fun h v hv => h ⟨v.1, hv⟩⟩

theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (over S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _

theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (over (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]

@[simp] theorem regular_over_valuation (V : ValuationSubring K) :
    regular (over (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))

theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    regular (restrict f '' U) = (regular U).comap f := by
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl

theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    regular (over S) = (regular (over (f '' S))).comap f := by
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]

end RZ
end OAI.NumberTheory.Transcendence
end
end
end

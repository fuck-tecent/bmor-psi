import Conjectures.Tfc.Tf000.LocalIntegrability
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# An original-L2 bounded integrable representative for reflection classification

Claim TfcTf000-F029. Source: Burchard--Schmuckenschlaeger, Comparison theorems
for exit times, Lemma 2.8, author preprint revised 27 December 2000, pp. 17--18.
The proof's monotone bounded-integrable replacement is instantiated here by
G(u) = u^2 / (1 + u^2), using the original L2 hypothesis. The original density
need not belong to L1, and no first moment or origin bound is assumed.

This author candidate is not machine evidence. Root owns promotion and checks.
It proves only the replacement and its exact order/a.e. connections; it does
not assume or assert the geometric characterization theorem.
-/

noncomputable section


open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.PolarizationTransform

def boundedScalar (s : ℝ) : ℝ := s ^ 2 / (1 + s ^ 2)

def boundedProfile {N : ℕ} (u : Profile N) : Profile N :=
  fun x => boundedScalar (u x)

private theorem denominator_pos (s : ℝ) : 0 < 1 + s ^ 2 := by positivity

theorem boundedScalar_nonneg (s : ℝ) : 0 ≤ boundedScalar s :=
  div_nonneg (sq_nonneg s) (denominator_pos s).le

theorem boundedScalar_lt_one (s : ℝ) : boundedScalar s < 1 := by
  unfold boundedScalar
  apply (div_lt_iff₀ (denominator_pos s)).2
  linarith

theorem boundedScalar_le_sq (s : ℝ) : boundedScalar s ≤ s ^ 2 := by
  unfold boundedScalar
  apply (div_le_iff₀ (denominator_pos s)).2
  have h : 0 ≤ (s ^ 2) * (s ^ 2) := mul_nonneg (sq_nonneg s) (sq_nonneg s)
  nlinarith only [h]

theorem boundedScalar_eq_zero_iff (s : ℝ) : boundedScalar s = 0 ↔ s = 0 := by
  unfold boundedScalar
  simp only [div_eq_zero_iff, (denominator_pos s).ne', or_false, sq_eq_zero_iff]

theorem boundedScalar_le_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boundedScalar a ≤ boundedScalar b ↔ a ≤ b := by
  unfold boundedScalar
  rw [div_le_div_iff₀ (denominator_pos a) (denominator_pos b)]
  constructor
  · intro h
    apply (sq_le_sq₀ ha hb).1
    nlinarith only [h]
  · intro h
    have hsq := (sq_le_sq₀ ha hb).2 h
    nlinarith only [hsq]

theorem boundedScalar_lt_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boundedScalar a < boundedScalar b ↔ a < b := by
  unfold boundedScalar
  rw [div_lt_div_iff₀ (denominator_pos a) (denominator_pos b)]
  constructor
  · intro h
    apply (sq_lt_sq₀ ha hb).1
    nlinarith only [h]
  · intro h
    have hsq := (sq_lt_sq₀ ha hb).2 h
    nlinarith only [hsq]

theorem boundedScalar_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boundedScalar a = boundedScalar b ↔ a = b := by
  constructor
  · intro h
    exact le_antisymm ((boundedScalar_le_iff ha hb).1 h.le)
      ((boundedScalar_le_iff hb ha).1 h.ge)
  · rintro rfl
    rfl

theorem boundedScalar_continuous : Continuous boundedScalar := by
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
    (fun s => (denominator_pos s).ne')

theorem boundedScalar_le_iff_abs_rpow_le {a b p : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : 0 < p) :
    boundedScalar a ≤ boundedScalar b ↔ |a| ^ p ≤ |b| ^ p := by
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  exact (boundedScalar_le_iff ha hb).trans (Real.rpow_le_rpow_iff ha hb hp).symm

theorem boundedScalar_eq_iff_abs_rpow_eq {a b p : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : 0 < p) :
    boundedScalar a = boundedScalar b ↔ |a| ^ p = |b| ^ p := by
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  exact (boundedScalar_eq_iff ha hb).trans (Real.rpow_left_inj ha hb hp.ne').symm

theorem boundedProfile_bounds {N : ℕ} (u : Profile N) (x : Space N) :
    0 ≤ boundedProfile u x ∧ boundedProfile u x < 1 :=
  ⟨boundedScalar_nonneg _, boundedScalar_lt_one _⟩

theorem boundedProfile_nonnegative {N : ℕ} (u : Profile N) :
    NonnegativeAE (boundedProfile u) :=
  Filter.Eventually.of_forall (fun x => boundedScalar_nonneg (u x))

theorem boundedProfile_integrable {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) :
    Integrable (boundedProfile u) (lebesgue params.N) := by
  have hmeas : AEStronglyMeasurable (boundedProfile u) (lebesgue params.N) :=
    boundedScalar_continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable
  apply hu.massL2_integrable.mono' hmeas
  exact Filter.Eventually.of_forall (fun x => by
    change ‖boundedScalar (u x)‖ ≤ |u x| ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (boundedScalar_nonneg (u x)), sq_abs]
    exact boundedScalar_le_sq (u x))

theorem boundedProfile_ae_zero_iff {N : ℕ} {u : Profile N} :
    boundedProfile u =ᵐ[lebesgue N] 0 ↔ u =ᵐ[lebesgue N] 0 := by
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact (boundedScalar_eq_zero_iff (u x)).1 hx
  · intro h
    filter_upwards [h] with x hx
    exact (boundedScalar_eq_zero_iff (u x)).2 hx

theorem boundedProfile_nonzero_iff {N : ℕ} {u : Profile N} :
    NonzeroAE (boundedProfile u) ↔ NonzeroAE u :=
  not_congr boundedProfile_ae_zero_iff

theorem boundedProfile_integral_pos {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hne : NonzeroAE u) :
    0 < ∫ x, boundedProfile u x ∂lebesgue params.N := by
  have hnonneg : (0 : Profile params.N) ≤ᵐ[lebesgue params.N] boundedProfile u :=
    boundedProfile_nonnegative u
  have hne' : ¬ boundedProfile u =ᵐ[lebesgue params.N] 0 :=
    boundedProfile_nonzero_iff.mpr hne
  have hzero : (∫ x, boundedProfile u x ∂lebesgue params.N) ≠ 0 := by
    intro hz
    exact hne' ((integral_eq_zero_iff_of_nonneg_ae hnonneg
      (boundedProfile_integrable hu)).1 hz)
  exact lt_of_le_of_ne (integral_nonneg (fun x => boundedScalar_nonneg (u x))) hzero.symm

theorem boundedProfile_positive_superlevel_finite {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) {t : ℝ} (ht : 0 < t) :
    lebesgue params.N {x | t < boundedProfile u x} < ∞ :=
  (boundedProfile_integrable hu).measure_gt_lt_top ht

/-- Thresholds are transported exactly at every nonnegative original value;
only positive-level sets enter, so no zero-atom pushforward equality is used. -/
theorem boundedProfile_superlevel_measure_eq {N : ℕ} {u : Profile N}
    (hu : NonnegativeAE u) {t : ℝ} (ht : 0 ≤ t) :
    lebesgue N {x | boundedScalar t < boundedProfile u x} =
      lebesgue N {x | t < u x} := by
  apply measure_congr
  filter_upwards [hu] with x hx
  exact boundedScalar_lt_iff ht hx

theorem boundedProfile_ae_eq_iff {N : ℕ} {u v : Profile N}
    (hu : NonnegativeAE u) (hv : NonnegativeAE v) :
    boundedProfile u =ᵐ[lebesgue N] boundedProfile v ↔ u =ᵐ[lebesgue N] v := by
  constructor
  · intro h
    filter_upwards [h, hu, hv] with x hx hux hvx
    exact (boundedScalar_eq_iff hux hvx).1 hx
  · intro h
    filter_upwards [h] with x hx
    exact congrArg boundedScalar hx

theorem boundedProfile_ae_le_iff_absPow_ae_le {N : ℕ} {u v : Profile N}
    {p : ℝ} (hp : 0 < p) (hu : NonnegativeAE u) (hv : NonnegativeAE v) :
    boundedProfile u ≤ᵐ[lebesgue N] boundedProfile v ↔
      absPow p u ≤ᵐ[lebesgue N] absPow p v := by
  constructor
  · intro h
    filter_upwards [h, hu, hv] with x hx hux hvx
    exact (boundedScalar_le_iff_abs_rpow_le hux hvx hp).1 hx
  · intro h
    filter_upwards [h, hu, hv] with x hx hux hvx
    exact (boundedScalar_le_iff_abs_rpow_le hux hvx hp).2 hx

def OneSidedOrder {N : ℕ} (sigma : Space N → Space N) (side : Set (Space N))
    (u : Profile N) : Prop :=
  (∀ᵐ x ∂lebesgue N, x ∈ side → u (sigma x) ≤ u x) ∨
    (∀ᵐ x ∂lebesgue N, x ∈ side → u x ≤ u (sigma x))

/-- The actual density orientation branches and the bounded L1 branches are
equivalent for any proved measure-preserving reflection. This generic bridge
does not postulate that such branches hold for an original ground state. -/
theorem oneSidedOrder_boundedProfile_iff_absPow {N : ℕ} {u : Profile N}
    {p : ℝ} (hp : 0 < p) (hu : NonnegativeAE u)
    (sigma : Space N → Space N) (side : Set (Space N))
    (hsigma : MeasurePreserving sigma (lebesgue N) (lebesgue N)) :
    OneSidedOrder sigma side (boundedProfile u) ↔
      OneSidedOrder sigma side (absPow p u) := by
  have hcomp : ∀ᵐ x ∂lebesgue N, 0 ≤ u (sigma x) :=
    hsigma.quasiMeasurePreserving.ae hu
  have hleft : (∀ᵐ x ∂lebesgue N,
      x ∈ side → boundedProfile u (sigma x) ≤ boundedProfile u x) ↔
      (∀ᵐ x ∂lebesgue N, x ∈ side → absPow p u (sigma x) ≤ absPow p u x) := by
    constructor
    · intro h
      filter_upwards [h, hu, hcomp] with x hx hux hsx
      intro hside
      exact (boundedScalar_le_iff_abs_rpow_le hsx hux hp).1 (hx hside)
    · intro h
      filter_upwards [h, hu, hcomp] with x hx hux hsx
      intro hside
      exact (boundedScalar_le_iff_abs_rpow_le hsx hux hp).2 (hx hside)
  have hright : (∀ᵐ x ∂lebesgue N,
      x ∈ side → boundedProfile u x ≤ boundedProfile u (sigma x)) ↔
      (∀ᵐ x ∂lebesgue N, x ∈ side → absPow p u x ≤ absPow p u (sigma x)) := by
    constructor
    · intro h
      filter_upwards [h, hu, hcomp] with x hx hux hsx
      intro hside
      exact (boundedScalar_le_iff_abs_rpow_le hux hsx hp).1 (hx hside)
    · intro h
      filter_upwards [h, hu, hcomp] with x hx hux hsx
      intro hside
      exact (boundedScalar_le_iff_abs_rpow_le hux hsx hp).2 (hx hside)
  exact or_congr hleft hright

/-- All classification-transform premises follow from the original ground
predicate. Reflection order remains a conclusion to be proved elsewhere. -/
theorem original_ground_transform {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    Integrable (boundedProfile u) (lebesgue params.N) ∧
      NonnegativeAE (boundedProfile u) ∧ NonzeroAE (boundedProfile u) ∧
      (∀ x, 0 ≤ boundedProfile u x ∧ boundedProfile u x < 1) ∧
      (0 < ∫ x, boundedProfile u x ∂lebesgue params.N) ∧
      (∀ t : ℝ, 0 < t → lebesgue params.N {x | t < boundedProfile u x} < ∞) :=
  ⟨boundedProfile_integrable hu.isSolution.1, boundedProfile_nonnegative u,
    boundedProfile_nonzero_iff.mpr hu.isSolution.2.2.1,
    boundedProfile_bounds u,
    boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1,
    fun _ ht => boundedProfile_positive_superlevel_finite hu.isSolution.1 ht⟩

end TfcTf000.PolarizationTransform

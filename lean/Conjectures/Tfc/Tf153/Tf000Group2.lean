import Conjectures.Tfc.Tf153.Tf000Group1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf000 by kamyururi (0190f8f44), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf000.HalfspacePolarization
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual Euclidean reflection and original-domain halfspace polarization

Claim TfcTf000-F029. Burchard's 2009 rearrangement notes, Theorem 2.10 proof
pp. 19--20, and Burchard--Hajaiej, Lemma 6.3, specialize to two equal
functions. This file constructs the actual Euclidean reflection and the
max/min polarization, and proves exact original-domain cost preservation.
No rearrangement, equality classification, or ground-state radiality is
assumed. Root owns promotion and the actual guarded formal check.
-/

noncomputable section


open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace TfcTf000.HalfspacePolarization

def linearReflection {N : ℕ} (n : Space N) : Space N ≃ₗᵢ[ℝ] Space N :=
  (ℝ ∙ n)ᗮ.reflection

def reflection {N : ℕ} (n : Space N) (t : ℝ) (x : Space N) : Space N :=
  linearReflection n (x - t • n) + t • n

def side {N : ℕ} (n : Space N) (t : ℝ) : Set (Space N) :=
  {x | t < ⟪n, x⟫_ℝ}

def polarize {N : ℕ} (n : Space N) (t : ℝ) (u : Profile N) : Profile N :=
  fun x => if x ∈ side n t then max (u x) (u (reflection n t x))
    else min (u x) (u (reflection n t x))

theorem reflection_involutive {N : ℕ} (n : Space N) (t : ℝ) :
    Function.Involutive (reflection n t) := by
  intro x
  simp [reflection, linearReflection]

theorem reflection_continuous {N : ℕ} (n : Space N) (t : ℝ) :
    Continuous (reflection n t) :=
  ((linearReflection n).continuous.comp (continuous_id.sub continuous_const)).add
    continuous_const

theorem reflection_measurableEmbedding {N : ℕ} (n : Space N) (t : ℝ) :
    MeasurableEmbedding (reflection n t) := by
  change MeasurableEmbedding (fun x : Space N => linearReflection n (x - t • n) + t • n)
  simpa only [reflection, Function.comp_def, sub_eq_add_neg,
    MeasurableEquiv.coe_addRight, LinearIsometryEquiv.coe_toMeasurableEquiv] using
    (MeasurableEquiv.addRight (t • n)).measurableEmbedding.comp
      ((linearReflection n).toMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEquiv.addRight (-(t • n))).measurableEmbedding)

theorem reflection_measurePreserving {N : ℕ} (n : Space N) (t : ℝ) :
    MeasurePreserving (reflection n t) (lebesgue N) (lebesgue N) := by
  have hlin : MeasurePreserving (linearReflection n) (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact (linearReflection n).measurePreserving
  have hminus : MeasurePreserving (fun x : Space N => x - t • n)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_sub_right volume (t • n)
  have hplus : MeasurePreserving (fun x : Space N => x + t • n)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume (t • n)
  exact hplus.comp (hlin.comp hminus)

theorem linearReflection_apply {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (x : Space N) : linearReflection n x = x - (2 * ⟪n, x⟫_ℝ) • n := by
  rw [linearReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, hn]
  simp only [RCLike.ofReal_one, one_pow, div_one, neg_sub]
  rw [two_smul ℕ, ← add_smul, ← two_mul]

theorem reflection_apply {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) :
    reflection n t x = x - (2 * (⟪n, x⟫_ℝ - t)) • n := by
  rw [reflection, linearReflection_apply hn]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one]
  abel

theorem reflection_height {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) : ⟪n, reflection n t x⟫_ℝ = 2 * t - ⟪n, x⟫_ℝ := by
  rw [reflection_apply hn]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one]
  ring

theorem reflection_eq_self_of_height {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : ⟪n, x⟫_ℝ = t) : reflection n t x = x := by
  simp [reflection_apply hn, hx]

theorem side_measurable {N : ℕ} (n : Space N) (t : ℝ) : MeasurableSet (side n t) :=
  measurableSet_lt measurable_const
    ((continuous_const.inner continuous_id).measurable)

theorem reflection_sub_norm {N : ℕ} (n : Space N) (t : ℝ) (x y : Space N) :
    ‖reflection n t x - reflection n t y‖ = ‖x - y‖ := by
  have h : reflection n t x - reflection n t y = linearReflection n (x - y) := by
    simp only [reflection, map_sub]
    abel
  rw [h, (linearReflection n).norm_map]

theorem cross_distance_sq_gap {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x y : Space N) :
    ‖x - reflection n t y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    reflection_apply hn]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, hn, mul_one, sq_abs, one_pow]
  rw [real_inner_comm x n, real_inner_comm y n]
  ring

theorem same_side_distance_lt_cross {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : x ∈ side n t) (hy : y ∈ side n t) :
    ‖x - y‖ < ‖x - reflection n t y‖ := by
  have hpos : 0 < 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) := by
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (sub_pos.mpr hy)
  have hgap := cross_distance_sq_gap hn t x y
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith

theorem polarize_eq_one_of_pair {N : ℕ} (n : Space N) (t : ℝ)
    (u : Profile N) (x : Space N) :
    polarize n t u x = u x ∨ polarize n t u x = u (reflection n t x) := by
  unfold polarize
  split_ifs
  · rcases le_total (u x) (u (reflection n t x)) with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  · rcases le_total (u x) (u (reflection n t x)) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)

theorem polarize_norm_le_pair {N : ℕ} (n : Space N) (t : ℝ)
    (u : Profile N) (x : Space N) :
    ‖polarize n t u x‖ ≤ ‖u x‖ + ‖u (reflection n t x)‖ := by
  rcases polarize_eq_one_of_pair n t u x with h | h
  · rw [h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Pair sums hold for arbitrary scalar transforms, including their zero
values. This proves cost preservation without an infinite-space zero-atom
equimeasurability-to-IdentDistrib assumption. -/
theorem polarize_pair_sum {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (u : Profile N) (F : ℝ → ℝ) (x : Space N) :
    F (polarize n t u x) + F (polarize n t u (reflection n t x)) =
      F (u x) + F (u (reflection n t x)) := by
  by_cases hheight : ⟪n, x⟫_ℝ = t
  · have hfix := reflection_eq_self_of_height hn hheight
    simp [polarize, hfix]
  · have hflip : reflection n t x ∈ side n t ↔ x ∉ side n t := by
      change t < ⟪n, reflection n t x⟫_ℝ ↔ ¬ t < ⟪n, x⟫_ℝ
      rw [reflection_height hn, not_lt]
      constructor
      · intro h
        linarith
      · intro h
        have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne h hheight
        linarith
    have hinvol := reflection_involutive n t x
    by_cases hside : x ∈ side n t
    · have hother : reflection n t x ∉ side n t := by
        intro hother
        exact hflip.mp hother hside
      simp only [polarize, hside, hother, if_true, if_false, hinvol]
      rcases le_total (u x) (u (reflection n t x)) with h | h
      · rw [max_eq_right h, min_eq_right h]
        exact add_comm _ _
      · rw [max_eq_left h, min_eq_left h]
    · have hother : reflection n t x ∈ side n t := hflip.mpr hside
      simp only [polarize, hside, hother, if_true, if_false, hinvol]
      rcases le_total (u x) (u (reflection n t x)) with h | h
      · rw [min_eq_left h, max_eq_left h]
      · rw [min_eq_right h, max_eq_right h]
        exact add_comm _ _

theorem polarize_aestronglyMeasurable {N : ℕ} (n : Space N) (t : ℝ)
    {u : Profile N} (hu : AEStronglyMeasurable u (lebesgue N)) :
    AEStronglyMeasurable (polarize n t u) (lebesgue N) := by
  have hcomp : AEStronglyMeasurable (u ∘ reflection n t) (lebesgue N) :=
    hu.comp_quasiMeasurePreserving (reflection_measurePreserving n t).quasiMeasurePreserving
  have hmax := hu.sup hcomp
  have hmin := hu.inf hcomp
  exact AEStronglyMeasurable.piecewise (side_measurable n t).nullMeasurableSet
    hmax.restrict hmin.restrict

theorem polarize_memLp {N : ℕ} (n : Space N) (t : ℝ) {u : Profile N}
    {p : ℝ≥0∞} (hu : MemLp u p (lebesgue N)) :
    MemLp (polarize n t u) p (lebesgue N) := by
  have href := hu.comp_measurePreserving (reflection_measurePreserving n t)
  have hbound : MemLp (fun x : Space N => ‖u x‖ + ‖u (reflection n t x)‖) p (lebesgue N) :=
    hu.norm.add href.norm
  exact hbound.mono' (polarize_aestronglyMeasurable n t hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall (polarize_norm_le_pair n t u))

theorem polarize_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (n : Space params.N) (t : ℝ) :
    AdmissibleFunction params (polarize n t u) :=
  ⟨polarize_memLp n t hu.1, polarize_memLp n t hu.2⟩

theorem polarize_nonnegative {N : ℕ} {u : Profile N} (hu : NonnegativeAE u)
    (n : Space N) (t : ℝ) : NonnegativeAE (polarize n t u) := by
  have hcomp := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hu
  filter_upwards [hu, hcomp] with x hx hsx
  rcases polarize_eq_one_of_pair n t u x with h | h
  · rwa [h]
  · rwa [h]

theorem integral_polarize_eq {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (u : Profile N) (F : ℝ → ℝ)
    (hu : Integrable (fun x => F (u x)) (lebesgue N))
    (hv : Integrable (fun x => F (polarize n t u x)) (lebesgue N)) :
    (∫ x, F (polarize n t u x) ∂lebesgue N) =
      ∫ x, F (u x) ∂lebesgue N := by
  have hmp := reflection_measurePreserving n t
  have hme := reflection_measurableEmbedding n t
  have hue : Integrable (fun x => F (u (reflection n t x))) (lebesgue N) :=
    hmp.integrable_comp_of_integrable (g := fun x : Space N => F (u x)) hu
  have hve : Integrable (fun x => F (polarize n t u (reflection n t x))) (lebesgue N) :=
    hmp.integrable_comp_of_integrable (g := fun x : Space N => F (polarize n t u x)) hv
  have heq : (∫ x, F (polarize n t u x) +
      F (polarize n t u (reflection n t x)) ∂lebesgue N) =
      ∫ x, F (u x) + F (u (reflection n t x)) ∂lebesgue N :=
    integral_congr_ae (Filter.Eventually.of_forall (polarize_pair_sum hn t u F))
  rw [integral_add hv hve, integral_add hu hue,
    hmp.integral_comp hme (fun x => F (polarize n t u x)),
    hmp.integral_comp hme (fun x => F (u x))] at heq
  linarith

theorem massL2_polarize {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    massL2 (polarize n t u) = massL2 u :=
  integral_polarize_eq hn t u (fun s => |s| ^ 2) hu.massL2_integrable
    (polarize_admissible hu n t).massL2_integrable

theorem localLq_polarize {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    localLq params.q (polarize n t u) = localLq params.q u :=
  integral_polarize_eq hn t u (fun s => |s| ^ params.q) (hu.localLq_integrable hq)
    ((polarize_admissible hu n t).localLq_integrable hq)

theorem localEnergy_polarize {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hq : 0 < params.q)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    localEnergy params (polarize n t u) = localEnergy params u := by
  unfold localEnergy
  rw [massL2_polarize hu hn t, localLq_polarize hu hq hn t]

theorem polarize_nonzero {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hne : NonzeroAE u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) : NonzeroAE (polarize n t u) := by
  intro hz
  have hm := (polarize_admissible hu n t).massL2_eq_zero_iff.mpr hz
  rw [massL2_polarize hu hn t] at hm
  exact hne (hu.massL2_eq_zero_iff.mp hm)

/-- This is an actual original-ground consumer. The opposite interaction
inequality and its strict equality cases remain to be proved in the next
file; neither is supplied as an extra hypothesis here. -/
theorem original_ground_interaction_le {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    interaction params (polarize n t u) ≤ interaction params u :=
  hu.interaction_le_of_localEnergy_eq (polarize_admissible hu.isSolution.1 n t)
    (polarize_nonzero hu.isSolution.1 hu.isSolution.2.2.1 hn t)
    (localEnergy_polarize hu.isSolution.1 hu.isAdmissible.q_pos hn t)

end TfcTf000.HalfspacePolarization
end
end

-- Conjectures.Tfc.Tf000.PolarizationAlgebra
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The exact two-point self-interaction algebra and a.e. orientation criterion

Claim TfcTf000-F029. Burchard--Hajaiej Lemma 6.3, specialized to two equal
functions, and Burchard's Theorem 2.10 proof. The literal quartet coefficients
are kSame and kCross. The strict gain has coefficient kSame - kCross;
the reversed graph labels on the pinned paper's p. 15 are not imported.

No integral equality, reflection orientation, or radiality is assumed for a
ground state here. The scalar equality criterion is proved, and a separately
proved product-a.e. sign criterion prepares its genuine integral consumer.
Root owns promotion and machine checking.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TfcTf000.PolarizationAlgebra

def quartet (kSame kCross a b c d : ℝ) : ℝ :=
  kSame * (a * c + b * d) + kCross * (a * d + b * c)

def sortedQuartet (kSame kCross a b c d : ℝ) : ℝ :=
  quartet kSame kCross (max a b) (min a b) (max c d) (min c d)

theorem sortedQuartet_gain (kSame kCross a b c d : ℝ) :
    sortedQuartet kSame kCross a b c d - quartet kSame kCross a b c d =
      ((kSame - kCross) / 2) *
        (|a - b| * |c - d| - (a - b) * (c - d)) := by
  unfold sortedQuartet quartet
  rcases le_total a b with hab | hba
  · rcases le_total c d with hcd | hdc
    · rw [max_eq_right hab, min_eq_left hab, max_eq_right hcd, min_eq_left hcd,
        abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_right hab, min_eq_left hab, max_eq_left hdc, min_eq_right hdc,
        abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hdc)]
      ring
  · rcases le_total c d with hcd | hdc
    · rw [max_eq_left hba, min_eq_right hba, max_eq_right hcd, min_eq_left hcd,
        abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hcd)]
      ring
    · rw [max_eq_left hba, min_eq_right hba, max_eq_left hdc, min_eq_right hdc,
        abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hdc)]
      ring

theorem sortedQuartet_ge {kSame kCross a b c d : ℝ} (hk : kCross ≤ kSame) :
    quartet kSame kCross a b c d ≤ sortedQuartet kSame kCross a b c d := by
  apply sub_nonneg.mp
  rw [sortedQuartet_gain]
  have hab : (a - b) * (c - d) ≤ |a - b| * |c - d| := by
    rw [← abs_mul]
    exact le_abs_self _
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hk) (by norm_num))
    (sub_nonneg.mpr hab)

theorem sortedQuartet_gt_of_opposite {kSame kCross a b c d : ℝ}
    (hk : kCross < kSame) (hopp : (a - b) * (c - d) < 0) :
    quartet kSame kCross a b c d < sortedQuartet kSame kCross a b c d := by
  apply sub_pos.mp
  rw [sortedQuartet_gain]
  apply mul_pos (div_pos (sub_pos.mpr hk) (by norm_num))
  have hnonneg : 0 ≤ |a - b| * |c - d| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

theorem sortedQuartet_eq_iff_orientation {kSame kCross a b c d : ℝ}
    (hk : kCross < kSame) :
    sortedQuartet kSame kCross a b c d = quartet kSame kCross a b c d ↔
      0 ≤ (a - b) * (c - d) := by
  rw [← sub_eq_zero, sortedQuartet_gain]
  have hc : (kSame - kCross) / 2 ≠ 0 :=
    (div_pos (sub_pos.mpr hk) (by norm_num)).ne'
  rw [mul_eq_zero, or_iff_right hc, sub_eq_zero]
  constructor
  · intro h
    rw [← h]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · intro h
    rw [← abs_mul, abs_of_nonneg h]

/-- On the genuine interior halfspace the literal Gamma-Riesz coefficients
are strictly ordered away from the diagonal. The chosen zero representative
at the origin is not silently treated as a singular infinite kernel value. -/
theorem riesz_cross_lt_same {params : Parameters} (hp : params.IsAdmissible)
    {n : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} {x y : Space params.N}
    (hx : x ∈ HalfspacePolarization.side n t)
    (hy : y ∈ HalfspacePolarization.side n t) (hxy : x ≠ y) :
    rieszKernel params.N params.alpha (x - HalfspacePolarization.reflection n t y) <
      rieszKernel params.N params.alpha (x - y) := by
  have hnorm := HalfspacePolarization.same_side_distance_lt_cross hn hx hy
  have hsame : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsamepos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsame
  have hcross : x - HalfspacePolarization.reflection n t y ≠ 0 :=
    norm_pos_iff.mp (lt_trans hsamepos hnorm)
  rw [rieszKernel_eq_of_ne_zero _ _ hcross, rieszKernel_eq_of_ne_zero _ _ hsame]
  apply mul_lt_mul_of_pos_left _ (rieszConstant_pos hp.alpha_pos hp.alpha_lt_N)
  exact Real.rpow_lt_rpow_of_neg hsamepos hnorm (sub_neg.mpr hp.alpha_lt_N)

/-- Product-a.e. coherent signs force a single a.e. orientation on the whole
specified side. No first moment, center, finite side measure, or pointwise
choice of representatives is required. -/
theorem oneSidedSign_of_pairwise_nonneg {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [SFinite mu] (side : Set X) (h : X → ℝ)
    (hpair : ∀ᵐ z ∂mu.prod mu, z.1 ∈ side → z.2 ∈ side → 0 ≤ h z.1 * h z.2) :
    (∀ᵐ x ∂mu, x ∈ side → 0 ≤ h x) ∨
      (∀ᵐ x ∂mu, x ∈ side → h x ≤ 0) := by
  have hfub : ∀ᵐ x ∂mu, ∀ᵐ y ∂mu,
      x ∈ side → y ∈ side → 0 ≤ h x * h y :=
    MeasureTheory.Measure.ae_ae_of_ae_prod hpair
  by_cases hpos : ∀ᵐ x ∂mu, x ∈ side → 0 ≤ h x
  · exact Or.inl hpos
  · right
    have hex : ∃ x, x ∈ side ∧ h x < 0 ∧
        (∀ᵐ y ∂mu, x ∈ side → y ∈ side → 0 ≤ h x * h y) := by
      by_contra! hnone
      apply hpos
      filter_upwards [hfub] with x hx
      intro hside
      by_contra! hneg
      apply hnone x hside hneg
      filter_upwards [hx] with y hy
      rintro ⟨hxs, hys, hbad⟩
      exact hbad.not_ge (hy hxs hys)
    obtain ⟨x, hside, hneg, hrow⟩ := hex
    filter_upwards [hrow] with y hy
    intro hyside
    by_contra! hypos
    exact (mul_neg_of_neg_of_pos hneg hypos).not_ge (hy hside hyside)

end TfcTf000.PolarizationAlgebra
end
end

-- Conjectures.Tfc.Tf000.PolarizationTransform
section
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
end
end

-- Conjectures.Tfc.Tf000.PolarizationOrbit
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual Gamma-Riesz reflection-orbit comparison and finite equality criterion

Claim TfcTf000-F029, the two-function self-interaction specialization of the
pinned polarization proof. Four real integrable terms, not a totalized
undefined integral, are used throughout the equality consumer. Generic
finiteness inputs will be discharged from the original L2/Lq domain in the
next original-ground consumer. No radial conclusion or characterization
theorem is postulated. Root owns promotion and machine checking.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TfcTf000.PolarizationOrbit

open HalfspacePolarization PolarizationAlgebra

def pairIntegrand (params : Parameters) (rho : Profile params.N)
    (z : Space params.N × Space params.N) : ℝ :=
  rho z.1 * (rieszKernel params.N params.alpha (z.1 - z.2) * rho z.2)

def orbit (params : Parameters) (rho : Profile params.N) (n : Space params.N)
    (t : ℝ) (x y : Space params.N) : ℝ :=
  pairIntegrand params rho (x, y) +
    pairIntegrand params rho (reflection n t x, y) +
    pairIntegrand params rho (x, reflection n t y) +
    pairIntegrand params rho (reflection n t x, reflection n t y)

theorem kernel_eq_of_norm_eq {N : ℕ} {alpha : ℝ} {x y : Space N}
    (h : ‖x‖ = ‖y‖) : rieszKernel N alpha x = rieszKernel N alpha y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by simpa [hx] using h.symm)
    simp [hx, hy]
  · have hy : y ≠ 0 := by
      intro hy
      exact hx (norm_eq_zero.mp (by simpa [hy] using h))
    rw [rieszKernel_eq_of_ne_zero _ _ hx, rieszKernel_eq_of_ne_zero _ _ hy, h]

theorem kernel_reflection_both {N : ℕ} (alpha : ℝ) (n : Space N) (t : ℝ)
    (x y : Space N) :
    rieszKernel N alpha (reflection n t x - reflection n t y) =
      rieszKernel N alpha (x - y) :=
  kernel_eq_of_norm_eq (reflection_sub_norm n t x y)

theorem kernel_reflection_left {N : ℕ} (alpha : ℝ) (n : Space N) (t : ℝ)
    (x y : Space N) :
    rieszKernel N alpha (reflection n t x - y) =
      rieszKernel N alpha (x - reflection n t y) := by
  have h := reflection_sub_norm n t x (reflection n t y)
  rw [reflection_involutive n t y] at h
  exact kernel_eq_of_norm_eq h

theorem orbit_eq_quartet (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x y : Space params.N) :
    orbit params rho n t x y =
      quartet (rieszKernel params.N params.alpha (x - y))
        (rieszKernel params.N params.alpha (x - reflection n t y))
        (rho x) (rho (reflection n t x)) (rho y) (rho (reflection n t y)) := by
  unfold orbit pairIntegrand quartet
  rw [kernel_reflection_both, kernel_reflection_left]
  ring

theorem orbit_reflection_left (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x y : Space params.N) :
    orbit params rho n t (reflection n t x) y = orbit params rho n t x y := by
  unfold orbit
  rw [reflection_involutive n t x]
  ring

theorem orbit_reflection_right (params : Parameters) (rho : Profile params.N)
    (n : Space params.N) (t : ℝ) (x y : Space params.N) :
    orbit params rho n t x (reflection n t y) = orbit params rho n t x y := by
  unfold orbit
  rw [reflection_involutive n t y]
  ring

theorem polarize_of_height_ge {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (rho : Profile N) :
    polarize n t rho x = max (rho x) (rho (reflection n t x)) := by
  by_cases heq : ⟪n, x⟫_ℝ = t
  · have hfix := reflection_eq_self_of_height hn heq
    simp [polarize, hfix]
  · have hside : x ∈ side n t := lt_of_le_of_ne hx (fun h => heq h.symm)
    simp [polarize, hside]

theorem polarize_reflection_of_height_ge {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (rho : Profile N) :
    polarize n t rho (reflection n t x) = min (rho x) (rho (reflection n t x)) := by
  have hnot : reflection n t x ∉ side n t := by
    change ¬ t < ⟪n, reflection n t x⟫_ℝ
    rw [reflection_height hn]
    linarith
  simp [polarize, hnot, reflection_involutive n t x, min_comm]

theorem orbit_polarize_eq_sorted (params : Parameters) (rho : Profile params.N)
    {n : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} {x y : Space params.N}
    (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    orbit params (polarize n t rho) n t x y =
      sortedQuartet (rieszKernel params.N params.alpha (x - y))
        (rieszKernel params.N params.alpha (x - reflection n t y))
        (rho x) (rho (reflection n t x)) (rho y) (rho (reflection n t y)) := by
  rw [orbit_eq_quartet, polarize_of_height_ge hn hx, polarize_of_height_ge hn hy,
    polarize_reflection_of_height_ge hn hx, polarize_reflection_of_height_ge hn hy]
  rfl

theorem sortedQuartet_same_pair (kSame kCross a b : ℝ) :
    sortedQuartet kSame kCross a b a b = quartet kSame kCross a b a b := by
  unfold sortedQuartet quartet
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

theorem closed_same_side_distance_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    ‖x - y‖ ≤ ‖x - reflection n t y‖ := by
  have hprod : 0 ≤ 4 * (⟪n, x⟫_ℝ - t) * (⟪n, y⟫_ℝ - t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)
  have hgap := cross_distance_sq_gap hn t x y
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith

theorem closed_riesz_cross_le_same {params : Parameters} (hp : params.IsAdmissible)
    {n : Space params.N} (hn : ‖n‖ = 1) {t : ℝ} {x y : Space params.N}
    (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) (hxy : x ≠ y) :
    rieszKernel params.N params.alpha (x - reflection n t y) ≤
      rieszKernel params.N params.alpha (x - y) := by
  have hdist := closed_same_side_distance_le hn hx hy
  have hsame : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsamepos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsame
  have hcross : x - reflection n t y ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le hsamepos hdist)
  rw [rieszKernel_eq_of_ne_zero _ _ hcross, rieszKernel_eq_of_ne_zero _ _ hsame]
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos hp.alpha_pos hp.alpha_lt_N).le
  exact Real.rpow_le_rpow_of_nonpos hsamepos hdist (sub_nonpos.mpr hp.alpha_lt_N.le)

theorem orbit_polarize_ge_closed {params : Parameters} (hp : params.IsAdmissible)
    (rho : Profile params.N) {n : Space params.N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space params.N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : t ≤ ⟪n, y⟫_ℝ) :
    orbit params rho n t x y ≤ orbit params (polarize n t rho) n t x y := by
  rw [orbit_eq_quartet, orbit_polarize_eq_sorted params rho hn hx hy]
  by_cases heq : x = y
  · subst y
    exact (sortedQuartet_same_pair _ _ _ _).ge
  · exact sortedQuartet_ge (closed_riesz_cross_le_same hp hn hx hy heq)

/-- The inequality also handles the singular diagonal: there the two
density pairs coincide and the quartet gain is identically zero. -/
theorem orbit_polarize_ge {params : Parameters} (hp : params.IsAdmissible)
    (rho : Profile params.N) {n : Space params.N} (hn : ‖n‖ = 1)
    (t : ℝ) (x y : Space params.N) :
    orbit params rho n t x y ≤ orbit params (polarize n t rho) n t x y := by
  by_cases hx : t ≤ ⟪n, x⟫_ℝ
  · by_cases hy : t ≤ ⟪n, y⟫_ℝ
    · exact orbit_polarize_ge_closed hp rho hn hx hy
    · have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
        rw [reflection_height hn]
        linarith
      simpa only [orbit_reflection_right] using orbit_polarize_ge_closed hp rho hn hx hyr
  · have hxr : t ≤ ⟪n, reflection n t x⟫_ℝ := by
      rw [reflection_height hn]
      linarith
    by_cases hy : t ≤ ⟪n, y⟫_ℝ
    · simpa only [orbit_reflection_left] using orbit_polarize_ge_closed hp rho hn hxr hy
    · have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
        rw [reflection_height hn]
        linarith
      simpa only [orbit_reflection_left, orbit_reflection_right] using
        orbit_polarize_ge_closed hp rho hn hxr hyr

theorem orbit_integrable {params : Parameters} {rho : Profile params.N}
    (h : Integrable (pairIntegrand params rho)
      ((lebesgue params.N).prod (lebesgue params.N))) (n : Space params.N) (t : ℝ) :
    Integrable (fun z : Space params.N × Space params.N => orbit params rho n t z.1 z.2)
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hmp := reflection_measurePreserving n t
  have hl := (hmp.prod (MeasurePreserving.id (lebesgue params.N))).integrable_comp_of_integrable h
  have hr := ((MeasurePreserving.id (lebesgue params.N)).prod hmp).integrable_comp_of_integrable h
  have hb := (hmp.prod hmp).integrable_comp_of_integrable h
  exact (((h.add hl).add hr).add hb).congr
    (Filter.Eventually.of_forall fun z => by rfl)

theorem orbit_integral_eq_four {params : Parameters} {rho : Profile params.N}
    (h : Integrable (pairIntegrand params rho)
      ((lebesgue params.N).prod (lebesgue params.N))) (n : Space params.N) (t : ℝ) :
    (∫ z, orbit params rho n t z.1 z.2 ∂((lebesgue params.N).prod (lebesgue params.N))) =
      4 * ∫ z, pairIntegrand params rho z ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hmp := reflection_measurePreserving n t
  have hme := reflection_measurableEmbedding n t
  have hmpl := hmp.prod (MeasurePreserving.id (lebesgue params.N))
  have hmpr := (MeasurePreserving.id (lebesgue params.N)).prod hmp
  have hmpb := hmp.prod hmp
  have hl := hmpl.integrable_comp_of_integrable h
  have hr := hmpr.integrable_comp_of_integrable h
  have hb := hmpb.integrable_comp_of_integrable h
  change (∫ z, (((pairIntegrand params rho +
      pairIntegrand params rho ∘ Prod.map (reflection n t) id) +
      pairIntegrand params rho ∘ Prod.map id (reflection n t)) +
      pairIntegrand params rho ∘ Prod.map (reflection n t) (reflection n t)) z
      ∂((lebesgue params.N).prod (lebesgue params.N))) = _
  rw [integral_add' ((h.add hl).add hr) hb, integral_add' (h.add hl) hr, integral_add' h hl]
  simp only [Function.comp_def]
  rw [hmpl.integral_comp (hme.prodMap MeasurableEmbedding.id),
    hmpr.integral_comp (MeasurableEmbedding.id.prodMap hme),
    hmpb.integral_comp (hme.prodMap hme)]
  ring

theorem integral_polarize_ge {params : Parameters} (hp : params.IsAdmissible)
    {rho : Profile params.N} {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ)
    (h : Integrable (pairIntegrand params rho) ((lebesgue params.N).prod (lebesgue params.N)))
    (hpol : Integrable (pairIntegrand params (polarize n t rho))
      ((lebesgue params.N).prod (lebesgue params.N))) :
    (∫ z, pairIntegrand params rho z ∂((lebesgue params.N).prod (lebesgue params.N))) ≤
      ∫ z, pairIntegrand params (polarize n t rho) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  have hineq := integral_mono_ae (orbit_integrable h n t) (orbit_integrable hpol n t)
    (Filter.Eventually.of_forall (fun z => orbit_polarize_ge hp rho hn t z.1 z.2))
  rw [orbit_integral_eq_four h, orbit_integral_eq_four hpol] at hineq
  linarith

/-- Finite actual equality forces one coherent density orientation for this
actual Euclidean reflection, using the strict interior Gamma coefficient.
This is the exact local equality condition, not a radial characterization. -/
theorem oneSidedOrder_of_integral_eq {params : Parameters} (hp : params.IsAdmissible)
    {rho : Profile params.N} {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ)
    (h : Integrable (pairIntegrand params rho) ((lebesgue params.N).prod (lebesgue params.N)))
    (hpol : Integrable (pairIntegrand params (polarize n t rho))
      ((lebesgue params.N).prod (lebesgue params.N)))
    (heq : (∫ z, pairIntegrand params (polarize n t rho) z
        ∂((lebesgue params.N).prod (lebesgue params.N))) =
      ∫ z, pairIntegrand params rho z ∂((lebesgue params.N).prod (lebesgue params.N))) :
    PolarizationTransform.OneSidedOrder (reflection n t) (side n t) rho := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hgainint := (orbit_integrable hpol n t).sub (orbit_integrable h n t)
  have hnonneg : 0 ≤ᵐ[(lebesgue params.N).prod (lebesgue params.N)]
      (fun z : Space params.N × Space params.N =>
        orbit params (polarize n t rho) n t z.1 z.2 - orbit params rho n t z.1 z.2) :=
    Filter.Eventually.of_forall (fun z => sub_nonneg.mpr (orbit_polarize_ge hp rho hn t z.1 z.2))
  have hzero : (∫ z, orbit params (polarize n t rho) n t z.1 z.2 -
      orbit params rho n t z.1 z.2 ∂((lebesgue params.N).prod (lebesgue params.N))) = 0 := by
    rw [integral_sub (orbit_integrable hpol n t) (orbit_integrable h n t),
      orbit_integral_eq_four hpol, orbit_integral_eq_four h, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hgainint).1 hzero
  have hpair : ∀ᵐ z ∂(lebesgue params.N).prod (lebesgue params.N),
      z.1 ∈ side n t → z.2 ∈ side n t →
        0 ≤ (rho z.1 - rho (reflection n t z.1)) *
          (rho z.2 - rho (reflection n t z.2)) := by
    filter_upwards [hae] with z hz
    intro hx hy
    by_cases hxy : z.1 = z.2
    · simpa only [hxy] using mul_self_nonneg (rho z.2 - rho (reflection n t z.2))
    · change orbit params (polarize n t rho) n t z.1 z.2 - orbit params rho n t z.1 z.2 = 0 at hz
      have hq := sub_eq_zero.mp hz
      rw [orbit_polarize_eq_sorted params rho hn hx.le hy.le, orbit_eq_quartet] at hq
      exact (sortedQuartet_eq_iff_orientation (riesz_cross_lt_same hp hn hx hy hxy)).1 hq
  rcases oneSidedSign_of_pairwise_nonneg (lebesgue params.N) (side n t)
      (fun x => rho x - rho (reflection n t x)) hpair with hpos | hneg
  · left
    filter_upwards [hpos] with x hx
    intro hside
    exact sub_nonneg.mp (hx hside)
  · right
    filter_upwards [hneg] with x hx
    intro hside
    exact sub_nonpos.mp (hx hside)

end TfcTf000.PolarizationOrbit
end
end

-- Conjectures.Tfc.Tf000.GroundPolarization
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-ground polarization equality and the exact classification premises

Claim TfcTf000-F029. Source symmetry argument Sections 2--4 and the pinned
two-point polarization proof. Every interaction-finiteness and restoration
input here follows from the unchanged original ground predicate. This file
does not assume interaction equality or a reflection-order conclusion.

The final result gives all literal bounded-integrable polarization premises
of the source's measurable characterization lemma. Its center/radial-profile
construction is still a separate unpaid consumer. Root owns actual checks.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Classical ENNReal

namespace TfcTf000.GroundPolarization

open HalfspacePolarization PolarizationOrbit PolarizationTransform

theorem abs_rpow_max {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    |max a b| ^ p = max (|a| ^ p) (|b| ^ p) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (max_eq_right (Real.rpow_le_rpow ha h hp.le)).symm
  · rw [max_eq_left h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (max_eq_left (Real.rpow_le_rpow hb h hp.le)).symm

theorem abs_rpow_min {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    |min a b| ^ p = min (|a| ^ p) (|b| ^ p) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (min_eq_left (Real.rpow_le_rpow ha h hp.le)).symm
  · rw [min_eq_right h, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (min_eq_right (Real.rpow_le_rpow hb h hp.le)).symm

theorem density_polarize_ae {N : ℕ} {u : Profile N} {p : ℝ}
    (hp : 0 < p) (hu : NonnegativeAE u) (n : Space N) (t : ℝ) :
    absPow p (polarize n t u) =ᵐ[lebesgue N] polarize n t (absPow p u) := by
  have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hu
  filter_upwards [hu, href] with x hx hsx
  change |(if x ∈ side n t then max (u x) (u (reflection n t x))
      else min (u x) (u (reflection n t x)))| ^ p =
    (if x ∈ side n t then max (|u x| ^ p) (|u (reflection n t x)| ^ p)
      else min (|u x| ^ p) (|u (reflection n t x)| ^ p))
  split_ifs
  · exact abs_rpow_max hx hsx hp
  · exact abs_rpow_min hx hsx hp

theorem pairIntegrand_congr_ae {params : Parameters} {rho eta : Profile params.N}
    (h : rho =ᵐ[lebesgue params.N] eta) :
    pairIntegrand params rho =ᵐ[(lebesgue params.N).prod (lebesgue params.N)]
      pairIntegrand params eta := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hf : ∀ᵐ z ∂(lebesgue params.N).prod (lebesgue params.N), rho z.1 = eta z.1 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_fst
      (μ := lebesgue params.N) (ν := lebesgue params.N)).ae h
  have hs : ∀ᵐ z ∂(lebesgue params.N).prod (lebesgue params.N), rho z.2 = eta z.2 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_snd
      (μ := lebesgue params.N) (ν := lebesgue params.N)).ae h
  filter_upwards [hf, hs] with z hzf hzs
  simp only [pairIntegrand, hzf, hzs]

theorem polarized_density_integrable {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (hunn : NonnegativeAE u) (n : Space params.N) (t : ℝ) :
    Integrable (pairIntegrand params (polarize n t (absPow params.p u)))
      ((lebesgue params.N).prod (lebesgue params.N)) := by
  have hv := polarize_admissible hu n t
  have hbase : Integrable (pairIntegrand params (absPow params.p (polarize n t u)))
      ((lebesgue params.N).prod (lebesgue params.N)) := hv.coulomb_integrable hp
  exact hbase.congr (pairIntegrand_congr_ae (density_polarize_ae hp.p_pos hunn n t))

theorem interaction_polarize_eq_density_integral {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hp : params.IsAdmissible)
    (hunn : NonnegativeAE u) (n : Space params.N) (t : ℝ) :
    interaction params (polarize n t u) =
      ∫ z, pairIntegrand params (polarize n t (absPow params.p u)) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
  rw [(polarize_admissible hu n t).interaction_eq_coulomb hp]
  exact integral_congr_ae
    (pairIntegrand_congr_ae (density_polarize_ae hp.p_pos hunn n t))

/-- Both inequalities now come from proved original-premise consumers:
the exact quartet comparison and the original full-real minimizer comparison. -/
theorem original_ground_interaction_eq {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    interaction params (polarize n t u) = interaction params u := by
  have hp := hu.isAdmissible
  have had := hu.isSolution.1
  have hnn := hu.isSolution.2.1
  have hi : Integrable (pairIntegrand params (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := had.coulomb_integrable hp
  have hpoli := polarized_density_integrable had hp hnn n t
  have hinc := integral_polarize_ge hp hn t hi hpoli
  have hbridge := interaction_polarize_eq_density_integral had hp hnn n t
  have hless : interaction params u ≤ interaction params (polarize n t u) := by
    rw [had.interaction_eq_coulomb hp, hbridge]
    exact hinc
  exact le_antisymm (original_ground_interaction_le hu hn t) hless

/-- Every reflection of an original ground density has a single a.e.
orientation. No extra equality or symmetry premise appears. -/
theorem original_ground_density_oneSidedOrder {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    OneSidedOrder (reflection n t) (side n t) (absPow params.p u) := by
  have hp := hu.isAdmissible
  have had := hu.isSolution.1
  have hnn := hu.isSolution.2.1
  have hi : Integrable (pairIntegrand params (absPow params.p u))
      ((lebesgue params.N).prod (lebesgue params.N)) := had.coulomb_integrable hp
  have hpoli := polarized_density_integrable had hp hnn n t
  have heq : (∫ z, pairIntegrand params (polarize n t (absPow params.p u)) z
        ∂((lebesgue params.N).prod (lebesgue params.N))) =
      ∫ z, pairIntegrand params (absPow params.p u) z
        ∂((lebesgue params.N).prod (lebesgue params.N)) := by
    exact (interaction_polarize_eq_density_integral had hp hnn n t).symm.trans
      ((original_ground_interaction_eq hu hn t).trans (had.interaction_eq_coulomb hp))
  exact oneSidedOrder_of_integral_eq hp hn t hi hpoli heq

theorem original_ground_bounded_oneSidedOrder {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    OneSidedOrder (reflection n t) (side n t) (boundedProfile u) :=
  (oneSidedOrder_boundedProfile_iff_absPow hu.isAdmissible.p_pos
      hu.isSolution.2.1 (reflection n t) (side n t)
      (reflection_measurePreserving n t)).mpr
    (original_ground_density_oneSidedOrder hu hn t)

/-- Convert the actual halfspace order into the source's literal global
polarization branches. Pulling back the a.e. hypothesis is essential; no
pointwise version is substituted for the measurable source statement. -/
theorem polarized_eq_or_reflected_ae_of_oneSidedOrder {N : ℕ} {rho : Profile N}
    {n : Space N} (hn : ‖n‖ = 1) (t : ℝ)
    (h : OneSidedOrder (reflection n t) (side n t) rho) :
    (polarize n t rho =ᵐ[lebesgue N] rho) ∨
      (polarize n t rho =ᵐ[lebesgue N] rho ∘ reflection n t) := by
  rcases h with h | h
  · left
    have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae h
    filter_upwards [h, href] with x hx hsx
    by_cases hheight : ⟪n, x⟫_ℝ = t
    · have hfix := reflection_eq_self_of_height hn hheight
      simp [polarize, hfix]
    · by_cases hside : x ∈ side n t
      · simp only [polarize, hside, if_true]
        exact max_eq_left (hx hside)
      · have hsidesigma : reflection n t x ∈ side n t := by
          change t < ⟪n, reflection n t x⟫_ℝ
          rw [reflection_height hn]
          have hxle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hside
          have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hxle hheight
          linarith
        have hle := hsx hsidesigma
        rw [reflection_involutive n t x] at hle
        simp only [polarize, hside, if_false]
        exact min_eq_left hle
  · right
    have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae h
    filter_upwards [h, href] with x hx hsx
    change polarize n t rho x = rho (reflection n t x)
    by_cases hheight : ⟪n, x⟫_ℝ = t
    · have hfix := reflection_eq_self_of_height hn hheight
      simp [polarize, hfix]
    · by_cases hside : x ∈ side n t
      · simp only [polarize, hside, if_true]
        exact max_eq_right (hx hside)
      · have hsidesigma : reflection n t x ∈ side n t := by
          change t < ⟪n, reflection n t x⟫_ℝ
          rw [reflection_height hn]
          have hxle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hside
          have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hxle hheight
          linarith
        have hle := hsx hsidesigma
        rw [reflection_involutive n t x] at hle
        simp only [polarize, hside, if_false]
        exact min_eq_right hle

theorem original_ground_bounded_polarization_branches {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) (t : ℝ) :
    (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N] boundedProfile u) ∨
      (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n t) :=
  polarized_eq_or_reflected_ae_of_oneSidedOrder hn t
    (original_ground_bounded_oneSidedOrder hu hn t)

/-- A genuine original-ground consumer for every premise of the source's
bounded nonnegative measurable reflection characterization. The existence
of a common center and a weak radial representative is not asserted here. -/
theorem original_ground_classification_premises {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    Integrable (boundedProfile u) (lebesgue params.N) ∧
      NonnegativeAE (boundedProfile u) ∧ NonzeroAE (boundedProfile u) ∧
      (∀ x, 0 ≤ boundedProfile u x ∧ boundedProfile u x < 1) ∧
      (0 < ∫ x, boundedProfile u x ∂lebesgue params.N) ∧
      (∀ t : ℝ, 0 < t → lebesgue params.N {x | t < boundedProfile u x} < ∞) ∧
      (∀ n : Space params.N, ‖n‖ = 1 → ∀ t : ℝ,
        (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N] boundedProfile u) ∨
          (polarize n t (boundedProfile u) =ᵐ[lebesgue params.N]
            boundedProfile u ∘ reflection n t)) := by
  rcases original_ground_transform hu with ⟨hi, hnn, hne, hb, hpos, hlevels⟩
  exact ⟨hi, hnn, hne, hb, hpos, hlevels,
    fun _ hn t => original_ground_bounded_polarization_branches hu hn t⟩

end TfcTf000.GroundPolarization
end
end

-- Conjectures.Tfc.Tf000.ReflectionMass
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Actual mass-balanced reflection planes

Claim TfcTf000-F029. This is the Euclidean mass-balance step in the complete
pinned Burchard--Schmuckenschlaeger Lemma 2.8 proof, pp. 17--18. The input
function is merely integrable. Original grounds supply the bounded
integrable transform from their unchanged L2 class; no first moment or
integrable ground density is assumed. Reflection symmetry is derived from
the already proved one-sided order and the actual mass balance.

The common-center and weak radial representative construction remains a
separate consumer. Root owns promotion and guarded formal checking.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.ReflectionMass

open HalfspacePolarization PolarizationTransform GroundPolarization

def halfspaceMass {N : ℕ} (g : Profile N) (n : Space N) (t : ℝ) : ℝ :=
  ∫ x in side n t, g x ∂lebesgue N

theorem height_plane_volume_zero {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) : lebesgue N {x : Space N | ⟪n, x⟫_ℝ = t} = 0 := by
  let K : Submodule ℝ (Space N) := (ℝ ∙ n)ᗮ
  have hK : K ≠ ⊤ := by
    intro htop
    have hnK : n ∈ K := by rw [htop]; exact Submodule.mem_top
    have hz : ⟪n, n⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hnK
    rw [real_inner_self_eq_norm_sq, hn] at hz
    norm_num at hz
  have hnull : lebesgue N (K : Set (Space N)) = 0 := by
    unfold lebesgue
    exact Measure.addHaar_submodule volume K hK
  have hpre : {x : Space N | ⟪n, x⟫_ℝ = t} =
      (fun x : Space N => x - t • n) ⁻¹' (K : Set (Space N)) := by
    ext x
    change (⟪n, x⟫_ℝ = t) ↔ x - t • n ∈ (ℝ ∙ n)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simp only [one_pow, mul_one]
    exact (sub_eq_zero : ⟪n, x⟫_ℝ - t = 0 ↔ ⟪n, x⟫_ℝ = t).symm
  have hmp : MeasurePreserving (fun x : Space N => x - t • n)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_sub_right volume (t • n)
  rw [hpre, hmp.measure_preimage
    ((ℝ ∙ n).isClosed_orthogonal.measurableSet.nullMeasurableSet), hnull]

theorem ae_height_ne {N : ℕ} {n : Space N} (hn : ‖n‖ = 1) (t : ℝ) :
    ∀ᵐ x ∂lebesgue N, ⟪n, x⟫_ℝ ≠ t := by
  rw [ae_iff]
  simpa only [not_not] using height_plane_volume_zero hn t

theorem side_compl_ae_preimage {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) : (side n t)ᶜ =ᵐ[lebesgue N] reflection n t ⁻¹' side n t := by
  filter_upwards [ae_height_ne hn t] with x hx
  change (¬ t < ⟪n, x⟫_ℝ) ↔ (t < ⟪n, reflection n t x⟫_ℝ)
  rw [reflection_height hn]
  constructor
  · intro h
    have hle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt h
    have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hle hx
    linarith
  · intro h hgt
    linarith

theorem reflected_halfspaceMass {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) :
    (∫ x in side n t, g (reflection n t x) ∂lebesgue N) =
      (∫ x, g x ∂lebesgue N) - halfspaceMass g n t := by
  have hset : side n t =ᵐ[lebesgue N] reflection n t ⁻¹' (side n t)ᶜ := by
    filter_upwards [side_compl_ae_preimage hn t] with x hx
    change (¬ x ∈ side n t) ↔ (reflection n t x ∈ side n t) at hx
    change (x ∈ side n t) ↔ (¬ reflection n t x ∈ side n t)
    constructor
    · intro h hsx
      exact (hx.mpr hsx) h
    · intro h
      by_contra hnx
      exact h (hx.mp hnx)
  rw [setIntegral_congr_set hset,
    (reflection_measurePreserving n t).setIntegral_preimage_emb
      (reflection_measurableEmbedding n t) g ((side n t)ᶜ),
    setIntegral_compl (side_measurable n t) hg]
  rfl

theorem halfspaceMass_continuous {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1) :
    Continuous (halfspaceMass g n) := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hcont : ∀ᵐ x ∂lebesgue N,
      ContinuousAt (fun t : ℝ => (side n t).indicator g x) t0 := by
    filter_upwards [ae_height_ne hn t0] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t0).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hlt] with t ht
      exact indicator_of_notMem (show x ∉ side n t by
        change ¬ t < ⟪n, x⟫_ℝ; exact not_lt.mpr ht.le) g
    · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => g x) t0).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hgt] with t ht
      exact indicator_of_mem (show x ∈ side n t from ht) g
  have hi : ContinuousAt
      (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) t0 :=
    continuousAt_of_dominated
      (Eventually.of_forall fun t =>
        hg.aestronglyMeasurable.indicator (side_measurable n t))
      (Eventually.of_forall fun t => Eventually.of_forall fun x =>
        norm_indicator_le_norm_self (s := side n t) g x) hg.norm hcont
  have hfun : (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) =
      halfspaceMass g n := funext fun t => integral_indicator (side_measurable n t)
  rwa [hfun] at hi

theorem halfspaceMass_tendsto_atTop {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (n : Space N) :
    Tendsto (halfspaceMass g n) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun t : ℝ => (side n t).indicator g x) atTop (𝓝 0) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop ⟪n, x⟫_ℝ] with t ht
    exact (indicator_of_notMem (show x ∉ side n t by
      change ¬ t < ⟪n, x⟫_ℝ; exact not_lt.mpr ht.le) g).symm
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x‖)
    (Eventually.of_forall fun t =>
      hg.aestronglyMeasurable.indicator (side_measurable n t))
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      norm_indicator_le_norm_self (s := side n t) g x) hg.norm hlim
  have hfun : (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) =
      halfspaceMass g n := funext fun t => integral_indicator (side_measurable n t)
  simpa only [hfun, integral_zero] using hi

theorem halfspaceMass_tendsto_atBot {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (n : Space N) :
    Tendsto (halfspaceMass g n) atBot (𝓝 (∫ x, g x ∂lebesgue N)) := by
  have hlim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun t : ℝ => (side n t).indicator g x) atBot (𝓝 (g x)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot ⟪n, x⟫_ℝ] with t ht
    exact (indicator_of_mem (show x ∈ side n t from ht) g).symm
  have hi := tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖g x‖)
    (Eventually.of_forall fun t =>
      hg.aestronglyMeasurable.indicator (side_measurable n t))
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      norm_indicator_le_norm_self (s := side n t) g x) hg.norm hlim
  have hfun : (fun t : ℝ => ∫ x, (side n t).indicator g x ∂lebesgue N) =
      halfspaceMass g n := funext fun t => integral_indicator (side_measurable n t)
  rwa [hfun] at hi

theorem exists_balanced_plane {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hpos : 0 < ∫ x, g x ∂lebesgue N)
    {n : Space N} (hn : ‖n‖ = 1) :
    ∃ t : ℝ, halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2 := by
  have hh : 0 < (∫ x, g x ∂lebesgue N) / 2 := half_pos hpos
  have hless : ∀ᶠ t : ℝ in atTop,
      halfspaceMass g n t < (∫ x, g x ∂lebesgue N) / 2 :=
    (halfspaceMass_tendsto_atTop hg n).eventually (eventually_lt_nhds hh)
  have hgreater : ∀ᶠ t : ℝ in atBot,
      (∫ x, g x ∂lebesgue N) / 2 < halfspaceMass g n t :=
    (halfspaceMass_tendsto_atBot hg n).eventually
      (eventually_gt_nhds (by linarith :
        (∫ x, g x ∂lebesgue N) / 2 < ∫ x, g x ∂lebesgue N))
  exact intermediate_value_univ₂_eventually₂ (halfspaceMass_continuous hg hn)
    continuous_const (hless.mono fun _ h => h.le) (hgreater.mono fun _ h => h.le)

theorem ae_reflection_of_balanced_oneSidedOrder {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ)
    (horder : OneSidedOrder (reflection n t) (side n t) g)
    (hbalance : halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2) :
    g =ᵐ[lebesgue N] g ∘ reflection n t := by
  have hr : Integrable (g ∘ reflection n t) (lebesgue N) :=
    ((reflection_measurePreserving n t).integrable_comp_emb
      (reflection_measurableEmbedding n t)).mpr hg
  have heq : (∫ x in side n t, g x ∂lebesgue N) =
      ∫ x in side n t, g (reflection n t x) ∂lebesgue N := by
    rw [reflected_halfspaceMass hg hn t]
    change halfspaceMass g n t = _
    rw [hbalance]
    ring
  have hside : ∀ᵐ x ∂lebesgue N, x ∈ side n t → g x = g (reflection n t x) := by
    rw [← ae_restrict_iff' (side_measurable n t)]
    rcases horder with horder | horder
    · have hle : (g ∘ reflection n t) ≤ᵐ[(lebesgue N).restrict (side n t)] g :=
        (ae_restrict_iff' (side_measurable n t)).mpr horder
      exact ((integral_eq_iff_of_ae_le hr.integrableOn hg.integrableOn hle).mp heq.symm).symm
    · have hle : g ≤ᵐ[(lebesgue N).restrict (side n t)] g ∘ reflection n t :=
        (ae_restrict_iff' (side_measurable n t)).mpr horder
      exact (integral_eq_iff_of_ae_le hg.integrableOn hr.integrableOn hle).mp heq
  have href := (reflection_measurePreserving n t).quasiMeasurePreserving.ae hside
  filter_upwards [hside, href] with x hx hsx
  change g x = g (reflection n t x)
  by_cases hheight : ⟪n, x⟫_ℝ = t
  · rw [reflection_eq_self_of_height hn hheight]
  · by_cases hxs : x ∈ side n t
    · exact hx hxs
    · have hsxs : reflection n t x ∈ side n t := by
        change t < ⟪n, reflection n t x⟫_ℝ
        rw [reflection_height hn]
        have hle : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hxs
        have hlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne hle hheight
        linarith
      have h := hsx hsxs
      rw [reflection_involutive n t x] at h
      exact h.symm

theorem original_ground_exists_symmetry_plane {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u)
    {n : Space params.N} (hn : ‖n‖ = 1) :
    ∃ t : ℝ, boundedProfile u =ᵐ[lebesgue params.N]
      boundedProfile u ∘ reflection n t := by
  have hg := boundedProfile_integrable hu.isSolution.1
  have hpos := boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1
  obtain ⟨t, ht⟩ := exists_balanced_plane hg hpos hn
  exact ⟨t, ae_reflection_of_balanced_oneSidedOrder hg hn t
    (original_ground_bounded_oneSidedOrder hu hn t) ht⟩

end TfcTf000.ReflectionMass
end
end

-- Conjectures.Tfc.Tf000.ReflectionCenter
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# One common center for the actual reflection symmetries

Claim TfcTf000-F029, the common-center step of the pinned Lemma 2.8 proof.
The mass-balanced coordinate planes are composed as actual Euclidean
reflections. Their finite composition is central inversion. It balances
every plane through that center, so one-sided order yields all the a.e.
centered reflection symmetries. No barycenter, first moment, known center,
pointwise symmetry, or radial representative is assumed.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.ReflectionCenter

open HalfspacePolarization PolarizationTransform GroundPolarization ReflectionMass

def axis {N : ℕ} (i : Fin N) : Space N := PiLp.single 2 i 1

def flipSubset {N : ℕ} (a : Space N) (s : Finset (Fin N))
    (x : Space N) : Space N := WithLp.toLp 2 (fun i => if i ∈ s then 2 * a i - x i else x i)

def centralInversion {N : ℕ} (a x : Space N) : Space N := (2 : ℝ) • a - x

theorem axis_norm {N : ℕ} (i : Fin N) : ‖axis i‖ = 1 := by
  simp [axis]

theorem inner_axis {N : ℕ} (i : Fin N) (x : Space N) : ⟪axis i, x⟫_ℝ = x i := by
  simpa only [axis, map_one, one_mul] using EuclideanSpace.inner_single_left i (1 : ℝ) x

theorem reflection_axis_apply {N : ℕ} (i : Fin N) (t : ℝ)
    (x : Space N) (j : Fin N) :
    reflection (axis i) t x j = if j = i then 2 * t - x i else x j := by
  rw [reflection_apply (axis_norm i), inner_axis]
  simp only [PiLp.sub_apply, PiLp.smul_apply, axis, PiLp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst j
    ring
  · ring

theorem flipSubset_empty {N : ℕ} (a x : Space N) : flipSubset a ∅ x = x := by
  ext i
  simp [flipSubset, PiLp.toLp_apply]

theorem flipSubset_insert {N : ℕ} (a : Space N) {s : Finset (Fin N)}
    {i : Fin N} (hi : i ∉ s) (x : Space N) :
    flipSubset a (insert i s) x = reflection (axis i) (a i) (flipSubset a s x) := by
  ext j
  rw [reflection_axis_apply]
  by_cases hji : j = i
  · subst j
    simp [flipSubset, PiLp.toLp_apply, hi]
  · simp [flipSubset, PiLp.toLp_apply, hji]

theorem flipSubset_univ {N : ℕ} (a x : Space N) :
    flipSubset a Finset.univ x = centralInversion a x := by
  ext i
  simp [flipSubset, PiLp.toLp_apply, centralInversion, smul_eq_mul]

theorem flipSubset_measurePreserving {N : ℕ} (a : Space N) (s : Finset (Fin N)) :
    MeasurePreserving (flipSubset a s) (lebesgue N) (lebesgue N) := by
  induction s using Finset.induction_on with
  | empty =>
    have hfun : flipSubset a ∅ = id := funext fun x => flipSubset_empty a x
    rw [hfun]
    exact MeasurePreserving.id (lebesgue N)
  | @insert i s hi ih =>
    have hfun : flipSubset a (insert i s) =
        reflection (axis i) (a i) ∘ flipSubset a s :=
      funext fun x => flipSubset_insert a hi x
    rw [hfun]
    exact (reflection_measurePreserving (axis i) (a i)).comp ih

theorem flipSubset_measurableEmbedding {N : ℕ} (a : Space N) (s : Finset (Fin N)) :
    MeasurableEmbedding (flipSubset a s) := by
  induction s using Finset.induction_on with
  | empty =>
    have hfun : flipSubset a ∅ = id := funext fun x => flipSubset_empty a x
    rw [hfun]
    exact MeasurableEmbedding.id
  | @insert i s hi ih =>
    have hfun : flipSubset a (insert i s) =
        reflection (axis i) (a i) ∘ flipSubset a s :=
      funext fun x => flipSubset_insert a hi x
    rw [hfun]
    exact (reflection_measurableEmbedding (axis i) (a i)).comp ih

theorem ae_flipSubset_of_axes {N : ℕ} {g : Profile N} (a : Space N)
    (haxes : ∀ i : Fin N, g =ᵐ[lebesgue N] g ∘ reflection (axis i) (a i))
    (s : Finset (Fin N)) : g =ᵐ[lebesgue N] g ∘ flipSubset a s := by
  induction s using Finset.induction_on with
  | empty =>
    exact Eventually.of_forall fun x => by
      change g x = g (flipSubset a ∅ x)
      rw [flipSubset_empty]
  | @insert i s hi ih =>
    have href := (flipSubset_measurePreserving a s).quasiMeasurePreserving.ae (haxes i)
    filter_upwards [ih, href] with x hx hsx
    change g x = g (flipSubset a (insert i s) x)
    rw [flipSubset_insert a hi x]
    exact hx.trans hsx

theorem centralInversion_measurePreserving {N : ℕ} (a : Space N) :
    MeasurePreserving (centralInversion a) (lebesgue N) (lebesgue N) := by
  have hfun : flipSubset a Finset.univ = centralInversion a :=
    funext fun x => flipSubset_univ a x
  rw [← hfun]
  exact flipSubset_measurePreserving a Finset.univ

theorem centralInversion_measurableEmbedding {N : ℕ} (a : Space N) :
    MeasurableEmbedding (centralInversion a) := by
  have hfun : flipSubset a Finset.univ = centralInversion a :=
    funext fun x => flipSubset_univ a x
  rw [← hfun]
  exact flipSubset_measurableEmbedding a Finset.univ

theorem ae_centralInversion_of_axes {N : ℕ} {g : Profile N} (a : Space N)
    (haxes : ∀ i : Fin N, g =ᵐ[lebesgue N] g ∘ reflection (axis i) (a i)) :
    g =ᵐ[lebesgue N] g ∘ centralInversion a := by
  have hfun : flipSubset a Finset.univ = centralInversion a :=
    funext fun x => flipSubset_univ a x
  rw [← hfun]
  exact ae_flipSubset_of_axes a haxes Finset.univ

theorem centralInversion_height {N : ℕ} (a n x : Space N) :
    ⟪n, centralInversion a x⟫_ℝ = 2 * ⟪n, a⟫_ℝ - ⟪n, x⟫_ℝ := by
  simp only [centralInversion, inner_sub_right, real_inner_smul_right]

theorem centered_plane_balanced_of_centralInversion {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (a : Space N)
    (ha : g =ᵐ[lebesgue N] g ∘ centralInversion a)
    {n : Space N} (hn : ‖n‖ = 1) :
    halfspaceMass g n ⟪n, a⟫_ℝ = (∫ x, g x ∂lebesgue N) / 2 := by
  have hset : side n ⟪n, a⟫_ℝ =ᵐ[lebesgue N]
      centralInversion a ⁻¹' (side n ⟪n, a⟫_ℝ)ᶜ := by
    filter_upwards [ae_height_ne hn ⟪n, a⟫_ℝ] with x hx
    change (⟪n, a⟫_ℝ < ⟪n, x⟫_ℝ) ↔
      (¬ ⟪n, a⟫_ℝ < ⟪n, centralInversion a x⟫_ℝ)
    rw [centralInversion_height]
    constructor
    · intro h hh
      linarith
    · intro h
      have hle : 2 * ⟪n, a⟫_ℝ - ⟪n, x⟫_ℝ ≤ ⟪n, a⟫_ℝ := le_of_not_gt h
      have hxa : ⟪n, a⟫_ℝ ≤ ⟪n, x⟫_ℝ := by linarith
      exact lt_of_le_of_ne hxa (fun heq => hx heq.symm)
  have heq : (∫ x in side n ⟪n, a⟫_ℝ, g x ∂lebesgue N) =
      ∫ x in side n ⟪n, a⟫_ℝ, g (centralInversion a x) ∂lebesgue N :=
    setIntegral_congr_ae (side_measurable n _) (ha.mono fun _ h _ => h)
  have hpull : (∫ x in side n ⟪n, a⟫_ℝ, g (centralInversion a x) ∂lebesgue N) =
      ∫ x in (side n ⟪n, a⟫_ℝ)ᶜ, g x ∂lebesgue N := by
    rw [setIntegral_congr_set hset]
    exact (centralInversion_measurePreserving a).setIntegral_preimage_emb
      (centralInversion_measurableEmbedding a) g ((side n ⟪n, a⟫_ℝ)ᶜ)
  rw [hpull, setIntegral_compl (side_measurable n _) hg] at heq
  change halfspaceMass g n ⟪n, a⟫_ℝ = _
  change halfspaceMass g n ⟪n, a⟫_ℝ =
    (∫ x, g x ∂lebesgue N) - halfspaceMass g n ⟪n, a⟫_ℝ at heq
  linarith

theorem exists_common_reflection_center {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hpos : 0 < ∫ x, g x ∂lebesgue N)
    (horder : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ,
      OneSidedOrder (reflection n t) (side n t) g) :
    ∃ a : Space N, ∀ n : Space N, ‖n‖ = 1 →
      g =ᵐ[lebesgue N] g ∘ reflection n ⟪n, a⟫_ℝ := by
  have hplanes : ∀ i : Fin N, ∃ t : ℝ,
      g =ᵐ[lebesgue N] g ∘ reflection (axis i) t := by
    intro i
    obtain ⟨t, ht⟩ := exists_balanced_plane hg hpos (axis_norm i)
    exact ⟨t, ae_reflection_of_balanced_oneSidedOrder hg (axis_norm i) t
      (horder (axis i) (axis_norm i) t) ht⟩
  choose c hc using hplanes
  let a : Space N := WithLp.toLp 2 c
  have haxes : ∀ i : Fin N, g =ᵐ[lebesgue N] g ∘ reflection (axis i) (a i) :=
    fun i => by simpa only [a, PiLp.toLp_apply] using hc i
  have ha := ae_centralInversion_of_axes a haxes
  exact ⟨a, fun n hn => ae_reflection_of_balanced_oneSidedOrder hg hn ⟪n, a⟫_ℝ
    (horder n hn _) (centered_plane_balanced_of_centralInversion hg a ha hn)⟩

theorem original_ground_exists_common_reflection_center {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    ∃ a : Space params.N, ∀ n : Space params.N, ‖n‖ = 1 →
      boundedProfile u =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n ⟪n, a⟫_ℝ :=
  exists_common_reflection_center (boundedProfile_integrable hu.isSolution.1)
    (boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1)
    (fun _ hn t => original_ground_bounded_oneSidedOrder hu hn t)

end TfcTf000.ReflectionCenter
end
end

-- Conjectures.Tfc.Tf000.ReflectionDirection
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# The source's integrability exclusion of the increasing orientation

Claim TfcTf000-F029. A nonzero-integral L1 function cannot be invariant under a
translation with positive normal component: its halfspace mass would be
periodic and also tend to zero. Combining two parallel reflection
symmetries produces exactly that translation. Therefore the original
one-sided order on a plane outside the common center has the direction
towards the center. No periodicity theorem or radiality is assumed.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.ReflectionDirection

open HalfspacePolarization PolarizationTransform GroundPolarization ReflectionMass
open ReflectionCenter

theorem halfspaceMass_translation_period {N : ℕ} {g : Profile N}
    {v n : Space N} (hinv : g =ᵐ[lebesgue N] g ∘ (fun x => x + v)) (t : ℝ) :
    halfspaceMass g n t = halfspaceMass g n (t + ⟪n, v⟫_ℝ) := by
  have hmp : MeasurePreserving (fun x : Space N => x + v)
      (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume v
  have hemb : MeasurableEmbedding (fun x : Space N => x + v) := by
    simpa only [MeasurableEquiv.coe_addRight] using
      (MeasurableEquiv.addRight v).measurableEmbedding
  have hpre : (fun x : Space N => x + v) ⁻¹' side n (t + ⟪n, v⟫_ℝ) = side n t := by
    ext x
    simp only [mem_preimage, side, mem_setOf_eq, inner_add_right]
    exact add_lt_add_iff_right _
  change (∫ x in side n t, g x ∂lebesgue N) = _
  calc
    _ = ∫ x in side n t, g (x + v) ∂lebesgue N :=
      setIntegral_congr_ae (side_measurable n t) (hinv.mono fun _ h _ => h)
    _ = ∫ x in (fun x : Space N => x + v) ⁻¹' side n (t + ⟪n, v⟫_ℝ),
        g (x + v) ∂lebesgue N := by rw [hpre]
    _ = halfspaceMass g n (t + ⟪n, v⟫_ℝ) :=
      hmp.setIntegral_preimage_emb hemb g _

theorem integral_zero_of_translation_invariance {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {v n : Space N} (hv : 0 < ⟪n, v⟫_ℝ)
    (hinv : g =ᵐ[lebesgue N] g ∘ (fun x => x + v)) :
    (∫ x, g x ∂lebesgue N) = 0 := by
  have hstep := halfspaceMass_translation_period (g := g) (v := v) (n := n) hinv
  have hnat (t : ℝ) (k : ℕ) :
      halfspaceMass g n (t + (k : ℝ) * ⟪n, v⟫_ℝ) = halfspaceMass g n t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      have heq : t + ((k : ℝ) + 1) * ⟪n, v⟫_ℝ =
          (t + (k : ℝ) * ⟪n, v⟫_ℝ) + ⟪n, v⟫_ℝ := by ring
      rw [heq, ← hstep, ih]
  have hzero (t : ℝ) : halfspaceMass g n t = 0 := by
    have hpath : Tendsto (fun k : ℕ => t + (k : ℝ) * ⟪n, v⟫_ℝ) atTop atTop :=
      tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hv)
    have hz := (halfspaceMass_tendsto_atTop hg n).comp hpath
    have hc : Tendsto (fun k : ℕ => halfspaceMass g n
        (t + (k : ℝ) * ⟪n, v⟫_ℝ)) atTop (𝓝 (halfspaceMass g n t)) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hnat t k).symm)
    exact tendsto_nhds_unique hc hz
  have hz : Tendsto (halfspaceMass g n) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun t => (hzero t).symm)
  exact tendsto_nhds_unique (halfspaceMass_tendsto_atBot hg n) hz

theorem halfspaceMass_antitone {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hnn : NonnegativeAE g) (n : Space N) :
    Antitone (halfspaceMass g n) := by
  intro s t hst
  exact setIntegral_mono_set hg.integrableOn (ae_restrict_of_ae hnn)
    (Eventually.of_forall fun x hx => lt_of_le_of_lt hst hx)

theorem halfspaceMass_eq_half_of_reflection {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ)
    (hsym : g =ᵐ[lebesgue N] g ∘ reflection n t) :
    halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2 := by
  have heq : (∫ x in side n t, g x ∂lebesgue N) =
      ∫ x in side n t, g (reflection n t x) ∂lebesgue N :=
    setIntegral_congr_ae (side_measurable n t) (hsym.mono fun _ h _ => h)
  rw [reflected_halfspaceMass hg hn t] at heq
  change halfspaceMass g n t = _
  change halfspaceMass g n t = (∫ x, g x ∂lebesgue N) - halfspaceMass g n t at heq
  linarith

theorem reflection_parallel_comp {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (s t : ℝ) (x : Space N) :
    reflection n t (reflection n s x) = x + (2 * (t - s)) • n := by
  rw [reflection_apply hn t, reflection_height hn s, reflection_apply hn s]
  module

theorem inward_order_of_centered_reflection {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hnn : NonnegativeAE g)
    (hpos : 0 < ∫ x, g x ∂lebesgue N) {n : Space N} (hn : ‖n‖ = 1)
    {s t : ℝ} (hst : s < t) (hsym : g =ᵐ[lebesgue N] g ∘ reflection n s)
    (horder : OneSidedOrder (reflection n t) (side n t) g) :
    ∀ᵐ x ∂lebesgue N, x ∈ side n t → g x ≤ g (reflection n t x) := by
  rcases horder with hwrong | hright
  · have hupper : halfspaceMass g n t ≤ (∫ x, g x ∂lebesgue N) / 2 := by
      rw [← halfspaceMass_eq_half_of_reflection hg hn s hsym]
      exact halfspaceMass_antitone hg hnn n hst.le
    have hr : Integrable (g ∘ reflection n t) (lebesgue N) :=
      ((reflection_measurePreserving n t).integrable_comp_emb
        (reflection_measurableEmbedding n t)).mpr hg
    have hlower : (∫ x, g x ∂lebesgue N) - halfspaceMass g n t ≤ halfspaceMass g n t := by
      rw [← reflected_halfspaceMass hg hn t]
      exact integral_mono_ae hr.integrableOn hg.integrableOn
        ((ae_restrict_iff' (side_measurable n t)).mpr hwrong)
    have hbalance : halfspaceMass g n t = (∫ x, g x ∂lebesgue N) / 2 := by linarith
    have htsym := ae_reflection_of_balanced_oneSidedOrder hg hn t (Or.inl hwrong) hbalance
    have href := (reflection_measurePreserving n s).quasiMeasurePreserving.ae htsym
    have hinv : g =ᵐ[lebesgue N] g ∘ (fun x => x + (2 * (t - s)) • n) := by
      filter_upwards [hsym, href] with x hx hsx
      change g x = g (x + (2 * (t - s)) • n)
      change g (reflection n s x) = g (reflection n t (reflection n s x)) at hsx
      rw [reflection_parallel_comp hn s t x] at hsx
      exact hx.trans hsx
    have hv : 0 < ⟪n, (2 * (t - s)) • n⟫_ℝ := by
      simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      exact mul_pos (by norm_num) (sub_pos.mpr hst)
    have hz := integral_zero_of_translation_invariance hg hv hinv
    exact False.elim (hpos.ne' hz)
  · exact hright

theorem original_ground_exists_center_and_inward_order {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    ∃ a : Space params.N,
      (∀ n : Space params.N, ‖n‖ = 1 → boundedProfile u =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n ⟪n, a⟫_ℝ) ∧
      (∀ n : Space params.N, ‖n‖ = 1 → ∀ t : ℝ, ⟪n, a⟫_ℝ < t →
        ∀ᵐ x ∂lebesgue params.N, x ∈ side n t →
          boundedProfile u x ≤ boundedProfile u (reflection n t x)) := by
  obtain ⟨a, ha⟩ := original_ground_exists_common_reflection_center hu
  exact ⟨a, ha, fun n hn t ht => inward_order_of_centered_reflection
    (boundedProfile_integrable hu.isSolution.1) (boundedProfile_nonnegative u)
    (boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1) hn ht
    (ha n hn) (original_ground_bounded_oneSidedOrder hu hn t)⟩

end TfcTf000.ReflectionDirection
end
end

-- Conjectures.Tfc.Tf000.BallRadial
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# A measurable radial representative constructed from actual ball averages

Claim TfcTf000-F029. The individually quantified centered a.e. symmetries are
used in measure-preserving integral identities for each ball. Lebesgue
differentiation recovers the original function a.e. from a single sequence
of shrinking ball averages. Limsup supplies a value at every positive
radius, including exceptional radii, and the actual inward reflection
orders prove its antitonicity. No uncountable intersection of null-set
complements or an assumed radial characterization is used.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.BallRadial

open HalfspacePolarization PolarizationTransform GroundPolarization ReflectionMass
open ReflectionCenter ReflectionDirection

def shrinkingRadius (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

def ballAverage {N : ℕ} (g : Profile N) (eps : ℝ) (x : Space N) : ℝ :=
  ⨍ y in closedBall x eps, g y ∂lebesgue N

def radialLimit {N : ℕ} (g : Profile N) (a e : Space N) (r : ℝ) : ℝ :=
  limsup (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) atTop

theorem shrinkingRadius_pos (k : ℕ) : 0 < shrinkingRadius k := by
  unfold shrinkingRadius
  positivity

theorem shrinkingRadius_tendsto_zero : Tendsto shrinkingRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem reflection_preimage_closedBall {N : ℕ} (n : Space N) (t : ℝ)
    (x : Space N) (eps : ℝ) :
    reflection n t ⁻¹' closedBall x eps = closedBall (reflection n t x) eps := by
  ext z
  have hdist : ‖reflection n t z - x‖ = ‖z - reflection n t x‖ := by
    simpa only [reflection_involutive n t x] using
      reflection_sub_norm n t z (reflection n t x)
  simp only [mem_preimage, mem_closedBall, dist_eq_norm]
  rw [hdist]

theorem ballAverage_reflection {N : ℕ} {g : Profile N}
    (n : Space N) (t : ℝ) (hsym : g =ᵐ[lebesgue N] g ∘ reflection n t)
    (eps : ℝ) (x : Space N) :
    ballAverage g eps x = ballAverage g eps (reflection n t x) := by
  have hint : (∫ y in closedBall x eps, g y ∂lebesgue N) =
      ∫ y in closedBall (reflection n t x) eps, g y ∂lebesgue N := by
    calc
      _ = ∫ y in closedBall x eps, g (reflection n t y) ∂lebesgue N :=
        setIntegral_congr_ae measurableSet_closedBall (hsym.mono fun _ h _ => h)
      _ = ∫ y in reflection n t ⁻¹' closedBall (reflection n t x) eps,
          g (reflection n t y) ∂lebesgue N := by
        rw [reflection_preimage_closedBall, reflection_involutive]
      _ = _ := (reflection_measurePreserving n t).setIntegral_preimage_emb
        (reflection_measurableEmbedding n t) g _
  have hvol : (lebesgue N).real (closedBall x eps) =
      (lebesgue N).real (closedBall (reflection n t x) eps) := by
    unfold lebesgue
    exact (Measure.addHaar_real_closedBall_center volume x eps).trans
      (Measure.addHaar_real_closedBall_center volume (reflection n t x) eps).symm
  simp only [ballAverage, setAverage_eq, hvol, hint]

theorem exists_reflection_of_same_center_norm {N : ℕ} {a x y : Space N}
    (hxy : x ≠ y) (hr : ‖x - a‖ = ‖y - a‖) :
    ∃ n : Space N, ‖n‖ = 1 ∧ reflection n ⟪n, a⟫_ℝ x = y := by
  let d : Space N := x - y
  let c : ℝ := ‖d‖
  have hc : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let n : Space N := c⁻¹ • d
  have hn : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc.ne'
  have hinner : 2 * ⟪d, x - a⟫_ℝ = c ^ 2 := by
    have heq : ‖x - a‖ ^ 2 = ‖y - a‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2) hr
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at heq
    change 2 * ⟪x - y, x - a⟫_ℝ = ‖x - y‖ ^ 2
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at heq ⊢
    simp only [real_inner_comm y x, real_inner_comm a x, real_inner_comm a y] at heq ⊢
    linarith
  have hcoeff : 2 * (⟪n, x⟫_ℝ - ⟪n, a⟫_ℝ) = c := by
    have hinner' : 2 * (⟪d, x⟫_ℝ - ⟪d, a⟫_ℝ) = c ^ 2 := by
      simpa only [inner_sub_right] using hinner
    simp only [n, real_inner_smul_left]
    field_simp [hc.ne']
    nlinarith [hinner']
  refine ⟨n, hn, ?_⟩
  rw [reflection_apply hn, hcoeff]
  change x - c • (c⁻¹ • d) = y
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  dsimp [d]
  abel

theorem ballAverage_same_center_norm {N : ℕ} {g : Profile N} (a : Space N)
    (hcenter : ∀ n : Space N, ‖n‖ = 1 → g =ᵐ[lebesgue N] g ∘ reflection n ⟪n, a⟫_ℝ)
    {x y : Space N} (hr : ‖x - a‖ = ‖y - a‖) (eps : ℝ) :
    ballAverage g eps x = ballAverage g eps y := by
  by_cases hxy : x = y
  · rw [hxy]
  · obtain ⟨n, hn, hswap⟩ := exists_reflection_of_same_center_norm hxy hr
    simpa only [hswap] using ballAverage_reflection n ⟪n, a⟫_ℝ (hcenter n hn) eps x

theorem ray_center_norm {N : ℕ} (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) : ‖a + r • e - a‖ = r := by
  have hvec : a + r • e - a = r • e := by abel
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]

theorem ae_shrinking_ballAverage_tendsto {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) :
    ∀ᵐ x ∂lebesgue N,
      Tendsto (fun k : ℕ => ballAverage g (shrinkingRadius k) x) atTop (𝓝 (g x)) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : IsLocallyFiniteMeasure (lebesgue N) := by unfold lebesgue; infer_instance
  have hrad : Tendsto shrinkingRadius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨shrinkingRadius_tendsto_zero,
      Eventually.of_forall shrinkingRadius_pos⟩
  filter_upwards [(Besicovitch.vitaliFamily (lebesgue N)).ae_tendsto_average
    hg.locallyIntegrable] with x hx
  exact (hx.comp (Besicovitch.tendsto_filterAt (lebesgue N) x)).comp hrad

theorem ae_eq_radialLimit {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    (hcenter : ∀ n : Space N, ‖n‖ = 1 → g =ᵐ[lebesgue N] g ∘ reflection n ⟪n, a⟫_ℝ) :
    g =ᵐ[lebesgue N] fun x => radialLimit g a e ‖x - a‖ := by
  filter_upwards [ae_shrinking_ballAverage_tendsto hg] with x hx
  have hr : ‖x - a‖ = ‖a + ‖x - a‖ • e - a‖ :=
    (ray_center_norm a he (norm_nonneg _)).symm
  have hseq : (fun k : ℕ => ballAverage g (shrinkingRadius k) x) =
      fun k : ℕ => ballAverage g (shrinkingRadius k) (a + ‖x - a‖ • e) :=
    funext fun k => ballAverage_same_center_norm a hcenter hr _
  change g x = limsup (fun k : ℕ =>
    ballAverage g (shrinkingRadius k) (a + ‖x - a‖ • e)) atTop
  rw [← hseq]
  exact hx.limsup_eq.symm

theorem ballAverage_bounds {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N))
    (hb : ∀ᵐ x ∂lebesgue N, 0 ≤ g x ∧ g x ≤ 1) {eps : ℝ} (heps : 0 < eps)
    (x : Space N) : 0 ≤ ballAverage g eps x ∧ ballAverage g eps x ≤ 1 := by
  have hvol : 0 < lebesgue N (closedBall x eps) := by
    unfold lebesgue
    exact measure_closedBall_pos volume x heps
  have hfin : lebesgue N (closedBall x eps) < ∞ := by
    unfold lebesgue
    exact measure_closedBall_lt_top
  have hconst : IntegrableOn (fun _ : Space N => (1 : ℝ)) (closedBall x eps)
      (lebesgue N) := integrableOn_const hfin.ne
  have hle : (∫ y in closedBall x eps, g y ∂lebesgue N) ≤
      ∫ y in closedBall x eps, (1 : ℝ) ∂lebesgue N :=
    integral_mono_ae hg.integrableOn hconst (ae_restrict_of_ae (hb.mono fun _ h => h.2))
  have hnonneg : 0 ≤ ∫ y in closedBall x eps, g y ∂lebesgue N :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hb.mono fun _ h => h.1))
  constructor
  · rw [ballAverage, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hnonneg
  · rw [ballAverage, setAverage_eq, smul_eq_mul]
    calc
      _ ≤ ((lebesgue N).real (closedBall x eps))⁻¹ *
          (∫ y in closedBall x eps, (1 : ℝ) ∂lebesgue N) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = 1 := by
        have havg : (⨍ y in closedBall x eps, (1 : ℝ) ∂lebesgue N) = 1 :=
          setAverage_const hvol.ne' hfin.ne (1 : ℝ)
        rw [setAverage_eq, smul_eq_mul] at havg
        exact havg

theorem ballAverage_inward_ray_le {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    (hinward : ∀ t : ℝ, ⟪e, a⟫_ℝ < t →
      ∀ᵐ z ∂lebesgue N, z ∈ side e t → g z ≤ g (reflection e t z))
    {r s eps : ℝ} (hr : 0 ≤ r) (hrs : r < s) (heps : eps < (s - r) / 2) :
    ballAverage g eps (a + s • e) ≤ ballAverage g eps (a + r • e) := by
  let t : ℝ := ⟪e, a⟫_ℝ + (r + s) / 2
  have ht : ⟪e, a⟫_ℝ < t := by dsimp [t]; linarith
  have hswap : reflection e t (a + s • e) = a + r • e := by
    rw [reflection_apply he]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one]
    dsimp [t]
    module
  have hball : closedBall (a + s • e) eps ⊆ side e t := by
    intro z hz
    have hdist : ‖a + s • e - z‖ ≤ eps := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
    have hinner := real_inner_le_norm e (a + s • e - z)
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, one_mul, mul_one] at hinner
    change t < ⟪e, z⟫_ℝ
    dsimp [t]
    linarith
  have hrefint : Integrable (g ∘ reflection e t) (lebesgue N) :=
    ((reflection_measurePreserving e t).integrable_comp_emb
      (reflection_measurableEmbedding e t)).mpr hg
  have hrow : ∀ᵐ z ∂(lebesgue N).restrict (closedBall (a + s • e) eps),
      g z ≤ g (reflection e t z) :=
    (ae_restrict_iff' measurableSet_closedBall).mpr
      ((hinward t ht).mono fun z hz hzball => hz (hball hzball))
  have hi : (∫ z in closedBall (a + s • e) eps, g z ∂lebesgue N) ≤
      ∫ z in closedBall (a + r • e) eps, g z ∂lebesgue N := by
    calc
      _ ≤ ∫ z in closedBall (a + s • e) eps, g (reflection e t z) ∂lebesgue N :=
        integral_mono_ae hg.integrableOn hrefint.integrableOn hrow
      _ = ∫ z in reflection e t ⁻¹' closedBall (a + r • e) eps,
          g (reflection e t z) ∂lebesgue N := by
        rw [← hswap, reflection_preimage_closedBall, reflection_involutive]
      _ = _ := (reflection_measurePreserving e t).setIntegral_preimage_emb
        (reflection_measurableEmbedding e t) g _
  have hvol : (lebesgue N).real (closedBall (a + s • e) eps) =
      (lebesgue N).real (closedBall (a + r • e) eps) := by
    unfold lebesgue
    exact (Measure.addHaar_real_closedBall_center volume _ eps).trans
      (Measure.addHaar_real_closedBall_center volume _ eps).symm
  simp only [ballAverage, setAverage_eq, smul_eq_mul, hvol]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ENNReal.toReal_nonneg)

theorem radialLimit_bounds {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hb : ∀ᵐ x ∂lebesgue N, 0 ≤ g x ∧ g x ≤ 1)
    (a e : Space N) (r : ℝ) : 0 ≤ radialLimit g a e r ∧ radialLimit g a e r ≤ 1 := by
  have hbseq (k : ℕ) := ballAverage_bounds hg hb (shrinkingRadius_pos k) (a + r • e)
  have hub : atTop.IsBoundedUnder (· ≤ ·)
      (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
    isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun k : ℕ => (hbseq k).2)
  have hlb : atTop.IsBoundedUnder (· ≥ ·)
      (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun k : ℕ => (hbseq k).1)
  constructor
  · apply le_limsup_of_le hub
    intro b hb'
    obtain ⟨k, hk⟩ := hb'.exists
    exact (hbseq k).1.trans hk
  · exact limsup_le_of_le hlb.isCoboundedUnder_le
      (Eventually.of_forall fun k => (hbseq k).2)

theorem radialLimit_antitoneOn {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hb : ∀ᵐ x ∂lebesgue N, 0 ≤ g x ∧ g x ≤ 1)
    (a : Space N) {e : Space N} (he : ‖e‖ = 1)
    (hinward : ∀ t : ℝ, ⟪e, a⟫_ℝ < t →
      ∀ᵐ z ∂lebesgue N, z ∈ side e t → g z ≤ g (reflection e t z)) :
    AntitoneOn (radialLimit g a e) (Ioi 0) := by
  intro r hr s hs hrs
  rcases hrs.eq_or_lt with h | h
  · rw [h]
  · have heps : ∀ᶠ k : ℕ in atTop, shrinkingRadius k < (s - r) / 2 :=
      shrinkingRadius_tendsto_zero.eventually
        (eventually_lt_nhds (half_pos (sub_pos.mpr h)))
    have hle : (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + s • e)) ≤ᶠ[atTop]
        (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
      heps.mono fun _ heps' => ballAverage_inward_ray_le hg a he hinward hr.le h heps'
    have hub : atTop.IsBoundedUnder (· ≤ ·)
        (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + r • e)) :=
      isBoundedUnder_of_eventually_le
        (Eventually.of_forall fun k : ℕ =>
          (ballAverage_bounds hg hb (shrinkingRadius_pos k) _).2)
    have hlb : atTop.IsBoundedUnder (· ≥ ·)
        (fun k : ℕ => ballAverage g (shrinkingRadius k) (a + s • e)) :=
      isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun k : ℕ =>
          (ballAverage_bounds hg hb (shrinkingRadius_pos k) _).1)
    exact limsup_le_limsup hle hlb.isCoboundedUnder_le hub

theorem original_ground_radial_transform {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    ∃ a : Space params.N, ∃ f : ℝ → ℝ,
      AntitoneOn f (Ioi 0) ∧ (∀ r : ℝ, 0 ≤ f r ∧ f r ≤ 1) ∧
      boundedProfile u =ᵐ[lebesgue params.N] fun x => f ‖x - a‖ := by
  obtain ⟨a, hcenter, hinward⟩ := original_ground_exists_center_and_inward_order hu
  have hN : 1 ≤ params.N := hu.isAdmissible.1
  let i : Fin params.N := ⟨0, by omega⟩
  let e : Space params.N := axis i
  have he : ‖e‖ = 1 := axis_norm i
  have hg := boundedProfile_integrable hu.isSolution.1
  have hb : ∀ᵐ x ∂lebesgue params.N,
      0 ≤ boundedProfile u x ∧ boundedProfile u x ≤ 1 :=
    Eventually.of_forall fun x =>
      ⟨(boundedProfile_bounds u x).1, (boundedProfile_bounds u x).2.le⟩
  exact ⟨a, radialLimit (boundedProfile u) a e,
    radialLimit_antitoneOn hg hb a he (hinward e he),
    radialLimit_bounds hg hb a e, ae_eq_radialLimit hg a he hcenter⟩

end TfcTf000.BallRadial
end
end

end TF153Prior

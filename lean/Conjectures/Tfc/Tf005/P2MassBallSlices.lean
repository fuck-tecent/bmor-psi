import Conjectures.Tfc.Tf005.P2MassBallLayers
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Real.Sqrt

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Literal Euclidean ball-intersection slicing

This is the physical Fubini step behind DYY's cap formula. An actual
volume-preserving coordinate split gives the cross-section of two balls
as the minimum of two square-root radii. Finiteness precedes Fubini. The
result is an identity for the original Euclidean intersection measure,
not an assumed cap formula. The higher-dimensional cap derivative and
Riesz layer superposition remain separate dependencies.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.P2Mass

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

def coordinateInsert (N : ℕ) (s : ℝ) (y : Space N) : Space (N + 1) :=
  WithLp.toLp 2 (Fin.cons s (WithLp.ofLp y))

def coordinateSplit (N : ℕ) : Space (N + 1) ≃ᵐ ℝ × Space N :=
  (((MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin N → ℝ)))

theorem coordinateSplit_measurePreserving (N : ℕ) :
    MeasurePreserving (coordinateSplit N) (lebesgue (N + 1))
      ((volume : Measure ℝ).prod (lebesgue N)) := by
  unfold coordinateSplit lebesgue
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (N + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0)).trans
        ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin N)))

theorem coordinateSplit_symm_apply (N : ℕ) (s : ℝ) (y : Space N) :
    (coordinateSplit N).symm (s, y) = coordinateInsert N s y := by
  change WithLp.toLp 2 (@Fin.insertNth N (fun _ : Fin (N + 1) => ℝ)
    (0 : Fin (N + 1)) s (WithLp.ofLp y)) =
    WithLp.toLp 2 (Fin.cons s (WithLp.ofLp y))
  rw [Fin.insertNth_zero']

theorem coordinateInsert_norm_sq (N : ℕ) (s : ℝ) (y : Space N) :
    ‖coordinateInsert N s y‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  simp only [coordinateInsert, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ]

theorem coordinateInsert_sub_axis (N : ℕ) (s d : ℝ) (y : Space N) :
    coordinateInsert N s y - coordinateInsert N d 0 = coordinateInsert N (s - d) y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [coordinateInsert]

def ballSectionRadius (r R d s : ℝ) : ℝ :=
  min (Real.sqrt (r ^ 2 - s ^ 2)) (Real.sqrt (R ^ 2 - (s - d) ^ 2))

def ballCapVolume (N : ℕ) (r R d : ℝ) : ℝ :=
  (lebesgue (N + 1)).real
    (Metric.ball (0 : Space (N + 1)) r ∩
      Metric.ball (coordinateInsert N d 0) R)

theorem ballSectionRadius_nonnegative (r R d s : ℝ) : 0 ≤ ballSectionRadius r R d s :=
  le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem ball_intersection_section {N : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (d s : ℝ) :
    {y : Space N | coordinateInsert N s y ∈
      Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball (coordinateInsert N d 0) R} =
      Metric.ball (0 : Space N) (ballSectionRadius r R d s) := by
  ext y
  have hfirst : ‖coordinateInsert N s y‖ < r ↔ ‖y‖ ^ 2 < r ^ 2 - s ^ 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, coordinateInsert_norm_sq]
    constructor <;> intro h <;> linarith
  have hsecond : ‖coordinateInsert N s y - coordinateInsert N d 0‖ < R ↔
      ‖y‖ ^ 2 < R ^ 2 - (s - d) ^ 2 := by
    rw [coordinateInsert_sub_axis, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
      coordinateInsert_norm_sq]
    constructor <;> intro h <;> linarith
  simp only [mem_setOf_eq, mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
    ballSectionRadius, lt_min_iff, hfirst, hsecond, Real.lt_sqrt (norm_nonneg y)]

private theorem ball_real_mass_nonnegative {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (lebesgue N).real (Metric.ball (0 : Space N) r) = r ^ N * unitBallMass N := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · have hz : r = 0 := hr0.symm
    rw [hz, Metric.ball_eq_empty.mpr le_rfl, measureReal_empty,
      zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)), zero_mul]
  · have hv := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hrpos
    change (lebesgue N (Metric.ball 0 r)).toReal =
      r ^ N * (lebesgue N (Metric.ball 0 1)).toReal
    simpa only [finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hrpos.le _)] using congrArg ENNReal.toReal hv

/-- Genuine geometric cap volume, derived by Euclidean coordinate
Fubini. The cross-section dimension is positive; ambient dimension one
uses its separate interval calculation rather than a zero-dimensional
power formula at radius zero. -/
theorem ballCapVolume_eq_slice_integral {N : ℕ} (hN : 1 ≤ N)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (d : ℝ) :
    ballCapVolume N r R d =
      ∫ s : ℝ, ballSectionRadius r R d s ^ N * unitBallMass N := by
  let S := Metric.ball (0 : Space (N + 1)) r ∩ Metric.ball (coordinateInsert N d 0) R
  have hSm : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have hSf : lebesgue (N + 1) S ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) (lebesgue (N + 1)) :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSf)
  let e := coordinateSplit N
  have he := coordinateSplit_measurePreserving N
  have hprod : Integrable (fun z : ℝ × Space N =>
      S.indicator (fun _ => (1 : ℝ)) (e.symm z))
      ((volume : Measure ℝ).prod (lebesgue N)) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  calc
    ballCapVolume N r R d = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂lebesgue (N + 1) :=
      (integral_indicator_one hSm).symm
    _ = ∫ z : ℝ × Space N, S.indicator (fun _ => (1 : ℝ)) (e.symm z)
        ∂((volume : Measure ℝ).prod (lebesgue N)) := (he.symm.integral_comp' _).symm
    _ = ∫ s : ℝ, ∫ y, S.indicator (fun _ => (1 : ℝ))
        (coordinateInsert N s y) ∂lebesgue N := by
      rw [integral_prod _ hprod]
      simp only [e, coordinateSplit_symm_apply]
    _ = ∫ s : ℝ, ballSectionRadius r R d s ^ N * unitBallMass N := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro s
      have hset := ball_intersection_section (N := N) hr hR d s
      have heq : (fun y => S.indicator (fun _ => (1 : ℝ)) (coordinateInsert N s y)) =
          (Metric.ball (0 : Space N) (ballSectionRadius r R d s)).indicator (fun _ => 1) := by
        funext y
        have hm : coordinateInsert N s y ∈ S ↔
            y ∈ Metric.ball (0 : Space N) (ballSectionRadius r R d s) := by
          change y ∈ {y | coordinateInsert N s y ∈ S} ↔ _
          rw [hset]
        by_cases hy : coordinateInsert N s y ∈ S
        · simp only [indicator_of_mem hy, indicator_of_mem (hm.mp hy)]
        · have hyout : y ∉ Metric.ball (0 : Space N) (ballSectionRadius r R d s) :=
            fun hh => hy (hm.mpr hh)
          simp only [indicator_of_notMem hy, indicator_of_notMem hyout]
      dsimp only
      rw [heq]
      change (∫ y : Space N, (Metric.ball (0 : Space N)
        (ballSectionRadius r R d s)).indicator (1 : Space N → ℝ) y ∂lebesgue N) = _
      rw [integral_indicator_one measurableSet_ball,
        ball_real_mass_nonnegative hN (ballSectionRadius_nonnegative r R d s)]

end TfcTf000.P2Mass

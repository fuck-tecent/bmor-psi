import Conjectures.Tfc.Tf039.P2MassBallLayers
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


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
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# The genuine lens cap formula

The physical cap volume from BallSlices is split at the actual radical
plane. Translation, reflection, and dilation of the one-dimensional
slice integrals give the cap formula used in DYY (4.33). This pays the
geometric identity; no derivative or Hessian conclusion is a premise.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

def capPlane (r d : ℝ) : ℝ := (d ^ 2 + r ^ 2 - 1) / (2 * d)

def capPrimitive (N : ℕ) (a : ℝ) : ℝ :=
  ∫ y in a..1, (1 - y ^ 2) ^ ((N : ℝ) / 2)

theorem capPlane_bounds {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hlow : |r - 1| < d) (hupp : d < r + 1) :
    capPlane r d ∈ Ioo (-r) r ∧ capPlane r d - d ∈ Ioo (-1) 1 := by
  have htwod : 0 < 2 * d := mul_pos (by norm_num) hd
  have habs := abs_lt.mp hlow
  have hplus : 1 < d + r := by linarith
  have hrlt : r < d + 1 := by linarith
  have hpr : 0 < (1 - (d - r)) * (1 + (d - r)) :=
    mul_pos (by linarith) (by linarith)
  have hps : 0 < (d + r - 1) * (d + r + 1) :=
    mul_pos (by linarith) (by linarith)
  have hpd : 0 < (r - (d - 1)) * (r + (d - 1)) :=
    mul_pos (by linarith) (by linarith)
  have hpu : 0 < ((d + 1) - r) * ((d + 1) + r) :=
    mul_pos (by linarith) (by linarith)
  have hp0 : -r < capPlane r d := by
    unfold capPlane
    apply (lt_div_iff₀ htwod).mpr
    nlinarith
  have hp1 : capPlane r d < r := by
    unfold capPlane
    apply (div_lt_iff₀ htwod).mpr
    nlinarith
  have hp2 : d - 1 < capPlane r d := by
    unfold capPlane
    apply (lt_div_iff₀ htwod).mpr
    nlinarith
  have hp3 : capPlane r d < d + 1 := by
    unfold capPlane
    apply (div_lt_iff₀ htwod).mpr
    nlinarith
  exact ⟨⟨hp0, hp1⟩, ⟨by linarith, by linarith⟩⟩

theorem capPlane_difference {r d : ℝ} (hd : d ≠ 0) (s : ℝ) :
    (r ^ 2 - s ^ 2) - (1 - (s - d) ^ 2) = 2 * d * (capPlane r d - s) := by
  unfold capPlane
  field_simp
  ring

private theorem sqrt_pow_eq_rpow (N : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a ^ N = a ^ ((N : ℝ) / 2) := by
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ha]
  congr 1
  ring

private theorem slice_support {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) :
    Function.support (fun s => ballSectionRadius r 1 d s ^ N * unitBallMass N) ⊆
      Ioc (d - 1) r := by
  intro s hs
  have hne : ballSectionRadius r 1 d s ≠ 0 := by
    intro hz
    apply hs
    simp only [hz, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)),
      zero_mul]
  have hp : 0 < ballSectionRadius r 1 d s :=
    lt_of_le_of_ne (ballSectionRadius_nonnegative r 1 d s) hne.symm
  have hmin := lt_min_iff.mp hp
  have hrpos := Real.sqrt_pos.mp hmin.1
  have hdpos := Real.sqrt_pos.mp hmin.2
  have hsr : s < r := by
    by_contra hnot
    have hsnonneg := hr.le.trans (le_of_not_gt hnot)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hnot))
      (add_nonneg hsnonneg hr.le)]
  have hsd : d - 1 < s := by
    by_contra hnot
    have hsle : s - d ≤ -1 := by linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ -(s - d) - 1)
      (by linarith : 0 ≤ -(s - d) + 1)]
  exact ⟨hsd, hsr.le⟩

/-- The normalized cap primitive is derived from the actual ball
intersection volume, including the true c_(n-1) slice normalization. -/
theorem ballCapVolume_eq_capPrimitive {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    ballCapVolume N r 1 d = unitBallMass N *
      (capPrimitive N (d - capPlane r d) +
        r ^ (N + 1) * capPrimitive N (capPlane r d / r)) := by
  let p := capPlane r d
  let e : ℝ := (N : ℝ) / 2
  let phi : ℝ → ℝ := fun s => ballSectionRadius r 1 d s ^ N * unitBallMass N
  let F : ℝ → ℝ := fun y => (1 - y ^ 2) ^ e
  obtain ⟨hp, hpd⟩ := capPlane_bounds hr hd hlow hupp
  have hleft : d - 1 ≤ p := by dsimp [p]; linarith [hpd.1]
  have hright : p ≤ r := hp.2.le
  have hphicont : Continuous phi := by unfold phi ballSectionRadius; fun_prop
  have hfirstpoint : ∀ s ∈ Icc (d - 1) p, phi s = (1 - (s - d) ^ 2) ^ e * unitBallMass N := by
    intro s hs
    have hdiff := capPlane_difference (r := r) hd.ne' s
    have hcompare : 1 - (s - d) ^ 2 ≤ r ^ 2 - s ^ 2 := by
      have hm : 0 ≤ 2 * d * (p - s) :=
        mul_nonneg (mul_nonneg (by norm_num) hd.le) (sub_nonneg.mpr hs.2)
      change _ = 2 * d * (p - s) at hdiff
      linarith
    have hbase : 0 ≤ 1 - (s - d) ^ 2 := by
      have hlo : -1 ≤ s - d := by linarith [hs.1]
      have hhi : s - d ≤ 1 := by linarith [hs.2, hpd.2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 1 + (s - d))]
    dsimp [phi, ballSectionRadius]
    simp only [one_pow]
    rw [min_eq_right (Real.sqrt_le_sqrt hcompare), sqrt_pow_eq_rpow N hbase]
  have hsecondpoint : ∀ s ∈ Icc p r, phi s = (r ^ 2 - s ^ 2) ^ e * unitBallMass N := by
    intro s hs
    have hdiff := capPlane_difference (r := r) hd.ne' s
    have hcompare : r ^ 2 - s ^ 2 ≤ 1 - (s - d) ^ 2 := by
      have hm : 2 * d * (p - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hd.le)
          (sub_nonpos.mpr hs.1)
      change _ = 2 * d * (p - s) at hdiff
      linarith
    have hbase : 0 ≤ r ^ 2 - s ^ 2 := by
      have hlo : -r ≤ s := hp.1.le.trans hs.1
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith : 0 ≤ r + s)]
    dsimp [phi, ballSectionRadius]
    simp only [one_pow]
    rw [min_eq_left (Real.sqrt_le_sqrt hcompare), sqrt_pow_eq_rpow N hbase]
  have hfirst : (∫ s in (d - 1)..p, phi s) = unitBallMass N * capPrimitive N (d - p) := by
    calc
      _ = ∫ s in (d - 1)..p, F (d - s) * unitBallMass N := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hleft] at hs
        rw [hfirstpoint s hs]
        dsimp [F, e]
        congr 2
        ring
      _ = (∫ s in (d - 1)..p, F (d - s)) * unitBallMass N :=
        intervalIntegral.integral_mul_const _ _
      _ = unitBallMass N * capPrimitive N (d - p) := by
        rw [intervalIntegral.integral_comp_sub_left]
        have he : d - (d - 1) = 1 := by ring
        rw [he]
        exact mul_comm _ _
  have hpow : (r ^ 2) ^ e = r ^ N := by
    dsimp [e]
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
    have he : (2 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by ring
    rw [he, Real.rpow_natCast]
  have hsecond : (∫ s in p..r, phi s) =
      unitBallMass N * (r ^ (N + 1) * capPrimitive N (p / r)) := by
    have hpoint : ∀ s ∈ Icc p r, (r ^ 2 - s ^ 2) ^ e = r ^ N * F (s / r) := by
      intro s hs
      have hfactor : r ^ 2 - s ^ 2 = r ^ 2 * (1 - (s / r) ^ 2) := by
        field_simp
      have hbase : 0 ≤ 1 - (s / r) ^ 2 := by
        have hlo : -1 ≤ s / r := (le_div_iff₀ hr).mpr (by nlinarith [hp.1.le, hs.1])
        have hhi : s / r ≤ 1 := (div_le_iff₀ hr).mpr (by simpa only [one_mul] using hs.2)
        nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 1 + s / r)]
      rw [hfactor, Real.mul_rpow (sq_nonneg r) hbase, hpow]
    calc
      _ = ∫ s in p..r, (r ^ N * F (s / r)) * unitBallMass N := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hright] at hs
        rw [hsecondpoint s hs, hpoint s hs]
      _ = (r ^ N * (∫ s in p..r, F (s / r))) * unitBallMass N := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ = unitBallMass N * (r ^ (N + 1) * capPrimitive N (p / r)) := by
        rw [intervalIntegral.integral_comp_div _ hr.ne', smul_eq_mul,
          div_self hr.ne', pow_succ]
        dsimp only [capPrimitive, F, e]
        ring
  calc
    ballCapVolume N r 1 d = ∫ s : ℝ, phi s :=
      ballCapVolume_eq_slice_integral hN hr zero_lt_one d
    _ = ∫ s in (d - 1)..r, phi s :=
      (intervalIntegral.integral_eq_integral_of_support_subset (slice_support hN hr hd)).symm
    _ = (∫ s in (d - 1)..p, phi s) + ∫ s in p..r, phi s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hphicont.intervalIntegrable (d - 1) p)
        (hphicont.intervalIntegrable p r)).symm
    _ = unitBallMass N * (capPrimitive N (d - p) +
        r ^ (N + 1) * capPrimitive N (p / r)) := by rw [hfirst, hsecond]; ring

end TfcTf000.P2Mass
end
end

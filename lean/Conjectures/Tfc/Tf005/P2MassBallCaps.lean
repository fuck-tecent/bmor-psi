import Conjectures.Tfc.Tf005.P2MassBallSlices
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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

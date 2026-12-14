import Conjectures.Tfc.Tf006.P2FractionalConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Actual normalized extended Riesz kernel

F044 / TF006, Caffarelli--Silvestre Sections 2--3 and Cabre--Sire 3.4.
The kernel is the literal Gamma-Riesz fundamental extension, and its
height derivative yields the literal normalized dual Poisson kernel.
These finite-height rows and pointwise boundary kernel identities do not
assert extension trace limits, unit Poisson mass, fractional inversion,
weighted finite energy or a comparison theorem.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def extendedRieszKernel (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2)

def extendedRieszHeightDerivative (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * (alpha - (N : ℝ)) * y *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)

def poissonKernel (N : ℕ) (s : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  poissonConstant N s * y ^ (2 * s) *
    (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2)

def rieszExtension {N : ℕ} (alpha : ℝ) (rho : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, extendedRieszKernel N alpha (x - z) y * rho z ∂lebesgue N

theorem extendedRieszKernel_trace {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (x : Space N) : extendedRieszKernel N alpha x 0 = rieszKernel N alpha x := by
  rw [congrFun (rieszKernel_eq_norm_rpow haN) x, extendedRieszKernel]
  simp only [zero_pow two_ne_zero, add_zero]
  congr 1
  calc
    (‖x‖ ^ 2) ^ ((alpha - (N : ℝ)) / 2) =
        (‖x‖ ^ (2 : ℝ)) ^ ((alpha - (N : ℝ)) / 2) := by rw [Real.rpow_two]
    _ = ‖x‖ ^ ((2 : ℝ) * ((alpha - (N : ℝ)) / 2)) :=
      (Real.rpow_mul (norm_nonneg x) _ _).symm
    _ = ‖x‖ ^ (alpha - (N : ℝ)) := by congr 1; ring

theorem extendedRieszKernel_pos {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 < extendedRieszKernel N alpha x y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  exact mul_pos (rieszConstant_pos ha haN) (Real.rpow_pos_of_pos hb _)

theorem extendedRieszKernel_uniform_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    extendedRieszKernel N alpha x y ≤
      rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2) := by
  apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos ha haN).le
  apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy)
    (le_add_of_nonneg_left (sq_nonneg ‖x‖))
  linarith

theorem extendedRieszKernel_continuous_row (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun z => extendedRieszKernel N alpha (x - z) y) := by
  have hb : Continuous (fun z : Space N => ‖x - z‖ ^ 2 + y ^ 2) :=
    ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
  have hp := hb.rpow_const (p := (alpha - (N : ℝ)) / 2) (fun z =>
    Or.inl (show ‖x - z‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x - z‖ ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg ‖x - z‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact hp.const_mul (rieszConstant N alpha)

theorem rieszExtension_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszKernel N alpha (x - z) y * rho z)
      (lebesgue N) := by
  let B : ℝ := rieszConstant N alpha * (y ^ 2) ^ ((alpha - (N : ℝ)) / 2)
  apply (hrho.norm.const_mul B).mono'
    ((extendedRieszKernel_continuous_row N alpha x hy).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable)
  apply Eventually.of_forall
  intro z
  change ‖extendedRieszKernel N alpha (x - z) y * rho z‖ ≤ B * ‖rho z‖
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_pos (extendedRieszKernel_pos ha haN (x - z) hy)]
  exact mul_le_mul_of_nonneg_right (extendedRieszKernel_uniform_bound ha haN (x - z) hy)
    (norm_nonneg _)

/-- A kernel-level boundary identity, not a conormal or trace limit theorem.
Original consumers separately supply true finite boundary rows. -/
theorem rieszExtension_at_zero {N : ℕ} {alpha : ℝ} (haN : alpha < (N : ℝ))
    (rho : Profile N) (x : Space N) :
    rieszExtension alpha rho x 0 =
      ∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [extendedRieszKernel_trace haN]

theorem extendedRieszKernel_hasDerivAt_height (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => extendedRieszKernel N alpha x t)
      (extendedRieszHeightDerivative N alpha x y) y := by
  have hb : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hd : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2) (2 * y) y := by
    have hbase := (hasDerivAt_const y (‖x‖ ^ 2)).add ((hasDerivAt_id y).pow 2)
    change HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + t ^ 2)
      (0 + (2 : ℝ) * y ^ (1 : ℕ) * 1) y at hbase
    simpa only [pow_one, mul_one, zero_add] using hbase
  have h := (hd.rpow_const (p := (alpha - (N : ℝ)) / 2) (Or.inl hb.ne')).const_mul
    (rieszConstant N alpha)
  apply h.congr_deriv
  unfold extendedRieszHeightDerivative
  ring

theorem extendedRieszKernel_deriv_height (N : ℕ) (alpha : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    deriv (fun t => extendedRieszKernel N alpha x t) y =
      extendedRieszHeightDerivative N alpha x y :=
  (extendedRieszKernel_hasDerivAt_height N alpha x hy).deriv

theorem extendedRieszKernel_normalized_dual {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        extendedRieszHeightDerivative N (2 * s) x y =
      poissonKernel N (1 - s) x y := by
  have he : (2 * s - (N : ℝ)) / 2 - 1 = -((N : ℝ) + 2 * (1 - s)) / 2 := by ring
  have hpower : y ^ (1 - 2 * s) * y = y ^ (2 * (1 - s)) := by
    calc
      y ^ (1 - 2 * s) * y = y ^ (1 - 2 * s) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = y ^ ((1 - 2 * s) + 1) := (Real.rpow_add hy _ _).symm
      _ = y ^ (2 * (1 - s)) := by congr 1; ring
  unfold extendedRieszHeightDerivative poissonKernel
  rw [he]
  calc
    -extensionConstant s * y ^ (1 - 2 * s) *
        (rieszConstant N (2 * s) * (2 * s - (N : ℝ)) * y *
          (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2)) =
        (extensionConstant s * rieszConstant N (2 * s) * ((N : ℝ) - 2 * s)) *
          (y ^ (1 - 2 * s) * y) *
          (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2) := by ring
    _ = poissonConstant N (1 - s) * y ^ (2 * (1 - s)) *
        (‖x‖ ^ 2 + y ^ 2) ^ (-((N : ℝ) + 2 * (1 - s)) / 2) := by
      rw [riesz_extension_dual_coefficient hs hs1 hN, hpower]

end TfcTf000.P2Fractional

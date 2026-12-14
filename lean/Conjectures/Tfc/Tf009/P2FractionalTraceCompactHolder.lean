import Conjectures.Tfc.Tf009.P2FractionalRieszTrace
import Conjectures.Tfc.Tf009.P2FractionalTraceHolderBootstrap
import Conjectures.Tfc.Tf009.P2FractionalTraceWeightedIncrement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# A genuine bounded-radius comparison of Riesz kernel increments

F044 / TF006. This local estimate is used for the alpha>=1 trace branch.
It compares the actual alpha increment to a lower-exponent increment only
when both positive radii are bounded. The true Gamma ratio is retained.
Neither a globally L1 alpha>=1 increment nor original regularity is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

def traceBoundedIncrementCoefficient (N : ℕ) (alpha gamma R : ℝ) : ℝ :=
  rieszConstant N alpha / rieszConstant N gamma *
    ((alpha - (N : ℝ)) / (gamma - (N : ℝ))) *
      (R ^ (gamma - (N : ℝ))) ^
        ((alpha - (N : ℝ)) / (gamma - (N : ℝ)) - 1)

private theorem rpow_increment_le_lower_power {a p R r s : ℝ}
    (hp : p < 0) (ha : a < 0) (hpa : p < a) (hR : 0 < R)
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R) :
    ‖s ^ a - r ^ a‖ ≤
      ((a / p) * (R ^ p) ^ (a / p - 1)) * ‖s ^ p - r ^ p‖ := by
  let d : ℝ := a / p
  let b : ℝ := R ^ p
  have hd : 0 < d := div_pos_of_neg_of_neg ha hp
  have he : d * p = a := div_mul_cancel₀ _ hp.ne
  have hd1 : d < 1 := by nlinarith
  have hb : 0 < b := Real.rpow_pos_of_pos hR _
  have hrd : b ≤ r ^ p := Real.rpow_le_rpow_of_nonpos hr hrR hp.le
  have hsd : b ≤ s ^ p := Real.rpow_le_rpow_of_nonpos hs hsR hp.le
  have hD : ∀ t ∈ Ici b, HasDerivWithinAt (fun z : ℝ => z ^ d)
      (d * t ^ (d - 1)) (Ici b) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hb.trans_le ht).ne')).hasDerivWithinAt
  have hB : ∀ t ∈ Ici b, ‖d * t ^ (d - 1)‖ ≤ d * b ^ (d - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (hb.le.trans ht) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb ht (by linarith)) hd.le
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
    (convex_Ici b) hrd hsd
  have hpd : p * d = a := (mul_comm p d).trans he
  have hrpow : (r ^ p) ^ d = r ^ a := by
    rw [← Real.rpow_mul hr.le, hpd]
  have hspow : (s ^ p) ^ d = s ^ a := by
    rw [← Real.rpow_mul hs.le, hpd]
  simpa only [hrpow, hspow, d, b] using hM

/-- The comparison coefficient uses the actual fixed Gamma normalization. -/
theorem traceBoundedIncrementCoefficient_pos {N : ℕ} {alpha gamma R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hgN : gamma < (N : ℝ)) (hR : 0 < R) :
    0 < traceBoundedIncrementCoefficient N alpha gamma R := by
  unfold traceBoundedIncrementCoefficient
  exact mul_pos
    (mul_pos (div_pos (rieszConstant_pos ha haN) (rieszConstant_pos hg hgN))
      (div_pos_of_neg_of_neg (by linarith) (by linarith)))
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hR _) _)

/-- This is a bounded-radius estimate, including the actual Gamma ratio, not a false global tail bound. -/
theorem rieszKernelIncrement_bounded_by_lower_exponent {N : ℕ} {alpha gamma R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hga : gamma < alpha) (hR : 0 < R)
    {h z : Space N} (hz : z ≠ 0) (hzh : z + h ≠ 0)
    (hzR : ‖z‖ ≤ R) (hzhR : ‖z + h‖ ≤ R) :
    ‖rieszKernelIncrement N alpha h z‖ ≤
      traceBoundedIncrementCoefficient N alpha gamma R *
        ‖rieszKernelIncrement N gamma h z‖ := by
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hcA := rieszConstant_pos ha haN
  have hcG := rieszConstant_pos hg hgN
  have hM := rpow_increment_le_lower_power
    (show gamma - (N : ℝ) < 0 by linarith)
    (show alpha - (N : ℝ) < 0 by linarith)
    (show gamma - (N : ℝ) < alpha - (N : ℝ) by linarith)
    hR (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hzh) hzR hzhR
  have hA : ‖rieszKernelIncrement N alpha h z‖ = rieszConstant N alpha *
      ‖‖z + h‖ ^ (alpha - (N : ℝ)) - ‖z‖ ^ (alpha - (N : ℝ))‖ := by
    unfold rieszKernelIncrement
    rw [rieszKernel_eq_of_ne_zero N alpha hzh, rieszKernel_eq_of_ne_zero N alpha hz,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hcA.le]
  have hG : ‖rieszKernelIncrement N gamma h z‖ = rieszConstant N gamma *
      ‖‖z + h‖ ^ (gamma - (N : ℝ)) - ‖z‖ ^ (gamma - (N : ℝ))‖ := by
    unfold rieszKernelIncrement
    rw [rieszKernel_eq_of_ne_zero N gamma hzh, rieszKernel_eq_of_ne_zero N gamma hz,
      ← mul_sub, norm_mul, Real.norm_of_nonneg hcG.le]
  rw [hA, hG]
  calc
    _ ≤ rieszConstant N alpha *
        (((alpha - (N : ℝ)) / (gamma - (N : ℝ)) *
          (R ^ (gamma - (N : ℝ))) ^
            ((alpha - (N : ℝ)) / (gamma - (N : ℝ)) - 1)) *
          ‖‖z + h‖ ^ (gamma - (N : ℝ)) - ‖z‖ ^ (gamma - (N : ℝ))‖) :=
      mul_le_mul_of_nonneg_left hM hcA.le
    _ = _ := by
      unfold traceBoundedIncrementCoefficient
      field_simp [hcG.ne']
      <;> ring

end TfcTf000.P2Fractional
end
end


section

/-!
# The actual compact original density pays a positive Holder exponent at alpha>=1

F044 / TF006. True finite original potential rows are subtracted first.
Compact density restricts both distances in the bounded increment comparison.
A lower-exponent actual whole-space L1 estimate gives the local modulus.
The genuine original nonlinear relation and exterior zero density then give
a global density modulus. No Holder or C1 input is assumed of a ground.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary OriginalPositiveInverse

/-- Conditional compact-density producer; the original consumer below pays every row and support input. -/
theorem compactDensity_potential_power_bound {N : ℕ} (hN : 1 ≤ N)
    {alpha gamma R L K : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hg : 0 < gamma) (hg1 : gamma < 1) (hga : gamma < alpha)
    (hR : 0 < R) (hL : 0 ≤ L) (hK : 0 ≤ K) {rho : Profile N}
    (hbound : ∀ z, ‖rho z‖ ≤ K) (hzero : ∀ z, R ≤ ‖z‖ → rho z = 0)
    (hrow : ∀ x, Integrable (fun z => rieszKernel N alpha (x - z) * rho z) (lebesgue N))
    {x y : Space N} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    ‖(∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N) -
      (∫ z, rieszKernel N alpha (y - z) * rho z ∂lebesgue N)‖ ≤
      (K * traceBoundedIncrementCoefficient N alpha gamma (L + R) *
        traceWeightedIncrementCoefficient N gamma 0) * ‖x - y‖ ^ gamma := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hgN : gamma < (N : ℝ) := hga.trans haN
  have hLR : 0 < L + R := add_pos_of_nonneg_of_pos hL hR
  let C : ℝ := traceBoundedIncrementCoefficient N alpha gamma (L + R)
  have hC : 0 ≤ C := (traceBoundedIncrementCoefficient_pos ha haN hg hgN hLR).le
  have hW := (weightedRieszKernelIncrement_finite_bound hN hg hgN
    (show (0 : ℝ) ≤ 0 from le_rfl) (by simpa only [add_zero] using hg1)).2 (x - y)
  have hI : Integrable (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖)
      (lebesgue N) := by
    have hfun : weightedRieszKernelIncrement N gamma 0 (x - y) =
        (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖) := by
      funext v
      simp only [weightedRieszKernelIncrement, Real.rpow_zero, mul_one]
    have hI0 := hW.1
    rw [hfun] at hI0
    exact hI0
  have hB : Integrable (fun z : Space N =>
      (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) (lebesgue N) :=
    (hI.comp_sub_left y).const_mul (K * C)
  have hneqx := ae_sub_ne_zero N hN x
  have hneqy := ae_sub_ne_zero N hN y
  have hnorm : ∀ᵐ z ∂lebesgue N,
      ‖(rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)) * rho z‖ ≤
        (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ := by
    filter_upwards [hneqx, hneqy] with z hzx hzy
    by_cases hz : rho z = 0
    · rw [hz, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hK hC) (norm_nonneg _)
    · have hzR : ‖z‖ < R := lt_of_not_ge fun hn => hz (hzero z hn)
      have hxR : ‖x - z‖ ≤ L + R := (norm_sub_le x z).trans (by linarith)
      have hyR : ‖y - z‖ ≤ L + R := (norm_sub_le y z).trans (by linarith)
      have he : (y - z) + (x - y) = x - z := by abel
      have hd := rieszKernelIncrement_bounded_by_lower_exponent (h := x - y) (z := y - z) ha haN hg hga hLR hzy
        (by rwa [he]) hyR (by rwa [he])
      have hn : ‖rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)‖ ≤
          C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ := by
        simpa only [rieszKernelIncrement, he, C] using hd
      rw [norm_mul]
      calc
        _ ≤ (C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) * ‖rho z‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        _ ≤ (C * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖) * K :=
          mul_le_mul_of_nonneg_left (hbound z) (mul_nonneg hC (norm_nonneg _))
        _ = _ := by ring
  have heq : (∫ z, rieszKernel N alpha (x - z) * rho z ∂lebesgue N) -
      (∫ z, rieszKernel N alpha (y - z) * rho z ∂lebesgue N) =
      ∫ z, (rieszKernel N alpha (x - z) - rieszKernel N alpha (y - z)) * rho z ∂lebesgue N := by
    rw [← integral_sub (hrow x) (hrow y)]
    exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; ring)
  rw [heq]
  have hlow : (∫ v, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N) ≤
      traceWeightedIncrementCoefficient N gamma 0 * ‖x - y‖ ^ gamma := by
    simpa only [weightedRieszKernelIncrement, Real.rpow_zero, mul_one, add_zero] using hW.2
  calc
    _ ≤ ∫ z, (K * C) * ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le hB hnorm
    _ = (K * C) * (∫ v, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N) := by
      have hr : (∫ z : Space N, ‖rieszKernelIncrement N gamma (x - y) (y - z)‖ ∂lebesgue N) =
          ∫ v : Space N, ‖rieszKernelIncrement N gamma (x - y) v‖ ∂lebesgue N :=
        MeasureTheory.integral_sub_left_eq_self
          (fun v : Space N => ‖rieszKernelIncrement N gamma (x - y) v‖) (lebesgue N) y
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => (K * C) * t) hr
    _ ≤ (K * C) * (traceWeightedIncrementCoefficient N gamma 0 * ‖x - y‖ ^ gamma) :=
      mul_le_mul_of_nonneg_left hlow (mul_nonneg hK hC)
    _ = _ := by dsimp only [C]; ring

/-- Every original alpha>=1 ground has a true local half-power potential modulus. -/
theorem ground_potential_halfPower_on_ball {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space params.N, ‖x‖ ≤ L → ‖y‖ ≤ L →
      ‖potential params u x - potential params u y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hR : 0 < w.supportRadius := (ground_support_p_eq_two w hu hp.p_eq_two).1
  have hgN : (1 / 2 : ℝ) < (params.N : ℝ) := by linarith [hp.isAdmissible.alpha_lt_N]
  let C : ℝ := K * traceBoundedIncrementCoefficient params.N params.alpha (1 / 2) (L + w.supportRadius) *
    traceWeightedIncrementCoefficient params.N (1 / 2) 0
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hK
    (traceBoundedIncrementCoefficient_pos hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
      (by norm_num : (0 : ℝ) < 1 / 2) hgN (by linarith)).le)
    (weightedRieszKernelIncrement_finite_bound hp.1 (by norm_num : (0 : ℝ) < 1 / 2) hgN
      (show (0 : ℝ) ≤ 0 from le_rfl) (by norm_num : (1 / 2 : ℝ) + 0 < 1)).1.le
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two x,
    ground_potential_eq_plasmaDensity_convolution w hu hp.p_eq_two y]
  exact compactDensity_potential_power_bound hp.1 hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith)
    hR hL hK hbound (fun z hz => plasmaDensity_zero_exterior w hz)
    (ground_potential_row_plasmaDensity w hu hp.p_eq_two) hx hy

/-- Actual compact support and the nonlinear equation pay a global density Holder input at alpha=1 and alpha>1. -/
theorem ground_plasmaDensity_halfPower_modulus {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : 1 ≤ params.alpha) :
    HasUniformPowerModulus (plasmaDensity (params := params) w) (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  obtain ⟨L, hL, hnonlin⟩ := ground_plasmaDensity_modulus_bound hp w hu
  have hR : 0 < w.supportRadius := (ground_support_p_eq_two w hu hp.p_eq_two).1
  obtain ⟨C, hC, hpotential⟩ := ground_potential_halfPower_on_ball hp w hu ha1
    (L := w.supportRadius + 1) (by linarith)
  refine ⟨L * C + 2 * K, by positivity, fun x y => ?_⟩
  by_cases hlarge : 1 ≤ ‖x - y‖
  · calc
      _ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith [hbound x, hbound y])
      _ ≤ (2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hlarge (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith : 0 ≤ 2 * K)
      _ ≤ (L * C + 2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hsmall : ‖x - y‖ < 1 := lt_of_not_ge hlarge
    by_cases hboth : w.supportRadius ≤ ‖x‖ ∧ w.supportRadius ≤ ‖y‖
    · rw [plasmaDensity_zero_exterior w hboth.1, plasmaDensity_zero_exterior w hboth.2,
        sub_self, norm_zero]
      positivity
    · have hballs : ‖x‖ ≤ w.supportRadius + 1 ∧ ‖y‖ ≤ w.supportRadius + 1 := by
        by_cases hxR : w.supportRadius ≤ ‖x‖
        · have hyR : ‖y‖ < w.supportRadius := lt_of_not_ge fun hyR => hboth ⟨hxR, hyR⟩
          have hxnorm := norm_add_le (x - y) y
          rw [sub_add_cancel] at hxnorm
          constructor <;> linarith
        · have hxR' : ‖x‖ < w.supportRadius := lt_of_not_ge hxR
          have hynorm := norm_add_le (y - x) x
          rw [sub_add_cancel, norm_sub_rev] at hynorm
          constructor <;> linarith
      calc
        _ ≤ L * ‖potential params u x - potential params u y‖ := hnonlin x y
        _ ≤ L * (C * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpotential x y hballs.1 hballs.2) hL.le
        _ = (L * C) * ‖x - y‖ ^ (1 / 2 : ℝ) := by ring
        _ ≤ (L * C + 2 * K) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end TfcTf000.P2Fractional
end
end

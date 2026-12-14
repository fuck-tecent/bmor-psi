import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenCharFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenLFuncFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenZeroFreeFI

/-!
# Siegel-Walfisz Cancellation for Gaussian Hecke Grössencharacters (FI 1998 Stack B)

Proves uniform Siegel-Walfisz cancellation `O_{A,B}(X / (log X)^B)` for `gnorm d, |m| ≤ (log X)^A`:
1. **Weighted prime / von Mangoldt sums** `∑_{z ∈ gPrimaryBall X} Λ_G(z) χ(z) (z/|z|)^m`
   (and `4k`-harmonic `χ(z) (z/|z|)^{4k}` and prime sums `∑_{p ∈ gPrimaryPrimes X}`) whenever
   `χ ≠ 1 ∨ m ≠ 0`.
2. **Möbius sums** `∑_{z ∈ gPrimaryBall X} μ_G(z) χ(z) (z/|z|)^m` (and `4k`-harmonic wrapper)
   for ALL compatible `(χ, m)`, including the principal character `(1, 0)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

open Finset Filter Topology MeasureTheory GaussianChen Complex
open scoped BigOperators Classical FourierTransform

/-! ### Part 1: Shared Riesz-Mellin and unsmoothing helpers -/

/-- Reciprocal Riesz kernel `(1 / f s) / (s * (s + 1))` for Möbius Mellin inversion. -/
def invRiesz (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  (1 / f s) / (s * (s + 1))

/-- General Riesz kernel `g s / (s * (s + 1))`. -/
def genRiesz (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  g s / (s * (s + 1))

/-- Cauchy `iteratedDeriv` bound for `invRiesz f` on `1 ≤ z.re` from a local lower bound on `f z`
and a derivative bound on `Metric.closedBall z (rad / P^2)`. -/
lemma invRiesz_power_bound {f : ℂ → ℂ} {z : ℂ} {P c K rad : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hc : 0 < c) (hK : 0 < K) (hrad : 0 < rad) (hrad1 : rad ≤ 1 / 4)
    (hKrad : K * rad ≤ c / 2) (hz : 1 ≤ z.re)
    (hf : ∀ w ∈ Metric.closedBall z (rad / P ^ 2), AnalyticAt ℂ f w)
    (hb : ∀ w ∈ Metric.closedBall z (rad / P ^ 2), ‖deriv f w‖ ≤ K * P)
    (hl : c / P ≤ ‖f z‖) :
    ‖iteratedDeriv n (invRiesz f) z‖ ≤
      ((n.factorial : ℝ) * (32 / c) / rad ^ n) * P ^ (2 * n + 1) / (|z.im| + 2) ^ 2 := by
  have hP0 : 0 < P := by linarith only [hP]
  let r : ℝ := rad / P ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr1 : r ≤ 1 / 4 := (div_le_self hrad.le (one_le_pow₀ hP)).trans hrad1
  have hlo : ∀ w ∈ Metric.closedBall z r, (c / P) / 2 ≤ ‖f w‖ := by
    intro w hw
    have hdiff : ∀ u ∈ Metric.closedBall z r, DifferentiableAt ℂ f u := fun u hu => (hf u hu).differentiableAt
    have hlip := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le hdiff hb hw (Metric.mem_closedBall_self hr.le)
    have hdist : ‖z - w‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hMr : (K * P) * r ≤ (c / P) / 2 := by
      dsimp only [r]
      calc (K * P) * (rad / P ^ 2) = (K * rad) / P := by field_simp [hP0.ne']
        _ ≤ (c / 2) / P := div_le_div_of_nonneg_right hKrad hP0.le
        _ = (c / P) / 2 := by ring
    have htri := norm_add_le (f z - f w) (f w)
    rw [sub_add_cancel] at htri
    have hstep : ‖f z - f w‖ ≤ (c / P) / 2 := hlip.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans hMr)
    linarith only [hl, hstep, htri]
  have hne : ∀ w ∈ Metric.closedBall z r, f w ≠ 0 := fun w hw =>
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlo w hw))
  have hdiff : DiffContOnCl ℂ (invRiesz f) (Metric.ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0, hw1, _⟩ := OAI.LargePrimeGaps.near_line_denominator hz hr1 hw
    unfold invRiesz
    exact ((analyticAt_const.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  have hbnd : ∀ w ∈ Metric.sphere z r, ‖invRiesz f w‖ ≤ (32 / c) * P / (|z.im| + 2) ^ 2 := by
    intro w hw
    have hwc : w ∈ Metric.closedBall z r := Metric.sphere_subset_closedBall hw
    obtain ⟨hw0, hw1, hden⟩ := OAI.LargePrimeGaps.near_line_denominator hz hr1 hwc
    have hnorm : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.2 hw0) (norm_pos_iff.2 hw1)
    have hinv_f : 1 / ‖f w‖ ≤ 2 * P / c := by
      rw [div_le_iff₀ (norm_pos_iff.2 (hne w hwc))]
      have h1 := hlo w hwc
      have h2 : (2 * P / c) * ((c / P) / 2) = 1 := by field_simp [hc.ne', hP0.ne']
      calc (1 : ℝ) = (2 * P / c) * ((c / P) / 2) := h2.symm
        _ ≤ (2 * P / c) * ‖f w‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hden_le : 1 / (‖w‖ * ‖w + 1‖) ≤ 16 / (|z.im| + 2) ^ 2 := by
      rw [div_le_div_iff₀ hnorm (by positivity)]
      nlinarith only [hden]
    simp only [invRiesz, norm_div, norm_one, norm_mul]
    calc (1 / ‖f w‖) / (‖w‖ * ‖w + 1‖)
        = (1 / ‖f w‖) * (1 / (‖w‖ * ‖w + 1‖)) := by ring
      _ ≤ (2 * P / c) * (16 / (|z.im| + 2) ^ 2) := mul_le_mul hinv_f hden_le (by positivity) (by positivity)
      _ = (32 / c) * P / (|z.im| + 2) ^ 2 := by ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff hbnd
  refine hcauchy.trans_eq ?_
  dsimp only [r]
  rw [div_pow, ← pow_mul]
  have h1 : P ^ (2 * n + 1) = P * P ^ (2 * n) := by rw [pow_succ, mul_comm]
  rw [h1]
  field_simp [hc.ne', hrad.ne', hP0.ne']

/-- Abstract vertical-line Mellin inversion bound from a uniform `iteratedDeriv n` bound
on `1 ≤ σ ≤ 2`. -/
lemma mellinInv_bound_of_deriv_bound (F : ℂ → ℂ) (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ)
    (han : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ F s)
    (hD : ∀ k : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv k F ((σ : ℂ) + I * t)‖ ≤ D * Q * (|t| + 2) ^ (-(3 / 2 : ℝ))) :
    ∀ D : ℝ, 0 < D →
      (∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n F ((σ : ℂ) + I * t)‖ ≤ D * Q * (|t| + 2) ^ (-(3 / 2 : ℝ))) →
      ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ F (1 / x)‖ ≤
          ((2 * Real.pi) ^ n * D * (|∫ t, OAI.LargePrimeGaps.decayMajorant t| + 1)) *
            Q * x ^ σ / (Real.log x) ^ n := by
  intro D hD_pos hDn σ x hσ hσ2 hx
  let V : ℝ → ℂ := fun t => F ((σ : ℂ) + 2 * Real.pi * t * I)
  have hV_eq : V = fun t : ℝ => F ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := by
    ext t; dsimp only [V]; congr 1; ring
  have hV_an : ∀ t : ℝ, AnalyticAt ℂ F ((σ : ℂ) + (2 * Real.pi * I) * (t : ℂ)) := fun t =>
    han _ (by simp [hσ])
  have hV_cd : ContDiff ℝ ⊤ V := by rw [hV_eq]; exact OAI.LargePrimeGaps.vertical_contDiff hV_an
  have hV_id : ∀ k t, iteratedDeriv k V t =
      ((2 : ℂ) * Real.pi * I) ^ k * iteratedDeriv k F ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    intro k t
    have h1 := congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv hV_an k) t
    rw [← hV_eq] at h1
    have harg : (σ : ℂ) + (2 * Real.pi * I) * (t : ℂ) = (σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg] at h1
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h1
  have hV_bd : ∀ (k : ℕ) (Dk : ℝ), 0 < Dk →
      (∀ t : ℝ, ‖iteratedDeriv k F ((σ : ℂ) + I * t)‖ ≤ Dk * Q * (|t| + 2) ^ (-(3 / 2 : ℝ))) →
      ∀ t : ℝ, ‖iteratedDeriv k V t‖ ≤ ((2 * Real.pi) ^ k * Dk * Q) * OAI.LargePrimeGaps.decayMajorant t := by
    intro k Dk hDk hFk t
    rw [hV_id k t, norm_mul, norm_pow]
    have hc : ‖(2 : ℂ) * Real.pi * I‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    rw [hc]
    have ht : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
      dsimp only [OAI.LargePrimeGaps.decayMajorant]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
      nlinarith only [abs_nonneg t, Real.pi_gt_three]
    calc (2 * Real.pi) ^ k * ‖iteratedDeriv k F ((σ : ℂ) + I * ((2 * Real.pi * t : ℝ) : ℂ))‖
        ≤ (2 * Real.pi) ^ k * (Dk * Q * (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hFk (2 * Real.pi * t)) (by positivity)
      _ ≤ (2 * Real.pi) ^ k * (Dk * Q * OAI.LargePrimeGaps.decayMajorant t) := by gcongr
      _ = ((2 * Real.pi) ^ k * Dk * Q) * OAI.LargePrimeGaps.decayMajorant t := by ring
  have hV_int : ∀ k : ℕ, Integrable (iteratedDeriv k V) := by
    intro k
    obtain ⟨Dk, hDk, hFk⟩ := hD k
    exact OAI.LargePrimeGaps.integrable_of_decay_bound
      (hV_cd.continuous_iteratedDeriv k (by simp))
      (hV_bd k Dk hDk (hFk σ · hσ hσ2))
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hb' : (∫ t, ‖iteratedDeriv n V t‖) ≤ ((2 * Real.pi) ^ n * D * Q) * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound
      (hV_cd.continuous_iteratedDeriv n (by simp))
      (hV_bd n D hD_pos (hDn σ · hσ hσ2))
  have hf := OAI.LargePrimeGaps.fourierInv_decay hV_cd hV_int n hb' (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ F (one_div_pos.2 hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.2 hx0)]
  have heq : -(Real.log (1 / x)) = Real.log x := by simp
  rw [heq]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ V (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith only [le_abs_self J]
  calc x ^ σ * ‖𝓕⁻ V (Real.log x)‖
      ≤ x ^ σ * (((2 * Real.pi) ^ n * D * Q) * J / |Real.log x| ^ n) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (((2 * Real.pi) ^ n * D * Q) * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]; gcongr
    _ = ((2 * Real.pi) ^ n * D * (|J| + 1)) * Q * x ^ σ / (Real.log x) ^ n := by ring

/-- Aggregate-sum unsmoothing lemma for `OAI.LargePrimeGaps.weightedPrefix`. -/
lemma prefix_unsmoothing_sum {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (a : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ ≤
      (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) / h +
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ := by
  let T : ℂ := ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((x + h - (n : ℝ) : ℝ) : ℂ) * a n
  have hdiff := OAI.LargePrimeGaps.weightedPrefix_difference (x := x) hh.le a
  have hT_le : ‖T‖ ≤ h * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ := by
    rw [Finset.mul_sum]
    calc ‖T‖ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖((x + h - (n : ℝ) : ℝ) : ℂ) * a n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, h * ‖a n‖ := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hn
          have hlo : x < (n : ℝ) := by
            have hn' : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast h1
            linarith [Nat.lt_floor_add_one x]
          have hup : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hx, hh])).1 h2
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hup])]
          exact mul_le_mul_of_nonneg_right (by linarith only [hlo]) (norm_nonneg _)
  have heq : (h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n) =
      (OAI.LargePrimeGaps.weightedPrefix a (x + h) - OAI.LargePrimeGaps.weightedPrefix a x) - T := by
    linear_combination -hdiff
  have hmul : h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖ ≤
      (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) +
      h * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ := by
    calc h * ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n‖
        = ‖(h : ℂ) * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      _ = ‖(OAI.LargePrimeGaps.weightedPrefix a (x + h) - OAI.LargePrimeGaps.weightedPrefix a x) - T‖ :=
          congrArg norm heq
      _ ≤ ‖OAI.LargePrimeGaps.weightedPrefix a (x + h) - OAI.LargePrimeGaps.weightedPrefix a x‖ + ‖T‖ :=
          norm_sub_le _ _
      _ ≤ (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) +
            h * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ :=
          (add_le_add (norm_sub_le _ _) hT_le)
  have hrhs : h * ((‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix a x‖) / h +
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖) =
      (‖OAI.LargePrimeGaps.weightedPrefix a (x + h)‖ + ‖OAI.LargePrimeGaps.weightedPrefix a x‖) +
      h * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ := by field_simp [hh.ne']
  exact (mul_le_mul_iff_right₀ hh).1 (by rwa [hrhs])

/-- Annulus lattice-point bound for `gRepCount` using `gPrimaryBall_card_approx`. -/
lemma sum_gRepCount_Ioc_le {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hhx : h ≤ x) :
    ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ) ≤ h + 10 * Real.sqrt x + 17 := by
  have hfloor : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith only [hh])
  have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, (gRepCount n : ℝ) = ((gPrimaryBall N).card : ℝ) := by
    intro N
    have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hI, ← Nat.cast_sum, card_gPrimaryBall_eq_sum_gRepCount]
  have hsplit : ∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, (gRepCount n : ℝ) =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (gRepCount n : ℝ)) +
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ) := by
    have he : Finset.Ioc 0 ⌊x + h⌋₊ = Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [he, Finset.sum_union hd]
  have hdiff : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ) =
      ((gPrimaryBall ⌊x + h⌋₊).card : ℝ) - ((gPrimaryBall ⌊x⌋₊).card : ℝ) := by
    rw [← hsum_eq, ← hsum_eq]; linarith only [hsplit]
  rw [hdiff]
  have hup := (abs_le.1 (gPrimaryBall_card_approx ⌊x + h⌋₊)).2
  have hlo := (abs_le.1 (gPrimaryBall_card_approx ⌊x⌋₊)).1
  have hfl_xh : (⌊x + h⌋₊ : ℝ) ≤ x + h := Nat.floor_le (by linarith only [hx, hh])
  have hfl_x : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hfl_x_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have hsq1 : Real.sqrt (⌊x + h⌋₊ : ℝ) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (⌊x + h⌋₊ : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt (by linarith only [hfl_xh, hhx])
      _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ ≤ 2 * Real.sqrt x := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg x)
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq2 : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hfl_x_le
  have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_four]
  have hdiff_fl : (⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) ≤ h + 1 := by linarith only [hfl_xh, hfl_x]
  have hmain : (Real.pi / 4) * ((⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) ≤ h + 1 := by
    have hnn : 0 ≤ (⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
      have : (⌊x⌋₊ : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hfloor
      linarith only [this]
    nlinarith only [hpi4, hdiff_fl, hnn, Real.pi_nonneg]
  have hdist_pi : Real.pi / 4 * (⌊x + h⌋₊ : ℝ) - Real.pi / 4 * (⌊x⌋₊ : ℝ) =
      Real.pi / 4 * ((⌊x + h⌋₊ : ℝ) - (⌊x⌋₊ : ℝ)) := by ring
  linarith only [hup, hlo, hsq1, hsq2, hmain, hdist_pi, Real.sqrt_nonneg x]

/-! ### Part 2: Von Mangoldt Siegel-Walfisz for Gaussian Hecke Grössencharacters -/

private lemma gGrossenLogRiesz_bound_ne_zero (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m)) ((σ : ℂ) + I * t)‖ ≤
          D * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := gGrossenLFunctionM_strip_lower_ne_zero hε hε1
  obtain ⟨K0, hK0, hb⟩ := deriv_gGrossenLFunctionM_norm_small_power (ε := ε / 4)
    (by linarith only [hε]) (by linarith only [hε1])
  let K : ℝ := K0 * (9 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 8)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 2) / 4 := by
    have h : rad ≤ ε / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h]
  have hKrad : K * rad ≤ c / 2 := by
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 * K / c) / rad ^ n
  refine ⟨D, by dsimp only [D]; positivity, fun d hd χ m hc_comp hm σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [abs_nonneg (m : ℝ)]))
      (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t)‖ := by
    have h := hl d hd χ m hc_comp hm σ t hσ hσ2
    simpa only [X, P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gGrossenLFunctionM χ m) w‖ ≤ K * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have hw_re : 1 - (ε / 4) / 2 ≤ w.re := by linarith only [hre]
    have h := hb d hd χ m hc_comp (Or.inr hm) w hw_re
    rw [show 2 * (ε / 4) = ε / 2 by ring] at h
    have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
    have hsq : (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2 ≤ 9 * X ^ 2 := by
      have h1 : (‖w‖ + 2) ^ 2 ≤ 9 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg w, abs_nonneg t]
      have h2 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
      have h3 : (|(m : ℝ)| + 1) ^ 2 ≤ (|(m : ℝ)| + 2) ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
      have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2 = X ^ 2 := by
        dsimp only [X]; ring
      rw [← hXsq]
      calc (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2
          ≤ (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2) * (9 * (|t| + 2) ^ 2) :=
            mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h1 (by positivity) (by positivity)
        _ = 9 * (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2) := by ring
    calc ‖deriv (gGrossenLFunctionM χ m) w‖
        ≤ K0 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2) ^ (ε / 2) := h
      _ ≤ K0 * (9 * X ^ 2) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le
      _ = K * 1 * P := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast X 2,
            ← Real.rpow_mul hX0.le]
          dsimp only [K, P]; push_cast; ring_nf
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (gGrossenLFunctionM χ m) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact gGrossenLFunctionM_analyticAt hd hc_comp (Or.inr hm) (by linarith only [hre, hε1])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hK hrad hrad1 hKrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m)) ((σ : ℂ) + I * t)‖ ≤
    D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp
  rw [← ht]
  ring

private lemma gGrossenPrimeWeighted_error_bound_ne_zero (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖ ≤
          D * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  obtain ⟨Dn, hDn, hbn⟩ := gGrossenLogRiesz_bound_ne_zero n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1, by dsimp only [J]; positivity,
    fun d hd χ m hc_comp hm x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).2 hL
    linarith only [this]
  have han : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m)) s := by
    intro s hs
    have hf := gGrossenLFunctionM_analyticAt hd hc_comp (Or.inr hm) (s := s) (by linarith only [hs])
    obtain ⟨c0, _, hc0, _, hzf⟩ := gGrossenLFunctionM_zero_free_region_ne_zero (ε := 1) zero_lt_one le_rfl
    have hne : gGrossenLFunctionM χ m s ≠ 0 :=
      (hzf d hd χ m hc_comp hm s (by
        have hnn : 0 ≤ c0 * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-(1 : ℝ)) := by positivity
        linarith only [hs, hnn])).1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith only [this, hs]
    unfold OAI.LargePrimeGaps.logRiesz
    exact (hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hs0 hs1)
  have hD_all : ∀ k : ℕ, ∃ Dk : ℝ, 0 < Dk ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv k (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m)) ((σ : ℂ) + I * t)‖ ≤
        Dk * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
    intro k
    obtain ⟨Dk, hDk, hbk⟩ := gGrossenLogRiesz_bound_ne_zero k
    exact ⟨Dk, hDk, fun σ t hσ' hσ2' => hbk d hd χ m hc_comp hm σ t hσ' hσ2'⟩
  have hmellin_eq : OAI.LargePrimeGaps.rieszSum (gGrossenPrimeCoeffM χ m) x =
      mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m)) (1 / x) := by
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenPrimeCoeffM χ m)
      (LSeriesSummable_gGrossenPrimeCoeffM hd χ m (by simpa using hσ))]
    unfold mellinInv
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hre : (1 : ℝ) < (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I).re := by simpa using hσ
    have hev : gGrossenLFunctionM χ m =ᶠ[𝓝 (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I)]
        LSeries (gGrossenDirCoeffM χ m) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) ∈ {z : ℂ | (1 : ℝ) < z.re} from hre)] with z hz
      exact gGrossenLFunctionM_eq_LSeries hd hz
    unfold OAI.LargePrimeGaps.logRiesz
    rw [hev.deriv_eq, gGrossenLFunctionM_eq_LSeries hd hre,
      LSeries_gGrossenPrimeCoeffM_eq_neg_logDeriv hd hc_comp hre]
  have hmb := mellinInv_bound_of_deriv_bound (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m))
    ((((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)) (by positivity) n han hD_all
    Dn hDn (fun σ t hσ' hσ2' => hbn d hd χ m hc_comp hm σ t hσ' hσ2')
    (1 + 1 / Real.log x) x hσ.le hσ2 hx
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hmellin_eq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (OAI.LargePrimeGaps.logRiesz (gGrossenLFunctionM χ m)) (1 / x)‖
      ≤ x * (((2 * Real.pi) ^ n * Dn * (|J| + 1)) *
          (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n) :=
        mul_le_mul_of_nonneg_left hmb hx0.le
    _ = ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (n : ℝ) := Nat.le_ceil a
        gcongr

/-- **Siegel-Walfisz Theorem for Gaussian Hecke Grössencharacters (von Mangoldt weights, `m ≠ 0`)**:
holds for ALL `d ≠ 0`, ALL compatible `(χ, m)` with `m ≠ 0` (including `χ = 1` and imprimitive `χ`). -/
theorem gaussian_grossenM_siegel_walfisz_gLambda_ne_zero (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (m : ℤ), IsCompatibleGrossenChar χ m → m ≠ 0 →
          |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨D, hD, hb⟩ := gGrossenPrimeWeighted_error_bound_ne_zero (2 * A + 2 * B + 2)
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := gPsi_error 1 zero_lt_one
  have hev := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (2 * B + 2) zero_lt_one).and
    (eventually_ge_atTop (Real.exp 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 3 ⌈X0⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 45 * D + 8
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hd hd_le χ m hc_comp hm hm_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖ ≤ gPsi X := by
      calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(gLambda z : ℂ) * gGrossenCharM χ m z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ gPrimaryBall X, gLambda z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
            exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gGrossenCharM_le_one hd χ m z)
        _ = gPsi X := rfl
    have hpsiX : gPsi X ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 3 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpower, hexp1⟩ := hX0 (X : ℝ) hX_ge_X0
    rw [Real.rpow_one] at hpower
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let K : ℝ := B + 2
    let a : ℝ := 2 * A + 2 * B + 2
    let Q : ℝ := (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ K
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < K := by dsimp only [K]; linarith only [hB]
    have hapos : 0 < a := by dsimp only [a]; linarith only [hA, hB]
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ K := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hKh : L ^ K ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (show K ≤ 2 * B + 2 by dsimp only [K]; linarith only [hB])).trans hpower
    have hh1 : 1 ≤ h := (le_div_iff₀ hpK).2 (by simpa using hKh)
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hy2 : x + h ≤ 2 * x := by linarith only [hhx]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hLy2 : Real.log (x + h) ≤ 2 * L := by
      calc Real.log (x + h) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith only [hx1, hh0]) (by nlinarith only [hx2, hy2])
        _ = 2 * L := by rw [Real.log_pow]; dsimp only [L]; norm_num
    have hQ_le : Q ≤ 9 * L ^ (2 * A) := by
      have hLA : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA.le
      have h1 : (gnorm d : ℝ) + 2 ≤ 3 * L ^ A := by linarith only [hd_le, hLA]
      have h2 : |(m : ℝ)| + 2 ≤ 3 * L ^ A := by linarith only [hm_le, hLA]
      have hprod_ge1 : (1 : ℝ) ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) :=
        one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
          (by linarith [abs_nonneg (m : ℝ)])
      have hqpow : Q ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hprod_ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      calc Q ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := hqpow
        _ ≤ (3 * L ^ A) * (3 * L ^ A) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 9 * (L ^ A * L ^ A) := by ring
        _ = 9 * L ^ (2 * A) := by rw [← Real.rpow_add hL0]; congr 2; ring
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb d hd χ m hc_comp hm x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb d hd χ m hc_comp hm (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hcoeff : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖gGrossenPrimeCoeffM χ m n‖ ≤ 4 * L := by
      intro n hn
      have hn0 : 0 < (n : ℝ) := by have := (Finset.mem_Ioc.1 hn).1; exact_mod_cast (by omega : 0 < n)
      have hnx : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith only [hXpos, hh0])).1 (Finset.mem_Ioc.1 hn).2
      have h1 := norm_gGrossenPrimeCoeffM_le hd χ m n
      have h2 : Real.log (n : ℝ) ≤ 2 * L := (Real.log_le_log hn0 hnx).trans hLy2
      linarith only [h1, h2]
    have hu := OAI.LargePrimeGaps.prefix_unsmoothing hXpos.le hh0 (show 0 ≤ 4 * L by positivity)
      (gGrossenPrimeCoeffM χ m) 0 hcoeff
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero, Nat.floor_natCast] at hu
    have hsum_eq : ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z =
        ∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n := by
      rw [sum_gPrimaryBall_eq_sum_norm X (fun z => (gLambda z : ℂ) * gGrossenCharM χ m z)]
      have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hI]; rfl
    rw [hsum_eq]
    have hterm1 : (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h ≤ 45 * D * x / L ^ B := by
      have h1 : (4 * D * Q * x ^ 2 * L ^ (-a) + D * Q * x ^ 2 * L ^ (-a)) / h =
          5 * D * Q * x * (L ^ (-a) * L ^ K) := by
        dsimp only [h]; field_simp [hXpos.ne', hpK.ne']; ring
      have hpow_comb : L ^ (2 * A) * (L ^ (-a) * L ^ K) = L ^ (-B) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; dsimp only [a, K]; ring
      calc (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h
          ≤ (4 * D * Q * x ^ 2 * L ^ (-a) + D * Q * x ^ 2 * L ^ (-a)) / h :=
            div_le_div_of_nonneg_right (add_le_add hEy hEx) hh0.le
        _ = 5 * D * Q * x * (L ^ (-a) * L ^ K) := h1
        _ ≤ 5 * D * (9 * L ^ (2 * A)) * x * (L ^ (-a) * L ^ K) := by gcongr
        _ = 45 * D * x * (L ^ (2 * A) * (L ^ (-a) * L ^ K)) := by ring
        _ = 45 * D * x * L ^ (-B) := by rw [hpow_comb]
        _ = 45 * D * x / L ^ B := by rw [Real.rpow_neg hL0.le, div_eq_mul_inv]
    have hterm2 : (h + 1) * (4 * L) ≤ 8 * x / L ^ B := by
      have h1 : h + 1 ≤ 2 * h := by linarith only [hh1]
      have h2 : (2 * h) * (4 * L) = 8 * x * (L / L ^ K) := by dsimp only [h]; ring
      have hL_div : L / L ^ K ≤ 1 / L ^ B := by
        rw [div_le_div_iff₀ hpK (Real.rpow_pos_of_pos hL0 B), one_mul]
        calc L * L ^ B = L ^ (1 : ℝ) * L ^ B := by rw [Real.rpow_one]
          _ = L ^ (1 + B) := (Real.rpow_add hL0 1 B).symm
          _ ≤ L ^ K := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [K]; linarith only)
      calc (h + 1) * (4 * L) ≤ (2 * h) * (4 * L) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 8 * x * (L / L ^ K) := h2
        _ ≤ 8 * x * (1 / L ^ B) := mul_le_mul_of_nonneg_left hL_div (by positivity)
        _ = 8 * x / L ^ B := by ring
    calc ‖∑ n ∈ Finset.Ioc 0 X, gGrossenPrimeCoeffM χ m n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenPrimeCoeffM χ m) x‖) / h +
          (h + 1) * (4 * L) := hu
      _ ≤ 45 * D * x / L ^ B + 8 * x / L ^ B := add_le_add hterm1 hterm2
      _ = Cbig * x / L ^ B := by dsimp only [Cbig]; ring
      _ ≤ max Csmall Cbig * x / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- **Unified Siegel-Walfisz Theorem for Gaussian Hecke Grössencharacters (von Mangoldt weights)**:
for all `A, B > 0`, there is `C > 0` such that for all `X ≥ 2`, `d ≠ 0`, compatible `(χ, m)` with
`χ ≠ 1 ∨ m ≠ 0`, `gnorm d ≤ (log X)^A`, and `|m| ≤ (log X)^A`:
`‖∑_{z ∈ gPrimaryBall X} Λ_G(z) χ(z) (z/|z|)^m‖ ≤ C * X / (log X)^B`. -/
theorem gaussian_grossenM_siegel_walfisz_gLambda (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (m : ℤ), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
          |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ m z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hne⟩ := gaussian_grossenM_siegel_walfisz_gLambda_ne_zero A B hA hB
  obtain ⟨C2, hC2, hze⟩ := gaussian_siegel_walfisz_nonprincipal B A hB hA
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), fun X hX d hd hd_le χ m hc hnt hm_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hm : m = 0
  · subst hm
    have hχ : χ ≠ 1 := hnt.resolve_right (by simp)
    have he : IsEvenChar χ := (isCompatibleGrossenChar_zero_iff χ).1 hc
    have hcongr : ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenCharM χ 0 z =
        ∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gCharEval χ z :=
      Finset.sum_congr rfl fun z hz => by
        rw [gGrossenCharM_m_zero χ (isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1)]
    rw [hcongr]
    exact (hze X hX d hd hd_le χ he hχ).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity))
  · exact (hne X hX d hd hd_le χ m hc hm hm_le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity))

/-- **Primary-quadrant `4k`-harmonic Siegel-Walfisz Theorem (von Mangoldt weights)**:
for all `A, B > 0`, `∃ C > 0` such that for all `X ≥ 2`, `d ≠ 0`, even `χ mod d`, `k : ℤ` with
`χ ≠ 1 ∨ k ≠ 0`, `gnorm d ≤ (log X)^A`, and `|k| ≤ (log X)^A`:
`‖∑_{z ∈ gPrimaryBall X} Λ_G(z) χ(z) (z/|z|)^{4k}‖ ≤ C * X / (log X)^B`. -/
theorem gaussian_grossen_siegel_walfisz_gLambda (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (k : ℤ), IsEvenChar χ → (χ ≠ 1 ∨ k ≠ 0) →
          |(k : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenChar χ k z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossenM_siegel_walfisz_gLambda (A + 1) B (by positivity) hB
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := gPsi_error 1 zero_lt_one
  let N0 : ℕ := max 3 ⌈Real.exp 4⌉₊
  let Csmall : ℝ := (1 + Cpsi / Real.log 2) * (Real.log (N0 : ℝ)) ^ B
  refine ⟨max Csmall C1, lt_of_lt_of_le hC1 (le_max_right _ _), fun X hX d hd hd_le χ k he hnt hk_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenChar χ k z‖ ≤ gPsi X := by
      calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenChar χ k z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(gLambda z : ℂ) * gGrossenChar χ k z‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ gPrimaryBall X, gLambda z := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
            exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gGrossenChar_le_one hd χ k z)
        _ = gPsi X := rfl
    have hpsiX : gPsi X ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := by
      have h1 := (abs_le.1 (hpsi X hX)).2
      rw [Real.rpow_one] at h1
      have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have hdiv : Cpsi * (X : ℝ) / Real.log (X : ℝ) ≤ (Cpsi / Real.log 2) * (X : ℝ) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) hlog2
      linarith only [h1, hdiv]
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ gPrimaryBall X, (gLambda z : ℂ) * gGrossenChar χ k z‖
        ≤ (1 + Cpsi / Real.log 2) * (X : ℝ) := htriv.trans hpsiX
      _ = ((1 + Cpsi / Real.log 2) * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hXpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < 1 + Cpsi / Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
          exact mul_le_mul_of_nonneg_left hlog_le h1.le
      _ ≤ max Csmall C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hlog4 : 4 ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 4 ≤ (N0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈Real.exp 4⌉₊)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 4) (by linarith only [h1, h2])
    have hd_le' : (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
      hd_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog4]) (by linarith only))
    have h4k_le : |((4 * k : ℤ) : ℝ)| ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Int.cast_mul, abs_mul, show |((4 : ℤ) : ℝ)| = 4 by norm_num]
      calc 4 * |(k : ℝ)| ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul hlog4 hk_le (abs_nonneg _) (by linarith only [hlog4])
        _ = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ A := by rw [Real.rpow_one]
        _ = (Real.log (X : ℝ)) ^ (A + 1) := by rw [← Real.rpow_add hlogX_pos, add_comm]
    have hc : IsCompatibleGrossenChar χ (4 * k) := (isCompatibleGrossenChar_mul_four_iff χ k).2 he
    have hnt' : χ ≠ 1 ∨ 4 * k ≠ 0 := hnt.imp id (fun hk => mul_ne_zero (by norm_num) hk)
    exact (hsw X hX d hd hd_le' χ (4 * k) hc hnt' h4k_le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity))

/-! ### Part 3: Möbius Siegel-Walfisz for Gaussian Hecke Grössencharacters (ALL `(χ, m)`) -/

private lemma gGrossenInvRiesz_bound_ne_zero (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (invRiesz (gGrossenLFunctionM χ m)) ((σ : ℂ) + I * t)‖ ≤
          D * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (2 * ((2 * n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (2 * n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * n)
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := gGrossenLFunctionM_strip_lower_ne_zero hε hε1
  obtain ⟨K0, hK0, hb⟩ := deriv_gGrossenLFunctionM_norm_small_power (ε := ε / 4)
    (by linarith only [hε]) (by linarith only [hε1])
  let K : ℝ := K0 * (9 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 8)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 2) / 4 := by
    have h : rad ≤ ε / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h]
  have hKrad : K * rad ≤ c / 2 := by
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 / c) / rad ^ n
  refine ⟨D, by dsimp only [D]; positivity, fun d hd χ m hc_comp hm σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [abs_nonneg (m : ℝ)]))
      (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c / P ≤ ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t)‖ := by
    have h := hl d hd χ m hc_comp hm σ t hσ hσ2
    simpa only [X, P, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gGrossenLFunctionM χ m) w‖ ≤ K * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have hw_re : 1 - (ε / 4) / 2 ≤ w.re := by linarith only [hre]
    have h := hb d hd χ m hc_comp (Or.inr hm) w hw_re
    rw [show 2 * (ε / 4) = ε / 2 by ring] at h
    have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
    have hsq : (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2 ≤ 9 * X ^ 2 := by
      have h1 : (‖w‖ + 2) ^ 2 ≤ 9 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg w, abs_nonneg t]
      have h2 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
      have h3 : (|(m : ℝ)| + 1) ^ 2 ≤ (|(m : ℝ)| + 2) ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
      have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2 = X ^ 2 := by
        dsimp only [X]; ring
      rw [← hXsq]
      calc (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2
          ≤ (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2) * (9 * (|t| + 2) ^ 2) :=
            mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h1 (by positivity) (by positivity)
        _ = 9 * (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2) := by ring
    calc ‖deriv (gGrossenLFunctionM χ m) w‖
        ≤ K0 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2) ^ (ε / 2) := h
      _ ≤ K0 * (9 * X ^ 2) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le
      _ = K * P := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast X 2,
            ← Real.rpow_mul hX0.le]
          dsimp only [K, P]; push_cast; ring_nf
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (gGrossenLFunctionM χ m) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact gGrossenLFunctionM_analyticAt hd hc_comp (Or.inr hm) (by linarith only [hre, hε1])
  have hh := invRiesz_power_bound n hP1 hc hK hrad hrad1 hKrad (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 1 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp
  have hpow : P ^ (2 * n + 1) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (invRiesz (gGrossenLFunctionM χ m)) ((σ : ℂ) + I * t)‖ ≤
    D * P ^ (2 * n + 1) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp
  rw [← ht]
  ring

private lemma gInvRiesz_bound_nonprincipal (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (invRiesz (gLFunction χ)) ((σ : ℂ) + I * t)‖ ≤
          D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (2 * ((2 * n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]; rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (2 * n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * n)
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := gLFunction_strip_lower_all hε hε1
  obtain ⟨K0, hK0, hb⟩ := deriv_gLFunction_norm_small_power (ε := ε / 4)
    (by linarith only [hε]) (by linarith only [hε1])
  let K : ℝ := K0 * (9 : ℝ) ^ (ε / 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 8)) (c / (2 * K))
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ (ε / 2) / 4 := by
    have h : rad ≤ ε / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [h]
  have hKrad : K * rad ≤ c / 2 := by
    calc K * rad ≤ K * (c / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c / 2 := by field_simp [hK.ne']
  let D : ℝ := (n.factorial : ℝ) * (32 / c) / rad ^ n
  refine ⟨D, by dsimp only [D]; positivity, fun d hd χ he hχ σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
      (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c / P ≤ ‖gLFunction χ ((σ : ℂ) + I * t)‖ := by
    have h := hl d hd χ he hχ σ t hσ hσ2
    simpa only [X, P, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (gLFunction χ) w‖ ≤ K * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    have hw_re : 1 - (ε / 4) / 2 ≤ w.re := by linarith only [hre]
    have h := hb d hd χ he hχ w hw_re
    rw [show 2 * (ε / 4) = ε / 2 by ring] at h
    have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
    have hsq : (gnorm d : ℝ) * (‖w‖ + 2) ^ 2 ≤ 9 * X ^ 2 := by
      have h1 : (‖w‖ + 2) ^ 2 ≤ 9 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg w, abs_nonneg t]
      have h2 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
      have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|t| + 2) ^ 2 = X ^ 2 := by dsimp only [X]; ring
      rw [← hXsq]
      calc (gnorm d : ℝ) * (‖w‖ + 2) ^ 2
          ≤ ((gnorm d : ℝ) + 2) ^ 2 * (9 * (|t| + 2) ^ 2) := mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = 9 * (((gnorm d : ℝ) + 2) ^ 2 * (|t| + 2) ^ 2) := by ring
    calc ‖deriv (gLFunction χ) w‖
        ≤ K0 * ((gnorm d : ℝ) * (‖w‖ + 2) ^ 2) ^ (ε / 2) := h
      _ ≤ K0 * (9 * X ^ 2) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le
      _ = K * P := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast X 2,
            ← Real.rpow_mul hX0.le]
          dsimp only [K, P]; push_cast; ring_nf
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2), AnalyticAt ℂ (gLFunction χ) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hradε hw
    exact gLFunction_analyticAt hd he hχ (by linarith only [hre, hε1])
  have hh := invRiesz_power_bound n hP1 hc hK hrad hrad1 hKrad (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 1 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp
  have hpow : P ^ (2 * n + 1) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (invRiesz (gLFunction χ)) ((σ : ℂ) + I * t)‖ ≤
    D * P ^ (2 * n + 1) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp
  rw [← ht]
  ring

private lemma chi4_isPrimitive : chi4.IsPrimitive := by
  change chi4.conductor = 4
  have hdvd : chi4.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level chi4
  have hpos : 0 < chi4.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hle : chi4.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : chi4.conductor ≠ 1 := by
    intro h1
    have hfac := chi4.factorsThrough_conductor
    rw [h1] at hfac
    obtain ⟨hd1, ψ, hψ⟩ := hfac
    have hψ1 : ψ = 1 := by
      ext u
      have hu : u = 1 := Subsingleton.elim u 1
      rw [hu]; simp
    apply chi4_ne_one
    rw [hψ, hψ1, map_one]
  have hne2 : chi4.conductor ≠ 2 := by
    intro h2
    have hfac := chi4.factorsThrough_conductor
    rw [h2] at hfac
    obtain ⟨hd2, ψ, hψ⟩ := hfac
    have hψ1 : ψ = 1 := by
      ext u
      have hu : u = 1 := by
        apply Units.ext
        have : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
        exact this u.val u.isUnit
      rw [hu]; simp
    apply chi4_ne_one
    rw [hψ, hψ1, map_one]
  have hne3 : chi4.conductor ≠ 3 := by intro h3; rw [h3] at hdvd; norm_num at hdvd
  omega

/-- `iteratedDeriv n` bound for `genRiesz (gPrincipalInvL d)` on `1 ≤ σ ≤ 2` (for `(χ, m) = (1, 0)`). -/
private lemma gPrincipalInvRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (genRiesz (gPrincipalInvL d)) ((σ : ℂ) + I * t)‖ ≤
        D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (2 * ((2 * n + 3 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn : (3 : ℝ) ≤ (2 * n + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ 2 * n + 3)
    linarith only [hn]
  have hε1 : ε ≤ 1 := by linarith only [hε_half]
  obtain ⟨cz, hcz, hzl⟩ := poleRemovedL_one_strip_lower hε hε1
  obtain ⟨Kz0, hKz0, hzd⟩ := deriv_poleRemovedL_one_small_power (ε := ε / 2)
    (by linarith only [hε]) (by linarith only [hε_half])
  obtain ⟨cc, hcc, hcl⟩ := OAI.LargePrimeGaps.nonprincipal_strip_lower hε hε1
  obtain ⟨Kc0, hKc0, hcd⟩ := OAI.LargePrimeGaps.LFunction_deriv_norm_small_power (ε := ε / 2)
    (by linarith only [hε]) (by linarith only [hε_half])
  obtain ⟨ce, hce, hel⟩ := norm_gEulerFactor_lower_rpow (ε := ε) hε
  let Kz : ℝ := Kz0 * (3 : ℝ) ^ (ε + 1)
  let Kc : ℝ := Kc0 * (6 * 3 : ℝ) ^ ε
  let cc' : ℝ := cc * (6 : ℝ) ^ (-ε)
  have hKz : 0 < Kz := by dsimp only [Kz]; positivity
  have hKc : 0 < Kc := by dsimp only [Kc]; positivity
  have hcc' : 0 < cc' := by dsimp only [cc']; positivity
  let rad : ℝ := min (min (1 / 4 : ℝ) (ε / 16)) (min (cz / (2 * Kz)) (cc' / (2 * Kc)))
  have hrad : 0 < rad := by dsimp only [rad]; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hradε : rad ≤ ε / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hKz_rad : Kz * rad ≤ cz / 2 := by
    have h : rad ≤ cz / (2 * Kz) := (min_le_right _ _).trans (min_le_left _ _)
    calc Kz * rad ≤ Kz * (cz / (2 * Kz)) := mul_le_mul_of_nonneg_left h hKz.le
      _ = cz / 2 := by field_simp [hKz.ne']
  have hKc_rad : Kc * rad ≤ cc' / 2 := by
    have h : rad ≤ cc' / (2 * Kc) := (min_le_right _ _).trans (min_le_right _ _)
    calc Kc * rad ≤ Kc * (cc' / (2 * Kc)) := mul_le_mul_of_nonneg_left h hKc.le
      _ = cc' / 2 := by field_simp [hKc.ne']
  let Mconst : ℝ := (6 / cz) * (2 / cc') * (1 / ce) * 16
  let D : ℝ := (n.factorial : ℝ) * Mconst / rad ^ n
  refine ⟨D, by dsimp only [D, Mconst]; positivity, fun d hd σ t hσ hσ2 => ?_⟩
  let z : ℂ := (σ : ℂ) + I * t
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  let Pt : ℝ := (|t| + 2) ^ ε
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]) (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hP0 : 0 < P := by linarith only [hP1]
  have hPt_le : Pt ≤ P := by
    dsimp only [Pt, P, X]
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
  let r : ℝ := rad / P ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr1 : r ≤ 1 / 4 := (div_le_self hrad.le (one_le_pow₀ hP1)).trans hrad1
  -- Lower bound for poleRemovedL 1 on closedBall z r
  have hz_low : ∀ w ∈ Metric.closedBall z r, (cz / 2) * (|t| + 2) / P ≤
      ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖ := by
    intro w hw
    have hz_at := hzl σ t hσ hσ2
    have hlow_z : cz * (|t| + 2) / P ≤ ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z‖ := by
      have h1 : (|t| + 2) ^ (-ε) = Pt⁻¹ := Real.rpow_neg (by positivity) ε
      have hinv : P⁻¹ ≤ Pt⁻¹ := inv_anti₀ (by dsimp only [Pt]; positivity) hPt_le
      calc cz * (|t| + 2) / P = cz * (|t| + 2) * P⁻¹ := div_eq_mul_inv _ _
        _ ≤ cz * (|t| + 2) * Pt⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = cz * (|t| + 2) * (|t| + 2) ^ (-ε) := by rw [h1]
        _ ≤ ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z‖ := hz_at
    have hder_z : ∀ u ∈ Metric.closedBall z r,
        ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) u‖ ≤ Kz * (|t| + 2) * P := by
      intro u hu
      obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1
        (show rad ≤ (ε / 2) / 4 by linarith only [hradε, hε]) hu
      have hu_re : 1 - (ε / 2) / 4 ≤ u.re := by linarith only [hre]
      have h1 := hzd u hu_re
      rw [show 2 * (ε / 2) + 1 = ε + 1 by ring] at h1
      calc ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) u‖
          ≤ Kz0 * (‖u‖ + 2) ^ (ε + 1) := h1
        _ ≤ Kz0 * (3 * (|t| + 2)) ^ (ε + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnorm (by positivity)) hKz0.le
        _ = Kz * (|t| + 2) ^ (ε + 1) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp only [Kz]; ring
        _ = Kz * (|t| + 2) * Pt := by
            rw [Real.rpow_add (by positivity : 0 < |t| + 2), Real.rpow_one]; dsimp only [Pt]; ring
        _ ≤ Kz * (|t| + 2) * P := mul_le_mul_of_nonneg_left hPt_le (by positivity)
    have hlip := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (OAI.LargePrimeGaps.poleRemovedL_differentiable 1).differentiableAt) hder_z hw
      (Metric.mem_closedBall_self hr.le)
    have hdist : ‖z - w‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hstep : ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z -
        OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖ ≤ (cz / 2) * (|t| + 2) / P := by
      calc ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z -
              OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖
          ≤ (Kz * (|t| + 2) * P) * r := hlip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (Kz * rad) * (|t| + 2) / P := by dsimp only [r]; field_simp [hP0.ne']
        _ ≤ (cz / 2) * (|t| + 2) / P := by gcongr
    have htri := norm_add_le
      (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z -
        OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w)
      (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w)
    rw [sub_add_cancel] at htri
    have hhalf : cz * (|t| + 2) / P = (cz / 2) * (|t| + 2) / P + (cz / 2) * (|t| + 2) / P := by ring
    linarith only [hlow_z, hstep, htri, hhalf]
  -- Lower bound for chi4.LFunction on closedBall z r
  have hc_low : ∀ w ∈ Metric.closedBall z r, (cc' / 2) / P ≤ ‖chi4.LFunction w‖ := by
    intro w hw
    have hprim4 : chi4.IsPrimitive := chi4_isPrimitive
    have hcl_at := hcl 4 chi4 hprim4 chi4_ne_one σ t hσ hσ2
    have hlow_z : cc' / P ≤ ‖chi4.LFunction z‖ := by
      have h6 : (((4 : ℕ) : ℝ) + 2) * (|t| + 2) = 6 * (|t| + 2) := by norm_num
      rw [h6, Real.mul_rpow (by norm_num) (by positivity)] at hcl_at
      have h1 : (|t| + 2) ^ (-ε) = Pt⁻¹ := Real.rpow_neg (by positivity) ε
      have hinv : P⁻¹ ≤ Pt⁻¹ := inv_anti₀ (by dsimp only [Pt]; positivity) hPt_le
      calc cc' / P = cc' * P⁻¹ := div_eq_mul_inv _ _
        _ ≤ cc' * Pt⁻¹ := mul_le_mul_of_nonneg_left hinv hcc'.le
        _ = cc * ((6 : ℝ) ^ (-ε) * (|t| + 2) ^ (-ε)) := by dsimp only [cc']; rw [h1]; ring
        _ ≤ ‖chi4.LFunction z‖ := hcl_at
    have hder_c : ∀ u ∈ Metric.closedBall z r, ‖deriv chi4.LFunction u‖ ≤ Kc * P := by
      intro u hu
      obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1
        (show rad ≤ (ε / 2) / 4 by linarith only [hradε, hε]) hu
      have hu_re : 1 - (ε / 2) / 2 ≤ u.re := by linarith only [hre, hε]
      have h1 := hcd 4 chi4 chi4_ne_one u hu_re
      rw [show 2 * (ε / 2) = ε by ring] at h1
      have h6 : (((4 : ℕ) : ℝ) + 2) * (‖u‖ + 2) ≤ (6 * 3) * (|t| + 2) := by
        have h4 : ((4 : ℕ) : ℝ) + 2 = 6 := by norm_num
        rw [h4]; linarith only [hnorm]
      calc ‖deriv chi4.LFunction u‖
          ≤ Kc0 * ((((4 : ℕ) : ℝ) + 2) * (‖u‖ + 2)) ^ ε := h1
        _ ≤ Kc0 * ((6 * 3) * (|t| + 2)) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h6 hε.le) hKc0.le
        _ = Kc * Pt := by rw [Real.mul_rpow (by norm_num) (by positivity)]; dsimp only [Kc, Pt]; ring
        _ ≤ Kc * P := mul_le_mul_of_nonneg_left hPt_le hKc.le
    have hlip := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (DirichletCharacter.differentiable_LFunction chi4_ne_one).differentiableAt) hder_c hw
      (Metric.mem_closedBall_self hr.le)
    have hdist : ‖z - w‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hstep : ‖chi4.LFunction z - chi4.LFunction w‖ ≤ (cc' / 2) / P := by
      calc ‖chi4.LFunction z - chi4.LFunction w‖
          ≤ (Kc * P) * r := hlip.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ = (Kc * rad) / P := by dsimp only [r]; field_simp [hP0.ne']
        _ ≤ (cc' / 2) / P := div_le_div_of_nonneg_right hKc_rad hP0.le
    have htri := norm_add_le (chi4.LFunction z - chi4.LFunction w) (chi4.LFunction w)
    rw [sub_add_cancel] at htri
    have hhalf : cc' / P = (cc' / 2) / P + (cc' / 2) / P := by ring
    linarith only [hlow_z, hstep, htri, hhalf]
  -- Lower bound for gEulerFactor d on closedBall z r (Re(w) ≥ 3/4)
  have he_low : ∀ w ∈ Metric.closedBall z r, ce / P ≤ ‖gEulerFactor d w‖ := by
    intro w hw
    have hw_re : 3 / 4 ≤ w.re := by
      have hdist : ‖w - z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      have h := Complex.re_le_norm (z - w)
      rw [Complex.sub_re, norm_sub_rev] at h
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at h
      linarith only [h, hdist, hr1, hσ]
    have h1 := hel d hd (fun _ => 1) (fun _ => by simp) w hw_re
    simp only [one_mul] at h1
    rw [gEulerFactor, norm_prod]
    have hX_ge : (gnorm d : ℝ) + 2 ≤ X :=
      le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])
    have hpow : X ^ (-ε) ≤ ((gnorm d : ℝ) + 2) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX_ge (by linarith only [hε])
    calc ce / P = ce * X ^ (-ε) := by dsimp only [P]; rw [Real.rpow_neg hX0.le, div_eq_mul_inv]
      _ ≤ ce * ((gnorm d : ℝ) + 2) ^ (-ε) := mul_le_mul_of_nonneg_left hpow hce.le
      _ ≤ ∏ p ∈ gPrimeFactors d, ‖(1 : ℂ) - (gnorm p : ℂ) ^ (-w)‖ := h1
  -- Analyticity and sphere bound for genRiesz (gPrincipalInvL d) on closedBall z r
  have hdiff : DiffContOnCl ℂ (genRiesz (gPrincipalInvL d)) (Metric.ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0, hw1, _⟩ := OAI.LargePrimeGaps.near_line_denominator (by simpa [z] using hσ) hr1 hw
    have h1ne : OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hz_low w hw))
    have h2ne : chi4.LFunction w ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hc_low w hw))
    have h3ne : gEulerFactor d w ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (he_low w hw))
    have han_p : AnalyticAt ℂ (gPrincipalInvL d) w := by
      unfold gPrincipalInvL
      exact (((analyticAt_id.sub analyticAt_const).div
        ((OAI.LargePrimeGaps.poleRemovedL_differentiable 1).analyticAt w) h1ne).mul
        (((DirichletCharacter.differentiable_LFunction chi4_ne_one).analyticAt w).inv h2ne)).mul
        ((gEulerFactor_analyticAt d w).inv h3ne)
    unfold genRiesz
    exact (han_p.div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hw0 hw1)).differentiableWithinAt
  have hbnd : ∀ w ∈ Metric.sphere z r,
      ‖genRiesz (gPrincipalInvL d) w‖ ≤ Mconst * P ^ 3 / (|t| + 2) ^ 2 := by
    intro w hw
    have hwc : w ∈ Metric.closedBall z r := Metric.sphere_subset_closedBall hw
    obtain ⟨hw0, hw1, hden⟩ := OAI.LargePrimeGaps.near_line_denominator (by simpa [z] using hσ) hr1 hwc
    obtain ⟨_, hnorm_w⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1
      (show rad ≤ (ε / 2) / 4 by linarith only [hradε, hε]) hwc
    have hw1_le : ‖w - 1‖ ≤ 3 * (|t| + 2) := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ + 1 := by simp
        _ ≤ 3 * (|t| + 2) := by linarith only [hnorm_w]
    have h1 : ‖(w - 1) / OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖ ≤ (6 / cz) * P := by
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) (hz_low w hwc))]
      calc ‖w - 1‖ ≤ 3 * (|t| + 2) := hw1_le
        _ = ((6 / cz) * P) * ((cz / 2) * (|t| + 2) / P) := by field_simp [hcz.ne', hP0.ne']; ring
        _ ≤ ((6 / cz) * P) * ‖OAI.LargePrimeGaps.poleRemovedL 1 w‖ :=
            mul_le_mul_of_nonneg_left (hz_low w hwc) (by positivity)
    have h2 : ‖(chi4.LFunction w)⁻¹‖ ≤ (2 / cc') * P := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) (hc_low w hwc))]
      calc (1 : ℝ) = ((2 / cc') * P) * ((cc' / 2) / P) := by field_simp [hcc'.ne', hP0.ne']
        _ ≤ ((2 / cc') * P) * ‖chi4.LFunction w‖ := mul_le_mul_of_nonneg_left (hc_low w hwc) (by positivity)
    have h3 : ‖(gEulerFactor d w)⁻¹‖ ≤ (1 / ce) * P := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) (he_low w hwc))]
      calc (1 : ℝ) = ((1 / ce) * P) * (ce / P) := by field_simp [hce.ne', hP0.ne']
        _ ≤ ((1 / ce) * P) * ‖gEulerFactor d w‖ := mul_le_mul_of_nonneg_left (he_low w hwc) (by positivity)
    have hden_le : 1 / (‖w‖ * ‖w + 1‖) ≤ 16 / (|t| + 2) ^ 2 := by
      have hnorm : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.2 hw0) (norm_pos_iff.2 hw1)
      have hz_im : z.im = t := by simp [z]
      rw [hz_im] at hden
      rw [div_le_div_iff₀ hnorm (by positivity)]
      nlinarith only [hden]
    simp only [genRiesz, gPrincipalInvL, norm_div, norm_mul]
    calc ‖w - 1‖ / ‖OAI.LargePrimeGaps.poleRemovedL 1 w‖ * ‖(chi4.LFunction w)⁻¹‖ *
            ‖(gEulerFactor d w)⁻¹‖ / (‖w‖ * ‖w + 1‖)
        = (‖(w - 1) / OAI.LargePrimeGaps.poleRemovedL 1 w‖ * ‖(chi4.LFunction w)⁻¹‖ *
            ‖(gEulerFactor d w)⁻¹‖) * (1 / (‖w‖ * ‖w + 1‖)) := by rw [norm_div]; ring
      _ ≤ (((6 / cz) * P) * ((2 / cc') * P) * ((1 / ce) * P)) * (16 / (|t| + 2) ^ 2) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
            (norm_nonneg _) (by positivity)) hden_le (by positivity) (by positivity)
      _ = Mconst * P ^ 3 / (|t| + 2) ^ 2 := by dsimp only [Mconst]; ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff hbnd
  have he_eq : ε * ((2 * n + 3 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp
  have hpow : P ^ (2 * n + 3) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  refine hcauchy.trans_eq ?_
  have hcomb : (n.factorial : ℝ) * (Mconst * P ^ 3 / (|t| + 2) ^ 2) / r ^ n =
      D * P ^ (2 * n + 3) / (|t| + 2) ^ 2 := by
    dsimp only [r, D]
    rw [div_pow, ← pow_mul]
    have hp : P ^ (2 * n + 3) = P ^ 3 * P ^ (2 * n) := by rw [← pow_add, add_comm]
    rw [hp]
    field_simp [hrad.ne', hP0.ne']
  rw [hcomb, hpow]
  dsimp only [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp
  rw [← ht]
  ring

private lemma mellinInv_congr_eq {σ x : ℝ} {F G : ℂ → ℂ}
    (h : ∀ y : ℝ, F ((σ : ℂ) + (y : ℂ) * I) = G ((σ : ℂ) + (y : ℂ) * I)) :
    mellinInv σ F x = mellinInv σ G x := by
  unfold mellinInv
  refine congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [h y]

private lemma gMuWeighted_error_bound_ne_zero (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) x‖ ≤
          D * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  obtain ⟨Dn, hDn, hbn⟩ := gGrossenInvRiesz_bound_ne_zero n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1, by dsimp only [J]; positivity,
    fun d hd χ m hc_comp hm x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by linarith only [(div_le_one hlog).2 hL]
  have han : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ (invRiesz (gGrossenLFunctionM χ m)) s := by
    intro s hs
    have hf := gGrossenLFunctionM_analyticAt hd hc_comp (Or.inr hm) (s := s) (by linarith only [hs])
    obtain ⟨c0, _, hc0, _, hzf⟩ := gGrossenLFunctionM_zero_free_region_ne_zero (ε := 1) zero_lt_one le_rfl
    have hne : gGrossenLFunctionM χ m s ≠ 0 :=
      (hzf d hd χ m hc_comp hm s (by
        have hnn : 0 ≤ c0 * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-(1 : ℝ)) := by positivity
        linarith only [hs, hnn])).1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith only [this, hs]
    exact (analyticAt_const.div hf hne).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1)
  have hD_all : ∀ k : ℕ, ∃ Dk : ℝ, 0 < Dk ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv k (invRiesz (gGrossenLFunctionM χ m)) ((σ : ℂ) + I * t)‖ ≤
        Dk * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
    intro k
    obtain ⟨Dk, hDk, hbk⟩ := gGrossenInvRiesz_bound_ne_zero k
    exact ⟨Dk, hDk, fun σ t hσ' hσ2' => hbk d hd χ m hc_comp hm σ t hσ' hσ2'⟩
  have hreq : OAI.LargePrimeGaps.rieszSum (gGrossenMuCoeffM χ m) x =
      mellinInv (1 + 1 / Real.log x) (invRiesz (gGrossenLFunctionM χ m)) (1 / x) := by
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenMuCoeffM χ m)
      (LSeriesSummable_gGrossenMuCoeffM hd χ m (by simpa using hσ))]
    refine mellinInv_congr_eq fun t => ?_
    have hre : (1 : ℝ) < (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I).re := by simpa using hσ
    unfold invRiesz
    rw [gGrossenLFunctionM_eq_LSeries hd hre, LSeries_gGrossenMuCoeffM_eq_inv hd hc_comp hre, inv_eq_one_div]
  have hmb := mellinInv_bound_of_deriv_bound (invRiesz (gGrossenLFunctionM χ m))
    ((((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)) (by positivity) n han hD_all
    Dn hDn (fun σ t hσ' hσ2' => hbn d hd χ m hc_comp hm σ t hσ' hσ2')
    (1 + 1 / Real.log x) x hσ.le hσ2 hx
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hreq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (invRiesz (gGrossenLFunctionM χ m)) (1 / x)‖
      ≤ x * (((2 * Real.pi) ^ n * Dn * (|J| + 1)) *
          (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n) := mul_le_mul_of_nonneg_left hmb hx0.le
    _ = ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (n : ℝ) := Nat.le_ceil a; gcongr

private lemma gMuWeighted_error_bound_nonprincipal (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → χ ≠ 1 → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ 0) x‖ ≤
          D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  obtain ⟨Dn, hDn, hbn⟩ := gInvRiesz_bound_nonprincipal n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1, by dsimp only [J]; positivity,
    fun d hd χ he hχ x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by linarith only [(div_le_one hlog).2 hL]
  have hc_comp : IsCompatibleGrossenChar χ 0 := (isCompatibleGrossenChar_zero_iff χ).2 he
  have han : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ (invRiesz (gLFunction χ)) s := by
    intro s hs
    have hf := gLFunction_analyticAt hd he hχ (s := s) (by linarith only [hs])
    obtain ⟨c0, _, hc0, _, hzf⟩ := gLFunction_zero_free_region_all (ε := 1) zero_lt_one le_rfl
    have hne : gLFunction χ s ≠ 0 :=
      (hzf d hd χ he hχ s (by
        have hnn : 0 ≤ c0 * (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-(1 : ℝ)) := by positivity
        linarith only [hs, hnn])).1
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith only [this, hs]
    exact (analyticAt_const.div hf hne).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1)
  have hD_all : ∀ k : ℕ, ∃ Dk : ℝ, 0 < Dk ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv k (invRiesz (gLFunction χ)) ((σ : ℂ) + I * t)‖ ≤
        Dk * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
    intro k
    obtain ⟨Dk, hDk, hbk⟩ := gInvRiesz_bound_nonprincipal k
    exact ⟨Dk, hDk, fun σ t hσ' hσ2' => hbk d hd χ he hχ σ t hσ' hσ2'⟩
  have hreq : OAI.LargePrimeGaps.rieszSum (gGrossenMuCoeffM χ 0) x =
      mellinInv (1 + 1 / Real.log x) (invRiesz (gLFunction χ)) (1 / x) := by
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenMuCoeffM χ 0)
      (LSeriesSummable_gGrossenMuCoeffM hd χ 0 (by simpa using hσ))]
    refine mellinInv_congr_eq fun t => ?_
    have hre : (1 : ℝ) < (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I).re := by simpa using hσ
    unfold invRiesz
    rw [gLFunction_eq_LSeries hd hre,
      show LSeries (gGrossenMuCoeffM χ 0) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I) =
        (LSeries (gDirCoeff χ) (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I))⁻¹ from by
          rw [LSeries_gGrossenMuCoeffM_eq_inv hd hc_comp hre,
            show gGrossenDirCoeffM χ 0 = gDirCoeff χ from funext (gGrossenDirCoeffM_m_zero χ)],
      inv_eq_one_div]
  have hmb := mellinInv_bound_of_deriv_bound (invRiesz (gLFunction χ))
    (((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ)) (by positivity) n han hD_all
    Dn hDn (fun σ t hσ' hσ2' => hbn d hd χ he hχ σ t hσ' hσ2')
    (1 + 1 / Real.log x) x hσ.le hσ2 hx
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hreq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (invRiesz (gLFunction χ)) (1 / x)‖
      ≤ x * (((2 * Real.pi) ^ n * Dn * (|J| + 1)) * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n) := mul_le_mul_of_nonneg_left hmb hx0.le
    _ = ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (n : ℝ) := Nat.le_ceil a; gcongr

private lemma gMuWeighted_error_bound_principal (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
      ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM (1 : GaussianChar d) 0) x‖ ≤
        D * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  let n : ℕ := ⌈a⌉₊
  obtain ⟨Dn, hDn, hbn⟩ := gPrincipalInvRiesz_bound n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1, by dsimp only [J]; positivity,
    fun d hd x hx hL => ?_⟩
  have hx0 : 0 < x := by linarith only [hx]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hσ : 1 < 1 + 1 / Real.log x := by linarith only [one_div_pos.2 hlog]
  have hσ2 : 1 + 1 / Real.log x ≤ 2 := by linarith only [(div_le_one hlog).2 hL]
  have hcoeff_eq : gGrossenMuCoeffM (1 : GaussianChar d) 0 = gMuCoeff (1 : GaussianChar d) :=
    funext (gGrossenMuCoeffM_m_zero 1)
  have han : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ (genRiesz (gPrincipalInvL d)) s := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith only [this, hs]
    exact (gPrincipalInvL_analyticAt hd hs).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hs0 hs1)
  have hD_all : ∀ k : ℕ, ∃ Dk : ℝ, 0 < Dk ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv k (genRiesz (gPrincipalInvL d)) ((σ : ℂ) + I * t)‖ ≤
        Dk * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
    intro k
    obtain ⟨Dk, hDk, hbk⟩ := gPrincipalInvRiesz_bound k
    exact ⟨Dk, hDk, fun σ t hσ' hσ2' => hbk d hd σ t hσ' hσ2'⟩
  have hreq : OAI.LargePrimeGaps.rieszSum (gGrossenMuCoeffM (1 : GaussianChar d) 0) x =
      mellinInv (1 + 1 / Real.log x) (genRiesz (gPrincipalInvL d)) (1 / x) := by
    rw [← OAI.LargePrimeGaps.rieszSum_mellinInv hσ.le hx0 (gGrossenMuCoeffM 1 0)
      (LSeriesSummable_gGrossenMuCoeffM hd 1 0 (by simpa using hσ))]
    refine mellinInv_congr_eq fun t => ?_
    have hre : (1 : ℝ) < (((1 + 1 / Real.log x : ℝ) : ℂ) + t * I).re := by simpa using hσ
    unfold genRiesz
    rw [hcoeff_eq, gPrincipalInvL_eq_LSeries_gMuCoeff hd hre]
  have hmb := mellinInv_bound_of_deriv_bound (genRiesz (gPrincipalInvL d))
    (((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ)) (by positivity) n han hD_all
    Dn hDn (fun σ t hσ' hσ2' => hbn d hd σ t hσ' hσ2')
    (1 + 1 / Real.log x) x hσ.le hσ2 hx
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hx0, hreq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  calc x * ‖mellinInv (1 + 1 / Real.log x) (genRiesz (gPrincipalInvL d)) (1 / x)‖
      ≤ x * (((2 * Real.pi) ^ n * Dn * (|J| + 1)) * ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) *
          x ^ (1 + 1 / Real.log x) / (Real.log x) ^ n) := mul_le_mul_of_nonneg_left hmb hx0.le
    _ = ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-(n : ℝ)) := by
        rw [OAI.LargePrimeGaps.rpow_one_add_inv_log hx, Real.rpow_neg hlog.le, Real.rpow_natCast]; ring
    _ ≤ ((2 * Real.pi) ^ n * Dn * (|J| + 1)) * Real.exp 1 *
          ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
        have hn : a ≤ (n : ℝ) := Nat.le_ceil a; gcongr

/-- Unified weighted initial-segment error bound for Möbius coefficients `gGrossenMuCoeffM χ m`
covering ALL compatible `(χ, m)` (including `(1, 0)`!). -/
private lemma gGrossenMuWeighted_error_bound (a : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) x‖ ≤
          D * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) * x ^ 2 * (Real.log x) ^ (-a) := by
  obtain ⟨D1, hD1, hb1⟩ := gMuWeighted_error_bound_ne_zero a
  obtain ⟨D2, hD2, hb2⟩ := gMuWeighted_error_bound_nonprincipal a
  obtain ⟨D3, hD3, hb3⟩ := gMuWeighted_error_bound_principal a
  refine ⟨max D1 (max D2 D3), lt_of_lt_of_le hD1 (le_max_left _ _), fun d hd χ m hc_comp x hx hL => ?_⟩
  have hQ0 : ((gnorm d : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (m : ℝ)])
  by_cases hm : m = 0
  · subst hm
    have he : IsEvenChar χ := (isCompatibleGrossenChar_zero_iff χ).1 hc_comp
    by_cases hχ : χ = 1
    · subst hχ
      have hD3_le : D3 ≤ max D1 (max D2 D3) := (le_max_right D2 D3).trans (le_max_right D1 _)
      exact (hb3 d hd x hx hL).trans (by gcongr)
    · have hD2_le : D2 ≤ max D1 (max D2 D3) := (le_max_left D2 D3).trans (le_max_right D1 _)
      exact (hb2 d hd χ he hχ x hx hL).trans (by gcongr)
  · have hD1_le : D1 ≤ max D1 (max D2 D3) := le_max_left _ _
    exact (hb1 d hd χ m hc_comp hm x hx hL).trans (by gcongr)

/-- **Unified Siegel-Walfisz Theorem for Gaussian Möbius sums**:
for all `A, B > 0`, `∃ C > 0` such that for all `X ≥ 2`, `d ≠ 0`, ANY compatible `(χ, m)`
(including `(χ, m) = (1, 0)`!), `gnorm d ≤ (log X)^A`, and `|m| ≤ (log X)^A`:
`‖∑_{z ∈ gPrimaryBall X} μ_G(z) χ(z) (z/|z|)^m‖ ≤ C * X / (log X)^B`. -/
theorem gaussian_grossenM_siegel_walfisz_gMu (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (m : ℤ), IsCompatibleGrossenChar χ m →
          |(m : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨D, hD, hb⟩ := gGrossenMuWeighted_error_bound (2 * A + 2 * B + 2)
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hev := hev1.and (eventually_ge_atTop (max (Real.exp 1) 4))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 4 ⌈X0⌉₊
  let Csmall : ℝ := 20 * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 45 * D + 28
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX d hd hd_le χ m hc_comp hm_le
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z‖ ≤ 20 * (X : ℝ) := by
      calc ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(gMu z : ℂ) * gGrossenCharM χ m z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_intCast]
            have hmu : |(gMu z : ℝ)| ≤ 1 := by
              unfold gMu; split_ifs
              · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
              · simp
            calc |(gMu z : ℝ)| * ‖gGrossenCharM χ m z‖
                ≤ 1 * 1 := mul_le_mul hmu (norm_gGrossenCharM_le_one hd χ m z) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty (by omega)
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z‖
        ≤ 20 * (X : ℝ) := htriv
      _ = (20 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          dsimp only [Csmall]; gcongr
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 4 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpower, hmax_ge⟩ := hX0 (X : ℝ) hX_ge_X0
    have hexp1 : Real.exp 1 ≤ (X : ℝ) := (le_max_left _ _).trans hmax_ge
    have hL1 : 1 ≤ Real.log (X : ℝ) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
    let x : ℝ := (X : ℝ)
    let L : ℝ := Real.log x
    let K : ℝ := B + 2
    let a : ℝ := 2 * A + 2 * B + 2
    let Q : ℝ := (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2)) ^ (1 / 2 : ℝ)
    let h : ℝ := x / L ^ K
    have hx1 : 1 < x := by dsimp only [x]; exact_mod_cast (by omega : 1 < X)
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hKpos : 0 < K := by dsimp only [K]; linarith only [hB]
    have hapos : 0 < a := by dsimp only [a]; linarith only [hA, hB]
    have hpK : 0 < L ^ K := Real.rpow_pos_of_pos hL0 K
    have hh0 : 0 < h := div_pos hXpos hpK
    have hK1 : 1 ≤ L ^ K := Real.one_le_rpow hL1 hKpos.le
    have hhx : h ≤ x := div_le_self hXpos.le hK1
    have hy : 1 < x + h := by linarith only [hx1, hh0]
    have hLy : L ≤ Real.log (x + h) := Real.log_le_log hXpos (by linarith only [hh0])
    have hLy1 : 1 ≤ Real.log (x + h) := hL1.trans hLy
    have hsqrt_le : Real.sqrt x ≤ h := by
      rw [Real.sqrt_eq_rpow]
      dsimp only [h]
      rw [le_div_iff₀ hpK]
      calc x ^ (1 / 2 : ℝ) * L ^ K ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg hXpos.le _)
        _ = x := by rw [← Real.rpow_add hXpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have h1_le_h : 1 ≤ h := (Real.one_le_sqrt.2 hx1.le).trans hsqrt_le
    have hQ_le : Q ≤ 9 * L ^ (2 * A) := by
      have hLA : 1 ≤ L ^ A := Real.one_le_rpow hL1 hA.le
      have h1 : (gnorm d : ℝ) + 2 ≤ 3 * L ^ A := by linarith only [hd_le, hLA]
      have h2 : |(m : ℝ)| + 2 ≤ 3 * L ^ A := by linarith only [hm_le, hLA]
      have hprod_ge1 : (1 : ℝ) ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) :=
        one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
          (by linarith [abs_nonneg (m : ℝ)])
      have hqpow : Q ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hprod_ge1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      calc Q ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) := hqpow
        _ ≤ (3 * L ^ A) * (3 * L ^ A) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 9 * (L ^ A * L ^ A) := by ring
        _ = 9 * L ^ (2 * A) := by rw [← Real.rpow_add hL0]; congr 2; ring
    have hEx : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) x‖ ≤ D * Q * x ^ 2 * L ^ (-a) :=
      hb d hd χ m hc_comp x hx1 hL1
    have hEy : ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) (x + h)‖ ≤ 4 * D * Q * x ^ 2 * L ^ (-a) := by
      calc ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) (x + h)‖
          ≤ D * Q * (x + h) ^ 2 * (Real.log (x + h)) ^ (-a) := hb d hd χ m hc_comp (x + h) hy hLy1
        _ ≤ D * Q * (2 * x) ^ 2 * L ^ (-a) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.2 hapos.le))
              (by positivity) (by positivity)
            have : x + h ≤ 2 * x := by linarith only [hhx]
            gcongr
        _ = 4 * D * Q * x ^ 2 * L ^ (-a) := by ring
    have hu := prefix_unsmoothing_sum hXpos.le hh0 (gGrossenMuCoeffM χ m)
    simp only [Nat.floor_natCast] at hu
    have hsum_eq : ∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenCharM χ m z =
        ∑ n ∈ Finset.Ioc 0 X, gGrossenMuCoeffM χ m n := by
      rw [sum_gPrimaryBall_eq_sum_norm X (fun z => (gMu z : ℂ) * gGrossenCharM χ m z)]
      have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hI]; rfl
    rw [hsum_eq]
    have hterm1 : (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) x‖) / h ≤ 45 * D * x / L ^ B := by
      have h1 : (4 * D * Q * x ^ 2 * L ^ (-a) + D * Q * x ^ 2 * L ^ (-a)) / h =
          5 * D * Q * x * (L ^ (-a) * L ^ K) := by
        dsimp only [h]; field_simp [hXpos.ne', hpK.ne']; ring
      have hpow_comb : L ^ (2 * A) * (L ^ (-a) * L ^ K) = L ^ (-B) := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; dsimp only [a, K]; ring
      calc (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) x‖) / h
          ≤ (4 * D * Q * x ^ 2 * L ^ (-a) + D * Q * x ^ 2 * L ^ (-a)) / h :=
            div_le_div_of_nonneg_right (add_le_add hEy hEx) hh0.le
        _ = 5 * D * Q * x * (L ^ (-a) * L ^ K) := h1
        _ ≤ 5 * D * (9 * L ^ (2 * A)) * x * (L ^ (-a) * L ^ K) := by gcongr
        _ = 45 * D * x * (L ^ (2 * A) * (L ^ (-a) * L ^ K)) := by ring
        _ = 45 * D * x * L ^ (-B) := by rw [hpow_comb]
        _ = 45 * D * x / L ^ B := by rw [Real.rpow_neg hL0.le, div_eq_mul_inv]
    have hterm2 : ∑ n ∈ Finset.Ioc X ⌊x + h⌋₊, ‖gGrossenMuCoeffM χ m n‖ ≤ 28 * x / L ^ B := by
      have h1 : ∑ n ∈ Finset.Ioc X ⌊x + h⌋₊, ‖gGrossenMuCoeffM χ m n‖ ≤
          ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, (gRepCount n : ℝ) := by
        rw [show ⌊x⌋₊ = X from Nat.floor_natCast X]
        exact Finset.sum_le_sum fun n _ => norm_gGrossenMuCoeffM_le hd χ m n
      have h2 := sum_gRepCount_Ioc_le hx1.le hh0 hhx
      have h3 : h + 10 * Real.sqrt x + 17 ≤ 28 * h := by linarith only [hsqrt_le, h1_le_h]
      have h4 : 28 * h ≤ 28 * x / L ^ B := by
        dsimp only [h]
        have hLB_le : L ^ B ≤ L ^ K := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [K]; linarith only)
        calc 28 * (x / L ^ K) = 28 * x / L ^ K := by ring
          _ ≤ 28 * x / L ^ B := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 B) hLB_le
      exact h1.trans (h2.trans (h3.trans h4))
    calc ‖∑ n ∈ Finset.Ioc 0 X, gGrossenMuCoeffM χ m n‖
        ≤ (‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) (x + h)‖ +
            ‖OAI.LargePrimeGaps.weightedPrefix (gGrossenMuCoeffM χ m) x‖) / h +
          ∑ n ∈ Finset.Ioc X ⌊x + h⌋₊, ‖gGrossenMuCoeffM χ m n‖ := hu
      _ ≤ 45 * D * x / L ^ B + 28 * x / L ^ B := add_le_add hterm1 hterm2
      _ = Cbig * x / L ^ B := by dsimp only [Cbig]; ring
      _ ≤ max Csmall Cbig * x / L ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity)

/-- **Primary-quadrant `4k`-harmonic Siegel-Walfisz Theorem for Gaussian Möbius sums**:
for all `A, B > 0`, `∃ C > 0` such that for all `X ≥ 2`, `d ≠ 0`, ANY even `χ mod d`, ANY `k : ℤ`
(including `χ = 1, k = 0`), `gnorm d ≤ (log X)^A`, `|k| ≤ (log X)^A`:
`‖∑_{z ∈ gPrimaryBall X} μ_G(z) χ(z) (z/|z|)^{4k}‖ ≤ C * X / (log X)^B`. -/
theorem gaussian_grossen_siegel_walfisz_gMu (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ (d : GaussianInt), d ≠ 0 → (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        ∀ (χ : GaussianChar d) (k : ℤ), IsEvenChar χ →
          |(k : ℝ)| ≤ (Real.log (X : ℝ)) ^ A →
            ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenChar χ k z‖ ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossenM_siegel_walfisz_gMu (A + 1) B (by positivity) hB
  let N0 : ℕ := max 3 ⌈Real.exp 4⌉₊
  let Csmall : ℝ := 20 * (Real.log (N0 : ℝ)) ^ B
  refine ⟨max Csmall C1, lt_of_lt_of_le hC1 (le_max_right _ _), fun X hX d hd hd_le χ k he hk_le => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have htriv : ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenChar χ k z‖ ≤ 20 * (X : ℝ) := by
      calc ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenChar χ k z‖
          ≤ ∑ z ∈ gPrimaryBall X, ‖(gMu z : ℂ) * gGrossenChar χ k z‖ := norm_sum_le _ _
        _ ≤ ∑ _z ∈ gPrimaryBall X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [norm_mul, Complex.norm_intCast]
            have hmu : |(gMu z : ℝ)| ≤ 1 := by
              unfold gMu; split_ifs
              · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
              · simp
            calc |(gMu z : ℝ)| * ‖gGrossenChar χ k z‖
                ≤ 1 * 1 := mul_le_mul hmu (norm_gGrossenChar_le_one hd χ k z) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = ((gPrimaryBall X).card : ℝ) := by simp
        _ ≤ 20 * (X : ℝ) := card_gPrimaryBall_le_twenty (by omega)
    have hlog_le : (Real.log (X : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogX_pos.le (Real.log_le_log hXpos (by exact_mod_cast hsmall)) hB.le
    calc ‖∑ z ∈ gPrimaryBall X, (gMu z : ℂ) * gGrossenChar χ k z‖
        ≤ 20 * (X : ℝ) := htriv
      _ = (20 * (Real.log (X : ℝ)) ^ B) * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogX_pos B).ne']
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by dsimp only [Csmall]; gcongr
      _ ≤ max Csmall C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · push Not at hsmall
    have hlog4 : 4 ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp 4 ≤ (N0 : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 ⌈Real.exp 4⌉₊)
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 4) (by linarith only [h1, h2])
    have hd_le' : (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
      hd_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog4]) (by linarith only))
    have h4k_le : |((4 * k : ℤ) : ℝ)| ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Int.cast_mul, abs_mul, show |((4 : ℤ) : ℝ)| = 4 by norm_num]
      calc 4 * |(k : ℝ)| ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul hlog4 hk_le (abs_nonneg _) (by linarith only [hlog4])
        _ = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ A := by rw [Real.rpow_one]
        _ = (Real.log (X : ℝ)) ^ (A + 1) := by rw [← Real.rpow_add hlogX_pos, add_comm]
    have hc : IsCompatibleGrossenChar χ (4 * k) := (isCompatibleGrossenChar_mul_four_iff χ k).2 he
    exact (hsw X hX d hd hd_le' χ (4 * k) hc h4k_le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXpos.le) (by positivity))

end

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

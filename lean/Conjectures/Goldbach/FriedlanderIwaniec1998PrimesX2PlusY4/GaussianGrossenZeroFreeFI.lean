import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenCharFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenLFuncFI

/-!
# Uniform Zero-Free Regions and Strip Lower Bounds for Gaussian Grössencharacters (FI 1998 Stack B)

Proves:
1. Uniform small-power upper bounds along `Re(s) ≥ 1` in `(gnorm d, |m|, |t|)`.
2. **No-Siegel-zero vertical line & strip lower bounds** for all `m ≠ 0` (all `d ≠ 0`, all
   compatible `(χ, m)` including `χ = 1` and imprimitive `χ`) via the 3-4-1 inequality.
3. **Uniform de la Vallée-Poussin zero-free regions** in `(gnorm d, |m|, |s.im|)` for both
   `m ≠ 0` (effective, no Siegel zero) and `m = 0, χ ≠ 1` (lifting `GaussianSiegelWalfisz` to
   all imprimitive even characters via the Euler-factor lower bound).
4. Analyticity and uniform ball bounds for `gPrincipalInvL d s`, the analytic continuation of
   `1 / L_G(s, 1_d, 0)` on `Re(s) ≥ 1` (used for Möbius cancellation at `(χ, m) = (1, 0)`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

open Finset Filter Topology MeasureTheory GaussianChen Complex
open scoped BigOperators Classical

/-! ### Part 1: Uniform small-power upper bounds along `Re(s) ≥ 1` -/

/-- Horizontal Lipschitz estimate on `Re(s) ≥ 1` inside `‖s‖ + 2 ≤ 4 * (|t| + 2)`. -/
private lemma gGrossenLine_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hd : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hnz : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hnw : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hconv : Convex ℝ S :=
    (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  have hdiff : ∀ s ∈ S, DifferentiableAt ℂ f s := fun s hs => hf s hs.1
  have hderiv : ∀ s ∈ S, ‖deriv f s‖ ≤ D := by
    intro s hs
    have hnorm : ‖s‖ + 2 ≤ 4 * (|t| + 2) := by
      have h := hs.2
      simp only [Metric.mem_closedBall, dist_zero_right] at h
      linarith only [h]
    exact hd s hs.1 hnorm
  have hzS : z ∈ S := ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hnz]⟩
  have hwS : w ∈ S := ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hnw]⟩
  exact hconv.norm_image_sub_le_of_norm_deriv_le hdiff hderiv hwS hzS

/-- Uniform small-power upper bounds for `gGrossenLFunctionM`, its derivative, `(χ^2, 2m)`,
and the principal series `LSeries (gDirCoeff 1)` along `Re(s) ≥ 1`, `‖s‖ + 2 ≤ 4 * (|t| + 2)`. -/
lemma gGrossenLine_upper_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (m : ℤ) (t : ℝ),
      let X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
      (∀ (χ : GaussianChar d), IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖gGrossenLFunctionM χ m s‖ ≤ K * X ^ ε ∧
          ‖deriv (gGrossenLFunctionM χ m) s‖ ≤ K * X ^ ε) ∧
      (∀ (χ : GaussianChar d), IsCompatibleGrossenChar χ m → m ≠ 0 →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖gGrossenLFunctionM (χ ^ 2) (2 * m) s‖ ≤ K * X ^ ε) ∧
      (∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤ K * X ^ ε * (1 + 1 / ‖s - 1‖)) := by
  have hε4 : 0 < ε / 4 := by linarith only [hε]
  have hε4_le : ε / 4 ≤ 1 / 4 := by linarith only [hε1]
  obtain ⟨K1, hK1_pos, hK1⟩ := gGrossenLFunctionM_norm_small_power hε4 hε4_le
  obtain ⟨K2, hK2_pos, hK2⟩ := deriv_gGrossenLFunctionM_norm_small_power hε4 hε4_le
  obtain ⟨Ce, hCe_pos, hCe⟩ := norm_gEulerFactor_le_rpow (ε := ε / 2) (by linarith only [hε])
  obtain ⟨Kz, hKz_ge1, hKz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  obtain ⟨Kc, hKc_ge1, hKc⟩ := OAI.LargePrimeGaps.character_line_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  let K : ℝ := 1 + K1 * (64 : ℝ) ^ (ε / 2) + K2 * (16 : ℝ) ^ (ε / 2) +
    Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)
  have hK_ge1 : 1 ≤ K := by
    have h1 : 0 ≤ K1 * (64 : ℝ) ^ (ε / 2) := by positivity
    have h2 : 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) := by positivity
    have h3 : 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) := by positivity
    dsimp only [K]; linarith only [h1, h2, h3]
  refine ⟨K, hK_ge1, fun d hd m t => ?_⟩
  dsimp only
  set X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  have hd_nn : (0 : ℝ) ≤ gnorm d := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ |(m : ℝ)| := abs_nonneg _
  have ht_nn : (0 : ℝ) ≤ |t| := abs_nonneg _
  have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only [hd_nn]
  have hm2_ge1 : (1 : ℝ) ≤ |(m : ℝ)| + 2 := by linarith only [hm_nn]
  have ht2_ge1 : (1 : ℝ) ≤ |t| + 2 := by linarith only [ht_nn]
  have hX_ge1 : (1 : ℝ) ≤ X :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd2_ge1 hm2_ge1) ht2_ge1
  have hpow_main : ∀ s : ℂ, ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) ≤
        (16 : ℝ) ^ (ε / 2) * X ^ ε := by
    intro s hnorm
    have h1 : (‖s‖ + 2) ^ 2 ≤ 16 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg s, ht_nn]
    have h2 : (gnorm d : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith only
    have h3 : (|(m : ℝ)| + 1) ^ 2 ≤ (|(m : ℝ)| + 2) ^ 2 := by nlinarith only [hm_nn]
    have hdm : (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 ≤ ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2 :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have hprod : (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2 ≤ 16 * X ^ 2 := by
      have hd2_sq : (gnorm d : ℝ) + 2 ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
      have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2 = X ^ 2 := by
        dsimp only [X]; ring
      rw [← hXsq]
      calc (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2
          ≤ (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) ^ 2) * (16 * (|t| + 2) ^ 2) :=
            mul_le_mul hdm h1 (by positivity) (by positivity)
        _ ≤ (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2) * (16 * (|t| + 2) ^ 2) := by gcongr
        _ = 16 * (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2) := by ring
    rw [show 2 * (ε / 4) = ε / 2 by ring]
    calc ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (ε / 2)
        ≤ (16 * X ^ 2) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hprod (by positivity)
      _ = (16 : ℝ) ^ (ε / 2) * (X ^ 2) ^ (ε / 2) := Real.mul_rpow (by norm_num) (by positivity)
      _ = (16 : ℝ) ^ (ε / 2) * X ^ ε := by
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul (by positivity)]
          congr 2; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro χ hc hnt s hs hnorm
    have hstep := hpow_main s hnorm
    have h16_64 : (16 : ℝ) ^ (ε / 2) ≤ (64 : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    constructor
    · calc ‖gGrossenLFunctionM χ m s‖
          ≤ K1 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) :=
            hK1 d hd χ m hc hnt s (by linarith only [hs, hε])
        _ ≤ K1 * ((16 : ℝ) ^ (ε / 2) * X ^ ε) := mul_le_mul_of_nonneg_left hstep hK1_pos.le
        _ ≤ K1 * ((64 : ℝ) ^ (ε / 2) * X ^ ε) := by gcongr
        _ = (K1 * (64 : ℝ) ^ (ε / 2)) * X ^ ε := by ring
        _ ≤ K * X ^ ε := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [K]; linarith only [show 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) by positivity,
              show 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity]
    · calc ‖deriv (gGrossenLFunctionM χ m) s‖
          ≤ K2 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) :=
            hK2 d hd χ m hc hnt s (by linarith only [hs, hε])
        _ ≤ K2 * ((16 : ℝ) ^ (ε / 2) * X ^ ε) := mul_le_mul_of_nonneg_left hstep hK2_pos.le
        _ = (K2 * (16 : ℝ) ^ (ε / 2)) * X ^ ε := by ring
        _ ≤ K * X ^ ε := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [K]; linarith only [show 0 ≤ K1 * (64 : ℝ) ^ (ε / 2) by positivity,
              show 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity]
  · intro χ hc hm s hs hnorm
    have hc2 : IsCompatibleGrossenChar (χ ^ 2) (2 * m) := isCompatibleGrossenChar_sq hc
    have h2m : 2 * m ≠ 0 := mul_ne_zero (by norm_num) hm
    have h1 : (‖s‖ + 2) ^ 2 ≤ 16 * (|t| + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg s, ht_nn]
    have h2 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
    have h3 : (|((2 * m : ℤ) : ℝ)| + 1) ^ 2 ≤ 4 * (|(m : ℝ)| + 2) ^ 2 := by
      have habs : |((2 * m : ℤ) : ℝ)| = 2 * |(m : ℝ)| := by rw [Int.cast_mul, abs_mul]; norm_num
      rw [habs]; nlinarith only [hm_nn]
    have hprod : (gnorm d : ℝ) * (|((2 * m : ℤ) : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2 ≤ 64 * X ^ 2 := by
      have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2 = X ^ 2 := by
        dsimp only [X]; ring
      rw [← hXsq]
      calc (gnorm d : ℝ) * (|((2 * m : ℤ) : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2
          ≤ (((gnorm d : ℝ) + 2) ^ 2 * (4 * (|(m : ℝ)| + 2) ^ 2)) * (16 * (|t| + 2) ^ 2) :=
            mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h1 (by positivity) (by positivity)
        _ = 64 * (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|t| + 2) ^ 2) := by ring
    have hstep2 : ((gnorm d : ℝ) * (|((2 * m : ℤ) : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) ≤
        (64 : ℝ) ^ (ε / 2) * X ^ ε := by
      rw [show 2 * (ε / 4) = ε / 2 by ring]
      calc ((gnorm d : ℝ) * (|((2 * m : ℤ) : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (ε / 2)
          ≤ (64 * X ^ 2) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hprod (by positivity)
        _ = (64 : ℝ) ^ (ε / 2) * (X ^ 2) ^ (ε / 2) := Real.mul_rpow (by norm_num) (by positivity)
        _ = (64 : ℝ) ^ (ε / 2) * X ^ ε := by
            rw [← Real.rpow_natCast X 2, ← Real.rpow_mul (by positivity)]
            congr 2; push_cast; ring
    calc ‖gGrossenLFunctionM (χ ^ 2) (2 * m) s‖
        ≤ K1 * ((gnorm d : ℝ) * (|((2 * m : ℤ) : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) :=
          hK1 d hd (χ ^ 2) (2 * m) hc2 (Or.inr h2m) s (by linarith only [hs, hε])
      _ ≤ K1 * ((64 : ℝ) ^ (ε / 2) * X ^ ε) := mul_le_mul_of_nonneg_left hstep2 hK1_pos.le
      _ = (K1 * (64 : ℝ) ^ (ε / 2)) * X ^ ε := by ring
      _ ≤ K * X ^ ε := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [K]; linarith only [show 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) by positivity,
            show 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity]
  · intro s hs hnorm
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hs0 : 0 < s.re := by linarith only [hs]
    rw [LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta hd hs, gZeta,
      show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
        have h := OAI.LargePrimeGaps.zetaRegular_eq hs0 hs1
        linear_combination -h,
      norm_mul, norm_mul]
    have hE := hCe d hd s hs0.le
    have hC : ‖chi4.LFunction s‖ ≤ Kc * (6 * (|t| + 2)) ^ (ε / 2) := by
      have h := (hKc 4 chi4 t).1 s hs.le hnorm
      rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal chi4_ne_one hs0] at h
      have h6 : ((4 : ℕ) : ℝ) + 2 = 6 := by norm_num
      rw [h6, show 2 * (ε / 4) = ε / 2 by ring] at h
      exact h
    have hZ : ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ ≤
        Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
      have hz0 := (hKz s (by linarith only [hs, hε4])).1
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hz0
      have hz1 : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        hz0.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hnorm (by positivity)) (by linarith only [hKz_ge1]))
      have hge1 : 1 ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        one_le_mul_of_one_le_of_one_le hKz_ge1
          (Real.one_le_rpow (by linarith only [ht_nn]) (by positivity))
      calc ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖
          ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ + ‖1 / (s - 1)‖ := norm_add_le _ _
        _ = ‖OAI.LargePrimeGaps.zetaRegular s‖ + 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + 1 / ‖s - 1‖ := add_le_add hz1 le_rfl
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 / ‖s - 1‖) := by
            have hinv : 0 ≤ 1 / ‖s - 1‖ := by positivity
            nlinarith only [hge1, hinv]
        _ = Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by ring
    have hmul : ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi4.LFunction s‖) ≤
        (Ce * (gnorm d : ℝ) ^ (ε / 2)) *
          ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) * (Kc * (6 * (|t| + 2)) ^ (ε / 2))) :=
      mul_le_mul hE (mul_le_mul hZ hC (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    have hrpow : (gnorm d : ℝ) ^ (ε / 2) * ((4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2)) ≤
        (24 : ℝ) ^ (ε / 2) * X ^ ε := by
      have h1 : (4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2) =
          (24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
        calc (4 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) * ((6 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2))
            = ((4 : ℝ) ^ (ε / 2) * (6 : ℝ) ^ (ε / 2)) * ((|t| + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) := by ring
          _ = (24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε := by
              rw [← Real.mul_rpow (by norm_num) (by norm_num), show (4 : ℝ) * 6 = 24 by norm_num,
                ← Real.rpow_add (by linarith only [ht2_ge1]), show ε / 2 + ε / 2 = ε by ring]
      rw [h1]
      have hd_le : (gnorm d : ℝ) ^ (ε / 2) ≤ ((gnorm d : ℝ) + 2) ^ ε := by
        calc (gnorm d : ℝ) ^ (ε / 2) ≤ ((gnorm d : ℝ) + 2) ^ (ε / 2) :=
              Real.rpow_le_rpow hd_nn (by linarith only) (by positivity)
          _ ≤ ((gnorm d : ℝ) + 2) ^ ε := Real.rpow_le_rpow_of_exponent_le hd2_ge1 (by linarith only [hε])
      have hm_ge1 : (1 : ℝ) ≤ (|(m : ℝ)| + 2) ^ ε := Real.one_le_rpow hm2_ge1 hε.le
      calc (gnorm d : ℝ) ^ (ε / 2) * ((24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε)
          ≤ ((gnorm d : ℝ) + 2) ^ ε * ((24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) :=
            mul_le_mul_of_nonneg_right hd_le (by positivity)
        _ = (24 : ℝ) ^ (ε / 2) * (((gnorm d : ℝ) + 2) ^ ε * (|t| + 2) ^ ε) := by ring
        _ ≤ (24 : ℝ) ^ (ε / 2) * ((((gnorm d : ℝ) + 2) ^ ε * (|(m : ℝ)| + 2) ^ ε) * (|t| + 2) ^ ε) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
            exact le_mul_of_one_le_right (by positivity) hm_ge1
        _ = (24 : ℝ) ^ (ε / 2) * X ^ ε := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
    have hK_pr : Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) ≤ K := by
      dsimp only [K]; linarith only [show 0 ≤ K1 * (64 : ℝ) ^ (ε / 2) by positivity,
        show 0 ≤ K2 * (16 : ℝ) ^ (ε / 2) by positivity]
    calc ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi4.LFunction s‖)
        ≤ (Ce * Kc * Kz) * ((gnorm d : ℝ) ^ (ε / 2) * ((4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2))) *
            (1 + 1 / ‖s - 1‖) := by linarith only [hmul]
      _ ≤ (Ce * Kc * Kz) * ((24 : ℝ) ^ (ε / 2) * X ^ ε) * (1 + 1 / ‖s - 1‖) := by
          gcongr
      _ = (Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)) * X ^ ε * (1 + 1 / ‖s - 1‖) := by ring
      _ ≤ K * X ^ ε * (1 + 1 / ‖s - 1‖) := by gcongr

/-! ### Part 2: No-Siegel-zero vertical line & strip lower bounds for `m ≠ 0` -/

/-- **Vertical line lower bound on `Re(s) = 1` for all `m ≠ 0`** (completely effective, no Siegel
zero, valid for ALL `d ≠ 0` and ALL compatible `(χ, m)` including `χ = 1` and imprimitive `χ`). -/
theorem gGrossenLFunctionM_line_lower_ne_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ t : ℝ,
        c * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖gGrossenLFunctionM χ m (1 + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := gGrossenLine_upper_bounds (ε := ε / 7) (by linarith only [hε]) (by linarith only [hε1])
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨1 / (256 * K ^ 7), by positivity, fun d hd χ m hc hm t => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 7)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [abs_nonneg (m : ℝ)]))
      (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hKP1 : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP1
  obtain ⟨hnp, hsq, hpr⟩ := hup d hd m t
  have h341 := OAI.LargePrimeGaps.three_four_one_lower (a := ‖gGrossenLFunctionM χ m (1 + I * t)‖)
    (D := K * P) (E := K * P) (norm_nonneg _) hKP1 hKP1 ?_
  · have hP7 : P ^ 7 = X ^ ε := by
      dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le]; congr 1; push_cast; ring
    have heq : 1 / (256 * (K * P) ^ 6 * (K * P)) = (1 / (256 * K ^ 7)) * X ^ (-ε) := by
      rw [Real.rpow_neg hX0.le, ← hP7]; field_simp [hK0.ne', (show 0 < P by linarith only [hP1]).ne']
    rw [heq] at h341
    exact h341
  · intro δ hδ hδ1
    have hre1 : ((1 : ℂ) + δ).re = 1 + δ := by simp
    have hre2 : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
    have hre3 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
    have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith [abs_nonneg t])
    have hn1 : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 0) (by simp)
    have hn2 : ‖(1 : ℂ) + δ + I * t‖ + 2 ≤ 4 * (|t| + 2) :=
      OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t) (by linarith [abs_nonneg t])
    have hn3 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
        OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
    have hb1 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) (((1 + δ : ℝ) : ℂ))‖ ≤ 2 * (K * P) / δ := by
      have hcast : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ := by push_cast; ring
      rw [hcast]
      have h1 := hpr (1 + δ) (by rw [hre1]; linarith only [hδ]) hn1
      have hnorm_sub : ‖(1 : ℂ) + δ - 1‖ = δ := by
        rw [show (1 : ℂ) + δ - 1 = (δ : ℂ) by ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      rw [hnorm_sub] at h1
      have h12 : 1 + 1 / δ ≤ 2 / δ := by
        rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
      calc ‖LSeries (gDirCoeff (1 : GaussianChar d)) (1 + δ)‖
          ≤ K * P * (1 + 1 / δ) := h1
        _ ≤ K * P * (2 / δ) := mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = 2 * (K * P) / δ := by ring
    have hb2 : ‖LSeries (gGrossenDirCoeffM χ m) (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
        ‖gGrossenLFunctionM χ m (1 + I * t)‖ + K * P * δ := by
      have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
      rw [hcast, ← gGrossenLFunctionM_eq_LSeries hd (by rw [hre2]; linarith only [hδ])]
      have hlip := gGrossenLine_lipschitz
        (fun s hs => gGrossenLFunctionM_differentiableAt hd hc (Or.inr hm) (by linarith only [hs]))
        (fun s hs hn => (hnp χ hc (Or.inr hm) s hs hn).2)
        (z := 1 + δ + I * t) (w := 1 + I * t) (by rw [hre2]; linarith only [hδ]) (by simp) hn2 hn0
      have hsub : ‖((1 : ℂ) + δ + I * t) - (1 + I * t)‖ = δ := by
        rw [show ((1 : ℂ) + δ + I * t) - (1 + I * t) = (δ : ℂ) by ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      rw [hsub] at hlip
      have htri := norm_add_le (gGrossenLFunctionM χ m (1 + δ + I * t) - gGrossenLFunctionM χ m (1 + I * t))
        (gGrossenLFunctionM χ m (1 + I * t))
      rw [sub_add_cancel] at htri
      linarith only [htri, hlip]
    have hb3 : ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ K * P := by
      have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
      rw [hcast, ← gGrossenLFunctionM_eq_LSeries hd (by rw [hre3]; linarith only [hδ])]
      exact hsq χ hc hm (1 + δ + 2 * I * t) (by rw [hre3]; linarith only [hδ]) hn3
    have hprod := gGrossenLSeries_three_four_one hd hc (by linarith only [hδ] : 1 < 1 + δ) t
    exact hprod.trans (by gcongr)

/-- **Uniform strip lower bound on `1 ≤ σ ≤ 2` for all `m ≠ 0`** (all `d ≠ 0`, all compatible `(χ, m)`). -/
theorem gGrossenLFunctionM_strip_lower_ne_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖gGrossenLFunctionM χ m ((σ : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := gGrossenLine_upper_bounds (ε := ε / 3) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨c, hc, hline⟩ := gGrossenLFunctionM_line_lower_ne_zero (ε := ε / 3) (by linarith only [hε]) (by linarith only [hε1])
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨c / (4 * K ^ 2), by positivity, fun d hd χ m hc_comp hm σ t hσ hσ2 => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 3)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [abs_nonneg (m : ℝ)]))
      (by linarith [abs_nonneg t])
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hP0 : 0 < P := by linarith only [hP1]
  have hP3 : P ^ 3 = X ^ ε := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le]; congr 1; push_cast; ring
  have hgoal_rew : (c / (4 * K ^ 2)) * X ^ (-ε) = (c / (4 * K ^ 2)) / P ^ 3 := by
    rw [Real.rpow_neg hX0.le, ← hP3, div_eq_mul_inv (c / (4 * K ^ 2))]
  rw [show ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|t| + 2) = X from rfl, hgoal_rew]
  obtain ⟨hnp, hsq, hpr⟩ := hup d hd m t
  let δ : ℝ := σ - 1
  have hδ : 0 ≤ δ := by dsimp only [δ]; linarith only [hσ]
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith only [hσ2]
  have hs_eq : (σ : ℂ) + I * t = (1 : ℂ) + δ + I * t := by dsimp only [δ]; push_cast; ring
  rw [hs_eq]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hl : c / P ≤ ‖gGrossenLFunctionM χ m (1 + I * t)‖ := by
      have h := hline d hd χ m hc_comp hm t
      simpa only [X, P, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
    have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t) (by linarith [abs_nonneg t])
    have hdif := gGrossenLine_lipschitz
      (fun s hs => gGrossenLFunctionM_differentiableAt hd hc_comp (Or.inr hm) (by linarith only [hs]))
      (fun s hs hn => (hnp χ hc_comp (Or.inr hm) s hs hn).2)
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖gGrossenLFunctionM χ m (1 + I * t) - gGrossenLFunctionM χ m (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖gGrossenLFunctionM χ m (1 + I * t) - gGrossenLFunctionM χ m (1 + δ + I * t)‖
          ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le
      (gGrossenLFunctionM χ m (1 + I * t) - gGrossenLFunctionM χ m (1 + δ + I * t))
      (gGrossenLFunctionM χ m (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ := by
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3' : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP1 (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 := mul_le_mul_of_nonneg_left hP3' (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    have hre1 : ((1 : ℂ) + δ).re = 1 + δ := by simp
    have hre3 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
    have hn1 : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := 0) (by simp)
    have hn3 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
        OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
    have h0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) (((1 + δ : ℝ) : ℂ))‖ ≤ 2 * K * P / δ := by
      have hcast : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ := by push_cast; ring
      rw [hcast]
      have h1 := hpr (1 + δ) (by rw [hre1]; linarith only [hδ0]) hn1
      have hnorm_sub : ‖(1 : ℂ) + δ - 1‖ = δ := by
        rw [show (1 : ℂ) + δ - 1 = (δ : ℂ) by ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      rw [hnorm_sub] at h1
      have h12 : 1 + 1 / δ ≤ 2 / δ := by
        rw [le_div_iff₀ hδ0, add_mul, one_mul, one_div_mul_cancel hδ0.ne']; linarith only [hδ1]
      calc ‖LSeries (gDirCoeff (1 : GaussianChar d)) (1 + δ)‖
          ≤ K * P * (1 + 1 / δ) := h1
        _ ≤ K * P * (2 / δ) := mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = 2 * K * P / δ := by ring
    have h2 : ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
      have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
      rw [hcast, ← gGrossenLFunctionM_eq_LSeries hd (by rw [hre3]; linarith only [hδ0])]
      have hle := hsq χ hc_comp hm (1 + δ + 2 * I * t) (by rw [hre3]; linarith only [hδ0]) hn3
      have h2le : K * P ≤ 2 * K * P / δ := by
        rw [le_div_iff₀ hδ0]
        have hKP0 : 0 < K * P := mul_pos hK0 hP0
        nlinarith only [hδ1, hKP0]
      exact hle.trans h2le
    have hprod := gGrossenLSeries_three_four_one hd hc_comp (by linarith only [hδ0] : 1 < 1 + δ) t
    have hcast2 : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
    rw [hcast2, ← gGrossenLFunctionM_eq_LSeries hd (by simp; linarith only [hδ0])] at hprod
    have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
      hprod.trans (by gcongr)
    have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖) ^ 4 := by
      convert hu using 1 <;> ring
    have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
    have hint : δ / (2 * K * P) ≤ ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
      have heq : (2 * K * P / δ) * ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ =
          ‖gGrossenLFunctionM χ m (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
      rw [heq] at hv
      simpa only [one_mul] using (le_div_iff₀ hδ0).1 hv
    refine le_trans ?_ hint
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

/-! ### Part 3: Uniform zero-free regions (both `m ≠ 0` and imprimitive `m = 0`) -/

/-- **Uniform zero-free region for `m ≠ 0` (NO Siegel zero)**:
for any `0 < ε ≤ 1`, there exist `c₀, c₁ > 0` such that for all `d ≠ 0`, all compatible `(χ, m)`
with `m ≠ 0`, and all `s : ℂ` with `1 - c₀ * ((gnorm d + 2) * (|m| + 2) * (|s.im| + 2))^(-ε) ≤ s.re`,
`gGrossenLFunctionM χ m s ≠ 0` (and for `s.re ≤ 2`, `‖gGrossenLFunctionM χ m s‖ ≥ c₁ * X^(-ε)`). -/
theorem gGrossenLFunctionM_zero_free_region_ne_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
        IsCompatibleGrossenChar χ m → m ≠ 0 → ∀ s : ℂ,
          1 - c₀ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re →
            gGrossenLFunctionM χ m s ≠ 0 ∧
            (s.re ≤ 2 → c₁ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
              ‖gGrossenLFunctionM χ m s‖) := by
  have hη : 0 < ε / 8 := by linarith only [hε]
  have hη_le : ε / 8 ≤ 1 / 4 := by linarith only [hε1]
  obtain ⟨c_str, hc_str, hstr⟩ := gGrossenLFunctionM_strip_lower_ne_zero (ε := ε / 2) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨K0, hK0, hder⟩ := deriv_gGrossenLFunctionM_norm_small_power hη hη_le
  let K : ℝ := K0 * (16 : ℝ) ^ (ε / 4)
  have hK : 0 < K := by dsimp only [K]; positivity
  let c₀ : ℝ := min (min (ε / 16) (1 / 4)) (c_str / (2 * K))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let c₁ : ℝ := c_str / 2
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₀, c₁, hc₀, hc₁, fun d hd χ m hc hm s hs => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
        (by linarith [abs_nonneg (m : ℝ)]))
      (by linarith [abs_nonneg s.im])
  have hX0 : 0 < X := by linarith only [hX1]
  by_cases hs1 : 1 ≤ s.re
  · by_cases hs2 : s.re ≤ 2
    · have h1 := hstr d hd χ m hc hm s.re s.im hs1 hs2
      have hseq : (s.re : ℂ) + I * (s.im : ℂ) = s := by apply Complex.ext <;> simp
      rw [hseq] at h1
      have hpow : X ^ (-ε) ≤ X ^ (-(ε / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      have hlo : c₁ * X ^ (-ε) ≤ ‖gGrossenLFunctionM χ m s‖ := by
        calc c₁ * X ^ (-ε) ≤ c_str * X ^ (-ε) :=
              mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith only [hc_str]) (by positivity)
          _ ≤ c_str * X ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hpow hc_str.le
          _ ≤ ‖gGrossenLFunctionM χ m s‖ := h1
      exact ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hlo), fun _ => hlo⟩
    · push Not at hs2
      have hne : gGrossenLFunctionM χ m s ≠ 0 := by
        rw [gGrossenLFunctionM_eq_LSeries hd (by linarith only [hs2])]
        exact LSeries_gGrossenDirCoeffM_ne_zero hd hc (by linarith only [hs2])
      exact ⟨hne, fun h => absurd h (not_le.2 hs2)⟩
  · push Not at hs1
    let z₀ : ℂ := (1 : ℂ) + I * (s.im : ℂ)
    have hlow0 : c_str * X ^ (-(ε / 2)) ≤ ‖gGrossenLFunctionM χ m z₀‖ := by
      have h := hstr d hd χ m hc hm 1 s.im le_rfl (by norm_num)
      simpa only [z₀, X, Complex.ofReal_one] using h
    let r : ℝ := c₀ * X ^ (-ε)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hr_le_c0 : r ≤ c₀ := by
      dsimp only [r]
      have h1 : X ^ (-ε) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hX1 (show -ε ≤ 0 by linarith only [hε])
      nlinarith only [hc₀, h1]
    have hr_eps : r ≤ ε / 16 := hr_le_c0.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_qtr : r ≤ 1 / 4 := hr_le_c0.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdist : ‖s - z₀‖ ≤ r := by
      have hdiff : s - z₀ = ((s.re - 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [z₀]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith only [hs1])]
      dsimp only [r, X] at hs ⊢
      linarith only [hs]
    have hlip : ‖gGrossenLFunctionM χ m s - gGrossenLFunctionM χ m z₀‖ ≤ (K * X ^ (ε / 2)) * ‖s - z₀‖ := by
      have hconv : Convex ℝ (Metric.closedBall z₀ r) := convex_closedBall z₀ r
      have hdiff : ∀ w ∈ Metric.closedBall z₀ r, DifferentiableAt ℂ (gGrossenLFunctionM χ m) w := by
        intro w hw
        have hw_dist : ‖w - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have hw_re : 1 - r ≤ w.re := by
          have h := Complex.re_le_norm (z₀ - w)
          rw [Complex.sub_re, norm_sub_rev] at h
          simp only [z₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at h
          linarith only [h, hw_dist]
        exact gGrossenLFunctionM_differentiableAt hd hc (Or.inr hm)
          (by linarith only [hw_re, hr_qtr])
      have hder_bd : ∀ w ∈ Metric.closedBall z₀ r, ‖deriv (gGrossenLFunctionM χ m) w‖ ≤ K * X ^ (ε / 2) := by
        intro w hw
        have hw_dist : ‖w - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have hw_re : 1 - (ε / 8) / 2 ≤ w.re := by
          have h := Complex.re_le_norm (z₀ - w)
          rw [Complex.sub_re, norm_sub_rev] at h
          simp only [z₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at h
          linarith only [h, hw_dist, hr_eps]
        have hnorm_w : ‖w‖ + 2 ≤ 4 * (|s.im| + 2) := by
          have h1 := norm_add_le (w - z₀) z₀
          rw [sub_add_cancel] at h1
          have hz0 : ‖z₀‖ ≤ 1 + |s.im| := by
            have := Complex.norm_le_abs_re_add_abs_im z₀
            simp only [z₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
              Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
              abs_one, Complex.add_im, Complex.one_im, Complex.mul_im, one_mul, zero_add] at this
            exact this
          linarith only [h1, hw_dist, hr_qtr, hz0, abs_nonneg s.im]
        have hsq : (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2 ≤ 16 * X ^ 2 := by
          have h1 : (‖w‖ + 2) ^ 2 ≤ 16 * (|s.im| + 2) ^ 2 := by nlinarith only [hnorm_w, norm_nonneg w, abs_nonneg s.im]
          have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
          have h2 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
          have h3 : (|(m : ℝ)| + 1) ^ 2 ≤ (|(m : ℝ)| + 2) ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
          have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|s.im| + 2) ^ 2 = X ^ 2 := by
            dsimp only [X]; ring
          rw [← hXsq]
          calc (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2
              ≤ (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2) * (16 * (|s.im| + 2) ^ 2) :=
                mul_le_mul (mul_le_mul h2 h3 (by positivity) (by positivity)) h1 (by positivity) (by positivity)
            _ = 16 * (((gnorm d : ℝ) + 2) ^ 2 * (|(m : ℝ)| + 2) ^ 2 * (|s.im| + 2) ^ 2) := by ring
        calc ‖deriv (gGrossenLFunctionM χ m) w‖
            ≤ K0 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖w‖ + 2) ^ 2) ^ (2 * (ε / 8)) :=
              hder d hd χ m hc (Or.inr hm) w hw_re
          _ ≤ K0 * (16 * X ^ 2) ^ (ε / 4) := by
              rw [show 2 * (ε / 8) = ε / 4 by ring]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le
          _ = K * X ^ (ε / 2) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast X 2,
                ← Real.rpow_mul hX0.le]
              dsimp only [K]; push_cast; ring_nf
      exact hconv.norm_image_sub_le_of_norm_deriv_le hdiff hder_bd
        (Metric.mem_closedBall_self hr_pos.le) (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
    have hstep : (K * X ^ (ε / 2)) * ‖s - z₀‖ ≤ (c_str / 2) * X ^ (-(ε / 2)) := by
      have hc0_le : c₀ ≤ c_str / (2 * K) := min_le_right _ _
      calc (K * X ^ (ε / 2)) * ‖s - z₀‖
          ≤ (K * X ^ (ε / 2)) * (c₀ * X ^ (-ε)) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ ≤ (K * X ^ (ε / 2)) * ((c_str / (2 * K)) * X ^ (-ε)) := by gcongr
        _ = (c_str / 2) * (X ^ (ε / 2) * X ^ (-ε)) := by field_simp [hK.ne']
        _ = (c_str / 2) * X ^ (-(ε / 2)) := by
            rw [← Real.rpow_add hX0]; congr 2; ring
    have htri := norm_add_le (gGrossenLFunctionM χ m z₀ - gGrossenLFunctionM χ m s)
      (gGrossenLFunctionM χ m s)
    rw [sub_add_cancel, norm_sub_rev] at htri
    have hlo1 : (c_str / 2) * X ^ (-(ε / 2)) ≤ ‖gGrossenLFunctionM χ m s‖ := by
      linarith only [hlow0, hlip, hstep, htri]
    have hpow : X ^ (-ε) ≤ X ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
    have hlo : c₁ * X ^ (-ε) ≤ ‖gGrossenLFunctionM χ m s‖ :=
      (mul_le_mul_of_nonneg_left hpow hc₁.le).trans hlo1
    exact ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hlo), fun _ => hlo⟩

/-! ### Part 4: Euler-factor lower bound & imprimitive `m = 0` lift -/

/-- Lower bound for any finite Gaussian Euler product `∏_{p ∈ gPrimeFactors d} (1 - f p * N(p)^{-s})`
on `Re(s) ≥ 3 / 4` when `‖f p‖ ≤ 1`. -/
lemma norm_gEulerFactor_lower_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 →
      ∀ (f : GaussianInt → ℂ), (∀ p, ‖f p‖ ≤ 1) →
      ∀ s : ℂ, 3 / 4 ≤ s.re →
        c * ((gnorm d : ℝ) + 2) ^ (-ε) ≤
          ∏ p ∈ gPrimeFactors d, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ := by
  let M : ℕ := ⌈(3 : ℝ) ^ (1 / ε)⌉₊
  let c : ℝ := (1 / 3 : ℝ) ^ (gPrimaryPrimes M).card
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, fun d hd f hf s hs => ?_⟩
  have h2pow : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
    have h4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 4 : ℝ))) 4, ← Real.rpow_mul (by norm_num)]
      have hexp : -(3 / 4 : ℝ) * (4 : ℕ) = -3 := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4
  have hfac : ∀ p ∈ gPrimeFactors d, (1 / 3 : ℝ) ≤ ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ := by
    intro p hp
    have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
    have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 0 < gnorm p)
    have hgn_ge2 : (2 : ℝ) ≤ (gnorm p : ℝ) := by exact_mod_cast hgn2
    have hterm : ‖f p * (gnorm p : ℂ) ^ (-s)‖ ≤ 2 / 3 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hgn_pos, Complex.neg_re]
      calc ‖f p‖ * (gnorm p : ℝ) ^ (-s.re)
          ≤ 1 * (gnorm p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (hf p) (Real.rpow_nonneg hgn_pos.le _)
        _ = (gnorm p : ℝ) ^ (-s.re) := one_mul _
        _ ≤ (gnorm p : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hgn_ge2]) (by linarith only [hs])
        _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hgn_ge2 (by norm_num)
        _ ≤ 2 / 3 := h2pow
    have htri := norm_add_le ((1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)) (f p * (gnorm p : ℂ) ^ (-s))
    rw [sub_add_cancel, norm_one] at htri
    linarith only [htri, hterm]
  let S1 := (gPrimeFactors d).filter (fun p => gnorm p ≤ M)
  let S2 := (gPrimeFactors d).filter (fun p => ¬ gnorm p ≤ M)
  have hsplit : ∏ p ∈ gPrimeFactors d, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ =
      (∏ p ∈ S1, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖) *
      (∏ p ∈ S2, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit]
  have h1 : c ≤ ∏ p ∈ S1, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ := by
    have hsub : S1 ⊆ gPrimaryPrimes M := fun p hp =>
      mem_gPrimaryPrimes.2 ⟨(mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1,
        (Finset.mem_filter.1 hp).2⟩
    calc c = (1 / 3 : ℝ) ^ (gPrimaryPrimes M).card := rfl
      _ ≤ (1 / 3 : ℝ) ^ S1.card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card hsub)
      _ = ∏ _p ∈ S1, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S1, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ := by
          gcongr with p hp
          exact hfac p (Finset.mem_filter.1 hp).1
  have h2 : ((gnorm d : ℝ) + 2) ^ (-ε) ≤ ∏ p ∈ S2, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ := by
    have hgt : ∀ p ∈ S2, (gnorm p : ℝ) ^ (-ε) ≤ 1 / 3 := by
      intro p hp
      have hM : (M : ℝ) < (gnorm p : ℝ) := by
        have := (Finset.mem_filter.1 hp).2; exact_mod_cast (show M < gnorm p by omega)
      have h3le : (3 : ℝ) ^ (1 / ε) ≤ (gnorm p : ℝ) := (Nat.le_ceil _).trans hM.le
      have h3p : (3 : ℝ) ≤ (gnorm p : ℝ) ^ ε := by
        calc (3 : ℝ) = ((3 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (gnorm p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h3le hε.le
      have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by
        have := gnorm_prime_ge_two (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1.2
        exact_mod_cast (by omega : 0 < gnorm p)
      rw [Real.rpow_neg hgn_pos.le, one_div]
      exact inv_anti₀ (by norm_num) h3p
    have hprod_rpow : ∀ T : Finset GaussianInt,
        ∏ p ∈ T, (gnorm p : ℝ) ^ (-ε) = ((∏ p ∈ T, gnorm p : ℕ) : ℝ) ^ (-ε) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p U hpU ih =>
        rw [Finset.prod_insert hpU, Finset.prod_insert hpU, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
    have hdvd : (∏ p ∈ S2, gnorm p) ∣ gnorm d := by
      rw [gnorm_eq_prod_gPrimeFactors hd]
      calc (∏ p ∈ S2, gnorm p)
          ∣ ∏ p ∈ S2, gnorm p ^ gVal d p :=
            Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
              dvd_pow_self _ ((gVal_pos_iff hd
                (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.1.2).2
                (mem_gPrimeFactors.1 (Finset.mem_filter.1 hp).1).2.2).ne'
        _ ∣ ∏ p ∈ gPrimeFactors d, gnorm p ^ gVal d p :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ S2, gnorm p : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_dvd_of_pos hdvd ((gnorm_pos_iff d).2 hd)
    have hprod_le : ((∏ p ∈ S2, gnorm p : ℕ) : ℝ) ≤ (gnorm d : ℝ) + 2 := by
      have hle : (∏ p ∈ S2, gnorm p) ≤ gnorm d := Nat.le_of_dvd ((gnorm_pos_iff d).2 hd) hdvd
      have hleR : ((∏ p ∈ S2, gnorm p : ℕ) : ℝ) ≤ (gnorm d : ℝ) := by exact_mod_cast hle
      linarith only [hleR]
    calc ((gnorm d : ℝ) + 2) ^ (-ε)
        ≤ ((∏ p ∈ S2, gnorm p : ℕ) : ℝ) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (neg_nonpos.2 hε.le)
      _ = ∏ p ∈ S2, (gnorm p : ℝ) ^ (-ε) := (hprod_rpow S2).symm
      _ ≤ ∏ p ∈ S2, ‖(1 : ℂ) - f p * (gnorm p : ℂ) ^ (-s)‖ := by
          gcongr with p hp
          exact (hgt p hp).trans (hfac p (Finset.mem_filter.1 hp).1)
  exact mul_le_mul h1 h2 (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- Exact Euler-factor relation between an imprimitive even nonprincipal character `χ mod d`
and its primitive conductor character `χs = gPrimitiveChar hd χ` on `Re(s) > 1/2`. -/
lemma gLFunction_eq_eulerFactor_mul_primitive {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    gLFunction χ s =
      (∏ p ∈ gPrimeFactors d, (1 - gCharEval (gPrimitiveChar hd χ) p * (gnorm p : ℂ) ^ (-s))) *
        gLFunction (gPrimitiveChar hd χ) s := by
  let c := gConductor hd χ
  let χs := gPrimitiveChar hd χ
  have hc_prim : IsPrimary c := gConductor_isPrimary hd χ
  have hc_ne : c ≠ 0 := isPrimary_ne_zero hc_prim
  have hχs_even : IsEvenChar χs := gPrimitiveChar_isEven hd he
  have hχs_ne1 : χs ≠ 1 := by
    intro h1
    apply hχ
    rw [eq_gChangeLevel_gPrimitiveChar hd χ]
    change gChangeLevel (gConductor_dvd hd χ) χs = 1
    rw [h1, gChangeLevel_one]
  let E : ℂ → ℂ := fun z => ∏ p ∈ gPrimeFactors d, (1 - gCharEval χs p * (gnorm p : ℂ) ^ (-z))
  -- First prove the identity for Re(z) > 1 via finite Dirichlet convolution
  have hgt1 : ∀ z : ℂ, 1 < z.re → gLFunction χ z = E z * gLFunction χs z := by
    intro z hz
    rw [gLFunction_eq_LSeries hd hz, gLFunction_eq_LSeries hc_ne hz]
    let a : ℕ → ℂ := fun n =>
      ∑ e ∈ (gDivisors d).filter (fun e => gnorm e = n), (gMu e : ℂ) * gCharEval χs e
    have ha_fin : a =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop (gnorm d)] with n hn
      change ∑ e ∈ (gDivisors d).filter (fun e => gnorm e = n), (gMu e : ℂ) * gCharEval χs e = 0
      refine Finset.sum_eq_zero fun e he => ?_
      exfalso
      have hle := gnorm_le_of_dvd hd (mem_gDivisors.1 (Finset.mem_filter.1 he).1).2.2
      have heq := (Finset.mem_filter.1 he).2
      omega
    have ha_summ : LSeriesSummable a z := (LSeriesSummable_congr' z ha_fin).2 LSeriesSummable_zero
    have hE_sum : E z = ∑ e ∈ gDivisors d, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-z) := by
      dsimp only [E]
      have hprod : ∏ p ∈ gPrimeFactors d, (1 - gCharEval χs p * (gnorm p : ℂ) ^ (-z)) =
          ∑ S ∈ (gPrimeFactors d).powerset,
            ∏ p ∈ S, (-(gCharEval χs p * (gnorm p : ℂ) ^ (-z))) := by
        simpa only [sub_eq_add_neg, add_comm (1 : ℂ), Finset.prod_const_one, mul_one] using
          Finset.prod_add (fun p => -(gCharEval χs p * (gnorm p : ℂ) ^ (-z))) (fun _ => (1 : ℂ)) (gPrimeFactors d)
      rw [hprod]
      have hbij : ∑ S ∈ (gPrimeFactors d).powerset, ∏ p ∈ S, (-(gCharEval χs p * (gnorm p : ℂ) ^ (-z))) =
          ∑ e ∈ (gDivisors d).filter gSquarefree, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-z) := by
        refine Finset.sum_bij (fun S _ => primary (∏ p ∈ S, p)) ?_ ?_ ?_ ?_
        · intro S hS
          have hsub : S ⊆ gPrimeFactors d := Finset.mem_powerset.1 hS
          have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
            (mem_gPrimeFactors.1 (hsub hp)).2.1.2.ne_zero
          have hdvd : (∏ p ∈ S, p) ∣ d := by
            rw [(associated_prod_gPrimeFactors d hd).dvd_iff_dvd_right]
            calc (∏ p ∈ S, p) ∣ ∏ p ∈ S, p ^ gVal d p :=
                  Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
                    dvd_pow_self _ ((gVal_pos_iff hd (mem_gPrimeFactors.1 (hsub hp)).2.1.2).2
                      (mem_gPrimeFactors.1 (hsub hp)).2.2).ne'
              _ ∣ ∏ p ∈ gPrimeFactors d, p ^ gVal d p :=
                  Finset.prod_dvd_prod_of_subset _ _ _ hsub
          have hmem_div : primary (∏ p ∈ S, p) ∈ gDivisors d :=
            mem_gDivisors.2 ⟨hd, isPrimary_primary hne, (primary_associated _).dvd_iff_dvd_left.2 hdvd⟩
          have hsf : gSquarefree (primary (∏ p ∈ S, p)) := by
            refine ⟨primary_ne_zero_iff.2 hne, fun q hq => ?_⟩
            have hqq := (mem_gPrimeFactors.1 hq).2.1
            rw [gVal_primary hne hqq.2,
              gVal_prod_of_primaryPrimes (fun p hp => (mem_gPrimeFactors.1 (hsub hp)).2.1) hqq]
            split_ifs <;> omega
          exact Finset.mem_filter.2 ⟨hmem_div, hsf⟩
        · intro S1 hS1 S2 hS2 heq
          have hsub1 := Finset.mem_powerset.1 hS1
          have hsub2 := Finset.mem_powerset.1 hS2
          have hne1 : (∏ p ∈ S1, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
            (mem_gPrimeFactors.1 (hsub1 hp)).2.1.2.ne_zero
          have hne2 : (∏ p ∈ S2, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
            (mem_gPrimeFactors.1 (hsub2 hp)).2.1.2.ne_zero
          ext p
          by_cases hpp : IsPrimaryPrime p
          · have hv1 := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub1 hq)).2.1) hpp
            have hv2 := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub2 hq)).2.1) hpp
            have hveq : gVal (∏ q ∈ S1, q) p = gVal (∏ q ∈ S2, q) p := by
              rw [← gVal_primary hne1 hpp.2, heq, gVal_primary hne2 hpp.2]
            rw [hv1, hv2] at hveq
            by_cases h1 : p ∈ S1 <;> by_cases h2 : p ∈ S2 <;> simp [h1, h2] at hveq ⊢
          · exact ⟨fun h => absurd (mem_gPrimeFactors.1 (hsub1 h)).2.1 hpp,
                   fun h => absurd (mem_gPrimeFactors.1 (hsub2 h)).2.1 hpp⟩
        · intro e he
          rcases Finset.mem_filter.1 he with ⟨hed, hsf⟩
          rcases mem_gDivisors.1 hed with ⟨_, hep, hed_dvd⟩
          have hsub : gPrimeFactors e ⊆ gPrimeFactors d := fun p hp =>
            mem_gPrimeFactors.2 ⟨hd, (mem_gPrimeFactors.1 hp).2.1,
              dvd_trans (mem_gPrimeFactors.1 hp).2.2 hed_dvd⟩
          refine ⟨gPrimeFactors e, Finset.mem_powerset.2 hsub, ?_⟩
          have hprod_eq : ∏ p ∈ gPrimeFactors e, p = ∏ p ∈ gPrimeFactors e, p ^ gVal e p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have h1 : 1 ≤ gVal e p := (gVal_pos_iff (isPrimary_ne_zero hep)
              (mem_gPrimeFactors.1 hp).2.1.2).2 (mem_gPrimeFactors.1 hp).2.2
            have hle : gVal e p ≤ 1 := hsf.2 p hp
            have hval1 : gVal e p = 1 := by omega
            rw [hval1, pow_one]
          rw [hprod_eq]
          exact (associated_iff_primary_eq.1 (associated_prod_gPrimeFactors
            e (isPrimary_ne_zero hep))).symm.trans (primary_eq_self hep)
        · intro S hS
          have hsub := Finset.mem_powerset.1 hS
          have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
            (mem_gPrimeFactors.1 (hsub hp)).2.1.2.ne_zero
          have hpf : gPrimeFactors (primary (∏ p ∈ S, p)) = S := by
            ext p
            rw [gPrimeFactors_primary]
            constructor
            · intro hp
              have hpp := (mem_gPrimeFactors.1 hp).2.1
              have hv := gVal_prod_of_primaryPrimes (fun q hq => (mem_gPrimeFactors.1 (hsub hq)).2.1) hpp
              have hpos : 0 < gVal (∏ q ∈ S, q) p :=
                (gVal_pos_iff hne hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
              rw [hv] at hpos
              by_contra hnot; simp [hnot] at hpos
            · intro hp
              exact mem_gPrimeFactors.2 ⟨hne, (mem_gPrimeFactors.1 (hsub hp)).2.1,
                Finset.dvd_prod_of_mem _ hp⟩
          have hsf : gSquarefree (primary (∏ p ∈ S, p)) := by
            refine ⟨primary_ne_zero_iff.2 hne, fun q hq => ?_⟩
            have hqq := (mem_gPrimeFactors.1 hq).2.1
            rw [gVal_primary hne hqq.2,
              gVal_prod_of_primaryPrimes (fun p hp => (mem_gPrimeFactors.1 (hsub hp)).2.1) hqq]
            split_ifs <;> omega
          have hmu : (gMu (primary (∏ p ∈ S, p)) : ℂ) = (-1 : ℂ) ^ S.card := by
            unfold gMu; rw [ite_eq_left ⟨isPrimary_primary hne, hsf⟩, hpf]; push_cast; rfl
          have hch : gCharEval χs (primary (∏ p ∈ S, p)) = ∏ p ∈ S, gCharEval χs p := by
            rw [isEvenChar_primary hχs_even]
            clear hpf hsf hmu hne hS hsub
            induction S using Finset.induction_on with
            | empty => simp [gCharEval_one]
            | @insert p T hpT ih => rw [Finset.prod_insert hpT, Finset.prod_insert hpT, gCharEval_mul, ih]
          have hgn : (gnorm (primary (∏ p ∈ S, p)) : ℂ) ^ (-z) = ∏ p ∈ S, (gnorm p : ℂ) ^ (-z) := by
            rw [gnorm_primary, gnorm_prod]
            clear hpf hsf hmu hch hne hS hsub
            induction S using Finset.induction_on with
            | empty => simp
            | @insert p T hpT ih =>
              rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Nat.cast_mul,
                ← Complex.ofReal_natCast (gnorm p), ← Complex.ofReal_natCast (∏ x ∈ T, gnorm x),
                Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                Complex.ofReal_natCast, Complex.ofReal_natCast, ih]
          rw [hmu, hch, hgn, Finset.prod_neg, Finset.prod_mul_distrib]
          ring
      have hsum_all : ∑ e ∈ (gDivisors d).filter gSquarefree,
            (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-z) =
          ∑ e ∈ gDivisors d, (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-z) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : gSquarefree e <;> simp [gMu, h]
      rw [hbij, hsum_all]
    have ha_LSeries : LSeries a z = E z := by
      rw [hE_sum]
      have hsupp : ∀ n, n ∉ Finset.Icc 1 (gnorm d) → LSeries.term a z n = 0 := by
        intro n hn
        by_cases hn0 : n = 0
        · simp [hn0]
        · rw [LSeries.term_of_ne_zero hn0]
          have hgt : gnorm d < n := by
            simp only [Finset.mem_Icc, not_and, not_le] at hn
            exact hn (Nat.pos_of_ne_zero hn0)
          have ha0 : a n = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            exfalso
            have hle := gnorm_le_of_dvd hd (mem_gDivisors.1 (Finset.mem_filter.1 he).1).2.2
            have heq := (Finset.mem_filter.1 he).2
            omega
          simp [ha0]
      rw [LSeries, tsum_eq_sum hsupp]
      have hrew : ∑ n ∈ Finset.Icc 1 (gnorm d), LSeries.term a z n =
          ∑ n ∈ Finset.Icc 1 (gnorm d),
            ∑ e ∈ (gDivisors d).filter (fun e => gnorm e = n),
              (gMu e : ℂ) * gCharEval χs e * (gnorm e : ℂ) ^ (-z) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        rw [LSeries.term_of_ne_zero hn0, div_eq_mul_inv, ← Complex.cpow_neg]
        dsimp [a]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]
      rw [hrew]
      refine Finset.sum_fiberwise_of_maps_to (fun e he => ?_) _
      have hed := mem_gDivisors.1 he
      exact Finset.mem_Icc.2 ⟨(gnorm_pos_iff e).2 (isPrimary_ne_zero hed.2.1),
        gnorm_le_of_dvd hd hed.2.2⟩
    have hconv : LSeries.convolution a (gDirCoeff χs) = gDirCoeff χ := by
      funext n
      have ha_eq : ∀ k, a k = ∑ x ∈ gPrimaryNormSet k, (if x ∈ gDivisors d then (gMu x : ℂ) * gCharEval χs x else 0) := by
        intro k
        show ∑ x ∈ (gDivisors d).filter (fun e => gnorm e = k), (gMu x : ℂ) * gCharEval χs x = _
        rw [← Finset.sum_filter]
        congr 1; ext x
        simp only [Finset.mem_filter, mem_gDivisors, mem_gPrimaryNormSet]
        exact ⟨fun ⟨⟨_, hp, hdvd⟩, hn⟩ => ⟨⟨hp, hn⟩, hd, hp, hdvd⟩,
               fun ⟨⟨hp, hn⟩, _, _, hdvd⟩ => ⟨⟨hd, hp, hdvd⟩, hn⟩⟩
      have hconv_eq := gPrimaryNormSet_conv
        (fun x => if x ∈ gDivisors d then (gMu x : ℂ) * gCharEval χs x else 0)
        (gCharEval χs) n
      have ha_fun : a = fun k => ∑ x ∈ gPrimaryNormSet k,
          (if x ∈ gDivisors d then (gMu x : ℂ) * gCharEval χs x else 0) := funext ha_eq
      rw [ha_fun]
      change LSeries.convolution _ (fun k => ∑ y ∈ gPrimaryNormSet k, gCharEval χs y) n = gDirCoeff χ n
      rw [hconv_eq]
      unfold gDirCoeff
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyp := (mem_gPrimaryNormSet.1 hy).1
      have hy_ne := isPrimary_ne_zero hyp
      have hinner : ∑ e ∈ gDivisors y,
            (if e ∈ gDivisors d then (gMu e : ℂ) * gCharEval χs e else 0) * gCharEval χs (primary (y / e)) =
          gCharEval χs y * ∑ e ∈ (gDivisors y).filter (fun e => e ∈ gDivisors d), (gMu e : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        split_ifs with hed
        · have hmul : gCharEval χs e * gCharEval χs (primary (y / e)) = gCharEval χs y := by
            rw [← gCharEval_mul, ← isEvenChar_primary hχs_even, primary_mul_cofactor he, primary_eq_self hyp]
          calc ((gMu e : ℂ) * gCharEval χs e) * gCharEval χs (primary (y / e))
              = (gCharEval χs e * gCharEval χs (primary (y / e))) * (gMu e : ℂ) := by ring
            _ = gCharEval χs y * (gMu e : ℂ) := by rw [hmul]
        · ring
      rw [hinner]
      have hgcd_eq : (gDivisors y).filter (fun e => e ∈ gDivisors d) =
          gDivisors (EuclideanDomain.gcd y d) := by
        ext e
        simp only [Finset.mem_filter, mem_gDivisors]
        have hgcd_ne : EuclideanDomain.gcd y d ≠ 0 := fun h0 =>
          hy_ne (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_left y d))
        exact ⟨fun ⟨⟨_, hp, h1⟩, ⟨_, _, h2⟩⟩ => ⟨hgcd_ne, hp, EuclideanDomain.dvd_gcd h1 h2⟩,
               fun ⟨_, hp, hg⟩ => ⟨⟨hy_ne, hp, dvd_trans hg (EuclideanDomain.gcd_dvd_left y d)⟩,
                 ⟨hd, hp, dvd_trans hg (EuclideanDomain.gcd_dvd_right y d)⟩⟩⟩
      rw [hgcd_eq]
      have hgcd_ne : EuclideanDomain.gcd y d ≠ 0 := fun h0 =>
        hy_ne (zero_dvd_iff.1 (h0 ▸ EuclideanDomain.gcd_dvd_left y d))
      have hmu_sum : ∑ e ∈ gDivisors (EuclideanDomain.gcd y d), (gMu e : ℂ) =
          if IsCoprime y d then 1 else 0 := by
        have h1 : ∑ e ∈ gDivisors (EuclideanDomain.gcd y d), gMu e =
            if IsUnit (EuclideanDomain.gcd y d) then 1 else 0 := sum_gDivisors_gMu hgcd_ne
        have hunit_iff : IsUnit (EuclideanDomain.gcd y d) ↔ IsCoprime y d := by
          constructor
          · intro hu
            rw [← gCoprime_iff_isCoprime hy_ne hd]
            refine ⟨hy_ne, hd, Finset.disjoint_left.2 fun p hp1 hp2 => ?_⟩
            have hpp := (mem_gPrimeFactors.1 hp1).2.1
            have hdvd : p ∣ EuclideanDomain.gcd y d :=
              EuclideanDomain.dvd_gcd (mem_gPrimeFactors.1 hp1).2.2 (mem_gPrimeFactors.1 hp2).2.2
            exact hpp.2.not_isUnit (isUnit_of_dvd_unit hdvd hu)
          · intro hcop
            by_contra hnu
            obtain ⟨q, hq, hqg⟩ := exists_prime_and_dvd_of_not_isUnit hgcd_ne hnu
            have hqy : q ∣ y := dvd_trans hqg (EuclideanDomain.gcd_dvd_left y d)
            have hqd : q ∣ d := dvd_trans hqg (EuclideanDomain.gcd_dvd_right y d)
            rcases hcop with ⟨a, b, hab⟩
            have hq1 : q ∣ a * y + b * d := dvd_add (dvd_mul_of_dvd_right hqy a) (dvd_mul_of_dvd_right hqd b)
            rw [hab] at hq1
            exact hq.not_isUnit (isUnit_of_dvd_one hq1)
        have hcast : (∑ e ∈ gDivisors (EuclideanDomain.gcd y d), (gMu e : ℂ)) =
            ((∑ e ∈ gDivisors (EuclideanDomain.gcd y d), gMu e : ℤ) : ℂ) := by push_cast; rfl
        rw [hcast, h1]
        by_cases hcop : IsCoprime y d
        · simp [hcop, hunit_iff.2 hcop]
        · have hnu : ¬ IsUnit (EuclideanDomain.gcd y d) := mt hunit_iff.1 hcop
          simp [hcop, hnu]
      rw [hmu_sum]
      by_cases hcop : IsCoprime y d
      · rw [ite_eq_left hcop, mul_one, gPrimitiveChar_eval_of_isCoprime hd χ hcop]
      · rw [ite_eq_right hcop, mul_zero, gCharEval_eq_zero_of_not_isCoprime χ hcop]
    rw [← ha_LSeries, ← LSeries_convolution' ha_summ (LSeriesSummable_gDirCoeff hc_ne χs hz), hconv]
  -- Extend by analytic continuation on the connected open set {z : ℂ | 1/2 < z.re}
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hanL : AnalyticOnNhd ℂ (gLFunction χ) U := fun z hz => gLFunction_analyticAt hd he hχ hz
  have hanE : AnalyticOnNhd ℂ E U := by
    intro z _
    refine Finset.analyticAt_fun_prod (gPrimeFactors d) fun p hp => ?_
    have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by
      have := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2
      exact_mod_cast (by omega : 0 < gnorm p)
    have hgn_ne : (gnorm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by exact_mod_cast hgn_pos.ne')
    have hpow : AnalyticAt ℂ (fun w : ℂ => (gnorm p : ℂ) ^ (-w)) z := by
      have heq : (fun w : ℂ => (gnorm p : ℂ) ^ (-w)) = fun w : ℂ => Complex.exp (Complex.log (gnorm p : ℂ) * (-w)) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hgn_ne]
      rw [heq]
      exact (analyticAt_const.mul analyticAt_id.neg).cexp
    exact analyticAt_const.sub (analyticAt_const.mul hpow)
  have hanR : AnalyticOnNhd ℂ (fun z => E z * gLFunction χs z) U :=
    fun z hz => (hanE z hz).mul (gLFunction_analyticAt hc_ne hχs_even hχs_ne1 hz)
  have hev : gLFunction χ =ᶠ[𝓝 (2 : ℂ)] (fun z => E z * gLFunction χs z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by simp)] with z hz
    exact hgt1 z hz
  exact hanL.eqOn_of_preconnected_of_eventuallyEq hanR hU_conn
    (show (2 : ℂ) ∈ U by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num) hev hs

/-- **Uniform strip lower bound on `1 ≤ σ ≤ 2` for ALL even nonprincipal `χ mod d`**
(lifting `GaussianSiegelWalfisz.gLFunction_strip_lower` from primitive to arbitrary `d ≠ 0` and
arbitrary even `χ ≠ 1`). -/
theorem gLFunction_strip_lower_all {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-ε) ≤ ‖gLFunction χ ((σ : ℂ) + I * t)‖ := by
  obtain ⟨c1, hc1, hprim⟩ := gLFunction_strip_lower (ε := ε / 2) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨c2, hc2, heul⟩ := norm_gEulerFactor_lower_rpow (ε := ε / 2) (by linarith only [hε])
  refine ⟨c1 * c2, by positivity, fun d hd χ he hχ σ t hσ hσ2 => ?_⟩
  let cond := gConductor hd χ
  let χs := gPrimitiveChar hd χ
  have hc_prim : IsPrimary cond := gConductor_isPrimary hd χ
  have hc_ne : cond ≠ 0 := isPrimary_ne_zero hc_prim
  have hχs_prim : gIsPrimitive χs := gPrimitiveChar_isPrimitive hd χ
  have hχs_even : IsEvenChar χs := gPrimitiveChar_isEven hd he
  have hχs_ne1 : χs ≠ 1 := by
    intro h1
    apply hχ
    rw [eq_gChangeLevel_gPrimitiveChar hd χ]
    change gChangeLevel (gConductor_dvd hd χ) χs = 1
    rw [h1, gChangeLevel_one]
  have hs_re : ((σ : ℂ) + I * t).re = σ := by simp
  rw [gLFunction_eq_eulerFactor_mul_primitive hd he hχ (by rw [hs_re]; linarith only [hσ]), norm_mul,
    norm_prod]
  have hE := heul d hd (gCharEval χs) (norm_gCharEval_le_one hc_ne χs) ((σ : ℂ) + I * t)
    (by rw [hs_re]; linarith only [hσ])
  have hL := hprim cond hc_prim χs hχs_prim hχs_even hχs_ne1 σ t hσ hσ2
  have hcond_le : (gnorm cond : ℝ) ≤ (gnorm d : ℝ) := by
    exact_mod_cast gnorm_le_of_dvd hd (gConductor_dvd hd χ)
  have hX_le : ((gnorm cond : ℝ) + 2) * (|t| + 2) ≤ ((gnorm d : ℝ) + 2) * (|t| + 2) := by
    gcongr
  have hX_pos : 0 < ((gnorm cond : ℝ) + 2) * (|t| + 2) := by
    have : (0 : ℝ) ≤ gnorm cond := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ |t| := abs_nonneg t
    positivity
  have hL' : c1 * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2)) ≤ ‖gLFunction χs ((σ : ℂ) + I * t)‖ :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hX_pos hX_le (by linarith only [hε])) hc1.le).trans hL
  have hE' : c2 * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2)) ≤
      ∏ p ∈ gPrimeFactors d, ‖(1 : ℂ) - gCharEval χs p * (gnorm p : ℂ) ^ (-((σ : ℂ) + I * t))‖ := by
    refine le_trans ?_ hE
    refine mul_le_mul_of_nonneg_left ?_ hc2.le
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith only [hε])
    have ht1 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    exact le_mul_of_one_le_right (by positivity) ht1
  have hcomb : (c1 * c2) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-ε) =
      (c2 * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2))) *
      (c1 * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2))) := by
    have hpos : 0 < ((gnorm d : ℝ) + 2) * (|t| + 2) := by positivity
    calc (c1 * c2) * (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-ε)
        = (c1 * c2) * ((((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2)) *
            (((gnorm d : ℝ) + 2) * (|t| + 2)) ^ (-(ε / 2))) := by
          rw [← Real.rpow_add hpos]; congr 2; ring
      _ = _ := by ring
  rw [hcomb]
  exact mul_le_mul hE' hL' (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- **Uniform zero-free region for `m = 0, χ ≠ 1`** (all `d ≠ 0`, all even nonprincipal `χ`). -/
theorem gLFunction_zero_free_region_all {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d), IsEvenChar χ → χ ≠ 1 → ∀ s : ℂ,
        1 - c₀ * (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re →
          gLFunction χ s ≠ 0 ∧
          (s.re ≤ 2 → c₁ * (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-ε) ≤ ‖gLFunction χ s‖) := by
  have hη : 0 < ε / 8 := by linarith only [hε]
  have hη_le : ε / 8 ≤ 1 / 4 := by linarith only [hε1]
  obtain ⟨c_str, hc_str, hstr⟩ := gLFunction_strip_lower_all (ε := ε / 2) (by linarith only [hε]) (by linarith only [hε1])
  obtain ⟨K0, hK0, hder⟩ := deriv_gLFunction_norm_small_power hη hη_le
  let K : ℝ := K0 * (16 : ℝ) ^ (ε / 4)
  have hK : 0 < K := by dsimp only [K]; positivity
  let c₀ : ℝ := min (min (ε / 16) (1 / 4)) (c_str / (2 * K))
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let c₁ : ℝ := c_str / 2
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₀, c₁, hc₀, hc₁, fun d hd χ he hχ s hs => ?_⟩
  let X : ℝ := ((gnorm d : ℝ) + 2) * (|s.im| + 2)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)])
      (by linarith [abs_nonneg s.im])
  have hX0 : 0 < X := by linarith only [hX1]
  by_cases hs1 : 1 ≤ s.re
  · by_cases hs2 : s.re ≤ 2
    · have h1 := hstr d hd χ he hχ s.re s.im hs1 hs2
      have hseq : (s.re : ℂ) + I * (s.im : ℂ) = s := by apply Complex.ext <;> simp
      rw [hseq] at h1
      have hpow : X ^ (-ε) ≤ X ^ (-(ε / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      have hlo : c₁ * X ^ (-ε) ≤ ‖gLFunction χ s‖ := by
        calc c₁ * X ^ (-ε) ≤ c_str * X ^ (-ε) :=
              mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith only [hc_str]) (by positivity)
          _ ≤ c_str * X ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hpow hc_str.le
          _ ≤ ‖gLFunction χ s‖ := h1
      exact ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hlo), fun _ => hlo⟩
    · push Not at hs2
      have hne : gLFunction χ s ≠ 0 := by
        rw [gLFunction_eq_LSeries hd (by linarith only [hs2])]
        exact LSeries_gDirCoeff_ne_zero hd he (by linarith only [hs2])
      exact ⟨hne, fun h => absurd h (not_le.2 hs2)⟩
  · push Not at hs1
    let z₀ : ℂ := (1 : ℂ) + I * (s.im : ℂ)
    have hlow0 : c_str * X ^ (-(ε / 2)) ≤ ‖gLFunction χ z₀‖ := by
      have h := hstr d hd χ he hχ 1 s.im le_rfl (by norm_num)
      simpa only [z₀, X, Complex.ofReal_one] using h
    let r : ℝ := c₀ * X ^ (-ε)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hr_le_c0 : r ≤ c₀ := by
      dsimp only [r]
      have h1 : X ^ (-ε) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hX1 (show -ε ≤ 0 by linarith only [hε])
      nlinarith only [hc₀, h1]
    have hr_eps : r ≤ ε / 16 := hr_le_c0.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_qtr : r ≤ 1 / 4 := hr_le_c0.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hdist : ‖s - z₀‖ ≤ r := by
      have hdiff : s - z₀ = ((s.re - 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [z₀]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith only [hs1])]
      dsimp only [r, X] at hs ⊢
      linarith only [hs]
    have hlip : ‖gLFunction χ s - gLFunction χ z₀‖ ≤ (K * X ^ (ε / 2)) * ‖s - z₀‖ := by
      have hconv : Convex ℝ (Metric.closedBall z₀ r) := convex_closedBall z₀ r
      have hdiff : ∀ w ∈ Metric.closedBall z₀ r, DifferentiableAt ℂ (gLFunction χ) w := by
        intro w hw
        have hw_dist : ‖w - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have hw_re : 1 - r ≤ w.re := by
          have h := Complex.re_le_norm (z₀ - w)
          rw [Complex.sub_re, norm_sub_rev] at h
          simp only [z₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at h
          linarith only [h, hw_dist]
        exact gLFunction_differentiableAt hd he hχ (by linarith only [hw_re, hr_qtr])
      have hder_bd : ∀ w ∈ Metric.closedBall z₀ r, ‖deriv (gLFunction χ) w‖ ≤ K * X ^ (ε / 2) := by
        intro w hw
        have hw_dist : ‖w - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have hw_re : 1 - (ε / 8) / 2 ≤ w.re := by
          have h := Complex.re_le_norm (z₀ - w)
          rw [Complex.sub_re, norm_sub_rev] at h
          simp only [z₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero] at h
          linarith only [h, hw_dist, hr_eps]
        have hnorm_w : ‖w‖ + 2 ≤ 4 * (|s.im| + 2) := by
          have h1 := norm_add_le (w - z₀) z₀
          rw [sub_add_cancel] at h1
          have hz0 : ‖z₀‖ ≤ 1 + |s.im| := by
            have := Complex.norm_le_abs_re_add_abs_im z₀
            simp only [z₀, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
              Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
              abs_one, Complex.add_im, Complex.one_im, Complex.mul_im, one_mul, zero_add] at this
            exact this
          linarith only [h1, hw_dist, hr_qtr, hz0, abs_nonneg s.im]
        have hsq : (gnorm d : ℝ) * (‖w‖ + 2) ^ 2 ≤ 16 * X ^ 2 := by
          have h1 : (‖w‖ + 2) ^ 2 ≤ 16 * (|s.im| + 2) ^ 2 := by nlinarith only [hnorm_w, norm_nonneg w, abs_nonneg s.im]
          have hd2_ge1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
          have h2 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) ^ 2 := by nlinarith only [hd2_ge1]
          have hXsq : ((gnorm d : ℝ) + 2) ^ 2 * (|s.im| + 2) ^ 2 = X ^ 2 := by dsimp only [X]; ring
          rw [← hXsq]
          calc (gnorm d : ℝ) * (‖w‖ + 2) ^ 2
              ≤ ((gnorm d : ℝ) + 2) ^ 2 * (16 * (|s.im| + 2) ^ 2) :=
                mul_le_mul h2 h1 (by positivity) (by positivity)
            _ = 16 * (((gnorm d : ℝ) + 2) ^ 2 * (|s.im| + 2) ^ 2) := by ring
        calc ‖deriv (gLFunction χ) w‖
            ≤ K0 * ((gnorm d : ℝ) * (‖w‖ + 2) ^ 2) ^ (2 * (ε / 8)) := hder d hd χ he hχ w hw_re
          _ ≤ K0 * (16 * X ^ 2) ^ (ε / 4) := by
              rw [show 2 * (ε / 8) = ε / 4 by ring]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK0.le
          _ = K * X ^ (ε / 2) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast X 2,
                ← Real.rpow_mul hX0.le]
              dsimp only [K]; push_cast; ring_nf
      exact hconv.norm_image_sub_le_of_norm_deriv_le hdiff hder_bd
        (Metric.mem_closedBall_self hr_pos.le) (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
    have hstep : (K * X ^ (ε / 2)) * ‖s - z₀‖ ≤ (c_str / 2) * X ^ (-(ε / 2)) := by
      have hc0_le : c₀ ≤ c_str / (2 * K) := min_le_right _ _
      calc (K * X ^ (ε / 2)) * ‖s - z₀‖
          ≤ (K * X ^ (ε / 2)) * (c₀ * X ^ (-ε)) := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ ≤ (K * X ^ (ε / 2)) * ((c_str / (2 * K)) * X ^ (-ε)) := by gcongr
        _ = (c_str / 2) * (X ^ (ε / 2) * X ^ (-ε)) := by field_simp [hK.ne']
        _ = (c_str / 2) * X ^ (-(ε / 2)) := by rw [← Real.rpow_add hX0]; congr 2; ring
    have htri := norm_add_le (gLFunction χ z₀ - gLFunction χ s) (gLFunction χ s)
    rw [sub_add_cancel, norm_sub_rev] at htri
    have hlo1 : (c_str / 2) * X ^ (-(ε / 2)) ≤ ‖gLFunction χ s‖ := by linarith only [hlow0, hlip, hstep, htri]
    have hpow : X ^ (-ε) ≤ X ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
    have hlo : c₁ * X ^ (-ε) ≤ ‖gLFunction χ s‖ :=
      (mul_le_mul_of_nonneg_left hpow hc₁.le).trans hlo1
    exact ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hlo), fun _ => hlo⟩

/-- **Unified zero-free region** for ALL nontrivial compatible Gaussian Hecke Grössencharacters
`(χ, m)` (`χ ≠ 1 ∨ m ≠ 0`) and ALL `d ≠ 0`. -/
theorem gGrossenLFunctionM_zero_free_region {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
        IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) → ∀ s : ℂ,
          1 - c₀ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re →
            gGrossenLFunctionM χ m s ≠ 0 ∧
            (s.re ≤ 2 → c₁ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
              ‖gGrossenLFunctionM χ m s‖) := by
  obtain ⟨a₀, a₁, ha₀, ha₁, hne⟩ := gGrossenLFunctionM_zero_free_region_ne_zero hε hε1
  obtain ⟨b₀, b₁, hb₀, hb₁, hze⟩ := gLFunction_zero_free_region_all hε hε1
  refine ⟨min a₀ b₀, min a₁ b₁, lt_min ha₀ hb₀, lt_min ha₁ hb₁, fun d hd χ m hc hnt s hs => ?_⟩
  by_cases hm : m = 0
  · subst hm
    have hχ : χ ≠ 1 := hnt.resolve_right (by simp)
    have he : IsEvenChar χ := (isCompatibleGrossenChar_zero_iff χ).1 hc
    rw [gGrossenLFunctionM_m_zero]
    have hX_le : ((gnorm d : ℝ) + 2) * (|s.im| + 2) ≤
        ((gnorm d : ℝ) + 2) * (|((0 : ℤ) : ℝ)| + 2) * (|s.im| + 2) := by
      simp only [Int.cast_zero, abs_zero, zero_add]
      have hnn : 0 ≤ ((gnorm d : ℝ) + 2) * (|s.im| + 2) := by positivity
      linarith only [hnn]
    have hpow : (((gnorm d : ℝ) + 2) * (|((0 : ℤ) : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
        (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hX_le (by linarith only [hε])
    have hs' : 1 - b₀ * (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re := by
      have h1 : min a₀ b₀ * (((gnorm d : ℝ) + 2) * (|((0 : ℤ) : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
          b₀ * (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-ε) :=
        mul_le_mul (min_le_right _ _) hpow (by positivity) hb₀.le
      linarith only [hs, h1]
    obtain ⟨hnz, hlo⟩ := hze d hd χ he hχ s hs'
    refine ⟨hnz, fun hs2 => ?_⟩
    calc min a₁ b₁ * (((gnorm d : ℝ) + 2) * (|((0 : ℤ) : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε)
        ≤ b₁ * (((gnorm d : ℝ) + 2) * (|s.im| + 2)) ^ (-ε) :=
          mul_le_mul (min_le_right _ _) hpow (by positivity) hb₁.le
      _ ≤ ‖gLFunction χ s‖ := hlo hs2
  · have hs' : 1 - a₀ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re := by
      have h1 : min a₀ b₀ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
          a₀ * (((gnorm d : ℝ) + 2) * (|(m : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      linarith only [hs, h1]
    obtain ⟨hnz, hlo⟩ := hne d hd χ m hc hm s hs'
    exact ⟨hnz, fun hs2 => (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hlo hs2)⟩

/-- Primary-quadrant `4k`-harmonic wrapper for the uniform zero-free region. -/
theorem gGrossenLFunction_zero_free_region {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (k : ℤ),
        IsEvenChar χ → (χ ≠ 1 ∨ k ≠ 0) → ∀ s : ℂ,
          1 - c₀ * (((gnorm d : ℝ) + 2) * (|(k : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re →
            gGrossenLFunction χ k s ≠ 0 ∧
            (s.re ≤ 2 → c₁ * (((gnorm d : ℝ) + 2) * (|(k : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
              ‖gGrossenLFunction χ k s‖) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hzf⟩ := gGrossenLFunctionM_zero_free_region hε hε1
  refine ⟨c₀ * (4 : ℝ) ^ (-ε), c₁ * (4 : ℝ) ^ (-ε), by positivity, by positivity,
    fun d hd χ k he hnt s hs => ?_⟩
  have hc : IsCompatibleGrossenChar χ (4 * k) := (isCompatibleGrossenChar_mul_four_iff χ k).2 he
  have hnt' : χ ≠ 1 ∨ 4 * k ≠ 0 := hnt.imp id (fun hk => mul_ne_zero (by norm_num) hk)
  have h4k_le : |((4 * k : ℤ) : ℝ)| + 2 ≤ 4 * (|(k : ℝ)| + 2) := by
    rw [Int.cast_mul, abs_mul]; norm_num; linarith [abs_nonneg (k : ℝ)]
  have hX_le : ((gnorm d : ℝ) + 2) * (|((4 * k : ℤ) : ℝ)| + 2) * (|s.im| + 2) ≤
      4 * (((gnorm d : ℝ) + 2) * (|(k : ℝ)| + 2) * (|s.im| + 2)) := by
    have h1 := mul_le_mul_of_nonneg_left h4k_le (by positivity : 0 ≤ (gnorm d : ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |s.im| + 2)
    linarith only [h2]
  have hpow : (4 : ℝ) ^ (-ε) * (((gnorm d : ℝ) + 2) * (|(k : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤
      (((gnorm d : ℝ) + 2) * (|((4 * k : ℤ) : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hX_le (by linarith only [hε])
  have hs' : 1 - c₀ * (((gnorm d : ℝ) + 2) * (|((4 * k : ℤ) : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) ≤ s.re := by
    have h1 := mul_le_mul_of_nonneg_left hpow hc₀.le
    linarith only [hs, h1]
  obtain ⟨hnz, hlo⟩ := hzf d hd χ (4 * k) hc hnt' s hs'
  refine ⟨hnz, fun hs2 => ?_⟩
  calc c₁ * (4 : ℝ) ^ (-ε) * (((gnorm d : ℝ) + 2) * (|(k : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε)
      = c₁ * ((4 : ℝ) ^ (-ε) * (((gnorm d : ℝ) + 2) * (|(k : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε)) := by ring
    _ ≤ c₁ * (((gnorm d : ℝ) + 2) * (|((4 * k : ℤ) : ℝ)| + 2) * (|s.im| + 2)) ^ (-ε) :=
        mul_le_mul_of_nonneg_left hpow hc₁.le
    _ ≤ ‖gGrossenLFunctionM χ (4 * k) s‖ := hlo hs2

/-! ### Part 5: Principal reciprocal `gPrincipalInvL d s` (`1 / L_G(s, 1_d, 0)`) on `Re(s) ≥ 1` -/

/-- Analytic continuation of `1 / L_G(s, 1_d, 0)` to `Re(s) ≥ 1`.
At `s = 1`, `L_G(s, 1_d, 0)` has a simple pole, so `gPrincipalInvL d 1 = 0` and it is holomorphic
on all of `Re(s) ≥ 1`. -/
def gPrincipalInvL (d : GaussianInt) (s : ℂ) : ℂ :=
  ((s - 1) / OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s) *
    (chi4.LFunction s)⁻¹ * (gEulerFactor d s)⁻¹

lemma gEulerFactor_analyticAt (d : GaussianInt) (s : ℂ) :
    AnalyticAt ℂ (gEulerFactor d) s := by
  unfold gEulerFactor
  refine Finset.analyticAt_fun_prod (gPrimeFactors d) fun p hp => ?_
  have hgn_ne : (gnorm p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by
    have := gnorm_prime_ge_two (mem_gPrimeFactors.1 hp).2.1.2; omega)
  have hpow : AnalyticAt ℂ (fun w : ℂ => (gnorm p : ℂ) ^ (-w)) s := by
    have heq : (fun w : ℂ => (gnorm p : ℂ) ^ (-w)) =
        fun w : ℂ => Complex.exp (Complex.log (gnorm p : ℂ) * (-w)) := by
      ext w; rw [Complex.cpow_def_of_ne_zero hgn_ne]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id.neg).cexp
  exact analyticAt_const.sub hpow

lemma gEulerFactor_ne_zero_of_re_ge {d : GaussianInt} (hd : d ≠ 0) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    gEulerFactor d s ≠ 0 := by
  obtain ⟨c, hc, hlow⟩ := norm_gEulerFactor_lower_rpow (ε := 1) zero_lt_one
  have h := hlow d hd (fun _ => 1) (fun _ => by simp) s hs
  simp only [one_mul] at h
  rw [← norm_pos_iff, gEulerFactor, norm_prod]
  exact lt_of_lt_of_le (by positivity) h

lemma gPrincipalInvL_analyticAt {d : GaussianInt} (hd : d ≠ 0) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (gPrincipalInvL d) s := by
  unfold gPrincipalInvL
  have h1 : AnalyticAt ℂ (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) s :=
    (OAI.LargePrimeGaps.poleRemovedL_differentiable 1).analyticAt s
  have h1ne : OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
    OAI.LargePrimeGaps.poleRemovedL_ne_zero 1 hs
  have h2 : AnalyticAt ℂ chi4.LFunction s :=
    (DirichletCharacter.differentiable_LFunction chi4_ne_one).analyticAt s
  have h2ne : chi4.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) hs
  have h3 : AnalyticAt ℂ (gEulerFactor d) s := gEulerFactor_analyticAt d s
  have h3ne : gEulerFactor d s ≠ 0 := gEulerFactor_ne_zero_of_re_ge hd (by linarith only [hs])
  exact (((analyticAt_id.sub analyticAt_const).div h1 h1ne).mul (h2.inv h2ne)).mul (h3.inv h3ne)

lemma gPrincipalInvL_eq_LSeries_gMuCoeff {d : GaussianInt} (hd : d ≠ 0)
    {s : ℂ} (hs : 1 < s.re) :
    gPrincipalInvL d s = LSeries (gMuCoeff (1 : GaussianChar d)) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hpr : OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s := by
    unfold OAI.LargePrimeGaps.poleRemovedL
    rw [ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have hinv_z : (s - 1) / OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s =
      (riemannZeta s)⁻¹ := by
    rw [hpr, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.2 hs1), one_mul]
  have hL : LSeries (gDirCoeff (1 : GaussianChar d)) s =
      gEulerFactor d s * (riemannZeta s * chi4.LFunction s) := by
    rw [LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta hd hs, gZeta]
  have hmu_mul : LSeries (gMuCoeff (1 : GaussianChar d)) s * LSeries (gDirCoeff (1 : GaussianChar d)) s = 1 := by
    rw [← LSeries_convolution' (LSeriesSummable_gMuCoeff hd 1 hs) (LSeriesSummable_gDirCoeff hd 1 hs),
      gMuCoeff_conv_gDirCoeff isEvenChar_one, LSeries_delta]
    rfl
  have hmu_eq : LSeries (gMuCoeff (1 : GaussianChar d)) s = (LSeries (gDirCoeff (1 : GaussianChar d)) s)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmu_mul
  rw [hmu_eq, hL, gPrincipalInvL, hinv_z, mul_inv, mul_inv]
  ring

/-- Uniform strip lower bound for `poleRemovedL (1 : DirichletCharacter ℂ 1)` on `1 ≤ σ ≤ 2`,
retaining the linear growth factor `(|t| + 2)` from `(s - 1)`. -/
lemma poleRemovedL_one_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c * (|t| + 2) * (|t| + 2) ^ (-ε) ≤
        ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t)‖ := by
  obtain ⟨c_hi, hc_hi, hhi⟩ := OAI.LargePrimeGaps.zeta_high_strip_lower hε hε1
  let Box : Set ℂ := {s : ℂ | s.re ∈ Set.Icc (1 : ℝ) 2 ∧ s.im ∈ Set.Icc (-1 : ℝ) 1}
  have hBox_comp : IsCompact Box := by
    have heq : Box = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext s; simp [Box]; tauto
    rw [heq]
    exact (Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage).2 (isCompact_Icc.prod isCompact_Icc)
  have hBox_ne : Box.Nonempty := ⟨1, ⟨by simp, by simp⟩⟩
  have hcont : ContinuousOn (fun s : ℂ => ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s‖) Box :=
    (OAI.LargePrimeGaps.poleRemovedL_differentiable 1).continuous.norm.continuousOn
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hBox_comp.exists_isMinOn hBox_ne hcont
  let c_lo : ℝ := ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) s₀‖
  have hc_lo : 0 < c_lo := norm_pos_iff.2 (OAI.LargePrimeGaps.poleRemovedL_ne_zero 1 hs₀_mem.1.1)
  refine ⟨min (c_hi / 3) (c_lo / 3), lt_min (by positivity) (by positivity), fun σ t hσ hσ2 => ?_⟩
  by_cases ht : 1 ≤ |t|
  · have hs1 : (σ : ℂ) + I * t ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      rw [him, abs_zero] at ht; norm_num at ht
    have hpr : OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t) =
        (((σ : ℂ) + I * t) - 1) * riemannZeta ((σ : ℂ) + I * t) := by
      unfold OAI.LargePrimeGaps.poleRemovedL
      rw [ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [hpr, norm_mul]
    have hsub_ge : (|t| + 2) / 3 ≤ ‖((σ : ℂ) + I * t) - 1‖ := by
      have him := Complex.abs_im_le_norm (((σ : ℂ) + I * t) - 1)
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add,
        Complex.one_im, sub_zero] at him
      linarith only [ht, him]
    calc min (c_hi / 3) (c_lo / 3) * (|t| + 2) * (|t| + 2) ^ (-ε)
        ≤ (c_hi / 3) * (|t| + 2) * (|t| + 2) ^ (-ε) := by gcongr; exact min_le_left _ _
      _ = ((|t| + 2) / 3) * (c_hi * (|t| + 2) ^ (-ε)) := by ring
      _ ≤ ‖((σ : ℂ) + I * t) - 1‖ * ‖riemannZeta ((σ : ℂ) + I * t)‖ :=
          mul_le_mul hsub_ge (hhi σ t hσ hσ2 ht) (by positivity) (norm_nonneg _)
  · push Not at ht
    have hmem : (σ : ℂ) + I * t ∈ Box := by
      change ((σ : ℂ) + I * t).re ∈ Set.Icc (1 : ℝ) 2 ∧ ((σ : ℂ) + I * t).im ∈ Set.Icc (-1 : ℝ) 1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, one_mul, zero_add, Set.mem_Icc]
      exact ⟨⟨hσ, hσ2⟩, abs_le.1 ht.le⟩
    have hpow : (|t| + 2) ^ (-ε) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le h1 (show -ε ≤ 0 by linarith only [hε])
    have ht3 : |t| + 2 ≤ 3 := by linarith only [ht]
    calc min (c_hi / 3) (c_lo / 3) * (|t| + 2) * (|t| + 2) ^ (-ε)
        ≤ (c_lo / 3) * 3 * 1 := by
          refine mul_le_mul (mul_le_mul (min_le_right _ _) ht3 (by positivity) (by positivity))
            hpow (by positivity) (by positivity)
      _ = c_lo := by ring
      _ ≤ ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t)‖ := hs₀_min hmem

/-- Derivative bound for `poleRemovedL (1 : DirichletCharacter ℂ 1)` on `Re(s) ≥ 1 - ε/2`. -/
lemma deriv_poleRemovedL_one_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1 - ε / 4 ≤ s.re →
      ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) s‖ ≤
        K * (‖s‖ + 2) ^ (2 * ε + 1) := by
  obtain ⟨Kz, hKz, hz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds hε (by linarith only [hε1])
  have hval : ∀ w : ℂ, 1 - ε / 2 ≤ w.re →
      ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w‖ ≤
        (Kz + 1) * (‖w‖ + 2) ^ (2 * ε + 1) := by
    intro w hw
    have hw_pos : 0 < w.re := by linarith only [hw, hε1]
    have hpr_eq : OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) w =
        (w - 1) * OAI.LargePrimeGaps.zetaRegular w + 1 := by
      by_cases hw1 : w = 1
      · subst hw1
        unfold OAI.LargePrimeGaps.poleRemovedL
        rw [ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
        simp
      · unfold OAI.LargePrimeGaps.poleRemovedL
        rw [ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw1,
          DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        have hreg := OAI.LargePrimeGaps.zetaRegular_eq hw_pos hw1
        have hsub : w - 1 ≠ 0 := sub_ne_zero.2 hw1
        calc (w - 1) * riemannZeta w
            = (w - 1) * (OAI.LargePrimeGaps.zetaRegular w + 1 / (w - 1)) := by
              congr 1; linear_combination -hreg
          _ = (w - 1) * OAI.LargePrimeGaps.zetaRegular w + 1 := by field_simp [hsub]
    rw [hpr_eq]
    have hz1 := (hz w hw).1
    have hw1_le : ‖w - 1‖ ≤ ‖w‖ + 2 := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖w‖ + 1 := by simp
        _ ≤ ‖w‖ + 2 := by linarith only
    have hpow_ge1 : (1 : ℝ) ≤ (‖w‖ + 2) ^ (2 * ε + 1) :=
      Real.one_le_rpow (by linarith [norm_nonneg w]) (by positivity)
    have hpow_eq : (‖w‖ + 2) * (‖w‖ + 2) ^ (2 * ε) = (‖w‖ + 2) ^ (2 * ε + 1) := by
      have hpos : 0 < ‖w‖ + 2 := by positivity
      calc (‖w‖ + 2) * (‖w‖ + 2) ^ (2 * ε)
          = (‖w‖ + 2) ^ (1 : ℝ) * (‖w‖ + 2) ^ (2 * ε) := by rw [Real.rpow_one]
        _ = (‖w‖ + 2) ^ (1 + 2 * ε) := (Real.rpow_add hpos 1 (2 * ε)).symm
        _ = (‖w‖ + 2) ^ (2 * ε + 1) := by ring_nf
    calc ‖(w - 1) * OAI.LargePrimeGaps.zetaRegular w + 1‖
        ≤ ‖w - 1‖ * ‖OAI.LargePrimeGaps.zetaRegular w‖ + 1 := by
          simpa only [norm_mul, norm_one] using norm_add_le ((w - 1) * OAI.LargePrimeGaps.zetaRegular w) 1
      _ ≤ (‖w‖ + 2) * (Kz * (‖w‖ + 2) ^ (2 * ε)) + 1 := by gcongr
      _ = Kz * (‖w‖ + 2) ^ (2 * ε + 1) + 1 := by rw [← hpow_eq]; ring
      _ ≤ Kz * (‖w‖ + 2) ^ (2 * ε + 1) + (‖w‖ + 2) ^ (2 * ε + 1) := by linarith only [hpow_ge1]
      _ = (Kz + 1) * (‖w‖ + 2) ^ (2 * ε + 1) := by ring
  refine ⟨(Kz + 1) * (2 : ℝ) ^ (2 * ε + 1) / (ε / 4), by positivity, fun s hs => ?_⟩
  have hε4 : 0 < ε / 4 := by positivity
  have hdiff : DiffContOnCl ℂ (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1))
      (Metric.ball s (ε / 4)) :=
    (OAI.LargePrimeGaps.poleRemovedL_differentiable 1).differentiableOn.diffContOnCl
  have hbnd : ∀ z ∈ Metric.sphere s (ε / 4),
      ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z‖ ≤
        (Kz + 1) * (2 : ℝ) ^ (2 * ε + 1) * (‖s‖ + 2) ^ (2 * ε + 1) := by
    intro z hz
    have hdist := Metric.mem_sphere.1 hz
    have hzr : 1 - ε / 2 ≤ z.re := by
      have h := Complex.re_le_norm (s - z)
      rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at h
      linarith only [h, hdist, hs]
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this
      linarith only [this, hε1, norm_nonneg s]
    calc ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) z‖
        ≤ (Kz + 1) * (‖z‖ + 2) ^ (2 * ε + 1) := hval z hzr
      _ ≤ (Kz + 1) * (2 * (‖s‖ + 2)) ^ (2 * ε + 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnorm (by positivity)) (by positivity)
      _ = (Kz + 1) * (2 : ℝ) ^ (2 * ε + 1) * (‖s‖ + 2) ^ (2 * ε + 1) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε4 hdiff hbnd
  convert hder using 1
  ring

end

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

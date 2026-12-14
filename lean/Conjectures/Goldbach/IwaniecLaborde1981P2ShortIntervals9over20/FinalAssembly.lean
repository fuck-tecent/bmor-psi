import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LabordeWeight
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveBridge
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergTwoDim
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.ProfileDecomp
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.MertensSum
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.MainTermEval
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.FinalSieveBounds

open Finset BigOperators MeasureTheory
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Standalone bounds on `labordeTerm3`, `labordeTerm4Low`, and `labordeTerm4High` -/

theorem bound_term3 (hBil : BilinearRemProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        labordeTerm3 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal ≤
          ((y / 2) * (6 / Real.log D)) * (idealI3 bFinal + 1 / 10000) := by
  let η : ℝ := min (1 / 500000) ((1 / 500000) / Real.exp (-Real.eulerMascheroniConstant))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (by norm_num) (Real.exp_pos _))
  have hη_le : η ≤ 1 / 500000 := min_le_left _ _
  have hη_exp : Real.exp (-Real.eulerMascheroniConstant) * η ≤ 1 / 500000 := by
    have hmr : η ≤ (1 / 500000) / Real.exp (-Real.eulerMascheroniConstant) :=
      min_le_right (1 / 500000 : ℝ) _
    have hexp_pos : 0 < Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_pos (-Real.eulerMascheroniConstant)
    have hmul := mul_le_mul_of_nonneg_left hmr hexp_pos.le
    rwa [mul_div_cancel₀ _ hexp_pos.ne'] at hmul
  obtain ⟨X_hi, hX_hi, hS_hi⟩ := siftSum_weighted_upper hBil epsLin η
    (by norm_num [epsLin]) (by norm_num [epsLin]) hη
  obtain ⟨X_pr, hX_pr, hPr⟩ := sum_inv_prime_crude
  obtain ⟨D_m, _hD_m, hMert3⟩ := prime_sum_continuous_upper
    (α := 1 / 6) (β := (bFinal + 1) / 12) (η := 1 / 100000)
    (by norm_num) (by norm_num [bFinal, ilB]) (by norm_num)
    (g := fun t => ((bFinal + 1) / 6 - 2 * t) * Fnorm ((1 - t) / t) / t)
    (by
      have hF : ContinuousOn (fun t : ℝ => Fnorm ((1 - t) / t))
          (Set.Icc (1 / 6 : ℝ) ((bFinal + 1) / 12)) := by
        refine (continuousOn_Fnorm (a := 1) (b := 5) (by norm_num)).comp
          ((continuous_const.sub continuous_id).continuousOn.div continuousOn_id
            fun t ht => by linarith [ht.1]) ?_
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hb5 : (bFinal + 1) / 12 ≤ 1 / 2 := by norm_num [bFinal, ilB]
        exact ⟨by rw [le_div_iff₀ ht0]; linarith [ht.2], by rw [div_le_iff₀ ht0]; linarith [ht.1]⟩
      exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul hF).div
        continuousOn_id fun t ht => by linarith [ht.1])
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hb5 : (bFinal + 1) / 12 < 1 := by norm_num [bFinal, ilB]
      have h1 : 0 ≤ (bFinal + 1) / 6 - 2 * t := by linarith [ht.2]
      have h2 : 0 ≤ Fnorm ((1 - t) / t) := Fnorm_nonneg (div_pos (by linarith [ht.2]) ht0)
      positivity)
  obtain ⟨X_D, hX_D, hpow_D⟩ := rpow_eventually_ge_final deltaFinal (max 16 D_m)
    (by norm_num [deltaFinal, epsLin, ilDelta])
  obtain ⟨X_z, hX_z, hpow_z⟩ := rpow_eventually_ge_final (deltaFinal / 6) 2
    (by norm_num [deltaFinal, epsLin, ilDelta])
  let X₀ : ℝ := max (max X_hi X_pr) (max X_D X_z)
  have hX₀ : 16 ≤ X₀ := le_trans hX_hi (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hx0 : 0 < x := by linarith [le_trans hX₀ hx]
  have hD1 : 1 < D := hbas.2.2.2.1
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hD6_ge2 : 2 ≤ D ^ ((1 : ℝ) / 6) := by
    dsimp [D]; rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow_z x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  set scale : ℝ := (y / 2) * (6 / Real.log D)
  have hscale_pos : 0 < scale := by positivity
  unfold labordeTerm3
  set S3 := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / (2 * 6)))
  let w3 : ℕ → ℝ := fun p => bFinal + 1 - 2 * 6 * Real.log (p : ℝ) / Real.log D
  have hS3_prop : ∀ p ∈ S3,
      p.Prime ∧
      1 / 6 ≤ Real.log (p : ℝ) / Real.log D ∧
      Real.log (p : ℝ) / Real.log D ≤ (bFinal + 1) / 12 ∧
      0 < Real.log (p : ℝ) ∧
      Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
        (1 - Real.log (p : ℝ) / Real.log D) / (Real.log (p : ℝ) / Real.log D) ∧
      101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) ∧
      Real.log (D / (p : ℝ)) / Real.log (p : ℝ) ≤ 5 ∧
      0 ≤ w3 p ∧ w3 p ≤ 6 := by
    intro p hp
    obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have hlp_lo : 1 / 6 ≤ Real.log (p : ℝ) / Real.log D := by
      rw [le_div_iff₀ hlogD]
      have := Real.log_le_log (by positivity) hplo
      rwa [Real.log_rpow (by linarith)] at this
    have hlp_hi : Real.log (p : ℝ) / Real.log D ≤ (bFinal + 1) / 12 := by
      rw [div_le_iff₀ hlogD]
      have := Real.log_le_log hp_pos hphi
      rw [Real.log_rpow (by linarith)] at this; linarith
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith [le_trans hD6_ge2 hplo])
    have harg_eq : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
        (1 - Real.log (p : ℝ) / Real.log D) / (Real.log (p : ℝ) / Real.log D) := by
      rw [Real.log_div (by linarith) hp_pos.ne']
      field_simp [hlogD.ne', hlogp_pos.ne']
    have ht0 : 0 < Real.log (p : ℝ) / Real.log D := by linarith
    have harg_lo : 101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
      rw [harg_eq, le_div_iff₀ ht0]
      have : (201 / 100 : ℝ) * ((bFinal + 1) / 12) ≤ 1 := by norm_num [bFinal, ilB]
      linarith
    have harg_hi : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) ≤ 5 := by
      rw [harg_eq, div_le_iff₀ ht0]; linarith
    have hw_nn : 0 ≤ w3 p := by
      dsimp [w3]
      have : 2 * 6 * Real.log (p : ℝ) / Real.log D = 12 * (Real.log (p : ℝ) / Real.log D) := by ring
      linarith
    have hw_le6 : w3 p ≤ 6 := by
      dsimp [w3]
      have : 0 ≤ 2 * 6 * Real.log (p : ℝ) / Real.log D := by positivity
      have : bFinal + 1 ≤ 6 := by norm_num [bFinal, ilB]
      linarith
    exact ⟨hpP, hlp_lo, hlp_hi, hlogp_pos, harg_eq, harg_lo, harg_hi, hw_nn, hw_le6⟩
  have h1 : ∑ p ∈ S3, w3 p * siftSum (fWeight rFinal x y) ⌊x⌋₊ p p ≤
      (∑ p ∈ S3, w3 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + η))) +
      η * 6 * (y / Real.log x) := by
    refine hS_hi x y D (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
      hbas.1 hbas.2.1 hbas.2.2.1 S3 w3 (fun p => p) 6 (by norm_num) ?_
    intro p hp
    obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
    have hsp := hS3_prop p hp
    have hp_yCut : (p : ℝ) ≤ y * x ^ (-2 * epsLin) := by
      rw [← hbas.2.2.2.2.2.2.1, hbas.2.2.2.2.2.2.2.1]
      exact le_trans hphi (Real.rpow_le_rpow_of_exponent_le hD1.le
        (by norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]))
    exact ⟨hpP, hp_yCut, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2,
      hpP.two_le, le_rfl, le_trans hbas.2.2.2.2.2.1 hplo,
      hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩
  have h2 : ∑ p ∈ S3, w3 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + η)) ≤
      scale * ((∑ p ∈ S3,
        (((bFinal + 1) / 6 - 2 * (Real.log (p : ℝ) / Real.log D)) *
          Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / (Real.log (p : ℝ) / Real.log D)) /
          (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) +
        (6 / 500000) * ∑ p ∈ S3, (1 : ℝ) / (p : ℝ)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsp := hS3_prop p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hsp.1.pos
    have hlogp_pos := hsp.2.2.2.1
    have harg_eq := hsp.2.2.2.2.1
    have hmul_u := exp_neg_gamma_mul_suzukiUpper (by linarith [hsp.2.2.2.2.2.1]) hsp.2.2.2.2.2.2.1
    have hmain_p : w3 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) *
        suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ))) =
        scale * ((((bFinal + 1) / 6 - 2 * (Real.log (p : ℝ) / Real.log D)) *
          Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / (Real.log (p : ℝ) / Real.log D)) /
          (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) := by
      rw [show w3 p * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) *
          suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ))) =
        w3 p * ((y / 2) / (p : ℝ)) * (1 / Real.log (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) *
            suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ))) by ring,
        hmul_u, harg_eq]
      dsimp [w3, scale]
      field_simp [hlogD.ne', hlogp_pos.ne', hp_pos.ne']
    have hinv_p : 1 / Real.log (p : ℝ) ≤ 6 / Real.log D := by
      rw [show (6 : ℝ) / Real.log D = 1 / ((1 / 6 : ℝ) * Real.log D) by field_simp [hlogD.ne']]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := (le_div_iff₀ hlogD).mp hsp.2.1; linarith
    have herr_p : w3 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) * η) ≤
        scale * ((6 / 500000) * (1 / (p : ℝ))) := by
      have hrew_e : w3 p * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) * η) =
          w3 p * ((y / 2) / (p : ℝ)) * (1 / Real.log (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) * η) := by ring
      rw [hrew_e]
      have hA : w3 p * ((y / 2) / (p : ℝ)) * (1 / Real.log (p : ℝ)) ≤
          6 * ((y / 2) / (p : ℝ)) * (6 / Real.log D) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsp.2.2.2.2.2.2.2.2 (by positivity)) hinv_p
          (by positivity) (by positivity)
      have hB := mul_le_mul hA hη_exp (by have := Real.exp_pos (-Real.eulerMascheroniConstant); positivity)
        (by positivity)
      have hC : 6 * ((y / 2) / (p : ℝ)) * (6 / Real.log D) * (1 / 500000) =
          scale * ((6 / 500000) * (1 / (p : ℝ))) := by dsimp [scale]; ring
      linarith
    have hsplit_p : w3 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) + η)) =
        w3 p * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) *
          suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (p : ℝ))) +
        w3 p * (((y / 2) / (p : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / Real.log (p : ℝ)) * η) := by ring
    linarith
  have hS3_eq : S3 = (Finset.Icc 1 ⌊D ^ ((bFinal + 1) / 12)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / 12)) := by
    have hS3_aux : S3 = (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((bFinal + 1) / 12)) := by
      dsimp [S3]
      rw [show (bFinal + 1) / (2 * 6) = (bFinal + 1) / 12 by ring]
    rw [hS3_aux]
    exact prime_filter_Icc_eq (le_trans
      (rpow_le_self_of_one_lt hD1 (by norm_num [bFinal, ilB]))
      hbas.2.2.2.2.2.2.2.2.2)
  have hm3 : ∑ p ∈ S3,
      (((bFinal + 1) / 6 - 2 * (Real.log (p : ℝ) / Real.log D)) *
        Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / (Real.log (p : ℝ) / Real.log D)) /
        (Real.log (p : ℝ) / Real.log D)) / (p : ℝ) ≤
      idealI3 bFinal + 1 / 100000 := by
    rw [hS3_eq]
    have hm := hMert3 D (le_trans (le_max_right 16 D_m)
      (hpow_D x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)))
    have heq_int : (∫ t in (1 / 6 : ℝ)..((bFinal + 1) / 12),
        (((bFinal + 1) / 6 - 2 * t) * Fnorm ((1 - t) / t) / t) / t) = idealI3 bFinal := by
      unfold idealI3; refine intervalIntegral.integral_congr fun t _ => by ring
    rwa [heq_int] at hm
  have hpr3 : ∑ p ∈ S3, (1 : ℝ) / (p : ℝ) ≤ 3 := by
    refine hPr x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx) S3 fun p hp => ?_
    obtain ⟨_, hpP, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨hpP, hlo, le_trans hhi (rpow_le_self_of_one_lt hD1 (by norm_num [bFinal, ilB]))⟩
  have hy_pos_log : 0 ≤ y / Real.log x := by have := Real.log_pos (by linarith [le_trans hX₀ hx] : (1 : ℝ) < x); positivity
  have hyx : y / Real.log x ≤ scale := hbas.2.2.2.2.2.2.2.2.1
  have hyx_err : η * 6 * (y / Real.log x) ≤ (6 / 500000) * scale := by
    have hA : η * 6 * (y / Real.log x) ≤ (6 / 500000) * (y / Real.log x) := by nlinarith [hη_le]
    nlinarith [hyx]
  have h2' := mul_le_mul_of_nonneg_left (show
    (∑ p ∈ S3, (((bFinal + 1) / 6 - 2 * (Real.log (p : ℝ) / Real.log D)) *
        Fnorm ((1 - Real.log (p : ℝ) / Real.log D) / (Real.log (p : ℝ) / Real.log D)) /
        (Real.log (p : ℝ) / Real.log D)) / (p : ℝ)) +
      (6 / 500000) * ∑ p ∈ S3, (1 : ℝ) / (p : ℝ) ≤
    idealI3 bFinal + 1 / 100000 + (6 / 500000) * 3 by linarith) hscale_pos.le
  have h2'' : scale * (idealI3 bFinal + 1 / 100000 + (6 / 500000) * 3) + (6 / 500000) * scale ≤
      scale * (idealI3 bFinal + 1 / 10000) := by nlinarith [hscale_pos]
  change ∑ p ∈ S3, w3 p * siftSum (fWeight rFinal x y) ⌊x⌋₊ p p ≤
      scale * (idealI3 bFinal + 1 / 10000)
  linarith [h1, h2, h2', h2'', hyx_err]

theorem bound_term4Low (hBil : BilinearRemProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        let yCut : ℝ := x ^ thetaFinal
        labordeTerm4Low (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut ≤
          ((y / 2) * (6 / Real.log D)) * (idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 10000) := by
  let η : ℝ := min (1 / 500000) ((1 / 500000) / Real.exp (-Real.eulerMascheroniConstant))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (by norm_num) (Real.exp_pos _))
  have hη_le : η ≤ 1 / 500000 := min_le_left _ _
  have hη_exp : Real.exp (-Real.eulerMascheroniConstant) * η ≤ 1 / 500000 := by
    have hmr : η ≤ (1 / 500000) / Real.exp (-Real.eulerMascheroniConstant) :=
      min_le_right (1 / 500000 : ℝ) _
    have hexp_pos : 0 < Real.exp (-Real.eulerMascheroniConstant) :=
      Real.exp_pos (-Real.eulerMascheroniConstant)
    have hmul := mul_le_mul_of_nonneg_left hmr hexp_pos.le
    rwa [mul_div_cancel₀ _ hexp_pos.ne'] at hmul
  obtain ⟨X_hi, hX_hi, hS_hi⟩ := siftSum_weighted_upper hBil epsLin η
    (by norm_num [epsLin]) (by norm_num [epsLin]) hη
  obtain ⟨X_fn, hX_fn, hFn⟩ := Fnorm_uniform_shift (η := 1 / 500000) (by norm_num)
  obtain ⟨X_pr, hX_pr, hPr⟩ := sum_inv_prime_crude
  obtain ⟨D_m, _hD_m, hMert4⟩ := prime_sum_continuous_upper_lt
    (α := bFinal / 6) (β := thetaFinal / deltaFinal) (η := 1 / 100000)
    (by norm_num [bFinal, ilB])
    (by norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta])
    (by norm_num)
    (g := fun t => (cFinal - 6 * t) * Fnorm (6 - 6 * t))
    (by
      have hF : ContinuousOn (fun t : ℝ => Fnorm (6 - 6 * t))
          (Set.Icc (bFinal / 6) (thetaFinal / deltaFinal)) := by
        refine (continuousOn_Fnorm (a := 6 * (1 - thetaFinal / deltaFinal)) (b := 6 - bFinal)
          (by norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta])).comp
          (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn ?_
        intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.mul hF)
    (fun t ht => by
      have h1 : 0 ≤ cFinal - 6 * t := by
        have : thetaFinal / deltaFinal < cFinal / 6 := by
          norm_num [cFinal, bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]
        linarith [ht.2]
      have h2 : 0 ≤ Fnorm (6 - 6 * t) := Fnorm_nonneg (by
        have : thetaFinal / deltaFinal < 1 := by
          norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta]
        linarith [ht.2])
      exact mul_nonneg h1 h2)
  obtain ⟨X_D, hX_D, hpow_D⟩ := rpow_eventually_ge_final deltaFinal (max 16 D_m)
    (by norm_num [deltaFinal, epsLin, ilDelta])
  obtain ⟨X_z, hX_z, hpow_z⟩ := rpow_eventually_ge_final (deltaFinal / 6) 2
    (by norm_num [deltaFinal, epsLin, ilDelta])
  let X₀ : ℝ := max (max X_hi X_fn) (max X_pr (max X_D X_z))
  have hX₀ : 16 ≤ X₀ := le_trans hX_hi (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D yCut
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hx0 : 0 < x := by linarith [le_trans hX₀ hx]
  have hD1 : 1 < D := hbas.2.2.2.1
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hD6_ge2 : 2 ≤ D ^ ((1 : ℝ) / 6) := by
    dsimp [D]; rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow_z x (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)
  have hXhi : X_hi ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hXfn : X_fn ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hXpr : X_pr ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  set scale : ℝ := (y / 2) * (6 / Real.log D)
  have hscale_pos : 0 < scale := by positivity
  have hyCut_y : yCut = y * x ^ (-2 * epsLin) := hbas.2.2.2.2.2.2.1
  have hyCut_D : yCut = D ^ (thetaFinal / deltaFinal) := hbas.2.2.2.2.2.2.2.1
  unfold labordeTerm4Low
  set S4 := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ D ^ (bFinal / 6) ≤ (p : ℝ) ∧ (p : ℝ) < yCut)
  let w4 : ℕ → ℝ := fun p => cFinal - 6 * Real.log (p : ℝ) / Real.log D
  have hS4_prop : ∀ p ∈ S4,
      p.Prime ∧ D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) ∧ 0 ≤ w4 p ∧ w4 p ≤ 1 ∧
      101 / 100 ≤ Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ∧
      Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ≤ 5 ∧
      Fnorm (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) ≤
        Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 1 / 500000 := by
    intro p hp
    obtain ⟨_, hpP, hplo, hphi⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
    have hplo6 : D ^ ((1 : ℝ) / 6) ≤ (p : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num [bFinal, ilB])) hplo
    have hp_ltD : (p : ℝ) < D := lt_of_lt_of_le hphi (by
      rw [hyCut_D]
      exact rpow_le_self_of_one_lt hD1
        (by norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta]))
    have hlp_lo : bFinal / 6 ≤ Real.log (p : ℝ) / Real.log D := by
      rw [le_div_iff₀ hlogD]
      have := Real.log_le_log (by positivity) hplo
      rwa [Real.log_rpow (by linarith)] at this
    have hlp_hi : Real.log (p : ℝ) / Real.log D ≤ thetaFinal / deltaFinal := by
      rw [div_le_iff₀ hlogD]
      rw [hyCut_D] at hphi
      have := Real.log_le_log hp_pos hphi.le
      rwa [Real.log_rpow (by linarith)] at this
    have h102 : 102 / 100 < 6 * (1 - thetaFinal / deltaFinal) := by
      norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta]
    have hb1 : 1 ≤ bFinal := by norm_num [bFinal, ilB]
    have hres := hFn x hXfn (1 / 6) (p : ℝ) le_rfl (by norm_num) hplo6 hp_ltD
      (by linarith) (by linarith)
    have harg : (1 - Real.log (p : ℝ) / Real.log D) / (1 / 6 : ℝ) =
        6 - 6 * (Real.log (p : ℝ) / Real.log D) := by ring
    rw [harg] at hres
    have hw_nn : 0 ≤ w4 p := by
      dsimp [w4]
      have : thetaFinal / deltaFinal < cFinal / 6 := by
        norm_num [cFinal, bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]
      linarith [show 6 * Real.log (p : ℝ) / Real.log D = 6 * (Real.log (p : ℝ) / Real.log D) by ring]
    have hw_le1 : w4 p ≤ 1 := by
      dsimp [w4]
      have : cFinal - bFinal ≤ 1 := by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
      linarith [show 6 * Real.log (p : ℝ) / Real.log D = 6 * (Real.log (p : ℝ) / Real.log D) by ring]
    exact ⟨hpP, hplo6, hw_nn, hw_le1, hres.1, hres.2.1, hres.2.2⟩
  have h1 : ∑ p ∈ S4, w4 p * siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ ((1 : ℝ) / 6)⌉₊ ≤
      (∑ p ∈ S4, w4 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η))) +
      η * 1 * (y / Real.log x) := by
    refine hS_hi x y D hXhi hbas.1 hbas.2.1 hbas.2.2.1 S4 w4 (fun _ => ⌈D ^ ((1 : ℝ) / 6)⌉₊) 1
      (by norm_num) ?_
    intro p hp
    obtain ⟨_, hpP, _, hphi⟩ := Finset.mem_filter.mp hp
    have hsp := hS4_prop p hp
    exact ⟨hpP, by rw [← hyCut_y]; exact hphi.le, hsp.2.2.1, hsp.2.2.2.1,
      by exact_mod_cast le_trans hD6_ge2 (Nat.le_ceil _),
      Nat.ceil_le.mpr hsp.2.1, le_trans hbas.2.2.2.2.2.1 (Nat.le_ceil _),
      hsp.2.2.2.2.1, hsp.2.2.2.2.2.1⟩
  have hlog_ge : (1 / 6 : ℝ) * Real.log D ≤ Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) :=
    (log_ceil_rpow_diff hD1 le_rfl hD6_ge2).1
  have hinv_le : 1 / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ≤ 6 / Real.log D := by
    rw [show (6 : ℝ) / Real.log D = 1 / ((1 / 6 : ℝ) * Real.log D) by field_simp [hlogD.ne']]
    exact one_div_le_one_div_of_le (by positivity) hlog_ge
  have h2 : ∑ p ∈ S4, w4 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) ≤
      scale * ((∑ p ∈ S4,
        ((cFinal - 6 * (Real.log (p : ℝ) / Real.log D)) *
          Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D))) / (p : ℝ)) +
        (2 / 500000) * ∑ p ∈ S4, (1 : ℝ) / (p : ℝ)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsp := hS4_prop p hp
    have hprod_le : Real.exp (-Real.eulerMascheroniConstant) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η) ≤
        Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 2 / 500000 := by
      rw [mul_add, exp_neg_gamma_mul_suzukiUpper (by linarith [hsp.2.2.2.2.1]) hsp.2.2.2.2.2.1]
      linarith [hsp.2.2.2.2.2.2, hη_exp]
    have hnn : 0 ≤ Real.exp (-Real.eulerMascheroniConstant) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η) := by
      rw [mul_add, exp_neg_gamma_mul_suzukiUpper (by linarith [hsp.2.2.2.2.1]) hsp.2.2.2.2.2.1]
      have hFn0 := Fnorm_nonneg (s := Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ))
        (by linarith [hsp.2.2.2.2.1])
      have hexp0 := Real.exp_pos (-Real.eulerMascheroniConstant)
      positivity
    have hrew_l : w4 p * (((y / 2) / (p : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) =
        w4 p * ((y / 2) / (p : ℝ)) * (1 / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) := by
      ring
    have hstep1 : w4 p * ((y / 2) / (p : ℝ)) * (1 / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) *
          (suzukiContinuousUpperFactor (Real.log (D / (p : ℝ)) / Real.log (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ)) + η)) ≤
        w4 p * ((y / 2) / (p : ℝ)) * (6 / Real.log D) *
        (Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 2 / 500000) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by have := hsp.2.2.1; positivity)) hprod_le hnn
        (by have := hsp.2.2.1; positivity)
    have hrew_m : w4 p * ((y / 2) / (p : ℝ)) * (6 / Real.log D) *
        (Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D)) + 2 / 500000) =
        scale * (((cFinal - 6 * (Real.log (p : ℝ) / Real.log D)) *
          Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D))) / (p : ℝ)) +
        scale * (w4 p * (2 / 500000) * (1 / (p : ℝ))) := by
      dsimp [w4, scale]; ring
    have htail : scale * (w4 p * (2 / 500000) * (1 / (p : ℝ))) ≤
        scale * ((2 / 500000) * (1 / (p : ℝ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hscale_pos.le
      have : 0 ≤ (2 / 500000 : ℝ) * (1 / (p : ℝ)) := by positivity
      nlinarith [hsp.2.2.2.1]
    linarith
  have hS4_eq : S4 = (Finset.Icc 1 ⌊D ^ (thetaFinal / deltaFinal)⌋₊).filter
      (fun p : ℕ => p.Prime ∧ D ^ (bFinal / 6) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (thetaFinal / deltaFinal)) := by
    have hS4_aux : S4 = (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ D ^ (bFinal / 6) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (thetaFinal / deltaFinal)) := by
      dsimp [S4]; rw [hyCut_D]
    rw [hS4_aux]
    exact prime_filter_Icc_lt_eq (le_trans
      (rpow_le_self_of_one_lt hD1
        (by norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta]))
      hbas.2.2.2.2.2.2.2.2.2)
  have hm4 : ∑ p ∈ S4,
      ((cFinal - 6 * (Real.log (p : ℝ) / Real.log D)) *
        Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D))) / (p : ℝ) ≤
      idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 100000 := by
    rw [hS4_eq]
    exact hMert4 D (le_trans (le_max_right 16 D_m)
      (hpow_D x (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)))
  have hpr4 : ∑ p ∈ S4, (1 : ℝ) / (p : ℝ) ≤ 3 := by
    refine hPr x hXpr S4 fun p hp => ?_
    obtain ⟨_, hpP, hlo, hhi⟩ := Finset.mem_filter.mp hp
    exact ⟨hpP, le_trans (Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num [bFinal, ilB])) hlo,
      le_trans hhi.le (by
        rw [hyCut_D]
        exact rpow_le_self_of_one_lt hD1
          (by norm_num [thetaFinal, deltaFinal, epsSelb, epsLin, ilTheta, ilDelta]))⟩
  have hy_pos_log : 0 ≤ y / Real.log x := by have := Real.log_pos (by linarith [le_trans hX₀ hx] : (1 : ℝ) < x); positivity
  have hyx : y / Real.log x ≤ scale := hbas.2.2.2.2.2.2.2.2.1
  have hyx_err : η * 1 * (y / Real.log x) ≤ (1 / 500000) * scale := by
    have hA : η * (y / Real.log x) ≤ (1 / 500000) * (y / Real.log x) :=
      mul_le_mul_of_nonneg_right hη_le hy_pos_log
    linarith only [hA, hyx]
  have h2' := mul_le_mul_of_nonneg_left (show
    (∑ p ∈ S4, ((cFinal - 6 * (Real.log (p : ℝ) / Real.log D)) *
        Fnorm (6 - 6 * (Real.log (p : ℝ) / Real.log D))) / (p : ℝ)) +
      (2 / 500000) * ∑ p ∈ S4, (1 : ℝ) / (p : ℝ) ≤
    idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 100000 + (2 / 500000) * 3 by
      linarith only [hm4, hpr4]) hscale_pos.le
  have h2'' : scale * (idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 100000 + (2 / 500000) * 3) +
      (1 / 500000) * scale ≤ scale * (idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 10000) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 100000 + (2 / 500000) * 3 + 1 / 500000 ≤
        idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 10000 by linarith) hscale_pos.le
    linarith only [hmul]
  change ∑ p ∈ S4, w4 p * siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ ((1 : ℝ) / 6)⌉₊ ≤
      scale * (idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 10000)
  linarith only [h1, h2, h2', h2'', hyx_err]

theorem bound_term4High (hVDC : VdcInvProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        let yCut : ℝ := x ^ thetaFinal
        labordeTerm4High (fWeight rFinal x y) ⌊x⌋₊ D 6 cFinal yCut ≤
          ((y / 2) * (6 / Real.log D)) *
            (idealW2 cFinal (thetaFinal / deltaFinal) (d1Final / deltaFinal) + 1 / 10000) := by
  obtain ⟨X_sb, hX_sb, hSb⟩ := selberg_two_dim_bound hVDC
    (by norm_num [epsSelb]) (by norm_num [epsSelb]) rFinal_ge_selb
  obtain ⟨X_d1, hX_d1, hpow_d1⟩ := rpow_eventually_ge_final d1Final 16
    (by norm_num [d1Final, epsSelb, ilD1Exp])
  let X₀ : ℝ := max X_sb X_d1
  have hX₀ : 16 ≤ X₀ := le_trans hX_sb (le_max_left _ _)
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D yCut
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hx0 : 0 < x := by linarith [le_trans hX₀ hx]
  have hx1 : 1 < x := by linarith [le_trans hX₀ hx]
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hD1 : 1 < D := hbas.2.2.2.1
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hc_pos : 0 < cFinal := by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilDelta, ilB]
  rw [labordeTerm4High_eq_selberg_form _ _ hD1 hc_pos]
  set wSelb : ℝ := D ^ (cFinal / 6)
  set D1 : ℝ := x ^ d1Final
  have hyCut_D : yCut = D ^ (thetaFinal / deltaFinal) := hbas.2.2.2.2.2.2.2.1
  have hlogD_eq : Real.log D = deltaFinal * Real.log x := hbas.2.2.2.2.1
  have hy_lo_ge : y * x ^ (-(1 : ℝ) / 100) ≤ yCut := by
    dsimp [y, yCut]; rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [thetaFinal, epsSelb, ilTheta])
  have hyCut_lt_w : yCut < wSelb := by
    rw [hyCut_D]; dsimp [wSelb]
    exact Real.rpow_lt_rpow_of_exponent_lt hD1
      (by norm_num [cFinal, bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta])
  have hw_le : wSelb ≤ y ^ ((3 : ℝ) / 2) := by
    dsimp [wSelb, D, y]
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le
      (by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta])
  have hD1_ge16 : 16 ≤ D1 := hpow_d1 x (le_trans (le_max_right _ _) hx)
  have hD1_le_y3 : D1 ≤ (y ^ 3 / x) ^ ((1 : ℝ) / 2) * x ^ (-2 * epsSelb) := by
    dsimp [D1, y]
    have h1 : (x ^ ((9 : ℝ) / 20)) ^ 3 / x = x ^ ((7 : ℝ) / 20) := by
      rw [← Real.rpow_natCast (x ^ ((9 : ℝ) / 20)) 3, ← Real.rpow_mul hx0.le,
        ← Real.rpow_sub_one hx0.ne']
      congr 1; norm_num
    rw [h1, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact le_of_eq (by congr 1; unfold d1Final ilD1Exp; ring)
  have hD1_le_z2 : D1 ≤ (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ^ 2 := by
    have h1 : D1 ≤ D ^ ((1 : ℝ) / 3) := by
      dsimp [D1, D]; rw [← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le
        (by norm_num [d1Final, deltaFinal, epsSelb, epsLin, ilD1Exp, ilDelta])
    have h2 : D ^ ((1 : ℝ) / 3) = (D ^ ((1 : ℝ) / 6)) ^ 2 := by
      have hD0 : 0 ≤ D := by linarith
      rw [← Real.rpow_natCast (D ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul hD0]
      congr 1; simp; norm_num
    rw [h2] at h1
    exact le_trans h1 (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2)
  have hselb := hSb x y yCut wSelb D1 ⌈D ^ ((1 : ℝ) / 6)⌉₊
    (le_trans (le_max_left _ _) hx) hbas.1 hbas.2.1 hy_lo_ge hyCut_lt_w hw_le hD1_ge16 hD1_le_y3 hD1_le_z2
  have hpull : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ yCut ≤ (p : ℝ) ∧ (p : ℝ) < wSelb),
      (cFinal * (1 - Real.log (p : ℝ) / Real.log wSelb)) *
        siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ ((1 : ℝ) / 6)⌉₊) =
      cFinal * (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ yCut ≤ (p : ℝ) ∧ (p : ℝ) < wSelb),
      (1 - Real.log (p : ℝ) / Real.log wSelb) *
        siftSum (fWeight rFinal x y) ⌊x⌋₊ p ⌈D ^ ((1 : ℝ) / 6)⌉₊) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hpull]
  have hlogw : Real.log wSelb = (cFinal / 6) * Real.log D := Real.log_rpow (by linarith) _
  have hlogD1 : Real.log D1 = d1Final * Real.log x := Real.log_rpow hx0 _
  have hlogyCut : Real.log yCut = (thetaFinal / deltaFinal) * Real.log D := by
    rw [hyCut_D, Real.log_rpow (by linarith)]
  have hlog_ratio : Real.log (wSelb / yCut) / Real.log D1 =
      (cFinal / 6 - thetaFinal / deltaFinal) / (d1Final / deltaFinal) := by
    rw [Real.log_div (by positivity) (by positivity), hlogw, hlogyCut, hlogD1, hlogD_eq]
    have hδ0 : deltaFinal ≠ 0 := by norm_num [deltaFinal, epsLin, ilDelta]
    have hd10 : d1Final ≠ 0 := by norm_num [d1Final, epsSelb, ilD1Exp]
    field_simp [hlogx.ne', hδ0, hd10]
  have hlogy : Real.log y = (9 / 20 : ℝ) * Real.log x := Real.log_rpow hx0 _
  have hmain_id : cFinal * (((2 * Real.log (wSelb / yCut) / Real.log D1) ^ 2 / Real.log wSelb) * (y / 2)) =
      ((y / 2) * (6 / Real.log D)) * idealW2 cFinal (thetaFinal / deltaFinal) (d1Final / deltaFinal) := by
    rw [show 2 * Real.log (wSelb / yCut) / Real.log D1 =
        2 * (Real.log (wSelb / yCut) / Real.log D1) by ring, hlog_ratio, hlogw]
    unfold idealW2; field_simp [hlogD.ne', hc_pos.ne']
  have herr_id : cFinal * ((epsSelb / Real.log y) * (y / 2)) ≤
      ((y / 2) * (6 / Real.log D)) * (1 / 10000) := by
    rw [hlogy, hlogD_eq]
    have hfactor : cFinal * epsSelb / (9 / 20 : ℝ) ≤ (6 / deltaFinal) * (1 / 10000) := by
      norm_num [cFinal, bFinal, deltaFinal, epsSelb, epsLin, ilB, ilDelta]
    have hrew1 : cFinal * (epsSelb / (9 / 20 * Real.log x) * (y / 2)) =
        (y / 2) / Real.log x * (cFinal * epsSelb / (9 / 20)) := by ring
    have hrew2 : (y / 2) * (6 / (deltaFinal * Real.log x)) * (1 / 10000) =
        (y / 2) / Real.log x * ((6 / deltaFinal) * (1 / 10000)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hselb hc_pos.le
  rw [add_mul, mul_add] at hmul
  linarith

/-! ### 2. Combined lower bound on `labordeW1 - labordeW2` and reduction to frozen theorem -/

theorem laborde_main_lower_bound
    (hBil : BilinearRemProp) (hVDC : VdcInvProp) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        let yCut : ℝ := x ^ thetaFinal
        ((y / 2) * (6 / Real.log D) / (2 * cFinal - bFinal - 1)) * (1 / 1000 : ℝ) ≤
          labordeW1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut -
          labordeW2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut := by
  obtain ⟨X_m, hX_m, hM⟩ := bound_main_lower hBil
  obtain ⟨X_1, _hX_1, h1⟩ := bound_term1 hBil
  obtain ⟨X_2, _hX_2, h2⟩ := bound_term2 hBil
  obtain ⟨X_3, _hX_3, h3⟩ := bound_term3 hBil
  obtain ⟨X_4l, _hX_4l, h4l⟩ := bound_term4Low hBil
  obtain ⟨X_4h, _hX_4h, h4h⟩ := bound_term4High hVDC
  let X₀ : ℝ := max (max X_m (max X_1 X_2)) (max X_3 (max X_4l X_4h))
  have hX₀ : 16 ≤ X₀ := le_trans hX_m (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D yCut
  have hbas := x_params_basic (le_trans hX₀ hx)
  have hx0 : 0 < x := by linarith [le_trans hX₀ hx]
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hlogD : 0 < Real.log D := Real.log_pos hbas.2.2.2.1
  set scale : ℝ := (y / 2) * (6 / Real.log D)
  have hscale_pos : 0 < scale := by positivity
  have hMain_lo : scale * (fnorm 6 - 1 / 100000) ≤
      siftSum (fWeight rFinal x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / 6)⌉₊ :=
    hM x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  have hTerm1_hi : labordeTerm1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal ≤
      scale * (idealI1 bFinal cFinal + 1 / 10000) :=
    h1 x (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx)
  have hTerm2_hi : labordeTerm2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal ≤
      scale * (idealI2 bFinal + 1 / 10000) :=
    h2 x (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hx)
  have hTerm3_hi : labordeTerm3 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal ≤
      scale * (idealI3 bFinal + 1 / 10000) :=
    h3 x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)
  have hTerm4Low_hi : labordeTerm4Low (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut ≤
      scale * (idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 10000) :=
    h4l x (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)
  have hTerm4High_hi : labordeTerm4High (fWeight rFinal x y) ⌊x⌋₊ D 6 cFinal yCut ≤
      scale * (idealW2 cFinal (thetaFinal / deltaFinal) (d1Final / deltaFinal) + 1 / 10000) :=
    h4h x (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx)
  unfold labordeW1 labordeW2
  have hden_pos : 0 < 2 * cFinal - bFinal - 1 := by
    norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta]
  have hden_lt5 : 2 * cFinal - bFinal - 1 < 5 := by
    norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta]
  have hcert := certified_margin_final
  unfold idealW1 at hcert
  have hnum_comb :
      scale * (1 / 1000 : ℝ) ≤
        (2 * cFinal - bFinal - 1) * siftSum (fWeight rFinal x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / 6)⌉₊ -
        (labordeTerm1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal +
         labordeTerm2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal +
         labordeTerm3 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal +
         labordeTerm4Low (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut +
         labordeTerm4High (fWeight rFinal x y) ⌊x⌋₊ D 6 cFinal yCut) := by
    have hmul := mul_le_mul_of_nonneg_left hMain_lo hden_pos.le
    have hcomb : scale * (1 / 1000 : ℝ) ≤
        scale * ((2 * cFinal - bFinal - 1) * (fnorm 6 - 1 / 100000) -
          (idealI1 bFinal cFinal + 1 / 10000) -
          (idealI2 bFinal + 1 / 10000) -
          (idealI3 bFinal + 1 / 10000) -
          (idealI4 bFinal cFinal (thetaFinal / deltaFinal) + 1 / 10000) -
          (idealW2 cFinal (thetaFinal / deltaFinal) (d1Final / deltaFinal) + 1 / 10000)) := by
      refine mul_le_mul_of_nonneg_left ?_ hscale_pos.le
      nlinarith [hcert, hden_pos, hden_lt5]
    nlinarith [hmul, hTerm1_hi, hTerm2_hi, hTerm3_hi, hTerm4Low_hi, hTerm4High_hi, hcomb]
  have hdiv := div_le_div_of_nonneg_right hnum_comb hden_pos.le
  have hlhs : scale * (1 / 1000 : ℝ) / (2 * cFinal - bFinal - 1) =
      scale / (2 * cFinal - bFinal - 1) * (1 / 1000) := by ring
  have hrhs :
      ((2 * cFinal - bFinal - 1) * siftSum (fWeight rFinal x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / 6)⌉₊ -
        (labordeTerm1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal +
         labordeTerm2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal +
         labordeTerm3 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal +
         labordeTerm4Low (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut +
         labordeTerm4High (fWeight rFinal x y) ⌊x⌋₊ D 6 cFinal yCut)) /
        (2 * cFinal - bFinal - 1) =
      siftSum (fWeight rFinal x y) ⌊x⌋₊ 1 ⌈D ^ ((1 : ℝ) / 6)⌉₊ -
        1 / (2 * cFinal - bFinal - 1) *
          (labordeTerm1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal +
           labordeTerm2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal +
           labordeTerm3 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal +
           labordeTerm4Low (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut) -
        1 / (2 * cFinal - bFinal - 1) *
          labordeTerm4High (fWeight rFinal x y) ⌊x⌋₊ D 6 cFinal yCut := by
    field_simp [hden_pos.ne']; ring
  linarith

private lemma error_terms_domination :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        let y : ℝ := x ^ ((9 : ℝ) / 20)
        let D : ℝ := x ^ deltaFinal
        2 ≤ D ^ ((1 : ℝ) / 6) ∧
        4 * y / (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) + 4 * x ^ ((7 : ℝ) / 20) + 4 * x ^ ((3 : ℝ) / 10) + 2 ≤
          (1 / 10000 : ℝ) * (y / Real.log x) := by
  obtain ⟨X_err1, hX_err1, hpow_err1⟩ :=
    rpow_eventually_ge_final (deltaFinal / 6 - 1 / 100) 20000000
      (by norm_num [deltaFinal, epsLin, ilDelta])
  obtain ⟨X_err2, _hX_err2, hpow_err2⟩ :=
    rpow_eventually_ge_final (1 / 20 : ℝ) 2000000 (by norm_num)
  obtain ⟨X_z2, _hX_z2, hpow_z2⟩ :=
    rpow_eventually_ge_final (deltaFinal / 6) 2 (by norm_num [deltaFinal, epsLin, ilDelta])
  obtain ⟨X_log, _hX_log, hpow_log⟩ :=
    rpow_eventually_ge_final (1 / 100 : ℝ) 1000 (by norm_num)
  let X₀ : ℝ := max (max X_err1 X_err2) (max X_z2 X_log)
  have hX₀ : 16 ≤ X₀ := le_trans hX_err1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀, fun x hx => ?_⟩
  intro y D
  have hx16 : 16 ≤ x := le_trans hX₀ hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlogx_rpow : Real.log x ≤ 100 * x ^ ((1 : ℝ) / 100) := by
    have h := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 100)
    linarith
  have hx_err1 : 20000000 ≤ x ^ (deltaFinal / 6 - 1 / 100) :=
    hpow_err1 x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  have hx_err2 : 2000000 ≤ x ^ ((1 : ℝ) / 20) :=
    hpow_err2 x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have hD6_ge2 : 2 ≤ D ^ ((1 : ℝ) / 6) := by
    dsimp [D]; rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
    exact hpow_z2 x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx)
  have hlog1 : 1000 ≤ x ^ ((1 : ℝ) / 100) :=
    hpow_log x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  refine ⟨hD6_ge2, ?_⟩
  have ht1 : 4 * y / (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ≤ (1 / 40000 : ℝ) * (y / Real.log x) := by
    have h1 : 4 * y / (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) ≤ 4 * y / D ^ ((1 : ℝ) / 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.le_ceil _)
    have h2 : 160000 * Real.log x ≤ D ^ ((1 : ℝ) / 6) := by
      dsimp [D]; rw [← Real.rpow_mul hx0.le, show deltaFinal * (1 / 6 : ℝ) = deltaFinal / 6 by ring]
      have hmul := mul_le_mul_of_nonneg_right hx_err1 (Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 100)).le
      rw [← Real.rpow_add hx0, show deltaFinal / 6 - 1 / 100 + 1 / 100 = deltaFinal / 6 by ring] at hmul
      linarith
    have h3 : 4 * y / D ^ ((1 : ℝ) / 6) ≤ (1 / 40000 : ℝ) * (y / Real.log x) := by
      rw [show (1 / 40000 : ℝ) * (y / Real.log x) = 4 * y / (160000 * Real.log x) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    exact le_trans h1 h3
  have ht2 : 4 * x ^ ((7 : ℝ) / 20) ≤ (1 / 40000 : ℝ) * (y / Real.log x) := by
    rw [show (1 / 40000 : ℝ) * (y / Real.log x) = y / (40000 * Real.log x) by ring,
      le_div_iff₀ (by positivity)]
    have hexp : x ^ ((7 : ℝ) / 20) * x ^ ((1 : ℝ) / 100) = x ^ ((9 : ℝ) / 25) := by
      rw [← Real.rpow_add hx0]; congr 1; norm_num
    have hprod : 4 * x ^ ((7 : ℝ) / 20) * (40000 * Real.log x) ≤
        16000000 * x ^ ((9 : ℝ) / 25) := by
      have hA : 4 * x ^ ((7 : ℝ) / 20) * (40000 * Real.log x) ≤
          4 * x ^ ((7 : ℝ) / 20) * (40000 * (100 * x ^ ((1 : ℝ) / 100))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogx_rpow (by norm_num)) (by positivity)
      have hB : 4 * x ^ ((7 : ℝ) / 20) * (40000 * (100 * x ^ ((1 : ℝ) / 100))) =
          16000000 * (x ^ ((7 : ℝ) / 20) * x ^ ((1 : ℝ) / 100)) := by ring
      rw [hB, hexp] at hA; exact hA
    have h925 : 16000000 * x ^ ((9 : ℝ) / 25) ≤ y := by
      dsimp [y]
      have h4 : 1000 ≤ x ^ ((4 : ℝ) / 100) :=
        le_trans hlog1 (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num))
      have hm1 := mul_le_mul hx_err2 h4 (by positivity) (by positivity)
      rw [← Real.rpow_add hx0, show (1 / 20 : ℝ) + 4 / 100 = 9 / 100 by norm_num] at hm1
      have hm2 := mul_le_mul_of_nonneg_right (show (16000000 : ℝ) ≤ x ^ ((9 : ℝ) / 100) by linarith)
        (Real.rpow_pos_of_pos hx0 ((9 : ℝ) / 25)).le
      rw [← Real.rpow_add hx0, show (9 / 100 : ℝ) + 9 / 25 = 9 / 20 by norm_num] at hm2
      exact hm2
    linarith
  have ht3 : 4 * x ^ ((3 : ℝ) / 10) ≤ (1 / 40000 : ℝ) * (y / Real.log x) := by
    have : x ^ ((3 : ℝ) / 10) ≤ x ^ ((7 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    linarith
  have ht4 : (2 : ℝ) ≤ (1 / 40000 : ℝ) * (y / Real.log x) := by
    have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow hx1.le (by norm_num)
    linarith
  linarith

theorem iwaniec_laborde_of_analytic
    (hBil : BilinearRemProp) (hVDC : VdcInvProp) :
    letI := Classical.propDecidable;
    ∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧ 16 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ X →
        let H : ℕ := Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 20));
        c * (H : ℝ) / Real.log (X : ℝ) ≤
          (((Finset.Ioc X (X + H)).filter (fun n : ℕ =>
              n.primeFactorsList.length ≤ 2)).card : ℝ) := by
  obtain ⟨X_m, hX_m, hMain⟩ := laborde_main_lower_bound hBil hVDC
  obtain ⟨X_e, _hX_e, hErr⟩ := error_terms_domination
  let X_real : ℝ := max (max X_m 10000) X_e
  refine ⟨1 / 20000, ⌈X_real⌉₊, by norm_num, ?_, ?_⟩
  · have : (16 : ℝ) ≤ X_real :=
      le_trans hX_m (le_trans (le_max_left _ _) (le_max_left _ _))
    exact_mod_cast le_trans this (Nat.le_ceil X_real)
  · intro X hX H
    have hX_ge : X_real ≤ (X : ℝ) := le_trans (Nat.le_ceil X_real) (by exact_mod_cast hX)
    have hX10k : (10000 : ℝ) ≤ (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
    have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
    have hX1 : (1 : ℝ) < (X : ℝ) := by linarith
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos hX1
    set x : ℝ := ((X + H : ℕ) : ℝ)
    set y : ℝ := x ^ ((9 : ℝ) / 20)
    set D : ℝ := x ^ deltaFinal
    set yCut : ℝ := x ^ thetaFinal
    have hX_le_x : (X : ℝ) ≤ x := by dsimp [x]; exact_mod_cast Nat.le_add_right X H
    have hx_ge : X_real ≤ x := le_trans hX_ge hX_le_x
    have hx16 : 16 ≤ x := le_trans (le_trans hX_m (le_trans (le_max_left _ _) (le_max_left _ _))) hx_ge
    have hx0 : 0 < x := by linarith
    have hx1 : 1 < x := by linarith
    have hbas := x_params_basic hx16
    have hH_le : (H : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 20) := Nat.floor_le (by positivity)
    have hH_gt : (X : ℝ) ^ ((9 : ℝ) / 20) - 1 < (H : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ ((9 : ℝ) / 20)); linarith
    have hH_le_y : (H : ℝ) ≤ y :=
      le_trans hH_le (Real.rpow_le_rpow hX0.le hX_le_x (by norm_num))
    have hy_lt_H2 : y < (H : ℝ) + 2 := by
      have hratio : x / (X : ℝ) ≤ 1 + (X : ℝ) ^ (-(11 : ℝ) / 20) := by
        rw [div_le_iff₀ hX0]
        have hmul : (1 + (X : ℝ) ^ (-(11 : ℝ) / 20)) * (X : ℝ) =
            (X : ℝ) + (X : ℝ) ^ ((9 : ℝ) / 20) := by
          rw [add_mul, one_mul, ← Real.rpow_add_one hX0.ne']
          congr 1; norm_num
        dsimp [x]; push_cast; linarith
      have hpow_le : (x / (X : ℝ)) ^ ((9 : ℝ) / 20) ≤ 1 + (X : ℝ) ^ (-(11 : ℝ) / 20) := by
        have h1 : (x / (X : ℝ)) ^ ((9 : ℝ) / 20) ≤
            (1 + (X : ℝ) ^ (-(11 : ℝ) / 20)) ^ ((9 : ℝ) / 20) :=
          Real.rpow_le_rpow (by positivity) hratio (by norm_num)
        have h2 : (1 + (X : ℝ) ^ (-(11 : ℝ) / 20)) ^ ((9 : ℝ) / 20) ≤
            (1 + (X : ℝ) ^ (-(11 : ℝ) / 20)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.rpow_pos_of_pos hX0 (-(11 : ℝ) / 20)])
            (by norm_num)
        rw [Real.rpow_one] at h2; exact le_trans h1 h2
      have hy_eq : y = (x / (X : ℝ)) ^ ((9 : ℝ) / 20) * (X : ℝ) ^ ((9 : ℝ) / 20) := by
        dsimp [y]; rw [Real.div_rpow hx0.le hX0.le, div_mul_cancel₀ _ (by positivity)]
      rw [hy_eq]
      have hprod : (1 + (X : ℝ) ^ (-(11 : ℝ) / 20)) * (X : ℝ) ^ ((9 : ℝ) / 20) =
          (X : ℝ) ^ ((9 : ℝ) / 20) + (X : ℝ) ^ (-(1 : ℝ) / 10) := by
        rw [add_mul, one_mul, ← Real.rpow_add hX0]; congr 1; norm_num
      have hneg : (X : ℝ) ^ (-(1 : ℝ) / 10) ≤ 1 := by
        simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (-(1 : ℝ) / 10) ≤ 0)
      have := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hX0 ((9 : ℝ) / 20)).le
      linarith
    have hx_le2X : x ≤ 2 * (X : ℝ) := by
      have hX9 : (X : ℝ) ^ ((9 : ℝ) / 20) ≤ (X : ℝ) := rpow_le_self_of_one_lt hX1 (by norm_num)
      dsimp [x]; push_cast; linarith
    have hlogx_le2 : Real.log x ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log x ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hx0 hx_le2X
      rw [Real.log_mul (by norm_num) hX0.ne'] at h1
      have h2 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hW_lo : ((y / 2) * (6 / Real.log D) / (2 * cFinal - bFinal - 1)) * (1 / 1000 : ℝ) ≤
        labordeW1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut -
        labordeW2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut :=
      hMain x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_ge)
    have hD1 : 1 < D := hbas.2.2.2.1
    have hyx : y ≤ x / 2 := by
      have h1 : y ≤ x ^ ((1 : ℝ) / 2) := hbas.2.1
      have h2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
        have h4 : (4 : ℝ) ≤ x := by linarith
        have hsq := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2eq : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; simp
        linarith
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 2)).le
      rw [← Real.rpow_add hx0] at hmul; norm_num at hmul; linarith
    have hyCut_D : yCut = D ^ (thetaFinal / deltaFinal) := hbas.2.2.2.2.2.2.2.1
    have hlogD_eq : Real.log D = deltaFinal * Real.log x := hbas.2.2.2.2.1
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hx0 ((9 : ℝ) / 20)
    have hf_props := fWeight_props (x := x) (y := y) rFinal_ge_one hy_pos
    have hW_le := laborde_weight_le_p2_add_nonsqfree (fWeight rFinal x y) ⌊x⌋₊
      (D := D) (a := 6) (b := bFinal) (c := cFinal) (yCut := yCut) (x := x) (y := y)
      (by norm_num [bFinal, ilB])
      (by norm_num [bFinal, cFinal, deltaFinal, epsLin, ilB, ilDelta])
      (by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta])
      (by norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta])
      hD1 hx1.le hy_pos hyx
      (by
        rw [hyCut_D]
        exact Real.rpow_le_rpow_of_exponent_le hD1.le
          (by norm_num [bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]))
      (by
        rw [hyCut_D]
        exact Real.rpow_le_rpow_of_exponent_le hD1.le
          (by norm_num [cFinal, bFinal, thetaFinal, deltaFinal, epsSelb, epsLin, ilB, ilTheta, ilDelta]))
      (by
        rw [hlogD_eq]
        have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
        have hδ0 : deltaFinal ≠ 0 := by norm_num [deltaFinal, epsLin, ilDelta]
        unfold cFinal; field_simp [hlogx, hδ0]; ring)
      rfl
      (fun m => ⟨hf_props.1 (m : ℝ), hf_props.2.1 (m : ℝ)⟩)
      (fun m hm => hf_props.2.2.1 (m : ℝ) (hm.imp id le_of_lt))
    have ⟨hD6_ge2, herr_tot⟩ := hErr x (le_trans (le_max_right _ _) hx_ge)
    have hnsf := nonSqFree_rough_count_le (x := x) (y := y) (z := ⌈D ^ ((1 : ℝ) / 6)⌉₊)
      hx16 hy_pos hyx
      (by rw [Real.sqrt_eq_rpow]; exact hbas.2.1)
      (by exact_mod_cast le_trans hD6_ge2 (Nat.le_ceil _))
    have hfl_x : ⌊x⌋₊ = X + H := by dsimp [x]; exact Nat.floor_natCast (X + H)
    have hX2 : 2 ≤ X := by
      have : (2 : ℝ) ≤ (X : ℝ) := by linarith
      exact_mod_cast this
    have hfl_xy : X - 2 ≤ ⌊x - y⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_sub hX2]; dsimp [x]; push_cast; linarith)
    have hcard_cmp : (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
        (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card : ℝ) ≤
        (((Finset.Ioc X (X + H)).filter
          (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card : ℝ) + 2 := by
      have hsub : (Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n : ℕ => n.primeFactorsList.length ≤ 2) ⊆
          ((Finset.Ioc X (X + H)).filter (fun n : ℕ => n.primeFactorsList.length ≤ 2)) ∪
          Finset.Ioc (X - 2) X := by
        intro n hn
        rw [Finset.mem_union]
        rw [Finset.mem_filter, Finset.mem_Ioc, hfl_x] at hn
        by_cases hgt : X < n
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hn.1.2⟩, hn.2⟩)
        · exact Or.inr (Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hfl_xy hn.1.1, not_lt.mp hgt⟩)
      have hcard_nat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : (Finset.Ioc (X - 2) X).card ≤ 2 := by
        rw [Nat.card_Ioc]
        exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm, Nat.sub_add_cancel hX2])
      have hnat : ((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
          (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card ≤
          ((Finset.Ioc X (X + H)).filter
            (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card + 2 :=
        le_trans hcard_nat (Nat.add_le_add_left h2 _)
      exact_mod_cast hnat
    have hW_main : (1 / 5000 : ℝ) * (y / Real.log x) ≤
        ((y / 2) * (6 / Real.log D) / (2 * cFinal - bFinal - 1)) * (1 / 1000) := by
      rw [hlogD_eq]
      have hcoef : (1 / 5000 : ℝ) ≤ (3 / (deltaFinal * (2 * cFinal - bFinal - 1))) * (1 / 1000) := by
        norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta]
      have hrew : ((y / 2) * (6 / (deltaFinal * Real.log x)) / (2 * cFinal - bFinal - 1)) * (1 / 1000) =
          (3 / (deltaFinal * (2 * cFinal - bFinal - 1))) * (1 / 1000) * (y / Real.log x) := by
        have hδ0 : deltaFinal ≠ 0 := by norm_num [deltaFinal, epsLin, ilDelta]
        have hden0 : 2 * cFinal - bFinal - 1 ≠ 0 := by
          norm_num [cFinal, bFinal, deltaFinal, epsLin, ilB, ilDelta]
        field_simp [(Real.log_pos hx1).ne', hδ0, hden0]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hfinal_cmp : (1 / 20000 : ℝ) * (H : ℝ) / Real.log (X : ℝ) ≤
        (1 / 10000 : ℝ) * (y / Real.log x) := by
      have h1 : (H : ℝ) / Real.log (X : ℝ) ≤ y / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_right hH_le_y hlogX.le
      have h2 : (1 / 2 : ℝ) * (y / Real.log (X : ℝ)) ≤ y / Real.log x := by
        have hdiv := div_le_div_of_nonneg_left hy_pos.le (Real.log_pos hx1) hlogx_le2
        rw [show y / (2 * Real.log (X : ℝ)) = (1 / 2) * (y / Real.log (X : ℝ)) by ring] at hdiv
        exact hdiv
      have hrew : (1 / 20000 : ℝ) * (H : ℝ) / Real.log (X : ℝ) =
          (1 / 20000 : ℝ) * ((H : ℝ) / Real.log (X : ℝ)) := by ring
      rw [hrew]; linarith only [h1, h2]
    have herr_tot' :
        4 * y / (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) + 4 * x ^ ((7 : ℝ) / 20) + 4 * x ^ ((3 : ℝ) / 10) + 2 ≤
        (1 / 10000 : ℝ) * (y / Real.log x) := herr_tot
    have hW_le' :
        labordeW1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut -
          labordeW2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut ≤
        (((Finset.Ioc X (X + H)).filter (fun n : ℕ =>
            n.primeFactorsList.length ≤ 2)).card : ℝ) +
          (4 * y / (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) + 4 * x ^ ((7 : ℝ) / 20) + 4 * x ^ ((3 : ℝ) / 10) + 2) := by
      have hcard_eq : (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
          (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card : ℝ) ≤
          (((Finset.Ioc X (X + H)).filter
            (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card : ℝ) + 2 := by
        convert hcard_cmp using 2
      have hnsf' : (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
          (fun n : ℕ => ¬ Squarefree n ∧ Nat.Coprime n (primorial ⌈D ^ ((1 : ℝ) / 6)⌉₊) ∧
            3 ≤ n.primeFactorsList.length)).card : ℝ) ≤
          4 * y / (⌈D ^ ((1 : ℝ) / 6)⌉₊ : ℝ) + 4 * x ^ ((7 : ℝ) / 20) + 4 * x ^ ((3 : ℝ) / 10) := by
        convert hnsf using 2
      have hW_le'' : labordeW1 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut -
          labordeW2 (fWeight rFinal x y) ⌊x⌋₊ D 6 bFinal cFinal yCut ≤
          (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
            (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card : ℝ) +
          (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
            (fun n : ℕ => ¬ Squarefree n ∧ Nat.Coprime n (primorial ⌈D ^ ((1 : ℝ) / 6)⌉₊) ∧
              3 ≤ n.primeFactorsList.length)).card : ℝ) := by
        convert hW_le using 2
      linarith only [hW_le'', hcard_eq, hnsf']
    have hgoal : (1 / 20000 : ℝ) * (H : ℝ) / Real.log (X : ℝ) ≤
        (((Finset.Ioc X (X + H)).filter (fun n : ℕ =>
            n.primeFactorsList.length ≤ 2)).card : ℝ) := by
      linarith only [hW_lo, hW_le', hW_main, herr_tot', hfinal_cmp]
    convert hgoal

end

end IwaniecLaborde

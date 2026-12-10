import Conjectures.Goldbach.R32S0LeFour.Batch16
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper06
import Conjectures.Goldbach.R32S0LeFour.Upper07

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- TernaryGoldbach.Explicit.ZetaDatum
noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

namespace TernaryGoldbach.Explicit

noncomputable def Bz (T : ℝ) : ℝ := 4e5 * (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2)

theorem Bz_ge (T : ℝ) : 4e5 * (|T| + 22) ^ 3 ≤ Bz T := by
  unfold Bz
  have : 1 ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
  have h0 : 0 ≤ 4e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith

theorem one_le_Bz (T : ℝ) : 1 ≤ Bz T := by
  have := Bz_ge T
  have h : (1:ℝ) ≤ 4e5 * (|T| + 22) ^ 3 := by
    have : (22:ℝ) ^ 3 ≤ (|T| + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
    nlinarith
  linarith

theorem Bz_mono {T T' : ℝ} (h : |T| ≤ |T'|) : Bz T ≤ Bz T' := by
  unfold Bz
  have h1 : (|T| + 22) ^ 3 ≤ (|T'| + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : Real.exp (π * (|T| + 10) / 2) ≤ Real.exp (π * (|T'| + 10) / 2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)

theorem norm_zetaF_le_Bz (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ Bz T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hB := Bz_ge T
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_zetaF_left hre1 h).trans ?_
    have hR : 3 / 4 ≤ 1 - w.re := by linarith
    have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
      have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
          (by norm_num) hR
      nlinarith
    have hE : Real.exp (π * |w.im| / 2) ≤ Real.exp (π * (|T| + 10) / 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hpi := Real.pi_lt_d4
    calc 1.18 * π * 40320 * ‖w - 1‖ * Real.exp (π * |w.im| / 2) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
        ≤ 1.18 * 3.1416 * 40320 * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) *
          (1.38 * (|T| + 22) ^ 2) := by gcongr
      _ ≤ Bz T := by
          unfold Bz
          have hE0 := Real.exp_pos (π * (|T| + 10) / 2)
          have : (1.18 * 3.1416 * 40320 * 1.38 : ℝ) ≤ 4e5 := by norm_num
          have hx : 0 ≤ (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2) := by positivity
          calc 1.18 * 3.1416 * 40320 * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) *
                (1.38 * (|T| + 22) ^ 2)
              = (1.18 * 3.1416 * 40320 * 1.38) * ((|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2)) := by
                ring
            _ ≤ 4e5 * ((|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2)) :=
                mul_le_mul_of_nonneg_right this hx
            _ = _ := by ring
  · refine (norm_zetaF_le (by linarith)).trans ?_
    have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
    have : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
    refine this.trans ?_
    have : 5 * (|T| + 22) ^ 2 ≤ 4e5 * (|T| + 22) ^ 3 := by
      have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
      nlinarith [sq_nonneg (|T| + 22)]
    linarith

theorem LFunction_one_mod_one : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta :=
  DirichletCharacter.LFunction_modOne_eq

theorem norm_zeta_two_ge {s : ℂ} (hs : s.re = 2) : 2 - π ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
  have := norm_LFunction_two_ge (1 : DirichletCharacter ℂ 1) hs
  rwa [LFunction_one_mod_one] at this

theorem norm_zeta_two_le {s : ℂ} (hs : s.re = 2) : ‖riemannZeta s‖ ≤ π ^ 2 / 6 := by
  have := norm_LFunction_two_le (1 : DirichletCharacter ℂ 1) hs
  rwa [LFunction_one_mod_one] at this

theorem norm_logDeriv_zeta_right (y : ℝ) :
    ‖logDeriv riemannZeta (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C3 := by
  have := norm_logDeriv_L_right (1 : DirichletCharacter ℂ 1) y
  rwa [LFunction_one_mod_one] at this

theorem zetaF_center_ge (T : ℝ) : 0.355 ≤ ‖zetaF (2 + T * I)‖ := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [zetaF_of_ne hne, norm_mul]
  have h1 : 1 ≤ ‖(2 : ℂ) + T * I - 1‖ := by
    have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - 1)
    simp at this; norm_num at this; linarith
  have h2 := norm_zeta_two_ge (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  have h3 : (0.355 : ℝ) ≤ 2 - π ^ 2 / 6 := by nlinarith [Real.pi_pos]
  nlinarith [norm_nonneg (riemannZeta (2 + T * I))]

theorem zetaF_center_lt (T : ℝ) : ‖zetaF (2 + T * I)‖ < Bz T := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [zetaF_of_ne hne, norm_mul]
  have h1 : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp; norm_num
  have h2 := norm_zeta_two_le (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  have h3 : π ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
  have hB := Bz_ge T
  have hT0 := abs_nonneg T
  have h4 : (1 + |T|) * 1.65 < 4e5 * (|T| + 22) ^ 3 := by nlinarith [sq_nonneg (|T| + 22)]
  calc ‖(2 : ℂ) + T * I - 1‖ * ‖riemannZeta (2 + T * I)‖ ≤ (1 + |T|) * 1.65 :=
        mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by positivity)
    _ < _ := by linarith

theorem log_Bz_le (T : ℝ) : Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * |T| := by
  have hT0 := abs_nonneg T
  have e : Bz T / 0.355 = (4e5 / 0.355) * (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2) := by
    unfold Bz; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow]
  have h1 : Real.log (4e5 / 0.355) ≤ 13.94 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e13 : Real.exp 13.94 = Real.exp 1 ^ 13 * Real.exp 0.94 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h094 : 2.5588 ≤ Real.exp 0.94 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.94) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e13]
    have : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) h.le 13
    nlinarith [pow_pos (Real.exp_pos 1) 13]
  have h2 : Real.log (|T| + 22) ≤ Real.log 22 + |T| / 22 := by
    have : Real.log (|T| + 22) - Real.log 22 ≤ |T| / 22 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (|T| + 22) / 22 by positivity)
      linarith [show (|T| + 22) / 22 - 1 = |T| / 22 by ring]
    linarith
  have h22 : Real.log 22 ≤ 3.0911 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e3 : Real.exp 3.0911 = Real.exp 1 ^ 3 * Real.exp 0.0911 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h09 : 1.09537 ≤ Real.exp 0.0911 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0911) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
    nlinarith [pow_pos (Real.exp_pos 1) 3]
  have hpi := Real.pi_lt_d4
  push_cast
  nlinarith

theorem zetaF_ne_zero_right {s : ℂ} (hs : 1 < s.re) : zetaF s ≠ 0 := by
  have hne : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [zetaF_of_ne hne]
  exact mul_ne_zero (sub_ne_zero.2 hne) (riemannZeta_ne_zero_of_one_lt_re hs)

theorem zetaF_ne_zero_strip {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 0) : zetaF s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hs1 : s ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  rw [zetaF_left_eq hs0 (by linarith)]
  have hre1 : (1 - s).re = 1 - s.re := by simp
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero (zetaF_ne_zero_right (by rw [hre1]; linarith)) (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have h := congrArg Complex.re hk
    simp at h

    have hk' : s.re = 2 * k := by
      have hp := Real.pi_pos
      field_simp at h
      nlinarith
    have hk1 : (k : ℝ) < 0 := by linarith
    have hk2 : -1 / 2 < (k : ℝ) := by linarith
    have : k < 0 := by exact_mod_cast hk1
    have : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    omega

theorem logDeriv_zetaF_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt |>.deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd, zetaF_of_ne hs]
  field_simp

theorem norm_logDeriv_zetaF_right (y : ℝ) :
    ‖logDeriv zetaF (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C3 + 2 := by
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = 3 / 2 := by simp [hs]
  have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
  rw [logDeriv_zetaF_eq hs1 (riemannZeta_ne_zero_of_one_lt_re (by rw [hsre]; norm_num))]
  have h1 : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hsre] at this
    norm_num at this ⊢; linarith
  have h2 := norm_logDeriv_zeta_right y
  refine (norm_add_le _ _).trans ?_
  linarith

theorem ldatum_zeta : LDatum zetaF Bz 2 (C3 + 2) where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  center_lt := zetaF_center_lt
  bound := fun T w hw => norm_zetaF_le_Bz T hw
  B_ge := one_le_Bz
  B_mono := fun T T' h => Bz_mono h
  logB_lin := log_Bz_le
  D_nonneg := by norm_num
  nz_strip := fun s h1 h2 => zetaF_ne_zero_strip h1 h2
  nz_right := fun s h => zetaF_ne_zero_right h
  right_bound := norm_logDeriv_zetaF_right

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZetaExplicit
noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

noncomputable def B1 (T : ℝ) : ℝ := |T| + 13

theorem logDeriv_sub_one (s : ℂ) : logDeriv (fun s : ℂ => s - 1) s = 1 / (s - 1) := by
  rw [logDeriv_apply]
  have : deriv (fun s : ℂ => s - 1) s = 1 := by
    rw [deriv_sub_const, deriv_id'']
  rw [this]

theorem ldatum_sub_one : LDatum (fun s : ℂ => s - 1) B1 0 2 where
  diff := differentiable_id.sub_const 1
  center_ge := fun T => by
    have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - 1)
    simp at this; norm_num at this ⊢; linarith
  center_lt := fun T => by
    have : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp; norm_num
    unfold B1; linarith
  bound := fun T w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp; norm_num
    have : ‖w - 1‖ ≤ ‖w - (2 + T * I)‖ + ‖(2 : ℂ) + T * I - 1‖ := by
      calc ‖w - 1‖ = ‖(w - (2 + T * I)) + ((2 : ℂ) + T * I - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    unfold B1; linarith
  B_ge := fun T => by unfold B1; linarith [abs_nonneg T]
  B_mono := fun T T' h => by unfold B1; linarith
  logB_lin := fun T => by
    unfold B1
    have hT0 := abs_nonneg T
    rw [Real.log_div (by positivity) (by norm_num)]
    have h1 : Real.log (|T| + 13) ≤ Real.log 13 + |T| / 13 := by
      have : Real.log (|T| + 13) - Real.log 13 ≤ |T| / 13 := by
        rw [← Real.log_div (by positivity) (by norm_num)]
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (|T| + 13) / 13 by positivity)
        linarith [show (|T| + 13) / 13 - 1 = |T| / 13 by ring]
      linarith
    have h2 : Real.log 13 ≤ 13 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 13 by norm_num); linarith
    have h3 : -Real.log 0.355 ≤ 2 := by
      rw [← Real.log_inv]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 0.355⁻¹ by norm_num)
      norm_num at this ⊢; linarith
    linarith
  D_nonneg := le_rfl
  nz_strip := fun s h1 h2 => by
    intro h; rw [sub_eq_zero] at h; rw [h] at h2; simp at h2; linarith
  nz_right := fun s h => by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at h; simp at h
  right_bound := fun y => by
    rw [logDeriv_sub_one, norm_div, norm_one]
    have hs : ((3 / 2 : ℝ) : ℂ) + y * I - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [div_le_iff₀ (norm_pos_iff.2 hs)]
    have := Complex.abs_re_le_norm (((3 / 2 : ℝ) : ℂ) + y * I - 1)
    simp at this; norm_num at this ⊢; linarith

theorem sum_zerosRect_sub_one {T : ℝ} (hT : 0 < T) (h : ℂ → ℂ) :
    ∑ u ∈ zerosRectD (fun s : ℂ => s - 1) T, (multRectD (fun s : ℂ => s - 1) T u : ℂ) * h u = h 1 := by
  have hd : Differentiable ℂ (fun s : ℂ => s - 1) := differentiable_id.sub_const 1
  have hfa : AnalyticOnNhd ℂ (fun s : ℂ => s - 1) (Metric.closedBall 2 (RT T)) := fun z _ =>
    hd.analyticAt z
  have h1R : (1 : ℂ) ∈ Metric.closedBall 2 (RT T) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; norm_num; unfold RT; linarith
  have hdiv : divB (fun s : ℂ => s - 1) 2 (RT T) 1 = 1 := by
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply hfa h1R]
    have : analyticOrderAt (fun s : ℂ => s - 1) 1 = 1 := analyticOrderAt_id_sub_const_self
    rw [this]; rfl
  have hsub : zerosRectD (fun s : ℂ => s - 1) T = {1} := by
    ext u
    constructor
    · intro hu
      have h0 := eq_zero_of_mem_zerosIn hd (Finset.mem_filter.1 hu).1
      rw [Finset.mem_singleton]; exact sub_eq_zero.1 h0
    · intro hu
      rw [Finset.mem_singleton] at hu; subst hu
      rw [zerosRectD, Finset.mem_filter, zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset,
        Function.mem_support, hdiv]
      refine ⟨⟨one_ne_zero, ?_⟩, ?_⟩
      · norm_num; unfold RT; linarith
      · simp only [zT_re, zT_im, wT_re, wT_im, Complex.one_re, Complex.one_im]
        refine ⟨by norm_num, by norm_num, by linarith, hT⟩
  rw [hsub, Finset.sum_singleton]
  unfold multRectD
  rw [hdiv]; simp

noncomputable def hZeta (φ : ℝ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  logDeriv riemannZeta s * (mellin φ s * (x : ℂ) ^ s)

theorem hIntD_zetaF_eq (φ : ℝ → ℂ) (x : ℝ) {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    hIntD zetaF φ x s = hIntD (fun s : ℂ => s - 1) φ x s + hZeta φ x s := by
  rw [hIntD, hIntD, hZeta, logDeriv_zetaF_eq hs hz, logDeriv_sub_one]; ring

theorem zeta_ne_zero_of_zetaF {s : ℂ} (hs : s ≠ 1) (h : zetaF s ≠ 0) : riemannZeta s ≠ 0 := by
  intro h0; apply h; rw [zetaF_of_ne hs, h0, mul_zero]

theorem explicit_formula_zeta_seq {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) :
      Tendsto (fun k => ∑ u ∈ zerosRectD zetaF (goodSeqD ldatum_zeta k),
          (multRectD zetaF (goodSeqD ldatum_zeta k) u : ℂ) * (mellin φ u * (x : ℂ) ^ u)) atTop
        (𝓝 (mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x -
          (1 / (2 * π) : ℂ) * ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I))) := by
  have hlim := explicit_formulaD_seq ldatum_zeta hφ hx
  obtain ⟨T', hT', hlim1⟩ := explicit_formulaD ldatum_sub_one hφ hx

  have hconst : ∀ k, ∑ u ∈ zerosRectD (fun s : ℂ => s - 1) (T' k),
      (multRectD (fun s : ℂ => s - 1) (T' k) u : ℂ) * (mellin φ u * (x : ℂ) ^ u) = mellin φ 1 * x := by
    intro k
    have hpos : 0 < T' k := by linarith [(hT' k).1, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    rw [sum_zerosRect_sub_one hpos, Complex.cpow_one]
  simp_rw [hconst] at hlim1
  have hM1 := tendsto_nhds_unique tendsto_const_nhds hlim1
  have hR1 : ∀ y : ℝ, ((3 / 2 : ℝ) : ℂ) + y * I ≠ 1 := fun y h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hL1 : ∀ y : ℝ, ((-1 / 2 : ℝ) : ℂ) + y * I ≠ 1 := fun y h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hRz : ∀ y : ℝ, riemannZeta (((3 / 2 : ℝ) : ℂ) + y * I) ≠ 0 := fun y =>
    riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
  have hLz : ∀ y : ℝ, riemannZeta (((-1 / 2 : ℝ) : ℂ) + y * I) ≠ 0 := fun y =>
    zeta_ne_zero_of_zetaF (hL1 y) (zetaF_ne_zero_strip (by simp; norm_num) (by simp; norm_num))
  have iR := integrable_hIntD_right ldatum_zeta hφ hx
  have iL := integrable_hIntD_left ldatum_zeta hφ hx
  have iR1 := integrable_hIntD_right ldatum_sub_one hφ hx
  have iL1 := integrable_hIntD_left ldatum_sub_one hφ hx
  set A := ∫ y : ℝ, hIntD zetaF φ x (((3 / 2 : ℝ) : ℂ) + y * I) with hA
  set A1 := ∫ y : ℝ, hIntD (fun s : ℂ => s - 1) φ x (((3 / 2 : ℝ) : ℂ) + y * I) with hA1
  set Bv := ∫ y : ℝ, hIntD zetaF φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hBv
  set B1v := ∫ y : ℝ, hIntD (fun s : ℂ => s - 1) φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hB1v
  have IR : ∫ y : ℝ, hZeta φ x (((3 / 2 : ℝ) : ℂ) + y * I) = A - A1 := by
    rw [hA, hA1, ← integral_sub iR iR1]
    apply integral_congr_ae; filter_upwards with y; rw [hIntD_zetaF_eq φ x (hR1 y) (hRz y)]; ring
  have IL : ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I) = Bv - B1v := by
    rw [hBv, hB1v, ← integral_sub iL iL1]
    apply integral_congr_ae; filter_upwards with y; rw [hIntD_zetaF_eq φ x (hL1 y) (hLz y)]; ring

  have hS := SsumG_eq_line (1 : DirichletCharacter ℂ 1) hφ hx
  have hF : ∀ t : ℝ, Fline (1 : DirichletCharacter ℂ 1) φ x (((3 / 2 : ℝ) : ℂ) + t * I) =
      -hZeta φ x (((3 / 2 : ℝ) : ℂ) + t * I) := by
    intro t
    rw [Fline, hZeta, LFunction_one_mod_one, logDeriv_apply]; ring
  simp_rw [hF, integral_neg, IR] at hS
  convert hlim using 2
  rw [hM1, hS, IL]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem explicit_formula_zeta {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 0 < x) :
    ∃ T : ℕ → ℝ, (∀ k : ℕ, T k ∈ Icc ((k : ℝ) + 1) ((k : ℝ) + 2)) ∧
      Tendsto (fun k => ∑ u ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) u : ℂ) *
          (mellin φ u * (x : ℂ) ^ u)) atTop
        (𝓝 (mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x -
          (1 / (2 * π) : ℂ) * ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I))) :=
  ⟨goodSeqD ldatum_zeta, goodSeqD_mem ldatum_zeta, explicit_formula_zeta_seq hφ hx⟩

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZetaPoly
noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

namespace TernaryGoldbach.Explicit

theorem norm_zetaF_left_poly {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) *
      ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  have hP1 : (1:ℝ) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) (by norm_num)
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, sub_zero, norm_zero,
      Complex.zero_re, mul_zero, zero_div, add_zero, mul_one, zero_add]
    norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_40320 (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by positivity
  have hsw : ‖Complex.sin (π * w / 2)‖ / ‖w‖ ≤ 1.18 * (π / 2) * Real.exp (π * |w.im| / 2) := by
    rw [div_le_iff₀ hwn]
    calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
      _ = _ := by ring
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * (Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ)) *
          (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by gcongr
    _ = 2 * 40320 * 1.18 * (π / 2) * (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by ring
    _ ≤ 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
        gcongr

noncomputable def BPz (T : ℝ) : ℝ := 5.61e5 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)

theorem BPz_ge (T : ℝ) : 5.61e5 * (|T| + 22) ^ 3 ≤ BPz T := by
  unfold BPz
  have : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) := Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
  have h0 : 0 ≤ 5.61e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith

theorem norm_zetaF_le_BPz (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ BPz T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hB := BPz_ge T
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_zetaF_left_poly hre1 h).trans ?_
    have hR : 3 / 4 ≤ 1 - w.re := by linarith
    have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
      have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
          (by norm_num) hR
      nlinarith
    have hP : (1.25 * (|w.im| + 1)) ^ (9 : ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hpi := Real.pi_lt_d4
    have he := Real.exp_one_lt_d9
    calc 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) *
          ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
        ≤ 2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ (9 : ℝ) *
          (|T| + 22) * (1.38 * (|T| + 22) ^ 2) := by gcongr
      _ ≤ BPz T := by
          unfold BPz
          have hx : 0 ≤ (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ) := by positivity
          have : (2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * 1.38 : ℝ) ≤ 5.61e5 := by norm_num
          calc 2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ (9 : ℝ) *
                (|T| + 22) * (1.38 * (|T| + 22) ^ 2)
              = (2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * 1.38) *
                ((|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)) := by ring
            _ ≤ 5.61e5 * ((|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)) :=
                mul_le_mul_of_nonneg_right this hx
            _ = _ := by ring
  · refine (norm_zetaF_le (by linarith)).trans ?_
    have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
    have : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
    refine this.trans ?_
    have : 5 * (|T| + 22) ^ 2 ≤ 5.61e5 * (|T| + 22) ^ 3 := by
      have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
      nlinarith [sq_nonneg (|T| + 22)]
    linarith

theorem polyDatum_zeta : PolyDatum zetaF BPz 12 where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  bound := fun T w hw => norm_zetaF_le_BPz T hw
  B_ge := fun T => by
    have := BPz_ge T
    have : (1:ℝ) ≤ 5.61e5 * (|T| + 22) ^ 3 := by
      have : (22:ℝ) ^ 3 ≤ (|T| + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
      nlinarith
    linarith
  B_mono := fun T T' h => by
    unfold BPz
    have h1 : (|T| + 22) ^ 3 ≤ (|T'| + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (1.25 * (|T| + 11)) ^ (9 : ℝ) ≤ (1.25 * (|T'| + 11)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
  growth := fun T0 m hT0 hm => by
    have e : ∀ c : ℝ, 0 ≤ c → Real.log (BPz c / 0.355) = Real.log 5.61e5 + 3 * Real.log (c + 22) +
        9 * Real.log (1.25 * (c + 11)) - Real.log 0.355 := by
      intro c hc
      unfold BPz
      rw [abs_of_nonneg hc, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_rpow (by positivity)]
      push_cast; ring
    rw [e _ (by linarith), e _ hT0.le]
    have h1 : Real.log (T0 + m + 22) - Real.log (T0 + 22) ≤ m / T0 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hT0]; nlinarith
    have h2 : Real.log (1.25 * (T0 + m + 11)) - Real.log (1.25 * (T0 + 11)) ≤ m / T0 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hT0]; nlinarith
    have : 12 * m / T0 = 3 * (m / T0) + 9 * (m / T0) := by ring
    linarith
  κ_nonneg := by norm_num

theorem zetaF_ne_zero_re_zero {s : ℂ} (h0 : s.re = 0) : zetaF s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst hs0; rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
  rw [zetaF_left_eq hs0 (by rw [h0]; norm_num)]
  have hs1 : s ≠ 1 := by intro h; rw [h] at h0; simp at h0
  have hre1 : (1 - s).re = 1 := by simp [h0]
  have h1s : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero ?_ (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs0
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hs : s = 2 * (k : ℂ) := by
      have : (π : ℂ) * (s - 2 * k) = 0 := by linear_combination 2 * hk
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hπ
      · linear_combination h
    have hk0 : k = 0 := by
      have := congrArg Complex.re hs
      simp [h0] at this
      exact_mod_cast this
    rw [hs, hk0]; simp
  · rw [zetaF_of_ne h1s]
    refine mul_ne_zero (by rw [show 1 - s - 1 = -s by ring]; exact neg_ne_zero.2 hs0) ?_
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hre1])

theorem zetaF_ne_zero_one_le {s : ℂ} (h : 1 ≤ s.re) : zetaF s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [zetaF_one]; exact one_ne_zero
  rw [zetaF_of_ne hs1]
  exact mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re h)

theorem zerosRectD_zetaF_cases {T : ℝ} {u : ℂ} (hu : u ∈ zerosRectD zetaF T) :
    zetaF u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)) := by
  rw [zerosRectD, Finset.mem_filter] at hu
  obtain ⟨hu, h1, h2, -, -⟩ := hu
  simp only [zT_re, wT_re] at h1 h2
  have hL := eq_zero_of_mem_zerosIn differentiable_zetaF hu
  refine ⟨hL, Or.inr ⟨?_, ?_⟩⟩
  · by_contra h
    push Not at h
    rcases lt_or_eq_of_le h with h' | h'
    · exact zetaF_ne_zero_strip (by linarith) h' hL
    · exact zetaF_ne_zero_re_zero h' hL
  · by_contra h
    push Not at h
    exact zetaF_ne_zero_one_le h hL

theorem norm_zeta_le_of_two_le {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ π ^ 2 / 6 := by
  rw [← LSeries_one_eq_riemannZeta (by linarith), LSeries]
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    simp only [Pi.one_apply, norm_one]
    rw [← Real.rpow_two]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn hs)

theorem Gamma_le_four_thirds {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 4 / 3 := by
  have h34 : Real.Gamma (3 / 4) ≤ 4 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 4) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 4 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_two] at h
  exact h.trans (max_le h34 (by norm_num))

theorem norm_zetaF_far {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ -1) :
    ‖zetaF w‖ ≤ 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by
  have hpi := Real.pi_gt_three
  have hw1 : w ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  have h1w : 1 - w ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zetaF_of_ne hw1, hFE]
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ (2 * π) ^ (-2 : ℝ) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    simp; linarith
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_40320 (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hcos : ‖Complex.cos (π * (1 - w) / 2)‖ ≤ Real.exp (π * |w.im| / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖riemannZeta (1 - w)‖ ≤ π ^ 2 / 6 := norm_zeta_le_of_two_le (by rw [hre1]; linarith)
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  have hpp : (2 * π) ^ (-2 : ℝ) * (π ^ 2 / 6) = 1 / 24 := by
    rw [Real.rpow_neg (by positivity), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp; ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by positivity
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.cos (π * (1 - w) / 2)‖ * ‖riemannZeta (1 - w)‖)
      ≤ ‖w - 1‖ * (2 * (2 * π) ^ (-2 : ℝ) * (Real.exp (-(φ * |w.im|)) * 40320 *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ)) * Real.exp (π * |w.im| / 2) * (π ^ 2 / 6)) := by
        gcongr
    _ = 2 * 40320 * ((2 * π) ^ (-2 : ℝ) * (π ^ 2 / 6)) *
          (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by ring
    _ ≤ 2 * 40320 * (1 / 24) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by
        rw [hpp]; gcongr
    _ = _ := by ring

theorem norm_zetaF_near {w : ℂ} (h1 : -1 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (2 : ℝ) *
      ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  have hP1 : (1:ℝ) ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) (by norm_num)
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, sub_zero, norm_zero,
      Complex.zero_re, mul_zero, zero_div, add_zero, mul_one, zero_add]
    norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * (4 / 3) * (1.25 * (|w.im| + 1)) ^ (2 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_four_thirds (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) := by positivity
  have hsw : ‖Complex.sin (π * w / 2)‖ / ‖w‖ ≤ 1.18 * (π / 2) * Real.exp (π * |w.im| / 2) := by
    rw [div_le_iff₀ hwn]
    calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
      _ = _ := by ring
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * (Real.exp (-(φ * |w.im|)) * (4 / 3) * (1.25 * (|w.im| + 1)) ^ (2 : ℝ)) *
          (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by gcongr
    _ = 2 * (4 / 3) * 1.18 * (π / 2) * (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (2 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by ring
    _ ≤ 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 *
          (1.25 * (|w.im| + 1)) ^ (2 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
        gcongr

noncomputable def BPz2 (T : ℝ) : ℝ :=
  9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2

theorem rpow_nat_eq (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n

theorem norm_zetaF_le_BPz2 (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ BPz2 T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hpi := Real.pi_lt_d4
  have he := Real.exp_one_lt_d9
  have hA0 : 0 ≤ 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by positivity
  have hB0 : 0 ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
  have hq1 : 1.25 * (|w.im| + 1) ≤ 1.25 * (|T| + 11) := by linarith
  unfold BPz2
  rcases le_total w.re (-1) with hfar | hnear
  · refine (norm_zetaF_far hre1 hfar).trans ?_
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_nat_eq]
    have hP : (1.25 * (|w.im| + 1)) ^ 9 ≤ (1.25 * (|T| + 11)) ^ 9 :=
      pow_le_pow_left₀ (by positivity) hq1 9
    have : 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 9 * ‖w - 1‖ ≤
        9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by
      have h0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ 9 := by positivity
      calc 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 9 * ‖w - 1‖
          ≤ 3360 * 2.7182818286 * (1.25 * (|T| + 11)) ^ 9 * (|T| + 22) := by gcongr
        _ ≤ 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by
            have : (0:ℝ) ≤ (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by positivity
            nlinarith
    linarith
  · rcases le_total w.re (1 / 4) with h | h
    · refine (norm_zetaF_near hnear h).trans ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_nat_eq]
      have hR : 3 / 4 ≤ 1 - w.re := by linarith
      have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
        have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
          apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
            (by norm_num) hR
        nlinarith
      have hP : (1.25 * (|w.im| + 1)) ^ 2 ≤ (1.25 * (|T| + 11)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq1 2
      have : 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 2 * ‖w - 1‖ *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
        calc 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 2 * ‖w - 1‖ *
              (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
            ≤ 2 * (4 / 3) * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ 2 *
                (|T| + 22) * (1.38 * (|T| + 22) ^ 2) := by gcongr
          _ ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
              have : (0:ℝ) ≤ (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
              nlinarith
      linarith
    · refine (norm_zetaF_le (by linarith)).trans ?_
      have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
      have h5 : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
      have h6 : 5 * (|T| + 22) ^ 2 ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
        have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
        have h11 : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ 2 := one_le_pow₀ (by linarith)
        have : (|T| + 22) ^ 2 ≤ (|T| + 22) ^ 3 := by nlinarith [sq_nonneg (|T| + 22)]
        nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ |T| + 22) 3]
      linarith

theorem polyDatum_zeta2 : PolyDatum zetaF BPz2 10 where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  bound := fun T w hw => norm_zetaF_le_BPz2 T hw
  B_ge := fun T => by
    unfold BPz2
    have h1 : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ 9 := one_le_pow₀ (by linarith [abs_nonneg T])
    have h2 : (0:ℝ) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
    have h3 : (1:ℝ) ≤ 9200 * (|T| + 22) := by linarith [abs_nonneg T]
    nlinarith
  B_mono := fun T T' h => by
    unfold BPz2
    have a1 : 0 ≤ |T| + 22 := by positivity
    have a2 : 0 ≤ 1.25 * (|T| + 11) := by positivity
    have b1 : |T| + 22 ≤ |T'| + 22 := by linarith
    have b2 : 1.25 * (|T| + 11) ≤ 1.25 * (|T'| + 11) := by linarith
    have c1 := pow_le_pow_left₀ a2 b2 9
    have c2 := pow_le_pow_left₀ a2 b2 2
    have c3 := pow_le_pow_left₀ a1 b1 3
    gcongr
  growth := fun T0 m hT0 hm => by
    set r := 1 + m / T0 with hr
    have hr1 : 1 ≤ r := by rw [hr]; have := div_nonneg hm hT0.le; linarith
    have e1 : (T0 + m) + 22 ≤ r * (T0 + 22) := by
      rw [hr, add_mul, div_mul_eq_mul_div, one_mul]
      have : m ≤ m * (T0 + 22) / T0 := by rw [le_div_iff₀ hT0]; nlinarith
      linarith
    have e2 : 1.25 * ((T0 + m) + 11) ≤ r * (1.25 * (T0 + 11)) := by
      rw [hr, add_mul, div_mul_eq_mul_div, one_mul]
      have : 1.25 * m ≤ m * (1.25 * (T0 + 11)) / T0 := by rw [le_div_iff₀ hT0]; nlinarith
      linarith
    have hB : BPz2 (T0 + m) ≤ r ^ 10 * BPz2 T0 := by
      unfold BPz2
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ T0 + m), abs_of_nonneg hT0.le]
      have p1 : (1.25 * (T0 + m + 11)) ^ 9 ≤ r ^ 9 * (1.25 * (T0 + 11)) ^ 9 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 9
      have p2 : (1.25 * (T0 + m + 11)) ^ 2 ≤ r ^ 2 * (1.25 * (T0 + 11)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 2
      have p3 : (T0 + m + 22) ^ 3 ≤ r ^ 3 * (T0 + 22) ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 3
      have hr5 : r ^ 5 ≤ r ^ 10 := pow_le_pow_right₀ hr1 (by norm_num)
      have q1 : 9200 * (T0 + m + 22) * (1.25 * (T0 + m + 11)) ^ 9 ≤
          r ^ 10 * (9200 * (T0 + 22) * (1.25 * (T0 + 11)) ^ 9) := by
        calc 9200 * (T0 + m + 22) * (1.25 * (T0 + m + 11)) ^ 9
            ≤ 9200 * (r * (T0 + 22)) * (r ^ 9 * (1.25 * (T0 + 11)) ^ 9) := by gcongr
          _ = r ^ 10 * (9200 * (T0 + 22) * (1.25 * (T0 + 11)) ^ 9) := by ring
      have q2 : 20 * (T0 + m + 22) ^ 3 * (1.25 * (T0 + m + 11)) ^ 2 ≤
          r ^ 10 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by
        calc 20 * (T0 + m + 22) ^ 3 * (1.25 * (T0 + m + 11)) ^ 2
            ≤ 20 * (r ^ 3 * (T0 + 22) ^ 3) * (r ^ 2 * (1.25 * (T0 + 11)) ^ 2) := by gcongr
          _ = r ^ 5 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by ring
          _ ≤ r ^ 10 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by gcongr
      linarith
    have hB0 : 0 < BPz2 T0 := by unfold BPz2; positivity
    have hlog : Real.log (BPz2 (T0 + m)) ≤ 10 * Real.log r + Real.log (BPz2 T0) := by
      have e : 10 * Real.log r + Real.log (BPz2 T0) = Real.log (r ^ 10 * BPz2 T0) := by
        rw [Real.log_mul (by positivity) hB0.ne', Real.log_pow]; push_cast; ring
      rw [e]
      exact Real.log_le_log (by unfold BPz2; positivity) hB
    have hlr : Real.log r ≤ m / T0 := by
      have := Real.log_le_sub_one_of_pos (show 0 < r by linarith); rw [hr] at this ⊢; linarith
    rw [Real.log_div (by unfold BPz2; positivity) (by norm_num), Real.log_div hB0.ne' (by norm_num)]
    have : 10 * m / T0 = 10 * (m / T0) := by ring
    linarith
  κ_nonneg := by norm_num

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ZetaBound
noncomputable section
open Complex MeasureTheory Set Filter Metric FourierTransform
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

theorem norm_G_tail_floor {δ T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {s : ℂ} (hr1 : -1 ≤ s.re)
    (hr2 : s.re ≤ 1) (hτ : T0 < |s.im|) :
    ‖Gr s δ 0‖ ≤ EB T0 * rhoB ^ ⌊(|s.im| - T0) / 4.4⌋₊ +
      EA T0 δ * rhoA δ ^ ⌊(|s.im| - T0) / 4.4⌋₊ := by
  have hT00 : 0 < T0 := by linarith [le_max_right (10 * π * |δ|) 50]
  set k := ⌊(|s.im| - T0) / 4.4⌋₊ with hk
  have hkle : (k : ℝ) * 4.4 ≤ |s.im| - T0 := by
    have h0 : 0 ≤ (|s.im| - T0) / 4.4 := div_nonneg (by linarith) (by norm_num)
    have := Nat.floor_le h0
    rwa [le_div_iff₀ (by norm_num)] at this
  have hGt := norm_G_tail s δ hr1 hr2 hT0 hτ.le
  have hB' : Real.exp (-0.1398 * (|s.im| - T0)) ≤ rhoB ^ k := by
    unfold rhoB; rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    nlinarith
  have hA' : EA T0 δ * Real.exp (-1.93 * ((|s.im| - T0) / (π * |δ|))) ≤ EA T0 δ * rhoA δ ^ k := by
    by_cases hδ : δ = 0
    · unfold EA; simp [hδ]
    · refine mul_le_mul_of_nonneg_left ?_ (EA_nonneg T0 δ)
      unfold rhoA; rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have hδ0 : 0 < |δ| := abs_pos.2 hδ
      have hP : 0 < π * |δ| := by positivity
      have h1 : (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (|s.im| - T0) / (π * |δ|) := by
        calc (k : ℝ) * 4.4 / (π * (|δ| + 1)) ≤ (k : ℝ) * 4.4 / (π * |δ|) := by
              apply div_le_div_of_nonneg_left (by positivity) hP; nlinarith [Real.pi_pos]
          _ ≤ _ := div_le_div_of_nonneg_right hkle hP.le
      have e : (k : ℝ) * -(1.93 * 4.4 / (π * (|δ| + 1))) =
          -1.93 * ((k : ℝ) * 4.4 / (π * (|δ| + 1))) := by ring
      rw [e]; nlinarith
  have := mul_le_mul_of_nonneg_left hB' (EB_nonneg hT00.le)
  linarith

noncomputable def Vz (δ : ℝ) : ℝ :=
  112 * (2 / Real.log 2 + 4.8) * (40 * (2 / thetaD δ) + 2.6 * (2 / thetaD δ ^ 2))

theorem norm_integral_hZeta_le (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hZeta (fδ δ) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * Vz δ := by
  set θ := thetaD δ with hθ
  have hθ0 : 0 < θ := thetaD_pos δ
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₁1 : 2 / 3 ≤ c₁ := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    rw [hc₁]; linarith
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * 112 * c₁ *
    (40 * Real.exp (-(θ * |y|)) + 2.6 * (|y| * Real.exp (-(θ * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθ0).const_mul 40).add
      ((integrable_abs_mul_exp hθ0).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta (fδ δ) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
    have hz : riemannZeta s ≠ 0 :=
      zeta_ne_zero_of_zetaF hs1 (zetaF_ne_zero_strip (by rw [hsre]; norm_num) (by rw [hsre]; norm_num))
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x hx, hsre, mellin_fδ]
    have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
      rw [logDeriv_zetaF_eq hs1 hz]; ring
    have hL := norm_logDeriv_leftD ldatum_zeta y
    have hLB := log_Bz_le y
    have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
          c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
    have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre] at this
      norm_num at this ⊢; linarith
    have hld' : ‖logDeriv riemannZeta s‖ ≤ c₁ * (40 + 2.6 * |y|) := by
      rw [hld]; refine (norm_sub_le _ _).trans ?_; nlinarith
    have hGs := norm_G_uniform s δ (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
    rw [hsim] at hGs
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (‖Gr s δ 0‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (40 + 2.6 * |y|)) * (112 * Real.exp (-(θ * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hld' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθ0).const_mul _)
    ((integrable_abs_mul_exp hθ0).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθ0, integral_abs_mul_exp_neg_mul_abs hθ0]
  unfold Vz; rw [← hθ, ← hc₁]; ring

theorem mellin_fδ_one (δ : ℝ) :
    mellin (fδ δ) 1 = 𝓕 (fun u : ℝ => ((if 0 < u then u ^ 2 * Real.exp (-u ^ 2 / 2) else 0 : ℝ) : ℂ)) (-δ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * -δ) * Complex.I) •
    (((if 0 < v then v ^ 2 * Real.exp (-v ^ 2 / 2) else 0 : ℝ) : ℂ)) with hg
  have hR : ∫ v : ℝ, g v = ∫ v in Ioi (0:ℝ), g v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      have : ¬ 0 < u := hu
      simp [hg, this])).symm
  rw [hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [hg, sub_self, Complex.cpow_zero, one_smul, if_pos ht, fδ, smul_eq_mul]
  push_cast; ring_nf

noncomputable def errZ (T0 δ x : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) + E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    112 * Z3g BPz2 0 / x + Vz δ / (2 * π * (x * √x))

theorem norm_SsumG_zeta_le (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2) :
    ‖SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - mellin (fδ δ) 1 * x‖ ≤ errZ T0 δ x * x := by
  have hx0 : 0 < x := by linarith
  have h50 : 50 ≤ T0 := (le_max_right _ _).trans hT0
  have hT00 : 0 < T0 := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_zeta (goodSmoothing_fδ δ) hx0
  set I0 := ∫ y : ℝ, hZeta (fδ δ) x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0

  have hG : ∀ ρ : ℂ, zetaF ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
    have : riemannZeta ρ = 0 := by
      rw [zetaF_of_ne hρ1] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hρ1
      · exact h
    exact hRH ρ this h1 h2 h3
  have hbound : ∀ T : ℝ, ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) *
      (mellin (fδ δ) u * (x : ℂ) ^ u)‖ ≤
      112 * Z3g BPz2 0 + √x * E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) +
        x * E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) := by
    intro T
    refine zero_sum_boundG polyDatum_zeta2 (fun T u hu => zerosRectD_zetaF_cases hu) h50 hG
      (mellin (fδ δ)) (G0 := 112) (by rw [mellin_fδ]; simpa using norm_G_uniform 0 δ (by simp) (by simp))
      (F := fline δ) (F' := flineD δ) (fun t => by rw [mellin_fδ, fline])
      (hasDerivAt_fline δ) (continuous_flineD δ) (by positivity) (by positivity)
      (integrable_norm_sq_fline δ) (integrable_norm_sq_flineD δ) (integral_norm_sq_fline_le δ)
      (integral_norm_sq_flineD_le δ) (EB_nonneg hT00.le) (EA_nonneg T0 δ) (Real.exp_pos _).le
      rhoB_lt_one (Real.exp_pos _).le (rhoA_lt_one δ) (fun s h1 h2 h3 => by
        rw [mellin_fδ]; exact norm_G_tail_floor hT0 (by linarith) h2.le h3) hx T
  have h1 : ‖mellin (fδ δ) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - (1 / (2 * π) : ℂ) * I0‖ ≤
      112 * Z3g BPz2 0 + √x * E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) +
        x * E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hbound (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * Vz δ / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hZeta_le δ hx0) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - mellin (fδ δ) 1 * x =
      -((mellin (fδ δ) 1 * x - SsumG (1 : DirichletCharacter ℂ 1) (fδ δ) x - (1 / (2 * π) : ℂ) * I0) +
        (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  unfold errZ
  have hs0 : 0 < √x := Real.sqrt_pos.2 hx0
  have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hrp : x ^ (-(1 / 2) : ℝ) = 1 / √x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  set s := √x with hs_def
  rw [← hs]
  field_simp
  ring

theorem E2g_mono_A {B : ℝ → ℝ} {κ T0 EB' EA1 EA2 ρB ρ1 ρ2 : ℝ} (hZ : 0 ≤ Z3g B T0)
    (hc : 0 ≤ c3g κ T0) (hEA1 : 0 ≤ EA1) (hEA : EA1 ≤ EA2) (hρ10 : 0 ≤ ρ1) (hρ : ρ1 ≤ ρ2)
    (hρ2 : ρ2 < 1) : E2g B κ T0 EB' EA1 ρB ρ1 ≤ E2g B κ T0 EB' EA2 ρB ρ2 := by
  unfold E2g
  have h1 := inv_one_sub_mono hρ hρ2
  have h0 : 0 ≤ 1 / (1 - ρ1) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have h2 : 1 / (1 - ρ1) ^ 2 ≤ 1 / (1 - ρ2) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, div_pow, one_pow] at this
  have hX : 2 * Z3g B T0 / (1 - ρ1) + 2 * c3g κ T0 / (1 - ρ1) ^ 2 ≤
      2 * Z3g B T0 / (1 - ρ2) + 2 * c3g κ T0 / (1 - ρ2) ^ 2 := by
    rw [div_eq_mul_one_div (2 * Z3g B T0), div_eq_mul_one_div (2 * c3g κ T0),
      div_eq_mul_one_div (2 * Z3g B T0) (1 - ρ2), div_eq_mul_one_div (2 * c3g κ T0) ((1 - ρ2) ^ 2)]
    gcongr
  have hX0 : 0 ≤ 2 * Z3g B T0 / (1 - ρ1) + 2 * c3g κ T0 / (1 - ρ1) ^ 2 := by
    have : 0 < 1 - ρ1 := by linarith
    positivity
  have := mul_le_mul hEA hX hX0 (hEA1.trans hEA)
  linarith

theorem E2z_mono {T0 δ r : ℝ} (hT0 : 0 < T0) (hr : 0 < r) (hr1 : r ≤ 1) (hT : 10 * π * |δ| ≤ T0) :
    E2g BPz2 10 T0 (EB T0) (EA T0 (δ * r)) rhoB (rhoA (δ * r)) ≤
      E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) :=
  E2g_mono_A (div_nonneg (polyDatum_zeta2.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le)
    (div_nonneg (div_nonneg (by norm_num) hT0.le) (log_ratio_pos (by norm_num) (by norm_num)).le)
    (EA_nonneg T0 _) (EA_mono hr hr1 hT) (Real.exp_pos _).le (rhoA_mono hr hr1) (rhoA_lt_one δ)

theorem Vz_nonneg (δ : ℝ) : 0 ≤ Vz δ := by
  unfold Vz
  have := thetaD_pos δ
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  positivity

theorem Vz_mono {δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : Vz (δ * r) ≤ Vz δ := by
  unfold Vz
  have hθ := thetaD_anti (δ := δ) hr hr1
  have hθ0 := thetaD_pos δ
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  gcongr

theorem E1z_nonneg (T0 : ℝ) : 0 ≤ E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) := by
  unfold E1g ZLg
  exact mul_nonneg (div_nonneg (polyDatum_zeta2.log_pos _).le
    (log_ratio_pos (by norm_num) (by norm_num)).le) (by positivity)

theorem Z3z_nonneg : 0 ≤ Z3g BPz2 0 :=
  div_nonneg (polyDatum_zeta2.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.ExplicitBoundGen
noncomputable section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

theorem polyDatum_L {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) : PolyDatum χ.LFunction (BP N) 11 where
  diff := DirichletCharacter.differentiable_LFunction hχ1
  center_ge := norm_L_center_ge χ
  bound := fun T w hw => norm_L_le_BP hχ hχ1 hw
  B_ge := fun T => le_trans (by norm_num) (one_le_BP (N := N) T)
  B_mono := fun T T' h => BP_mono N h
  growth := fun T0 m hT0 hm => log_BP_growth N hT0 hm
  κ_nonneg := by norm_num

noncomputable def VgL (D Kv θv : ℝ) : ℝ :=
  Kv * (2 / Real.log 2 + 4.8) * ((D + 37) * (2 / θv) + 2.6 * (2 / θv ^ 2))

theorem norm_integral_hIntG_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {φ : ℝ → ℂ} {Kv θv : ℝ} (hθv : 0 < θv) (hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|)))
    {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hIntG χ φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL (DN N) Kv θv := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hc₁0 : 0 ≤ c₁ := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have hD : 0 ≤ DN N + 37 := by linarith [DN_nonneg N]
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * Kv * c₁ *
    ((DN N + 37) * Real.exp (-(θv * |y|)) + 2.6 * (|y| * Real.exp (-(θv * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθv).const_mul (DN N + 37)).add
      ((integrable_abs_mul_exp hθv).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hIntG χ φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    rw [hIntG, norm_mul, norm_mul, norm_cpow_x hx, hsre]
    have hL := norm_logDeriv_L_left hχ hχ1 y
    have hLB := LB_le_linear (N := N) y
    have hL' : ‖logDeriv χ.LFunction s‖ ≤ c₁ * (DN N + 37 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (BT N y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (BT N y / 0.355) =
          c₁ * Real.log (BT N y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hLB hc₁0
    have hGs := hv y
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv χ.LFunction s‖ * (‖mellin φ s‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (DN N + 37 + 2.6 * |y|)) * (Kv * Real.exp (-(θv * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hL' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθv).const_mul _)
    ((integrable_abs_mul_exp hθv).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθv, integral_abs_mul_exp_neg_mul_abs hθv]
  unfold VgL; rw [← hc₁]; ring

theorem norm_integral_hZeta_le_gen {φ : ℝ → ℂ} {Kv θv : ℝ} (hθv : 0 < θv) (hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|)))
    {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL 3 Kv θv := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * Kv * c₁ *
    ((3 + 37) * Real.exp (-(θv * |y|)) + 2.6 * (|y| * Real.exp (-(θv * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθv).const_mul (3 + 37)).add
      ((integrable_abs_mul_exp hθv).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
    have hz : riemannZeta s ≠ 0 :=
      zeta_ne_zero_of_zetaF hs1 (zetaF_ne_zero_strip (by rw [hsre]; norm_num) (by rw [hsre]; norm_num))
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x hx, hsre]
    have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
      rw [logDeriv_zetaF_eq hs1 hz]; ring
    have hL := norm_logDeriv_leftD ldatum_zeta y
    have hLB := log_Bz_le y
    have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
          c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
    have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre] at this
      norm_num at this ⊢; linarith
    have hc₁1 : 2 / 3 ≤ c₁ := by
      have : 0 ≤ 2 / Real.log 2 := by positivity
      rw [hc₁]; linarith
    have hld' : ‖logDeriv riemannZeta s‖ ≤ c₁ * (3 + 37 + 2.6 * |y|) := by
      rw [hld]; refine (norm_sub_le _ _).trans ?_; nlinarith
    have hGs := hv y
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (‖mellin φ s‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (3 + 37 + 2.6 * |y|)) * (Kv * Real.exp (-(θv * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hld' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθv).const_mul _)
    ((integrable_abs_mul_exp hθv).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθv, integral_abs_mul_exp_neg_mul_abs hθv]
  unfold VgL; rw [← hc₁]; ring

theorem final_combine {x E0 E1 E2 V A : ℝ} (hx : 0 < x) (hA : A ≤ x ^ (-(1 / 2) : ℝ) * V / (2 * π)) :
    E0 + √x * E1 + x * E2 + A ≤ E0 + √x * E1 + x * E2 + x ^ (-(1 / 2) : ℝ) * V / (2 * π) := by
  linarith

theorem norm_SsumG_le_gen {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 1 ≤ x)
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hG : ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    {G0 : ℝ} (hM0 : ‖mellin φ 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, mellin φ (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖mellin φ s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {Kv θv : ℝ} (hθv : 0 < θv) (hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|))) :
    ‖SsumG χ φ x‖ ≤ G0 * Z3g (BP N) 0 + √x * E1g (BP N) T0 Q1 Q2 +
      x * E2g (BP N) 11 T0 EB' EA' ρB ρA + x ^ (-(1 / 2) : ℝ) * VgL (DN N) Kv θv / (2 * π) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_gen hχ hχ1 hφ hx0
  set I0 := ∫ y : ℝ, hIntG χ φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hcls : ∀ T : ℝ, ∀ u ∈ zerosRectD χ.LFunction T,
      χ.LFunction u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)) := by
    intro T u hu
    obtain ⟨h1, -, h3⟩ := zerosRect_cases hχ hχ1 (T := T) hu
    exact ⟨h1, h3⟩
  have hb : ∀ T : ℝ, ‖∑ u ∈ zerosRect χ T, (multRect χ T u : ℂ) * (mellin φ u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g (BP N) 0 + √x * E1g (BP N) T0 Q1 Q2 + x * E2g (BP N) 11 T0 EB' EA' ρB ρA := fun T =>
    zero_sum_boundG (polyDatum_L hχ hχ1) hcls hT0 hG (mellin φ) hM0 hMF hF hF' hQ1 hQ2 hF2 hF2' hFQ
      hFQ' hEB hEA hρB0 hρB1 hρA0 hρA1 htail hx T
  have h1 : ‖-SsumG χ φ x - (1 / (2 * π) : ℂ) * I0‖ ≤
      G0 * Z3g (BP N) 0 + √x * E1g (BP N) T0 Q1 Q2 + x * E2g (BP N) 11 T0 EB' EA' ρB ρA :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hb (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL (DN N) Kv θv / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hIntG_le hχ hχ1 hθv hKv hv hx0) (by positivity)
  have e : SsumG χ φ x = -((-SsumG χ φ x - (1 / (2 * π) : ℂ) * I0) + (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_SsumG_zeta_le_gen {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 1 ≤ x)
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    {G0 : ℝ} (hM0 : ‖mellin φ 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, mellin φ (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖mellin φ s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {Kv θv : ℝ} (hθv : 0 < θv) (hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|))) :
    ‖SsumG (1 : DirichletCharacter ℂ 1) φ x - mellin φ 1 * x‖ ≤ G0 * Z3g BPz2 0 +
      √x * E1g BPz2 T0 Q1 Q2 + x * E2g BPz2 10 T0 EB' EA' ρB ρA +
        x ^ (-(1 / 2) : ℝ) * VgL 3 Kv θv / (2 * π) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_zeta hφ hx0
  set I0 := ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hG : ∀ ρ : ℂ, zetaF ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
    have : riemannZeta ρ = 0 := by
      rw [zetaF_of_ne hρ1] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hρ1
      · exact h
    exact hRH ρ this h1 h2 h3
  have hb : ∀ T : ℝ, ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) * (mellin φ u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g BPz2 0 + √x * E1g BPz2 T0 Q1 Q2 + x * E2g BPz2 10 T0 EB' EA' ρB ρA := fun T =>
    zero_sum_boundG polyDatum_zeta2 (fun T u hu => zerosRectD_zetaF_cases hu) hT0 hG (mellin φ) hM0
      hMF hF hF' hQ1 hQ2 hF2 hF2' hFQ hFQ' hEB hEA hρB0 hρB1 hρA0 hρA1 htail hx T
  have h1 : ‖mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0‖ ≤
      G0 * Z3g BPz2 0 + √x * E1g BPz2 T0 Q1 Q2 + x * E2g BPz2 10 T0 EB' EA' ρB ρA :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hb (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL 3 Kv θv / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hZeta_le_gen hθv hKv hv hx0) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) φ x - mellin φ 1 * x =
      -((mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0) +
        (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

end TernaryGoldbach.Explicit
end

-- LeftIntegral
noncomputable section
open Real Complex MeasureTheory Filter TernaryGoldbach.Explicit

namespace GoldbachEnergy

def leftCoeff (D : ℝ) := (2/Real.log 2+4.8)*(2*(D+37)+2.6)

private theorem left_linear {D : ℝ} (hD : 0 ≤ D+37) (y : ℝ) :
    (2/Real.log 2+4.8)*(D+37+2.6*|y|) ≤ leftCoeff D * ‖leftPoint y‖ := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hr : (1/2:ℝ) ≤ ‖leftPoint y‖ := by
    have h := Complex.abs_re_le_norm (leftPoint y)
    norm_num [leftPoint] at h ⊢
    exact h
  have hi : |y| ≤ ‖leftPoint y‖ := by simpa [leftPoint] using Complex.abs_im_le_norm (leftPoint y)
  dsimp [leftCoeff]; rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hr hD,hi]

private theorem left_norm_integral {F : ℝ → ℂ} {D N : ℝ} (hD : 0≤D) (hn : 1≤N) (δ : ℝ)
    (hf : ∀ y, ‖F y‖ ≤ (leftCoeff D*‖leftPoint y‖)*
      (‖mellin (cancelledWeight N δ) (leftPoint y)‖*N^(-(1/2):ℝ))) :
    ‖∫ y : ℝ, F y‖ ≤
      leftCoeff D * Real.sqrt (2*π)*(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*
      N^(-(1/2):ℝ)*(2/gapAngle (twistRate δ)) := by
  have hz : 0<(twistRate δ).re := by simp [twistRate]
  have hd : 0<gapAngle (twistRate δ) := sub_pos.mpr (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0≤leftCoeff D := by unfold leftCoeff; positivity
  let K := leftCoeff D*Real.sqrt (2*π)*(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*N^(-(1/2):ℝ)
  have hpt (y : ℝ) : ‖F y‖ ≤ K*Real.exp (-(gapAngle (twistRate δ)*|y|)) := by
    apply (hf y).trans
    have hm := mul_le_mul_of_nonneg_left (left_mellin_weight hn δ y) hc
    have hpow := Real.rpow_nonneg (show 0≤N by linarith) (-(1/2):ℝ)
    convert mul_le_mul_of_nonneg_right hm hpow using 1 <;> (try dsimp only [K]) <;> ring
  have h := norm_integral_le_of_norm_le ((integrable_exp_neg_abs hd).const_mul K) (Eventually.of_forall hpt)
  rwa [integral_const_mul, integral_exp_neg_mul_abs hd] at h

theorem cancelled_left_integral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {N : ℝ} (hn : 1≤N) (δ : ℝ) :
    ‖∫ y : ℝ, hIntG χ (cancelledWeight N δ) N (leftPoint y)‖ ≤
      leftCoeff (DN q)*Real.sqrt (2*π)*(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*
      N^(-(1/2):ℝ)*(2/gapAngle (twistRate δ)) := by
  apply left_norm_integral (DN_nonneg q) hn δ
  intro y
  have hLb := LB_le_linear (N := q) y
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hld := norm_logDeriv_L_left hp hχ y
  have hcoef : 0 ≤ 2/Real.log 2+4.8 := by positivity
  have hld' : ‖logDeriv χ.LFunction (leftPoint y)‖ ≤ leftCoeff (DN q)*‖leftPoint y‖ := by
    apply hld.trans
    calc _ = (2/Real.log 2+4.8)*Real.log (BT q y/0.355) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hLb hcoef
         _ ≤ _ := left_linear (by linarith [DN_nonneg q]) y
  rw [hIntG,norm_mul,norm_mul,norm_cpow_x (show 0<N by linarith)]
  have hre : (leftPoint y).re= -(1/2:ℝ) := by norm_num [leftPoint]
  rw [hre]
  exact mul_le_mul_of_nonneg_right hld' (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (show 0≤N by linarith) _))

theorem cancelled_zeta_left_integral {N : ℝ} (hn : 1 ≤ N) (δ : ℝ) :
    ‖∫ y : ℝ, hZeta (cancelledWeight N δ) N (leftPoint y)‖ ≤
      leftCoeff 3*Real.sqrt (2*π)*(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*
      N^(-(1/2):ℝ)*(2/gapAngle (twistRate δ)) := by
  apply left_norm_integral (D := 3) (by norm_num) hn δ
  intro y
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  let s := leftPoint y
  have hsre : s.re = -1/2 := by simp [s,leftPoint]
  have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
  have hz : riemannZeta s ≠ 0 :=
    zeta_ne_zero_of_zetaF hs1 (zetaF_ne_zero_strip (by rw [hsre]; norm_num) (by rw [hsre]; norm_num))
  have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
    rw [logDeriv_zetaF_eq hs1 hz]; ring
  have hL := norm_logDeriv_leftD ldatum_zeta y
  have hLB := log_Bz_le y
  have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * |y|) := by
    refine hL.trans ?_
    have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
        c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
  have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hsre] at this
    norm_num at this ⊢; linarith
  have hc₁1 : 2 / 3 ≤ c₁ := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    rw [hc₁]; linarith
  have hld' : ‖logDeriv riemannZeta s‖ ≤ c₁ * (3 + 37 + 2.6 * |y|) := by
    rw [hld]; refine (norm_sub_le _ _).trans ?_; nlinarith
  change ‖hZeta _ N s‖ ≤ _
  rw [hZeta,norm_mul,norm_mul,norm_cpow_x (show 0<N by linarith),hsre]
  rw [show (-1/2:ℝ) = -(1/2) by ring]
  exact mul_le_mul_of_nonneg_right (hld'.trans (left_linear (by norm_num : (0:ℝ)≤3+37) y))
    (mul_nonneg (norm_nonneg (mellin (cancelledWeight N δ) s)) (Real.rpow_nonneg (show 0≤N by linarith) (-(1/2):ℝ)))

end GoldbachEnergy
end

-- ZeroWindow
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

theorem signed_exponent_window {z : ℂ} (hz : |z.arg| < π/2)
    {l t u : ℝ} (hlt : l ≤ t) (htu : t ≤ u) :
    -(π*|t|/2)+z.arg*t ≤ -((π/2-z.arg)*max l 0 + (π/2+z.arg)*max (-u) 0) := by
  have hpos : 0 ≤ π/2-z.arg := by linarith [le_abs_self z.arg]
  have hneg : 0 ≤ π/2+z.arg := by linarith [neg_abs_le z.arg]
  have ha := mul_le_mul_of_nonneg_left (max_le_max hlt (le_refl 0)) hpos
  have hb := mul_le_mul_of_nonneg_left (max_le_max (neg_le_neg htu) (le_refl 0)) hneg
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    rw [max_eq_left ht] at ha
    rw [max_eq_right (neg_nonpos.mpr ht)] at hb
    linarith
  · have ht' := (lt_of_not_ge ht).le
    rw [abs_of_nonpos ht']
    rw [max_eq_right ht'] at ha
    rw [max_eq_left (neg_nonneg.mpr ht')] at hb
    linarith

def JensenCount (q : ℕ) (Z : Finset ℂ) (ord : ℂ → ℕ) : Prop :=
  ∀ (S : Finset ℂ), S ⊆ Z → ∀ c : ℝ, ∀ {r : ℝ}, 0 < r → r < 10 →
    (∀ s ∈ S, ‖s-(2+c*I)‖ ≤ r) →
    ∑ s ∈ S, (ord s : ℝ) ≤ Real.log (BP q c/0.355)/Real.log (10/r)

theorem character_count {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) (T : ℝ) : JensenCount q (zerosRect χ T) (multRect χ T) :=
  fun S hS v _ hr hr10 hball => sum_multRect_le hp hχ S hS v hr hr10 hball

theorem critical_window_of_count {q : ℕ} [NeZero q] {Z : Finset ℂ} {ord : ℂ → ℕ}
    (cnt : JensenCount q Z ord) (S : Finset ℂ) (hS : S ⊆ Z)
    (v : ℝ) {w : ℝ} (hw : 0 ≤ w) (hw9 : w ≤ 9)
    (hline : ∀ s ∈ S, s.re = 1/2 ∧ |s.im-v| ≤ w) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2) :
    ∑ s ∈ S, (ord s : ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤
      (Real.log (BP q v/0.355)/Real.log (10/Real.sqrt (9/4+w^2)))*
      (Real.sqrt (2*π)/Real.sqrt ‖z‖ *
        Real.exp (-((π/2-z.arg)*max (v-w) 0+(π/2+z.arg)*max (-(v+w)) 0))) := by
  let r := Real.sqrt (9/4+w^2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr10 : r < 10 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [sq_nonneg (9-w),mul_self_le_mul_self hw hw9])
  have hball (s : ℂ) (hs : s ∈ S) : ‖s-(2+v*I)‖ ≤ r := by
    obtain ⟨hre,him⟩ := hline s hs
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hre, pow_two] at ⊢
    nlinarith [(sq_le_sq₀ (abs_nonneg (s.im-v)) hw).2 him, sq_abs (s.im-v)]
  have hcount := cnt S hS v hr hr10 hball
  let W := Real.sqrt (2*π)/Real.sqrt ‖z‖ *
    Real.exp (-((π/2-z.arg)*max (v-w) 0+(π/2+z.arg)*max (-(v+w)) 0))
  have hweight (s : ℂ) (hs : s ∈ S) : ‖Complex.Gamma s*z^(-s)‖ ≤ W := by
    obtain ⟨hre,him⟩ := hline s hs
    have hs' : critical s.im = s := by apply Complex.ext <;> simp [critical,hre]
    have hg := critical_gamma_signed s.im hz
    rw [hs'] at hg
    apply hg.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    exact signed_exponent_window ha (by linarith [(abs_le.mp him).1]) (by linarith [(abs_le.mp him).2])
  calc _ ≤ ∑ s ∈ S, (ord s : ℝ)*W := Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (hweight s hs) (by positivity)
       _ = (∑ s ∈ S, (ord s : ℝ))*W := (Finset.sum_mul ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by dsimp [W]; positivity)

theorem critical_window {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    (v : ℝ) {w : ℝ} (hw : 0 ≤ w) (hw9 : w ≤ 9)
    (hline : ∀ s ∈ S, s.re = 1/2 ∧ |s.im-v| ≤ w) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2) :
    ∑ s ∈ S, (multRect χ T s : ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤
      (Real.log (BP q v/0.355)/Real.log (10/Real.sqrt (9/4+w^2)))*
      (Real.sqrt (2*π)/Real.sqrt ‖z‖ *
        Real.exp (-((π/2-z.arg)*max (v-w) 0+(π/2+z.arg)*max (-(v+w)) 0))) :=
  critical_window_of_count (character_count hp hχ T) S hS v hw hw9 hline hz ha

end GoldbachEnergy
end

-- ZeroRay
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

private theorem fiber_geometric {ι : Type*} (S : Finset ι) (idx : ι → ℕ) (f : ι → ℝ)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ k, ∑ x ∈ S.filter (fun x => idx x=k), f x ≤ (a+b*k)*r^k) :
    ∑ x ∈ S, f x ≤ a/(1-r)+b*r/(1-r)^2 := by
  classical
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  have hs := ((hasSum_geometric_of_lt_one hr hr1).mul_left a).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left b)
  have hsum : HasSum (fun k : ℕ => (a+b*k)*r^k) (a/(1-r)+b*r/(1-r)^2) := by
    simpa only [add_mul,mul_assoc,div_eq_mul_inv] using hs
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem idx hi) f]
  exact (sum_le_sum fun k _ => h k).trans
    (hsum.summable.sum_le_tsum _ (fun k _ => by positivity) |>.trans_eq hsum.tsum_eq)

def rayBound (q : ℕ) (z : ℂ) (dir A W Y : ℝ) : ℝ :=
  let d := π/2-dir*z.arg
  let r := Real.exp (-(d*W))
  let K := Real.sqrt (2*π)/Real.sqrt ‖z‖ * Real.exp (-(d*A)) /
    Real.log (10/Real.sqrt (9/4+(W/2)^2))
  (K*Real.log (BP q Y/0.355))/(1-r) + (K*(11*W/Y))*r/(1-r)^2

theorem critical_ray_of_count {q : ℕ} [NeZero q] {Z : Finset ℂ} {ord : ℂ → ℕ}
    (cnt : JensenCount q Z ord) (S : Finset ℂ) (hS : S ⊆ Z)
    {z : ℂ} (hz : z ≠ 0) (hzarg : |z.arg| < π/2) {dir A W Y : ℝ}
    (hdir : dir=1 ∨ dir= -1) (hA : 0 ≤ A) (hW : 0 < W) (hW18 : W ≤ 18)
    (hY : A+W/2 ≤ Y) (hline : ∀ s ∈ S, s.re=1/2 ∧ A ≤ dir*s.im) :
    ∑ s ∈ S, (ord s : ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤ rayBound q z dir A W Y := by
  classical
  let d := π/2-dir*z.arg
  let r := Real.exp (-(d*W))
  let L := Real.log (10/Real.sqrt (9/4+(W/2)^2))
  let F := Real.sqrt (2*π)/Real.sqrt ‖z‖
  let K := F*Real.exp (-(d*A))/L
  have hd : 0 < d := by rcases hdir with h|h <;> simp [d,h] <;> linarith [abs_lt.mp hzarg]
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hd hW])
  have hYpos : 0 < Y := by linarith
  have hL : 0 < L := by
    apply log_ratio_pos (by positivity)
    apply (Real.sqrt_lt' (by norm_num)).mpr
    nlinarith [mul_self_le_mul_self hW.le hW18]
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hF (Real.exp_pos _).le) hL.le
  let idx := fun s : ℂ => ⌊(dir*s.im-A)/W⌋₊
  apply fiber_geometric S idx _ (mul_nonneg hK (log_BP_pos q Y).le)
    (mul_nonneg hK (by positivity : 0 ≤ 11*W/Y)) hr hr1
  intro k
  let V := A+(k:ℝ)*W
  let v := V+W/2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hloc (s : ℂ) (hs : s ∈ S.filter fun s => idx s=k) :
      s.re=1/2 ∧ |s.im-dir*v| ≤ W/2 := by
    obtain ⟨hs,hidx⟩ := mem_filter.mp hs
    obtain ⟨hre,ht⟩ := hline s hs
    change ⌊(dir*s.im-A)/W⌋₊=k at hidx
    have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hW.le)
    have h2 := Nat.lt_floor_add_one ((dir*s.im-A)/W)
    rw [hidx,le_div_iff₀ hW] at h1
    rw [hidx,div_lt_iff₀ hW] at h2
    refine ⟨hre,abs_le.mpr ?_⟩
    dsimp [v,V]; rcases hdir with e|e <;> subst dir <;> constructor <;> linarith
  have hwin := critical_window_of_count cnt _ ((filter_subset _ S).trans hS) (dir*v)
    (show 0≤W/2 by linarith) (show W/2≤9 by linarith) hloc hz hzarg
  have harg : (π/2-z.arg)*max (dir*v-W/2) 0+(π/2+z.arg)*max (-(dir*v+W/2)) 0 = d*V := by
    dsimp only [v,d]
    rcases hdir with e|e <;> subst dir <;> simp only [one_mul,neg_one_mul]
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
  have hbp : BP q (dir*v)=BP q v := by rcases hdir with h|h <;> simp [h,BP_neg]
  rw [harg,hbp] at hwin
  have hg := log_BP_growth q hYpos (mul_nonneg (Nat.cast_nonneg k) hW.le)
  have hm := log_BP_mono q (c := v) (c' := Y+(k:ℝ)*W) (by
    rw [abs_of_nonneg hv,abs_of_nonneg (by positivity)]
    dsimp [v,V]; linarith)
  have hlog : Real.log (BP q v/0.355) ≤ Real.log (BP q Y/0.355)+(11*W/Y)*k :=
    (hm.trans hg).trans_eq (by ring)
  have hpow : Real.exp (-(d*V)) = Real.exp (-(d*A))*r^k := by
    dsimp [V,r]; rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  apply hwin.trans
  change Real.log (BP q v/0.355)/L*(F*Real.exp (-(d*V))) ≤ _
  rw [hpow]
  calc _ = (K*Real.log (BP q v/0.355))*r^k := by dsimp [K]; ring
       _ ≤ (K*(Real.log (BP q Y/0.355)+(11*W/Y)*k))*r^k :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hK) (pow_nonneg hr _)
       _ = _ := by ring

theorem critical_ray {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    {z : ℂ} (hz : z ≠ 0) (hzarg : |z.arg| < π/2) {dir A W Y : ℝ}
    (hdir : dir=1 ∨ dir= -1) (hA : 0 ≤ A) (hW : 0 < W) (hW18 : W ≤ 18)
    (hY : A+W/2 ≤ Y) (hline : ∀ s ∈ S, s.re=1/2 ∧ A ≤ dir*s.im) :
    ∑ s ∈ S, (multRect χ T s : ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤ rayBound q z dir A W Y :=
  critical_ray_of_count (character_count hp hχ T) S hS hz hzarg hdir hA hW hW18 hY hline

end GoldbachEnergy
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch16x13 : RangeOK 343533420550 344573607942 :=
  checked dataBatch16x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch16x14 : RangeOK 344573607942 345613795334 :=
  checked dataBatch16x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch16x15 : RangeOK 345613795334 346653982726 :=
  checked dataBatch16x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch16x16 : RangeOK 346653982726 347694170118 :=
  checked dataBatch16x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch16x17 : RangeOK 347694170118 348734357510 :=
  checked dataBatch16x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch16x18 : RangeOK 348734357510 349677027334 :=
  checked dataBatch16x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw

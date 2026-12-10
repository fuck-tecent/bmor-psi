import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TailAndSection6
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner1

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/Section6InnerAndEstimates.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

set_option maxHeartbeats 1600000 in
/-- **Proposition 6.1 Outer-Factor Interpolation Difference (line 766):**
    Given `N ≥ 2`, `A₀ ≥ 1`, `‖α l‖ ≤ A₀`, `N⁻¹ ∑ α l = 1`, `v ≤ 1 / 4`, outer index `j` with
    `Re(α j) ≥ 1`, `β = (α j)⁻¹`, and inner sites `x` with `T = ∑ ‖(x i)⁻¹‖ ≤ (1 / (16 A₀²)) N`,
    `‖∫₀¹ B(t β) E(t β) dt - ∫₀¹ (1 - t β)^N E(t β) dt‖ ≤ C_interp * v / N²`. -/
theorem prop_6_1_outer_interpolation_diff {N k : ℕ} (hN : 2 ≤ N) {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (j : Fin N) (hj_re : (1 : ℝ) ≤ (α j).re)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0)
    (hTN : (∑ i : Fin k, ‖(x i)⁻¹‖) ≤ (1 / (16 * A₀ ^ 2)) * (N : ℝ)) :
    let β : ℂ := (α j)⁻¹
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    let cdec : ℝ := 1 / (16 * A₀ ^ 2)
    ‖(∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)) -
      (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β))‖ ≤
      ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2) := by
  intro β v cdec
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcdec_pos : 0 < cdec := by dsimp [cdec]; positivity
  set T : ℝ := ∑ i : Fin k, ‖(x i)⁻¹‖
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hαj_ge1 : 1 ≤ ‖α j‖ := hj_re.trans (Complex.re_le_norm _)
  have hαj_pos : 0 < ‖α j‖ := lt_of_lt_of_le one_pos hαj_ge1
  have hβ_le1 : ‖β‖ ≤ 1 := by dsimp [β]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hαj_ge1
  have hβ_pos : 0 < ‖β‖ := by dsimp [β]; rw [norm_inv]; exact inv_pos.mpr hαj_pos
  have hβ_re_quad : 4 * cdec ≤ 2 * β.re - ‖β‖ ^ 2 * (1 + v) := by
    have hbre : β.re = (α j).re / ‖α j‖ ^ 2 := by
      dsimp [β]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hbn : ‖β‖ ^ 2 = 1 / ‖α j‖ ^ 2 := by dsimp [β]; rw [norm_inv, inv_pow, one_div]
    rw [hbre, hbn]
    have hnum : (3 / 4 : ℝ) ≤ 2 * (α j).re - 1 - v := by linarith
    have hden : ‖α j‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hα_bdd j) 2
    have h1 : (2 * (α j).re - (1 + v)) / ‖α j‖ ^ 2 ≥ (3 / 4 : ℝ) / A₀ ^ 2 :=
      div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hαj_pos) hden
    have h2 : 4 * cdec = (1 / 4 : ℝ) / A₀ ^ 2 := by dsimp [cdec]; ring
    have h3 : 2 * ((α j).re / ‖α j‖ ^ 2) - 1 / ‖α j‖ ^ 2 * (1 + v) = (2 * (α j).re - (1 + v)) / ‖α j‖ ^ 2 := by ring
    have h4 : (1 / 4 : ℝ) / A₀ ^ 2 ≤ (3 / 4 : ℝ) / A₀ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg A₀)
    linarith
  -- Interpolate `Q a t := ∏ l, (1 - t β (1 + a (α l - 1)))` (`Q 1 t = outerProd α (t β)`, `Q 0 t = (1 - t β)^N`)!
  let w : ℝ → Fin N → ℂ := fun a l => β * (1 + (a : ℂ) * (α l - 1))
  let Q : ℝ → ℝ → ℂ := fun a t => ∏ l : Fin N, (1 - (t : ℂ) * w a l)
  have hQ1 : ∀ t : ℝ, Q 1 t = outerProd α ((t : ℂ) * β) := fun t => by
    dsimp [Q, w]; unfold outerProd
    refine Finset.prod_congr rfl (fun l _ => by push_cast; ring)
  have hQ0 : ∀ t : ℝ, Q 0 t = (1 - (t : ℂ) * β) ^ N := fun t => by
    dsimp [Q, w]; simp
  -- Mean zero of `α l - 1` and norm-square sum:
  have hsum_diff : ∑ l : Fin N, (α l - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h1 := congrArg (fun u : ℂ => (N : ℂ) * u) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1
    rw [h1, sub_self]
  have hv_sum : ∑ l : Fin N, ‖α l - 1‖ ^ 2 = (N : ℝ) * v := by dsimp [v]; field_simp [hN_pos.ne']
  have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsum_all_le : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ l : Fin N, (-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) ≤ -(2 * cdec) * (N : ℝ) * t := by
    intro a ha t ht
    have hsum_w : ∑ l : Fin N, w a l = (N : ℂ) * β := by
      dsimp [w]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_diff, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    have hsum_re : ∑ l : Fin N, (w a l).re = (N : ℝ) * β.re := by
      have h1 := congrArg Complex.re hsum_w; simpa [Complex.re_sum] using h1
    have hsum_wsq : ∑ l : Fin N, ‖w a l‖ ^ 2 = (N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v) := by
      have h1 : ∀ l : Fin N, ‖w a l‖ ^ 2 = ‖β‖ ^ 2 * (1 + 2 * a * (α l - 1).re + a ^ 2 * ‖α l - 1‖ ^ 2) := fun l => by
        dsimp [w]; rw [norm_mul, mul_pow]; congr 1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hv_sum]
      have hre0 : ∑ l : Fin N, (α l - 1).re = 0 := by
        have := congrArg Complex.re hsum_diff; simpa [Complex.re_sum] using this
      rw [hre0]; ring
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum_re, hsum_wsq, neg_mul]
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    have ht2 : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
    have hstep1 : 1 + a ^ 2 * v ≤ 1 + v := by
      have : a ^ 2 * v ≤ 1 * v := mul_le_mul_of_nonneg_right ha2 hv_nn
      linarith
    have hstep2 : t ^ 2 * ((N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v)) / 2 ≤
        t * ((N : ℝ) * ‖β‖ ^ 2 * (1 + v)) / 2 := by
      have h1 : (N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v) ≤ (N : ℝ) * ‖β‖ ^ 2 * (1 + v) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have h2 : t ^ 2 * ((N : ℝ) * ‖β‖ ^ 2 * (1 + a ^ 2 * v)) ≤ t * ((N : ℝ) * ‖β‖ ^ 2 * (1 + v)) :=
        mul_le_mul ht2 h1 (by positivity) ht.1
      exact div_le_div_of_nonneg_right h2 (by norm_num)
    have hquad_nt := mul_le_mul_of_nonneg_left hβ_re_quad (div_nonneg (mul_nonneg hN_pos.le ht.1) (show (0 : ℝ) ≤ 2 by norm_num))
    have hq_lhs : (N : ℝ) * t / 2 * (4 * cdec) = (2 * cdec) * (N : ℝ) * t := by ring
    have hq_rhs : (N : ℝ) * t / 2 * (2 * β.re - ‖β‖ ^ 2 * (1 + v)) =
        t * ((N : ℝ) * β.re) - t * ((N : ℝ) * ‖β‖ ^ 2 * (1 + v)) / 2 := by ring
    rw [hq_lhs, hq_rhs] at hquad_nt
    linarith
  -- Exponential decay `‖Q a t‖ ≤ exp(-2 cdec N t)` for `a, t ∈ [0, 1]`!
  have hQ_decay : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Q a t‖ ≤ Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro a ha t ht
    by_cases hQ0z : Q a t = 0
    · rw [hQ0z, norm_zero]; exact (Real.exp_pos _).le
    · have hfac_ne : ∀ l : Fin N, 1 - (t : ℂ) * w a l ≠ 0 := fun l h0 =>
        hQ0z (Finset.prod_eq_zero (Finset.mem_univ l) h0)
      rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hQ0z)]
      dsimp [Q]; rw [norm_prod, Real.log_prod (fun l _ => norm_ne_zero_iff.mpr (hfac_ne l))]
      have hterm : ∀ l : Fin N, Real.log ‖1 - (t : ℂ) * w a l‖ ≤ -t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2 :=
        fun l => prop_5_1_log_factor_and_exact_J.1 t (w a l) (hfac_ne l)
      exact (Finset.sum_le_sum (fun l _ => hterm l)).trans (hsum_all_le a ha t ht)
  -- Single-factor omitted product bound: `‖∏_{k ≠ l} (1 - t w a k)‖ ≤ exp(A₀) * exp(-2 cdec N t)`!
  have hQ_erase : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l : Fin N,
      ‖∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ ≤ Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro a ha t ht l
    by_cases hPz : ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) = 0
    · rw [hPz, norm_zero]; positivity
    · have hfac_ne : ∀ m ∈ Finset.univ.erase l, 1 - (t : ℂ) * w a m ≠ 0 := fun m hm h0 =>
        hPz (Finset.prod_eq_zero hm h0)
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hPz)]
      rw [norm_prod, Real.log_prod (fun m hm => norm_ne_zero_iff.mpr (hfac_ne m hm))]
      have hterm : ∀ m ∈ Finset.univ.erase l,
          Real.log ‖1 - (t : ℂ) * w a m‖ ≤ -t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2 :=
        fun m hm => prop_5_1_log_factor_and_exact_J.1 t (w a m) (hfac_ne m hm)
      have hwal_le : ‖w a l‖ ≤ A₀ := by
        dsimp [w]
        have hrew : (1 : ℂ) + (a : ℂ) * (α l - 1) = ((1 - a : ℝ) : ℂ) + (a : ℂ) * α l := by push_cast; ring
        rw [hrew, norm_mul]
        have htri : ‖((1 - a : ℝ) : ℂ) + (a : ℂ) * α l‖ ≤ (1 - a) + a * A₀ := by
          calc _ ≤ ‖((1 - a : ℝ) : ℂ)‖ + ‖(a : ℂ) * α l‖ := norm_add_le _ _
            _ = (1 - a) + a * ‖α l‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha.2), norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
            _ ≤ (1 - a) + a * A₀ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hα_bdd l) ha.1)
        have hleA : (1 - a) + a * A₀ ≤ A₀ := by nlinarith [ha.1, ha.2]
        exact (mul_le_of_le_one_left (norm_nonneg _) hβ_le1).trans (htri.trans hleA)
      have hsum_all := hsum_all_le a ha t ht
      have herase_eq : ∑ m ∈ Finset.univ.erase l, (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2) =
          (∑ m : Fin N, (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2)) - (-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) :=
        Finset.sum_erase_eq_sub (Finset.mem_univ l)
      have hl_term : -(-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) ≤ A₀ := by
        have h1 : t * (w a l).re ≤ A₀ := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht.1).trans
          ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hwal_le)
        nlinarith [sq_nonneg t, sq_nonneg ‖w a l‖]
      calc ∑ m ∈ Finset.univ.erase l, Real.log ‖1 - (t : ℂ) * w a m‖
          ≤ ∑ m ∈ Finset.univ.erase l, (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2) := Finset.sum_le_sum hterm
        _ ≤ A₀ + -(2 * cdec) * (N : ℝ) * t := by rw [herase_eq]; linarith
  -- Similarly for 2 erased indices `l ≠ m`: `≤ exp(2 A₀) * exp(-2 cdec N t)`!
  have hQ_erase2 : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l m : Fin N, l ≠ m →
      ‖∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r)‖ ≤
        Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro a ha t ht l m hlm
    by_cases hPz : ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r) = 0
    · rw [hPz, norm_zero]; positivity
    · have hfac_ne : ∀ r ∈ (Finset.univ.erase l).erase m, 1 - (t : ℂ) * w a r ≠ 0 := fun r hr h0 =>
        hPz (Finset.prod_eq_zero hr h0)
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hPz),
        norm_prod, Real.log_prod (fun r hr => norm_ne_zero_iff.mpr (hfac_ne r hr))]
      have hterm : ∀ r ∈ (Finset.univ.erase l).erase m,
          Real.log ‖1 - (t : ℂ) * w a r‖ ≤ -t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2 :=
        fun r hr => prop_5_1_log_factor_and_exact_J.1 t (w a r) (hfac_ne r hr)
      have hwal : ∀ i : Fin N, ‖w a i‖ ≤ A₀ := fun i => by
        dsimp [w]
        have hrew : (1 : ℂ) + (a : ℂ) * (α i - 1) = ((1 - a : ℝ) : ℂ) + (a : ℂ) * α i := by push_cast; ring
        rw [hrew, norm_mul]
        have htri : ‖((1 - a : ℝ) : ℂ) + (a : ℂ) * α i‖ ≤ (1 - a) + a * A₀ := by
          calc _ ≤ ‖((1 - a : ℝ) : ℂ)‖ + ‖(a : ℂ) * α i‖ := norm_add_le _ _
            _ = (1 - a) + a * ‖α i‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha.2), norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1]
            _ ≤ (1 - a) + a * A₀ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hα_bdd i) ha.1)
        exact (mul_le_of_le_one_left (norm_nonneg _) hβ_le1).trans (htri.trans (by nlinarith [ha.1, ha.2]))
      have hsum_all := hsum_all_le a ha t ht
      have hm_mem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_univ m⟩
      have herase2 : ∑ r ∈ (Finset.univ.erase l).erase m, (-t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2) =
          (∑ r : Fin N, (-t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2)) -
          (-t * (w a l).re + t ^ 2 * ‖w a l‖ ^ 2 / 2) - (-t * (w a m).re + t ^ 2 * ‖w a m‖ ^ 2 / 2) := by
        rw [Finset.sum_erase_eq_sub hm_mem, Finset.sum_erase_eq_sub (Finset.mem_univ l)]
      have hi_le : ∀ i : Fin N, -(-t * (w a i).re + t ^ 2 * ‖w a i‖ ^ 2 / 2) ≤ A₀ := fun i => by
        have h1 : t * (w a i).re ≤ A₀ := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ht.1).trans
          ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hwal i))
        nlinarith [sq_nonneg t, sq_nonneg ‖w a i‖]
      calc ∑ r ∈ (Finset.univ.erase l).erase m, Real.log ‖1 - (t : ℂ) * w a r‖
          ≤ ∑ r ∈ (Finset.univ.erase l).erase m, (-t * (w a r).re + t ^ 2 * ‖w a r‖ ^ 2 / 2) := Finset.sum_le_sum hterm
        _ ≤ 2 * A₀ + -(2 * cdec) * (N : ℝ) * t := by rw [herase2]; linarith [hi_le l, hi_le m]
  -- Derivative `∂_a Q a t = -t ∑_l β (α l - 1) ∏_{m ≠ l} (1 - t w a m)`:
  have hQ_deriv : ∀ t : ℝ, ∀ a : ℝ,
      HasDerivAt (fun s : ℝ => Q s t)
        (-(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)) a := by
    intro t a
    have hfac : ∀ l ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun s : ℝ => 1 - (t : ℂ) * w s l) (-(t : ℂ) * (β * (α l - 1))) a := fun l _ => by
      have hs : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * (α l - 1)) (α l - 1) a := by
        simpa [one_mul] using ((hasDerivAt_id a).ofReal_comp.mul_const (α l - 1)).const_add 1
      exact (((hs.const_mul β).const_mul (t : ℂ)).const_sub 1).congr_deriv (by ring)
    have hp := hasDerivAt_finset_prod_complex' Finset.univ
      (fun l s => 1 - (t : ℂ) * w s l) (fun l _ => -(t : ℂ) * (β * (α l - 1))) a hfac
    refine hp.congr_deriv ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hQ_diff_small : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      ‖Q 1 t - Q 0 t‖ ≤ (2 / 3 : ℝ) * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1mtβ : (3 / 4 : ℝ) ≤ ‖1 - (t : ℂ) * β‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
      nlinarith [ht.2, hβ_le1]
    have h1mtβ_ne : 1 - (t : ℂ) * β ≠ 0 := norm_pos_iff.mp (by linarith)
    have hftc : Q 1 t - Q 0 t =
        ∫ a in (0 : ℝ)..1, -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hQ_deriv t a)
        ((by dsimp [w]; fun_prop : Continuous _).intervalIntegrable 0 1)).symm
    rw [hftc]
    have hpt_a : ∀ a ∈ Set.Icc (0 : ℝ) 1,
        ‖-(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ ≤
          (4 / 3 : ℝ) * a * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
      intro a ha
      have ha0 : 0 ≤ a := ha.1
      -- Subtract `0 = (Q a t / (1 - t β)) * (∑ l, β (α l - 1))`:
      have hsub_id : ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) =
          ((a : ℂ) * (t : ℂ) / (1 - (t : ℂ) * β)) *
            ∑ l : Fin N, (β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) := by
        have hzero : (Q a t / (1 - (t : ℂ) * β)) * ∑ l : Fin N, (β * (α l - 1)) = 0 := by
          rw [← Finset.mul_sum, hsum_diff, mul_zero, mul_zero]
        have hterm_eq : ∀ l : Fin N,
            (β * (α l - 1)) * (∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)) -
              (Q a t / (1 - (t : ℂ) * β)) * (β * (α l - 1)) =
            ((a : ℂ) * (t : ℂ) / (1 - (t : ℂ) * β)) *
              ((β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)) := fun l => by
          have hQ_fac : Q a t = (1 - (t : ℂ) * w a l) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m) :=
            (Finset.mul_prod_erase Finset.univ (fun m => 1 - (t : ℂ) * w a m) (Finset.mem_univ l)).symm
          rw [hQ_fac]
          set P := ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)
          have hw_eq : 1 - (t : ℂ) * w a l = (1 - (t : ℂ) * β) - (a : ℂ) * (t : ℂ) * (β * (α l - 1)) := by
            dsimp [w]; ring
          rw [hw_eq, sub_mul, sub_div, mul_div_cancel_left₀ P h1mtβ_ne]; ring
        have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => hterm_eq l)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, sub_zero, ← Finset.mul_sum] at hsum_eq
        exact hsum_eq
      rw [hsub_id, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1, norm_mul, norm_div,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.1, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hsum_le : ‖∑ l : Fin N, (β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ ≤
          (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
        calc _ ≤ ∑ l : Fin N, ‖(β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l : Fin N, ‖α l - 1‖ ^ 2 * (Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by
              refine Finset.sum_le_sum (fun l _ => ?_)
              rw [norm_mul, norm_pow, norm_mul, mul_pow]
              have hβ2 : ‖β‖ ^ 2 ≤ 1 := by nlinarith [hβ_le1, norm_nonneg β]
              have h1 : ‖β‖ ^ 2 * ‖α l - 1‖ ^ 2 ≤ ‖α l - 1‖ ^ 2 := by nlinarith [sq_nonneg ‖α l - 1‖]
              exact mul_le_mul h1 (hQ_erase a ha t ⟨ht.1, ht.2.trans (by norm_num)⟩ l) (norm_nonneg _) (sq_nonneg _)
          _ = (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
              rw [← Finset.sum_mul, hv_sum]; ring
      have hdiv_le : a * t / ‖1 - (t : ℂ) * β‖ ≤ (4 / 3 : ℝ) * a * t := by
        have h1 := div_le_div₀ (by positivity) (le_refl (a * t)) (by norm_num : (0 : ℝ) < 3 / 4) h1mtβ
        have hrew : a * t / (3 / 4 : ℝ) = (4 / 3 : ℝ) * a * t := by ring
        linarith
      calc t * (a * t / ‖1 - (t : ℂ) * β‖ * ‖∑ l : Fin N, (β * (α l - 1)) ^ 2 * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)‖)
          ≤ t * (((4 / 3 : ℝ) * a * t) * ((N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hdiv_le hsum_le (norm_nonneg _) (by positivity)) ht0
        _ = (4 / 3 : ℝ) * a * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by ring
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun a => -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m))
    have hi_rhs : IntervalIntegrable
        (fun a : ℝ => ((4 / 3 : ℝ) * a) * (t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)))
        volume 0 1 :=
      ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
    have hi_lhs : IntervalIntegrable
        (fun a : ℝ => -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m))
        volume 0 1 :=
      (by dsimp [w]; fun_prop : Continuous _).intervalIntegrable 0 1
    have h2 := intervalIntegral.integral_mono_on zero_le_one hi_lhs.norm hi_rhs
      (fun a ha => by
        have hle := hpt_a a ha
        have hrew : (4 / 3 : ℝ) * a * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) =
            ((4 / 3 : ℝ) * a) * (t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by ring
        rwa [hrew] at hle)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at h2
    have hint_a : (∫ a in (0 : ℝ)..1, a) = 1 / 2 := by
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u => u)
        (fun u _ => by have h := (hasDerivAt_pow 2 u).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 1)
      rw [hftc2]; ring
    rw [hint_a] at h2
    have hcalc : (4 / 3 : ℝ) * (1 / 2 : ℝ) * (t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) =
        (2 / 3 : ℝ) * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by ring
    exact h1.trans (h2.trans_eq hcalc)
  -- Second-derivative Taylor bound on `t ∈ [1/4, 1]`:
  have hQ_diff_large : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1,
      ‖Q 1 t - Q 0 t‖ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
    intro t ht
    let dQ : ℝ → ℂ := fun a => -(t : ℂ) * ∑ l : Fin N, (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w a m)
    let ddQ : ℝ → ℂ := fun a =>
      (t : ℂ) ^ 2 * ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
        (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r)
    have hdQ0 : dQ 0 = 0 := by
      dsimp [dQ, w]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_diff, mul_zero, zero_mul, mul_zero]
    have hddQ_deriv : ∀ a : ℝ, HasDerivAt dQ (ddQ a) a := by
      intro a
      have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun s : ℝ => (β * (α l - 1)) * ∏ m ∈ Finset.univ.erase l, (1 - (t : ℂ) * w s m))
            (-(t : ℂ) * ∑ m ∈ Finset.univ.erase l,
              (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w a r)) a := by
        intro l _
        have hfac : ∀ m ∈ Finset.univ.erase l,
            HasDerivAt (fun s : ℝ => 1 - (t : ℂ) * w s m) (-(t : ℂ) * (β * (α m - 1))) a := fun m _ => by
          have hs : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * (α m - 1)) (α m - 1) a := by
            simpa [one_mul] using ((hasDerivAt_id a).ofReal_comp.mul_const (α m - 1)).const_add 1
          exact (((hs.const_mul β).const_mul (t : ℂ)).const_sub 1).congr_deriv (by ring)
        have hp := (hasDerivAt_finset_prod_complex' (Finset.univ.erase l)
          (fun m s => 1 - (t : ℂ) * w s m) (fun m _ => -(t : ℂ) * (β * (α m - 1))) a hfac).const_mul (β * (α l - 1))
        refine hp.congr_deriv ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _ => by ring)
      have hsum_d := (HasDerivAt.fun_sum hterm).const_mul (-(t : ℂ))
      refine hsum_d.congr_deriv ?_
      dsimp [ddQ]; rw [← Finset.mul_sum]; ring
    -- `Q 1 t - Q 0 t = ∫₀¹ dQ a da` and `dQ a = dQ a - dQ 0 = ∫₀^a ddQ s ds`, so `‖dQ a‖ ≤ sup ‖ddQ‖`!
    have hddQ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖ddQ s‖ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
      intro s hs
      dsimp [ddQ]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hcs : (∑ l : Fin N, ‖α l - 1‖) ^ 2 ≤ (N : ℝ) ^ 2 * v := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun l => ‖α l - 1‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hv_sum] at h1
        linarith
      have hsum_le : ‖∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
          (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w s r)‖ ≤
          (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
        calc _ ≤ ∑ l : Fin N, ‖∑ m ∈ Finset.univ.erase l,
              (β * (α l - 1)) * (β * (α m - 1)) * ∏ r ∈ (Finset.univ.erase l).erase m, (1 - (t : ℂ) * w s r)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ l : Fin N, ∑ m ∈ Finset.univ.erase l,
              ‖α l - 1‖ * ‖α m - 1‖ * (Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by
              refine Finset.sum_le_sum (fun l _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_)))
              rw [norm_mul, norm_mul, norm_mul, norm_mul]
              have hne : l ≠ m := (Finset.mem_erase.mp hm).1.symm
              have h1 : ‖β‖ * ‖α l - 1‖ ≤ ‖α l - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hβ_le1
              have h2 : ‖β‖ * ‖α m - 1‖ ≤ ‖α m - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hβ_le1
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _))
                (hQ_erase2 s hs t ⟨by linarith [ht.1], ht.2⟩ l m hne) (norm_nonneg _) (by positivity)
          _ ≤ ∑ l : Fin N, ∑ m : Fin N,
              ‖α l - 1‖ * ‖α m - 1‖ * (Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) :=
              Finset.sum_le_sum (fun l _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Finset.univ)
                (fun _ _ _ => by positivity))
          _ = (∑ l : Fin N, ‖α l - 1‖) ^ 2 * (Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
          _ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
              have hmul := mul_le_mul_of_nonneg_right hcs
                (mul_nonneg (Real.exp_pos (2 * A₀)).le (Real.exp_pos (-(2 * cdec) * (N : ℝ) * t)).le)
              exact hmul.trans_eq (by ring)
      exact (mul_le_of_le_one_left (norm_nonneg _) ht2).trans hsum_le
    have hdQ_bound : ∀ a ∈ Set.Icc (0 : ℝ) 1,
        ‖dQ a‖ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t) := by
      intro a ha
      have hftc1 : dQ a = ∫ s in (0 : ℝ)..a, ddQ s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hddQ_deriv s)
          ((by dsimp [ddQ, w]; fun_prop : Continuous _).intervalIntegrable 0 a)
        rw [hdQ0, sub_zero] at h; exact h.symm
      rw [hftc1]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a) (f := ddQ)
        (C := (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t))
        (fun s hs => by
          rw [Set.uIoc_of_le ha.1] at hs
          exact hddQ_bound s ⟨hs.1.le, hs.2.trans ha.2⟩)
      have habs : |a - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ha.1]; exact ha.2
      exact hb.trans (mul_le_of_le_one_right (by positivity) habs)
    have hftc2 : Q 1 t - Q 0 t = ∫ a in (0 : ℝ)..1, dQ a :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hQ_deriv t a)
        ((by dsimp [dQ, w]; fun_prop : Continuous _).intervalIntegrable 0 1)).symm
    rw [hftc2]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := dQ)
      (C := (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t))
      (fun a ha => by rw [Set.uIoc_of_le zero_le_one] at ha; exact hdQ_bound a ⟨ha.1.le, ha.2⟩)
    simpa using hb
  -- Now integrate `(Q 1 t - Q 0 t) * E(t β)` over `[0, 1/4]` and `[1/4, 1]` using `‖E(t β)‖ ≤ exp(cdec N t)`!
  have hE_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖innerProd x ((t : ℂ) * β)‖ ≤ Real.exp (cdec * (N : ℝ) * t) := by
    intro t ht
    have h1 := (innerProd_norm_bounds (by omega : 1 ≤ N) x hx_ne ((t : ℂ) * β)).2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
    have h2 : T * (t * ‖β‖) ≤ cdec * (N : ℝ) * t := by
      have hm : T * (t * ‖β‖) ≤ T * t := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.1 hβ_le1) hT_nn
      dsimp [cdec, T] at hTN ⊢
      nlinarith [ht.1]
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hc1 : Continuous (fun t : ℝ => outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)) := by
    unfold outerProd innerProd; fun_prop
  have hc2 : Continuous (fun t : ℝ => (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β)) := by
    unfold innerProd; fun_prop
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
  have hcongr : (∫ t in (0 : ℝ)..1, (outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β) -
      (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β))) =
      (∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) +
      (∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) := by
    have heq_f : ∀ t : ℝ, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β) -
        (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β) = (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β) := fun t => by
      rw [hQ1 t, hQ0 t]; ring
    simp_rw [heq_f]
    have hcont_f : Continuous (fun t : ℝ => (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) :=
      (hc1.sub hc2).congr (fun t => by dsimp only [Pi.sub_apply]; exact heq_f t)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable 0 (1 / 4)) (hcont_f.intervalIntegrable (1 / 4) 1)).symm
  rw [hcongr]
  -- Part 1 (`[0, 1/4]`): `∫₀^{1/4} t² e^{-cdec N t} dt ≤ 2 / (cdec N)³` (via `t² e^{-c t} ≤ (2/c) t e^{-(c/2) t}` → `8 / c³`! Wait: `2/3 * 8 = 16/3`!!):
  have hpart1 : ‖∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
      ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3) * (v / (N : ℝ) ^ 2) := by
    have hcont_f : Continuous (fun t : ℝ => (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)) :=
      (hc1.sub hc2).congr (fun t => by dsimp only [Pi.sub_apply]; rw [hQ1 t, hQ0 t]; ring)
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (f := fun t => (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β))
    set c : ℝ := cdec * (N : ℝ)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
        ‖(Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
          ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (t * Real.exp (-(c / 2) * t)) := by
      intro t ht
      rw [norm_mul]
      have hq := hQ_diff_small t ht
      have he := hE_le t ⟨ht.1, ht.2.trans (by norm_num)⟩
      have hexp : Real.exp (-(2 * cdec) * (N : ℝ) * t) * Real.exp (cdec * (N : ℝ) * t) = Real.exp (-c * t) := by
        rw [← Real.exp_add]; congr 1; dsimp [c]; ring
      have hte : (c / 2) * t * Real.exp (-(c / 2) * t) ≤ 1 := by
        have hle : 1 + (c / 2) * t ≤ Real.exp ((c / 2) * t) := by linarith [Real.add_one_le_exp ((c / 2) * t)]
        rw [show -(c / 2) * t = -((c / 2) * t) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      have ht2_le : t ^ 2 * Real.exp (-c * t) ≤ (2 / c) * (t * Real.exp (-(c / 2) * t)) := by
        have hsp : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsp]
        have ht1 : t * Real.exp (-(c / 2) * t) ≤ 2 / c := by
          rw [le_div_iff₀ hc_pos]
          have hrew : t * Real.exp (-(c / 2) * t) * c = 2 * ((c / 2) * t * Real.exp (-(c / 2) * t)) := by ring
          linarith
        have hm := mul_le_mul_of_nonneg_right ht1 (mul_nonneg ht.1 (Real.exp_pos (-(c / 2) * t)).le)
        exact (by ring : t ^ 2 * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t)) =
          t * Real.exp (-(c / 2) * t) * (t * Real.exp (-(c / 2) * t))).trans_le hm
      calc ‖Q 1 t - Q 0 t‖ * ‖innerProd x ((t : ℂ) * β)‖
          ≤ ((2 / 3 : ℝ) * t ^ 2 * (N : ℝ) * v * Real.exp A₀ * Real.exp (-(2 * cdec) * (N : ℝ) * t)) *
              Real.exp (cdec * (N : ℝ) * t) := mul_le_mul hq he (norm_nonneg _) (by positivity)
        _ = ((2 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀) * (t ^ 2 * Real.exp (-c * t)) := by rw [← hexp]; ring
        _ ≤ ((2 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀) * ((2 / c) * (t * Real.exp (-(c / 2) * t))) :=
            mul_le_mul_of_nonneg_left ht2_le (by positivity)
        _ = ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (t * Real.exp (-(c / 2) * t)) := by ring
    have hi_rhs : IntervalIntegrable
        (fun t : ℝ => ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (t * Real.exp (-(c / 2) * t)))
        volume 0 (1 / 4) :=
      (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 (1 / 4)
    have h2 := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (hcont_f.intervalIntegrable 0 (1 / 4)).norm hi_rhs hpt
    rw [intervalIntegral.integral_const_mul] at h2
    have hgam := integral_mul_exp_neg_le (c := c / 2) (A := 1 / 4) (half_pos hc_pos) (by norm_num)
    have hcalc : ((4 / 3 : ℝ) * (N : ℝ) * v * Real.exp A₀ / c) * (1 / (c / 2) ^ 2) =
        ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3) * (v / (N : ℝ) ^ 2) := by
      dsimp [c]; field_simp [hcdec_pos.ne', hN_pos.ne']; ring
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq hcalc))
  -- Part 2 (`[1/4, 1]`): `e^{-cdec N / 4} ≤ 24 / (cdec N / 4)^4` via Taylor term `u⁴ / 24 ≤ exp u`!
  have hpart2 : ‖∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
      (Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2) := by
    have hpt : ∀ t ∈ Set.uIoc (1 / 4 : ℝ) 1,
        ‖(Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β)‖ ≤
          (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(cdec * (N : ℝ) / 4)) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
      rw [norm_mul]
      have hq := hQ_diff_large t ⟨ht.1.le, ht.2⟩
      have he := hE_le t ⟨by linarith [ht.1], ht.2⟩
      have hexp : Real.exp (-(2 * cdec) * (N : ℝ) * t) * Real.exp (cdec * (N : ℝ) * t) ≤
          Real.exp (-(cdec * (N : ℝ) / 4)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1, mul_pos hcdec_pos hN_pos])
      calc ‖Q 1 t - Q 0 t‖ * ‖innerProd x ((t : ℂ) * β)‖
          ≤ ((N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(2 * cdec) * (N : ℝ) * t)) *
              Real.exp (cdec * (N : ℝ) * t) := mul_le_mul hq he (norm_nonneg _) (by positivity)
        _ = (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * (Real.exp (-(2 * cdec) * (N : ℝ) * t) * Real.exp (cdec * (N : ℝ) * t)) := by ring
        _ ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * Real.exp (-(cdec * (N : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs : |1 - (1 / 4 : ℝ)| ≤ 1 := by norm_num
    have hstep1 := hb.trans (mul_le_of_le_one_right (by positivity) habs)
    -- `exp(-u) ≤ 24 / u^4` for `u > 0`:
    set u : ℝ := cdec * (N : ℝ) / 4
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hexp4 : Real.exp (-u) ≤ 24 / u ^ 4 := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
      have hterm : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ ∑ m ∈ Finset.range 5, u ^ m / (m.factorial : ℝ) :=
        Finset.single_le_sum (f := fun m : ℕ => u ^ m / (m.factorial : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_range.mpr (by norm_num))
      have hle : u ^ 4 / 24 ≤ Real.exp u := by
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        rw [← hfac]; exact hterm.trans hsum
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp4 (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) by positivity)
    have hcalc : (N : ℝ) ^ 2 * v * Real.exp (2 * A₀) * (24 / u ^ 4) =
        (Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2) := by
      dsimp [u]; field_simp [hcdec_pos.ne', hN_pos.ne']; ring
    exact hstep1.trans (hmul.trans_eq hcalc)
  have htri := norm_add_le
    (∫ t in (0 : ℝ)..(1 / 4), (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β))
    (∫ t in (1 / 4 : ℝ)..1, (Q 1 t - Q 0 t) * innerProd x ((t : ℂ) * β))
  linarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 6.1 Beta-Series Secant Lower Bound (lines 766–769):**
    Combining `prop_6_1_outer_interpolation_diff`, Cauchy completion of `β → 1`, and
    `prop_6_1_beta_series_identity_and_bound` (`Section5And6Deep.lean`) yields the exact secant
    lower bound `hI_lower` required by `prop_6_1_full_contradiction_assembly`. -/
theorem prop_6_1_beta_series_secant_lower {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hv_le : ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2 ≤ 1 / 4)
    (j : Fin N) (hj_re : (1 : ℝ) ≤ (α j).re)
    (x : Fin k → ℂ) (hx_ne : ∀ i, x i ≠ 0) (hx_le1 : ∀ i, ‖x i‖ ≤ 1)
    (hTN : (∑ i : Fin k, ‖(x i)⁻¹‖) ≤ (1 / (16 * A₀ ^ 2)) * (N : ℝ)) :
    let β : ℂ := (α j)⁻¹
    let v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖α l - 1‖ ^ 2
    let T : ℝ := ∑ i : Fin k, ‖(x i)⁻¹‖
    let cdec : ℝ := 1 / (16 * A₀ ^ 2)
    let C_v : ℝ := 3 * ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4))
    let I : ℂ := ∫ t in (0 : ℝ)..1, outerProd α ((t : ℂ) * β) * innerProd x ((t : ℂ) * β)
    ‖α j‖ * (1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2) -
      C_v * v / (N : ℝ) - 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) ≤
      ((N + k + 1 : ℕ) : ℝ) * ‖I‖ := by
  intro β v T cdec C_v I
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkN_r : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
  have hd_le : ((N + k + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith
  have hαj_ge1 : 1 ≤ ‖α j‖ := hj_re.trans (Complex.re_le_norm _)
  have hαj_pos : 0 < ‖α j‖ := lt_of_lt_of_le one_pos hαj_ge1
  have hαj_ne : α j ≠ 0 := norm_pos_iff.mp hαj_pos
  have hβ_ne : β ≠ 0 := inv_ne_zero hαj_ne
  have hβ_le1 : ‖β‖ ≤ 1 := by dsimp [β]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hαj_ge1
  -- Since `‖x i‖ ≤ 1`, `‖(x i)⁻¹‖ ≥ 1`, so `1 ≤ k ≤ T` and `T ≤ T²`, `k ≤ T²`, `k * T ≤ T²`!
  have hT_ge_k : (k : ℝ) ≤ T := by
    dsimp [T]
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, ‖(x i)⁻¹‖ := Finset.sum_le_sum (fun i _ => by
          rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.mpr (hx_ne i)) |>.mpr (hx_le1 i))
  have hT_ge1 : 1 ≤ T := le_trans (by exact_mod_cast hk) hT_ge_k
  have hT_le_sq : T ≤ T ^ 2 := by nlinarith
  have hk_le_sq : (k : ℝ) ≤ T ^ 2 := hT_ge_k.trans hT_le_sq
  have hkT_le_sq : (k : ℝ) * T ≤ T ^ 2 := by nlinarith
  have hTN_half : T / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]
    have h1 : 1 / (16 * A₀ ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  -- Step 1: Interpolation difference `d ‖I - J‖ ≤ C_v v / N`:
  let J : ℂ := ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β)
  have hIJ := prop_6_1_outer_interpolation_diff hN hA₀ α hmean hα_bdd hv_le j hj_re x hx_ne hTN
  have hdIJ : ((N + k + 1 : ℕ) : ℝ) * ‖I - J‖ ≤ C_v * v / (N : ℝ) := by
    have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    calc ((N + k + 1 : ℕ) : ℝ) * ‖I - J‖
        ≤ (3 * (N : ℝ)) * (((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4)) * (v / (N : ℝ) ^ 2)) :=
          mul_le_mul hd_le hIJ (norm_nonneg _) (by positivity)
      _ = C_v * v / (N : ℝ) := by dsimp [C_v]; field_simp [hN_pos.ne']
  -- Step 2: Polynomial Cauchy contour `β * J = ∫₀¹ (1 - z)^N E(z) dz - ∫_β^1 (1 - z)^N E(z) dz`!
  let R_beta : ℂ := ∫ u in (0 : ℝ)..1, (1 - β) * ((1 - (u : ℂ)) * (1 - β)) ^ N * innerProd x (β + (u : ℂ) * (1 - β))
  let B_int : ℂ := ∫ z in (0 : ℝ)..1, (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - (x i)⁻¹ * (z : ℂ))
  have hβJ_eq : β * J = B_int - R_beta := by
    -- Realize `(1 - z)^N * E(z)` as a polynomial `Q_poly` and apply polynomial FTC on `0 → β → 1`!
    let Q_poly : ℂ[X] := (1 - Polynomial.X) ^ N * ∏ i : Fin k, (1 - Polynomial.C ((x i)⁻¹) * Polynomial.X)
    have hQ_eval : ∀ z : ℂ, Q_poly.eval z = (1 - z) ^ N * innerProd x z := fun z => by
      simp [Q_poly, innerProd, Polynomial.eval_prod, div_eq_inv_mul]
    let P_ant : ℂ[X] := ∑ m ∈ Finset.range (Q_poly.natDegree + 1),
      Polynomial.C (Q_poly.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)
    have hP0 : P_ant.eval 0 = 0 := by simp [P_ant, Polynomial.eval_finsetSum]
    have hP_d : ∀ z : ℂ, HasDerivAt (fun u => P_ant.eval u) (Q_poly.eval z) z := fun z => by
      have hd := P_ant.hasDerivAt z
      refine hd.congr_deriv ?_
      have hder : P_ant.derivative = Q_poly := by
        dsimp [P_ant]; rw [Polynomial.derivative_sum]
        have ht : ∀ m ∈ Finset.range (Q_poly.natDegree + 1),
            (Polynomial.C (Q_poly.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)).derivative =
              Polynomial.C (Q_poly.coeff m) * Polynomial.X ^ m := fun m _ => by
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
          have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hne]; simp
        rw [Finset.sum_congr rfl ht]; exact (Polynomial.as_sum_range_C_mul_X_pow Q_poly).symm
      rw [hder]
    have h1 : β * J = P_ant.eval β := by
      dsimp [J]; rw [← intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => P_ant.eval ((t : ℂ) * β))
        (f' := fun t => β * ((1 - (t : ℂ) * β) ^ N * innerProd x ((t : ℂ) * β)))
        (fun t _ => by
          have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * β) β t := by
            simpa [one_mul] using (hasDerivAt_id t).ofReal_comp.mul_const β
          have h := ((hP_d ((t : ℂ) * β)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
          refine h.congr_deriv ?_; change β * Q_poly.eval ((t : ℂ) * β) = _; rw [hQ_eval])
        ((by unfold innerProd; fun_prop : Continuous _).intervalIntegrable 0 1)
      simpa [hP0] using hftc
    have h2 : B_int = P_ant.eval 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z : ℝ => P_ant.eval (z : ℂ))
        (f' := fun z => (((1 - z : ℝ) : ℂ) ^ N) * ∏ i : Fin k, (1 - (x i)⁻¹ * (z : ℂ)))
        (fun z _ => by
          have h := (hP_d (z : ℂ)).comp_ofReal
          refine h.congr_deriv ?_
          rw [hQ_eval]; unfold innerProd; push_cast
          congr 1; refine Finset.prod_congr rfl (fun i _ => by rw [div_eq_inv_mul]))
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      simpa [B_int, hP0] using hftc
    have h3 : R_beta = P_ant.eval 1 - P_ant.eval β := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => P_ant.eval (β + (u : ℂ) * (1 - β)))
        (f' := fun u => (1 - β) * ((1 - (u : ℂ)) * (1 - β)) ^ N * innerProd x (β + (u : ℂ) * (1 - β)))
        (fun u _ => by
          have hlin : HasDerivAt (fun s : ℝ => β + (s : ℂ) * (1 - β)) (1 - β) u := by
            simpa [one_mul] using ((hasDerivAt_id u).ofReal_comp.mul_const (1 - β)).const_add β
          have h := ((hP_d (β + (u : ℂ) * (1 - β))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          refine h.congr_deriv ?_
          have h1m : 1 - (β + (u : ℂ) * (1 - β)) = (1 - (u : ℂ)) * (1 - β) := by ring
          change (1 - β) * Q_poly.eval (β + (u : ℂ) * (1 - β)) = _
          rw [hQ_eval, h1m]; ring)
        ((by unfold innerProd; fun_prop : Continuous _).intervalIntegrable 0 1)
      simpa [R_beta] using hftc
    rw [h1, h2, h3]; ring
  -- Step 3: Bound `‖R_beta‖ ≤ exp(-N / (4 A₀²))`!
  have hR_bound : ‖R_beta‖ ≤ Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
    have h1mβ_sq : ‖1 - β‖ ^ 2 ≤ 1 - 1 / A₀ ^ 2 := by
      have hbre : β.re = (α j).re / ‖α j‖ ^ 2 := by dsimp [β]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      have hbn : ‖β‖ ^ 2 = 1 / ‖α j‖ ^ 2 := by dsimp [β]; rw [norm_inv, inv_pow, one_div]
      have hexp : ‖1 - β‖ ^ 2 = 1 - 2 * β.re + ‖β‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        simp; ring
      rw [hexp, hbre, hbn]
      have hden : ‖α j‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hα_bdd j) 2
      have hge : 1 / A₀ ^ 2 ≤ (2 * (α j).re - 1) / ‖α j‖ ^ 2 :=
        div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hαj_pos) hden
      have hrew : 1 - 2 * ((α j).re / ‖α j‖ ^ 2) + 1 / ‖α j‖ ^ 2 = 1 - (2 * (α j).re - 1) / ‖α j‖ ^ 2 := by ring
      linarith
    have h1mβ_le : ‖1 - β‖ ≤ Real.exp (-(1 / (2 * A₀ ^ 2))) := by
      have hsq : ‖1 - β‖ ^ 2 ≤ Real.exp (-(1 / A₀ ^ 2)) := h1mβ_sq.trans (by linarith [Real.add_one_le_exp (-(1 / A₀ ^ 2))])
      have heq : Real.exp (-(1 / A₀ ^ 2)) = (Real.exp (-(1 / (2 * A₀ ^ 2)))) ^ 2 := by
        rw [sq (Real.exp _), ← Real.exp_add]; congr 1; ring
      rw [heq] at hsq
      nlinarith [norm_nonneg (1 - β), Real.exp_pos (-(1 / (2 * A₀ ^ 2)))]
    have h1mβ_le1 : ‖1 - β‖ ≤ 1 := h1mβ_le.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - β) * ((1 - (u : ℂ)) * (1 - β)) ^ N * innerProd x (β + (u : ℂ) * (1 - β))‖ ≤
          Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
      intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have h1mu_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have h1mu : ‖(1 : ℂ) - (u : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg h1mu_nn]; linarith [hu.1]
      have hconv : ‖β + (u : ℂ) * (1 - β)‖ ≤ 1 := by
        have hrew : β + (u : ℂ) * (1 - β) = ((1 - u : ℝ) : ℂ) * β + (u : ℂ) := by push_cast; ring
        rw [hrew]
        calc ‖((1 - u : ℝ) : ℂ) * β + (u : ℂ)‖ ≤ ‖((1 - u : ℝ) : ℂ) * β‖ + ‖(u : ℂ)‖ := norm_add_le _ _
          _ = (1 - u) * ‖β‖ + u := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mu_nn, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
          _ ≤ (1 - u) * 1 + u := by gcongr
          _ = 1 := by ring
      have hT_nn : 0 ≤ T := by linarith
      have hE : ‖innerProd x (β + (u : ℂ) * (1 - β))‖ ≤ Real.exp T :=
        (innerProd_norm_bounds (by omega : 1 ≤ N) x hx_ne _).2.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hT_nn hconv))
      have hpow : ‖1 - β‖ ^ N ≤ Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ)) := by
        calc ‖1 - β‖ ^ N ≤ (Real.exp (-(1 / (2 * A₀ ^ 2)))) ^ N := pow_le_pow_left₀ (norm_nonneg _) h1mβ_le N
          _ = Real.exp ((N : ℝ) * -(1 / (2 * A₀ ^ 2))) := by rw [Real.exp_nat_mul]
          _ = Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ)) := by ring_nf
      rw [norm_mul, norm_mul, norm_pow, norm_mul, mul_pow]
      calc ‖1 - β‖ * (‖(1 : ℂ) - (u : ℂ)‖ ^ N * ‖1 - β‖ ^ N) * ‖innerProd x (β + (u : ℂ) * (1 - β))‖
          ≤ 1 * (1 ^ N * Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ))) * Real.exp T := by gcongr
        _ = Real.exp (-(1 / (2 * A₀ ^ 2)) * (N : ℝ) + T) := by rw [one_pow, one_mul, one_mul, ← Real.exp_add]
        _ ≤ Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
            apply Real.exp_le_exp.mpr
            dsimp [T] at hTN ⊢
            have h16 : (1 / (16 * A₀ ^ 2)) * (N : ℝ) ≤ (1 / (4 * A₀ ^ 2)) * (N : ℝ) := by
              have h1 : 1 / (16 * A₀ ^ 2) ≤ 1 / (4 * A₀ ^ 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
              exact mul_le_mul_of_nonneg_right h1 hN_pos.le
            have hrew : -(1 / (2 * A₀ ^ 2)) * (N : ℝ) + (1 / (4 * A₀ ^ 2)) * (N : ℝ) = -(1 / (4 * A₀ ^ 2)) * (N : ℝ) := by ring
            linarith
    simpa [R_beta] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- Step 4: Expand `B_int` via `prop_6_1_beta_series_identity_and_bound` (`Section5And6Deep.lean`)!
  obtain ⟨hB_eq, he_bound⟩ := prop_6_1_beta_series_identity_and_bound N k (fun i => (x i)⁻¹)
  let e : ℕ → ℂ := fun s => ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard s, ∏ i ∈ S, (x i)⁻¹
  have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = ∑ i : Fin k, (x i)⁻¹ := by
    dsimp [e]
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  have hB_lower : 1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2 ≤
      ((N + k + 1 : ℕ) : ℝ) * ‖B_int‖ := by
    -- Split `∑_{s=0}^k` into `s = 0`, `s = 1`, and `s ≥ 2`!
    have hsplit_sum : B_int =
        (1 / ((N + 1 : ℕ) : ℂ)) -
        ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))) +
        ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
          (-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ)) := by
      dsimp [B_int]; rw [hB_eq]
      have h0mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have h1mem : 1 ∈ (Finset.range (k + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      have hfilt : ((Finset.range (k + 1)).erase 0).erase 1 = (Finset.range (k + 1)).filter (fun s => 2 ≤ s) := by
        ext s; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]; omega
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem, hfilt]
      have ht0 : (-1 : ℂ) ^ 0 * e 0 * ((Nat.factorial 0 : ℂ) / ∏ m ∈ Finset.range 1, ((N + m + 1 : ℕ) : ℂ)) =
          1 / ((N + 1 : ℕ) : ℂ) := by simp [he0]
      have ht1 : (-1 : ℂ) ^ 1 * e 1 * ((Nat.factorial 1 : ℂ) / ∏ m ∈ Finset.range 2, ((N + m + 1 : ℕ) : ℂ)) =
          -((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_one, he1]
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, add_zero, neg_one_mul, one_mul]
        ring
      rw [ht0, ht1]; ring
    -- Bound tail `s ≥ 2`: `‖tail‖ ≤ 2 * T² / N³`!
    have htail_le : ‖∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
        (-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ))‖ ≤
        2 * T ^ 2 / (N : ℝ) ^ 3 := by
      have hterm : ∀ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
          ‖(-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ))‖ ≤
            (T ^ 2 / (N : ℝ) ^ 3) * (1 / 2 : ℝ) ^ (s - 2) := by
        intro s hs
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
        have hs2 : 2 ≤ s := (Finset.mem_filter.mp hs).2
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast, norm_prod]
        have hden : (N : ℝ) ^ (s + 1) ≤ ∏ m ∈ Finset.range (s + 1), ‖((N + m + 1 : ℕ) : ℂ)‖ := by
          calc (N : ℝ) ^ (s + 1) = ∏ _m ∈ Finset.range (s + 1), (N : ℝ) := by simp
            _ ≤ ∏ m ∈ Finset.range (s + 1), ‖((N + m + 1 : ℕ) : ℂ)‖ :=
                finset_prod_le_prod_nonneg' (Finset.range (s + 1)) _ _ (fun _ _ => hN_pos.le) (fun m _ => by
                  rw [Complex.norm_natCast]; exact_mod_cast (by omega : N ≤ N + m + 1))
        have hnum : ‖e s‖ * (s.factorial : ℝ) ≤ T ^ s := by rw [mul_comm]; exact he_bound s hsk
        have hdiv : ‖e s‖ * ((s.factorial : ℝ) / ∏ m ∈ Finset.range (s + 1), ‖((N + m + 1 : ℕ) : ℂ)‖) ≤
            T ^ s / (N : ℝ) ^ (s + 1) := by
          rw [mul_div_assoc']
          exact div_le_div₀ (by positivity) hnum (pow_pos hN_pos _) hden
        have hpow_eq : T ^ s / (N : ℝ) ^ (s + 1) = (T ^ 2 / (N : ℝ) ^ 3) * (T / (N : ℝ)) ^ (s - 2) := by
          have hs_eq : s = (s - 2) + 2 := (Nat.sub_add_cancel hs2).symm
          conv_lhs => rw [hs_eq]
          rw [pow_add, show (s - 2) + 2 + 1 = (s - 2) + 3 by omega, pow_add, div_pow]
          field_simp [hN_pos.ne']
        rw [hpow_eq] at hdiv
        exact hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTN_half _) (by positivity))
      calc _ ≤ ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
            (T ^ 2 / (N : ℝ) ^ 3) * (1 / 2 : ℝ) ^ (s - 2) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (T ^ 2 / (N : ℝ) ^ 3) * ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s), (1 / 2 : ℝ) ^ (s - 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (T ^ 2 / (N : ℝ) ^ 3) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s), (1 / 2 : ℝ) ^ (s - 2) ≤
                ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := by
              have hsub : ((Finset.range (k + 1)).filter (fun s => 2 ≤ s)).image (fun s => s - 2) ⊆ Finset.range (k + 1) := by
                intro j hj; rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
                rw [Finset.mem_range]; have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega
              have hsum_img : ∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s), (1 / 2 : ℝ) ^ (s - 2) =
                  ∑ j ∈ ((Finset.range (k + 1)).filter (fun s => 2 ≤ s)).image (fun s => s - 2), (1 / 2 : ℝ) ^ j := by
                rw [Finset.sum_image]; intro a ha b hb heq
                have ha2 := (Finset.mem_filter.mp ha).2; have hb2 := (Finset.mem_filter.mp hb).2
                dsimp only at heq; omega
              rw [hsum_img]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            have hgeom : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
              have hrew : ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
              linarith
            exact hinj.trans hgeom
        _ = 2 * T ^ 2 / (N : ℝ) ^ 3 := by ring
    -- Real part of leading two terms multiplied by `d = N + k + 1`:
    have hre_lead : 1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 10 * T ^ 2 / (N : ℝ) ^ 2 ≤
        ((N + k + 1 : ℕ) : ℝ) *
          ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)))).re := by
      have hS_abs : |∑ i : Fin k, (x i)⁻¹.re| ≤ T := by
        calc |∑ i : Fin k, (x i)⁻¹.re| ≤ ∑ i : Fin k, |(x i)⁻¹.re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, ‖(x i)⁻¹‖ := Finset.sum_le_sum (fun i _ => Complex.abs_re_le_norm _)
      set S : ℝ := ∑ i : Fin k, (x i)⁻¹.re
      have hre_calc : (((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)))).re) =
          1 / ((N : ℝ) + 1) - S / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
        have h1 : (1 / ((N + 1 : ℕ) : ℂ)).re = 1 / ((N : ℝ) + 1) := by
          rw [show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
        have h2 : ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))).re =
            S / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
          rw [show ((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ) = ((((N : ℝ) + 1) * ((N : ℝ) + 2) : ℝ) : ℂ) by push_cast; rfl,
            Complex.div_ofReal_re, Complex.re_sum]
        rw [Complex.sub_re, h1, h2]
      rw [hre_calc]
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by linarith
      have hdiff_id : ((N + k + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1) - S / (((N : ℝ) + 1) * ((N : ℝ) + 2))) -
          (1 + ((k : ℝ) - S) / (N : ℝ)) =
          -((k : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) -
          S * ((k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
        push_cast; field_simp [hN_pos.ne', hN1.ne', hN2.ne']; ring
      -- Bound each error term by `T² / N²`:
      have he1 : (k : ℝ) / ((N : ℝ) * ((N : ℝ) + 1)) ≤ T ^ 2 / (N : ℝ) ^ 2 := by
        have hden : (N : ℝ) ^ 2 ≤ (N : ℝ) * ((N : ℝ) + 1) := by nlinarith
        exact div_le_div₀ (sq_nonneg T) hk_le_sq (sq_pos_of_pos hN_pos) hden
      have he2 : |S * ((k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2))| ≤
          4 * T ^ 2 / (N : ℝ) ^ 2 := by
        have hnum : |S * ((k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2)| ≤ 4 * T ^ 2 * (N : ℝ) := by
          rw [abs_mul]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hkN_ge_N : (N : ℝ) ≤ (k : ℝ) * (N : ℝ) := le_mul_of_one_le_left hN_pos.le hk1
          have hfac : |(k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2| ≤ 4 * (k : ℝ) * (N : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          calc |S| * |(k : ℝ) * (N : ℝ) - 2 * (N : ℝ) - 2| ≤ T * (4 * (k : ℝ) * (N : ℝ)) :=
                mul_le_mul hS_abs hfac (abs_nonneg _) (by positivity)
            _ = 4 * ((k : ℝ) * T) * (N : ℝ) := by ring
            _ ≤ 4 * T ^ 2 * (N : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkT_le_sq (by norm_num)) hN_pos.le
        have hden : (N : ℝ) ^ 3 ≤ (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
          calc (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) * (N : ℝ) := by ring
            _ ≤ (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le) (by linarith) hN_pos.le (by positivity)
        rw [abs_div, abs_of_pos (mul_pos (mul_pos hN_pos hN1) hN2)]
        have hdiv := div_le_div₀ (by positivity) hnum (pow_pos hN_pos 3) hden
        have hsimp : 4 * T ^ 2 * (N : ℝ) / (N : ℝ) ^ 3 = 4 * T ^ 2 / (N : ℝ) ^ 2 := by
          field_simp [hN_pos.ne']
        linarith
      have h2 := (abs_le.mp he2).2
      have h4 : 4 * T ^ 2 / (N : ℝ) ^ 2 = 4 * (T ^ 2 / (N : ℝ) ^ 2) := by ring
      have h10 : 10 * T ^ 2 / (N : ℝ) ^ 2 = 10 * (T ^ 2 / (N : ℝ) ^ 2) := by ring
      linarith [sq_nonneg T, div_nonneg (sq_nonneg T) (sq_nonneg (N : ℝ))]
    -- Combine `‖B_int‖ ≥ Re(lead) - ‖tail‖`:
    have hnorm_ge : ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ)))).re -
        2 * T ^ 2 / (N : ℝ) ^ 3 ≤ ‖B_int‖ := by
      rw [hsplit_sum]
      have h1 := norm_sub_norm_le
        ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))))
        (-(∑ s ∈ (Finset.range (k + 1)).filter (fun s => 2 ≤ s),
          (-1 : ℂ) ^ s * e s * ((s.factorial : ℂ) / ∏ m ∈ Finset.range (s + 1), ((N + m + 1 : ℕ) : ℂ))))
      rw [sub_neg_eq_add, norm_neg] at h1
      have h2 := Complex.re_le_norm
        ((1 / ((N + 1 : ℕ) : ℂ)) - ((∑ i : Fin k, (x i)⁻¹) / (((N + 1 : ℕ) : ℂ) * ((N + 2 : ℕ) : ℂ))))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_ge (show (0 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) by positivity)
    rw [mul_sub] at hmul
    have htail_d : ((N + k + 1 : ℕ) : ℝ) * (2 * T ^ 2 / (N : ℝ) ^ 3) ≤ 6 * T ^ 2 / (N : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hd_le (show (0 : ℝ) ≤ 2 * T ^ 2 / (N : ℝ) ^ 3 by positivity)
      have hrew : (3 * (N : ℝ)) * (2 * T ^ 2 / (N : ℝ) ^ 3) = 6 * T ^ 2 / (N : ℝ) ^ 2 := by
        field_simp [hN_pos.ne']; ring
      linarith
    have h106 : 10 * T ^ 2 / (N : ℝ) ^ 2 + 6 * T ^ 2 / (N : ℝ) ^ 2 = 16 * T ^ 2 / (N : ℝ) ^ 2 := by ring
    linarith
  -- Step 5: Assemble `d ‖I‖ ≥ d ‖J‖ - d ‖I - J‖ = d ‖α j‖ ‖β J‖ - d ‖I - J‖ ≥ ‖α j‖ (d ‖B_int‖ - d ‖R_beta‖) - d ‖I - J‖`!
  have hJ_eq : ‖J‖ = ‖α j‖ * ‖β * J‖ := by
    rw [norm_mul]; dsimp [β]; rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hαj_pos.ne', one_mul]
  have hβJ_ge : ‖B_int‖ - ‖R_beta‖ ≤ ‖β * J‖ := by
    rw [hβJ_eq]; exact norm_sub_norm_le B_int R_beta
  have hI_ge : ‖J‖ - ‖I - J‖ ≤ ‖I‖ := by
    have h1 := norm_sub_norm_le J (J - I)
    rw [sub_sub_cancel, norm_sub_rev] at h1; exact h1
  have hR_term : ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖R_beta‖) ≤ 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by
    calc ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖R_beta‖)
        ≤ A₀ * ((3 * (N : ℝ)) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ))) := by gcongr; exact hα_bdd j
      _ = 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) := by ring
  have h1 : ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖B_int‖) - ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖R_beta‖) ≤
      ((N + k + 1 : ℕ) : ℝ) * ‖J‖ := by
    rw [hJ_eq]
    have hmul := mul_le_mul_of_nonneg_left hβJ_ge (mul_nonneg hαj_pos.le (Nat.cast_nonneg (N + k + 1)))
    linarith
  have h2 : ‖α j‖ * (1 + ((k : ℝ) - ∑ i : Fin k, (x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2) ≤
      ‖α j‖ * (((N + k + 1 : ℕ) : ℝ) * ‖B_int‖) :=
    mul_le_mul_of_nonneg_left hB_lower hαj_pos.le
  have h3 : ((N + k + 1 : ℕ) : ℝ) * ‖J‖ - ((N + k + 1 : ℕ) : ℝ) * ‖I - J‖ ≤ ((N + k + 1 : ℕ) : ℝ) * ‖I‖ := by
    have hmul := mul_le_mul_of_nonneg_left hI_ge (Nat.cast_nonneg (α := ℝ) (N + k + 1))
    linarith
  linarith

set_option maxHeartbeats 400000 in
/-- **Full Wired Proposition 6.1 (`prop:many-inner`):**
    Along any weak-failure sequence of rescaled polynomials `G_m' = B_m E_m` (`N_m` outer copies
    with `|α_l| ≤ A₀`, mean `1`, variance `v_m → 0`; `k_m ≥ 1` inner copies with `r_m ≤ |x_i| ≤ 1/(1+c₀)`,
    `N_m r_m → ∞`, `k_m / N_m → 0`, and `d_m |G_m(x)| ≤ |x|` at all critical points), the assumption
    `k_m = o(log(N_m r_m))` leads to `False`! -/
theorem prop_6_1_many_inner_contradiction
    (A₀ c₀ : ℝ) (hA₀ : 1 ≤ A₀) (hc₀ : 0 < c₀)
    (N k : ℕ → ℕ)
    (α : ∀ m, Fin (N m) → ℂ)
    (x : ∀ m, Fin (k m) → ℂ)
    (r : ℕ → ℝ)
    (hN_pos : ∀ᶠ m in atTop, 2 ≤ N m)
    (hk_pos : ∀ᶠ m in atTop, 1 ≤ k m)
    (hmean : ∀ᶠ m in atTop, ((N m : ℂ)⁻¹) * ∑ l : Fin (N m), α m l = 1)
    (hα_bdd : ∀ᶠ m in atTop, ∀ l, ‖α m l‖ ≤ A₀)
    (hv_zero : Tendsto (fun m => ((N m : ℝ)⁻¹) * ∑ l : Fin (N m), ‖α m l - 1‖ ^ 2) atTop (𝓝 0))
    (hr_pos : ∀ᶠ m in atTop, 0 < r m)
    (hx_r : ∀ᶠ m in atTop, ∀ i, r m ≤ ‖x m i‖)
    (hx_hi : ∀ᶠ m in atTop, ∀ i, ‖x m i‖ ≤ 1 / (1 + c₀))
    (hNr_inf : Tendsto (fun m => (N m : ℝ) * r m) atTop atTop)
    (hk_oN : Tendsto (fun m => (k m : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (hk_olog : Tendsto (fun m => (k m : ℝ) / Real.log ((1 / 64 : ℝ) * (N m : ℝ) * r m)) atTop (𝓝 0))
    (hcrit_inner : ∀ᶠ m in atTop, ∀ i, ((N m + k m + 1 : ℕ) : ℝ) * ‖factoredAntideriv (α m) (x m) (x m i)‖ ≤ ‖x m i‖)
    (hcrit_outer : ∀ᶠ m in atTop, ∀ l,
      α m l ≠ 0 → ((N m + k m + 1 : ℕ) : ℝ) * ‖factoredAntideriv (α m) (x m) (α m l)⁻¹‖ ≤ ‖(α m l)⁻¹‖) :
    False := by
  set a : ℝ := 1 / (80 * A₀ ^ 2)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 / (80 * A₀ ^ 2) := le_rfl
  set c : ℝ := 1 / 64
  have hc0 : 0 < c := by dsimp [c]; norm_num
  set cdec : ℝ := 1 / (16 * A₀ ^ 2)
  have hcdec0 : 0 < cdec := by dsimp [cdec]; positivity
  set C_v : ℝ := 3 * ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4))
  set c' : ℝ := 1 / (8 * A₀ ^ 2)
  have hc'0 : 0 < c' := by dsimp [c']; positivity
  let v : ℕ → ℝ := fun m => ((N m : ℝ)⁻¹) * ∑ l : Fin (N m), ‖α m l - 1‖ ^ 2
  let T : ℕ → ℝ := fun m => ∑ i : Fin (k m), ‖(x m i)⁻¹‖
  let small : ∀ m, Finset (Fin (k m)) := fun m => Finset.univ.filter (fun i => ‖x m i‖ ≤ a)
  let V : ℕ → ℝ := fun m => ∑ i ∈ small m, ‖(x m i)⁻¹‖ ^ 2
  let α_norm : ℕ → ℝ := fun m =>
    if h : ∃ j : Fin (N m), (1 : ℝ) ≤ (α m j).re then ‖α m h.choose‖ else 1
  let I_norm : ℕ → ℝ := fun m =>
    if h : ∃ j : Fin (N m), (1 : ℝ) ≤ (α m j).re then
      ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m h.choose)⁻¹) * innerProd (x m) ((t : ℂ) * (α m h.choose)⁻¹)‖
    else 0
  have hN_inf : Tendsto (fun m => (N m : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNr_inf
    filter_upwards [hk_pos, hx_r, hx_hi] with m hkm hxr hxhi
    have hrm_le1 : r m ≤ 1 := by
      have h0 : Fin (k m) := ⟨0, by omega⟩
      exact (hxr h0).trans ((hxhi h0).trans ((div_le_one (by linarith)).mpr (by linarith)))
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hrm_le1
  have hTN_zero : Tendsto (fun m => T m / (N m : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hk_olog
    · filter_upwards [hN_pos] with m _
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)
    · filter_upwards [hN_pos, hr_pos, hx_r, hNr_inf.eventually (Filter.eventually_gt_atTop (2 / c))] with m hNm hrm hxr hNr
      have hN_m : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hT_le : T m ≤ (k m : ℝ) / r m := by
        calc T m = ∑ i : Fin (k m), ‖(x m i)⁻¹‖ := rfl
          _ ≤ ∑ _i : Fin (k m), (1 / r m) := Finset.sum_le_sum (fun i _ => by
              rw [norm_inv, one_div]; exact inv_anti₀ hrm (hxr i))
          _ = (k m : ℝ) / r m := by simp [div_eq_mul_inv]
      have hTN_le : T m / (N m : ℝ) ≤ (k m : ℝ) / ((N m : ℝ) * r m) := by
        have h1 := div_le_div_of_nonneg_right hT_le hN_m.le
        have hrew : (k m : ℝ) / r m / (N m : ℝ) = (k m : ℝ) / ((N m : ℝ) * r m) := by
          rw [div_div, mul_comm]
        linarith
      have hcNr_gt2 : 2 < c * (N m : ℝ) * r m := by
        have h1 := (div_lt_iff₀ hc0).mp hNr; linarith
      have hlog_pos : 0 < Real.log (c * (N m : ℝ) * r m) := Real.log_pos (by linarith)
      have hlog_le : Real.log (c * (N m : ℝ) * r m) ≤ (N m : ℝ) * r m := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < c * (N m : ℝ) * r m by linarith)
        have hc1 : c ≤ 1 := by dsimp [c]; norm_num
        have hNr_pos : 0 < (N m : ℝ) * r m := mul_pos hN_m hrm
        nlinarith
      exact hTN_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlog_pos hlog_le)
  have hk_log_oN : Tendsto (fun m => 4 * a * (N m : ℝ) * (1 + 12 * a / r m) ^ (k m) * Real.exp (-(2 * a * (N m : ℝ))))
      atTop (𝓝 0) := by
    have hlogN_sq : Tendsto (fun u : ℝ => 2 * (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
      simp only [one_mul, add_zero] at h1
      simpa [mul_div_assoc] using h1.const_mul 2
    have hlim_exp : Tendsto (fun u : ℝ => 4 * a * u * Real.exp (-(a * u))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa [mul_assoc] using (hbase.comp (Tendsto.const_mul_atTop ha0 tendsto_id)).const_mul 4
    refine squeeze_zero' ?_ ?_ (hlim_exp.comp hN_inf)
    · filter_upwards [hN_pos, hr_pos] with m hNm hrm; positivity
    · filter_upwards [hk_pos, hr_pos, hx_r, hx_hi, hN_pos,
        hk_olog.eventually (Iio_mem_nhds one_pos),
        hNr_inf.eventually (Filter.eventually_gt_atTop (max (2 / c) 1)),
        hN_inf.eventually (Filter.eventually_gt_atTop (1 + 12 * a)),
        (hlogN_sq.comp hN_inf).eventually (Iio_mem_nhds ha0)] with m hkm hrm hxr hxhi hNm hklog hNr hNbig hsq
      have hN_m : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrm_le1 : r m ≤ 1 := by
        have h0 : Fin (k m) := ⟨0, by omega⟩
        exact (hxr h0).trans ((hxhi h0).trans ((div_le_one (by linarith)).mpr (by linarith)))
      have hNr_gt1 : 1 < (N m : ℝ) * r m := lt_of_le_of_lt (le_max_right _ _) hNr
      have hNr_gt2c : 2 / c < (N m : ℝ) * r m := lt_of_le_of_lt (le_max_left _ _) hNr
      have hlog_pos : 0 < Real.log (c * (N m : ℝ) * r m) := by
        apply Real.log_pos; have := (div_lt_iff₀ hc0).mp hNr_gt2c; linarith
      have hk_lt : (k m : ℝ) < Real.log (c * (N m : ℝ) * r m) := (div_lt_one hlog_pos).mp hklog
      have hcm_le : c * (N m : ℝ) * r m ≤ (N m : ℝ) := by
        have hc1 : c ≤ 1 := by dsimp [c]; norm_num
        nlinarith [hN_m, hrm]
      have hk_le_logN : (k m : ℝ) ≤ Real.log (N m : ℝ) :=
        hk_lt.le.trans (Real.log_le_log (by positivity) hcm_le)
      have h12_le : 1 + 12 * a / r m ≤ (N m : ℝ) ^ 2 := by
        have h1 : 12 * a / r m ≤ 12 * a * (N m : ℝ) := by
          rw [div_le_iff₀ hrm]
          have : 12 * a * 1 ≤ 12 * a * ((N m : ℝ) * r m) := mul_le_mul_of_nonneg_left hNr_gt1.le (by positivity)
          linarith
        have h2 : 1 + 12 * a * (N m : ℝ) ≤ (1 + 12 * a) * (N m : ℝ) := by
          have : (1 : ℝ) ≤ (N m : ℝ) := by exact_mod_cast (by omega : 1 ≤ N m)
          nlinarith
        nlinarith [hN_m]
      have hpow_le : (1 + 12 * a / r m) ^ (k m) ≤ Real.exp (a * (N m : ℝ)) := by
        rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
        have hlog12 : Real.log (1 + 12 * a / r m) ≤ 2 * Real.log (N m : ℝ) := by
          have h := Real.log_le_log (by positivity) h12_le
          rwa [Real.log_pow] at h
        have hprod_le : (k m : ℝ) * Real.log (1 + 12 * a / r m) ≤ 2 * (Real.log (N m : ℝ)) ^ 2 := by
          have hlogN_nn : 0 ≤ Real.log (N m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N m))
          nlinarith [hk_le_logN, hlog12, Nat.cast_nonneg (α := ℝ) (k m)]
        have hsq_le : 2 * (Real.log (N m : ℝ)) ^ 2 ≤ a * (N m : ℝ) := (div_lt_iff₀ hN_m).mp hsq |>.le
        exact hprod_le.trans hsq_le
      have hexp_eq : Real.exp (a * (N m : ℝ)) * Real.exp (-(2 * a * (N m : ℝ))) = Real.exp (-(a * (N m : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 4 * a * (N m : ℝ) * (1 + 12 * a / r m) ^ (k m) * Real.exp (-(2 * a * (N m : ℝ)))
          ≤ 4 * a * (N m : ℝ) * Real.exp (a * (N m : ℝ)) * Real.exp (-(2 * a * (N m : ℝ))) := by gcongr
        _ = 4 * a * (N m : ℝ) * Real.exp (-(a * (N m : ℝ))) := by rw [mul_assoc, hexp_eq]
  -- Now apply `prop_6_1_full_contradiction_assembly`!
  -- Note `3 * A₀ * N * exp(-N / (4 A₀²)) ≤ (24 A₀³) * exp(-N / (8 A₀²))` (via `u e^{-u} ≤ 1` with `u = N / (8 A₀²)`):
  set C_e : ℝ := 24 * A₀ ^ 3
  refine prop_6_1_full_contradiction_assembly a c c' 16 C_v C_e ha0 hc0 hc'0 N k r V T v α_norm I_norm
    (hN_pos.mono (fun _ h => by omega)) hk_pos hr_pos
    (fun m => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    hNr_inf hk_olog hk_oN
    (fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    hv_zero ?_ ?_ ?_ ?_
  · -- `∀ᶠ m, 1 ≤ α_norm m`:
    filter_upwards [hN_pos, hmean] with m hNm hm_mean
    have hex := exists_outer_re_ge_one (by omega) (α m) hm_mean
    dsimp [α_norm]; rw [dif_pos hex]
    exact hex.choose_spec.trans (Complex.re_le_norm _)
  · -- `∀ᶠ m, (T m)² ≤ k m * (V m + k m / a²)`:
    filter_upwards [hk_pos, hr_pos, hx_r] with m hkm hrm hxr
    have hcs : (T m) ^ 2 ≤ (k m : ℝ) * ∑ i : Fin (k m), ‖(x m i)⁻¹‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k m)))
        (fun _ => (1 : ℝ)) (fun i => ‖(x m i)⁻¹‖)
      simpa [T] using h1
    have hsum_le : ∑ i : Fin (k m), ‖(x m i)⁻¹‖ ^ 2 ≤ V m + (k m : ℝ) / a ^ 2 := by
      have hsplit : ∑ i : Fin (k m), ‖(x m i)⁻¹‖ ^ 2 =
          (∑ i ∈ small m, ‖(x m i)⁻¹‖ ^ 2) + (∑ i ∈ Finset.univ \ small m, ‖(x m i)⁻¹‖ ^ 2) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hsplit]
      have hns : ∑ i ∈ Finset.univ \ small m, ‖(x m i)⁻¹‖ ^ 2 ≤ (k m : ℝ) / a ^ 2 := by
        calc ∑ i ∈ Finset.univ \ small m, ‖(x m i)⁻¹‖ ^ 2
            ≤ ∑ _i ∈ Finset.univ \ small m, (1 / a ^ 2) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hgt : a < ‖x m i‖ := by
                have hnot := (Finset.mem_sdiff.mp hi).2
                simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                exact lt_of_not_ge hnot
              rw [norm_inv, inv_pow, one_div]
              exact inv_anti₀ (sq_pos_of_pos ha0) (pow_le_pow_left₀ ha0.le hgt.le 2)
          _ = ((Finset.univ \ small m).card : ℝ) / a ^ 2 := by simp [div_eq_mul_inv]
          _ ≤ (k m : ℝ) / a ^ 2 := div_le_div_of_nonneg_right
              (by exact_mod_cast (Finset.card_le_univ (Finset.univ \ small m)).trans_eq (Fintype.card_fin (k m))) (sq_nonneg a)
      dsimp [V]; linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
  · -- `hI_lower`: combine `prop_6_1_small_site_log_lower`, `prop_6_1_nonsmall_re_lt_three_quarters`,
    -- `prop_6_1_inner_real_gain_algebra`, and `prop_6_1_beta_series_secant_lower`!
    set t₁ : ℝ := min (1 / (4 * A₀)) (1 / 16)
    have ht₁_pos : 0 < t₁ := lt_min (by positivity) (by norm_num)
    set c₁ : ℝ := a ^ 2 / 8
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    have hexp_aN : Tendsto (fun m => Real.exp (-(4 * a * (N m : ℝ)))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun m => -(4 * a) * (N m : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) hN_inf
      exact (Real.tendsto_exp_atBot.comp hneg).congr (fun m => by dsimp only [Function.comp_def]; congr 1; ring)
    have herr_s : Tendsto (fun m => (32 * A₀ ^ 2 + 16 * T m) / (N m : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => 32 * A₀ ^ 2 / (N m : ℝ) + 16 * (T m / (N m : ℝ))) atTop (𝓝 (0 + 16 * 0)) :=
        (tendsto_const_nhds.div_atTop hN_inf).add (hTN_zero.const_mul 16)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hN_pos] with m hNm
      have hN_m : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN_m]
    have herr_ns : Tendsto (fun m =>
        Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N m : ℝ))) +
        (640 / a ^ 6 + 64 * T m / a ^ 4) / (N m : ℝ) +
        (N m : ℝ) * Real.exp (-(c₁ * t₁ * (N m : ℝ) / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => Real.exp (-(3 / 4 * a ^ 2 * t₁ * (N m : ℝ)))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun m => -(3 / 4 * a ^ 2 * t₁) * (N m : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity)) hN_inf
        exact (Real.tendsto_exp_atBot.comp hneg).congr (fun m => by dsimp only [Function.comp_def]; congr 1; ring)
      have h2 : Tendsto (fun m => (640 / a ^ 6 + 64 * T m / a ^ 4) / (N m : ℝ)) atTop (𝓝 0) := by
        have ha : Tendsto (fun m => (640 / a ^ 6) / (N m : ℝ) + (64 / a ^ 4) * (T m / (N m : ℝ))) atTop (𝓝 (0 + (64 / a ^ 4) * 0)) :=
          (tendsto_const_nhds.div_atTop hN_inf).add (hTN_zero.const_mul _)
        simp only [mul_zero, add_zero] at ha
        refine ha.congr' ?_
        filter_upwards [hN_pos] with m hNm
        have hN_m : (N m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN_m, ha0.ne']
      have h3 : Tendsto (fun m => (N m : ℝ) * Real.exp (-(c₁ * t₁ * (N m : ℝ) / 2))) atTop (𝓝 0) := by
        have hbase : Tendsto (fun y : ℝ => y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := (hbase.comp (Tendsto.const_mul_atTop (show (0 : ℝ) < c₁ * t₁ / 2 by positivity) hN_inf)).const_mul (2 / (c₁ * t₁))
        rw [mul_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [hN_pos] with m _
        have hne : c₁ * t₁ ≠ 0 := (mul_pos hc₁_pos ht₁_pos).ne'
        have hrew : -(c₁ * t₁ / 2 * (N m : ℝ)) = -(c₁ * t₁ * (N m : ℝ) / 2) := by ring
        dsimp only [Function.comp_def]
        rw [hrew]; field_simp [hne]
      simpa using (h1.add h2).add h3
    filter_upwards [hN_pos, hk_pos, hmean, hα_bdd, hr_pos, hx_r, hx_hi, hcrit_inner,
      hv_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hk_oN.eventually (Iio_mem_nhds one_pos),
      hTN_zero.eventually (Iio_mem_nhds (lt_min (by norm_num) (lt_min (by positivity) (by positivity)) :
        (0 : ℝ) < min (1 / 4) (min (a ^ 2 / 16) (1 / (16 * A₀ ^ 2))))),
      hexp_aN.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      herr_s.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3 / 16)),
      hk_log_oN.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      herr_ns.eventually (Iio_mem_nhds (show (0 : ℝ) < c₀ / (2 * (1 + c₀)) by positivity))] with
      m hNm hkm hm_mean hm_bdd hrm hxr hxhi hci hvm hkN_lt hTN_lt hexp1 herr1 hklog1 herr2
    have hN_m : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkN_m : k m ≤ N m := by
      have h1 : (k m : ℝ) < (N m : ℝ) := (div_lt_one hN_m).mp hkN_lt
      exact_mod_cast h1.le
    have hx_ne : ∀ i : Fin (k m), x m i ≠ 0 := fun i => norm_pos_iff.mp (lt_of_lt_of_le hrm (hxr i))
    have hx_le1 : ∀ i : Fin (k m), ‖x m i‖ ≤ 1 := fun i =>
      (hxhi i).trans ((div_le_one (by linarith)).mpr (by linarith))
    have hTN_16 : T m ≤ (1 / (16 * A₀ ^ 2)) * (N m : ℝ) :=
      (div_le_iff₀ hN_m).mp (hTN_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hTN_half : 2 * T m ≤ (N m : ℝ) / 2 := by
      have h1 : T m ≤ (1 / 4 : ℝ) * (N m : ℝ) := (div_le_iff₀ hN_m).mp (hTN_lt.le.trans (min_le_left _ _))
      linarith
    have hTN_a2 : T m ≤ (a ^ 2 / 16) * (N m : ℝ) :=
      (div_le_iff₀ hN_m).mp (hTN_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsmall_log : ∀ i ∈ small m,
        Real.log (c * (N m : ℝ) * ‖x m i‖) -
          ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖x m i‖ / ‖x m l‖) ≤
          (N m : ℝ) * ‖x m i‖ ^ 2 * ((1 + v m) / 2 - (x m i)⁻¹.re) := by
      intro i hi
      have hxi_le : ‖x m i‖ ≤ a := (Finset.mem_filter.mp hi).2
      have hG_i : (N m : ℝ) * ‖factoredAntideriv (α m) (x m) (x m i)‖ ≤ a := by
        have h1 := hci i
        have hN_le_d : (N m : ℝ) ≤ ((N m + k m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N m ≤ N m + k m + 1)
        exact (mul_le_mul_of_nonneg_right hN_le_d (norm_nonneg _)).trans (h1.trans hxi_le)
      exact prop_6_1_small_site_log_lower (by omega) hkm hA₀ ha0 ha_le hrm (α m) hm_mean hm_bdd (x m) hxr
        hTN_half ⟨hexp1.le, herr1.le, hklog1.le⟩ i hxi_le hG_i
    have hnonsmall_re : ∀ i ∉ small m, (x m i)⁻¹.re < 3 / 4 := by
      intro i hi
      have hgt : a < ‖x m i‖ := by
        simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact lt_of_not_ge hi
      have hG_i : (N m : ℝ) * ‖factoredAntideriv (α m) (x m) (x m i)‖ ≤ 1 / (1 + c₀) := by
        have h1 := hci i
        have hN_le_d : (N m : ℝ) ≤ ((N m + k m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N m ≤ N m + k m + 1)
        exact (mul_le_mul_of_nonneg_right hN_le_d (norm_nonneg _)).trans (h1.trans (hxhi i))
      exact prop_6_1_nonsmall_re_lt_three_quarters (by omega) hA₀ ha0 hc₀ (α m) hm_mean hm_bdd hvm.le (x m) hx_ne
        i hgt.le (hxhi i) hG_i hTN_a2 herr2
    have hgain := prop_6_1_inner_real_gain_algebra (k m) (N m) hkm (by omega) a c (r m) (v m)
      ha0 hc0 hrm (by linarith) (x m) hxr (small m) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi => by simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact lt_of_not_ge hi)
      hsmall_log hnonsmall_re
    have hex := exists_outer_re_ge_one (by omega) (α m) hm_mean
    set j := hex.choose
    have hj_re : (1 : ℝ) ≤ (α m j).re := hex.choose_spec
    have hsec := prop_6_1_beta_series_secant_lower hNm hkm hkN_m hA₀ (α m) hm_mean hm_bdd hvm.le j hj_re (x m) hx_ne hx_le1 hTN_16
    dsimp only at hsec
    change ‖α m j‖ * (1 + ((k m : ℝ) - ∑ i : Fin (k m), (x m i)⁻¹.re) / (N m : ℝ) - 16 * (T m) ^ 2 / (N m : ℝ) ^ 2) -
      C_v * v m / (N m : ℝ) - 3 * A₀ * (N m : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N m : ℝ)) ≤
      ((N m + k m + 1 : ℕ) : ℝ) *
        ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ at hsec
    have hα_eq : α_norm m = ‖α m j‖ := by dsimp [α_norm]; rw [dif_pos hex]
    have hI_eq : I_norm m = ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ := by
      dsimp [I_norm]; rw [dif_pos hex]
    rw [hα_eq, hI_eq]
    -- Bound `3 A₀ N exp(-N / (4 A₀²)) ≤ C_e exp(-c' N)`:
    have hCe_bound : 3 * A₀ * (N m : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N m : ℝ)) ≤ C_e * Real.exp (-c' * (N m : ℝ)) := by
      have hu : c' * (N m : ℝ) * Real.exp (-(c' * (N m : ℝ))) ≤ 1 := by
        have h1 : 1 + c' * (N m : ℝ) ≤ Real.exp (c' * (N m : ℝ)) := by linarith [Real.add_one_le_exp (c' * (N m : ℝ))]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      have hsp : Real.exp (-(1 / (4 * A₀ ^ 2)) * (N m : ℝ)) = Real.exp (-(c' * (N m : ℝ))) * Real.exp (-c' * (N m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [c']; ring
      rw [hsp]
      have hrew : 3 * A₀ * (N m : ℝ) * (Real.exp (-(c' * (N m : ℝ))) * Real.exp (-c' * (N m : ℝ))) =
          C_e * (c' * (N m : ℝ) * Real.exp (-(c' * (N m : ℝ)))) * Real.exp (-c' * (N m : ℝ)) := by
        dsimp [C_e, c']; field_simp [show A₀ ≠ 0 by positivity]; ring
      rw [hrew]
      have hCe_nn : 0 ≤ C_e := by dsimp [C_e]; positivity
      have h1 : C_e * (c' * (N m : ℝ) * Real.exp (-(c' * (N m : ℝ)))) ≤ C_e * 1 :=
        mul_le_mul_of_nonneg_left hu hCe_nn
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c' * (N m : ℝ))).le).trans_eq (by ring)
    have hgain_div : ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ) ≤
        ((k m : ℝ) - ∑ i : Fin (k m), (x m i)⁻¹.re) / (N m : ℝ) :=
      div_le_div_of_nonneg_right hgain hN_m.le
    have hstep1 : ‖α m j‖ * (1 + ((k m : ℝ) / 4 + (V m / (N m : ℝ)) * (Real.log (c * (N m : ℝ) * r m) - (k m : ℝ))) / (N m : ℝ) -
        16 * (T m) ^ 2 / (N m : ℝ) ^ 2) ≤
        ‖α m j‖ * (1 + ((k m : ℝ) - ∑ i : Fin (k m), (x m i)⁻¹.re) / (N m : ℝ) - 16 * (T m) ^ 2 / (N m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hgain_div]) (norm_nonneg (α m j))
    linarith [hstep1, hsec, hCe_bound]
  · -- `hweak`: `((N m + k m + 1 : ℕ) : ℝ) * I_norm m ≤ 1` from `hcrit_outer`!
    filter_upwards [hN_pos, hmean, hcrit_outer] with m hNm hm_mean hco
    have hex := exists_outer_re_ge_one (by omega) (α m) hm_mean
    set j := hex.choose
    have hj_ne : α m j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hex.choose_spec.trans (Complex.re_le_norm _)))
    have hβ_ne : (α m j)⁻¹ ≠ 0 := inv_ne_zero hj_ne
    have hco_j := hco j hj_ne
    have hfact_eq : factoredAntideriv (α m) (x m) (α m j)⁻¹ =
        (α m j)⁻¹ * ∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹) := by
      unfold factoredAntideriv
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun _ _ => by ring)
    rw [hfact_eq, norm_mul] at hco_j
    have hI_eq : I_norm m = ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ := by
      dsimp [I_norm]; rw [dif_pos hex]
    rw [hI_eq]
    have hβ_pos : 0 < ‖(α m j)⁻¹‖ := norm_pos_iff.mpr hβ_ne
    have hmul_le : ((N m + k m + 1 : ℕ) : ℝ) * ‖∫ t in (0 : ℝ)..1, outerProd (α m) ((t : ℂ) * (α m j)⁻¹) * innerProd (x m) ((t : ℂ) * (α m j)⁻¹)‖ * ‖(α m j)⁻¹‖ ≤ 1 * ‖(α m j)⁻¹‖ := by
      linarith
    exact le_of_mul_le_mul_right hmul_le hβ_pos

/-! ### Part 4: Section 6.2 `s`-Coordinate `σ(z) = b(z) + log(ν(z)/N)` & Univalent Inverse `z(s)` -/

/-- Outer logarithmic potential `b(z) = -∑_{l=1}^N log(1 - α_l z)`. -/
def outerLogB {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  -∑ l : Fin N, Complex.log (1 - α l * z)

/-- Derivative `ν(z) = b'(z) = ∑_{l=1}^N α_l / (1 - α_l z)`. -/
def outerNu {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ l : Fin N, α l / (1 - α l * z)

/-- The `s`-coordinate `σ(z) = b(z) + log(ν(z) / N)` on `B(0, 4 h₀)` (Section 6.2, line 787). -/
def sigmaCoord {N : ℕ} (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  outerLogB α z + Complex.log (outerNu α z / (N : ℂ))

set_option maxHeartbeats 1200000 in
/-- **Section 6.2 `s`-Coordinate Analytic & Univalence Properties (line 787):**
    For `N ≥ 8 A₀²`, `h₀ ≤ 1 / (64 A₀²)`, `‖α l‖ ≤ A₀`, `N⁻¹ ∑ α l = 1`, `v_c = N⁻¹ ∑ (α l - 1)²`
    with `‖v_c‖ ≤ 1 / 2`:
    - `σ(0) = 0`, `σ'(0) = N + 1 + v_c`, `B(z) = exp(-σ(z)) * (ν(z) / N)`,
    - `N / 2 ≤ ‖σ'(z)‖ ≤ 2 N` and `‖ν(z) / σ'(z) - 1‖ ≤ 8 A₀² / N` on `B(0, 4 h₀)`,
    - `σ` admits a univalent holomorphic inverse `zMap` on `B(0, 2 h₀ N)` with `zMap 0 = 0`,
      `σ(zMap s) = s`, `‖zMap s‖ ≤ (2 / N) ‖s‖`, `‖zMap s₁ - zMap s₂‖ ≤ (2 / N) ‖s₁ - s₂‖`, and
      `1 / (2 N) ≤ ‖deriv zMap s‖ ≤ 2 / N`. -/
theorem sigmaCoord_univalent_inverse {N : ℕ} {A₀ h₀ : ℝ}
    (hA₀ : 1 ≤ A₀) (hh₀_pos : 0 < h₀) (hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2))
    (hN_ge : 16 * A₀ ^ 2 ≤ (N : ℝ))
    (α : Fin N → ℂ) (hmean : ((N : ℂ)⁻¹) * ∑ l : Fin N, α l = 1) (hα_bdd : ∀ l, ‖α l‖ ≤ A₀)
    (hvc_le : ‖((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2‖ ≤ 1 / 2) :
    let vc : ℂ := ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l - 1) ^ 2
    sigmaCoord α 0 = 0 ∧
    deriv (sigmaCoord α) 0 = (N : ℂ) + 1 + vc ∧
    DifferentiableOn ℂ (sigmaCoord α) (Metric.ball 0 (4 * h₀)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀),
      outerProd α z = Complex.exp (-sigmaCoord α z) * (outerNu α z / (N : ℂ)) ∧
      (N : ℝ) / 2 ≤ ‖deriv (sigmaCoord α) z‖ ∧
      ‖deriv (sigmaCoord α) z‖ ≤ 2 * (N : ℝ) ∧
      ‖outerNu α z / deriv (sigmaCoord α) z - 1‖ ≤ 8 * A₀ ^ 2 / (N : ℝ)) ∧
    ∃ zMap : ℂ → ℂ,
      zMap 0 = 0 ∧
      DifferentiableOn ℂ zMap (Metric.ball 0 (2 * h₀ * (N : ℝ))) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
        zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
        sigmaCoord α (zMap s) = s ∧
        ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ ∧
        HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s ∧
        1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ ∧
        ‖deriv zMap s‖ ≤ 2 / (N : ℝ)) ∧
      (∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)),
        (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
        ‖zMap s₁ - zMap s₂‖ ≤ (2 / (N : ℝ)) * ‖s₁ - s₂‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), sigmaCoord α z ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)) →
        zMap (sigmaCoord α z) = z) := by
  intro vc
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hsum_α : ∑ l : Fin N, α l = (N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (N : ℂ) * w) hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  have hsum_α2 : ∑ l : Fin N, α l ^ 2 = (N : ℂ) * (1 + vc) := by
    have hexp : ∀ l : Fin N, (α l - 1) ^ 2 = α l ^ 2 - 2 * α l + 1 := fun _ => by ring
    have hvc_mul : ∑ l : Fin N, (α l - 1) ^ 2 = (N : ℂ) * vc := by dsimp [vc]; field_simp [hN_ne]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum_α] at hvc_mul
    linear_combination hvc_mul
  -- On `B(0, 4 h₀)`: `‖α l * z‖ < 1 / 16`, so `Re(1 - α l * z) > 15 / 16`!
  have hsmall : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ∀ l : Fin N, ‖α l * z‖ < 1 / 16 := by
    intro z hz l
    have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [norm_mul]
    calc ‖α l‖ * ‖z‖ ≤ A₀ * ‖z‖ := mul_le_mul_of_nonneg_right (hα_bdd l) (norm_nonneg z)
      _ < A₀ * (4 * h₀) := mul_lt_mul_of_pos_left hz4 (by positivity)
      _ ≤ A₀ * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
      _ = 1 / (16 * A₀) := by field_simp [show A₀ ≠ 0 by positivity]; ring
      _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hre_fac : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ∀ l : Fin N, 0 < (1 - α l * z).re := fun z hz l => by
    have h1 := Complex.re_le_norm (α l * z)
    simp only [Complex.sub_re, Complex.one_re]; linarith [hsmall z hz l]
  have hden_ge : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ∀ l : Fin N, (15 / 16 : ℝ) ≤ ‖1 - α l * z‖ := fun z hz l => by
    have h1 := norm_sub_norm_le (1 : ℂ) (α l * z); rw [norm_one] at h1; linarith [hsmall z hz l]
  -- Bounds on `ν(z) / N - 1` and `ν'(z) / N` on `B(0, 4 h₀)`:
  have hnu_sub1 : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖outerNu α z / (N : ℂ) - 1‖ ≤ 1 / 8 := by
    intro z hz
    have hz4 : ‖z‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hrew : outerNu α z / (N : ℂ) - 1 = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
      unfold outerNu
      calc (∑ l : Fin N, α l / (1 - α l * z)) / (N : ℂ) - 1
          = ((N : ℂ)⁻¹) * (∑ l : Fin N, α l / (1 - α l * z)) - ((N : ℂ)⁻¹) * ∑ l : Fin N, α l := by
            rw [div_eq_inv_mul, hmean]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l / (1 - α l * z) - α l) := by rw [← mul_sub, ← Finset.sum_sub_distrib]
        _ = ((N : ℂ)⁻¹) * ∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z) := by
            congr 1
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have hne : 1 - α l * z ≠ 0 := norm_pos_iff.mp (by linarith [hden_ge z hz l])
            field_simp [hne]; ring
    rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
    have hterm : ∀ l : Fin N, ‖(α l ^ 2 * z) / (1 - α l * z)‖ ≤ 1 / 8 := fun l => by
      rw [norm_div, norm_mul, norm_pow]
      have hnum : ‖α l‖ ^ 2 * ‖z‖ ≤ 1 / 16 := by
        calc ‖α l‖ ^ 2 * ‖z‖ ≤ A₀ ^ 2 * (4 * h₀) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hα_bdd l) 2) hz4.le (norm_nonneg z) (by positivity)
          _ ≤ A₀ ^ 2 * (4 * (1 / (64 * A₀ ^ 2))) := by gcongr
          _ = 1 / 16 := by field_simp [show A₀ ≠ 0 by positivity]; ring
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 15 / 16) (hden_ge z hz l)
      linarith
    calc (N : ℝ)⁻¹ * ‖∑ l : Fin N, (α l ^ 2 * z) / (1 - α l * z)‖
        ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => hterm l))) (inv_nonneg.mpr hN_pos.le)
      _ = 1 / 8 := by simp; field_simp [hN_pos.ne']
  have hnu_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), 0 < (outerNu α z / (N : ℂ)).re := fun z hz => by
    have h1 := Complex.abs_re_le_norm (outerNu α z / (N : ℂ) - 1)
    have h2 := (abs_le.mp (h1.trans (hnu_sub1 z hz))).1
    simp only [Complex.sub_re, Complex.one_re] at h2; linarith
  -- Derivatives of `b`, `ν`, and `σ` on `B(0, 4 h₀)`:
  have hb_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), HasDerivAt (outerLogB α) (outerNu α z) z := by
    intro z hz
    have ht : ∀ l : Fin N, HasDerivAt (fun w => Complex.log (1 - α l * w)) (-(α l) / (1 - α l * z)) z := fun l => by
      have h1 : HasDerivAt (fun w : ℂ => 1 - α l * w) (-α l) z :=
        (((hasDerivAt_id z).const_mul (α l)).const_sub (1 : ℂ)).congr_deriv (by ring)
      exact h1.clog (Or.inl (hre_fac z hz l))
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => ht l)).fun_neg
    refine hs.congr_deriv ?_
    unfold outerNu; simp_rw [neg_div, Finset.sum_neg_distrib, neg_neg]
  let nu' : ℂ → ℂ := fun z => ∑ l : Fin N, α l ^ 2 / (1 - α l * z) ^ 2
  have hnu_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), HasDerivAt (outerNu α) (nu' z) z := by
    intro z hz
    have ht : ∀ l : Fin N, HasDerivAt (fun w => α l / (1 - α l * w)) (α l ^ 2 / (1 - α l * z) ^ 2) z := fun l => by
      have hne : 1 - α l * z ≠ 0 := norm_pos_iff.mp (by linarith [hden_ge z hz l])
      have h1 : HasDerivAt (fun w : ℂ => 1 - α l * w) (-α l) z :=
        (((hasDerivAt_id z).const_mul (α l)).const_sub (1 : ℂ)).congr_deriv (by ring)
      have h2 := (hasDerivAt_const z (α l)).div h1 hne
      refine h2.congr_deriv ?_; field_simp [hne]; ring
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => ht l)
  have hσ_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀),
      HasDerivAt (sigmaCoord α) (outerNu α z + nu' z / outerNu α z) z := by
    intro z hz
    have hnu_ne : outerNu α z ≠ 0 := by
      intro h0; have := hnu_re_pos z hz; rw [h0, zero_div, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hlog_d := ((hnu_d z hz).div_const (N : ℂ)).clog (Or.inl (hnu_re_pos z hz))
    have hsum := (hb_d z hz).add hlog_d
    refine hsum.congr_deriv ?_
    field_simp [hN_ne, hnu_ne]
  have hσ0 : sigmaCoord α 0 = 0 := by
    unfold sigmaCoord outerLogB outerNu
    simp [hsum_α, div_self hN_ne]
  have hσ'_0 : deriv (sigmaCoord α) 0 = (N : ℂ) + 1 + vc := by
    rw [(hσ_d 0 (Metric.mem_ball_self (by positivity))).deriv]
    have hnu0 : outerNu α 0 = (N : ℂ) := by simp [outerNu, hsum_α]
    have hnu'0 : nu' 0 = (N : ℂ) * (1 + vc) := by simp [nu', hsum_α2]
    rw [hnu0, hnu'0]; field_simp [hN_ne]; ring
  -- Bound `‖nu' z / outerNu α z‖ ≤ 2 A₀²` and `‖deriv (sigmaCoord α) z / (N : ℂ) - 1‖ ≤ 1 / 4` on `B(0, 4 h₀)`!
  have hnu'_ratio : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖nu' z / outerNu α z‖ ≤ 2 * A₀ ^ 2 := by
    intro z hz
    have hnu_ge : (7 / 8 : ℝ) * (N : ℝ) ≤ ‖outerNu α z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (outerNu α z / (N : ℂ))
      rw [norm_one, norm_sub_rev, norm_div, Complex.norm_natCast] at h1
      have h2 : (7 / 8 : ℝ) ≤ ‖outerNu α z‖ / (N : ℝ) := by linarith [hnu_sub1 z hz]
      exact (le_div_iff₀ hN_pos).mp h2
    have hnu'_le : ‖nu' z‖ ≤ (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 := by
      dsimp [nu']
      calc ‖∑ l : Fin N, α l ^ 2 / (1 - α l * z) ^ 2‖
          ≤ ∑ l : Fin N, ‖α l ^ 2 / (1 - α l * z) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ _l : Fin N, ((256 / 225 : ℝ) * A₀ ^ 2) := by
            refine Finset.sum_le_sum (fun l _ => ?_)
            rw [norm_div, norm_pow, norm_pow]
            have hnum : ‖α l‖ ^ 2 ≤ A₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hα_bdd l) 2
            have hden : (225 / 256 : ℝ) ≤ ‖1 - α l * z‖ ^ 2 := by
              have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 15 / 16) (hden_ge z hz l) 2
              norm_num at h; exact h
            have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 225 / 256) hden
            have hrew : A₀ ^ 2 / (225 / 256 : ℝ) = (256 / 225 : ℝ) * A₀ ^ 2 := by ring
            linarith
        _ = (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 := by simp; ring
    rw [norm_div]
    have hdiv := div_le_div₀ (by positivity) hnu'_le (by positivity) hnu_ge
    have hcalc : (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 / ((7 / 8 : ℝ) * (N : ℝ)) ≤ 2 * A₀ ^ 2 := by
      have hsimp : (256 / 225 : ℝ) * (N : ℝ) * A₀ ^ 2 / ((7 / 8 : ℝ) * (N : ℝ)) = (2048 / 1575 : ℝ) * A₀ ^ 2 := by
        field_simp [hN_pos.ne']; ring
      rw [hsimp]; nlinarith [sq_nonneg A₀]
    exact hdiv.trans hcalc
  have hσ'_scaled : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖deriv (sigmaCoord α) z / (N : ℂ) - 1‖ ≤ 1 / 4 := by
    intro z hz
    rw [(hσ_d z hz).deriv, add_div]
    have hrew : outerNu α z / (N : ℂ) + nu' z / outerNu α z / (N : ℂ) - 1 =
        (outerNu α z / (N : ℂ) - 1) + (nu' z / outerNu α z) / (N : ℂ) := by ring
    rw [hrew]
    have h2 : ‖(nu' z / outerNu α z) / (N : ℂ)‖ ≤ 1 / 8 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (hnu'_ratio z hz) hN_pos.le).trans
        ((div_le_iff₀ hN_pos).mpr (by linarith))
    exact (norm_add_le _ _).trans (by linarith [hnu_sub1 z hz])
  have hσ'_bounds : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀),
      (N : ℝ) / 2 ≤ ‖deriv (sigmaCoord α) z‖ ∧
      ‖deriv (sigmaCoord α) z‖ ≤ 2 * (N : ℝ) ∧
      ‖outerNu α z / deriv (sigmaCoord α) z - 1‖ ≤ 8 * A₀ ^ 2 / (N : ℝ) := by
    intro z hz
    have hs := hσ'_scaled z hz
    have hlo : (3 / 4 : ℝ) * (N : ℝ) ≤ ‖deriv (sigmaCoord α) z‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (deriv (sigmaCoord α) z / (N : ℂ))
      rw [norm_one, norm_sub_rev, norm_div, Complex.norm_natCast] at h1
      exact (le_div_iff₀ hN_pos).mp (by linarith)
    have hhi : ‖deriv (sigmaCoord α) z‖ ≤ (5 / 4 : ℝ) * (N : ℝ) := by
      have h1 := norm_sub_norm_le (deriv (sigmaCoord α) z / (N : ℂ)) 1
      rw [norm_one, norm_div, Complex.norm_natCast] at h1
      exact (div_le_iff₀ hN_pos).mp (by linarith)
    have hσ'_ne : deriv (sigmaCoord α) z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hrat : ‖outerNu α z / deriv (sigmaCoord α) z - 1‖ ≤ 8 * A₀ ^ 2 / (N : ℝ) := by
      have hrew : outerNu α z / deriv (sigmaCoord α) z - 1 =
          -(nu' z / outerNu α z) / deriv (sigmaCoord α) z := by
        have hd := (hσ_d z hz).deriv
        field_simp [hσ'_ne]; rw [hd]; ring
      rw [hrew, norm_div, norm_neg]
      have hdiv := div_le_div₀ (by positivity) (hnu'_ratio z hz) (by positivity : (0 : ℝ) < (N : ℝ) / 2)
        (by linarith : (N : ℝ) / 2 ≤ ‖deriv (sigmaCoord α) z‖)
      have hsimp : 2 * A₀ ^ 2 / ((N : ℝ) / 2) = 4 * A₀ ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      have hnn : 0 ≤ A₀ ^ 2 / (N : ℝ) := by positivity
      have h48 : 8 * A₀ ^ 2 / (N : ℝ) - 4 * A₀ ^ 2 / (N : ℝ) = 4 * (A₀ ^ 2 / (N : ℝ)) := by ring
      linarith
    exact ⟨by linarith, by linarith, hrat⟩
  -- Apply `holomorphic_quantitative_inverse` to `f(z) := sigmaCoord α z / (N : ℂ)` on `B(0, 4 h₀)`!
  let f : ℂ → ℂ := fun z => sigmaCoord α z / (N : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (4 * h₀)) := fun z hz =>
    ((hσ_d z hz).div_const (N : ℂ)).differentiableAt.differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [f, hσ0]
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) (4 * h₀), ‖deriv f z - 1‖ ≤ 1 / 2 := fun z hz => by
    have hd : deriv f z = deriv (sigmaCoord α) z / (N : ℂ) := by
      rw [((hσ_d z hz).div_const (N : ℂ)).deriv, (hσ_d z hz).deriv]
    rw [hd]; exact (hσ'_scaled z hz).trans (by norm_num)
  obtain ⟨_, ψ, hψ0, hψ_diff, hψ_prop, hψ_bilip, hψ_left⟩ :=
    holomorphic_quantitative_inverse (by positivity : 0 < 4 * h₀) hf_diff hf0 hf_d
  -- Set `zMap s := ψ (s / (N : ℂ))` on `B(0, 2 h₀ N)`!
  let zMap : ℂ → ℂ := fun s => ψ (s / (N : ℂ))
  have hs_div : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (N : ℝ)), s / (N : ℂ) ∈ Metric.ball (0 : ℂ) (4 * h₀ / 2) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs ⊢
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hN_pos]
    linarith
  refine ⟨hσ0, hσ'_0, fun z hz => (hσ_d z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_,
    zMap, by simp [zMap, hψ0], ?_, ?_, ?_, ?_⟩
  · -- `outerProd α z = exp(-σ z) * (ν z / N)` + bounds!
    refine ⟨?_, hσ'_bounds z hz⟩
    unfold sigmaCoord outerLogB outerProd
    rw [neg_add, Complex.exp_add, neg_neg, Complex.exp_sum, Complex.exp_neg]
    have hprod_eq : ∏ l : Fin N, Complex.exp (Complex.log (1 - α l * z)) = ∏ l : Fin N, (1 - α l * z) :=
      Finset.prod_congr rfl (fun l _ => Complex.exp_log (norm_pos_iff.mp (by linarith [hden_ge z hz l])))
    have hnu_ne : outerNu α z / (N : ℂ) ≠ 0 := by
      intro h0; have := hnu_re_pos z hz; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    rw [hprod_eq, Complex.exp_log hnu_ne, mul_assoc, inv_mul_cancel₀ hnu_ne, mul_one]
  · intro s hs
    exact ((hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hs_div s hs))).comp s
      (differentiableAt_id.div_const (N : ℂ))).differentiableWithinAt
  · intro s hs
    have hp := hψ_prop (s / (N : ℂ)) (hs_div s hs)
    have hσ_eq : sigmaCoord α (zMap s) = s := by
      have h1 : f (zMap s) = s / (N : ℂ) := hp.2.1
      dsimp [f] at h1
      exact (div_left_inj' hN_ne).mp h1
    have hnorm : ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖ := by
      have h1 := hp.2.2.1
      rw [norm_div, Complex.norm_natCast] at h1
      have hrew : 2 * (‖s‖ / (N : ℝ)) = (2 / (N : ℝ)) * ‖s‖ := by ring
      linarith
    have hhd : HasDerivAt zMap ((deriv (sigmaCoord α) (zMap s))⁻¹) s := by
      have h1 := hp.2.2.2.1.comp s ((hasDerivAt_id s).div_const (N : ℂ))
      have hfd_eq : deriv f (zMap s) = deriv (sigmaCoord α) (zMap s) / (N : ℂ) := by
        rw [((hσ_d (zMap s) hp.1).div_const (N : ℂ)).deriv, (hσ_d (zMap s) hp.1).deriv]
      have hσ'_ne : deriv (sigmaCoord α) (zMap s) ≠ 0 :=
        norm_pos_iff.mp (by linarith [(hσ'_bounds (zMap s) hp.1).1])
      refine h1.congr_deriv ?_
      rw [hfd_eq]; field_simp [hN_ne, hσ'_ne]
    have hbd := hσ'_bounds (zMap s) hp.1
    have hd_lo : 1 / (2 * (N : ℝ)) ≤ ‖deriv zMap s‖ := by
      rw [hhd.deriv, norm_inv, one_div]
      exact inv_anti₀ (by linarith [hbd.1]) hbd.2.1
    have hd_hi : ‖deriv zMap s‖ ≤ 2 / (N : ℝ) := by
      rw [hhd.deriv, norm_inv]
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) / 2) hbd.1
      have h2 : ((N : ℝ) / 2)⁻¹ = 2 / (N : ℝ) := by field_simp [hN_pos.ne']
      linarith
    exact ⟨hp.1, hσ_eq, hnorm, hhd, hd_lo, hd_hi⟩
  · intro s₁ h₁ s₂ h₂
    have hb := hψ_bilip (s₁ / (N : ℂ)) (hs_div s₁ h₁) (s₂ / (N : ℂ)) (hs_div s₂ h₂)
    rw [← sub_div, norm_div, Complex.norm_natCast] at hb
    constructor
    · have h1 : (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ ≤ (2 / 3 : ℝ) * (‖s₁ - s₂‖ / (N : ℝ)) := by
        have hrew1 : (1 / (2 * (N : ℝ))) * ‖s₁ - s₂‖ = (1 / 2 : ℝ) * (‖s₁ - s₂‖ / (N : ℝ)) := by ring
        rw [hrew1]; nlinarith [div_nonneg (norm_nonneg (s₁ - s₂)) hN_pos.le]
      exact h1.trans hb.1
    · have hrew2 : 2 * (‖s₁ - s₂‖ / (N : ℝ)) = (2 / (N : ℝ)) * ‖s₁ - s₂‖ := by ring
      linarith [hb.2]
  · intro z hz hσz
    exact hψ_left z hz (hs_div (sigmaCoord α z) hσz)







/-! ### Part 5: Lemma 6.2(a) & Lemma 6.2(b) — `F(s)` Integral Formula, `ℒ` Bounds & Right-Cone Asymptotics -/

/-- Distance in `z`-scale magnified by `N`: `D_i(s) = N ‖z(s) - x_i‖`. -/
def siteDistD (N : ℕ) (zMap : ℂ → ℂ) (x_i s : ℂ) : ℝ :=
  (N : ℝ) * ‖zMap s - x_i‖


end DualSmale.Proofs
end
end

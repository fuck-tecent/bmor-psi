import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1Core

/-!
Layer 2D Part 4A (`BfiS1Case2ACore`):
Pure-linear Case 2A (`X^(3/7) ≤ K₁ ≤ X^(49/100)`) Kuznetsov exponent lemma `case2A_kuz_log_core`
and concrete Case 2A `ξ`-integrated Kuznetsov shell bound `case2A_kuz_shell_bound`
(via `s1_nonzero_kuz_shell_bi_or_rb_dvd` with `g_tot = d_1 * g₁ * g₂`, `d_f = d_1 * e_s`,
`C_arg = K₁ / d_1`, `r_f p = g₁ * u₁ * u₂`, `s_f p = d_1 * g₂ * v₁ * v₂`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-! ### 1. Pure-linear Case 2A Kuznetsov exponent lemma (`case2A_kuz_log_core`) -/

set_option maxHeartbeats 2400000 in
/-- Pure real-linear log-space exponent proof for Case 2A (`X^(3/7) ≤ K₁ ≤ X^(49/100)`):
proves `lXref ≤ -(1/4) * lX`, all 5 `bi` monomials `≤ l_budget - ε * lX`,
and all 7 `rb` monomials `≤ l_budget - ε * lX`! -/
theorem case2A_kuz_log_core
    {ε lX L_pad lm ln ld lr lg ld0 lg1 lg2 ld1 les lvf lFeff lU0 lR0 lS0 lH lJ lN0 : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (hlX : 0 < lX) (hLp_nn : 0 ≤ L_pad) (hLp_le : 500 * L_pad ≤ ε * lX)
    (hn_lo : (3 / 7 : ℝ) * lX ≤ ln) (hn_hi : ln ≤ (49 / 100 : ℝ) * lX)
    (hmn_lo : (1 - ε / 40) * lX ≤ lm + ln) (hmn_hi : lm + ln ≤ lX)
    (hd_nn : 0 ≤ ld) (hd_hi : ld ≤ ln - (ε / 10) * lX)
    (hr_nn : 0 ≤ lr) (hr_hi : lr ≤ L_pad + (4 / 7 - 9 * ε / 10) * lX - ln)
    (hdr_lo : (1 / 2 - ε / 5) * lX ≤ ld + lr) (hdr_hi : ld + lr ≤ L_pad + (4 / 7 - ε) * lX)
    (hg_nn : 0 ≤ lg) (hg_hi : lg ≤ L_pad + lr) (hdg_hi : ld + lg ≤ ln)
    (hd0_nn : 0 ≤ ld0) (hd0_F : ld0 ≤ ln - ld - lg) (hd0_R : ld0 ≤ L_pad + lr - lg)
    (hg1_nn : 0 ≤ lg1) (hg1_R : lg1 ≤ L_pad + lr - lg)
    (hg2_nn : 0 ≤ lg2) (hg2_R : lg2 ≤ L_pad + lr - lg - ld0)
    (hd1_nn : 0 ≤ ld1) (hes_nn : 0 ≤ les) (hvf_nn : 0 ≤ lvf) (hFeff_nn : 0 ≤ lFeff)
    (hF_tot : ld1 + les + lvf + lFeff ≤ L_pad + ln - ld - lg - ld0)
    (hes_S0 : les ≤ L_pad + 2 * lr - 2 * lg - 2 * ld0 - lg2)
    (hU0_nn : 0 ≤ lU0)
    (hU0_lo : 2 * lr - 2 * lg - ld0 - lg1 - lg2 - L_pad ≤ lU0)
    (hU0_hi : lU0 ≤ 2 * lr - 2 * lg - ld0 - lg1 - lg2 + L_pad)
    (hR0_nn : 0 ≤ lR0)
    (hR0_lo : 2 * lr - 2 * lg - lg1 - L_pad ≤ lR0)
    (hR0_hi : lR0 ≤ 2 * lr - 2 * lg - lg1 + L_pad)
    (hS0_nn : 0 ≤ lS0)
    (hS0_lo : ld1 + 2 * lr - 2 * lg - 2 * ld0 - lg2 - L_pad ≤ lS0)
    (hS0_hi : lS0 ≤ ld1 + 2 * lr - 2 * lg - 2 * ld0 - lg2 + L_pad)
    (hH_nn : 0 ≤ lH) (hH_hi : lH ≤ L_pad + ld + 2 * lr - lg - lm + (ε / 200) * lX)
    (hJ_nn : 0 ≤ lJ) (hJ_hi : lJ ≤ L_pad + 2 * lr - 2 * lg - 2 * ld0 - lg2 + (ε / 200) * lX)
    (hN0_nn : 0 ≤ lN0) (hN0_hi : lN0 ≤ L_pad + lU0 + lH) :
    let lQ : ℝ := ld1 + lg1 + lg2 + 2 * lU0
    let lC : ℝ := ln - ld1
    let ldf : ℝ := ld1 + les
    let lMtot : ℝ := ldf + lFeff + lJ
    let lNtot : ℝ := lvf + lN0
    let lXref : ℝ := (1 / 2 : ℝ) * (lMtot + lNtot) - lS0 - lC - (1 / 2 : ℝ) * lR0 + 2 * L_pad
    let lZ : ℝ := 2 * lS0 + 2 * lC + lR0 - lMtot - lNtot + 4 * L_pad
    let lT1p : ℝ := 2 * max lU0 lH + 2 * lH
    let lT1n : ℝ := 2 * max lU0 lH + lH + lN0 - lU0
    let lT2 : ℝ := 2 * max lU0 lH + lN0 - lQ
    let l_ext : ℝ := ln + (1 / 2 : ℝ) * lR0 + 10 * L_pad + (ε / 100) * lX
    let l_budget : ℝ := 2 * ln + 4 * lr - 3 * lg - ld0 - lg1 - lg2 - ld1 - les
    lXref ≤ -(1 / 4 : ℝ) * lX ∧
    ((lH ≤ lU0 + L_pad ∧ ldf + lFeff ≤ lQ ∧ lMtot ≤ lQ ∧ 3 * (ldf + lFeff) + lJ ≤ 2 * lQ) →
      let base := l_ext + (1 / 4 : ℝ) * lvf + (1 / 2 : ℝ) * (lQ - ldf + lFeff + lJ)
      let lZ1 := lZ + ldf + lFeff - lQ
      base + (1 / 2 : ℝ) * lT1p ≤ l_budget - ε * lX ∧
      base + (1 / 2 : ℝ) * lT2 ≤ l_budget - ε * lX ∧
      base + (1 / 4 : ℝ) * lZ1 - (1 / 4 : ℝ) * lQ + (1 / 2 : ℝ) * lT1n ≤ l_budget - ε * lX ∧
      base + (1 / 4 : ℝ) * lZ1 + (1 / 4 : ℝ) * lT1n + (1 / 4 : ℝ) * lT2 ≤ l_budget - ε * lX ∧
      base + (1 / 4 : ℝ) * lZ1 + (1 / 2 : ℝ) * lT2 ≤ l_budget - ε * lX) ∧
    ((lU0 < lH ∨ lQ - L_pad < ldf + lFeff ∨ lQ < lMtot ∨ 2 * lQ - (ε / 1000) * lX < 3 * (ldf + lFeff) + lJ) →
      let base := l_ext + (1 / 4 : ℝ) * lvf + max 0 (lMtot - lQ) + lU0 + (1 / 2 : ℝ) * (lFeff + lJ)
      base + (1 / 2 : ℝ) * lT1p ≤ l_budget - ε * lX ∧
      base + (1 / 2 : ℝ) * lT2 ≤ l_budget - ε * lX ∧
      base + (1 / 4 : ℝ) * lZ - (1 / 4 : ℝ) * lQ + (1 / 2 : ℝ) * lT1n ≤ l_budget - ε * lX ∧
      base + (1 / 4 : ℝ) * lZ + (1 / 4 : ℝ) * lT1n + (1 / 4 : ℝ) * lT2 ≤ l_budget - ε * lX ∧
      base + (1 / 4 : ℝ) * lZ + (1 / 2 : ℝ) * lT2 ≤ l_budget - ε * lX ∧
      base + max 0 (lN0 - lQ) + (1 / 2 : ℝ) * lT1p ≤ l_budget - ε * lX ∧
      base + max 0 (lN0 - lQ) + (1 / 2 : ℝ) * lT2 ≤ l_budget - ε * lX) := by
  intro lQ lC ldf lMtot lNtot lXref lZ lT1p lT1n lT2 l_ext l_budget
  have hεX : 0 < ε * lX := mul_pos hε hlX
  have hεX_le : ε * lX ≤ (1 / 100 : ℝ) * lX := mul_le_mul_of_nonneg_right hε_le hlX.le
  have hXref_le : lXref ≤ -(1 / 4 : ℝ) * lX := by
    unfold lXref lMtot lNtot ldf lC
    linarith only [hmn_lo, hF_tot, hJ_hi, hN0_hi, hH_hi, hU0_hi, hR0_lo, hS0_lo, hLp_le, hεX, hεX_le]
  refine ⟨hXref_le, ?_, ?_⟩
  · rintro ⟨hHU, hF_Q, hM_Q, hcube_Q⟩
    intro base lZ1
    have hmax_le : max lU0 lH ≤ lU0 + L_pad := max_le (by linarith only [hLp_nn]) hHU
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold base l_ext lQ ldf lT1p l_budget
      linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
        hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
        hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
        hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
        hH_nn, hH_hi, hJ_nn, hJ_hi, hmax_le, hLp_nn, hLp_le, hεX, hεX_le]
    · unfold base l_ext lQ ldf lT2 l_budget
      linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
        hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
        hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
        hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
        hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi, hmax_le, hLp_nn, hLp_le, hεX, hεX_le]
    · unfold base l_ext lZ1 lZ lQ lC ldf lMtot lNtot lT1n l_budget
      linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
        hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
        hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
        hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
        hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi, hmax_le, hLp_nn, hLp_le, hεX, hεX_le]
    · unfold base l_ext lZ1 lZ lQ lC ldf lMtot lNtot lT1n lT2 l_budget
      linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
        hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
        hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
        hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
        hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi, hmax_le, hLp_nn, hLp_le, hεX, hεX_le]
    · unfold base l_ext lZ1 lZ lQ lC ldf lMtot lNtot lT2 l_budget
      linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
        hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
        hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
        hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
        hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi, hmax_le, hLp_nn, hLp_le, hεX, hεX_le]
  · intro hnot_bil base
    have hsolve (hcond : lU0 < lH ∨ lQ - L_pad < ldf + lFeff ∨ lQ < lMtot ∨
          2 * lQ - (ε / 1000) * lX < 3 * (ldf + lFeff) + lJ)
        {mUH mM mN : ℝ}
        (hmUH : (mUH = lU0 ∧ lH ≤ lU0) ∨ (mUH = lH ∧ lU0 ≤ lH))
        (hmM : (mM = 0 ∧ lMtot ≤ lQ) ∨ (mM = lMtot - lQ ∧ lQ ≤ lMtot))
        (hmN : (mN = 0 ∧ lN0 ≤ lQ) ∨ (mN = lN0 - lQ ∧ lQ ≤ lN0)) :
        let b0 := l_ext + (1 / 4 : ℝ) * lvf + mM + lU0 + (1 / 2 : ℝ) * (lFeff + lJ)
        let t1p := 2 * mUH + 2 * lH
        let t1n := 2 * mUH + lH + lN0 - lU0
        let t2 := 2 * mUH + lN0 - lQ
        b0 + (1 / 2 : ℝ) * t1p ≤ l_budget - ε * lX ∧
        b0 + (1 / 2 : ℝ) * t2 ≤ l_budget - ε * lX ∧
        b0 + (1 / 4 : ℝ) * lZ - (1 / 4 : ℝ) * lQ + (1 / 2 : ℝ) * t1n ≤ l_budget - ε * lX ∧
        b0 + (1 / 4 : ℝ) * lZ + (1 / 4 : ℝ) * t1n + (1 / 4 : ℝ) * t2 ≤ l_budget - ε * lX ∧
        b0 + (1 / 4 : ℝ) * lZ + (1 / 2 : ℝ) * t2 ≤ l_budget - ε * lX ∧
        b0 + mN + (1 / 2 : ℝ) * t1p ≤ l_budget - ε * lX ∧
        b0 + mN + (1 / 2 : ℝ) * t2 ≤ l_budget - ε * lX := by
      intro b0 t1p t1n t2
      rcases hcond with hc | hc | hc | hc
      · rcases hmUH with ⟨rfl, hUH⟩ | ⟨rfl, hUH⟩ <;>
        rcases hmM with ⟨rfl, hMQ⟩ | ⟨rfl, hMQ⟩ <;>
        rcases hmN with ⟨rfl, hNQ⟩ | ⟨rfl, hNQ⟩ <;>
        unfold b0 t1p t1n t2 l_ext lZ lQ lC ldf lMtot lNtot l_budget at * <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
          hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
          hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
          hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
          hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi,
          hUH, hMQ, hNQ, hc, hLp_nn, hLp_le, hεX, hεX_le]
      · rcases hmUH with ⟨rfl, hUH⟩ | ⟨rfl, hUH⟩ <;>
        rcases hmM with ⟨rfl, hMQ⟩ | ⟨rfl, hMQ⟩ <;>
        rcases hmN with ⟨rfl, hNQ⟩ | ⟨rfl, hNQ⟩ <;>
        unfold b0 t1p t1n t2 l_ext lZ lQ lC ldf lMtot lNtot l_budget at * <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
          hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
          hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
          hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
          hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi,
          hUH, hMQ, hNQ, hc, hLp_nn, hLp_le, hεX, hεX_le]
      · rcases hmUH with ⟨rfl, hUH⟩ | ⟨rfl, hUH⟩ <;>
        rcases hmM with ⟨rfl, hMQ⟩ | ⟨rfl, hMQ⟩ <;>
        rcases hmN with ⟨rfl, hNQ⟩ | ⟨rfl, hNQ⟩ <;>
        unfold b0 t1p t1n t2 l_ext lZ lQ lC ldf lMtot lNtot l_budget at * <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
          hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
          hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
          hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
          hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi,
          hUH, hMQ, hNQ, hc, hLp_nn, hLp_le, hεX, hεX_le]
      · rcases hmUH with ⟨rfl, hUH⟩ | ⟨rfl, hUH⟩ <;>
        rcases hmM with ⟨rfl, hMQ⟩ | ⟨rfl, hMQ⟩ <;>
        rcases hmN with ⟨rfl, hNQ⟩ | ⟨rfl, hNQ⟩ <;>
        unfold b0 t1p t1n t2 l_ext lZ lQ lC ldf lMtot lNtot l_budget at * <;>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hn_lo, hn_hi, hmn_lo, hd_nn, hd_hi, hr_nn, hr_hi, hdr_lo, hdr_hi,
          hg_nn, hg_hi, hdg_hi, hd0_nn, hd0_F, hd0_R, hg1_nn, hg1_R, hg2_nn, hg2_R,
          hd1_nn, hes_nn, hvf_nn, hFeff_nn, hF_tot, hes_S0,
          hU0_nn, hU0_lo, hU0_hi, hR0_lo, hR0_hi, hS0_lo, hS0_hi,
          hH_nn, hH_hi, hJ_nn, hJ_hi, hN0_nn, hN0_hi,
          hUH, hMQ, hNQ, hc, hLp_nn, hLp_le, hεX, hεX_le]
    have hmUH : (max lU0 lH = lU0 ∧ lH ≤ lU0) ∨ (max lU0 lH = lH ∧ lU0 ≤ lH) := by
      by_cases h : lH ≤ lU0
      · exact Or.inl ⟨max_eq_left h, h⟩
      · push Not at h; exact Or.inr ⟨max_eq_right h.le, h.le⟩
    have hmM : (max 0 (lMtot - lQ) = 0 ∧ lMtot ≤ lQ) ∨ (max 0 (lMtot - lQ) = lMtot - lQ ∧ lQ ≤ lMtot) := by
      by_cases h : lMtot ≤ lQ
      · exact Or.inl ⟨max_eq_left (by linarith only [h]), h⟩
      · push Not at h; exact Or.inr ⟨max_eq_right (by linarith only [h]), h.le⟩
    have hmN : (max 0 (lN0 - lQ) = 0 ∧ lN0 ≤ lQ) ∨ (max 0 (lN0 - lQ) = lN0 - lQ ∧ lQ ≤ lN0) := by
      by_cases h : lN0 ≤ lQ
      · exact Or.inl ⟨max_eq_left (by linarith only [h]), h⟩
      · push Not at h; exact Or.inr ⟨max_eq_right (by linarith only [h]), h.le⟩
    exact hsolve hnot_bil hmUH hmM hmN

/-! ### 2. Concrete Case 2A `ξ`-integrated Kuznetsov shell bound (`case2A_kuz_shell_bound`) -/

set_option maxHeartbeats 1600000 in
/-- Concrete Case 2A shell bound combining `s1_nonzero_kuz_shell_bi_or_rb_dvd` + `case2A_kuz_log_core`!
Bounds `((K₁ : ℝ) * Real.sqrt (16 * R₀)) * ‖∫ ξ, ...‖` directly by
`C_c2a * Kw² * (K₁² R₁⁴ / (g³ d₀ g₁ g₂ d₁ e_s)) * X^(-ε/2)`! -/
theorem case2A_kuz_shell_bound {a : ℤ} {ε : ℝ} (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_c2a X₀ : ℝ), 0 < C_c2a ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((3 : ℝ) / 7) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 100) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (g d₀ g₁ g₂ d₁ e_s v_a v_f a_odd U₀ k_j : ℕ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₁ → Odd g₁ → (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ g₂ → Odd g₂ → (g₂ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
          1 ≤ d₁ → Odd d₁ → 1 ≤ e_s → Odd e_s →
          (e_s : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) →
          1 ≤ a_odd → a_odd ≤ a.natAbs → (2 : ℕ) ^ v_a * a_odd = a.natAbs →
          1 ≤ U₀ →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (U₀ : ℝ) →
          (U₀ : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) →
        ∀ (R₀ S₀ F' B N₀ y_j Kw : ℝ),
          1 ≤ R₀ →
          (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (g₁ : ℝ)) ≤ R₀ →
          R₀ ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (g₁ : ℝ)) →
          1 ≤ S₀ →
          (d₁ : ℝ) * (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ S₀ →
          S₀ ≤ 16 * (d₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) →
          1 ≤ F' → ((d₁ * e_s : ℕ) : ℝ) ≤ 2 * F' →
          (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          ((2 : ℝ) ^ k_j) ≤ 128 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          1 ≤ N₀ → N₀ ≤ 16 * (a_odd : ℝ) * B * (U₀ : ℝ) → 0 ≤ Kw →
        ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
          (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
            Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
            r_f p * s_f p = (d₁ * g₁ * g₂) * p.1 * p.2 ∧
            R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
            S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
          (∀ p ∈ Pairs, d₁ * e_s ∣ (d₁ * g₁ * g₂) * p.1 * p.2) →
        ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
        ∀ (w_p : ℝ → (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, Continuous (fun ξ => w_p ξ p)) →
          (∀ ξ, ∀ p ∈ Pairs, ‖w_p ξ p‖ ≤ 1) →
        ∀ (W₁ W₂ : ℝ → ℂ),
          ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_j : ℝ := (2 : ℝ) ^ k_j
        let C_arg : ℝ := (K₁ : ℝ) / (d₁ : ℝ)
        ((K₁ : ℝ) * Real.sqrt (16 * R₀)) *
          ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
            (∑ p ∈ Pairs, w_p ξ p *
              ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
              ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
                dispPhiTightS (((d₁ * e_s * f : ℕ) : ℝ) / F') *
                (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
                bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 a_odd p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) ((d₁ * e_s) * f * j) (2 ^ (v_a + v_f) * n))‖ ≤
          C_c2a * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) /
              ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) * (d₁ : ℝ) * (e_s : ℝ))) *
            (X : ℝ) ^ (-(ε / 2)) := by
  let δ : ℝ := ε / 2000
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C_sh, hCsh_pos, hSh⟩ := s1_nonzero_kuz_shell_bi_or_rb_dvd hδ
  have ha_pos : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  let L_pad : ℝ := Real.log (1024 * (a.natAbs : ℝ) + 1024)
  have hLp_ge1 : 4 ≤ L_pad := by
    have h1 : Real.exp 4 ≤ 1024 * (a.natAbs : ℝ) + 1024 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have he4 : Real.exp 4 ≤ 81 := by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
          _ = 81 := by norm_num
      have : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
      linarith only [he4, this]
    dsimp only [L_pad]
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) h1
  have hLp_nn : 0 ≤ L_pad := by linarith only [hLp_ge1]
  have hev_log : ∀ᶠ x : ℝ in atTop, 1000 * (Real.log x) ^ 3 ≤ x ^ (ε / 500) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show 0 < ε / 500 by positivity)).bound (show (0 : ℝ) < 1 / 1000 by norm_num)
    filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hx2
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx2
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_le_exp (2 : ℝ)])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlognn 3), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hx
    linarith only [hx]
  obtain ⟨X_log, hXlog⟩ := Filter.eventually_atTop.mp hev_log
  let X₀ : ℝ := max (Real.exp 2000) (max X_log (Real.exp (2000 * L_pad / ε)))
  let C_c2a : ℝ := 1000000 * C_sh * ((a.natAbs : ℝ) ^ 3 + 1)
  refine ⟨C_c2a, X₀, by positivity, le_max_left _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ g₁ g₂ d₁ e_s v_a v_f a_odd U₀ k_j hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R
    hg2_1 hg2_odd hg2R hd1_1 hd1_odd hes1 hes_odd hes_S0
    haodd1 haodd_le hva_eq hU1 hU_lo hU_hi
    R₀ S₀ F' B N₀ y_j Kw hR₀1 hR₀_lo hR₀_hi hS₀1 hS₀_lo hS₀_hi
    hF' hdf_F hvF hB1 hB_hi hMj_hi hN1 hN2 hKw
    Pairs r_f s_f hPairs hdvd εp hεp w_p hwp_cont hwp W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd M_j C_arg
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  set lX : ℝ := Real.log (X : ℝ)
  have hlX_2000 : 2000 ≤ lX := by
    dsimp only [lX]; rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlX_pos : 0 < lX := by linarith only [hlX_2000]
  have hLp_le : 500 * L_pad ≤ ε * lX := by
    have h1 : 2000 * L_pad / ε ≤ lX := by
      dsimp only [lX]; rw [← Real.log_exp (2000 * L_pad / ε)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
    have h2 : 2000 * L_pad ≤ ε * lX := by
      have := (div_le_iff₀ hε).mp h1; linarith only [this]
    linarith only [h2, hLp_nn]
  have hlog3_le : 1000 * lX ^ 3 ≤ (X : ℝ) ^ (ε / 500) :=
    hXlog (X : ℝ) ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
  have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by positivity
  have hg2_pos : (0 : ℝ) < (g₂ : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by positivity
  have hes_pos : (0 : ℝ) < (e_s : ℝ) := by positivity
  have hU_pos : (0 : ℝ) < (U₀ : ℝ) := by positivity
  have hR₀_pos : 0 < R₀ := by linarith only [hR₀1]
  have hS₀_pos : 0 < S₀ := by linarith only [hS₀1]
  have hMj1 : 1 ≤ M_j := one_le_pow₀ (by norm_num)
  have hMj_pos : 0 < M_j := by linarith only [hMj1]
  have hBpos : 0 < B := by linarith only [hB1]
  have hN0_pos : 0 < N₀ := by linarith only [hN1]
  have hlog_const_le {c : ℝ} (hc1 : 0 < c) (hc2 : c ≤ 1024 * (a.natAbs : ℝ) + 1024) : Real.log c ≤ L_pad :=
    Real.log_le_log hc1 hc2
  have hlog2_le : Real.log 2 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
  have hlog4_le : Real.log 4 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
  have hlog16_le : Real.log 16 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
  have hlog4pi_le : Real.log (4 * Real.pi) ≤ L_pad :=
    hlog_const_le (by positivity) (by have := Real.pi_lt_four; linarith only [this, Nat.cast_nonneg (α := ℝ) a.natAbs])
  have hlog16a_le : Real.log (16 * (a_odd : ℝ)) ≤ L_pad :=
    hlog_const_le (by positivity) (by have h0 : (a_odd : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_le.mpr haodd_le; linarith only [h0])
  -- Verify `8 ≤ D₁` and hence `1 ≤ C_arg = K₁ / d₁`!
  have hD₁_ge8 : (8 : ℝ) ≤ (D₁ : ℝ) := by
    refine rpow_le_of_log_le (by norm_num) hD₁_pos ?_
    have hDR_l := Real.log_le_log (by positivity) hDR_lo
    rw [Real.log_rpow hXpos, Nat.cast_mul, Real.log_mul hD₁_pos.ne' hR₁_pos.ne'] at hDR_l
    have hR_l : Real.log (R₁ : ℝ) ≤ L_pad + (4 / 7 - 9 * ε / 10) * lX - Real.log (K₁ : ℝ) := by
      have h1 : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) := (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
      have := Real.log_le_log hR₁_pos h1
      rw [Real.log_div (by positivity) hK₁_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at this
      linarith only [this, hlog16_le]
    have hK_l : (3 / 7 : ℝ) * lX ≤ Real.log (K₁ : ℝ) := by
      have := Real.log_le_log (by positivity) hK_lo; rwa [Real.log_rpow hXpos] at this
    have h8 : Real.log 8 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
    nlinarith only [hDR_l, hR_l, hK_l, h8, hLp_le, hlX_2000, hε, hε_le]
  have hC_arg1 : 1 ≤ C_arg := by
    unfold C_arg; rw [one_le_div hd1_pos]
    have h2v1 : (1 : ℝ) ≤ (2 : ℝ) ^ v_f := one_le_pow₀ (by norm_num)
    have hF_le : F' ≤ 4 * (K₁ : ℝ) / (D₁ : ℝ) := by
      have h1 := (le_mul_of_one_le_left (by positivity) h2v1).trans hvF
      have hgd1 : (1 : ℝ) ≤ (g : ℝ) * (d₀ : ℝ) := by exact_mod_cast Nat.mul_pos hg1 hd01
      calc F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := h1
        _ = (4 * (K₁ : ℝ) / (D₁ : ℝ)) / ((g : ℝ) * (d₀ : ℝ)) := by ring
        _ ≤ 4 * (K₁ : ℝ) / (D₁ : ℝ) := div_le_self (by positivity) hgd1
    have hd1_le_df : (d₁ : ℝ) ≤ ((d₁ * e_s : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right d₁ hes1
    have hd1_le_8 : (d₁ : ℝ) ≤ 8 * (K₁ : ℝ) / (D₁ : ℝ) := by
      have h8 : 8 * (K₁ : ℝ) / (D₁ : ℝ) = 2 * (4 * (K₁ : ℝ) / (D₁ : ℝ)) := by ring
      linarith only [hd1_le_df, hdf_F, hF_le, h8]
    have h8_le : 8 * (K₁ : ℝ) / (D₁ : ℝ) ≤ (K₁ : ℝ) := by
      rw [div_le_iff₀ hD₁_pos]; nlinarith only [hD₁_ge8, hK₁_pos]
    exact hd1_le_8.trans h8_le
  -- Apply `s1_nonzero_kuz_shell_bi_or_rb_dvd`!
  set g_tot : ℕ := d₁ * g₁ * g₂
  set d_f : ℕ := d₁ * e_s
  have hg_tot1 : 1 ≤ g_tot := Nat.mul_pos (Nat.mul_pos hd1_1 hg1_1) hg2_1
  have hdf1 : 1 ≤ d_f := Nat.mul_pos hd1_1 hes1
  have hdf_odd : Odd d_f := hd1_odd.mul hes_odd
  have hdf_pos : (0 : ℝ) < (d_f : ℝ) := by positivity
  set Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
  set F_eff : ℝ := max 1 (F' / (d_f : ℝ))
  set M_tot : ℝ := (d_f : ℝ) * F_eff * M_j
  set N_tot : ℝ := (2 : ℝ) ^ (v_a + v_f) * N₀
  set X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C_arg * Real.sqrt R₀)
  set Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
  set T₁ : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 *
    min 1 (N₀ / ((a_odd : ℝ) * B * (U₀ : ℝ)))
  set T₂ : ℝ := B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * N₀ / Q_lev
  have hSh_app := hSh U₀ a_odd g_tot d_f hU1 haodd1 hg_tot1 hdf1 hdf_odd R₀ S₀ hR₀1 hS₀1
    Pairs r_f s_f hPairs hdvd εp hεp w_p hwp_cont hwp (v_a + v_f) k_j C_arg F' B N₀ y_j Kw
    hC_arg1 hF' hdf_F hB1 hN1 hN2 hKw W₁ W₂ hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
  -- Gather all `Real.log` inequalities to invoke `case2A_kuz_log_core`!
  have hFeff1 : 1 ≤ F_eff := le_max_left _ _
  have hFeff_pos : 0 < F_eff := by linarith only [hFeff1]
  have hQlev1 : 1 ≤ Q_lev := by
    unfold Q_lev; exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg_tot1) (one_le_pow₀ (by exact_mod_cast hU1))
  have hQlev_pos : 0 < Q_lev := by linarith only [hQlev1]
  have hMtot_pos : 0 < M_tot := by unfold M_tot; positivity
  have hNtot_pos : 0 < N_tot := by unfold N_tot; positivity
  have hCarg_pos : 0 < C_arg := by linarith only [hC_arg1]
  have h2va_le : ((2 : ℝ) ^ v_a) ≤ (a.natAbs : ℝ) := by
    have : 2 ^ v_a ≤ a.natAbs := by rw [← hva_eq]; exact Nat.le_mul_of_pos_right _ haodd1
    exact_mod_cast this
  set lm : ℝ := Real.log (M₁ : ℝ)
  set ln : ℝ := Real.log (K₁ : ℝ)
  set ld : ℝ := Real.log (D₁ : ℝ)
  set lr : ℝ := Real.log (R₁ : ℝ)
  set lg : ℝ := Real.log (g : ℝ)
  set ld0 : ℝ := Real.log (d₀ : ℝ)
  set lg1 : ℝ := Real.log (g₁ : ℝ)
  set lg2 : ℝ := Real.log (g₂ : ℝ)
  set ld1 : ℝ := Real.log (d₁ : ℝ)
  set les : ℝ := Real.log (e_s : ℝ)
  set lvf : ℝ := Real.log ((2 : ℝ) ^ v_f)
  set lFeff : ℝ := Real.log F_eff
  set lU0 : ℝ := Real.log (U₀ : ℝ)
  set lR0 : ℝ := Real.log R₀
  set lS0 : ℝ := Real.log S₀
  set lH : ℝ := Real.log B
  set lJ : ℝ := Real.log M_j
  set lN0 : ℝ := Real.log N₀
  have hcore := case2A_kuz_log_core (lm := lm) (ln := ln) (ld := ld) (lr := lr) (lg := lg) (ld0 := ld0)
    (lg1 := lg1) (lg2 := lg2) (ld1 := ld1) (les := les) (lvf := lvf) (lFeff := lFeff)
    (lU0 := lU0) (lR0 := lR0) (lS0 := lS0) (lH := lH) (lJ := lJ) (lN0 := lN0)
    hε hε_le hlX_pos hLp_nn hLp_le
    (by have := Real.log_le_log (by positivity) hK_lo; rwa [Real.log_rpow hXpos] at this)
    (by have := Real.log_le_log hK₁_pos hK_hi; rwa [Real.log_rpow hXpos] at this)
    (by have := Real.log_le_log (by positivity) hMK_lo; rw [Real.log_rpow hXpos, Nat.cast_mul, Real.log_mul hM₁_pos.ne' hK₁_pos.ne'] at this; exact this)
    (by have h1 : ((M₁ * K₁ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.mul_le_mul hM hK).trans hMK_hi
        have := Real.log_le_log (by positivity) h1; rwa [Nat.cast_mul, Real.log_mul hM₁_pos.ne' hK₁_pos.ne'] at this)
    (Real.log_nonneg (by exact_mod_cast hD₁))
    (by have h1 : (D₁ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) := (by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi
        have := Real.log_le_log hD₁_pos h1; rwa [Real.log_div hK₁_pos.ne' (by positivity), Real.log_rpow hXpos] at this)
    (Real.log_nonneg (by exact_mod_cast hR₁))
    (by have h1 : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) := (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
        have := Real.log_le_log hR₁_pos h1
        rw [Real.log_div (by positivity) hK₁_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at this
        linarith only [this, hlog16_le])
    (by have := Real.log_le_log (by positivity) hDR_lo; rwa [Real.log_rpow hXpos, Nat.cast_mul, Real.log_mul hD₁_pos.ne' hR₁_pos.ne'] at this)
    (by have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) :=
          (by exact_mod_cast Nat.mul_le_mul hD hR : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ)).trans hDR_hi
        have := Real.log_le_log (by positivity) h1
        rw [Nat.cast_mul, Real.log_mul hD₁_pos.ne' hR₁_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at this
        linarith only [this, hlog2_le])
    (Real.log_nonneg (by exact_mod_cast hg1))
    (by have h1 : (g : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast hg2.trans hR₂
        have := Real.log_le_log hg_pos h1; rw [Real.log_mul (by norm_num) hR₁_pos.ne'] at this; linarith only [this, hlog2_le])
    (by have h1 : ((D₁ * g : ℕ) : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hDg
        have := Real.log_le_log (by positivity) h1; rwa [Nat.cast_mul, Real.log_mul hD₁_pos.ne' hg_pos.ne'] at this)
    (Real.log_nonneg (by exact_mod_cast hd01))
    (by have h1 : (d₀ : ℝ) ≤ (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ)) :=
          (Nat.cast_le.mpr hd0F).trans (by simpa [Nat.cast_mul] using Nat.cast_div_le (α := ℝ) (m := K₁) (n := D₁ * g))
        have := Real.log_le_log hd0_pos h1
        rwa [Real.log_div hK₁_pos.ne' (by positivity), Real.log_mul hD₁_pos.ne' hg_pos.ne', sub_add_eq_sub_sub] at this)
    (by have := Real.log_le_log hd0_pos hd0R
        rw [Real.log_div (by positivity) hg_pos.ne', Real.log_mul (by norm_num) hR₁_pos.ne'] at this; linarith only [this, hlog2_le])
    (Real.log_nonneg (by exact_mod_cast hg1_1))
    (by have := Real.log_le_log hg1_pos hg1R
        rw [Real.log_div (by positivity) hg_pos.ne', Real.log_mul (by norm_num) hR₁_pos.ne'] at this; linarith only [this, hlog2_le])
    (Real.log_nonneg (by exact_mod_cast hg2_1))
    (by have := Real.log_le_log hg2_pos hg2R
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hR₁_pos.ne',
          Real.log_mul hg_pos.ne' hd0_pos.ne'] at this; linarith only [this, hlog2_le])
    (Real.log_nonneg (by exact_mod_cast hd1_1))
    (Real.log_nonneg (by exact_mod_cast hes1))
    (Real.log_nonneg (one_le_pow₀ (by norm_num)))
    (Real.log_nonneg hFeff1)
    (by have hFeff_le2 : F_eff ≤ 2 * F' / (d_f : ℝ) := by
          unfold F_eff; exact max_le ((one_le_div hdf_pos).mpr hdf_F) (div_le_div_of_nonneg_right (by linarith only [hF']) hdf_pos.le)
        have hprod_le : (d_f : ℝ) * (2 : ℝ) ^ v_f * F_eff ≤ 8 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) := by
          have h1 : (d_f : ℝ) * F_eff ≤ 2 * F' := (mul_le_mul_of_nonneg_left hFeff_le2 hdf_pos.le).trans_eq (mul_div_cancel₀ _ hdf_pos.ne')
          calc (d_f : ℝ) * (2 : ℝ) ^ v_f * F_eff = (2 : ℝ) ^ v_f * ((d_f : ℝ) * F_eff) := by ring
            _ ≤ (2 : ℝ) ^ v_f * (2 * F') := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 * ((2 : ℝ) ^ v_f * F') := by ring
            _ ≤ 2 * (4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := mul_le_mul_of_nonneg_left hvF (by norm_num)
            _ = _ := by ring
        have := Real.log_le_log (by positivity) hprod_le
        rw [Real.log_mul (by positivity) hFeff_pos.ne', Real.log_mul hdf_pos.ne' (by positivity),
          show (d_f : ℝ) = (d₁ : ℝ) * (e_s : ℝ) by unfold d_f; push_cast; rfl,
          Real.log_mul hd1_pos.ne' hes_pos.ne',
          Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hK₁_pos.ne',
          Real.log_mul (by positivity) hd0_pos.ne', Real.log_mul hD₁_pos.ne' hg_pos.ne'] at this
        have hlog8 : Real.log 8 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
        linarith only [this, hlog8])
    (by have := Real.log_le_log hes_pos hes_S0
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_mul (by positivity) hg2_pos.ne',
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (Real.log_nonneg (by exact_mod_cast hU1))
    (by have := Real.log_le_log (by positivity) hU_lo
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
          Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) hg1_pos.ne',
          Real.log_mul (by positivity) hd0_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (by have := Real.log_le_log hU_pos hU_hi
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) hg1_pos.ne',
          Real.log_mul (by positivity) hd0_pos.ne', Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (Real.log_nonneg hR₀1)
    (by have := Real.log_le_log (by positivity) hR₀_lo
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
          Real.log_mul (by positivity) hg1_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (by have := Real.log_le_log hR₀_pos hR₀_hi
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (by positivity) hg1_pos.ne', Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (Real.log_nonneg hS₀1)
    (by have := Real.log_le_log (by positivity) hS₀_lo
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hd1_pos.ne' (by positivity), Real.log_pow,
          Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (by have := Real.log_le_log hS₀_pos hS₀_hi
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hd1_pos.ne', Real.log_pow,
          Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow] at this
        push_cast at this; linarith only [this, hlog16_le])
    (Real.log_nonneg hB1)
    (by have := Real.log_le_log hBpos hB_hi
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_mul hD₁_pos.ne' (by positivity),
          Real.log_pow, Real.log_mul hg_pos.ne' hM₁_pos.ne', Real.log_rpow hXpos] at this
        push_cast at this; linarith only [this, hlog16_le])
    (Real.log_nonneg hMj1)
    (by have := Real.log_le_log hMj_pos hMj_hi
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_pow (R₁ : ℝ) 2,
          Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_pow (g : ℝ) 2, Real.log_pow (d₀ : ℝ) 2, Real.log_rpow hXpos] at this
        push_cast at this
        have h128 : Real.log 128 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
        linarith only [this, h128])
    (Real.log_nonneg hN1)
    (by have := Real.log_le_log hN0_pos hN2
        rw [Real.log_mul (by positivity) hU_pos.ne', Real.log_mul (by positivity) hBpos.ne'] at this
        linarith only [this, hlog16a_le])
  -- Connect concrete `log` quantities to `case2A_kuz_log_core`!
  have hlog_Q : Real.log Q_lev = ld1 + lg1 + lg2 + 2 * lU0 := by
    unfold Q_lev g_tot; push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hg2_pos.ne',
      Real.log_mul hd1_pos.ne' hg1_pos.ne', Real.log_pow]
    push_cast; ring
  have hlog_df : Real.log (d_f : ℝ) = ld1 + les := by
    unfold d_f; push_cast; exact Real.log_mul hd1_pos.ne' hes_pos.ne'
  have hlog_C : Real.log C_arg = ln - ld1 := by
    unfold C_arg; exact Real.log_div hK₁_pos.ne' hd1_pos.ne'
  have hlog_Mtot : Real.log M_tot = (ld1 + les) + lFeff + lJ := by
    unfold M_tot; rw [Real.log_mul (by positivity) hMj_pos.ne', Real.log_mul hdf_pos.ne' hFeff_pos.ne', hlog_df]
  have hlog_Ntot_le : Real.log N_tot ≤ lvf + lN0 + L_pad := by
    unfold N_tot; rw [pow_add, Real.log_mul (by positivity) hN0_pos.ne', Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.log ((2 : ℝ) ^ v_a) ≤ L_pad :=
      (Real.log_le_log (by positivity) h2va_le).trans (hlog_const_le (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
    linarith only [h1]
  have hlog_Ntot_ge : lvf + lN0 ≤ Real.log N_tot := by
    unfold N_tot; rw [pow_add, Real.log_mul (by positivity) hN0_pos.ne', Real.log_mul (by positivity) (by positivity)]
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ v_a) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    linarith only [h1]
  have hXref_pos : 0 < X_ref := by unfold X_ref; positivity
  have hlog_Xref_le : Real.log X_ref ≤ (1 / 2 : ℝ) * (((ld1 + les) + lFeff + lJ) + (lvf + lN0)) - lS0 - (ln - ld1) - (1 / 2 : ℝ) * lR0 + 2 * L_pad := by
    unfold X_ref; rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity : S₀ * C_arg ≠ 0) (by positivity),
      Real.log_mul hS₀_pos.ne' hCarg_pos.ne',
      Real.log_sqrt (by positivity), Real.log_sqrt hR₀_pos.le,
      Real.log_mul hMtot_pos.ne' hNtot_pos.ne', hlog_Mtot, hlog_C]
    have h4pi_eq : Real.log 4 + Real.log Real.pi = Real.log (4 * Real.pi) := (Real.log_mul (by norm_num) Real.pi_pos.ne').symm
    linarith only [hlog_Ntot_le, hlog4pi_le, h4pi_eq, hLp_nn]
  have hXref_le1 : X_ref ≤ 1 := by
    refine rpow_le_of_log_le hXref_pos zero_lt_one ?_
    rw [Real.log_one]
    have h1 := hcore.1
    linarith only [hlog_Xref_le, h1, hlX_pos]
  have hZref_eq : Z_ref = (4 * Real.pi / X_ref) ^ 2 := by
    unfold Z_ref; refine max_eq_right (one_le_pow₀ ((one_le_div hXref_pos).mpr (hXref_le1.trans (by linarith only [Real.pi_gt_three]))))
  have hlog_Zref_le : Real.log Z_ref ≤ 2 * lS0 + 2 * (ln - ld1) + lR0 - ((ld1 + les) + lFeff + lJ) - (lvf + lN0) + 4 * L_pad := by
    rw [hZref_eq, Real.log_pow]; push_cast
    unfold X_ref
    have h4pi : 4 * Real.pi / (4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C_arg * Real.sqrt R₀)) =
        S₀ * C_arg * Real.sqrt R₀ / Real.sqrt (M_tot * N_tot) := by
      field_simp [(by positivity : 4 * Real.pi ≠ 0), hS₀_pos.ne', hCarg_pos.ne',
        (by positivity : Real.sqrt R₀ ≠ 0), (by positivity : Real.sqrt (M_tot * N_tot) ≠ 0)]
    rw [h4pi, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul hS₀_pos.ne' hCarg_pos.ne',
      Real.log_sqrt hR₀_pos.le, Real.log_sqrt (by positivity),
      Real.log_mul hMtot_pos.ne' hNtot_pos.ne', hlog_Mtot, hlog_C]
    linarith only [hlog_Ntot_ge, hLp_nn]
  -- Bound `Real.log Q_lev ≤ 2 * lX`, `1 + |Real.log X_ref| ≤ 20 * lX`, `(Q_lev B a_odd)^δ ≤ X^(ε/500)`!
  have hK_leX : ln ≤ lX := Real.log_le_log hK₁_pos (by exact_mod_cast (le_trans hK (le_trans (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)) hMK_hi)))
  have hR_leX : lr ≤ (1 / 2 : ℝ) * lX := by
    have h1 : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) := (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
    have h2 := Real.log_le_log hR₁_pos h1
    rw [Real.log_div (by positivity) hK₁_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at h2
    have h3 : (3 / 7 : ℝ) * lX ≤ ln := by have := Real.log_le_log (by positivity) hK_lo; rwa [Real.log_rpow hXpos] at this
    nlinarith only [h2, h3, hlog16_le, hLp_le, hε, hε_le, hlX_pos]
  have hlog_Q_le : Real.log Q_lev ≤ 2 * lX := by
    rw [hlog_Q]
    have hd1_le : ld1 ≤ ln := Real.log_le_log hd1_pos (by have := (one_le_div hd1_pos).mp hC_arg1; exact this)
    have hlU_hi : lU0 ≤ 2 * lr - 2 * lg - ld0 - lg1 - lg2 + L_pad := by
      have := Real.log_le_log hU_pos hU_hi
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) hg1_pos.ne',
        Real.log_mul (by positivity) hd0_pos.ne', Real.log_pow] at this
      push_cast at this; linarith only [this, hlog16_le]
    have hlg_nn : 0 ≤ lg := Real.log_nonneg (by exact_mod_cast hg1)
    have hld0_nn : 0 ≤ ld0 := Real.log_nonneg (by exact_mod_cast hd01)
    have hlg1_nn : 0 ≤ lg1 := Real.log_nonneg (by exact_mod_cast hg1_1)
    have hlg2_nn : 0 ≤ lg2 := Real.log_nonneg (by exact_mod_cast hg2_1)
    have hln_lo : (3 / 7 : ℝ) * lX ≤ ln := by have := Real.log_le_log (by positivity) hK_lo; rwa [Real.log_rpow hXpos] at this
    have hlr_hi : lr ≤ (4 / 7 - ε + ε / 10) * lX - ln + L_pad := by
      have h1 : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) := (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
      have h2 := Real.log_le_log hR₁_pos h1
      rw [Real.log_div (by positivity) hK₁_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at h2
      linarith only [h2, hlog16_le]
    nlinarith only [hd1_le, hlU_hi, hlr_hi, hln_lo, hlg_nn, hld0_nn, hlg1_nn, hlg2_nn, hLp_le, hε, hε_le, hlX_pos]
  have hlog_Xref_abs : 1 + |Real.log X_ref| ≤ 20 * lX := by
    have hneg : Real.log X_ref ≤ 0 := (Real.log_le_log hXref_pos hXref_le1).trans_eq Real.log_one
    rw [abs_of_nonpos hneg]
    have hlow : -10 * lX ≤ Real.log X_ref := by
      unfold X_ref; rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity : S₀ * C_arg ≠ 0) (by positivity),
        Real.log_mul hS₀_pos.ne' hCarg_pos.ne', Real.log_sqrt (by positivity), Real.log_sqrt hR₀_pos.le,
        Real.log_mul hMtot_pos.ne' hNtot_pos.ne', hlog_Mtot, hlog_C]
      have h4pi_nn : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
      have h4pi_eq : Real.log 4 + Real.log Real.pi = Real.log (4 * Real.pi) := (Real.log_mul (by norm_num) Real.pi_pos.ne').symm
      have hM_nn : 0 ≤ (ld1 + les) + lFeff + lJ := by
        have h1 : 0 ≤ ld1 := Real.log_nonneg (by exact_mod_cast hd1_1)
        have h2 : 0 ≤ les := Real.log_nonneg (by exact_mod_cast hes1)
        have h3 : 0 ≤ lFeff := Real.log_nonneg hFeff1
        have h4 : 0 ≤ lJ := Real.log_nonneg hMj1
        linarith only [h1, h2, h3, h4]
      have hS_le : lS0 ≤ 2 * lX := by
        have hd1_le : ld1 ≤ ln := Real.log_le_log hd1_pos ((one_le_div hd1_pos).mp hC_arg1)
        have hln_hi : ln ≤ (49 / 100 : ℝ) * lX := by have := Real.log_le_log hK₁_pos hK_hi; rwa [Real.log_rpow hXpos] at this
        have h1 : lS0 ≤ ld1 + 2 * lr - 2 * lg - 2 * ld0 - lg2 + L_pad := by
          have := Real.log_le_log hS₀_pos hS₀_hi
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) hd1_pos.ne', Real.log_pow,
            Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow] at this
          push_cast at this; linarith only [this, hlog16_le]
        have hlg_nn : 0 ≤ lg := Real.log_nonneg (by exact_mod_cast hg1)
        have hld0_nn : 0 ≤ ld0 := Real.log_nonneg (by exact_mod_cast hd01)
        have hlg2_nn : 0 ≤ lg2 := Real.log_nonneg (by exact_mod_cast hg2_1)
        nlinarith only [h1, hd1_le, hln_hi, hR_leX, hlg_nn, hld0_nn, hlg2_nn, hLp_le, hε_le, hlX_pos]
      have hR0_le : lR0 ≤ 2 * lX := by
        have h1 : lR0 ≤ 2 * lr - 2 * lg - lg1 + L_pad := by
          have := Real.log_le_log hR₀_pos hR₀_hi
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            Real.log_mul (by positivity) hg1_pos.ne', Real.log_pow] at this
          push_cast at this; linarith only [this, hlog16_le]
        have hlg_nn : 0 ≤ lg := Real.log_nonneg (by exact_mod_cast hg1)
        have hlg1_nn : 0 ≤ lg1 := Real.log_nonneg (by exact_mod_cast hg1_1)
        nlinarith only [h1, hR_leX, hlg_nn, hlg1_nn, hLp_le, hε_le, hlX_pos]
      have hd1_nn : 0 ≤ ld1 := Real.log_nonneg (by exact_mod_cast hd1_1)
      linarith only [h4pi_nn, h4pi_eq, hM_nn, hlog_Ntot_ge, hS_le, hR0_le, hK_leX, hd1_nn,
        show 0 ≤ lvf from Real.log_nonneg (one_le_pow₀ (by norm_num)),
        show 0 ≤ lN0 from Real.log_nonneg hN1, hlX_pos]
    linarith only [hlow, hlX_2000]
  have hlog_QBa_le : Real.log (Q_lev * B * (a_odd : ℝ)) ≤ 4 * lX := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hQlev_pos.ne' hBpos.ne']
    have hB_le : lH ≤ (3 / 2 : ℝ) * lX := by
      have h1 : B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2) * (X : ℝ) ^ (ε / 200) :=
        hB_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hM₁)) (by norm_num)) (by positivity))
      have hDR_le : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
        have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
        have h2 := h1.trans hDR_hi; push_cast at h2; exact h2
      have hR_le : (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) :=
        (le_mul_of_one_le_left hR₁_pos.le (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_le
      have h2 : B ≤ 64 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε) + ε / 200) := by
        calc B ≤ 16 * (((D₁ : ℝ) * (R₁ : ℝ)) * (R₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := h1.trans_eq (by ring)
          _ ≤ 16 * ((2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε)) * (2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε))) * (X : ℝ) ^ (ε / 200) := by gcongr
          _ = 64 * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ (ε / 200)) := by ring
          _ = 64 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε) + ε / 200) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; ring
      have := Real.log_le_log hBpos h2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at this
      have h64 : Real.log 64 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
      nlinarith only [this, h64, hLp_le, hε, hε_le, hlX_pos]
    have ha_le : Real.log (a_odd : ℝ) ≤ L_pad :=
      hlog_const_le (by positivity) (by have h0 : (a_odd : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_le.mpr haodd_le; linarith only [h0])
    nlinarith only [hlog_Q_le, hB_le, ha_le, hLp_le, hε_le, hlX_pos]
  have hQBa_δ_le : (Q_lev * B * (a_odd : ℝ)) ^ δ ≤ (X : ℝ) ^ (ε / 500) := by
    refine rpow_le_of_log_le (by positivity) (by positivity) ?_
    rw [Real.log_rpow (by positivity), Real.log_rpow hXpos]
    dsimp only [δ]; nlinarith only [hlog_QBa_le, hε]
  have hvf_le_lX : ((v_a + v_f : ℝ) + 1) ≤ 4 * lX := by
    have h2v : (2 : ℝ) ^ v_f ≤ 4 * (X : ℝ) := by
      have h1 : (2 : ℝ) ^ v_f ≤ 4 * (K₁ : ℝ) :=
        ((le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ v_f) hF').trans hvF).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01))
      have hK_leX' : (K₁ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans hK (le_trans (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)) hMK_hi))
      linarith only [h1, hK_leX']
    have hvf_log : (v_f : ℝ) * Real.log 2 ≤ Real.log 4 + lX := by
      have := Real.log_le_log (by positivity) h2v
      rwa [Real.log_pow, Real.log_mul (by norm_num) hXpos.ne'] at this
    have hva_log : (v_a : ℝ) * Real.log 2 ≤ L_pad := by
      have := Real.log_le_log (by positivity) h2va_le
      rw [Real.log_pow] at this
      exact this.trans (hlog_const_le (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [hvf_log, hva_log, hln2, hlog4_le, hLp_le, hε_le, hlX_2000,
      Nat.cast_nonneg (α := ℝ) v_a, Nat.cast_nonneg (α := ℝ) v_f]
  have hMtot_leX : 4 * M_tot ≤ (X : ℝ) ^ (4 : ℕ) := by
    refine rpow_le_of_log_le (by positivity) (by positivity) ?_
    rw [Real.log_mul (by norm_num) hMtot_pos.ne', Real.log_pow, hlog_Mtot]; push_cast
    have hF_ub : ld1 + les + lFeff ≤ L_pad + ln := by
      have hFeff_le2 : F_eff ≤ 2 * F' / (d_f : ℝ) := by
        unfold F_eff; exact max_le ((one_le_div hdf_pos).mpr hdf_F) (div_le_div_of_nonneg_right (by linarith only [hF']) hdf_pos.le)
      have h1 : (d_f : ℝ) * F_eff ≤ 8 * (K₁ : ℝ) := by
        have h2v1 : (1 : ℝ) ≤ (2 : ℝ) ^ v_f := one_le_pow₀ (by norm_num)
        have hF_le : F' ≤ 4 * (K₁ : ℝ) := ((le_mul_of_one_le_left (by positivity) h2v1).trans hvF).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01))
        calc (d_f : ℝ) * F_eff ≤ (d_f : ℝ) * (2 * F' / (d_f : ℝ)) := mul_le_mul_of_nonneg_left hFeff_le2 hdf_pos.le
          _ = 2 * F' := mul_div_cancel₀ _ hdf_pos.ne'
          _ ≤ 8 * (K₁ : ℝ) := by linarith only [hF_le]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hdf_pos.ne' hFeff_pos.ne', hlog_df, Real.log_mul (by norm_num) hK₁_pos.ne'] at this
      have h8 : Real.log 8 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
      linarith only [this, h8]
    have hJ_ub : lJ ≤ L_pad + 2 * lr + (ε / 200) * lX := by
      have h1 := Real.log_le_log hMj_pos hMj_hi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow (R₁ : ℝ) 2,
        Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow (g : ℝ) 2, Real.log_pow (d₀ : ℝ) 2, Real.log_rpow hXpos] at h1
      push_cast at h1
      have h128 : Real.log 128 ≤ L_pad := hlog_const_le (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs])
      have hlg_nn : 0 ≤ lg := Real.log_nonneg (by exact_mod_cast hg1)
      have hld0_nn : 0 ≤ ld0 := Real.log_nonneg (by exact_mod_cast hd01)
      have hlg2_nn : 0 ≤ lg2 := Real.log_nonneg (by exact_mod_cast hg2_1)
      linarith only [h1, h128, hlg_nn, hld0_nn, hlg2_nn]
    nlinarith only [hlog4_le, hK_leX, hR_leX, hF_ub, hJ_ub, hLp_le, hε_le, hlX_2000]
  have h4M_δ_le : (4 * M_tot) ^ (δ / 4) ≤ (X : ℝ) ^ (ε / 2000) := by
    refine (Real.rpow_le_rpow (by positivity) hMtot_leX (by positivity)).trans ?_
    rw [← Real.rpow_natCast (X : ℝ) 4, ← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ]; push_cast; linarith only [hε])
  have hlogM_le : Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) ≤ 4 * lX := by
    have hMtot1 : (1 : ℝ) ≤ M_tot := by
      unfold M_tot; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hdf1) hFeff1) hMj1
    have hfl_pos : 1 ≤ ⌊4 * M_tot⌋₊ := Nat.le_floor (by push_cast; linarith only [hMtot1])
    have hp : (2 : ℝ) ^ Nat.log 2 ⌊4 * M_tot⌋₊ ≤ 4 * M_tot :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ Nat.log 2 ⌊4 * M_tot⌋₊ ≤ (⌊4 * M_tot⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hlg := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hlg
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 ⌊4 * M_tot⌋₊ : ℝ) ≤ 2 * Real.log (4 * M_tot) := by
      nlinarith only [hlg, hln2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊4 * M_tot⌋₊)]
    have h2 : Real.log (4 * M_tot) ≤ 4 * lX := by
      have := Real.log_le_log (by positivity) hMtot_leX; rw [Real.log_pow] at this; push_cast at this; exact this
    have h3 : ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) ≤ (4 * lX) ^ 2 := by
      push_cast; nlinarith only [h1, h2, hlX_2000]
    exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
  -- Cleanly bound `T₁`, `T₂` via `max U₀ B`!
  set M_UH : ℝ := max (U₀ : ℝ) B
  have hMUH_pos : 0 < M_UH := lt_of_lt_of_le hU_pos (le_max_left _ _)
  have hlog_MUH : Real.log M_UH = max lU0 lH := by
    by_cases h : (U₀ : ℝ) ≤ B
    · rw [show M_UH = B from max_eq_right h, max_eq_right (Real.log_le_log hU_pos h)]
    · push Not at h; rw [show M_UH = (U₀ : ℝ) from max_eq_left h.le, max_eq_left (Real.log_le_log hBpos h.le)]
  have hmaxU_eq : max 1 (B / (U₀ : ℝ)) * (U₀ : ℝ) = M_UH := by
    by_cases h : (U₀ : ℝ) ≤ B
    · rw [max_eq_right ((one_le_div hU_pos).mpr h), div_mul_cancel₀ _ hU_pos.ne', show M_UH = B from max_eq_right h]
    · push Not at h; rw [max_eq_left ((div_le_one hU_pos).mpr h.le), one_mul, show M_UH = (U₀ : ℝ) from max_eq_left h.le]
  have hmaxB_eq : B * max 1 ((U₀ : ℝ) / B) = M_UH := by
    by_cases h : (U₀ : ℝ) ≤ B
    · rw [max_eq_left ((div_le_one hBpos).mpr h), mul_one, show M_UH = B from max_eq_right h]
    · push Not at h; rw [max_eq_right ((one_le_div hBpos).mpr h.le), mul_div_cancel₀ _ hBpos.ne', show M_UH = (U₀ : ℝ) from max_eq_left h.le]
  have hT₁_eq : T₁ = M_UH ^ 2 * B ^ 2 * min 1 (N₀ / ((a_odd : ℝ) * B * (U₀ : ℝ))) := by
    unfold T₁; rw [← hmaxU_eq]; ring
  have hT₁_le_p : T₁ ≤ M_UH ^ 2 * B ^ 2 := by
    rw [hT₁_eq]; exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hT₁_le_n : T₁ ≤ M_UH ^ 2 * B * N₀ / (U₀ : ℝ) := by
    rw [hT₁_eq]
    have hmin : min 1 (N₀ / ((a_odd : ℝ) * B * (U₀ : ℝ))) ≤ N₀ / (B * (U₀ : ℝ)) :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_left hN0_pos.le (by positivity) (by
        have ha1 : (1 : ℝ) ≤ (a_odd : ℝ) := by exact_mod_cast haodd1
        have hBU : 0 < B * (U₀ : ℝ) := mul_pos hBpos hU_pos
        nlinarith only [ha1, hBU]))
    calc M_UH ^ 2 * B ^ 2 * min 1 (N₀ / ((a_odd : ℝ) * B * (U₀ : ℝ)))
        ≤ M_UH ^ 2 * B ^ 2 * (N₀ / (B * (U₀ : ℝ))) := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = M_UH ^ 2 * B * N₀ / (U₀ : ℝ) := by field_simp [hBpos.ne', hU_pos.ne']
  have hT₂_eq : T₂ = M_UH ^ 2 * N₀ / Q_lev := by
    unfold T₂; rw [← hmaxB_eq]; ring
  -- Define target `B_targ` and shared prefactor `P_ext`!
  set B_targ : ℝ :=
    (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4) /
      ((g : ℝ) ^ 3 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) * (d₁ : ℝ) * (e_s : ℝ))) * (X : ℝ) ^ (-(ε / 2))
  have hBtarg_pos : 0 < B_targ := by unfold B_targ; positivity
  have hlog_Btarg : Real.log B_targ =
      (2 * ln + 4 * lr - 3 * lg - ld0 - lg1 - lg2 - ld1 - les) - (ε / 2) * lX := by
    unfold B_targ
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) hes_pos.ne', Real.log_mul (by positivity) hd1_pos.ne',
      Real.log_mul (by positivity) hg2_pos.ne', Real.log_mul (by positivity) hg1_pos.ne',
      Real.log_mul (by positivity) hd0_pos.ne', Real.log_pow, Real.log_rpow hXpos]
    push_cast; ring
  set P_ext : ℝ := ((K₁ : ℝ) * Real.sqrt (16 * R₀)) *
    (X : ℝ) ^ (ε / 500) * (X : ℝ) ^ (ε / 500) * ((2 : ℝ) ^ (v_a + v_f)) ^ ((1 : ℝ) / 4)
  have hPext_pos : 0 < P_ext := by unfold P_ext; positivity
  have hpref_log : Real.log P_ext ≤
      (ln + (1 / 2 : ℝ) * lR0 + 10 * L_pad + (ε / 100) * lX) + (1 / 4 : ℝ) * lvf := by
    unfold P_ext
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hK₁_pos.ne' (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hR₀_pos.ne',
      Real.log_rpow hXpos, Real.log_rpow (by positivity),
      pow_add, Real.log_mul (by positivity) (by positivity)]
    have h2va_log : Real.log ((2 : ℝ) ^ v_a) ≤ L_pad :=
      (Real.log_le_log (by positivity) h2va_le).trans (hlog_const_le (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]))
    nlinarith only [hlog16_le, h2va_log, hLp_nn, hε, hlX_pos]
  set can_bil : Prop := B ≤ 4 * (U₀ : ℝ) ∧ 4 * (d_f : ℝ) * F_eff ≤ Q_lev ∧
    M_tot ≤ Q_lev ∧ ((d_f : ℝ) * F_eff) ^ 3 * M_j ≤ Q_lev ^ (2 - δ)
  have hbranch_le :
      P_ext *
        (if can_bil then
          Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
            (Real.sqrt T₁ + Real.sqrt T₂ +
              (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
                (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
        else
          (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
            (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
            ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) ≤
        200 * B_targ := by
    have hlog_T1p : Real.log (M_UH ^ 2 * B ^ 2) = 2 * max lU0 lH + 2 * lH := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hlog_MUH]; push_cast; ring
    have hlog_T1n : Real.log (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) = 2 * max lU0 lH + lH + lN0 - lU0 := by
      rw [Real.log_div (by positivity) hU_pos.ne', Real.log_mul (by positivity) hN0_pos.ne',
        Real.log_mul (by positivity) hBpos.ne', Real.log_pow, hlog_MUH]; push_cast; ring
    have hlog_T2 : Real.log T₂ = 2 * max lU0 lH + lN0 - (ld1 + lg1 + lg2 + 2 * lU0) := by
      rw [hT₂_eq, Real.log_div (by positivity) hQlev_pos.ne', Real.log_mul (by positivity) hN0_pos.ne',
        Real.log_pow, hlog_MUH, hlog_Q]; push_cast; ring
    have hT1p_pos : 0 < M_UH ^ 2 * B ^ 2 := by positivity
    have hT1n_pos : 0 < M_UH ^ 2 * B * N₀ / (U₀ : ℝ) := by positivity
    have hT2_pos : 0 < T₂ := by rw [hT₂_eq]; positivity
    have hZ_pos : 0 < Z_ref := by unfold Z_ref; positivity
    have hεX : 0 < ε * lX := mul_pos hε hlX_pos
    by_cases hbil : can_bil
    · rw [ite_eq_left hbil]
      obtain ⟨hB2, h4F, hFM, hcube⟩ := hbil
      have hbil_log : lH ≤ lU0 + L_pad ∧ (ld1 + les) + lFeff ≤ ld1 + lg1 + lg2 + 2 * lU0 ∧
          (ld1 + les) + lFeff + lJ ≤ ld1 + lg1 + lg2 + 2 * lU0 ∧
          3 * ((ld1 + les) + lFeff) + lJ ≤ 2 * (ld1 + lg1 + lg2 + 2 * lU0) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have := Real.log_le_log hBpos hB2; rw [Real.log_mul (by norm_num) hU_pos.ne'] at this; linarith only [this, hlog4_le]
        · have h1 : (d_f : ℝ) * F_eff ≤ Q_lev := by nlinarith only [h4F, hdf_pos, hFeff_pos]
          have := Real.log_le_log (by positivity) h1; rwa [Real.log_mul hdf_pos.ne' hFeff_pos.ne', hlog_df, hlog_Q] at this
        · have := Real.log_le_log hMtot_pos hFM; rwa [hlog_Mtot, hlog_Q] at this
        · have := Real.log_le_log (by positivity) hcube
          rw [Real.log_mul (by positivity) hMj_pos.ne', Real.log_pow, Real.log_mul hdf_pos.ne' hFeff_pos.ne',
            hlog_df, Real.log_rpow hQlev_pos, hlog_Q] at this
          push_cast at this
          have hQnn : 0 ≤ ld1 + lg1 + lg2 + 2 * lU0 := by rw [← hlog_Q]; exact Real.log_nonneg hQlev1
          nlinarith only [this, hQnn, hδ]
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hcore.2.1 hbil_log
      set S_L := Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j)
      have hSL_pos : 0 < S_L := by unfold S_L; positivity
      have hlog_SL : Real.log S_L = (1 / 2 : ℝ) * ((ld1 + lg1 + lg2 + 2 * lU0) - (ld1 + les) + lFeff + lJ) := by
        unfold S_L; rw [Real.log_sqrt (by positivity), Real.log_mul (by positivity) hMj_pos.ne',
          Real.log_mul (by positivity) hFeff_pos.ne', Real.log_div hQlev_pos.ne' hdf_pos.ne', hlog_Q, hlog_df]; ring
      have hlog_Z1 : Real.log (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ≤
          (2 * lS0 + 2 * (ln - ld1) + lR0 - ((ld1 + les) + lFeff + lJ) - (lvf + lN0) + 4 * L_pad) +
            (ld1 + les) + lFeff - (ld1 + lg1 + lg2 + 2 * lU0) := by
        rw [Real.log_div (by positivity) hQlev_pos.ne', Real.log_mul hZ_pos.ne' (by positivity),
          Real.log_mul hdf_pos.ne' hFeff_pos.ne', hlog_df, hlog_Q]
        linarith only [hlog_Zref_le]
      have hm1 : P_ext * S_L * Real.sqrt (M_UH ^ 2 * B ^ 2) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hPext_pos.ne' hSL_pos.ne',
          Real.log_sqrt hT1p_pos.le, hlog_SL, hlog_T1p, hlog_Btarg]
        linarith only [hpref_log, hb1, hεX]
      have hm2 : P_ext * S_L * Real.sqrt T₂ ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hPext_pos.ne' hSL_pos.ne',
          Real.log_sqrt hT2_pos.le, hlog_SL, hlog_T2, hlog_Btarg]
        linarith only [hpref_log, hb2, hεX]
      have hm3 : P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
          Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul hPext_pos.ne' hSL_pos.ne',
          Real.log_rpow (by positivity), Real.log_rpow hQlev_pos, Real.log_sqrt hT1n_pos.le,
          hlog_SL, hlog_Q, hlog_T1n, hlog_Btarg]
        linarith only [hpref_log, hlog_Z1, hb3, hεX]
      have hm4 : P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
          (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_mul hPext_pos.ne' hSL_pos.ne',
          Real.log_rpow (by positivity), Real.log_rpow hT1n_pos, Real.log_rpow hT2_pos,
          hlog_SL, hlog_T1n, hlog_T2, hlog_Btarg]
        linarith only [hpref_log, hlog_Z1, hb4, hεX]
      have hm5 : P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) * Real.sqrt T₂ ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul hPext_pos.ne' hSL_pos.ne', Real.log_rpow (by positivity), Real.log_sqrt hT2_pos.le,
          hlog_SL, hlog_T2, hlog_Btarg]
        linarith only [hpref_log, hlog_Z1, hb5, hεX]
      have hsT1p : Real.sqrt T₁ ≤ Real.sqrt (M_UH ^ 2 * B ^ 2) := Real.sqrt_le_sqrt hT₁_le_p
      have hsT1n : Real.sqrt T₁ ≤ Real.sqrt (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) := Real.sqrt_le_sqrt hT₁_le_n
      have hqT1n : T₁ ^ ((1 : ℝ) / 4) ≤ (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by unfold T₁; have : 0 ≤ min 1 (N₀ / ((a_odd : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity); positivity) hT₁_le_n (by norm_num)
      have h1 : P_ext * S_L * Real.sqrt T₁ ≤ B_targ := (mul_le_mul_of_nonneg_left hsT1p (by positivity)).trans hm1
      have h3 : P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
          Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ ≤ B_targ := (mul_le_mul_of_nonneg_left hsT1n (by positivity)).trans hm3
      have h4 : P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
          T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) ≤ B_targ :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqT1n (by positivity)) (by positivity)).trans hm4
      have hexp : P_ext * (S_L * (Real.sqrt T₁ + Real.sqrt T₂ +
            (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
              (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ + T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))) =
          P_ext * S_L * Real.sqrt T₁ + P_ext * S_L * Real.sqrt T₂ +
          P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) * Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
          P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) * T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) +
          P_ext * S_L * (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) * Real.sqrt T₂ := by ring
      rw [hexp]; linarith only [h1, hm2, h3, h4, hm5, hBtarg_pos]
    · rw [ite_eq_right hbil]
      have hnbil_log : lU0 < lH ∨ (ld1 + lg1 + lg2 + 2 * lU0) - L_pad < (ld1 + les) + lFeff ∨
          (ld1 + lg1 + lg2 + 2 * lU0) < (ld1 + les) + lFeff + lJ ∨
          2 * (ld1 + lg1 + lg2 + 2 * lU0) - (ε / 1000) * lX < 3 * ((ld1 + les) + lFeff) + lJ := by
        unfold can_bil at hbil
        by_contra hnot; push Not at hnot; apply hbil
        obtain ⟨hc1, hc2, hc3, hc4⟩ := hnot
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact (rpow_le_of_log_le hBpos hU_pos hc1).trans (by linarith only [hU_pos])
        · refine rpow_le_of_log_le (by positivity) hQlev_pos ?_
          rw [Real.log_mul (by positivity) hFeff_pos.ne', Real.log_mul (by norm_num) hdf_pos.ne', hlog_df, hlog_Q]
          linarith only [hc2, hlog4_le]
        · refine rpow_le_of_log_le hMtot_pos hQlev_pos ?_; rwa [hlog_Mtot, hlog_Q]
        · refine rpow_le_of_log_le (by positivity) (by positivity) ?_
          rw [Real.log_mul (by positivity) hMj_pos.ne', Real.log_pow, Real.log_mul hdf_pos.ne' hFeff_pos.ne',
            hlog_df, Real.log_rpow hQlev_pos, hlog_Q]; push_cast
          have hδQ : δ * (ld1 + lg1 + lg2 + 2 * lU0) ≤ (ε / 1000) * lX := by
            rw [← hlog_Q]; dsimp only [δ]; nlinarith only [hlog_Q_le, hε]
          linarith only [hc4, hδQ]
      obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := hcore.2.2 hnbil_log
      set M_fac : ℝ := max 1 (M_tot / Q_lev)
      set N_fac : ℝ := max 1 (N₀ / Q_lev)
      have hM1 : 1 + 4 * M_tot / Q_lev ≤ 5 * M_fac := by
        unfold M_fac
        have h1 : (1 : ℝ) ≤ max 1 (M_tot / Q_lev) := le_max_left _ _
        have h2 : M_tot / Q_lev ≤ max 1 (M_tot / Q_lev) := le_max_right _ _
        linarith only [h1, h2, show 4 * M_tot / Q_lev = 4 * (M_tot / Q_lev) by ring]
      have hN1_f : 1 + 4 * N₀ / Q_lev ≤ 5 * N_fac := by
        unfold N_fac
        have h1 : (1 : ℝ) ≤ max 1 (N₀ / Q_lev) := le_max_left _ _
        have h2 : N₀ / Q_lev ≤ max 1 (N₀ / Q_lev) := le_max_right _ _
        linarith only [h1, h2, show 4 * N₀ / Q_lev = 4 * (N₀ / Q_lev) by ring]
      have hlog_Mfac : Real.log M_fac = max 0 (((ld1 + les) + lFeff + lJ) - (ld1 + lg1 + lg2 + 2 * lU0)) := by
        unfold M_fac; by_cases h : M_tot ≤ Q_lev
        · have hd : M_tot / Q_lev ≤ 1 := (div_le_one hQlev_pos).mpr h
          have hl : (ld1 + les) + lFeff + lJ ≤ ld1 + lg1 + lg2 + 2 * lU0 := by rw [← hlog_Mtot, ← hlog_Q]; exact Real.log_le_log hMtot_pos h
          rw [max_eq_left hd, Real.log_one, max_eq_left (by linarith only [hl])]
        · push Not at h
          have hd : 1 ≤ M_tot / Q_lev := (one_le_div hQlev_pos).mpr h.le
          have hl : ld1 + lg1 + lg2 + 2 * lU0 ≤ (ld1 + les) + lFeff + lJ := by rw [← hlog_Mtot, ← hlog_Q]; exact Real.log_le_log hQlev_pos h.le
          rw [max_eq_right hd, Real.log_div hMtot_pos.ne' hQlev_pos.ne', hlog_Mtot, hlog_Q, max_eq_right (by linarith only [hl])]
      have hlog_Nfac : Real.log N_fac = max 0 (lN0 - (ld1 + lg1 + lg2 + 2 * lU0)) := by
        unfold N_fac; by_cases h : N₀ ≤ Q_lev
        · have hd : N₀ / Q_lev ≤ 1 := (div_le_one hQlev_pos).mpr h
          have hl : lN0 ≤ ld1 + lg1 + lg2 + 2 * lU0 := by rw [← hlog_Q]; exact Real.log_le_log hN0_pos h
          rw [max_eq_left hd, Real.log_one, max_eq_left (by linarith only [hl])]
        · push Not at h
          have hd : 1 ≤ N₀ / Q_lev := (one_le_div hQlev_pos).mpr h.le
          have hl : ld1 + lg1 + lg2 + 2 * lU0 ≤ lN0 := by rw [← hlog_Q]; exact Real.log_le_log hQlev_pos h.le
          rw [max_eq_right hd, Real.log_div hN0_pos.ne' hQlev_pos.ne', hlog_Q, max_eq_right (by linarith only [hl])]
      set P_rb : ℝ := P_ext * M_fac * (X : ℝ) ^ (ε / 2000) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j)
      have hPrb_pos : 0 < P_rb := by unfold P_rb M_fac; positivity
      have hlog_Prb : Real.log P_rb ≤
          (ln + (1 / 2 : ℝ) * lR0 + 10 * L_pad + (ε / 100) * lX) + (1 / 4 : ℝ) * lvf +
          max 0 (((ld1 + les) + lFeff + lJ) - (ld1 + lg1 + lg2 + 2 * lU0)) + lU0 + (1 / 2 : ℝ) * (lFeff + lJ) + (ε / 2000) * lX := by
        unfold P_rb
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hU_pos.ne',
          Real.log_mul (by positivity) (by positivity), Real.log_mul hPext_pos.ne' (by unfold M_fac; positivity),
          hlog_Mfac, Real.log_rpow hXpos, Real.log_sqrt (by positivity), Real.log_mul hFeff_pos.ne' hMj_pos.ne']
        linarith only [hpref_log]
      have hm1 : P_rb * Real.sqrt (M_UH ^ 2 * B ^ 2) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul hPrb_pos.ne' (by positivity), Real.log_sqrt hT1p_pos.le, hlog_T1p, hlog_Btarg]
        linarith only [hlog_Prb, hr1, hεX]
      have hm2 : P_rb * Real.sqrt T₂ ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul hPrb_pos.ne' (by positivity), Real.log_sqrt hT2_pos.le, hlog_T2, hlog_Btarg]
        linarith only [hlog_Prb, hr2, hεX]
      have hm3 : P_rb * Z_ref ^ ((1 : ℝ) / 4) * Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul hPrb_pos.ne' (by positivity), Real.log_rpow hZ_pos, Real.log_rpow hQlev_pos,
          Real.log_sqrt hT1n_pos.le, hlog_Q, hlog_T1n, hlog_Btarg]
        linarith only [hlog_Prb, hlog_Zref_le, hr3, hεX]
      have hm4 : P_rb * Z_ref ^ ((1 : ℝ) / 4) * (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul hPrb_pos.ne' (by positivity), Real.log_rpow hZ_pos, Real.log_rpow hT1n_pos,
          Real.log_rpow hT2_pos, hlog_T1n, hlog_T2, hlog_Btarg]
        linarith only [hlog_Prb, hlog_Zref_le, hr4, hεX]
      have hm5 : P_rb * Z_ref ^ ((1 : ℝ) / 4) * Real.sqrt T₂ ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hPrb_pos.ne' (by positivity),
          Real.log_rpow hZ_pos, Real.log_sqrt hT2_pos.le, hlog_T2, hlog_Btarg]
        linarith only [hlog_Prb, hlog_Zref_le, hr5, hεX]
      have hm6 : P_rb * N_fac * Real.sqrt (M_UH ^ 2 * B ^ 2) ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hPrb_pos.ne' (by unfold N_fac; positivity),
          hlog_Nfac, Real.log_sqrt hT1p_pos.le, hlog_T1p, hlog_Btarg]
        linarith only [hlog_Prb, hr6, hεX]
      have hm7 : P_rb * N_fac * Real.sqrt T₂ ≤ B_targ := by
        refine rpow_le_of_log_le (by positivity) hBtarg_pos ?_
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hPrb_pos.ne' (by unfold N_fac; positivity),
          hlog_Nfac, Real.log_sqrt hT2_pos.le, hlog_T2, hlog_Btarg]
        linarith only [hlog_Prb, hr7, hεX]
      have hsT1p : Real.sqrt T₁ ≤ Real.sqrt (M_UH ^ 2 * B ^ 2) := Real.sqrt_le_sqrt hT₁_le_p
      have hsT1n : Real.sqrt T₁ ≤ Real.sqrt (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) := Real.sqrt_le_sqrt hT₁_le_n
      have hqT1n : T₁ ^ ((1 : ℝ) / 4) ≤ (M_UH ^ 2 * B * N₀ / (U₀ : ℝ)) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by unfold T₁; have : 0 ≤ min 1 (N₀ / ((a_odd : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity); positivity) hT₁_le_n (by norm_num)
      have hpre_le : P_ext * ((1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j)) ≤ 5 * P_rb := by
        unfold P_rb
        have h1 : (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) ≤ (5 * M_fac) * (X : ℝ) ^ (ε / 2000) :=
          mul_le_mul hM1 h4M_δ_le (by positivity) (by unfold M_fac; positivity)
        calc P_ext * ((1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j))
            = P_ext * ((1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4)) * ((U₀ : ℝ) * Real.sqrt (F_eff * M_j)) := by ring
          _ ≤ P_ext * ((5 * M_fac) * (X : ℝ) ^ (ε / 2000)) * ((U₀ : ℝ) * Real.sqrt (F_eff * M_j)) := by gcongr
          _ = 5 * (P_ext * M_fac * (X : ℝ) ^ (ε / 2000) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j)) := by ring
      have hbr_le :
          P_rb * ((Real.sqrt T₁ + Real.sqrt T₂ +
              Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
            (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) ≤ 15 * B_targ := by
        have h1 : P_rb * Real.sqrt T₁ ≤ B_targ := (mul_le_mul_of_nonneg_left hsT1p hPrb_pos.le).trans hm1
        have h3 : P_rb * Z_ref ^ ((1 : ℝ) / 4) * Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ ≤ B_targ :=
          (mul_le_mul_of_nonneg_left hsT1n (by positivity)).trans hm3
        have h4 : P_rb * Z_ref ^ ((1 : ℝ) / 4) * T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) ≤ B_targ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqT1n (by positivity)) (by positivity)).trans hm4
        have h6 : P_rb * (1 + 4 * N₀ / Q_lev) * Real.sqrt T₁ ≤ 5 * B_targ := by
          calc _ ≤ P_rb * (5 * N_fac) * Real.sqrt (M_UH ^ 2 * B ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hN1_f hPrb_pos.le) hsT1p (Real.sqrt_nonneg _) (by unfold N_fac; positivity)
            _ = 5 * (P_rb * N_fac * Real.sqrt (M_UH ^ 2 * B ^ 2)) := by ring
            _ ≤ 5 * B_targ := mul_le_mul_of_nonneg_left hm6 (by norm_num)
        have h7 : P_rb * (1 + 4 * N₀ / Q_lev) * Real.sqrt T₂ ≤ 5 * B_targ := by
          calc _ ≤ P_rb * (5 * N_fac) * Real.sqrt T₂ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1_f hPrb_pos.le) (Real.sqrt_nonneg _)
            _ = 5 * (P_rb * N_fac * Real.sqrt T₂) := by ring
            _ ≤ 5 * B_targ := mul_le_mul_of_nonneg_left hm7 (by norm_num)
        have hexp :
            P_rb * ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) =
            P_rb * Real.sqrt T₁ + P_rb * Real.sqrt T₂ +
            P_rb * Z_ref ^ ((1 : ℝ) / 4) * Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
            P_rb * Z_ref ^ ((1 : ℝ) / 4) * T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) +
            P_rb * Z_ref ^ ((1 : ℝ) / 4) * Real.sqrt T₂ +
            P_rb * (1 + 4 * N₀ / Q_lev) * Real.sqrt T₁ +
            P_rb * (1 + 4 * N₀ / Q_lev) * Real.sqrt T₂ := by ring
        rw [hexp]; linarith only [h1, hm2, h3, h4, hm5, h6, h7]
      calc P_ext * ((1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
            ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)))
          = (P_ext * ((1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) * (U₀ : ℝ) * Real.sqrt (F_eff * M_j))) *
            ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := by ring
        _ ≤ (5 * P_rb) * ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂)) := mul_le_mul_of_nonneg_right hpre_le (by positivity)
        _ = 5 * (P_rb * ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) := by ring
        _ ≤ 5 * (15 * B_targ) := mul_le_mul_of_nonneg_left hbr_le (by norm_num)
        _ ≤ 200 * B_targ := by linarith only [hBtarg_pos]
  -- Assemble the final bound from `hSh_app` + `hbranch_le`!
  have h1X4 : (1 + X_ref) ^ 4 ≤ 16 := by
    have : 1 + X_ref ≤ 2 := by linarith only [hXref_le1]
    exact (pow_le_pow_left₀ (by positivity) this 4).trans_eq (by norm_num)
  have hlog_prod : (1 + |Real.log X_ref|) * (((v_a + v_f : ℕ) : ℝ) + 1) *
      (if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ)) ≤ (X : ℝ) ^ (ε / 500) := by
    have h1 : (if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ)) ≤ 4 * lX := by
      split_ifs
      · linarith only [hlX_2000]
      · exact hlogM_le
    have hvf_cast : (((v_a + v_f : ℕ) : ℝ) + 1) ≤ 4 * lX := by push_cast; exact hvf_le_lX
    calc _ ≤ (20 * lX) * (4 * lX) * (4 * lX) := by gcongr
      _ = 320 * lX ^ 3 := by ring
      _ ≤ 1000 * lX ^ 3 := by have hlX3 : 0 ≤ lX ^ 3 := pow_nonneg hlX_pos.le 3; linarith only [hlX3]
      _ ≤ (X : ℝ) ^ (ε / 500) := hlog3_le
  have ha2_le : (a_odd : ℝ) ^ 2 ≤ (a.natAbs : ℝ) ^ 3 + 1 := by
    have ha1 : (a_odd : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast haodd_le
    have ha_ge1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
    calc (a_odd : ℝ) ^ 2 ≤ (a.natAbs : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha1 2
      _ = (a.natAbs : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (a.natAbs : ℝ) ^ 2 * (a.natAbs : ℝ) := mul_le_mul_of_nonneg_left ha_ge1 (sq_nonneg _)
      _ ≤ (a.natAbs : ℝ) ^ 3 + 1 := by ring_nf; linarith
  have hC_step : C_sh * 16 * (a_odd : ℝ) ^ 2 * 200 ≤ C_c2a := by
    dsimp only [C_c2a]; nlinarith only [ha2_le, hCsh_pos]
  have hpull_log :
      (if can_bil then
          Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
            (Real.sqrt T₁ + Real.sqrt T₂ +
              (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
                (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
        else
          (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
            (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
            ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) =
      (if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ)) *
        (if can_bil then
          Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
            (Real.sqrt T₁ + Real.sqrt T₂ +
              (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
                (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
        else
          (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
            (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
            ((Real.sqrt T₁ + Real.sqrt T₂ +
                Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
                  T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
              (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))) := by
    split_ifs <;> ring
  set Br_clean : ℝ :=
    if can_bil then
      Real.sqrt ((Q_lev / (d_f : ℝ)) * F_eff * M_j) *
        (Real.sqrt T₁ + Real.sqrt T₂ +
          (Z_ref * ((d_f : ℝ) * F_eff) / Q_lev) ^ ((1 : ℝ) / 4) *
            (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂))
    else
      (1 + 4 * M_tot / Q_lev) * (4 * M_tot) ^ (δ / 4) *
        (U₀ : ℝ) * Real.sqrt (F_eff * M_j) *
        ((Real.sqrt T₁ + Real.sqrt T₂ +
            Z_ref ^ ((1 : ℝ) / 4) * (Q_lev ^ (-(1 / 4 : ℝ)) * Real.sqrt T₁ +
              T₁ ^ ((1 : ℝ) / 4) * T₂ ^ ((1 : ℝ) / 4) + Real.sqrt T₂)) +
          (1 + 4 * N₀ / Q_lev) * (Real.sqrt T₁ + Real.sqrt T₂))
  have hBr_nn : 0 ≤ Br_clean := by unfold Br_clean; split_ifs <;> positivity
  have hSh_clean :
      ‖∫ ξ : ℝ, 𝓕 (mellinSepInvS32 y_j : ℝ → ℂ) ξ * crossCuspExp (ξ * Real.log 4) *
        (∑ p ∈ Pairs, w_p ξ p *
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ j ∈ Finset.Icc 1 ⌊2 * M_j⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
            dispPhiTightS (((d₁ * e_s * f : ℕ) : ℝ) / F') *
            (dyadPartInv k_j (j : ℝ) * crossCuspExp (-ξ * Real.log ((j : ℝ) / M_j))) *
            bilDiffCoeff dyadBumpC W₁ W₂ B N₀ 0 0 a_odd p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C_arg (-ξ) ((d₁ * e_s) * f * j) (2 ^ (v_a + v_f) * n))‖ ≤
      C_sh * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * (↑(v_a + v_f) + 1) *
        ((2 : ℝ) ^ (v_a + v_f)) ^ ((1 : ℝ) / 4) * Kw ^ 2 *
        (Q_lev * B * (a_odd : ℝ)) ^ δ * (a_odd : ℝ) ^ 2 *
        ((if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ)) * Br_clean) := by
    rw [← hpull_log]
    exact hSh_app
  refine (mul_le_mul_of_nonneg_left hSh_clean (by positivity)).trans ?_
  calc _ = (C_sh * (1 + X_ref) ^ 4 * (a_odd : ℝ) ^ 2 * Kw ^ 2) *
          (((K₁ : ℝ) * Real.sqrt (16 * R₀)) *
            ((1 + |Real.log X_ref|) * (((v_a + v_f : ℕ) : ℝ) + 1) *
              (if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ))) *
            (Q_lev * B * (a_odd : ℝ)) ^ δ * ((2 : ℝ) ^ (v_a + v_f)) ^ ((1 : ℝ) / 4)) * Br_clean := by
          ac_rfl
    _ ≤ (C_sh * 16 * (a_odd : ℝ) ^ 2 * Kw ^ 2) * (P_ext * Br_clean) := by
          have h1 : (C_sh * (1 + X_ref) ^ 4 * (a_odd : ℝ) ^ 2 * Kw ^ 2) ≤ C_sh * 16 * (a_odd : ℝ) ^ 2 * Kw ^ 2 := by gcongr
          have h2 : (((K₁ : ℝ) * Real.sqrt (16 * R₀)) *
              ((1 + |Real.log X_ref|) * (((v_a + v_f : ℕ) : ℝ) + 1) *
                (if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ))) *
              (Q_lev * B * (a_odd : ℝ)) ^ δ * ((2 : ℝ) ^ (v_a + v_f)) ^ ((1 : ℝ) / 4)) ≤ P_ext := by
            unfold P_ext
            have hnn_log : 0 ≤ (1 + |Real.log X_ref|) * (((v_a + v_f : ℕ) : ℝ) + 1) *
                (if can_bil then (1 : ℝ) else Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ)) := by
              split_ifs <;> positivity
            gcongr
          calc _ ≤ (C_sh * 16 * (a_odd : ℝ) ^ 2 * Kw ^ 2) * P_ext * Br_clean := by gcongr
            _ = _ := by ring
    _ ≤ (C_sh * 16 * (a_odd : ℝ) ^ 2 * Kw ^ 2) * (200 * B_targ) :=
          mul_le_mul_of_nonneg_left hbranch_le (by positivity)
    _ = (C_sh * 16 * (a_odd : ℝ) ^ 2 * 200) * (Kw ^ 2 * B_targ) := by ring
    _ ≤ C_c2a * (Kw ^ 2 * B_targ) := mul_le_mul_of_nonneg_right hC_step (by positivity)
    _ = _ := by unfold B_targ; ring

end
end Bfi47

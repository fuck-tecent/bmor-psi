import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LFunctionAuxLocal
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LFunctionAuxInterp

/- DoubleSieve5LFunction -/
section SourceDoubleSieve5LFunction

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LFunction to compiler version 4.36.0 in namespace WangDS. -/

/-! Subpower estimates for Dirichlet L-functions in a fixed strip to the
right of the critical line. -/

open Complex DirichletCharacter

namespace WangDS
namespace DS5LFunction

private theorem norm_line_two_sub_le (s : ℂ) (hl : 1 / 2 ≤ s.re) (hr : s.re ≤ 2)
    (h : 1 / 10 ≤ ‖s - 1‖) :
    ‖2 + (s.im : ℂ) * I - 1‖ ≤ 16 * ‖s - 1‖ := by
  let w : ℂ := 2 + (s.im : ℂ) * I
  have hw : w - s = ((2 - s.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [w, sub_re, sub_im]
  calc
    ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
    _ = 2 - s.re + ‖s - 1‖ := by rw [hw, Complex.norm_of_nonneg (sub_nonneg.mpr hr)]
    _ ≤ _ := by linarith

end DS5LFunction

open DS5LFunction in
theorem ds5_lfunction_subpower (H : DirichletLZerosOnLine)
    (κ ε : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ s : ℂ, 1 / 2 + κ ≤ s.re → s.re ≤ 2 →
        (χ ≠ 1 ∨ 1 / 10 ≤ ‖s - 1‖) →
        ‖LFunction χ s‖ ≤ C * ((q : ℝ) * (|s.im| + 2)) ^ ε := by
  obtain ⟨A, hA, hlocal⟩ := regularL_logDeriv_bound H (δ := κ / 2) (by linarith)
  obtain ⟨B, hB, hright⟩ := regularL_logDeriv_line_two H
  obtain ⟨D, hD, hbase⟩ := lFunction_line_two
  let J : ℝ := 4 * (2 * A + B + 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨C, hC, hsub⟩ := exp_log_rpow_subpower (A := J) (a := 1 - κ / 4) hJ.le
    (by linarith) (by linarith) hε
  refine ⟨16 * D * C, by positivity, fun q _ χ s hl hr hp => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let w : ℂ := 2 + (s.im : ℂ) * I
  let Q : ℝ := q * (|s.im| + 2)
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [abs_nonneg s.im]
  have hdiff := differentiable_regularL χ
  have hanalytic (z : ℂ) (hz : 1 / 2 < z.re) :
      DifferentiableAt ℂ (logDeriv (regularL χ)) z :=
    ((hdiff.analyticAt z).deriv.differentiableAt).div (hdiff z) (regularL_ne_zero H χ hz)
  have hlocal' (z : ℂ) (hz : 1 / 2 + κ ≤ z.re) (hz' : z.re ≤ 2) :
      ‖logDeriv (regularL χ) z‖ ≤
        (J / 2) * (1 + Real.log ((q : ℝ) * (|z.im| + 2))) ^ (1 - κ / 4) := by
    convert interpolate_logDeriv hq hκ hκ' hA hB (hlocal q χ) (hright q χ) hanalytic hz hz'
      using 1
    dsimp [J]
    ring
  have hw2 : w.re = 2 := by simp [w]
  have hsw := log_norm_compare (f := regularL χ) (A := J / 2 * (1 + Real.log Q) ^ (1 - κ / 4)) hr
    (fun u _ => hdiff _) (fun u hu => regularL_ne_zero H χ (by simp; linarith [hu.1]))
    (fun u hu => by
      have hu' : 1 / 2 + κ ≤ u := hl.trans hu.1
      have hure : ((u : ℂ) + (s.im : ℂ) * I).re = u := by simp
      simpa [Q] using hlocal' (u + (s.im : ℂ) * I) (hure.symm ▸ hu') (hure.symm ▸ hu.2))
  have he := (hsub Q hQ)
  have hL : Real.log ‖regularL χ s‖ ≤ Real.log ‖regularL χ w‖ +
      J * (1 + Real.log Q) ^ (1 - κ / 4) := by
    have hn : 0 ≤ J / 2 * (1 + Real.log Q) ^ (1 - κ / 4) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Real.log_nonneg hQ]) _)
    have hdist : 2 - s.re ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left hdist hn
    dsimp [w] at hsw ⊢
    linarith
  have hnorm : ‖regularL χ s‖ ≤ ‖regularL χ w‖ * (C * Q ^ ε) := by
    have hs0 := norm_pos_iff.mpr (regularL_ne_zero H χ (by linarith : 1 / 2 < s.re))
    have hw0 := norm_pos_iff.mpr (regularL_ne_zero H χ (by rw [hw2]; norm_num))
    calc
      _ = Real.exp (Real.log ‖regularL χ s‖) := (Real.exp_log hs0).symm
      _ ≤ _ := Real.exp_le_exp.mpr hL
      _ = ‖regularL χ w‖ * Real.exp (J * (1 + Real.log Q) ^ (1 - κ / 4)) := by
        rw [Real.exp_add, Real.exp_log hw0]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (norm_nonneg _)
  by_cases hχ1 : χ = 1
  · have hs1 : s ≠ 1 := by
      intro e
      have := hp.resolve_left (fun h => h hχ1)
      subst s
      norm_num at this
    have hw1 : w ≠ 1 := fun e => by rw [e] at hw2; norm_num at hw2
    rw [regularL, ite_eq_left hχ1, LFunctionTrivChar₁, Function.update_of_ne hs1,
      Function.update_of_ne hw1, norm_mul, norm_mul] at hnorm
    have hratio := norm_line_two_sub_le s (by linarith) hr (hp.resolve_left (fun h => h hχ1))
    have hwB := hbase q χ w hw2
    have hspos : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
    apply le_of_mul_le_mul_left ?_ hspos
    calc
      ‖s - 1‖ * ‖LFunction χ s‖ ≤ (‖w - 1‖ * ‖LFunction χ w‖) * (C * Q ^ ε) := by
        simpa only [hχ1] using hnorm
      _ ≤ ((16 * ‖s - 1‖) * D) * (C * Q ^ ε) := by gcongr
      _ = _ := by ring
  · rw [regularL, ite_eq_right hχ1] at hnorm
    calc
      _ ≤ D * (C * Q ^ ε) :=
        hnorm.trans (mul_le_mul_of_nonneg_right (hbase q χ w hw2) (by positivity))
      _ ≤ (16 * D * C) * Q ^ ε := by
        rw [show 16 * D * C * Q ^ ε = 16 * (D * (C * Q ^ ε)) by ring]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)

end WangDS

end SourceDoubleSieve5LFunction

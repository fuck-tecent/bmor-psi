import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

open PowerSeries

namespace Conjectures.Goldbach.AlgfZnegFiveAux

private abbrev R := Zsqrtd (-5)

private lemma re_of_small_norm (z : R) (hz : z.norm ≤ 4) : z.im = 0 := by
  by_contra h
  have hsq : 1 ≤ z.im * z.im := by
    rcases lt_or_gt_of_ne h with hh | hh
    · have : z.im ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ z.im := by omega
      nlinarith
  rw [Zsqrtd.norm_def] at hz
  nlinarith [mul_self_nonneg z.re]

private lemma norm_ge_four (z : R) (hn : z.norm ≠ 0) (hu : ¬ IsUnit z) : 4 ≤ z.norm := by
  by_contra h
  have hi := re_of_small_norm z (by omega)
  rw [← Zsqrtd.norm_eq_one_iff' (by decide) z] at hu
  rw [Zsqrtd.norm_def, hi] at hn hu h
  have hl : -1 ≤ z.re := by
    by_contra hh
    have : z.re ≤ -2 := by omega
    nlinarith
  have hr : z.re ≤ 1 := by
    by_contra hh
    have : 2 ≤ z.re := by omega
    nlinarith
  rcases (show z.re = -1 ∨ z.re = 0 ∨ z.re = 1 by omega) with h' | h' | h' <;>
    rw [h'] at hn hu <;> first | norm_num at hn; done | norm_num at hu

private lemma re_mul_even (z w : R) (hz : z.norm = 4) : 2 ∣ (w * z).re := by
  have hi := re_of_small_norm z hz.le
  have hsq : (z.re - 2) * (z.re + 2) = 0 := by
    rw [Zsqrtd.norm_def, hi] at hz
    nlinarith
  rw [Zsqrtd.re_mul, hi, mul_zero, add_zero]
  apply dvd_mul_of_dvd_right
  rcases mul_eq_zero.mp hsq with h | h <;> omega

-- H = X times the Catalan series, so H - H² = X.
private lemma catalan_root : ∃ H : PowerSeries R, constantCoeff H = 0 ∧ H - H^2 = X := by
  let S : PowerSeries R := PowerSeries.map (Nat.castRingHom R) catalanSeries
  have hs : S ^ 2 * X + 1 = S := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] using h
  refine ⟨S * X, by simp, ?_⟩
  linear_combination -(X : PowerSeries R) * hs

end Conjectures.Goldbach.AlgfZnegFiveAux

open Conjectures.Goldbach.AlgfZnegFiveAux

theorem Conjectures.Goldbach.AlgfPseriesZnegFiveNoncomaximalDichotomy : (by
  classical
  exact Irreducible ((PowerSeries.C (⟨4, 0⟩ : Zsqrtd (-5))) +
      (PowerSeries.C (⟨1, 1⟩ : Zsqrtd (-5))) * PowerSeries.X) ∧
    ¬ Irreducible ((PowerSeries.C (⟨6, 0⟩ : Zsqrtd (-5))) + PowerSeries.X)) := by
  classical
  constructor
  · constructor
    · rw [PowerSeries.isUnit_iff_constantCoeff, ← Zsqrtd.norm_eq_one_iff' (by decide)]
      simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero]
      decide
    · intro a b hab
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
      by_contra! h
      have h0 := congrArg (constantCoeff (R := R)) hab
      simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero] at h0
      have hprod : (constantCoeff a).norm * (constantCoeff b).norm = 16 := by
        rw [← Zsqrtd.norm_mul, ← h0]
        decide
      have ha := norm_ge_four (constantCoeff a) (by intro hz; rw [hz, zero_mul] at hprod; contradiction) h.1
      have hb := norm_ge_four (constantCoeff b) (by intro hz; rw [hz, mul_zero] at hprod; contradiction) h.2
      have ha' : (constantCoeff a).norm = 4 := by nlinarith
      have hb' : (constantCoeff b).norm = 4 := by nlinarith
      have h1 := congrArg (coeff (R := R) 1) hab
      simp only [map_add, coeff_C, one_ne_zero, ite_false, coeff_C_mul, coeff_one_X, mul_one,
        zero_add, coeff_one_mul] at h1
      have hd : (2 : ℤ) ∣ 1 := by
        change (2 : ℤ) ∣ (⟨1, 1⟩ : R).re
        rw [h1, Zsqrtd.re_add]
        exact dvd_add (re_mul_even _ _ hb') (re_mul_even _ _ ha')
      omega
  · obtain ⟨H, hc, he⟩ := catalan_root
    have hmul : C (⟨6, 0⟩ : R) + X = (2 + H) * (3 - H) := by
      rw [show (⟨6, 0⟩ : R) = 6 by decide, map_ofNat, ← he]
      ring
    intro h
    rcases h.isUnit_or_isUnit hmul with hu | hu
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_add, hc, add_zero, map_ofNat,
          ← Zsqrtd.norm_eq_one_iff' (by decide)] at hu
      exact (by decide : (2 : R).norm ≠ 1) hu
    · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, hc, sub_zero, map_ofNat,
          ← Zsqrtd.norm_eq_one_iff' (by decide)] at hu
      exact (by decide : (3 : R).norm ≠ 1) hu

import Conjectures.Goldbach.Type2SixCellLossTail.PrimeArcs
import Conjectures.Goldbach.Type2SixCellLossTail.UpperBandEstimate
import Conjectures.Goldbach.Type2SixCellLossTail.LowBandEstimate
import Conjectures.Goldbach.Type2SixCellLossTail.Vaughan
import Conjectures.Goldbach.FrontierDeepMangoldtSwap

namespace SixCellTransfer

open Finset Filter MeasureTheory
open SixCellUpper.CornerFour
open SixCellUpper.CornerFour.B34
open scoped Interval Topology Classical

noncomputable section

private def J (n : ℕ) (a b : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wide n (cutB n) (cutH n))ᶜ.indicator
    (fun x => freq n a x * freq n b x * phase (-(n : ℝ)*x)) t

private theorem integrableJ (n : ℕ) (a b : ℕ → ℝ) :
    IntervalIntegrable ((wide n (cutB n) (cutH n))ᶜ.indicator
      (fun x => freq n a x * freq n b x * phase (-(n : ℝ)*x))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (fun x => freq n a x * freq n b x * phase (-(n : ℝ)*x)) := by
    unfold freq phase
    fun_prop
  exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
    (wideMeas' ..).compl

private theorem Jadd (n : ℕ) (a b c : ℕ → ℝ) :
    J n (fun m => a m + b m) c = J n a c + J n b c := by
  unfold J
  rw [← intervalIntegral.integral_add (integrableJ n a c) (integrableJ n b c)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases h : t ∈ (wide n (cutB n) (cutH n))ᶜ <;> simp [h, freq_add, add_mul]

private theorem Jcomm (n : ℕ) (a b : ℕ → ℝ) : J n a b = J n b a := by
  unfold J
  simp_rw [mul_comm (freq n a _) (freq n b _)]

private def w (n : ℕ) := band (cutU n) (cutU n) (cutT n)
private def full (n : ℕ) := tau4 (cutU n) (cutU n)
private def fourth (n : ℕ) := tau4 (cutU n) (cutT n)

noncomputable def K (n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (wide n (cutB n) (cutH n))ᶜ.indicator
    (fun x => (freq n (w n) x)^2 * phase (-(n : ℝ)*x)) t).re

private theorem K_eq (n : ℕ) : K n = (J n (w n) (w n)).re := by
  simp only [K, J, pow_two]

private theorem split_square (n : ℕ) (hn : 0 < n) :
    J n (full n) (full n) = J n (w n) (w n) +
      2 * J n (w n) (fourth n) + J n (fourth n) (fourth n) := by
  obtain ⟨hu, hm, hv⟩ := split_cut_bounds n hn
  have h : full n = fun m => w n m + fourth n m := by
    funext m
    unfold full w fourth
    rw [band_eq_sub_tails _ _ _ _ ((hu.trans hm).trans hv)]
    ring
  have right (a b c : ℕ → ℝ) :
      J n a (fun m => b m + c m) = J n a b + J n a c := by
    rw [Jcomm n a (fun m => b m + c m), Jadd, Jcomm n b a, Jcomm n c a]
  rw [h, Jadd, right, right, Jcomm n (fourth n) (w n)]
  ring

private theorem cross_small (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ‖J n (w n) (fourth n)‖ ≤ e * n := by
  have he' : 0 < e / 3 := by positivity
  obtain ⟨N, low⟩ := SixCellLowFinish.deepPairIntegral_eventually (e/3) he'
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ),
    mix_eventually (e/3) he'] with n hN hn mix
  obtain ⟨hu, hm, hv⟩ := split_cut_bounds n hn
  let P := pair n (cutU n) (cutT n) (cutB n) (cutH n)
  let L := P (band (cutU n) (cutU n) (splitCut n))
  let M := P (tau4 (cutU n) (splitCut n))
  let F := J4 n (cutU n) (cutT n) (cutB n) (cutH n)
  have hl : ‖L‖ ≤ e/3 * n := low n hN
  have hmixed : ‖M‖ ≤ e/3 * n := mix (splitCut n) (cutT n) le_rfl hv
  have hf : ‖F‖ ≤ e/3 * n := mix (cutT n) (cutT n) hv hv
  have hs : J n (w n) (fourth n) = L + M - F :=
    pair_band_split _ _ _ _ _ _ _ (hu.trans hm) hv
  rw [hs]
  linarith only [norm_sub_le (L+M) F, norm_add_le L M, hl, hmixed, hf]

theorem signed_comparison (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop, Even n → K n < -(n : ℝ)/288 →
      SixCellPrimeArcs.weightedPairs n - (n : ℝ) * SixCellArithmetic.series n < -(n : ℝ)/576 := by
  let e : ℝ := 1 / 3456
  have he : 0 < e := by norm_num [e]
  obtain ⟨N, hs⟩ := Conjectures.Goldbach.FrontierDeepMangoldtSwap e he
  obtain ⟨V, hv⟩ := SixCellVaughan.Conjectures.Goldbach.FrontierVaughanType1Elimination e he
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop V, eventually_ge_atTop (1 : ℕ),
    cross_small e he, mix_eventually e he, SixCellPrimeArcs.deep_infinite_deviation hGRH e he]
    with n hN hV hn hcross mix hdev
  intro heven hk
  let Λ := ArithmeticFunction.vonMangoldt
  have s : ‖J n Λ Λ - SixCellPrimeArcs.deepPrime n‖ ≤ e*n := hs n hN
  have v : ‖J n Λ Λ - J n (full n) (full n)‖ ≤ e*n := hv n hV
  have hx := (split_cut_bounds n hn).2.2
  have f : ‖J n (fourth n) (fourth n)‖ ≤ e*n := mix (cutT n) (cutT n) hx hx
  have eq := congrArg Complex.re (split_square n hn)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at eq
  have hsigned := abs_le.mp ((Complex.abs_re_le_norm _).trans s)
  have vsigned := abs_le.mp ((Complex.abs_re_le_norm _).trans v)
  have fc := (Complex.re_le_norm _).trans f
  have cc := (Complex.re_le_norm _).trans hcross
  have dev := (abs_le.mp (hdev heven)).1
  rw [K_eq] at hk
  simp only [Complex.sub_re] at hsigned vsigned
  dsimp only [e] at *
  linarith only [hsigned.1, vsigned.2, eq, fc, cc, dev, hk]

end

end SixCellTransfer

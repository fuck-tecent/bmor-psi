import Conjectures.Goldbach.Ogp12SmallPrimes.Desmooth

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay
open OAI.LargePrimeGaps
open scoped Classical nonZeroDivisors
noncomputable section

def InverseControl {K : Type} [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (C : ℕ → ℝ) (W : ℝ) : Prop := ∃ G : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → G s = invRiesz (qLFunction ξ) s) ∧
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ G s) ∧ StripDecay G C W

lemma smooth_layer_bound {C : ℕ → ℝ} (hC : ∀ i, 0 < C i) (p b : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (K : Type) [Field K] [NumberField K] (ξ : Ideal (𝓞 K) →*₀ ℂ), (∀ J, ‖ξ J‖ ≤ 1) →
        InverseControl ξ C (Real.log X ^ p) → ∀ n : ℕ, Real.sqrt X ≤ (n : ℝ) →
        ∀ y : ℝ, (n : ℝ) ≤ y → y ≤ 2 * n →
          ‖weightedPrefix (qMuCoeff ξ) y‖ ≤ P * n ^ 2 / Real.log X ^ b := by
  let a := p + b
  let Q := prefixConstant C (a : ℝ)
  have hQ : 0 < Q := prefixConstant_pos hC _
  refine ⟨4 * Q * 2 ^ a + 2, by positivity, ?_⟩
  filter_upwards [log_large 2, eventually_gt_atTop (1 : ℝ),
    eventually_log_rpow_le_rpow (b : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with X hl hx hb
  intro K _ _ ξ hξ hi n hn y hy hy'
  have hx0 := zero_lt_one.trans hx
  have hl0 : 0 < Real.log X := by linarith
  have hn0 : 0 < (n : ℝ) := (Real.sqrt_pos.mpr hx0).trans_le hn
  have hys : Real.sqrt X ≤ y := hn.trans hy
  have hsq1 : 1 < Real.sqrt X := by nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg X]
  have hy1 : 1 < y := hsq1.trans_le hys
  have hly := Real.log_le_log (Real.sqrt_pos.mpr hx0) hys
  rw [Real.log_sqrt hx0.le] at hly
  obtain ⟨G, hg, hana, hdecay⟩ := hi
  have hpolar : PolarSeries (qMuCoeff ξ) 0 G := by
    intro s hs
    rw [zero_mul, add_zero, hg s hs, invRiesz, LSeries_qMuCoeff_eq_inv hξ hs]
  have hw := weighted_error hC (one_le_pow₀ (by linarith : 1 ≤ Real.log X)) hana hdecay
    (fun _ hs => LSeriesSummable_qMuCoeff hξ hs) hpolar (by simp) (a : ℝ) hy1 (by linarith)
  rw [zero_mul, zero_div, sub_zero, Real.rpow_neg (by linarith : 0 ≤ Real.log y),
    Real.rpow_natCast, ← div_eq_mul_inv] at hw
  have hterm : Q * Real.log X ^ p * y ^ 2 / Real.log y ^ a ≤
      4 * Q * 2 ^ a * n ^ 2 / Real.log X ^ b := by
    calc
      _ ≤ Q * Real.log X ^ p * (2 * n : ℝ) ^ 2 / (Real.log X / 2) ^ a := by gcongr
      _ = _ := by
        rw [div_pow, show a = p + b from rfl, pow_add (Real.log X)]
        field_simp
        ring
  have hrest : y ≤ 2 * (n : ℝ) ^ 2 / Real.log X ^ b := by
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hb
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul hy' (hb.trans hn) (by positivity) (by positivity)).trans_eq (by ring)
  exact hw.trans ((add_le_add hterm hrest).trans_eq (by ring))

lemma small_layer_bound (j : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖ξ J‖ ≤ 1) → ∀ n : ℕ, 1 ≤ (n : ℝ) →
      (n : ℝ) ≤ Real.sqrt X → ‖∑ m ∈ Icc 1 n, qMuCoeff ξ m‖ ≤
        (n : ℝ) ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) / Real.log X ^ j := by
  filter_upwards [log_large 16, eventually_ge_atTop (1 : ℝ),
    eventually_log_rpow_le_rpow ((4 + j + 1 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with X hl hx hb
  intro K _ _ hK ξ hξ n hn hn'
  have hn0 := zero_lt_one.trans_le hn
  have hx0 := zero_lt_one.trans_le hx
  have hl0 : 0 < Real.log X := by linarith
  have hτ := tau_moment hn 2
  rw [Nat.floor_natCast] at hτ
  have hlog : 1 + Real.log n ≤ 2 * Real.log X := by
    have hsq : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hx0.le]
    linarith [Real.log_le_log hn0 (hn'.trans hsq)]
  have hlog' := Real.log_nonneg hn
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
    refine (Real.rpow_le_rpow hn0.le hn' (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num
  rw [Real.rpow_natCast, pow_succ, pow_add] at hb
  have hpoly : (2 * Real.log X) ^ 4 * Real.log X ^ j ≤ X ^ (1 / 8 : ℝ) := by
    rw [mul_pow, mul_assoc, mul_comm (2 ^ 4 : ℝ)]
    exact (mul_le_mul_of_nonneg_left (by norm_num; exact hl) (by positivity)).trans hb
  refine (norm_sum_le _ _).trans ((sum_le_sum fun m _ => norm_Mu_layer K hK hξ m).trans ?_)
  refine (hτ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 4) hn0.le)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (n : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) *
          ((2 * Real.log X) ^ 4 * Real.log X ^ j)) := by
      rw [← mul_assoc, ← Real.rpow_add hn0, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num,
        Real.rpow_one]; ring
    _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (X ^ (1 / 8 : ℝ) * X ^ (1 / 8 : ℝ)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

theorem sharp_layer_bound {C : ℕ → ℝ} (hC : ∀ i, 0 < C i) (p j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ J, ‖ξ J‖ ≤ 1) → InverseControl ξ C (Real.log X ^ p) →
        ∀ n : ℕ, 1 ≤ (n : ℝ) → (n : ℝ) ≤ X → ‖∑ m ∈ Icc 1 n, qMuCoeff ξ m‖ ≤
          (n : ℝ) ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) / Real.log X ^ j := by
  obtain ⟨P, hP, he⟩ := smooth_layer_bound hC p ((2 * (j + 1) + 16) + (j + 1))
  filter_upwards [eventually_ge_atTop 2, log_large 1, log_large (2 * P + 2 * 3 ^ 8),
    he, small_layer_bound j] with X hx hl hp hs ht
  intro K _ _ hK ξ hξ hi n hn hnX
  rcases le_total (n : ℝ) (Real.sqrt X) with hsmall | hbig
  · exact ht K hK ξ hξ n hn hsmall
  have h := unsmooth_tau hx hl hn hnX (j + 1) _ (norm_Mu_layer K hK hξ) (hs K ξ hξ hi n hbig)
  have hn0 := zero_lt_one.trans_le hn
  have hl0 := zero_lt_one.trans_le hl
  refine h.trans ?_
  calc
    _ ≤ Real.log X * n / Real.log X ^ (j + 1) := by gcongr
    _ = (n : ℝ) / Real.log X ^ j := by rw [pow_succ]; field_simp
    _ = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / Real.log X ^ j := by
      rw [← Real.rpow_add hn0]; norm_num
    _ ≤ _ := by gcongr

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

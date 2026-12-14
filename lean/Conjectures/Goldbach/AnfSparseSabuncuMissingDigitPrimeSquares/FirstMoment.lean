import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MajorArcs
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MinorArcs
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.KernelAndGauss
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDecomp

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Threshold g₀ and First-Moment Two-Sided Asymptotic -/

lemma exists_large_base_threshold (hGRH : GRH) :
    ∃ g₁ : ℕ, 25 ≤ g₁ ∧
      ∀ g : ℕ, g₁ ≤ g →
        10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
        8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
        (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) := by
  have _ := hGRH
  -- Every single condition holds eventually as g → ∞ by isLittleO_log_rpow_atTop!
  have h1 : ∀ᶠ g : ℕ in atTop, 10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound (by norm_num : (0 : ℝ) < 1 / 4)
    have htend : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually ho, htend.eventually (Filter.eventually_ge_atTop (20 : ℝ)),
      htend.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 20)] with g hlo h20 hr20
    have hlog_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hlo
    linarith
  have h2 : ∀ᶠ g : ℕ in atTop, 8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16000)).bound (by norm_num : (0 : ℝ) < 1 / 2)
    have htend : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually ho, htend.eventually (Filter.eventually_ge_atTop (20 : ℝ)),
      htend.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16000)).eventually_ge_atTop 20)] with g hlo h20 hr20
    have hlog_nn : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hlo
    linarith
  have h3 : ∀ᶠ g : ℕ in atTop, (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) := by
    have htend : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      htend.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16000)).eventually_ge_atTop 2)] with g hg4 hr2
    have hdiv : (g : ℝ) / ((g : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hall := (Filter.eventually_ge_atTop (25 : ℕ)).and (h1.and (h2.and h3))
  obtain ⟨g₁, hg₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨g₁, (hg₁ g₁ le_rfl).1, fun g hg => (hg₁ g hg).2⟩

set_option maxHeartbeats 800000 in
theorem first_moment_topBox (hGRH : GRH) :
    ∃ g₁ : ℕ, 25 ≤ g₁ ∧
      (∀ g : ℕ, g₁ ≤ g →
        10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
        8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
        (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
        (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000)) ∧
      ∀ g b : ℕ, g₁ ≤ g → b < g →
        ∃ k₁ : ℕ, 20 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
          (1 / 4 : ℝ) * ((topBox g b k).card : ℝ) ≤ repLambda (Nat.sqrt (g ^ k)) (topBox g b k) ∧
          repLambda (Nat.sqrt (g ^ k)) (topBox g b k) ≤ 3 * ((topBox g b k).card : ℝ) := by
  obtain ⟨g₁, hg₁25, hg₁_prop⟩ := exists_large_base_threshold hGRH
  obtain ⟨C_err, N₀, hCerr_pos, hN0_ge, hdecomp⟩ := circle_decomp_topBoxDiv hGRH
  obtain ⟨C_G, hCG_pos, hCG⟩ := norm_G_gauss_div_totient_sq_le
  obtain ⟨C_g3, hCg3_pos, hCg3⟩ := sum_G_gauss_sq_dvd_g3
  have h3' : ∀ᶠ g : ℕ in atTop, (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 100000) := by
    have htend : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      htend.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).eventually_ge_atTop 2)] with g hg4 hr2
    have hdiv : (g : ℝ) / ((g : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  -- Notice C_G and C_g3 from KernelAndGauss are existential; get a bigger g₂ matching BOTH!
  have h4' : ∀ᶠ g : ℕ in atTop, 4 * C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1) ≤ 1 / 100 := by
    have htend : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      htend.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop (800 * C_g3))] with g hg4 hrK
    have hg_split : (g : ℝ) = (g : ℝ) ^ ((1 : ℝ) / 4) * (g : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [div_le_iff₀ (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hrK (by positivity : 0 ≤ (g : ℝ) ^ ((1 : ℝ) / 4))
    linarith
  have h5' : ∀ᶠ g : ℕ in atTop, 80 * C_G * (g : ℝ) ^ ((1 : ℝ) / 50) * (g : ℝ) ^ (-(1 : ℝ) / 10) ≤ 1 / 100 := by
    have htend : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Filter.eventually_ge_atTop (4 : ℝ)),
      htend.eventually ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 25)).eventually_ge_atTop (8000 * C_G))] with g hg4 hrK
    have hexp : (g : ℝ) ^ ((1 : ℝ) / 50) * (g : ℝ) ^ (-(1 : ℝ) / 10) = ((g : ℝ) ^ ((2 : ℝ) / 25))⁻¹ := by
      rw [← Real.rpow_add (by linarith), show (1 : ℝ) / 50 + -(1 : ℝ) / 10 = -((2 : ℝ) / 25) by norm_num,
        Real.rpow_neg (by linarith)]
    rw [mul_assoc, hexp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨g₂, hg₂⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop g₁).and (h3'.and (h4'.and h5')))
  refine ⟨g₂, hg₁25.trans (hg₂ g₂ le_rfl).1, fun g hg => ?_, fun g b hg hb => ?_⟩
  · have h := hg₁_prop g ((hg₂ g₂ le_rfl).1.trans hg)
    exact ⟨h.1, h.2.1, h.2.2, (hg₂ g hg).2.1⟩
  · have hg_g1 : g₁ ≤ g := (hg₂ g₂ le_rfl).1.trans hg
    have hg_props := hg₁_prop g hg_g1
    have hg_c4 := (hg₂ g hg).2.2.1
    have hg_c5 := (hg₂ g hg).2.2.2
    have hg25 : 25 ≤ g := hg₁25.trans hg_g1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
    -- Choose k₁ large enough that all exponentially decaying terms in k are ≤ 1/100
    have hk_ev : ∀ᶠ k : ℕ in atTop,
        20 ≤ k ∧
        N₀ ≤ g ^ k ∧
        Nat.log g ((2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2) + 1 ≤ k / 4 ∧
        C_err * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) ≤ 1 / 100 ∧
        (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2 *
          (4 * ((g ^ (k / 4) : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) ≤ 1 / 100 ∧
        2 * (g : ℝ) ^ ((1 : ℝ) / 2) * ((g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) ^ (k / 4) ≤ 1 / 100 := by
      have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
      have h_N0 : ∀ᶠ k : ℕ in atTop, N₀ ≤ g ^ k := by
        filter_upwards [htend_gk.eventually_ge_atTop (N₀ : ℝ)] with k hk
        exact_mod_cast hk
      have h_log : ∀ᶠ k : ℕ in atTop,
          Nat.log g ((2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2) + 1 ≤ k / 4 := by
        filter_upwards [Filter.eventually_ge_atTop 100] with k hk
        have hfl : (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256) :=
          Nat.floor_le (by positivity)
        have hsq : ((2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2 : ℝ) < ((g ^ (k / 4 - 1) : ℕ) : ℝ) := by
          have h1 : (2 * (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ)) ^ 2 ≤
              4 * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) := by
            calc (2 * (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ)) ^ 2
                ≤ (2 * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith) 2
              _ = 4 * (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) ^ 2 := by ring
              _ = 4 * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) := by
                  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
          have h4g : (4 : ℝ) < (g : ℝ) ^ (1 : ℕ) := by norm_num; exact_mod_cast (show 4 < g by omega)
          have h2 : (g : ℝ) ^ ((k : ℝ) / 128 + 1) ≤ (g : ℝ) ^ ((k / 4 - 1 : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_
            have hnat : k + 256 ≤ 128 * (k / 4 - 1) := by omega
            have hR : (k : ℝ) + 256 ≤ 128 * ((k / 4 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h3 : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) = (g : ℝ) ^ ((k : ℝ) / 128) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]; congr 1; ring
          conv_rhs => rw [Nat.cast_pow, ← Real.rpow_natCast]
          calc ((2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2 : ℝ)
              ≤ 4 * (g : ℝ) ^ ((k : ℝ) / 128) := by rw [← h3]; exact_mod_cast h1
            _ < (g : ℝ) ^ (1 : ℕ) * (g : ℝ) ^ ((k : ℝ) / 128) :=
                mul_lt_mul_of_pos_right h4g (by positivity)
            _ = (g : ℝ) ^ ((k : ℝ) / 128 + 1) := by
                rw [pow_one, mul_comm, Real.rpow_add hg_pos, Real.rpow_one]
            _ ≤ (g : ℝ) ^ ((k / 4 - 1 : ℕ) : ℝ) := h2
        have hnat_lt : (2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2 < g ^ (k / 4 - 1) := by
          exact_mod_cast hsq
        have hlog_lt : Nat.log g ((2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2) < k / 4 - 1 := by
          by_cases hz : (2 * Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256))) ^ 2 = 0
          · rw [hz, Nat.log_zero_right]; omega
          · exact (Nat.log_lt_iff_lt_pow (by omega) hz).mpr hnat_lt
        omega
      have h_err1 : ∀ᶠ k : ℕ in atTop,
          C_err * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1)) ≤ 1 / 100 := by
        have ht : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4000)) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4000)).comp htend_gk
        let K := 100 * C_err * (2 * (g : ℝ) / ((g : ℝ) - 1))
        filter_upwards [ht.eventually_ge_atTop (max 1 K)] with k hk
        have hkK : K ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) := (le_max_right 1 K).trans hk
        have hneg : ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 4000) = (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4000))⁻¹ := by
          rw [show -(1 : ℝ) / 4000 = -((1 : ℝ) / 4000) by ring, Real.rpow_neg (by positivity)]
        rw [hneg]
        have hpos : 0 < ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) := lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans hk)
        calc C_err * (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4000))⁻¹ * (2 * (g : ℝ) / ((g : ℝ) - 1))
            = (K / 100) / ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4000) := by dsimp only [K]; field_simp [hpos.ne']
          _ ≤ 1 / 100 := by rw [div_le_iff₀ hpos]; linarith
      have h_err2 : ∀ᶠ k : ℕ in atTop,
          (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2 *
            (4 * ((g ^ (k / 4) : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) ≤ 1 / 100 := by
        have ht : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp htend_gk
        filter_upwards [Filter.eventually_ge_atTop 20, ht.eventually_ge_atTop (400 * Real.sqrt (g : ℝ))] with k hk hkbig
        have hQ02 : (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2 ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) := by
          calc (Nat.floor (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) : ℝ) ^ 2
              ≤ (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 256)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
            _ = ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
        have hgr : ((g ^ (k / 4) : ℕ) : ℝ) ≤ ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hg_gt1.le ?_
          have : 4 * (k / 4) ≤ k := by omega
          have hR : 4 * ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        have hsqrt : Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) = ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ) := by
          have hk_eq : g ^ k = g ^ (k - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          rw [← Real.sqrt_eq_rpow, hk_eq, Nat.cast_mul, Real.sqrt_mul (by positivity)]
          field_simp [(Real.sqrt_pos.mpr hg_pos).ne']
        rw [hsqrt]
        have hbound : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) *
            (4 * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) / (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ))) ≤
            1 / 100 := by
          have heq : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) *
              (4 * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) / (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ))) =
              4 * Real.sqrt (g : ℝ) / ((g ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 128) := by
            have hNpos : (0 : ℝ) < ((g ^ k : ℕ) : ℝ) := by positivity
            have h1 : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
                ((g ^ k : ℕ) : ℝ) ^ ((33 : ℝ) / 128) := by rw [← Real.rpow_add hNpos]; norm_num
            have h2 : ((g ^ k : ℕ) : ℝ) ^ ((33 : ℝ) / 128) / ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) =
                (((g ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 128))⁻¹ := by
              rw [← Real.rpow_sub hNpos, show (33 : ℝ) / 128 - 1 / 2 = -((31 : ℝ) / 128) by norm_num,
                Real.rpow_neg hNpos.le]
            calc ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) *
                  (4 * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) / (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (g : ℝ)))
                = 4 * Real.sqrt (g : ℝ) * (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 128) * ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) /
                    ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) := by
                  field_simp [(Real.sqrt_pos.mpr hg_pos).ne', (Real.rpow_pos_of_pos hNpos _).ne']
              _ = 4 * Real.sqrt (g : ℝ) / ((g ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 128) := by
                  rw [h1, h2, ← div_eq_mul_inv]
          rw [heq, div_le_iff₀ (by positivity)]
          have h31 : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8) ≤ ((g ^ k : ℕ) : ℝ) ^ ((31 : ℝ) / 128) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow k g (by omega)) (by norm_num)
          linarith
        refine (mul_le_mul hQ02 ?_ (by positivity) (by positivity)).trans hbound
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgr (by norm_num)) (by positivity)
      have h_err3 : ∀ᶠ k : ℕ in atTop,
          2 * (g : ℝ) ^ ((1 : ℝ) / 2) * ((g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) ^ (k / 4) ≤ 1 / 100 := by
        have hratio_lt1 : (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1) < 1 := by
          rw [div_lt_one (by linarith)]
          have h1 : (g : ℝ) ^ ((1 : ℝ) / 4) ≤ (g : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hg_gt1.le (by norm_num)
          have h2 : (g : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (g : ℝ) := (Real.sqrt_eq_rpow _).symm
          have hg25R : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
          have hsq : Real.sqrt (g : ℝ) ≤ (g : ℝ) / 5 := by
            rw [Real.sqrt_le_left (by positivity)]; nlinarith
          linarith
        have ht0 : Tendsto (fun m : ℕ => ((g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) ^ m) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt1
        have hdiv_top : Tendsto (fun k : ℕ => k / 4) atTop atTop :=
          Filter.tendsto_atTop.mpr (fun m => Filter.eventually_atTop.mpr ⟨4 * m, fun k hk => by omega⟩)
        have hcomp := ht0.comp hdiv_top
        have heps : (0 : ℝ) < 1 / (200 * (g : ℝ) ^ ((1 : ℝ) / 2)) := by positivity
        filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hcomp) _ heps)] with k hk
        dsimp only [Function.comp_apply] at hk
        have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
        have hmul := mul_le_mul_of_nonneg_left hk.le (by positivity : 0 ≤ 2 * (g : ℝ) ^ ((1 : ℝ) / 2))
        have hsimp : 2 * (g : ℝ) ^ ((1 : ℝ) / 2) * (1 / (200 * (g : ℝ) ^ ((1 : ℝ) / 2))) = 1 / 100 := by
          field_simp [(Real.rpow_pos_of_pos hg_pos _).ne']; ring
        linarith
      filter_upwards [Filter.eventually_ge_atTop 20, h_N0, h_log, h_err1, h_err2, h_err3] with k h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.mp hk_ev
    refine ⟨k₁, (hk₁ k₁ le_rfl).1, fun k hk => ?_⟩
    obtain ⟨hk20, hN0_le, hlog_le, herr1, herr2, herr3⟩ := hk₁ k hk
    set N : ℕ := g ^ k
    set P : ℕ := Nat.sqrt N
    set Q₀ : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
    set r : ℕ := k / 4
    have hr3 : 3 ≤ r := by omega
    have htop_eq : topBoxDiv g b k 1 = topBox g b k := by
      unfold topBoxDiv; ext n; simp
    have hdec := hdecomp g b k 1 (by omega) hb (by omega) le_rfl hN0_le
    rw [htop_eq] at hdec
    -- Bound circle-method error by (1/100) * |topBox|
    have hcard_lo : ((g : ℝ) - 1) ^ k / (2 * (g : ℝ) / ((g : ℝ) - 1)) ≤ ((topBox g b k).card : ℝ) := by
      rw [card_topBox (by omega) hb (by omega), Nat.cast_mul, Nat.cast_pow]
      have htd : ((g : ℝ) - 1) / 2 ≤ ((topDigitSet g b).card : ℝ) := by
        have h1 : g - 2 ≤ (topDigitSet g b).card := card_topDigitSet_ge (by omega) hb
        have h1R : ((g - 2 : ℕ) : ℝ) ≤ ((topDigitSet g b).card : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at h1R
        have hg25R : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
        linarith
      have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hpow : ((g : ℝ) - 1) ^ k = ((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow, div_le_iff₀ (by positivity)]
      have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
        have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
        linarith
      have h1 : ((g : ℝ) - 1) ^ 2 / 2 ≤ ((topDigitSet g b).card : ℝ) * (g : ℝ) := by
        have : ((g : ℝ) - 1) ≤ (g : ℝ) := by linarith
        nlinarith
      have h2 : (((g : ℝ) - 1) * ((g : ℝ) - 1) ^ (k - 1)) * ((g : ℝ) - 1) ≤
          ((topDigitSet g b).card : ℝ) * ((g : ℝ) - 1) ^ (k - 1) * (2 * (g : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hg1_pos.le (k - 1))
        linarith
      field_simp [hg1_pos.ne']
      linarith
    have hcirc_err : C_err * (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k ≤
        (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
      have hratio : (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k ≤
          ((g : ℝ) - 1) ^ k * (N : ℝ) ^ (-(1 : ℝ) / 4000) := by
        have h8 : (8 + Real.log (g : ℝ)) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 16000) := by
          calc (8 + Real.log (g : ℝ)) ^ k
              ≤ ((g : ℝ) ^ ((1 : ℝ) / 16000)) ^ k :=
                pow_le_pow_left₀ (by linarith [Real.log_nonneg hg_gt1.le]) hg_props.2.1 k
            _ = (N : ℝ) ^ ((1 : ℝ) / 16000) := by
                dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                  ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le]; congr 1; ring
        have hgg1 : (N : ℝ) / ((g : ℝ) - 1) ^ k ≤ (N : ℝ) ^ ((1 : ℝ) / 16000) := by
          have h1 : (N : ℝ) / ((g : ℝ) - 1) ^ k = ((g : ℝ) / ((g : ℝ) - 1)) ^ k := by
            dsimp only [N]; rw [Nat.cast_pow, div_pow]
          rw [h1]
          calc ((g : ℝ) / ((g : ℝ) - 1)) ^ k
              ≤ ((g : ℝ) ^ ((1 : ℝ) / 16000)) ^ k :=
                pow_le_pow_left₀ (by positivity) hg_props.2.2 k
            _ = (N : ℝ) ^ ((1 : ℝ) / 16000) := by
                dsimp only [N]; rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
                  ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul hg_pos.le]; congr 1; ring
        have hN_le : (N : ℝ) ≤ ((g : ℝ) - 1) ^ k * (N : ℝ) ^ ((1 : ℝ) / 16000) := by
          have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
            have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
            linarith
          rwa [div_le_iff₀ (pow_pos hg1_pos k), mul_comm] at hgg1
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hexp_le : (N : ℝ) ^ ((1999 : ℝ) / 2000) * (N : ℝ) ^ ((1 : ℝ) / 16000) ≤
            (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8000) := by
          rw [← Real.rpow_add hN_pos]
          conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow k g (by omega))
            (by norm_num)
        have hcomb : (N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) ^ (-(3 : ℝ) / 8000) ≤
            (N : ℝ) ^ (-(1 : ℝ) / 4000) := by
          rw [← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow k g (by omega))
            (by norm_num)
        calc (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k
            ≤ (N : ℝ) ^ ((1999 : ℝ) / 2000) * (N : ℝ) ^ ((1 : ℝ) / 16000) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ ≤ (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8000) := hexp_le
          _ ≤ (((g : ℝ) - 1) ^ k * (N : ℝ) ^ ((1 : ℝ) / 16000)) * (N : ℝ) ^ (-(3 : ℝ) / 8000) :=
              mul_le_mul_of_nonneg_right hN_le (by positivity)
          _ = ((g : ℝ) - 1) ^ k * ((N : ℝ) ^ ((1 : ℝ) / 16000) * (N : ℝ) ^ (-(3 : ℝ) / 8000)) := by ring
          _ ≤ ((g : ℝ) - 1) ^ k * (N : ℝ) ^ (-(1 : ℝ) / 4000) :=
              mul_le_mul_of_nonneg_left hcomb (by
                have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
                have hgm : (0 : ℝ) ≤ (g : ℝ) - 1 := by linarith
                positivity)
      have hcard_mul : ((g : ℝ) - 1) ^ k ≤ (2 * (g : ℝ) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ) := by
        have hpos : (0 : ℝ) < 2 * (g : ℝ) / ((g : ℝ) - 1) := by
          have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
          have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
          positivity
        have h := (div_le_iff₀ hpos).mp hcard_lo
        linarith
      calc C_err * (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k
          = C_err * ((N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k) := by ring
        _ ≤ C_err * (((g : ℝ) - 1) ^ k * (N : ℝ) ^ (-(1 : ℝ) / 4000)) :=
            mul_le_mul_of_nonneg_left hratio hCerr_pos.le
        _ ≤ C_err * (((2 * (g : ℝ) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ)) *
              (N : ℝ) ^ (-(1 : ℝ) / 4000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_mul (by positivity)) hCerr_pos.le
        _ = (C_err * (N : ℝ) ^ (-(1 : ℝ) / 4000) * (2 * (g : ℝ) / ((g : ℝ) - 1))) *
              ((topBox g b k).card : ℝ) := by ring
        _ ≤ (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) :=
            mul_le_mul_of_nonneg_right herr1 (Nat.cast_nonneg _)
    -- Split the q ∈ (Icc 1 Q₀).filter IsAdm sum into q = 1 and q ≥ 2
    have hQ0_ge1 : 1 ≤ Q₀ := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 256) :=
        Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow k g (by omega)) (by norm_num)
      exact (Nat.le_floor_iff (by positivity)).mpr (by simpa using h1)
    have hq_split : (Finset.Icc 1 Q₀).filter IsAdm =
        insert 1 ((Finset.Icc 2 Q₀).filter IsAdm) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hadm⟩
        by_cases hq1 : q = 1
        · exact Or.inl hq1
        · exact Or.inr ⟨⟨by omega, h2⟩, hadm⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hadm⟩)
        · exact ⟨⟨le_rfl, hQ0_ge1⟩, isAdm_one⟩
        · exact ⟨⟨by omega, h2⟩, hadm⟩
    have h1_notmem : 1 ∉ (Finset.Icc 2 Q₀).filter IsAdm := by simp
    dsimp only at hdec
    rw [hq_split, Finset.sum_insert h1_notmem] at hdec
    -- q = 1 main term is ∑ n ∈ topBox, cKernel N n ∈ [(3/8) |topBox|, 2 |topBox|]
    have hq1_val : (∑ a ∈ redRes 1, (G_gauss 1 a / (Nat.totient 1 : ℂ)) ^ 2 *
        ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / ((1 : ℕ) : ℝ)))) =
        ((∑ n ∈ topBox g b k, cKernel N n : ℝ) : ℂ) := by
      have hred1 : redRes 1 = {0} := by decide
      rw [hred1, Finset.sum_singleton]
      have hG1 : G_gauss 1 0 = 1 := by simp [G_gauss, ePhase_zero]
      rw [hG1, Nat.totient_one, Nat.cast_one, div_one, one_pow, one_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun n _ => by simp [ePhase_zero])
    rw [hq1_val] at hdec
    have hmain_lo : (3 / 8 : ℝ) * ((topBox g b k).card : ℝ) ≤ ∑ n ∈ topBox g b k, cKernel N n := by
      calc (3 / 8 : ℝ) * ((topBox g b k).card : ℝ)
          = ∑ _n ∈ topBox g b k, (3 / 8 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ topBox g b k, cKernel N n := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            obtain ⟨hlo, hhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn
            have hn4 : 4 ≤ n := by
              have h1 : g ≤ g ^ (k - 1) := by
                simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ g) (by omega : 1 ≤ k - 1)
              have : 4 ≤ g ^ (k - 1) := by omega
              exact this.trans hlo
            exact cKernel_lower hn4 hhi.le
    have hmain_hi : (∑ n ∈ topBox g b k, cKernel N n) ≤ 2 * ((topBox g b k).card : ℝ) := by
      calc (∑ n ∈ topBox g b k, cKernel N n)
          ≤ ∑ _n ∈ topBox g b k, (2 : ℝ) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            obtain ⟨hlo, hhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hn
            have hn1 : 1 ≤ n := (Nat.one_le_pow (k - 1) g (by omega)).trans hlo
            exact cKernel_upper hn1 hhi.le
        _ = 2 * ((topBox g b k).card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    -- Bound the q ∈ (Icc 2 Q₀).filter IsAdm tail sum by (4/100) * |topBox|
    have htail_q : ‖∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ a ∈ redRes q,
        (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
          ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ ≤
        (4 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
      -- First apply sum_cKernel_topBox_split_le to each (q, a)
      have hterm_qa : ∀ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∀ a ∈ redRes q,
          ‖(G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
            ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ ≤
          ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
            (2 * ((topBox g b (k - r)).card : ℝ) *
              ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) +
          4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ) := by
        intro q hq a ha
        have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
        rw [norm_mul, norm_pow]
        have hsplit := sum_cKernel_topBox_split_le (k := k) (r := r) (by omega) hb (by omega) (by omega) ((a : ℝ) / (q : ℝ))
        have harg : (∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))) =
            ∑ n ∈ topBox g b k, ((cKernel (g ^ k) n : ℝ) : ℂ) * ePhase (-(((a : ℝ) / (q : ℝ)) * (n : ℝ))) := by
          refine Finset.sum_congr rfl (fun n _ => by congr 2; ring)
        rw [harg]
        have hG1 : ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 ≤ 1 := by
          rw [norm_div, Complex.norm_natCast]
          have hG_le : ‖G_gauss q a‖ ≤ (Nat.totient q : ℝ) := by
            rw [G_gauss_eq_sum_redRes]
            calc ‖∑ r ∈ redRes q, ePhase _‖ ≤ ∑ r ∈ redRes q, ‖ePhase _‖ := norm_sum_le _ _
              _ = (Nat.totient q : ℝ) := by simp [norm_ePhase, card_redRes]
          have hphi : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          have h1 : ‖G_gauss q a‖ / (Nat.totient q : ℝ) ≤ 1 := (div_le_one hphi).mpr hG_le
          nlinarith [div_nonneg (norm_nonneg (G_gauss q a)) hphi.le]
        calc ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
              ‖∑ n ∈ topBox g b k, ((cKernel (g ^ k) n : ℝ) : ℂ) * ePhase (-(((a : ℝ) / (q : ℝ)) * (n : ℝ)))‖
            ≤ ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) * ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ +
                  4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsplit (sq_nonneg _)
          _ = ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) * ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) +
              ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ)) := by ring
          _ ≤ ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) * ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) +
              4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ) := by
              nlinarith [show (0 : ℝ) ≤ 4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ) by positivity]
      -- Total cKernel-variation error over all q ≤ Q₀, a ∈ redRes q: ≤ Q₀^2 * (4 g^r / √g^(k-1)) * |topBox| ≤ (1/100) * |topBox|
      have hvar_tot : (∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ _a ∈ redRes q,
          (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ))) ≤
          (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
        have hcnt : (∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, (redRes q).card) ≤ Q₀ ^ 2 := by
          calc (∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, (redRes q).card)
              ≤ ∑ q ∈ Finset.Icc 1 Q₀, q := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans
                  (Finset.sum_le_sum (fun q _ => by rw [card_redRes]; exact Nat.totient_le q))
                intro q hq; have := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_Icc.mpr (by omega)
            _ ≤ ∑ _q ∈ Finset.Icc 1 Q₀, Q₀ := Finset.sum_le_sum (fun q hq => (Finset.mem_Icc.mp hq).2)
            _ = Q₀ ^ 2 := by simp [Nat.card_Icc, sq]
        have hsum_eq : (∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ _a ∈ redRes q,
            (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ))) =
            ((∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, (redRes q).card : ℕ) : ℝ) *
              (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        rw [hsum_eq]
        calc ((∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, (redRes q).card : ℕ) : ℝ) *
              (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ))
            ≤ (Q₀ : ℝ) ^ 2 *
                (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
          _ = ((Q₀ : ℝ) ^ 2 * (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ))) *
                ((topBox g b k).card : ℝ) := by ring
          _ ≤ (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) :=
              mul_le_mul_of_nonneg_right herr2 (Nat.cast_nonneg _)
      -- Split q ∈ (Icc 2 Q₀).filter IsAdm into 3 sets:
      --   S_dvd: q ∣ g^3
      --   S_small: ¬(q ∣ g^3) ∧ (q : ℝ) ≤ g^(1/4)
      --   S_big: ¬(q ∣ g^3) ∧ g^(1/4) < (q : ℝ)
      let S_all := (Finset.Icc 2 Q₀).filter IsAdm
      let S_dvd := S_all.filter (fun q => q ∣ g ^ 3)
      let S_small := S_all.filter (fun q => ¬ q ∣ g ^ 3 ∧ q ≤ Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4)))
      let S_big := S_all.filter (fun q => ¬ q ∣ g ^ 3 ∧ Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4)) < q)
      have hcard_fac : ((topBox g b (k - r)).card : ℝ) * ((g : ℝ) - 1) ^ r = ((topBox g b k).card : ℝ) := by
        have hnat : (topBox g b (k - r)).card * (g - 1) ^ r = (topBox g b k).card := by
          rw [card_topBox (by omega) hb (by omega), card_topBox (by omega) hb (by omega)]
          have : k - r - 1 + r = k - 1 := by omega
          rw [mul_assoc, ← pow_add, this]
        have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [← hcast, ← Nat.cast_pow, ← Nat.cast_mul, hnat]
      -- Sub-bound 1: S_dvd (q ∣ g^3) ≤ (1/100) * |topBox|
      have hS_dvd : (∑ q ∈ S_dvd, ∑ a ∈ redRes q,
          ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
            (2 * ((topBox g b (k - r)).card : ℝ) *
              ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)) ≤
          (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
        have hsub : S_dvd ⊆ (g ^ 3).divisors.filter (fun q => 2 ≤ q ∧ IsAdm q) := by
          intro q hq
          obtain ⟨hqA, hqdvd⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqI, hadm⟩ := Finset.mem_filter.mp hqA
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqdvd, (pow_pos (by omega) 3).ne'⟩,
            (Finset.mem_Icc.mp hqI).1, hadm⟩
        have hpt : ∀ q ∈ S_dvd,
            (∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
              (2 * ((topBox g b (k - r)).card : ℝ) *
                ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)) ≤
            (∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2) *
              (2 * ((topBox g b k).card : ℝ) / ((g : ℝ) - 1)) := by
          intro q hq
          obtain ⟨hqA, hqdvd⟩ := Finset.mem_filter.mp hq
          have hq2 : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqA).1).1
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun a ha => ?_)
          have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
          have hF := norm_F_set_digitBox_dvd_g3_le (by omega) hb hr3 hq2 hqdvd hcop
          have hpow_eq : ((topBox g b (k - r)).card : ℝ) * ((g : ℝ) - 1) ^ (r - 1) =
              ((topBox g b k).card : ℝ) / ((g : ℝ) - 1) := by
            have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
              have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
              linarith
            rw [eq_div_iff hg1_pos.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), hcard_fac]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc 2 * ((topBox g b (k - r)).card : ℝ) * ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖
              ≤ 2 * ((topBox g b (k - r)).card : ℝ) * ((g : ℝ) - 1) ^ (r - 1) :=
                mul_le_mul_of_nonneg_left hF (by positivity)
            _ = 2 * ((topBox g b k).card : ℝ) / ((g : ℝ) - 1) := by
                rw [mul_assoc, hpow_eq]; ring
        calc (∑ q ∈ S_dvd, ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) *
                  ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖))
            ≤ (∑ q ∈ S_dvd, ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2) *
                (2 * ((topBox g b k).card : ℝ) / ((g : ℝ) - 1)) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt
          _ ≤ (∑ q ∈ (g ^ 3).divisors.filter (fun q => 2 ≤ q ∧ IsAdm q),
                ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2) *
                (2 * ((topBox g b k).card : ℝ) / ((g : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity)
          _ ≤ (C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4)) * (2 * ((topBox g b k).card : ℝ) / ((g : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (hCg3 g (by omega)) (by positivity)
          _ ≤ (4 * C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ) := by
              have h1 : (C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4)) * (2 * ((topBox g b k).card : ℝ) / ((g : ℝ) - 1)) =
                  (2 * C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) * ((topBox g b k).card : ℝ) := by ring
              rw [h1]
              have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
              have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
              have hnn : (0 : ℝ) ≤ 2 * C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1) := by positivity
              exact mul_le_mul_of_nonneg_right
                (by linarith [show 4 * C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1) =
                  2 * (2 * C_g3 * (g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) by ring])
                (Nat.cast_nonneg _)
          _ ≤ (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) :=
              mul_le_mul_of_nonneg_right hg_c4 (Nat.cast_nonneg _)
      -- Sub-bound 2: S_small (¬(q ∣ g^3), q ≤ g^(1/4)) ≤ (1/100) * |topBox|
      have hS_small : (∑ q ∈ S_small, ∑ a ∈ redRes q,
          ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
            (2 * ((topBox g b (k - r)).card : ℝ) *
              ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)) ≤
          (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
        have hpt : ∀ q ∈ S_small, ∀ a ∈ redRes q,
            ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
              (2 * ((topBox g b (k - r)).card : ℝ) *
                ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) ≤
            2 * ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4) := by
          intro q hq a ha
          obtain ⟨hqA, hndvd, hqle⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqI, hadm⟩ := Finset.mem_filter.mp hqA
          have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hqI).1
          have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
          have hqR_le : (q : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 4) :=
            (by exact_mod_cast hqle : (q : ℝ) ≤ (Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4)) : ℝ)).trans
              (Nat.floor_le (by positivity))
          -- Since IsAdm q and ¬(q ∣ g^3), q has a prime factor not dividing g
          have hp_ex : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ p ∣ g := by
            by_contra hall
            push_neg at hall
            obtain ⟨e, he3, m, hm_odd, hm_sq, rfl⟩ := hadm
            have hmdvd : m ∣ g := by
              rw [← Nat.prod_primeFactors_of_squarefree hm_sq]
              have hsub_pf : m.primeFactors ⊆ g.primeFactors := by
                intro p hp
                have hpr := Nat.prime_of_mem_primeFactors hp
                have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
                exact Nat.mem_primeFactors.mpr ⟨hpr, hall p hpr (dvd_mul_of_dvd_right hpm _), by omega⟩
              exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf).trans (Nat.prod_primeFactors_dvd g)
            have h2dvd : 2 ^ e ∣ g ^ 2 ∨ (e = 3 ∧ 2 ∣ g) := by
              by_cases he0 : e = 0
              · left; simp [he0]
              · have h2q : 2 ∣ 2 ^ e * m := dvd_mul_of_dvd_left (dvd_pow_self 2 he0) m
                have h2g : 2 ∣ g := hall 2 Nat.prime_two h2q
                by_cases he3' : e = 3
                · exact Or.inr ⟨he3', h2g⟩
                · left
                  have h1 : 2 ^ e ∣ 2 ^ 2 := Nat.pow_dvd_pow 2 (by omega)
                  exact h1.trans (pow_dvd_pow_of_dvd h2g 2)
            have hqdvd : 2 ^ e * m ∣ g ^ 3 := by
              rcases h2dvd with h2g2 | ⟨rfl, h2g⟩
              · rw [show g ^ 3 = g ^ 2 * g by ring]
                exact mul_dvd_mul h2g2 hmdvd
              · have hcop2m : Nat.Coprime (2 ^ 3) m := by
                  have h2ndvd : ¬ 2 ∣ m := by intro h; obtain ⟨t, ht⟩ := hm_odd; omega
                  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left 3
                have h8g3 : 2 ^ 3 ∣ g ^ 3 := pow_dvd_pow_of_dvd h2g 3
                have hmg3 : m ∣ g ^ 3 := hmdvd.trans (dvd_pow_self g (by norm_num))
                exact hcop2m.mul_dvd_of_dvd_of_dvd h8g3 hmg3
            exact hndvd hqdvd
          have hF := norm_F_set_digitBox_not_dvd_g3_le (r := r) (by omega) hb hq2 hqR_le hcop hp_ex
          have hG1 : ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 ≤ 1 := by
            rw [norm_div, Complex.norm_natCast]
            have hG_le : ‖G_gauss q a‖ ≤ (Nat.totient q : ℝ) := by
              rw [G_gauss_eq_sum_redRes]
              calc ‖∑ r ∈ redRes q, ePhase _‖ ≤ ∑ r ∈ redRes q, ‖ePhase _‖ := norm_sum_le _ _
                _ = (Nat.totient q : ℝ) := by simp [norm_ePhase, card_redRes]
            have hphi : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            have h1 : ‖G_gauss q a‖ / (Nat.totient q : ℝ) ≤ 1 := (div_le_one hphi).mpr hG_le
            nlinarith [div_nonneg (norm_nonneg (G_gauss q a)) hphi.le]
          calc ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) *
                  ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)
              ≤ 1 * (2 * ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4)) :=
                mul_le_mul hG1 (mul_le_mul_of_nonneg_left hF (by positivity)) (by positivity) zero_le_one
            _ = 2 * ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4) := one_mul _
        have hcnt : ((∑ q ∈ S_small, (redRes q).card : ℕ) : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 2) := by
          set M_s : ℕ := Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4))
          have hnat : ∑ q ∈ S_small, (redRes q).card ≤ M_s ^ 2 := by
            calc ∑ q ∈ S_small, (redRes q).card
                ≤ ∑ q ∈ Finset.Icc 1 M_s, q := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans
                    (Finset.sum_le_sum (fun q _ => by rw [card_redRes]; exact Nat.totient_le q))
                  intro q hq
                  obtain ⟨hqA, _, hqle⟩ := Finset.mem_filter.mp hq
                  exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqA).1).1; omega, hqle⟩
              _ ≤ ∑ _q ∈ Finset.Icc 1 M_s, M_s := Finset.sum_le_sum (fun q hq => (Finset.mem_Icc.mp hq).2)
              _ = M_s ^ 2 := by simp [Nat.card_Icc, sq]
          calc ((∑ q ∈ S_small, (redRes q).card : ℕ) : ℝ)
              ≤ (M_s : ℝ) ^ 2 := by exact_mod_cast hnat
            _ ≤ ((g : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
            _ = (g : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hg_pos.le]; norm_num
        have hrew_r : ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4) =
            ((topBox g b k).card : ℝ) * ((g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) ^ r := by
          have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
            have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
            linarith
          rw [div_pow, ← Real.rpow_natCast _ r, ← Real.rpow_mul hg_pos.le, ← hcard_fac]
          have : (1 : ℝ) / 4 * (r : ℝ) = (r : ℝ) / 4 := by ring
          rw [this]
          field_simp [(pow_pos hg1_pos r).ne']
        calc (∑ q ∈ S_small, ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) *
                  ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖))
            ≤ ∑ q ∈ S_small, ∑ _a ∈ redRes q,
                (2 * ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4)) :=
              Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun a ha => hpt q hq a ha))
          _ = ((∑ q ∈ S_small, (redRes q).card : ℕ) : ℝ) *
                (2 * ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4)) := by
              simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
          _ ≤ (g : ℝ) ^ ((1 : ℝ) / 2) * (2 * ((topBox g b (k - r)).card : ℝ) * (g : ℝ) ^ ((r : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_right hcnt (by positivity)
          _ = (2 * (g : ℝ) ^ ((1 : ℝ) / 2) * ((g : ℝ) ^ ((1 : ℝ) / 4) / ((g : ℝ) - 1)) ^ r) *
                ((topBox g b k).card : ℝ) := by rw [mul_assoc, hrew_r]; ring
          _ ≤ (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) :=
              mul_le_mul_of_nonneg_right herr3 (Nat.cast_nonneg _)
      -- Sub-bound 3: S_big (q > ⌊g^(1/4)⌋) ≤ (1/100) * |topBox| via dyadic_farey_F_low_bound!
      have hS_big : (∑ q ∈ S_big, ∑ a ∈ redRes q,
          ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
            (2 * ((topBox g b (k - r)).card : ℝ) *
              ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)) ≤
          (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
        set q_min : ℕ := Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4)) + 1
        have hqmin2 : 2 ≤ q_min := by
          have h1 : (1 : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hg_gt1.le (by norm_num)
          have : 1 ≤ Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4)) := (Nat.le_floor_iff (by positivity)).mpr (by simpa using h1)
          omega
        have hqmin_ge : (g : ℝ) ^ ((1 : ℝ) / 4) ≤ (q_min : ℝ) := by
          dsimp only [q_min]; push_cast; exact (Nat.lt_floor_add_one _).le
        have hsub_big : S_big ⊆ Finset.Icc q_min Q₀ := by
          intro q hq
          obtain ⟨hqA, _, hqgt⟩ := Finset.mem_filter.mp hq
          have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hqA).1
          exact Finset.mem_Icc.mpr ⟨by omega, hqI.2⟩
        have hdy := dyadic_farey_F_low_bound (by omega) hb hg_props.1 hqmin2 hlog_le
          (W := C_G) hCG_pos.le (fun q => C_G * (q : ℝ) ^ (-(1 : ℝ) / 2))
          (fun q _ => ⟨by positivity, le_rfl⟩)
        have hterm_big : ∀ q ∈ S_big,
            (∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
              (2 * ((topBox g b (k - r)).card : ℝ) *
                ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)) ≤
            2 * ((topBox g b (k - r)).card : ℝ) *
              ((C_G * (q : ℝ) ^ (-(1 : ℝ) / 2)) *
                ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) := by
          intro q hq
          obtain ⟨hqA, _, _⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqI, hadm⟩ := Finset.mem_filter.mp hqA
          have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hqI).1; omega
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum (fun a ha => ?_)
          have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
          have hG := (hCG q a hq1 hcop hadm).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) (by norm_num : -(3 : ℝ) / 4 ≤ -(1 : ℝ) / 2))
            hCG_pos.le)
          have hnn : 0 ≤ 2 * ((topBox g b (k - r)).card : ℝ) *
              ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ := by positivity
          have := mul_le_mul_of_nonneg_right hG hnn
          linarith
        have hqmin_rpow : (q_min : ℝ) ^ (-(2 : ℝ) / 5) ≤ (g : ℝ) ^ (-(1 : ℝ) / 10) := by
          calc (q_min : ℝ) ^ (-(2 : ℝ) / 5)
              ≤ ((g : ℝ) ^ ((1 : ℝ) / 4)) ^ (-(2 : ℝ) / 5) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hqmin_ge (by norm_num)
            _ = (g : ℝ) ^ (-(1 : ℝ) / 10) := by rw [← Real.rpow_mul hg_pos.le]; norm_num
        calc (∑ q ∈ S_big, ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) *
                  ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖))
            ≤ 2 * ((topBox g b (k - r)).card : ℝ) *
                ∑ q ∈ S_big, (C_G * (q : ℝ) ^ (-(1 : ℝ) / 2)) *
                  ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_big
          _ ≤ 2 * ((topBox g b (k - r)).card : ℝ) *
                ∑ q ∈ Finset.Icc q_min Q₀, (C_G * (q : ℝ) ^ (-(1 : ℝ) / 2)) *
                  ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_big
                  (fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))))
                (by positivity)
          _ ≤ 2 * ((topBox g b (k - r)).card : ℝ) *
                (20 * C_G * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (q_min : ℝ) ^ (-(2 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hdy (by positivity)
          _ ≤ 2 * ((topBox g b (k - r)).card : ℝ) *
                (20 * C_G * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (g : ℝ) ^ (-(1 : ℝ) / 10)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hqmin_rpow (by
                  have h25 : (25 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg25
                  have hgm : (0 : ℝ) ≤ (g : ℝ) - 1 := by linarith
                  positivity))
                (by positivity)
          _ = (40 * C_G * (g : ℝ) ^ ((1 : ℝ) / 50) * (g : ℝ) ^ (-(1 : ℝ) / 10)) *
                (((topBox g b (k - r)).card : ℝ) * ((g : ℝ) - 1) ^ r) := by ring
          _ ≤ (80 * C_G * (g : ℝ) ^ ((1 : ℝ) / 50) * (g : ℝ) ^ (-(1 : ℝ) / 10)) *
                ((topBox g b k).card : ℝ) := by
              rw [hcard_fac]
              have hnn : (0 : ℝ) ≤ 40 * C_G * (g : ℝ) ^ ((1 : ℝ) / 50) * (g : ℝ) ^ (-(1 : ℝ) / 10) := by positivity
              exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          _ ≤ (1 / 100 : ℝ) * ((topBox g b k).card : ℝ) :=
              mul_le_mul_of_nonneg_right hg_c5 (Nat.cast_nonneg _)
      -- Partition S_all = S_dvd ∪ S_small ∪ S_big
      have hpart_S : ∀ f : ℕ → ℝ,
          (∑ q ∈ S_all, f q) = (∑ q ∈ S_dvd, f q) + (∑ q ∈ S_small, f q) + (∑ q ∈ S_big, f q) := by
        intro f
        have h1 := (Finset.sum_filter_add_sum_filter_not S_all (fun q => q ∣ g ^ 3) f).symm
        have h2 := (Finset.sum_filter_add_sum_filter_not (S_all.filter (fun q => ¬ q ∣ g ^ 3))
          (fun q => q ≤ Nat.floor ((g : ℝ) ^ ((1 : ℝ) / 4))) f).symm
        rw [h1, h2]
        simp only [S_dvd, S_small, S_big, Finset.filter_filter, not_le]
        ring
      calc ‖∑ q ∈ S_all, ∑ a ∈ redRes q,
              (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
                ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))‖
          ≤ ∑ q ∈ S_all, ∑ a ∈ redRes q,
              ‖(G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
                ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
        _ ≤ ∑ q ∈ S_all, ∑ a ∈ redRes q,
              (‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
                (2 * ((topBox g b (k - r)).card : ℝ) *
                  ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) +
                4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ)) :=
            Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun a ha => hterm_qa q hq a ha))
        _ = (∑ q ∈ S_all, ∑ a ∈ redRes q, ‖G_gauss q a / (Nat.totient q : ℂ)‖ ^ 2 *
              (2 * ((topBox g b (k - r)).card : ℝ) *
                ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)) +
            (∑ q ∈ S_all, ∑ _a ∈ redRes q,
              (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun q _ => Finset.sum_add_distrib)
        _ ≤ (4 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
            rw [hpart_S]
            linarith
    -- Combine main term + htail_q + hcirc_err via real part!
    have hre_diff : |repLambda P (topBox g b k) - ∑ n ∈ topBox g b k, cKernel N n| ≤
        (5 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
      have h1 : ‖((repLambda P (topBox g b k) : ℝ) : ℂ) - ((∑ n ∈ topBox g b k, cKernel N n : ℝ) : ℂ)‖ ≤
          (5 / 100 : ℝ) * ((topBox g b k).card : ℝ) := by
        have htri : ‖((repLambda P (topBox g b k) : ℝ) : ℂ) - ((∑ n ∈ topBox g b k, cKernel N n : ℝ) : ℂ)‖ ≤
            ‖((repLambda P (topBox g b k) : ℝ) : ℂ) -
              (((∑ n ∈ topBox g b k, cKernel N n : ℝ) : ℂ) +
                ∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ a ∈ redRes q,
                  (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
                    ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))))‖ +
            ‖∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ a ∈ redRes q,
              (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
                ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ := by
          have := norm_add_le
            (((repLambda P (topBox g b k) : ℝ) : ℂ) -
              (((∑ n ∈ topBox g b k, cKernel N n : ℝ) : ℂ) +
                ∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ a ∈ redRes q,
                  (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
                    ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))))
            (∑ q ∈ (Finset.Icc 2 Q₀).filter IsAdm, ∑ a ∈ redRes q,
              (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
                ∑ n ∈ topBox g b k, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))))
          convert this using 2; ring
        linarith [hdec.trans hcirc_err]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    rw [abs_le] at hre_diff
    constructor <;> linarith

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

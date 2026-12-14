import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

private theorem selected_last_lower (P Q X : ℝ) (hX : 1 ≤ X)
    (hP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hJ : 8 ≤ mellinBandCount Q (Real.sqrt (Real.log X)) hQ) :
    (Real.log X) ^ (1 / 4 : ℝ) ≤
      Real.log (mrtBandLower P Q (mellinBandCount Q (Real.sqrt (Real.log X)) hQ)) := by
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  have hh := (mellinBandCount_next Q _ hQ).le.trans (next_band_log_le_lower_sq hP hQ hJ)
  have hL : 0 ≤ Real.log (mrtBandLower P Q J) := by
    simp only [mrtBandLower, Real.log_exp]
    positivity
  have hr := (Real.sqrt_le_iff).mpr ⟨hL, hh⟩
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.log_nonneg hX)] at hr
  convert hr using 1
  norm_num

private theorem selected_bin_cap :
    ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ (1253 : ℝ) + 1 ≤ X ^ (1 / 30 : ℝ) := by
  have hh := (log_power_div_power_tendsto_zero 1253 (by norm_num : (0 : ℝ) < 1 / 30)).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)).eventually_ge_atTop 2
  filter_upwards [hh, h₂, eventually_gt_atTop (0 : ℝ)] with X h₁ h₂ hX
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hX _)] at h₁
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem selected_band_samples :
    ∀ᶠ X : ℝ in atTop, ∀ P Q : ℝ, 1 ≤ Real.log P → ∀ hQ : 1 ≤ Real.log Q,
      let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      let D := canonicalMellinBands P Q (1 / 12)
      8 ≤ J → 2 ≤ mrtBaseResolution P Q (1 / 12) →
      mrtBaseResolution P Q (1 / 12) ≤ (Real.log X) ^ (1250 : ℝ) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ X) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) →
      (∀ t ∈ S, t ∈ mrtNoSmallBand D.bins (D.polynomial f) D.threshold J) →
      (S.card : ℝ) ≤ X ^ (9 / 20 : ℝ) := by
  filter_upwards [mellin_endpoint_scales, growing_prime_samples, selected_bin_cap,
    eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hscale hsamples hcap hX hXL
  intro P Q hP hQ
  dsimp only
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  let D := canonicalMellinBands P Q (1 / 12)
  intro hJ hH hHmax f hf S hS hsep hres
  let H := mrtResolution P Q (1 / 12) J
  let V := fun k => S.filter (fun t => D.threshold (J - 1) k ≤ ‖D.polynomial f (J - 1) k t‖)
  have hJ' : 8 ≤ J := hJ
  have hJid : J - 1 + 1 = J := by omega
  have hlast := selected_last_lower P Q X hX hP hQ hJ'
  have hQJ : mrtBandUpper Q J ≤ Real.exp (Real.sqrt (Real.log X)) := by
    simpa only [hJid] using mellinBandCount_good Q _ hQ (show J - 1 < J by omega)
  have hH₂ : 2 ≤ H := by simpa only [hJid] using canonical_resolution_ge_two hH (J - 1)
  have hH₀ : 0 < H := by linarith
  have hP₀ : 0 < mrtBandLower P Q J := Real.exp_pos _
  have hQ₀ : 1 ≤ mrtBandUpper Q J := Real.one_le_exp (by positivity)
  have hroot : Real.sqrt (Real.log X) ≤ Real.log X := by
    simpa only [Real.sqrt_eq_rpow] using Real.rpow_le_self_of_one_le hXL
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hJL : (J : ℝ) ≤ Real.log X := by
    have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one hQ₀) hQJ
    rw [Real.log_exp] at hh
    exact (mrt_band_index_le_log_upper Q J (by omega) hQ).trans (hh.trans hroot)
  have hLP : 0 < Real.log X := by linarith
  have hH' : H ≤ (Real.log X) ^ (1252 : ℝ) := by
    calc
      H ≤ (Real.log X) ^ 2 * (Real.log X) ^ (1250 : ℝ) := by
        unfold H mrtResolution
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hJL 2) hHmax
          (mrtBaseResolution_pos _ _ _).le (sq_nonneg _)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hLP]; norm_num
  have hbina : D.bins (J - 1) = mrtLogBins H (mrtBandLower P Q J) (mrtBandUpper Q J) := by
    simp only [D, canonicalMellinBands, H, hJid]
  have hcount : ((D.bins (J - 1)).card : ℝ) ≤ X ^ (1 / 30 : ℝ) := by
    rw [hbina]
    have hh := mrt_log_bin_card (P := mrtBandLower P Q J) hH₀.le hQ₀
    have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one hQ₀) hQJ
    rw [Real.log_exp] at hl
    apply hh.trans
    apply le_trans _ hcap
    have hm := mul_le_mul hH' (hl.trans hroot) (Real.log_nonneg hQ₀) (by positivity)
    rw [show (1253 : ℝ) = 1252 + 1 by norm_num, Real.rpow_add_one hLP.ne']
    exact add_le_add hm le_rfl
  have hcover : S ⊆ (D.bins (J - 1)).biUnion V := by
    intro t ht
    obtain ⟨k, hk, hlarge⟩ := mrt_no_small_band_large_witness D.bins (D.polynomial f)
      D.threshold (show J - 1 < J by omega) (hres t ht)
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨ht, hlarge.le⟩⟩
  have hbounded (k : ℕ) (hk : k ∈ D.bins (J - 1)) : ((V k).card : ℝ) ≤ X ^ (5 / 12 : ℝ) := by
    let a := mrtPrimeLogLower H k
    let M := ⌈2 * a⌉₊
    have hends := mrt_log_bin_endpoints (by linarith : 1 ≤ H) hP₀ hQ₀ (hbina ▸ hk)
    change Real.exp (-1) * mrtBandLower P Q J ≤ a ∧ a ≤ mrtBandUpper Q J at hends
    have halow : Real.exp ((Real.log X) ^ (1 / 4 : ℝ) - 1) ≤ a := by
      apply le_trans (b := Real.exp (Real.log (mrtBandLower P Q J) - 1))
        (Real.exp_le_exp.mpr (sub_le_sub_right hlast 1))
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hP₀, mul_comm]
      exact hends.1
    obtain ⟨hM₂, hMlog, hMlo, hMhi⟩ := hscale a halow (hends.2.trans hQJ)
    have hML : 2 * a ≤ (M : ℝ) := Nat.le_ceil _
    have ha₁ : 1 ≤ a := mrt_prime_log_lower_one hH₀ k
    have hMU : (M : ℝ) ≤ 3 * a := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * a by positivity)
      change (M : ℝ) < 2 * a + 1 at hh
      linarith
    have hv : (M : ℝ) ^ (-1 / 6 : ℝ) ≤ D.threshold (J - 1) k := by
      have hM₀ : 0 < (M : ℝ) := by linarith
      have hlog := Real.log_le_log (show 0 < a by linarith) (show a ≤ M by linarith)
      have hfa := (mrtFrequencyExponent_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (J - 1)).2
      dsimp only [D, canonicalMellinBands]
      rw [hJid]
      change (M : ℝ) ^ (-1 / 6 : ℝ) ≤ Real.exp (-mrtFrequencyExponent (1 / 12) (J - 1) * Real.log a)
      rw [Real.rpow_def_of_pos hM₀]
      apply Real.exp_le_exp.mpr
      nlinarith only [hlog, mul_le_mul_of_nonneg_right hfa (Real.log_nonneg ha₁)]
    apply hsamples M hM₂ hMlog hMlo hMhi ((D.primes (J - 1)).filter (fun p => D.bin (J - 1) p = k))
      _ f hf (D.threshold (J - 1) k) (Real.exp_pos _) hv (V k)
      (fun t ht => hS t (mem_filter.mp ht).1)
      (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy)
      (fun t ht => (mem_filter.mp ht).2)
    intro p hp
    obtain ⟨hpP, hpk⟩ := mem_filter.mp hp
    have hp' : p.Prime := mrtPrimeBand_prime hpP
    have hh := mrt_log_bin_prime_support hH₂ hp'.one_le
    have hpk' : mrtPrimeLogBin H p = k := by simpa only [D, canonicalMellinBands, hJid, H] using hpk
    rw [hpk'] at hh
    change a ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * a at hh
    exact ⟨hp', by linarith [hh.1], by exact_mod_cast hh.2.trans hML⟩
  calc
    _ ≤ (((D.bins (J - 1)).biUnion V).card : ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ k ∈ D.bins (J - 1), ((V k).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k ∈ D.bins (J - 1), X ^ (5 / 12 : ℝ) := sum_le_sum hbounded
    _ = ((D.bins (J - 1)).card : ℝ) * X ^ (5 / 12 : ℝ) := by simp
    _ ≤ X ^ (1 / 30 : ℝ) * X ^ (5 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg (by linarith) _)
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < X)]; norm_num

end MrtShortVariance

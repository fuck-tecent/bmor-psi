import Conjectures.QuadraticPrimes.LpfNext.CompositeIncidence
import Conjectures.QuadraticPrimes.LpfNext.CompositeModel

/-! Composite mass recovered between exponents 17/16 and (8 - 18ν)/7. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity
open Filter MeasureTheory Set
open scoped Classical SchwartzMap Topology

noncomputable section

private theorem prefix_integral_lower {α l u : ℝ} (hα : α ∈ Icc (17 / 16 : ℝ) (8 / 7))
    (hl : 1 / 4 ≤ l) (hu : u ≤ 2 / 5) (hWidth : u - l = 69 / 1000) :
    21 / 100 ≤ ∫ t in l..u, α / (t * (α - t)) := by
  have hlu : l ≤ u := by linarith
  have hden (t : ℝ) (ht : t ∈ Icc l u) : 0 < t * (α - t) :=
    mul_pos (by linarith only [ht.1, hl]) (by linarith only [ht.2,hu,hα.1])
  have hCont : ContinuousOn (fun t : ℝ => α / (t * (α - t))) (Icc l u) :=
    continuousOn_const.div ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn)
      (fun t ht => (hden t ht).ne')
  have hInt := hCont.intervalIntegrable_of_Icc (μ := volume) hlu
  have hPoint (t : ℝ) (ht : t ∈ Icc l u) : 25 / 8 ≤ α / (t * (α - t)) := by
    apply (le_div_iff₀ (hden t ht)).mpr
    have htpos : 0 ≤ α - t := by linarith only [ht.2,hu,hα.1]
    have hmul := mul_le_mul_of_nonneg_right (ht.2.trans hu) htpos
    nlinarith only [hmul,ht.1,hl,hα.2]
  have h := intervalIntegral.integral_mono_on hlu (f := fun _ : ℝ => (25 / 8 : ℝ))
    intervalIntegrable_const hInt hPoint
  rw [intervalIntegral.integral_const, smul_eq_mul, hWidth] at h
  linarith only [h]

set_option maxHeartbeats 1200000 in
theorem composite_observed_window (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, 0 ≤ (w t).re) {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (5 * 10 ^ 12)) (hd : 0 < d) (hη : 0 < η)
    (hI : 0 < ∫ t, (w t).re)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (realRootWindowError w x ((∫ t, (w t).re) * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (17 / 16 : ℝ) ((8 - 18 * ν) / 7), 4 * x ≤ x ^ α →
      let P := x ^ α
      let X := ⌊2 * P⌋₊
      let A (k : ℕ) := observedTailPrimeWeight w x r P k / ((∫ t, (w t).re) * x)
      (∑ p ∈ (Finset.Ioc 0 X).filter Nat.Prime, A p) ≤
        (earlyProfileSecond ν α - 7 / 100) * Real.log r + 3 * η := by
  let ψ := earlyModulusDensity r
  obtain ⟨B,hB,hLeft,hRight,hψ,hC,hD,hBnd⟩ := early_modulus_density_model_inputs hr hr₂
  have hNN (P : ℝ) (hP : 0 < P) (k : ℕ) : 0 ≤ logarithmicRootModelWeight P ψ k := by
    have hψn : 0 ≤ ψ ((k : ℝ) / P) :=
      div_nonneg ((smoothModulusWeight_properties hr).2.1 _).1 (div_nonneg (Nat.cast_nonneg _) hP.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hP.le) hψn)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Real.log_natCast_nonneg _)
  have hModel := composite_prefix_model_lower hB hη ψ (deriv ψ) hLeft hRight hψ hC hD hBnd hNN
  have hBase := early_fixed_cutoff_root_model_eventually_upper hη hB ψ (deriv ψ) hLeft hRight
    (fun t ht => (hψ t ht).1) hC hD hBnd
  have hE := early_normalized_rough_comparison_of_source_power w hr hr₂ hν (hν'.trans (by norm_num))
    hd hη hI hTypeI hTypeII
  have hMass : (∫ t in (1 : ℝ)..2, ψ t) = Real.log r := early_modulus_density_log_mass hr hr₂
  have hν₀ : ν ≤ 1 / 1000 := hν'.trans (by norm_num)
  have hν₁ : ν ∈ Icc (0 : ℝ) (1 / 100) := ⟨hν.le,hν₀.trans (by norm_num)⟩
  have hBig := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 250)).eventually_gt_atTop (2 : ℝ)
  filter_upwards [eventually_gt_atTop (4 : ℝ), hModel, hBase, hE, hBig] with x hx hModel hBase hE hBig
  intro α hα hPx P X A
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 4).trans hx
  have hx₀ := zero_lt_one.trans hx₁
  let c := (2 - α) / 3 - 2 * ν
  let l := (2 - α) / 3 + 1 / 1000
  let u := (2 - α) / 3 + 7 / 100
  let z := ⌊x ^ c⌋₊ + 1
  let L := ⌊x ^ l⌋₊ + 1
  let S := fourthPrimeExponents x l u
  let M := logarithmicRootModelWeight P ψ
  have hα₁ : α ∈ Icc (17 / 16 : ℝ) (8 / 7) := ⟨hα.1, by linarith only [hα.2,hν]⟩
  have hα₂ : α ∈ Icc (1 : ℝ) (7 / 6) := ⟨(by norm_num : (1 : ℝ) ≤ 17 / 16).trans hα₁.1,hα₁.2.trans (by norm_num)⟩
  have hc := early_shifted_base_exponent hα₂ hν₁
  have hl : 1 / 4 ≤ l := by dsimp [l]; linarith only [hα₁.2]
  have hu : u ≤ 2 / 5 := by dsimp [u]; linarith only [hα₁.1]
  have hWidth : u - l = 69 / 1000 := by dsimp [u,l]; ring
  have hPred : (3 / 2 - α - 3 * ν) ≥ u := by dsimp [u]; linarith only [hν',hα₁.2]
  have hA (n : ℕ) : 0 ≤ A n := div_nonneg (fsix_observed_weight_nonneg w hw hx₀ hr P n) (mul_pos hI hx₀).le
  have hP : 0 < P := Real.rpow_pos_of_pos hx₀ _
  have hSupp (n : ℕ) (hn : A n ≠ 0) : P ≤ (n : ℝ) :=
    (early_normalized_observed_support w x hr hr₂ hP hn).1
  have hSP {p : ℕ} (hp : p ∈ S) : (p : ℝ) ≤ x ^ u :=
    (show (p : ℝ) ≤ (⌊x ^ u⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans
      (Nat.floor_le (Real.rpow_nonneg hx₀.le _))
  have hXL : X < L ^ 4 := by
    have h1 : 2 * P < x ^ (α + 1 / 250) := by
      rw [Real.rpow_add hx₀]
      simpa only [mul_comm] using mul_lt_mul_of_pos_left hBig hP
    have h2 := Real.rpow_le_rpow_of_exponent_le hx₁.le
      (show α + 1 / 250 ≤ l * 4 by dsimp [l]; linarith only [hα₁.2])
    have h3 : x ^ l ≤ (L : ℝ) := by simpa [L] using (Nat.lt_floor_add_one (x ^ l)).le
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hx₀.le l) h3 4
    have he : x ^ (l * 4) = (x ^ l) ^ (4 : ℕ) := Real.rpow_mul_natCast hx₀.le l 4
    have hReal := (Nat.floor_le (by positivity : 0 ≤ 2 * P)).trans_lt (h1.trans_le (h2.trans (he.le.trans h4)))
    exact_mod_cast hReal
  have hR (p : ℕ) (hp : p ∈ S) : p.Prime ∧ L ≤ p ∧ z ≤ p ∧ A p = 0 := by
    have hmin : L ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    refine ⟨(Finset.mem_filter.mp hp).2,hmin,?_,?_⟩
    · exact (Nat.succ_le_succ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx₁.le
        (show c ≤ l by dsimp [c,l]; linarith only [hν])))).trans hmin
    · by_contra hn
      exact (not_lt_of_ge (hSupp p hn)) ((hSP hp).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx₁
        (show u < α by linarith only [hu,hα₁.1])))
  have hZSupp (n : ℕ) (hn : A n ≠ 0) : z ≤ n := by
    have e := (Nat.floor_le (Real.rpow_nonneg hx₀.le c)).trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt hx₁ (show c < α by dsimp [c]; linarith only [hν,hα₁.1])).trans_le (hSupp n hn))
    exact_mod_cast (show ⌊x ^ c⌋₊ < n by exact_mod_cast e)
  have hInc := prime_and_prefix_le_rough A hA X z L S hXL hR hZSupp
  obtain ⟨hz,hz'⟩ := early_long_cutoff_crossing hx₁ hα.2 hν₀
  have hU := hE α ⟨hα₂.1,hα₂.2.trans (by norm_num)⟩ hPx _ hz hz'
  have hOne := (first_two_cutoff_prefix_comparisons hx₁ hα₂ hν hν₀ A M X hU).1
  have hRec := hU S (fun p hp => ⟨(hR p hp).1.pos, (hSP hp).trans
    (Real.rpow_le_rpow_of_exponent_le hx₁.le hPred)⟩)
  simp only [weighted_rough_sum_discrepancy, Finset.sum_sub_distrib] at hRec
  have hTransfer : (∑ p ∈ S, weightedRoughSum M X p z) - η ≤ ∑ p ∈ S, weightedRoughSum A X p z := by
    have e := (abs_le.mp hRec).1
    change -η ≤ (∑ p ∈ S, weightedRoughSum A X p z) - ∑ p ∈ S, weightedRoughSum M X p z at e
    linarith only [e]
  have hLower := hModel α ⟨hα₂.1,hα₁.2⟩ c hc l u hl (by linarith only [hWidth])
    (by linarith only [hα₁.1,hu]) (by dsimp [c,u]; linarith only [hα₁.1,hν])
  have hIntegral := mul_le_mul_of_nonneg_left (prefix_integral_lower hα₁ hl hu hWidth) (Real.log_pos hr).le
  have hb := hBase α hα₂ c hc
  have hBuch := mul_le_mul_of_nonneg_right (early_fixed_cutoff_shifted_buchstab_coefficient hα₂ hν₁) (Real.log_pos hr).le
  rw [hMass] at hLower hb
  change Real.log r * _ - η ≤ ∑ p ∈ S, weightedRoughSum M X p z at hLower
  change weightedRoughSum M X 1 z ≤ (α / c * buchstabOmega (α / c)) * Real.log r + η at hb
  change (α / c * buchstabOmega (α / c)) * Real.log r ≤ _ at hBuch
  change weightedRoughSum A X 1 z ≤ weightedRoughSum M X 1 z + η at hOne
  unfold earlyProfileSecond earlyDeficiencySecond
  nlinarith only [hInc, hOne, hb, hBuch, hTransfer, hIntegral, hLower, hη]

end
end Conjectures.QuadraticPrimes.LpfNext

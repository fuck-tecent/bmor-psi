import Conjectures.QuadraticPrimes.LpfBaseline.LpfSieveCore

/-! The model for the first prime factor and Abel summation follow the early recovered-child estimates
in LpfSieveCore. Sieve the cofactor up to its square root, then lower the cutoff by
positivity. This gives a lower bound even when the cofactor can be composite. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineDensity Filter MeasureTheory Set
open GoldbachRoughFifth.AnalyticInput.WeightedTorusJets.Mertens
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens
open scoped Topology Classical

noncomputable section

set_option maxHeartbeats 1700000 in
private theorem prefix_at_wider_cutoff {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (ψ ψ' : ℝ → ℝ)
    (hLeft : ∀ t ≤ 1, ψ t = 0) (hRight : ψ 2 = 0)
    (hψ : ∀ t ∈ Set.Icc 1 2, ψ t ∈ Set.Icc 0 B)
    (hC : ContinuousOn ψ' (Set.Icc 1 2))
    (hDer : ∀ t ∈ Set.Icc 1 2, HasDerivAt ψ (ψ' t) t)
    (hBound : ∀ t ∈ Set.Icc 1 2, |ψ' t| ≤ B) :
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Set.Icc (1 : ℝ) (8 / 7),
      ∀ c ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), ∀ p : ℕ, p.Prime →
        let β := fourthPrimeExponent x p
        let P := x ^ α
        let z := ⌊x ^ c⌋₊ + 1
        1 / 4 ≤ β → 1 / 2 ≤ α - β → α - β ≤ 2 * c → 3 * c ≤ 2 * (α - β) →
        fourthPrimeWeight p * ((α / (α - β)) * (∫ t in (1 : ℝ)..2, ψ t) - η) ≤
          weightedRoughSum (logarithmicRootModelWeight P ψ) ⌊2 * P⌋₊ p z := by
  let e := η / (16 * (B + 1))
  have he : 0 < e := div_pos hη (by positivity)
  have hBe : B * e ≤ η / 16 := by
    change B * (η / (16 * (B + 1))) ≤ _
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < (16 : ℝ) * (B + 1))).mpr (by nlinarith only [hη])
  obtain ⟨C, hC₀, hLinear⟩ := root_prefix_linear
  have hMod := root_prefix_buchstab_window_uniform
    (a := 1 / 2) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    he hB hC₀.le hLinear ψ ψ' (hLeft 1 le_rfl) hRight hψ hC hDer hBound
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hMod
  have hYx : ∀ᶠ x : ℝ in atTop, Y ≤ x ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop Y
  have hO : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hO' : Tendsto (fun x : ℝ => (8 * B * C) * (Real.log x / x ^ (1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hO.const_mul (8 * B * C)
  have hR := hO'.eventually_lt_const (half_pos hη)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hYx, hR] with x hx hYx hR
  intro α hα c hc p hP β P z hβ hK₀ hK₁ hK₂
  let κ := α - β
  let θ := c / κ
  let y := x ^ κ
  let I := ∫ t in (1 : ℝ)..2, ψ t
  have hx₀ := zero_lt_one.trans hx
  have hκ : 0 < κ := by dsimp only [κ]; linarith only [hK₀]
  have hc₀ : 0 < c := by linarith only [hc.1]
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hP.pos
  have hy : 0 < y := Real.rpow_pos_of_pos hx₀ _
  have hyY : Y ≤ y := hYx.trans (Real.rpow_le_rpow_of_exponent_le hx.le hK₀)
  have hθ : θ ∈ Set.Icc (1 / 2 : ℝ) (2 / 3) := by
    exact ⟨(le_div_iff₀ hκ).mpr (by linarith only [hK₁]),
      (div_le_iff₀ hκ).mpr (by linarith only [hK₂])⟩
  have hPd : P = (p : ℝ) * y := by
    rw [← fourth_prime_exponent_rpow_eq hx hP]
    change x ^ α = x ^ β * x ^ κ
    rw [← Real.rpow_add hx₀, show β + κ = α by unfold κ; ring]
  have hPower : y ^ θ = x ^ c := by
    unfold y θ
    rw [← Real.rpow_mul hx₀.le, mul_comm κ, div_mul_cancel₀ _ hκ.ne']
  have hArg : 1 / θ ≤ 2 := by
    apply (div_le_iff₀ (show 0 < θ by linarith only [hθ.1])).mpr
    linarith only [hθ.1]
  have hOmega : buchstabOmega (1 / θ) = θ := by
    rw [buchstabOmega_initial hArg, one_div, one_div, inv_inv]
  have hLogP : Real.log P = α * Real.log x := Real.log_rpow hx₀ _
  have hLogRatio : Real.log P / Real.log (y ^ θ) = α / c := by
    rw [hPower, hLogP, Real.log_rpow hx₀, mul_div_mul_right _ _ (Real.log_pos hx).ne']
  have hM := (hY y hyY θ hθ p hP.pos).1
  rw [hPd.symm, hLogRatio, hOmega, hPower, hP.primeFactors, Finset.sum_singleton] at hM
  change fourthPrimeWeight p * (α / c) * (θ * I - B * e) ≤
    roughLogWeightedWindow p z y ψ +
      (2 * B * C) * (fourthPrimeWeight p * Real.log P) * fourthPrimeWeight p at hM
  have hRho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two hP
  have hPB : x ^ (1 / 4 : ℝ) ≤ (p : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx.le hβ).trans_eq
      (fourth_prime_exponent_rpow_eq hx hP)
  have hRho' : fourthPrimeWeight p ≤ 2 / x ^ (1 / 4 : ℝ) := by
    exact (div_le_div_of_nonneg_right hRho hp₀.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hx₀ _) hPB)
  have hW : 0 ≤ fourthPrimeWeight p := by unfold fourthPrimeWeight; positivity
  have hLog := Real.log_pos hx
  have hLP : Real.log P ≤ 2 * Real.log x := by
    rw [hLogP]
    exact mul_le_mul_of_nonneg_right (hα.2.trans (by norm_num)) hLog.le
  have hLP₀ : 0 ≤ Real.log P := by rw [hLogP]; have := hα.1; positivity
  have hErr : (2 * B * C) * Real.log P * fourthPrimeWeight p ≤ η / 2 := by
    have hCoeff : 0 ≤ 2 * B * C := by positivity
    have hLpBound : (2 * B * C) * Real.log P ≤ (2 * B * C) * (2 * Real.log x) :=
      mul_le_mul_of_nonneg_left hLP hCoeff
    refine (mul_le_mul hLpBound hRho' hW (mul_nonneg hCoeff (by positivity))).trans ?_
    calc
      (2 * B * C) * (2 * Real.log x) * (2 / x ^ (1 / 4 : ℝ)) =
          (8 * B * C) * (Real.log x / x ^ (1 / 4 : ℝ)) := by ring
      _ ≤ _ := hR.le
  have hLead : α / c * θ = α / κ := by unfold θ; field_simp [hc₀.ne', hκ.ne']
  have hBound' : α / c * (B * e) ≤ η / 2 := by
    have hαc : α / c ≤ 5 := (div_le_iff₀ hc₀).mpr (by linarith only [hα.2, hc.1])
    have h := mul_le_mul hαc hBe (by positivity : 0 ≤ B * e) (by norm_num)
    linarith only [h, hη]
  rw [root_logarithmic_model_eq_cofactor_window hP.pos hy hPd ψ hLeft]
  change fourthPrimeWeight p * ((α / κ) * I - η) ≤ roughLogWeightedWindow p z y ψ
  have hExpand : fourthPrimeWeight p * (α / c) * (θ * I - B * e) =
      fourthPrimeWeight p * ((α / κ) * I - α / c * (B * e)) := by
    calc
      _ = fourthPrimeWeight p * (((α / c * θ) * I) - α / c * (B * e)) := by ring
      _ = _ := by rw [hLead]
  have hFact : (2 * B * C) * (fourthPrimeWeight p * Real.log P) * fourthPrimeWeight p =
      fourthPrimeWeight p * ((2 * B * C) * Real.log P * fourthPrimeWeight p) := by ring
  rw [hExpand, hFact] at hM
  have hE₁ := mul_le_mul_of_nonneg_left hErr hW
  have hE₂ := mul_le_mul_of_nonneg_left hBound' hW
  linarith only [hM, hE₁, hE₂]

set_option maxHeartbeats 1400000 in
theorem composite_prefix_model_lower {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (ψ ψ' : ℝ → ℝ)
    (hLeft : ∀ t ≤ 1, ψ t = 0) (hRight : ψ 2 = 0)
    (hψ : ∀ t ∈ Set.Icc 1 2, ψ t ∈ Set.Icc 0 B)
    (hC : ContinuousOn ψ' (Set.Icc 1 2))
    (hDer : ∀ t ∈ Set.Icc 1 2, HasDerivAt ψ (ψ' t) t)
    (hBound : ∀ t ∈ Set.Icc 1 2, |ψ' t| ≤ B) :
    (∀ P : ℝ, 0 < P → ∀ k, 0 ≤ logarithmicRootModelWeight P ψ k) →
    ∀ᶠ x : ℝ in atTop, ∀ α ∈ Set.Icc (1 : ℝ) (8 / 7),
      ∀ c ∈ Set.Icc (1 / 4 : ℝ) (1 / 3), ∀ l u : ℝ,
        1 / 4 ≤ l → l ≤ u → 1 / 2 ≤ α - u → 2 * c ≤ α - u →
        let P := x ^ α
        let z := ⌊x ^ c⌋₊ + 1
        let S := fourthPrimeExponents x l u
        (∫ t in (1 : ℝ)..2, ψ t) * (∫ t in l..u, α / (t * (α - t))) - η ≤
          ∑ p ∈ S, weightedRoughSum (logarithmicRootModelWeight P ψ) ⌊2 * P⌋₊ p z := by
  intro hNN
  let I := ∫ t in (1 : ℝ)..2, ψ t
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun t ht => (hψ t ht).1)
  let e := η / (6 : ℝ)
  have he : 0 < e := by dsimp only [e]; positivity
  have hLocal := prefix_at_wider_cutoff
    hB he ψ ψ' hLeft hRight hψ hC hDer hBound
  obtain ⟨C, hC₀, hModel⟩ := root_exponent_weighted_integral_error
  obtain ⟨C₀, hC₀', hMertens⟩ := fourth_prime_exponent_mertens
  have hX₂ : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 2
  have hLog₀ : ∀ᶠ x : ℝ in atTop, 4 * C₀ ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop _
  have hLog₁ : ∀ᶠ x : ℝ in atTop, 96 * C * (I + 1) / η ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1 : ℝ), hX₂, hLog₀, hLog₁, hLocal] with
    x hx hX₂ hLog₀ hLog₁ hLocal
  intro α hα c hc l u hl hlu hu hK P z S
  have hα₀ : 0 ≤ α := zero_le_one.trans hα.1
  have hα₂ : α ≤ 2 := hα.2.trans (by norm_num)
  have hl₀ : 0 < l := by linarith only [hl]
  have hu₀ := hl₀.trans_le hlu
  have hu₁ : u ≤ 1 := by linarith only [hu, hα.2]
  have hWidth : u - l ≤ 1 := by linarith only [hu₁, hl]
  have hL := Real.log_pos hx
  have hXl := hX₂.trans (Real.rpow_le_rpow_of_exponent_le hx.le hl)
  let f (t : ℝ) := α / (α - t)
  let g (t : ℝ) := α / (α - t) ^ 2
  have hKpos {t : ℝ} (ht : t ∈ Set.Icc l u) : 0 < α - t := by linarith only [ht.2, hu]
  have hDen : Continuous (fun t : ℝ => (α - t) ^ 2) :=
    (continuous_const.sub continuous_id).pow 2
  have hGc : ContinuousOn g (Set.Icc l u) :=
    continuousOn_const.div hDen.continuousOn (fun t ht => pow_ne_zero 2 (hKpos ht).ne')
  have hGm : Measurable g := by unfold g; fun_prop
  have hD (t : ℝ) (ht : t ∈ Set.Icc l u) : HasDerivAt f (g t) t := by
    have h := (hasDerivAt_const t α).div ((hasDerivAt_id t).const_sub α) (hKpos ht).ne'
    convert h using 1
    · funext v
      simp only [f, Pi.div_apply, id_eq]
    · simp only [g, id_eq, zero_mul, zero_sub]
      ring
  have hG (t : ℝ) (ht : t ∈ Set.Icc l u) : |g t| ≤ 8 := by
    unfold g
    rw [abs_of_nonneg (div_nonneg hα₀ (sq_nonneg _))]
    apply (div_le_iff₀ (sq_pos_of_pos (hKpos ht))).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show (1 / 2 : ℝ) ≤ α - t by linarith only [ht.2, hu]) 2
    linarith only [h, hα₂]
  have hFu : |f u| ≤ 4 := by
    have hk := hKpos ⟨hlu, le_rfl⟩
    unfold f
    rw [abs_of_nonneg (div_nonneg hα₀ hk.le)]
    exact (div_le_iff₀ hk).mpr (by linarith only [hu, hα₂])
  have hW (p : ℕ) : 0 ≤ fourthPrimeWeight p := by unfold fourthPrimeWeight; positivity
  have hMT : (∑ p ∈ S, fourthPrimeWeight p) ≤ 3 := by
    have h' := hMertens hx hl₀ hlu hXl
    change |(∑ p ∈ S, fourthPrimeWeight p) - Real.log (u / l)| ≤ _ at h'
    have hr : u / l ≤ 3 := (div_le_iff₀ hl₀).mpr (by linarith only [hu, hα.2, hl])
    have hLog := Real.log_le_sub_one_of_pos (div_pos hu₀ hl₀)
    have hErr : C₀ / (l * Real.log x) ≤ 1 := by
      apply (div_le_one (mul_pos hl₀ hL)).mpr
      have hmul := mul_le_mul hl hLog₀ (show 0 ≤ 4 * C₀ by positivity) hl₀.le
      linarith only [hmul]
    linarith only [(abs_le.mp h').2, hLog, hr, hErr]
  have hRaw := hModel x l u 8 hx hl₀ hlu hXl f g hGc hGm hD hG
  change |(∑ p ∈ S, fourthPrimeWeight p * f (fourthPrimeExponent x p)) - (∫ t in l..u, f t / t)| ≤
    (|f u| + 8 * (u - l)) * (C / (l * Real.log x)) at hRaw
  have hEq : (∫ t in l..u, f t / t) = ∫ t in l..u, α / (t * (α - t)) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f]
    rw [div_div, mul_comm (α - t)]
  rw [hEq] at hRaw
  have hErrLo : C / (l * Real.log x) ≤ 4 * C / Real.log x := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hL.le
    apply (div_le_iff₀ hl₀).mpr
    have h := mul_le_mul_of_nonneg_right hl hC₀.le
    nlinarith only [h]
  have hErr : (|f u| + 8 * (u - l)) * (C / (l * Real.log x)) ≤ 48 * C / Real.log x := by
    exact (mul_le_mul (show |f u| + 8 * (u - l) ≤ 12 by linarith only [hFu, hWidth])
      hErrLo (by positivity) (by norm_num : (0 : ℝ) ≤ 12)).trans_eq (by ring)
  have hSmall : I * (48 * C / Real.log x) ≤ η / 2 := by
    have h := (div_le_iff₀ hη).mp hLog₁
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hL).mpr (by nlinarith only [h, hC₀.le])
  have hLower :
      -(48 * C / Real.log x) ≤ (∑ p ∈ S, fourthPrimeWeight p * f (fourthPrimeExponent x p)) -
        (∫ t in l..u, α / (t * (α - t))) :=
    (neg_le_neg hErr).trans (abs_le.mp hRaw).1
  have hMain := mul_le_mul_of_nonneg_left hLower hI
  have hPt (p : ℕ) (hp : p ∈ S) :
      fourthPrimeWeight p * (f (fourthPrimeExponent x p) * I - e) ≤
        weightedRoughSum (logarithmicRootModelWeight P ψ) ⌊2 * P⌋₊ p z := by
    have hpP := (Finset.mem_filter.mp hp).2
    have hβ := fourth_prime_exponent_mem hx hp
    let c' := (α - fourthPrimeExponent x p) / 2
    have hc' : c' ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
      constructor <;> dsimp only [c'] <;> linarith only [hβ.1,hβ.2,hu,hα.2,hl]
    have hZ : z ≤ ⌊x ^ c'⌋₊ + 1 := by
      apply Nat.succ_le_succ
      apply Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx.le ?_)
      dsimp only [c']
      linarith only [hK, hβ.2]
    exact (hLocal α hα c' hc' p hpP (hl.trans hβ.1) (by linarith only [hβ.2, hu])
      (by dsimp only [c']; linarith) (by dsimp only [c']; linarith only [hβ.2, hu])).trans
      (weighted_rough_sum_antitone _ (hNN P (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)) _ _ hZ)
  have hSum := Finset.sum_le_sum hPt
  simp_rw [mul_sub, ← mul_assoc] at hSum
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hSum
  have hE := mul_le_mul_of_nonneg_right hMT he.le
  have hE' : (3 : ℝ) * e = η / 2 := by dsimp only [e]; ring
  rw [hE'] at hE
  change I * (∫ t in l..u, α / (t * (α - t))) - η ≤ _
  linarith only [hMain, hSmall, hSum, hE]

end

end Conjectures.QuadraticPrimes.LpfNext

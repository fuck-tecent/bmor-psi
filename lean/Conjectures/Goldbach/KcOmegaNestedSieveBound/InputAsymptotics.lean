import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputMainScale
import Conjectures.Goldbach.KcOmegaNestedSieveBound.InputError

namespace KcNestedSieve

open Finset Filter CaiBuchstabSwitching CaiChenMertens
open scoped Topology BigOperators Classical

noncomputable section

lemma band_pred_reciprocal_limit :
    Tendsto (fun X : ℕ => ∑ p ∈ band (X : ℝ), 1 / ((p : ℝ) - 1)) atTop
      (𝓝 (Real.log (13 / 11))) := by
  have hp := (tendsto_rpow_atTop lowPower_pos).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := (hl.const_mul_atTop lowPower_pos).const_div_atTop (2 * (mertensC + 1))
  have h₂ := ((tendsto_atTop_add_const_right _ (-1 : ℝ) hp).congr
    (fun _ => (sub_eq_add_neg _ _).symm)).const_div_atTop (1 : ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(h₁.add h₂).eventually (gt_mem_nhds (show (0 : ℝ) + 0 < ε by simpa using hε)),
    hp.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with X hsmall hp hX
  have h := primeBin_recip_pred_sub_log_bound (a := lowPower) (b := highPower) hX lowPower_pos
    (by norm_num [lowPower, highPower, theta]) hp
  rw [← band_eq_primeBin, show highPower / lowPower = 13 / 11 by norm_num [lowPower, highPower, theta]] at h
  rw [Real.dist_eq]
  exact h.trans_lt hsmall

lemma band_pred_reciprocal_small :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ band (X : ℝ), 1 / ((p : ℝ) - 1)) ≤ 1 := by
  have h : Real.log (13 / 11 : ℝ) < 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 13 / 11 by norm_num)]
  exact (band_pred_reciprocal_limit.eventually (gt_mem_nhds h)).mono fun _ h => h.le

lemma lower_level_le {X : ℝ} (hX : 1 < X) {p : ℕ} (hp : p ∈ band X) :
    zLower X ^ 2 ≤ sieveLevel X / (p : ℝ) := by
  have hPr := (mem_band_prime hp).1
  have hU := (mem_band_prime hp).2.2
  have hD : 1 ≤ sieveLevel X := Real.one_le_rpow hX.le (by norm_num [theta])
  apply (le_div_iff₀ (Nat.cast_pos.mpr hPr.pos)).mpr
  calc
    _ ≤ zLower X ^ 2 * zUpper X := mul_le_mul_of_nonneg_left hU.le (sq_nonneg _)
    _ = sieveLevel X ^ ((4 / 13 : ℝ) * 2 + 4 / 11) := by
      unfold zLower zUpper
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hD),
        ← Real.rpow_add (zero_lt_one.trans_le hD)]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD (by norm_num :
        (4 / 13 : ℝ) * 2 + 4 / 11 ≤ 1)

theorem input_pair_bound (b : ℤ) (hb : b ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, valid b d →
      (d : ℝ) ≤ (X : ℝ) ^ (1 / 50000 : ℝ) →
      inputUpper b d X - inputLower b d X / 2 ≤
        (2 / theta) * (1 + 39521 / 2949120 - 11377 / 624624 + 1 / 10000) *
          singular b * rho d * (X : ℝ) / Real.log (X : ℝ) := by
  let c := cBuchstab / (13 / 4 : ℝ)
  have hc : 0 < c := by unfold c cBuchstab; positivity
  let t : ℝ := 1 / 1000000
  have ht : 0 < t := by norm_num [t]
  obtain ⟨u, hu, huBJS⟩ := input_bjs (c * t) (mul_pos hc ht)
  let Q := inputPrimes u
  let M := ∏ p ∈ Q, (p : ℝ)
  obtain ⟨A, hA, hAP⟩ := input_error_uniform b hb M
  let E₀ : ℝ := 2 * (2 : ℝ) ^ Q.card * A
  have hE₀ : 0 < E₀ := by unfold E₀; positivity
  let V₀ := singular b * Real.exp (-Real.eulerMascheroniConstant) / lowPower
  have hS := singular_pos b
  have hV₀ : 0 < V₀ := div_pos (mul_pos hS (Real.exp_pos _)) lowPower_pos
  have hæ : 0 < 1 - theta - inputExponent := by norm_num [theta, inputExponent]
  have hErr := (log_power_over_power_tendsto 3 hæ).const_mul E₀
  have hErrTarget : 0 < (2 / theta) * singular b / 20000 := by unfold theta; positivity
  filter_upwards [eventually_ge_atTop (2 : ℕ), zLower_nat_tendsto.eventually_ge_atTop u,
    zLower_nat_tendsto.eventually_gt_atTop (b.natAbs : ℝ),
    const_rpow_lt_rpow (a := 1 / 50000) (c := lowPower) (by norm_num [lowPower, theta]) 1,
    hAP, lower_F_average ht, band_pred_reciprocal_small,
    (pan_V_zLower_limit b hb).eventually (gt_mem_nhds
      (show V₀ < (1 + 1 / 100000) * V₀ by linarith)),
    hErr.eventually (gt_mem_nhds (by simpa only [mul_zero] using hErrTarget))]
    with X hX hzu hzB hzcut hAP hFa hRec hV hErr
  intro d hv hd
  let z := zLower (X : ℝ)
  let D := sieveLevel (X : ℝ)
  let L := Real.log (X : ℝ)
  let H := inputMain b d X 1 z
  let E := A * (X : ℝ) ^ inputExponent * L ^ 2
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hX₀ : 0 < (X : ℝ) := by linarith
  have hL : 0 < L := Real.log_pos hX'
  have hz₁ : 1 < z := (by linarith : 1 < u).trans_le hzu
  have hzD : z ≤ D := by
    unfold z D zLower
    have := Real.one_le_rpow hX'.le (show 0 ≤ theta by norm_num [theta])
    simpa only [Real.rpow_one, sieveLevel] using Real.rpow_le_rpow_of_exponent_le this
      (by norm_num : (4 / 13 : ℝ) ≤ 1)
  have hdz : (d : ℝ) < z := by
    unfold z
    rw [zLower_eq hX₀.le]
    exact hd.trans_lt (by simpa only [one_mul, lowPower] using hzcut)
  have hE : 0 ≤ E := by unfold E; positivity
  have hH : 0 ≤ H := by
    unfold H inputMain
    exact mul_nonneg (by positivity) (inputEuler_nonneg _ _ (fun p hp => (mem_inputPrimes.mp hp).1))
  have hR : (∑ p ∈ band (X : ℝ), 1 / (p : ℝ)) ≤ 1 := by
    refine (sum_le_sum fun p hp => ?_).trans hRec
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mem_band_prime hp).1.two_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hU := (huBJS b d X 1 z D E hv.1 (by omega) (by simpa using hv.2.1.symm)
    hzu hzD hE (fun p hp h => (mem_inputPrimes.mp hp).1.not_dvd_one h)
    (fun q hq hbnd => hAP d q hv hq hd (by simpa only [Nat.cast_one, one_mul] using hbnd))).1
  rw [upper_depth_eq hX'] at hU
  have hLower (p : ℕ) (hp : p ∈ band (X : ℝ)) :
      (buchstabf cBuchstab (lowDepth X p) - c * t) * (H / ((p : ℝ) - 1)) -
        (2 : ℝ) ^ Q.card * D * E / (p : ℝ) ≤ inputLayer b d X p z := by
    obtain ⟨hpP, hpz, _⟩ := mem_band_prime hp
    have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
    have hab : ¬ p ∣ b.natAbs := fun hpB =>
      (not_lt_of_ge (show (p : ℝ) ≤ (b.natAbs : ℝ) by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hpB)) (hzB.trans_le hpz)
    have had : ¬ p ∣ d := fun hpd =>
      (not_lt_of_ge (show (p : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.le_of_dvd hv.1 hpd)) (hdz.trans_le hpz)
    have hBe : b.natAbs.Coprime (d * p) := hv.2.1.symm.mul_right (hpP.coprime_iff_not_dvd.mpr hab).symm
    have hZ := lower_level_le hX' hp
    have hzDp : z ≤ D / (p : ℝ) := (le_self_pow₀ hz₁.le (by norm_num)).trans hZ
    have hnd (q : ℕ) (hq : q ∈ inputPrimes z) : ¬ q ∣ p := fun h =>
      (not_lt_of_ge hpz) (by
        have heq := (Nat.prime_dvd_prime_iff_eq (mem_inputPrimes.mp hq).1 hpP).mp h
        simpa only [heq] using (mem_inputPrimes.mp hq).2)
    have h := (huBJS b d X p z (D / (p : ℝ)) E hv.1 hpP.pos hBe hzu hzDp hE hnd
      (fun q hq hq₀ => hAP d q hv hq hd (hq₀.trans_eq (by
        unfold M Q D
        field_simp [hpR.ne'])))).2 hZ
    rw [inputMain_prime hpP had] at h
    change (buchstabf cBuchstab (lowDepth X p) - c * t) * (H / ((p : ℝ) - 1)) -
      (2 : ℝ) ^ Q.card * (D / (p : ℝ)) * E ≤ inputLayer b d X p z at h
    convert h using 1 <;> ring
  have hLowSum := sum_le_sum (s := band (X : ℝ)) hLower
  have hsumFactor (f : ℕ → ℝ) :
      (∑ p ∈ band (X : ℝ), f p * (H / ((p : ℝ) - 1))) =
      (∑ p ∈ band (X : ℝ), (1 / ((p : ℝ) - 1)) * f p) * H := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hsumErr :
      (∑ p ∈ band (X : ℝ), (2 : ℝ) ^ Q.card * D * E / (p : ℝ)) =
      (2 : ℝ) ^ Q.card * D * E * (∑ p ∈ band (X : ℝ), 1 / (p : ℝ)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_sub_distrib, hsumFactor, hsumErr, ← inputLower_eq] at hLowSum
  rw [← inputUpper_eq] at hU
  let J : ℝ := 39521 / 2949120
  let P : ℝ := 11377 / 624624
  let G : ℝ := 1 + J - P + 4 * t
  have hG : 0 < G := by norm_num [G, J, P, t]
  have hF := upper_F_certificate
  have hAcoef : buchstabF cBuchstab (13 / 4) + c * t -
      (∑ p ∈ band (X : ℝ), (1 / ((p : ℝ) - 1)) *
        (buchstabf cBuchstab (lowDepth X p) - c * t)) / 2 ≤ c * G := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [← sum_mul]
    let B := ∑ p ∈ band (X : ℝ), (1 / ((p : ℝ) - 1)) * buchstabf cBuchstab (lowDepth X p)
    let R := ∑ p ∈ band (X : ℝ), 1 / ((p : ℝ) - 1)
    have hct := mul_pos hc ht
    have hRec' : R * (c * t) ≤ c * t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hRec hct.le
    change c * (P - t) ≤ B / 2 at hFa
    change buchstabF cBuchstab (13 / 4) ≤ c * (1 + J) at hF
    change buchstabF cBuchstab (13 / 4) + c * t - (B - R * (c * t)) / 2 ≤ c * G
    calc
      _ = buchstabF cBuchstab (13 / 4) + c * t - B / 2 + R * (c * t) / 2 := by ring
      _ ≤ c * (1 + J) + c * t - c * (P - t) + (c * t) / 2 := by
        exact add_le_add (sub_le_sub (add_le_add hF le_rfl) hFa)
          (div_le_div_of_nonneg_right hRec' (by norm_num))
      _ = c * G - (3 / 2) * (c * t) := by unfold G; ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (by norm_num) hct.le)
  have hAs := mul_le_mul_of_nonneg_right hAcoef hH
  let R := (2 : ℝ) ^ Q.card * D * E
  have hR₀ : 0 ≤ R := mul_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg X) _)) hE
  have hErrR := mul_le_mul_of_nonneg_left hR hR₀
  have hBoth : inputUpper b d X - inputLower b d X / 2 ≤
      c * G * H + E₀ * (X : ℝ) ^ (theta + inputExponent) * L ^ 2 := by
    have heq : E₀ * (X : ℝ) ^ (theta + inputExponent) * L ^ 2 = 2 * R := by
      unfold R E₀ D E sieveLevel
      rw [Real.rpow_add hX₀]
      ring
    let U := buchstabF cBuchstab (13 / 4) + c * t
    let B := ∑ p ∈ band (X : ℝ), (1 / ((p : ℝ) - 1)) *
      (buchstabf cBuchstab (lowDepth X p) - c * t)
    let W := ∑ p ∈ band (X : ℝ), 1 / (p : ℝ)
    change inputUpper b d X ≤ U * H + R at hU
    change B * H - R * W ≤ inputLower b d X at hLowSum
    change (U - B / 2) * H ≤ c * G * H at hAs
    change R * W ≤ R * 1 at hErrR
    rw [heq]
    calc
      _ ≤ U * H + R - (B * H - R * W) / 2 :=
        sub_le_sub hU (div_le_div_of_nonneg_right hLowSum (by norm_num))
      _ = (U - B / 2) * H + R + R * W / 2 := by ring
      _ ≤ c * G * H + R + R * 1 / 2 := by
        exact add_le_add (add_le_add hAs le_rfl) (div_le_div_of_nonneg_right hErrR (by norm_num))
      _ ≤ _ := by linarith only [hR₀]
  have hscaleV :
      pan_V b.natAbs ⌈z⌉₊ ≤ ((1 + 1 / 100000) * V₀) / L :=
    (le_div_iff₀ hL).mpr hV.le
  have hMain : c * G * H ≤
      (2 / theta) * (1 + J - P + 1 / 20000) * singular b * rho d * (X : ℝ) / L := by
    unfold H
    rw [inputMain_one hv hdz]
    have hρ := rho_nonneg d
    calc
      _ ≤ c * G * ((X : ℝ) * (((1 + 1 / 100000) * V₀) / L) * rho d) := by gcongr
      _ = ((1 + 1 / 100000) * G) * ((2 / theta) * singular b * rho d * (X : ℝ) / L) := by
        unfold c V₀ lowPower cBuchstab
        rw [Real.exp_neg]
        field_simp
        <;> ring
      _ ≤ (1 + J - P + 1 / 20000) * ((2 / theta) * singular b * rho d * (X : ℝ) / L) :=
        mul_le_mul_of_nonneg_right (by norm_num [G, J, P, t]) (by unfold theta; positivity)
      _ = _ := by ring
  have hErr' : E₀ * (X : ℝ) ^ (theta + inputExponent) * L ^ 2 ≤
      (2 / theta) * (1 / 20000) * singular b * rho d * (X : ℝ) / L := by
    have hratio : E₀ * L ^ 3 / (X : ℝ) ^ (1 - theta - inputExponent) ≤
        (2 / theta) * singular b / 20000 := by
      simpa only [mul_div_assoc] using hErr.le
    have hρ := rho_one_le d
    have hp := (div_le_iff₀ (Real.rpow_pos_of_pos hX₀ _)).mp hratio
    apply (le_div_iff₀ hL).mpr
    have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hX₀.le (theta + inputExponent))
    rw [mul_assoc (2 / theta * singular b / 20000), ← Real.rpow_add hX₀,
      show 1 - theta - inputExponent + (theta + inputExponent) = 1 by ring, Real.rpow_one] at hmul
    have hpos : 0 ≤ (2 / theta) * singular b / 20000 * (X : ℝ) := by unfold theta; positivity
    convert hmul.trans (le_mul_of_one_le_right hpos hρ) using 1 <;> ring
  exact (hBoth.trans (add_le_add hMain hErr')).trans_eq (by unfold J P L; ring)

end
end KcNestedSieve

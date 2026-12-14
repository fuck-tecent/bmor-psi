import Conjectures.Erdos.P838.SelectRisk

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Erdos838.Tree

theorem sampling_small_eventually {e C b : ℝ} (he : 0 < e) (he₁ : e ≤ 1)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (H : ℕ) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ᶠ L : ℝ in atTop, M ≤ L ∧ 0 < L ∧
      ∀ m q : ℕ, 2 ≤ m → (m : ℝ) ≤ samplingRoot L → (q : ℝ) ≤ C * L →
        Small (M / L) (e * L) L (samplingThreshold L) (e / 100) (b * L)
          m (samplingTime L) q H (samplingYoung L) := by
  let V := 64 * (4 / e + 1) * C * H / e ^ 2
  let Q := C * b ^ 2 / e ^ 2
  let M₀ := max (max 1 (Real.log 2 / e)) (max (16 * V) (8 * Q))
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨M₀, hM₀, fun M hM' => ?_⟩
  have hM : 0 < M := hM₀.trans_le hM'
  have hMv : 16 * V ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM')
  have hMq : 8 * Q ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM')
  have hMl : Real.log 2 / e ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM')
  filter_upwards [eventually_ge_atTop M,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ), sampling_time_extra_bounds he hC H, sampling_risk_eventually hM he]
    with L hML hLog hL hTE hRisk
  have hL₀ : 0 < L := hM.trans_le hML
  have hP : 0 < M / L := div_pos hM hL₀
  have hη : 0 < e * L := mul_pos he hL₀
  have hτ : 0 < samplingThreshold L := by
    unfold samplingThreshold
    exact zpow_pos (zero_lt_one.trans_le hLog) _
  have hYoung : 0 < samplingYoung L := by
    unfold samplingYoung
    exact div_pos zero_lt_one (pow_pos (Real.rpow_pos_of_pos hL₀ _) _)
  have hT : 0 < samplingTime L := by
    unfold samplingTime
    exact Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hL₀ _) _)
  have hPeq : (M / L) * (e * L) = M * e := by field_simp [hL₀.ne']
  refine ⟨hML, hL₀, fun m q hm₀ hm hq =>
    ⟨hP, (div_le_iff₀ hL₀).mpr (by simpa), hL₀, hη, mul_le_of_le_one_left hL₀.le he₁,
      by rw [hPeq]; exact (div_le_iff₀ he).mp hMl,
      hτ, by positivity, hm₀, hT, hYoung, mul_nonneg hb hL₀.le, ?_, ?_, ?_⟩⟩
  · calc
      _ ≤ (M / L) * ((b * L) * ((C * L) * (b * L))) /
          ((M / L) * (e * L) * L)^2 := by gcongr
      _ = Q / M := by
        dsimp [Q]
        field_simp [hL₀.ne', he.ne', hM.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ hM).mpr
        linarith only [hMq]
  · have hvar : varianceCoeff (M / L) (e * L) L * ((q : ℝ) * H) ≤ 1 / 16 := by
      calc
        _ ≤ varianceCoeff (M / L) (e * L) L * ((C * L) * H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))
            (by unfold varianceCoeff; positivity)
        _ = V / M := by
          unfold varianceCoeff
          dsimp [V]
          field_simp [hL₀.ne', he.ne', hM.ne']
          ring
        _ ≤ _ := by
          apply (div_le_iff₀ hM).mpr
          linarith only [hMv]
    obtain ⟨hTime, hExtra⟩ := hTE m q hm hq
    unfold initError
    linarith only [hTime, hExtra, hvar]
  · simpa only [mul_assoc] using hRisk m hm

theorem bandHeightBound_scaled {L step ell w : ℝ} (hL : L ≠ 0) :
    bandHeightBound (step * L) (ell * L) (w * L) = bandHeightBound step ell w := by
  have h : (step * L + 4 * (w * L)) / (ell * L) = (step + 4 * w) / ell := by
    rw [show step * L + 4 * (w * L) = (step + 4 * w) * L by ring, mul_div_mul_right _ _ hL]
  unfold bandHeightBound
  rw [h]

theorem bandHeightBound_ge_two (step ell w : ℝ) : 2 ≤ bandHeightBound step ell w := by
  unfold bandHeightBound
  have h : 1 ≤ (⌈(step + 4 * w) / ell⌉₊ + 1)^2 :=
    one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
  exact (show 2 ^ 1 ≤ 2 ^ ((⌈(step + 4 * w) / ell⌉₊ + 1)^2) from
    Nat.pow_le_pow_right (by decide) h)

theorem bandCount_scaled_upper {P S : Finset Pt} {β δ w : ℝ} (hβ : 0 < β)
    (hL : 1 ≤ lnN P.card) (hs : chainScore P ≤ 70)
    (d : BandData P S (β * lnN P.card) (δ * lnN P.card) (w * lnN P.card)) :
    (bandCount P (β * lnN P.card) : ℝ) ≤ (70 / β + 1) * lnN P.card := by
  let L := lnN P.card
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hstep : 0 < β * L := mul_pos hβ hL₀
  have hne := d.nonempty.mono d.sub
  have hD : bandTotal P = chainScore P * L ^ 2 := by
    rw [bandTotal_eq_lnN_prodCount hne, chainScore]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ hL₀.ne')).symm
  have hDle : bandTotal P ≤ 70 * L ^ 2 :=
    hD.trans_le (mul_le_mul_of_nonneg_right hs (sq_nonneg L))
  have he : ((70 / β) * L) * (β * L) = 70 * L ^ 2 := by field_simp [hβ.ne']
  have h : bandTotal P / (β * L) ≤ (70 / β) * L :=
    (div_le_iff₀ hstep).mpr (hDle.trans_eq he.symm)
  exact (bandCount_le hne hstep).trans (by linarith only [h, hL])

theorem sampling_of_finite
    (hDense : ∀ H : ℕ, 2 ≤ H → ∀ κ > 0, ∀ᶠ L : ℝ in atTop,
      ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ L ^ (1/16 : ℝ) ∧
        DenseScales H m ((Real.log L)^(-4 : ℤ)) κ)
    (hFin : FiniteSampling) : SelectedBandSampling := by
  intro γ δ w β e _ _ hw hwd hβ he he₁
  let H := bandHeightBound β δ w
  let C := 70 / β + 1
  let b := β + 4 * w
  have hH : 2 ≤ H := bandHeightBound_ge_two _ _ _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨M₀, hM₀, hm⟩ := sampling_small_eventually he he₁ hC hb H
  refine ⟨M₀, hM₀, fun M hM hMge => ?_⟩
  have hLarge : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ M ≤ L ∧ 0 < L ∧
      ∃ m : ℕ, 2 ≤ m ∧ DenseScales H m (samplingThreshold L) (e / 100) ∧
        ∀ q : ℕ, (q : ℝ) ≤ C * L →
          Small (M / L) (e * L) L (samplingThreshold L) (e / 100) (b * L)
            m (samplingTime L) q H (samplingYoung L) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hm M hMge, hDense H hH (e / 100) (by positivity)]
      with L hL hsmall hDense'
    obtain ⟨m, hm₀, hm, hD⟩ := hDense'
    exact ⟨hL, hsmall.1, hsmall.2.1, m, hm₀, hD, fun q hq => hsmall.2.2 m q hm₀ hm hq⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hLarge
  let K := max L₀ M
  refine ⟨K, le_max_right _ _, fun P S hL hP hu d _ => ?_⟩
  let L := lnN P.card
  obtain ⟨hL₁, _, _, m, _, hmD, hmSmall⟩ := hL₀ L ((le_max_left _ _).trans hP)
  have hq : (bandCount P (β * L) : ℝ) ≤ C * L := bandCount_scaled_upper hβ hL₁ hu d
  have hHscale : bandHeightBound (β * L) (δ * L) (w * L) = H :=
    bandHeightBound_scaled hL.ne'
  have hcap : b * L = β * L + 4 * (w * L) := by dsimp [b]; ring
  have hsmall := hmSmall _ hq
  rw [hcap, ← hHscale] at hsmall
  rw [← hHscale] at hmD
  have hN : lnN S.card ≤ L := lnN_mono (card_le_card d.sub)
  obtain ⟨B, hB, Y, hYS, hY, hYsize, hYtop, hAdm, hBudget⟩ := hFin d hsmall hN hmD
  have heq₁ : 4 * (M / L) * (e * L) = 4 * e * M := by field_simp [hL.ne']
  have heq₂ : 2 * (M / L) * L = 2 * M := by field_simp [hL.ne']
  have heq₃ : M / L * (e * L) * L = e * M * L := by field_simp [hL.ne']
  rw [heq₁] at hYsize
  rw [heq₂] at hYtop
  rw [heq₃] at hBudget
  exact ⟨B, hB, Y, hYS, hY, hYsize, hYtop, hAdm, hBudget⟩

end Erdos838.Tree

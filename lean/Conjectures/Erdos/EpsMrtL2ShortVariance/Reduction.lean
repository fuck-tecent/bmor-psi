import Conjectures.Erdos.EpsMrtL2ShortVariance.Stretch

namespace MrtShortVariance

open Filter MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def ShortCore : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 10 ≤ R ∧
    ∀ (X H : ℝ), R ≤ H → H ≤ Real.sqrt X → ∀ (f : ℕ → ℂ),
      f 1 = 1 → OneBounded f → Multiplicative f →
      ∃ t : ℝ, |t| ≤ X ∧
        (∫ x in X..3 * X,
          ‖residual f t (shortMean (fun n => f n * halaszPowerPhase t n) X X) H x‖ ^ 2)
          ≤ C * X * errorRate X H

private theorem log_ratio_budget :
    ∀ᶠ L : ℝ in atTop, 9 * (Real.log L / L) ^ 2 ≤ 1 / L ^ (1 / 50 : ℝ) := by
  have hs := (log_power_div_power_tendsto_zero 2 (by norm_num : 0 < (99 / 50 : ℝ))).eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 9))
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with L hs hL
  have hLp : 0 < L := by linarith
  have hpow : L ^ (99 / 50 : ℝ) * L ^ (1 / 50 : ℝ) = L ^ 2 := by
    rw [← Real.rpow_add hLp]
    norm_num
  have h₁ : 9 * Real.log L ^ 2 ≤ L ^ (99 / 50 : ℝ) := by
    rw [Real.rpow_ofNat] at hs
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hLp _)).mp hs
    linarith
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hLp 2) (Real.rpow_pos_of_pos hLp _)).mpr
  rw [one_mul, ← hpow]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

private theorem subdivision_rate :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, Real.sqrt X / 2 ≤ h → h ≤ X →
      errorRate X h ≤ 2 / (Real.log X) ^ (1 / 50 : ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually log_ratio_budget,
    Real.tendsto_log_atTop.eventually_ge_atTop 6, eventually_ge_atTop (1 : ℝ)]
    with X hbudget hlog hX
  intro h hlo hhi
  have hXp : 0 < X := by linarith
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXp
  have hp : 0 < h := (by positivity : 0 < Real.sqrt X / 2).trans_le hlo
  have hlow := Real.log_le_log (by positivity : 0 < Real.sqrt X / 2) hlo
  rw [Real.log_div hsqrt.ne' (by norm_num), Real.log_sqrt hXp.le] at hlow
  have hlog2 : Real.log 2 ≤ 1 := by have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h₁ : (Real.log X) / 3 ≤ Real.log h := by linarith
  have h₂ : Real.log h ≤ Real.log X := Real.log_le_log hp hhi
  have hlogh : 0 < Real.log h := by linarith
  have hratio : Real.log (Real.log h) / Real.log h ≤ 3 * (Real.log (Real.log X) / Real.log X) := by
    calc
      _ ≤ Real.log (Real.log X) / Real.log h :=
        div_le_div_of_nonneg_right (Real.log_le_log hlogh h₂) hlogh.le
      _ ≤ Real.log (Real.log X) / (Real.log X / 3) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) h₁
      _ = _ := by ring
  have hnonneg : 0 ≤ Real.log (Real.log h) / Real.log h :=
    div_nonneg (Real.log_nonneg (by linarith)) hlogh.le
  have hsq := pow_le_pow_left₀ hnonneg hratio 2
  change 9 * (Real.log (Real.log X) / Real.log X) ^ 2 ≤
    1 / (Real.log X) ^ (1 / 50 : ℝ) at hbudget
  rw [show (3 * (Real.log (Real.log X) / Real.log X)) ^ 2 =
    9 * (Real.log (Real.log X) / Real.log X) ^ 2 from by ring] at hsq
  unfold errorRate
  calc
    _ ≤ 1 / (Real.log X) ^ (1 / 50 : ℝ) + 1 / (Real.log X) ^ (1 / 50 : ℝ) := by
      exact add_le_add (hsq.trans hbudget) le_rfl
    _ = _ := by ring

private theorem endpoint_cost_le {X H : ℝ} (hX : 10 ≤ X) : 2 / X ≤ 2 * X * errorRate X H := by
  have hXp : 0 < X := by linarith
  have hL := log_gt_one hX
  have hLp : 0 < Real.log X := by linarith
  have hp : (Real.log X) ^ (1 / 50 : ℝ) ≤ X := by
    apply (Real.rpow_le_self_of_one_le hL.le (by norm_num)).trans
    linarith [Real.log_le_sub_one_of_pos hXp]
  have hh := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLp _) hp
  unfold errorRate
  calc
    _ ≤ (2 * X) * (1 / (Real.log X) ^ (1 / 50 : ℝ)) := by
      have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * X by positivity)
      have h₂ : (2 * X) * (1 / X) = 2 := by field_simp
      rw [h₂] at h₁
      exact (by apply (div_le_iff₀ hXp).mpr; linarith : 2 / X ≤ 2).trans h₁
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem variance_of_shortCore (hcore : ShortCore) :
    ∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ (f : ℕ → ℂ),
      f 1 = 1 → OneBounded f → Multiplicative f →
      ∃ t : ℝ, |t| ≤ X ∧
        (∫ x in X..2 * X,
          ‖closedMean f x H - phaseMean t x H *
            closedMean (fun n => f n * halaszPowerPhase t n) X X‖ ^ 2)
          ≤ B * X * errorRate X H := by
  obtain ⟨C, R, hC, hR, hshort⟩ := hcore
  obtain ⟨X₀, hrate⟩ := eventually_atTop.mp subdivision_rate
  let Y := max X₀ (max R (4 * R ^ 2))
  have hY : 10 ≤ Y := hR.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨D, hD, hsmall⟩ := bounded_scale_variance Y hY
  refine ⟨D + 4 * C + 2, by positivity, ?_⟩
  intro X H hH hHX f hf₁ hf hfm
  have hX : 10 ≤ X := hH.trans hHX
  have hXp : 0 < X := by linarith
  have hHp : 0 < H := by linarith
  have hE := errorRate_pos (H := H) hX
  by_cases hHY : H ≤ Y
  · refine ⟨0, by rw [abs_zero]; linarith, (hsmall f hf X H hH hHX hHY).trans ?_⟩
    gcongr
    linarith
  have hYX : Y ≤ X := (le_of_not_ge hHY).trans hHX
  have hRX : R ≤ Real.sqrt X / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (Real.le_sqrt (by linarith) hXp.le).mpr
    have hh := ((le_max_right R _).trans (le_max_right X₀ _)).trans hYX
    nlinarith
  have hopen :
      ∃ t : ℝ, |t| ≤ X ∧
        (∫ x in X..2 * X,
          ‖residual f t (shortMean (fun n => f n * halaszPowerPhase t n) X X) H x‖ ^ 2)
          ≤ 2 * C * X * errorRate X H := by
    by_cases hHsqrt : H ≤ Real.sqrt X
    · obtain ⟨t, ht, hb⟩ := hshort X H
        ((le_max_left R _).trans ((le_max_right X₀ _).trans (le_of_not_ge hHY)))
        hHsqrt f hf₁ hf hfm
      refine ⟨t, ht, ?_⟩
      have hi := intervalIntegrable_residual_sq f hf t
        (shortMean (fun n => f n * halaszPowerPhase t n) X X) hHp hXp.le
        (by positivity : 0 ≤ 3 * X)
      exact (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi).trans
        (hb.trans (by gcongr; linarith))
    · obtain ⟨m, h, hm, hhl, hhu, heq⟩ :=
        exists_subdivision (Real.sqrt_pos.mpr hXp) (le_of_not_ge hHsqrt)
      have hh := hRX.trans hhl
      obtain ⟨t, ht, hb⟩ := hshort X h hh hhu f hf₁ hf hfm
      have hhX : h ≤ X := hhu.trans
        ((Real.sqrt_le_iff).mpr ⟨hXp.le, by nlinarith⟩)
      have hrate' := hrate X ((le_max_left _ _).trans hYX) h hhl hhX
      have hsum := stretch_residual f hf t
        (shortMean (fun n => f n * halaszPowerPhase t n) X X) hXp.le
        (show 0 < h by linarith) hm (heq.trans_le hHX)
      rw [heq] at hsum
      refine ⟨t, ht, hsum.trans (hb.trans ?_)⟩
      have hbase : 1 / (Real.log X) ^ (1 / 50 : ℝ) ≤ errorRate X H := by
        unfold errorRate
        exact le_add_of_nonneg_left (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_one_div] at hmul
      have hhE := hrate'.trans hmul
      have hh' := mul_le_mul_of_nonneg_left hhE (show 0 ≤ C * X by positivity)
      exact hh'.trans_eq (by ring)
  obtain ⟨t, ht, hbound⟩ := hopen
  refine ⟨t, ht, (closedVariance_le f hf t hXp hHp).trans ?_⟩
  have hEnd := endpoint_cost_le (H := H) hX
  have hd : 0 ≤ D * X * errorRate X H := by positivity
  nlinarith only [hbound, hEnd, hd]

end

end MrtShortVariance

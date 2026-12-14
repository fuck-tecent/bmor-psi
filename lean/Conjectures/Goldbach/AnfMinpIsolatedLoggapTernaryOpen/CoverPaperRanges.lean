import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverScaleSum

open Filter

namespace Goldbach.IsolatedLoggap



theorem eventually_coverPaper_crude_ranges {δ M ξ : ℝ}
    (hδ : 0 < δ) (hδ₂ : δ < 1 / 2) (hM : 0 < M) (hξ : 1 < ξ) :
    ∀ᶠ x : ℝ in atTop,
      let y := coverScaleY δ x
      let z := coverScaleZ δ x
      x ≤ y ∧ y ≤ 2 * x * Real.log x ∧ y ≤ x ^ 2 ∧
        x / Real.log x ≤ z ∧ z ≤ 2 * x * (Real.log x) ^ 2 ∧
        ∀ j ∈ coverScaleIndices δ ξ x,
          let H := ξ ^ j
          2 * (Real.log x) ^ δ ≤ H ∧ 1 ≤ H ∧ H ≤ Real.log x ∧ H ^ M < z ∧
            H ^ 2 * Real.log (Real.log x) ^ 2 ≤ Real.log x := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (M + 1) (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop 1, hsmall, eventually_coverScaleY_between hδ,
    eventually_mem_coverScaleIndices hδ hξ] with x hx hl hμ hsmall hyBounds hmem
  let l := Real.log x
  let μ := Real.log l
  let s := Real.sqrt l
  let y := coverScaleY δ x
  let z := coverScaleZ δ x
  change x ≤ y ∧ y ≤ 2 * x * l ∧ y ≤ x ^ 2 ∧ x / l ≤ z ∧ z ≤ 2 * x * l ^ 2 ∧
    ∀ j ∈ coverScaleIndices δ ξ x,
      2 * l ^ δ ≤ ξ ^ j ∧ 1 ≤ ξ ^ j ∧ ξ ^ j ≤ l ∧ (ξ ^ j : ℝ) ^ M < z ∧ (ξ ^ j) ^ 2 * μ ^ 2 ≤ l
  change 1 ≤ l at hl
  change 1 ≤ μ at hμ
  have hxpos : 0 < x := by linarith
  have hlpos : 0 < l := by linarith
  have hμpos : 0 < μ := by linarith
  have hμl : μ ≤ l := (Real.log_le_sub_one_of_pos hlpos).trans (by linarith)
  have hs₁ : 1 ≤ s := by simpa only [s, Real.sqrt_one] using Real.sqrt_le_sqrt hl
  have hspos : 0 < s := by linarith
  have hsl : s ≤ l := (Real.sqrt_le_iff).2 ⟨hlpos.le, by nlinarith⟩
  have hδ₁ : 1 ≤ l ^ δ := Real.one_le_rpow hl hδ.le
  have hδl : l ^ δ ≤ l := by
    calc
      l ^ δ ≤ l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
      _ = l := Real.rpow_one _
  have hyLow : x ≤ y := (le_mul_of_one_le_right hxpos.le hδ₁).trans hyBounds.1
  have hypos : 0 < y := hxpos.trans_le hyLow
  have hyHigh : y ≤ 2 * x * l := by
    rw [mul_assoc]
    exact hyBounds.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hδl hxpos.le) (by norm_num))
  have hpow : l ^ (M + 1) ≤ x / 2 := by
    change ‖l ^ (M + 1)‖ ≤ 1 / 2 * ‖x ^ (1 : ℝ)‖ at hsmall
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg hlpos.le _),
      Real.norm_of_nonneg hxpos.le] at hsmall
    linarith
  have hlx : 2 * l ≤ x := by
    have hl' := Real.rpow_le_rpow_of_exponent_le hl (show (1 : ℝ) ≤ M + 1 by linarith)
    rw [Real.rpow_one] at hl'
    linarith
  have hzDef : z = y * μ / s := rfl
  have hzLow : x / l ≤ z := by
    apply (div_le_iff₀ hlpos).2
    calc
      x ≤ y := hyLow
      _ ≤ y * μ := le_mul_of_one_le_right hypos.le hμ
      _ = z * s := by rw [hzDef, div_mul_cancel₀ _ hspos.ne']
      _ ≤ z * l := mul_le_mul_of_nonneg_left hsl (by rw [hzDef]; positivity)
  have hzHigh : z ≤ 2 * x * l ^ 2 := by
    calc
      z ≤ y * μ := by rw [hzDef]; exact div_le_self (by positivity) hs₁
      _ ≤ (2 * x * l) * l := mul_le_mul hyHigh hμl hμpos.le (by positivity)
      _ = _ := by ring
  refine ⟨hyLow, hyHigh, hyHigh.trans ?_, hzLow, hzHigh, ?_⟩
  · calc
      2 * x * l = x * (2 * l) := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left hlx hxpos.le
      _ = x ^ 2 := by ring
  intro j hj
  let H := ξ ^ j
  obtain ⟨hHlo, hHhi⟩ := (hmem j).1 hj
  change 2 * y / x ≤ H at hHlo
  change H ≤ y / (ξ * z) at hHhi
  have hHlo' : 2 * l ^ δ ≤ H := by
    apply le_trans _ hHlo
    apply (le_div_iff₀ hxpos).2
    calc
      2 * l ^ δ * x = 2 * (x * l ^ δ) := by ring
      _ ≤ 2 * y := mul_le_mul_of_nonneg_left hyBounds.1 (by norm_num)
  have hH₁ : 1 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hξpos : 0 < ξ := by linarith
  have hcutoff : y / (ξ * z) = s / (ξ * μ) := by
    rw [hzDef]
    field_simp [hypos.ne', hspos.ne', hξpos.ne', hμpos.ne']
  have hHs : H * μ ≤ s := by
    apply (le_div_iff₀ hμpos).1
    rw [hcutoff] at hHhi
    exact hHhi.trans (div_le_div_of_nonneg_left hspos.le hμpos
      (le_mul_of_one_le_left hμpos.le hξ.le))
  have hHl : H ≤ l :=
    (le_mul_of_one_le_right hHpos.le hμ).trans (hHs.trans hsl)
  refine ⟨hHlo', hH₁, hHl, ?_, ?_⟩
  · have hpow' : l ^ M < x / l := by
      apply (lt_div_iff₀ hlpos).2
      rw [← Real.rpow_add_one hlpos.ne']
      exact hpow.trans_lt (by linarith)
    exact ((Real.rpow_le_rpow hHpos.le hHl hM.le).trans_lt hpow').trans_le hzLow
  · have hsq := pow_le_pow_left₀ (mul_nonneg hHpos.le hμpos.le) hHs 2
    rw [mul_pow, Real.sq_sqrt hlpos.le] at hsq
    exact hsq

end Goldbach.IsolatedLoggap

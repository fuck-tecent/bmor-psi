import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.CalculusSection6Aux

open scoped Classical
open MeasureTheory Set Filter

namespace Chen1978

/-!
# Wu (2004) §6 Fubini Identities (6.6)–(6.8) and Proposition 3/4 Kernel Lower Bounds

This file builds on `CalculusSection6Aux` (which proves the 1D `1/u^2` log integrals,
Wu Lemma 5.2 Fubini identities, and Wu Lemma 6.1 inequalities (6.1)–(6.3)) to establish:
- Wu (2004) eqs. (6.6), (6.7), (6.8) for any antitone `H` on `[1, 3]`;
- `prop3_kernel_lower` (Wu 2004 §6 Proof of Proposition 3);
- `prop4_kernel_lower` (Wu 2004 §6 Proof of Proposition 4).
-/

/-! ### Standalone Algebraic Helpers (fast isolated rational identities) -/

private lemma alg_subst_s' {s' t u Hv : ℝ} (hs' : s' ≠ 0) :
    Hv / (u * (1 - t - u)) =
      s' * (s' * Hv / ((s' - s' * t - s' * u) * (s' - s' * t - (s' - s' * t - s' * u)))) := by
  have heq : s' - s' * t - s' * u = s' * (1 - t - u) := by ring
  by_cases hu : u = 0
  · subst hu; simp
  · by_cases htu : 1 - t - u = 0
    · rw [heq, htu]; simp
    · have h1 : s' - s' * t - s' * u ≠ 0 := by rw [heq]; exact mul_ne_zero hs' htu
      grind

private lemma alg_subst_inv {t u Hv : ℝ} (ht : t ≠ 0) :
    Hv / (u * (1 - t - u)) =
      (1 / t) * (Hv / (((1 - t - u) / t) * (1 - ((1 - t - u) / t + 1) * t))) := by
  by_cases hu : u = 0
  · subst hu
    have h1 : 1 - ((1 - t) / t + 1) * t = 0 := by grind
    simp [h1]
  · by_cases htu : 1 - t - u = 0
    · simp [htu]
    · grind

private lemma alg_rew_G_s' (s' t v Hv : ℝ) :
    s' / (t * v * (s' - s' * t - v)) * Hv =
      s' * Hv / v * (1 / (t * (s' - v - s' * t))) := by
  have h1 : t * v * (s' - s' * t - v) = v * (t * (s' - v - s' * t)) := by ring
  rw [h1, ← div_div]
  ring

private lemma alg_rew_G_inv (t v Hv : ℝ) :
    1 / (t * v * (1 - (v + 1) * t)) * Hv =
      Hv / v * (1 / (t * (1 - (v + 1) * t))) := by
  have h1 : t * v * (1 - (v + 1) * t) = v * (t * (1 - (v + 1) * t)) := by ring
  rw [h1, ← div_div]
  ring

private lemma alg_mul_s'_factor {s' v Hv L : ℝ} (hs' : s' ≠ 0) (hv : v ≠ 0) (hs'mv : s' - v ≠ 0) :
    s' * Hv / v * (1 / (s' - v) * L) = Hv * (1 / (v * (1 - v / s')) * L) := by
  grind

private lemma alg_ratio_6_6_1 {s' κ₂ v : ℝ} (hs' : s' ≠ 0) (hκ₂ : κ₂ ≠ 0) (hs'mv : s' - v ≠ 0)
    (hden : κ₂ * s' - s' - κ₂ * v ≠ 0) (hL : 1 - 1 / κ₂ - v / s' ≠ 0) :
    (s' - v) / (2 * s') * (s' - v - s' * (1 - 1 / κ₂ - v / s')) /
        ((1 - 1 / κ₂ - v / s') * (s' - v - s' * ((s' - v) / (2 * s')))) =
      s' / (κ₂ * s' - s' - κ₂ * v) := by
  grind

private lemma alg_ratio_6_6_2 {s' v : ℝ} (hs' : s' ≠ 0) (hs'mv : s' - v ≠ 0) :
    (s' - v) / (2 * s') * (s' - v - s' * (1 / s')) /
        (1 / s' * (s' - v - s' * ((s' - v) / (2 * s')))) =
      s' - 1 - v := by
  grind

private lemma alg_ratio_6_7_1 {s' κ₁ κ₃ v : ℝ} (hs' : s' ≠ 0) (hκ₁ : κ₁ ≠ 0) (hκ₃ : κ₃ ≠ 0)
    (hL : 1 - 1 / κ₃ - v / s' ≠ 0) (h1 : κ₁ * s' - s' - κ₁ * v ≠ 0)
    (h3 : κ₃ * s' - s' - κ₃ * v ≠ 0) (hBU : s' - v - s' * (1 / κ₁) ≠ 0) :
    1 / κ₁ * (s' - v - s' * (1 - 1 / κ₃ - v / s')) /
        ((1 - 1 / κ₃ - v / s') * (s' - v - s' * (1 / κ₁))) =
      s' ^ 2 / ((κ₁ * s' - s' - κ₁ * v) * (κ₃ * s' - s' - κ₃ * v)) := by
  rw [div_eq_div_iff (mul_ne_zero hL hBU) (mul_ne_zero h1 h3)]
  field_simp
  ring

private lemma alg_ratio_6_7_2 {s' κ₁ v : ℝ} (hs' : s' ≠ 0) (hκ₁ : κ₁ ≠ 0)
    (h1 : κ₁ * s' - s' - κ₁ * v ≠ 0) (hBU : s' - v - s' * (1 / κ₁) ≠ 0) :
    1 / κ₁ * (s' - v - s' * (1 / s')) / (1 / s' * (s' - v - s' * (1 / κ₁))) =
      s' * (s' - 1 - v) / (κ₁ * s' - s' - κ₁ * v) := by
  rw [div_eq_div_iff (mul_ne_zero (one_div_ne_zero hs') hBU) h1]
  field_simp
  ring

private lemma alg_ratio_6_7_3 {s' κ₂ v : ℝ} (hs' : s' ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hBU : s' - v - s' * (1 - 1 / κ₂ - v / s') ≠ 0) :
    (1 - 1 / κ₂ - v / s') * (s' - v - s' * (1 / s')) /
        (1 / s' * (s' - v - s' * (1 - 1 / κ₂ - v / s'))) =
      (s' - 1 - v) * (κ₂ * s' - s' - κ₂ * v) / s' := by
  rw [div_eq_div_iff (mul_ne_zero (one_div_ne_zero hs') hBU) hs']
  field_simp
  ring

private lemma alg_ratio_6_8_1 {κ₁ κ₂ v : ℝ} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0) (hv1 : v + 1 ≠ 0)
    (hκ₂1 : κ₂ - 1 ≠ 0) (hκ₁v : κ₁ - 1 - v ≠ 0) (h1m : 1 - 1 / κ₂ ≠ 0)
    (hBU : 1 - (v + 1) * (1 / κ₁) ≠ 0) :
    1 / κ₁ * (1 - (v + 1) * ((1 - 1 / κ₂) / (v + 1))) /
        ((1 - 1 / κ₂) / (v + 1) * (1 - (v + 1) * (1 / κ₁))) =
      (v + 1) / ((κ₂ - 1) * (κ₁ - 1 - v)) := by
  rw [div_eq_div_iff (mul_ne_zero (div_ne_zero h1m hv1) hBU) (mul_ne_zero hκ₂1 hκ₁v)]
  field_simp
  ring

private lemma alg_ratio_6_8_2 {κ₂ v : ℝ} (hκ₂ : κ₂ ≠ 0) (hv1 : v + 1 ≠ 0) (hv2 : v + 2 ≠ 0)
    (hκ₂1 : κ₂ - 1 ≠ 0) (h1m : 1 - 1 / κ₂ ≠ 0) (hBU : 1 - (v + 1) * (1 / (v + 2)) ≠ 0) :
    1 / (v + 2) * (1 - (v + 1) * ((1 - 1 / κ₂) / (v + 1))) /
        ((1 - 1 / κ₂) / (v + 1) * (1 - (v + 1) * (1 / (v + 2)))) =
      (v + 1) / (κ₂ - 1) := by
  rw [div_eq_div_iff (mul_ne_zero (div_ne_zero h1m hv1) hBU) hκ₂1]
  field_simp
  ring

private lemma alg_ratio_6_8_3 {s' v : ℝ} (hs' : s' ≠ 0) (hv2 : v + 2 ≠ 0)
    (hBU : 1 - (v + 1) * (1 / (v + 2)) ≠ 0) :
    1 / (v + 2) * (1 - (v + 1) * (1 / s')) / (1 / s' * (1 - (v + 1) * (1 / (v + 2)))) =
      s' - 1 - v := by
  grind

/-! ### Section 4A: Wu (2004) §6 Fubini Identities (6.6), (6.7), (6.8) -/

/-- Helper: `IntervalIntegrable` of `t ↦ H t * (indIccFn a b t / d t * g t)` on `[1, 3]`
when `H` is antitone on `[1, 3]` and `g / d` is continuous on `[a, b] ⊆ [1, 3]`. -/
private lemma intervalIntegrable_H_ind_div_mul {a b : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hb3 : b ≤ 3)
    {H d g : ℝ → ℝ} (hH : AntitoneOn H (Icc 1 3))
    (hd : ContinuousOn d (Icc a b)) (hd0 : ∀ t ∈ Icc a b, d t ≠ 0)
    (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => H t * (indIccFn a b t / d t * g t)) volume 1 3 := by
  have hbase : IntervalIntegrable (fun t => H t * (g t / d t)) volume a b :=
    cs6_intervalIntegrable_antitone_mul_continuousOn hab
      (hH.mono (Icc_subset_Icc ha1 hb3)) (hg.div hd hd0)
  have hind := intervalIntegrable_indIccFn_mul ha1 hab hb3 hbase
  exact hind.congr fun t _ => by ring

/-- Wu (2004) eq. (6.6): triangle double-integral identity for any antitone `H` on `[1, 3]`. -/
theorem fubini_eq_6_6 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₂ : ℝ} (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5) (hκ₂2 : 2 ≤ κ₂) (hκ₂s' : κ₂ < s')
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂) :
    ∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), H (s' - s' * t - s' * u) / (u * (1 - t - u)) =
      ∫ t in (1 : ℝ)..3, H t *
        (indIccFn (s' - 2 * s' / κ₂) (s' - s' / κ₂ - 1) t / (t * (1 - t / s')) *
            Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
          indIccFn (s' - s' / κ₂ - 1) (s' - 2) t / (t * (1 - t / s')) *
            Real.log (s' - 1 - t)) := by
  have hs'_pos : 0 < s' := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hinv_le : 1 / s' ≤ 1 / κ₂ := one_div_le_one_div_of_le hκ₂_pos hκ₂s'.le
  have hs'_div_κ₂_gt1 : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr hκ₂s'
  have h2s' : 2 * s' / κ₂ = 2 * (s' / κ₂) := by ring
  let α₂ := s' - 2
  let α₄ := s' - s' / κ₂ - 1
  let α₆ := s' - 2 * s' / κ₂
  have hα₆_lt_α₄ : α₆ < α₄ := by dsimp only [α₆, α₄]; linarith
  have hα₄_lt_α₂ : α₄ < α₂ := by dsimp only [α₄, α₂]; linarith
  have hα₆_le_α₂ : α₆ ≤ α₂ := (hα₆_lt_α₄.trans hα₄_lt_α₂).le
  have hα₂_le3 : α₂ ≤ 3 := by dsimp only [α₂]; linarith
  have hsubst : EqOn
      (fun t => (1 / t) * ∫ u in t..(1 / κ₂), H (s' - s' * t - s' * u) / (u * (1 - t - u)))
      (fun t => ∫ v in (s' - s' * t - s' / κ₂)..(s' - 2 * s' * t),
        (s' / (t * v * (s' - s' * t - v))) * H v) (uIcc (1 / s') (1 / κ₂)) := by
    intro t _
    dsimp only
    have hinner_rew : (fun u => H (s' - s' * t - s' * u) / (u * (1 - t - u))) =
        fun u => s' * (fun v => s' * H v / (v * (s' - s' * t - v))) ((s' - s' * t) - s' * u) := by
      ext u; exact alg_subst_s' hs'_pos.ne'
    rw [hinner_rew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_mul
        (fun v => s' * H v / (v * (s' - s' * t - v))) hs'_pos.ne' (s' - s' * t),
      smul_eq_mul, ← mul_assoc s' s'⁻¹, mul_inv_cancel₀ hs'_pos.ne', one_mul,
      ← intervalIntegral.integral_const_mul]
    have hlim1 : s' - s' * t - s' * (1 / κ₂) = s' - s' * t - s' / κ₂ := by ring
    have hlim2 : s' - s' * t - s' * t = s' - 2 * s' * t := by ring
    rw [hlim1, hlim2]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [one_div_mul_eq_div, div_div]
    have : v * (s' - s' * t - v) * t = t * v * (s' - s' * t - v) := by ring
    rw [this]; ring
  rw [intervalIntegral.integral_congr hsubst]
  let S : Set (ℝ × ℝ) := { z | s' - s' * z.1 - s' / κ₂ ≤ z.2 ∧ z.2 ≤ s' - 2 * s' * z.1 }
  have hS : MeasurableSet S :=
    (measurableSet_le ((measurable_const.sub (measurable_const.mul measurable_fst)).sub
        measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub (measurable_const.mul measurable_fst)))
  let G : ℝ × ℝ → ℝ := fun z => s' / (z.1 * z.2 * (s' - s' * z.1 - z.2))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (1 / s') (1 / κ₂))).prod (volume.restrict (Ioc α₆ α₂))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div ((measurable_fst.mul measurable_snd).mul
      ((measurable_const.sub (measurable_const.mul measurable_fst)).sub measurable_snd))
  have hF_int : Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc (1 / s') (1 / κ₂))).prod (volume.restrict (Ioc α₆ α₂))) := by
    refine integrable_indicator_mul_antitone hα₆_le_α₂ hS hG_meas
      (hH_anti.mono (Icc_subset_Icc hα₆1 hα₂_le3)) (s' ^ 2) (by positivity) ?_
    intro z hz
    have hz1_lo : 1 / s' < z.1 := hz.2.1.1
    have hz2_lo : 1 < z.2 := lt_of_le_of_lt hα₆1 hz.2.2.1
    have hz_ub : z.2 ≤ s' - 2 * s' * z.1 := hz.1.2
    have hrem : 1 < s' - s' * z.1 - z.2 := by
      have h1 : 1 < s' * z.1 := by
        have := mul_lt_mul_of_pos_left hz1_lo hs'_pos
        rwa [mul_one_div_cancel hs'_pos.ne'] at this
      linarith
    have hden_ge : 1 / s' ≤ z.1 * z.2 * (s' - s' * z.1 - z.2) := by
      have h1 : 1 / s' ≤ z.1 * z.2 := by nlinarith [show (0 : ℝ) < 1 / s' by positivity]
      nlinarith [show (0 : ℝ) < 1 / s' by positivity]
    have hden_pos : 0 < z.1 * z.2 * (s' - s' * z.1 - z.2) :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hs'_pos hden_pos)]
    have hle := div_le_div_of_nonneg_left hs'_pos.le (by positivity : (0 : ℝ) < 1 / s') hden_ge
    have heq : s' / (1 / s') = s' ^ 2 := by field_simp [hs'_pos.ne']
    linarith
  have h1_bounds : ∀ t ∈ Ioc (1 / s') (1 / κ₂),
      α₆ ≤ s' - s' * t - s' / κ₂ ∧ s' - s' * t - s' / κ₂ ≤ s' - 2 * s' * t ∧
        s' - 2 * s' * t ≤ α₂ := by
    intro t ht
    have hst1 : 1 ≤ s' * t := by
      have := mul_le_mul_of_nonneg_left ht.1.le hs'_pos.le
      rwa [mul_one_div_cancel hs'_pos.ne'] at this
    have hst2 : s' * t ≤ s' / κ₂ := by
      have := mul_le_mul_of_nonneg_left ht.2 hs'_pos.le
      rwa [mul_one_div] at this
    dsimp only [α₆, α₂]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h1_mem : ∀ t ∈ Ioc (1 / s') (1 / κ₂), ∀ v ∈ Ioo α₆ α₂,
      v ≠ s' - s' * t - s' / κ₂ → v ≠ s' - 2 * s' * t →
      ((t, v) ∈ S ↔ s' - s' * t - s' / κ₂ ≤ v ∧ v ≤ s' - 2 * s' * t) :=
    fun _ _ _ _ _ _ => Iff.rfl
  let L₂ : ℝ → ℝ := fun v => max (1 / s') (1 - 1 / κ₂ - v / s')
  let U₂ : ℝ → ℝ := fun v => (s' - v) / (2 * s')
  have h2_bounds : ∀ v ∈ Ioc α₆ α₂, 1 / s' ≤ L₂ v ∧ L₂ v ≤ U₂ v ∧ U₂ v ≤ 1 / κ₂ := by
    intro v hv
    have hv_lo : α₆ ≤ v := hv.1.le
    have hv_hi : v ≤ α₂ := hv.2
    have h1 : 1 / s' ≤ U₂ v := by
      dsimp only [U₂, α₂] at *
      rw [div_le_div_iff₀ hs'_pos (by positivity)]
      nlinarith
    have h2 : 1 - 1 / κ₂ - v / s' ≤ U₂ v := by
      dsimp only [U₂, α₆] at *
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * ((s' - v) / (2 * s')) = (s' - v) / 2 := by field_simp [hs'_pos.ne']
      nlinarith
    have h3 : U₂ v ≤ 1 / κ₂ := by
      dsimp only [U₂, α₆] at *
      rw [div_le_div_iff₀ (by positivity) hκ₂_pos]
      have ha : s' / κ₂ * κ₂ = s' := div_mul_cancel₀ s' hκ₂_pos.ne'
      nlinarith
    exact ⟨le_max_left _ _, max_le h1 h2, h3⟩
  have h2_mem : ∀ v ∈ Ioc α₆ α₂, ∀ t ∈ Ioo (1 / s') (1 / κ₂),
      t ≠ L₂ v → t ≠ U₂ v → ((t, v) ∈ S ↔ L₂ v ≤ t ∧ t ≤ U₂ v) := by
    intro v _ t ht _ _
    simp only [S, mem_ofPred_eq, L₂, U₂, max_le_iff, ht.1.le, true_and]
    have h1 : s' - s' * t - s' / κ₂ ≤ v ↔ 1 - 1 / κ₂ - v / s' ≤ t := by
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      constructor <;> intro h <;> nlinarith
    have h2 : v ≤ s' - 2 * s' * t ↔ t ≤ (s' - v) / (2 * s') := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * s')]
      constructor <;> intro h <;> linarith
    exact and_congr h1 h2
  have hswap := fubini_interval_swap hinv_le hα₆_le_α₂ hF_int h1_bounds h1_mem h2_bounds h2_mem
  rw [hswap]
  have hpart1 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / (v * (1 - v / s')) * Real.log (s' / (κ₂ * s' - s' - κ₂ * v))))
      (uIcc α₆ α₄) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₆_lt_α₄.le] at hv
    have hL2 : L₂ v = 1 - 1 / κ₂ - v / s' := by
      dsimp only [L₂, α₄] at *
      refine max_eq_right ?_
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      nlinarith [hv.2]
    rw [hL2]
    have hv_pos : 0 < v := lt_of_lt_of_le (by linarith) hv.1
    have hs'mv : 0 < s' - v := by dsimp only [α₄] at hv; linarith [hv.2]
    have hL_pos : 0 < 1 - 1 / κ₂ - v / s' := by
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      dsimp only [α₄] at hv
      nlinarith [hv.2]
    have hLU : 1 - 1 / κ₂ - v / s' ≤ U₂ v := by
      dsimp only [U₂, α₆] at *
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * ((s' - v) / (2 * s')) = (s' - v) / 2 := by field_simp [hs'_pos.ne']
      nlinarith [hv.1]
    have hBU : s' * U₂ v < s' - v := by
      dsimp only [U₂]
      have ha : s' * ((s' - v) / (2 * s')) = (s' - v) / 2 := by field_simp [hs'_pos.ne']
      linarith
    have hrew : (fun t => G (t, v) * H v) =
        fun t => (s' * H v / v) * (1 / (t * ((s' - v) - s' * t))) := by
      ext t; exact alg_rew_G_s' s' t v (H v)
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_inv_mul_sub_mul hs'mv hs'_pos hL_pos hLU hBU]
    have hden_pos : 0 < κ₂ * s' - s' - κ₂ * v := by
      have h1 : κ₂ * (s' - s' / κ₂ - 1) = κ₂ * s' - s' - κ₂ := by field_simp [hκ₂_pos.ne']
      dsimp only [α₄] at hv
      nlinarith [hv.2]
    rw [alg_ratio_6_6_1 hs'_pos.ne' hκ₂_pos.ne' hs'mv.ne' hden_pos.ne' hL_pos.ne']
    exact alg_mul_s'_factor hs'_pos.ne' hv_pos.ne' hs'mv.ne'
  have hpart2 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / (v * (1 - v / s')) * Real.log (s' - 1 - v)))
      (uIcc α₄ α₂) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₄_lt_α₂.le] at hv
    have hL2 : L₂ v = 1 / s' := by
      dsimp only [L₂, α₄] at *
      refine max_eq_left ?_
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      nlinarith [hv.1]
    rw [hL2]
    have hv_pos : 0 < v := lt_of_lt_of_le (by linarith) hv.1
    have hs'mv : 0 < s' - v := by dsimp only [α₂] at hv; linarith [hv.2]
    have hLU : 1 / s' ≤ U₂ v := by
      dsimp only [U₂, α₂] at *
      rw [div_le_div_iff₀ hs'_pos (by positivity)]
      nlinarith [hv.2]
    have hBU : s' * U₂ v < s' - v := by
      dsimp only [U₂]
      have ha : s' * ((s' - v) / (2 * s')) = (s' - v) / 2 := by field_simp [hs'_pos.ne']
      linarith
    have hrew : (fun t => G (t, v) * H v) =
        fun t => (s' * H v / v) * (1 / (t * ((s' - v) - s' * t))) := by
      ext t; exact alg_rew_G_s' s' t v (H v)
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_inv_mul_sub_mul hs'mv hs'_pos (by positivity) hLU hBU]
    rw [alg_ratio_6_6_2 hs'_pos.ne' hs'mv.ne']
    exact alg_mul_s'_factor hs'_pos.ne' hv_pos.ne' hs'mv.ne'
  have hd_cont : ∀ a b : ℝ, 1 ≤ a → b ≤ α₂ →
      ContinuousOn (fun t : ℝ => t * (1 - t / s')) (Icc a b) := fun _ _ _ _ =>
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const s'))
  have hd_ne : ∀ a b : ℝ, 1 ≤ a → b ≤ α₂ → ∀ t ∈ Icc a b, t * (1 - t / s') ≠ 0 := by
    intro a b ha hb t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1mt : 0 < 1 - t / s' := by
      have : t / s' < 1 := (div_lt_one hs'_pos).mpr (by dsimp only [α₂] at hb; linarith [ht.2])
      linarith
    exact mul_ne_zero ht_pos.ne' h1mt.ne'
  have hg1_cont : ContinuousOn (fun t : ℝ => Real.log (s' / (κ₂ * s' - s' - κ₂ * t)))
      (Icc α₆ α₄) := by
    refine ContinuousOn.log (continuousOn_const.div
      ((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
      fun t ht => ?_) fun t ht => ?_
    · have h1 : κ₂ * α₄ = κ₂ * s' - s' - κ₂ := by dsimp only [α₄]; field_simp [hκ₂_pos.ne']
      exact (by nlinarith [ht.2] : 0 < κ₂ * s' - s' - κ₂ * t).ne'
    · have h1 : κ₂ * α₄ = κ₂ * s' - s' - κ₂ := by dsimp only [α₄]; field_simp [hκ₂_pos.ne']
      exact (div_pos hs'_pos (by nlinarith [ht.2] : 0 < κ₂ * s' - s' - κ₂ * t)).ne'
  have hg2_cont : ContinuousOn (fun t : ℝ => Real.log (s' - 1 - t)) (Icc α₄ α₂) := by
    refine ContinuousOn.log
      ((continuousOn_const.sub continuousOn_const).sub continuousOn_id) fun t ht => ?_
    dsimp only [α₂] at ht
    exact (by linarith [ht.2] : s' - 1 - t ≠ 0)
  have hint1 : IntervalIntegrable
      (fun v => H v * (1 / (v * (1 - v / s')) * Real.log (s' / (κ₂ * s' - s' - κ₂ * v))))
      volume α₆ α₄ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₆_lt_α₄.le
      (hH_anti.mono (Icc_subset_Icc hα₆1 (hα₄_lt_α₂.le.trans hα₂_le3)))
      (hg1_cont.div (hd_cont α₆ α₄ hα₆1 hα₄_lt_α₂.le) (hd_ne α₆ α₄ hα₆1 hα₄_lt_α₂.le))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint2 : IntervalIntegrable
      (fun v => H v * (1 / (v * (1 - v / s')) * Real.log (s' - 1 - v)))
      volume α₄ α₂ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₄_lt_α₂.le
      (hH_anti.mono (Icc_subset_Icc (hα₆1.trans hα₆_lt_α₄.le) hα₂_le3))
      (hg2_cont.div (hd_cont α₄ α₂ (hα₆1.trans hα₆_lt_α₄.le) le_rfl)
        (hd_ne α₄ α₂ (hα₆1.trans hα₆_lt_α₄.le) le_rfl))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint1.congr (hpart1.symm.mono uIoc_subset_uIcc))
    (hint2.congr (hpart2.symm.mono uIoc_subset_uIcc)),
    intervalIntegral.integral_congr hpart1, intervalIntegral.integral_congr hpart2]
  have hext1 : ∫ v in α₆..α₄,
        H v * (1 / (v * (1 - v / s')) * Real.log (s' / (κ₂ * s' - s' - κ₂ * v))) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₆ α₄ t / (t * (1 - t / s')) *
        Real.log (s' / (κ₂ * s' - s' - κ₂ * t))) := by
    rw [← integral_indIccFn_mul hα₆1 hα₆_lt_α₄.le (hα₄_lt_α₂.le.trans hα₂_le3)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hext2 : ∫ v in α₄..α₂,
        H v * (1 / (v * (1 - v / s')) * Real.log (s' - 1 - v)) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₄ α₂ t / (t * (1 - t / s')) *
        Real.log (s' - 1 - t)) := by
    rw [← integral_indIccFn_mul (hα₆1.trans hα₆_lt_α₄.le) hα₄_lt_α₂.le hα₂_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hext1, hext2, ← intervalIntegral.integral_add
    (intervalIntegrable_H_ind_div_mul hα₆1 hα₆_lt_α₄.le (hα₄_lt_α₂.le.trans hα₂_le3) hH_anti
      (hd_cont α₆ α₄ hα₆1 hα₄_lt_α₂.le) (hd_ne α₆ α₄ hα₆1 hα₄_lt_α₂.le) hg1_cont)
    (intervalIntegrable_H_ind_div_mul (hα₆1.trans hα₆_lt_α₄.le) hα₄_lt_α₂.le hα₂_le3 hH_anti
      (hd_cont α₄ α₂ (hα₆1.trans hα₆_lt_α₄.le) le_rfl)
      (hd_ne α₄ α₂ (hα₆1.trans hα₆_lt_α₄.le) le_rfl) hg2_cont)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- Step 1 of Wu (2004) eq. (6.7): inner affine substitution and Fubini swap. -/
private lemma fubini_eq_6_7_swap {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₁ κ₂ κ₃ : ℝ} (hs'5 : s' ≤ 5)
    (hκ₃2 : 2 ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁) (hκ₁s' : κ₁ ≤ s')
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₅₈ : s' - s' / κ₃ - 1 < s' - s' / κ₁ - s' / κ₂) :
    ∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H (s' - s' * t - s' * u) / (u * (1 - t - u)) =
      ∫ v in (s' - s' / κ₁ - s' / κ₃)..(s' - s' / κ₂ - 1),
        ∫ t in (max (1 / s') (1 - 1 / κ₃ - v / s'))..(min (1 / κ₁) (1 - 1 / κ₂ - v / s')),
          (s' / (t * v * (s' - s' * t - v))) * H v := by
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hinv_t : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le hκ₁_pos hκ₁s'
  have hinv_u : 1 / κ₂ ≤ 1 / κ₃ := one_div_le_one_div_of_le hκ₃_pos hκ₃₂.le
  let α₂ := s' - 2
  let α₄ := s' - s' / κ₂ - 1
  let α₅ := s' - s' / κ₃ - 1
  let α₇ := s' - s' / κ₁ - s' / κ₃
  let α₈ := s' - s' / κ₁ - s' / κ₂
  have hs'_div_κ₁_ge1 : 1 ≤ s' / κ₁ := (one_le_div hκ₁_pos).mpr hκ₁s'
  have hs'_div_κ₂_gt1 : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr (hκ₂₁.trans_le hκ₁s')
  have hα₇_le_α₅ : α₇ ≤ α₅ := by dsimp only [α₇, α₅]; linarith
  have hα₈_le_α₄ : α₈ ≤ α₄ := by dsimp only [α₈, α₄]; linarith
  have hα₄_lt_α₂ : α₄ < α₂ := by dsimp only [α₄, α₂]; linarith
  have hα₂_le3 : α₂ ≤ 3 := by dsimp only [α₂]; linarith
  have hα₇_le_α₄ : α₇ ≤ α₄ := (hα₇_le_α₅.trans_lt hα₅₈).le.trans hα₈_le_α₄
  have hsubst : EqOn
      (fun t => (1 / t) * ∫ u in (1 / κ₂)..(1 / κ₃),
        H (s' - s' * t - s' * u) / (u * (1 - t - u)))
      (fun t => ∫ v in (s' - s' * t - s' / κ₃)..(s' - s' * t - s' / κ₂),
        (s' / (t * v * (s' - s' * t - v))) * H v) (uIcc (1 / s') (1 / κ₁)) := by
    intro t _
    dsimp only
    have hinner_rew : (fun u => H (s' - s' * t - s' * u) / (u * (1 - t - u))) =
        fun u => s' * (fun v => s' * H v / (v * (s' - s' * t - v))) ((s' - s' * t) - s' * u) := by
      ext u; exact alg_subst_s' hs'_pos.ne'
    rw [hinner_rew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_mul
        (fun v => s' * H v / (v * (s' - s' * t - v))) hs'_pos.ne' (s' - s' * t),
      smul_eq_mul, ← mul_assoc s' s'⁻¹, mul_inv_cancel₀ hs'_pos.ne', one_mul,
      ← intervalIntegral.integral_const_mul]
    have hlim1 : s' - s' * t - s' * (1 / κ₃) = s' - s' * t - s' / κ₃ := by ring
    have hlim2 : s' - s' * t - s' * (1 / κ₂) = s' - s' * t - s' / κ₂ := by ring
    rw [hlim1, hlim2]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [one_div_mul_eq_div, div_div]
    have : v * (s' - s' * t - v) * t = t * v * (s' - s' * t - v) := by ring
    rw [this]; ring
  rw [intervalIntegral.integral_congr hsubst]
  let S : Set (ℝ × ℝ) := { z | s' - s' * z.1 - s' / κ₃ ≤ z.2 ∧ z.2 ≤ s' - s' * z.1 - s' / κ₂ }
  have hS : MeasurableSet S :=
    (measurableSet_le ((measurable_const.sub (measurable_const.mul measurable_fst)).sub
        measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd
        ((measurable_const.sub (measurable_const.mul measurable_fst)).sub measurable_const))
  let G : ℝ × ℝ → ℝ := fun z => s' / (z.1 * z.2 * (s' - s' * z.1 - z.2))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (1 / s') (1 / κ₁))).prod (volume.restrict (Ioc α₇ α₄))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div ((measurable_fst.mul measurable_snd).mul
      ((measurable_const.sub (measurable_const.mul measurable_fst)).sub measurable_snd))
  have hF_int : Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc (1 / s') (1 / κ₁))).prod (volume.restrict (Ioc α₇ α₄))) := by
    refine integrable_indicator_mul_antitone hα₇_le_α₄ hS hG_meas
      (hH_anti.mono (Icc_subset_Icc hα₇1 (hα₄_lt_α₂.le.trans hα₂_le3))) (s' ^ 2) (by positivity) ?_
    intro z hz
    have hz1_lo : 1 / s' < z.1 := hz.2.1.1
    have hz2_lo : 1 < z.2 := lt_of_le_of_lt hα₇1 hz.2.2.1
    have hz_ub : z.2 ≤ s' - s' * z.1 - s' / κ₂ := hz.1.2
    have hrem : 1 < s' - s' * z.1 - z.2 := by linarith
    have hden_ge : 1 / s' ≤ z.1 * z.2 * (s' - s' * z.1 - z.2) := by
      have h1 : 1 / s' ≤ z.1 * z.2 := by nlinarith [show (0 : ℝ) < 1 / s' by positivity]
      nlinarith [show (0 : ℝ) < 1 / s' by positivity]
    have hden_pos : 0 < z.1 * z.2 * (s' - s' * z.1 - z.2) :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hs'_pos hden_pos)]
    have hle := div_le_div_of_nonneg_left hs'_pos.le (by positivity : (0 : ℝ) < 1 / s') hden_ge
    have heq : s' / (1 / s') = s' ^ 2 := by field_simp [hs'_pos.ne']
    linarith
  have h1_bounds : ∀ t ∈ Ioc (1 / s') (1 / κ₁),
      α₇ ≤ s' - s' * t - s' / κ₃ ∧ s' - s' * t - s' / κ₃ ≤ s' - s' * t - s' / κ₂ ∧
        s' - s' * t - s' / κ₂ ≤ α₄ := by
    intro t ht
    have hst1 : 1 ≤ s' * t := by
      have := mul_le_mul_of_nonneg_left ht.1.le hs'_pos.le
      rwa [mul_one_div_cancel hs'_pos.ne'] at this
    have hst2 : s' * t ≤ s' / κ₁ := by
      have := mul_le_mul_of_nonneg_left ht.2 hs'_pos.le
      rwa [mul_one_div] at this
    have hκ : s' / κ₂ ≤ s' / κ₃ := div_le_div_of_nonneg_left hs'_pos.le hκ₃_pos hκ₃₂.le
    dsimp only [α₇, α₄]
    exact ⟨by linarith, by linarith, by linarith⟩
  have h1_mem : ∀ t ∈ Ioc (1 / s') (1 / κ₁), ∀ v ∈ Ioo α₇ α₄,
      v ≠ s' - s' * t - s' / κ₃ → v ≠ s' - s' * t - s' / κ₂ →
      ((t, v) ∈ S ↔ s' - s' * t - s' / κ₃ ≤ v ∧ v ≤ s' - s' * t - s' / κ₂) :=
    fun _ _ _ _ _ _ => Iff.rfl
  let L₂ : ℝ → ℝ := fun v => max (1 / s') (1 - 1 / κ₃ - v / s')
  let U₂ : ℝ → ℝ := fun v => min (1 / κ₁) (1 - 1 / κ₂ - v / s')
  have h2_bounds : ∀ v ∈ Ioc α₇ α₄, 1 / s' ≤ L₂ v ∧ L₂ v ≤ U₂ v ∧ U₂ v ≤ 1 / κ₁ := by
    intro v hv
    have h1 : 1 / s' ≤ 1 - 1 / κ₂ - v / s' := by
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      dsimp only [α₄] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.2] : s' * (1 / s') ≤ s' * (1 - 1 / κ₂ - v / s')) hs'_pos
    have h2 : 1 - 1 / κ₃ - v / s' ≤ 1 / κ₁ := by
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / κ₁) = s' / κ₁ := mul_one_div s' κ₁
      dsimp only [α₇] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.1] : s' * (1 - 1 / κ₃ - v / s') ≤ s' * (1 / κ₁)) hs'_pos
    have h3 : 1 - 1 / κ₃ - v / s' ≤ 1 - 1 / κ₂ - v / s' := by linarith [hinv_u]
    exact ⟨le_max_left _ _, max_le (le_min hinv_t h1) (le_min h2 h3), min_le_left _ _⟩
  have h2_mem : ∀ v ∈ Ioc α₇ α₄, ∀ t ∈ Ioo (1 / s') (1 / κ₁),
      t ≠ L₂ v → t ≠ U₂ v → ((t, v) ∈ S ↔ L₂ v ≤ t ∧ t ≤ U₂ v) := by
    intro v _ t ht _ _
    simp only [S, mem_ofPred_eq, L₂, U₂, max_le_iff, le_min_iff, ht.1.le, ht.2.le, true_and]
    have h1 : s' - s' * t - s' / κ₃ ≤ v ↔ 1 - 1 / κ₃ - v / s' ≤ t := by
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      constructor <;> intro h
      · exact le_of_mul_le_mul_left (by linarith : s' * (1 - 1 / κ₃ - v / s') ≤ s' * t) hs'_pos
      · have := mul_le_mul_of_nonneg_left h hs'_pos.le; linarith
    have h2 : v ≤ s' - s' * t - s' / κ₂ ↔ t ≤ 1 - 1 / κ₂ - v / s' := by
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      constructor <;> intro h
      · exact le_of_mul_le_mul_left (by linarith : s' * t ≤ s' * (1 - 1 / κ₂ - v / s')) hs'_pos
      · have := mul_le_mul_of_nonneg_left h hs'_pos.le; linarith
    exact and_congr h1 h2
  exact fubini_interval_swap hinv_t hα₇_le_α₄ hF_int h1_bounds h1_mem h2_bounds h2_mem

/-- Wu (2004) eq. (6.7): rectangle double-integral identity for any antitone `H` on `[1, 3]`. -/
theorem fubini_eq_6_7 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₁ κ₂ κ₃ : ℝ} (hs'5 : s' ≤ 5)
    (hκ₃2 : 2 ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁) (hκ₁s' : κ₁ ≤ s')
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₅₈ : s' - s' / κ₃ - 1 < s' - s' / κ₁ - s' / κ₂) :
    ∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H (s' - s' * t - s' * u) / (u * (1 - t - u)) =
      ∫ t in (1 : ℝ)..3, H t * L1Fn s' κ₁ κ₂ κ₃ t := by
  rw [fubini_eq_6_7_swap hH_anti hs'5 hκ₃2 hκ₃₂ hκ₂₁ hκ₁s' hα₇1 hα₅₈]
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hinv_t : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le hκ₁_pos hκ₁s'
  let α₂ := s' - 2
  let α₄ := s' - s' / κ₂ - 1
  let α₅ := s' - s' / κ₃ - 1
  let α₇ := s' - s' / κ₁ - s' / κ₃
  let α₈ := s' - s' / κ₁ - s' / κ₂
  have hs'_div_κ₁_ge1 : 1 ≤ s' / κ₁ := (one_le_div hκ₁_pos).mpr hκ₁s'
  have hs'_div_κ₂_gt1 : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr (hκ₂₁.trans_le hκ₁s')
  have hα₇_le_α₅ : α₇ ≤ α₅ := by dsimp only [α₇, α₅]; linarith
  have hα₈_le_α₄ : α₈ ≤ α₄ := by dsimp only [α₈, α₄]; linarith
  have hα₄_lt_α₂ : α₄ < α₂ := by dsimp only [α₄, α₂]; linarith
  have hα₂_le3 : α₂ ≤ 3 := by dsimp only [α₂]; linarith
  let L₂ : ℝ → ℝ := fun v => max (1 / s') (1 - 1 / κ₃ - v / s')
  let U₂ : ℝ → ℝ := fun v => min (1 / κ₁) (1 - 1 / κ₂ - v / s')
  let G : ℝ × ℝ → ℝ := fun z => s' / (z.1 * z.2 * (s' - s' * z.1 - z.2))
  have hrew_G : ∀ v : ℝ, (fun t => G (t, v) * H v) =
      fun t => (s' * H v / v) * (1 / (t * ((s' - v) - s' * t))) := by
    intro v; ext t; exact alg_rew_G_s' s' t v (H v)
  have hκ₁_den : ∀ v ≤ α₈, 0 < κ₁ * s' - s' - κ₁ * v := by
    intro v hv
    have h1 : κ₁ * α₈ = κ₁ * s' - s' - κ₁ * (s' / κ₂) := by dsimp only [α₈]; field_simp [hκ₁_pos.ne']
    have h2 : 0 < κ₁ * (s' / κ₂) := mul_pos hκ₁_pos (div_pos hs'_pos hκ₂_pos)
    have h3 : κ₁ * v ≤ κ₁ * α₈ := mul_le_mul_of_nonneg_left hv hκ₁_pos.le
    linarith
  have hκ₃_den : ∀ v ≤ α₅, 0 < κ₃ * s' - s' - κ₃ * v := by
    intro v hv
    have h1 : κ₃ * α₅ = κ₃ * s' - s' - κ₃ := by dsimp only [α₅]; field_simp [hκ₃_pos.ne']
    have h3 : κ₃ * v ≤ κ₃ * α₅ := mul_le_mul_of_nonneg_left hv hκ₃_pos.le
    linarith
  have hκ₂_den : ∀ v ≤ α₄, 0 < κ₂ * s' - s' - κ₂ * v := by
    intro v hv
    have h1 : κ₂ * α₄ = κ₂ * s' - s' - κ₂ := by dsimp only [α₄]; field_simp [hκ₂_pos.ne']
    have h3 : κ₂ * v ≤ κ₂ * α₄ := mul_le_mul_of_nonneg_left hv hκ₂_pos.le
    linarith
  have hpart1 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / (v * (1 - v / s')) *
        Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * v) * (κ₃ * s' - s' - κ₃ * v)))))
      (uIcc α₇ α₅) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₇_le_α₅] at hv
    have hL2 : L₂ v = 1 - 1 / κ₃ - v / s' := by
      refine max_eq_right ?_
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      dsimp only [α₅] at hv
      exact le_of_mul_le_mul_left (by linarith [hv.2] : s' * (1 / s') ≤ s' * (1 - 1 / κ₃ - v / s'))
        hs'_pos
    have hU2 : U₂ v = 1 / κ₁ := by
      refine min_eq_left ?_
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / κ₁) = s' / κ₁ := mul_one_div s' κ₁
      dsimp only [α₅] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.2, hα₅₈] : s' * (1 / κ₁) ≤ s' * (1 - 1 / κ₂ - v / s')) hs'_pos
    rw [hL2, hU2, hrew_G, intervalIntegral.integral_const_mul]
    have hv_pos : 0 < v := lt_of_lt_of_le (by linarith) hv.1
    have hs'mv : 0 < s' - v := by linarith [hv.2, hα₅₈, hα₈_le_α₄, hα₄_lt_α₂]
    have hL_pos : 0 < 1 - 1 / κ₃ - v / s' := by
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      dsimp only [α₅] at hv
      exact pos_of_mul_pos_right (by linarith [hv.2] : 0 < s' * (1 - 1 / κ₃ - v / s')) hs'_pos.le
    have hLU : 1 - 1 / κ₃ - v / s' ≤ 1 / κ₁ := by
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / κ₁) = s' / κ₁ := mul_one_div s' κ₁
      dsimp only [α₇] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.1] : s' * (1 - 1 / κ₃ - v / s') ≤ s' * (1 / κ₁)) hs'_pos
    have hBU : s' * (1 / κ₁) < s' - v := by
      have h1 := hκ₁_den v (hv.2.trans hα₅₈.le)
      have hb : κ₁ * (s' - v - s' * (1 / κ₁)) = κ₁ * s' - s' - κ₁ * v := by
        field_simp [hκ₁_pos.ne']; ring
      have hc : 0 < s' - v - s' * (1 / κ₁) := pos_of_mul_pos_right (hb.symm ▸ h1) hκ₁_pos.le
      linarith
    rw [integral_inv_mul_sub_mul hs'mv hs'_pos hL_pos hLU hBU]
    rw [alg_ratio_6_7_1 hs'_pos.ne' hκ₁_pos.ne' hκ₃_pos.ne' hL_pos.ne'
      (hκ₁_den v (hv.2.trans hα₅₈.le)).ne' (hκ₃_den v hv.2).ne' (by linarith)]
    exact alg_mul_s'_factor hs'_pos.ne' hv_pos.ne' hs'mv.ne'
  have hpart2 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / (v * (1 - v / s')) *
        Real.log (s' * (s' - 1 - v) / (κ₁ * s' - s' - κ₁ * v))))
      (uIcc α₅ α₈) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₅₈.le] at hv
    have hL2 : L₂ v = 1 / s' := by
      refine max_eq_left ?_
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      exact le_of_mul_le_mul_left
        (by linarith [hv.1] : s' * (1 - 1 / κ₃ - v / s') ≤ s' * (1 / s')) hs'_pos
    have hU2 : U₂ v = 1 / κ₁ := by
      refine min_eq_left ?_
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / κ₁) = s' / κ₁ := mul_one_div s' κ₁
      exact le_of_mul_le_mul_left
        (by linarith [hv.2] : s' * (1 / κ₁) ≤ s' * (1 - 1 / κ₂ - v / s')) hs'_pos
    rw [hL2, hU2, hrew_G, intervalIntegral.integral_const_mul]
    have hv_pos : 0 < v := lt_of_lt_of_le (by linarith) (hα₇_le_α₅.trans hv.1)
    have hs'mv : 0 < s' - v := by linarith [hv.2, hα₈_le_α₄, hα₄_lt_α₂]
    have hBU : s' * (1 / κ₁) < s' - v := by
      have h1 := hκ₁_den v hv.2
      have hb : κ₁ * (s' - v - s' * (1 / κ₁)) = κ₁ * s' - s' - κ₁ * v := by
        field_simp [hκ₁_pos.ne']; ring
      have hc : 0 < s' - v - s' * (1 / κ₁) := pos_of_mul_pos_right (hb.symm ▸ h1) hκ₁_pos.le
      linarith
    rw [integral_inv_mul_sub_mul hs'mv hs'_pos (one_div_pos.mpr hs'_pos) hinv_t hBU]
    rw [alg_ratio_6_7_2 hs'_pos.ne' hκ₁_pos.ne' (hκ₁_den v hv.2).ne' (by linarith)]
    exact alg_mul_s'_factor hs'_pos.ne' hv_pos.ne' hs'mv.ne'
  have hpart3 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / (v * (1 - v / s')) *
        Real.log ((s' - 1 - v) * (κ₂ * s' - s' - κ₂ * v) / s')))
      (uIcc α₈ α₄) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₈_le_α₄] at hv
    have hL2 : L₂ v = 1 / s' := by
      refine max_eq_left ?_
      have ha : s' * (1 - 1 / κ₃ - v / s') = s' - s' / κ₃ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      dsimp only [α₈] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.1, hα₅₈] : s' * (1 - 1 / κ₃ - v / s') ≤ s' * (1 / s')) hs'_pos
    have hU2 : U₂ v = 1 - 1 / κ₂ - v / s' := by
      refine min_eq_right ?_
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / κ₁) = s' / κ₁ := mul_one_div s' κ₁
      dsimp only [α₈] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.1] : s' * (1 - 1 / κ₂ - v / s') ≤ s' * (1 / κ₁)) hs'_pos
    rw [hL2, hU2, hrew_G, intervalIntegral.integral_const_mul]
    have hv_pos : 0 < v := lt_of_lt_of_le (by linarith) ((hα₇_le_α₅.trans hα₅₈.le).trans hv.1)
    have hs'mv : 0 < s' - v := by linarith [hv.2, hα₄_lt_α₂]
    have hLU : 1 / s' ≤ 1 - 1 / κ₂ - v / s' := by
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      have hb : s' * (1 / s') = 1 := mul_one_div_cancel hs'_pos.ne'
      dsimp only [α₄] at hv
      exact le_of_mul_le_mul_left
        (by linarith [hv.2] : s' * (1 / s') ≤ s' * (1 - 1 / κ₂ - v / s')) hs'_pos
    have hBU : s' * (1 - 1 / κ₂ - v / s') < s' - v := by
      have ha : s' * (1 - 1 / κ₂ - v / s') = s' - s' / κ₂ - v := by field_simp [hs'_pos.ne']
      linarith
    rw [integral_inv_mul_sub_mul hs'mv hs'_pos (one_div_pos.mpr hs'_pos) hLU hBU]
    rw [alg_ratio_6_7_3 hs'_pos.ne' hκ₂_pos.ne' (by linarith)]
    exact alg_mul_s'_factor hs'_pos.ne' hv_pos.ne' hs'mv.ne'
  have hd_cont : ∀ a b : ℝ, 1 ≤ a → b ≤ α₄ →
      ContinuousOn (fun t : ℝ => t * (1 - t / s')) (Icc a b) := fun _ _ _ _ =>
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const s'))
  have hd_ne : ∀ a b : ℝ, 1 ≤ a → b ≤ α₄ → ∀ t ∈ Icc a b, t * (1 - t / s') ≠ 0 := by
    intro a b ha hb t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1mt : 0 < 1 - t / s' := by
      have : t / s' < 1 := (div_lt_one hs'_pos).mpr (by linarith [ht.2, hb, hα₄_lt_α₂])
      linarith
    exact mul_ne_zero ht_pos.ne' h1mt.ne'
  have hg1_cont : ContinuousOn
      (fun t : ℝ => Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))))
      (Icc α₇ α₅) := by
    refine ContinuousOn.log (continuousOn_const.div
      (((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).mul
        ((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)))
      fun t ht => mul_ne_zero (hκ₁_den t (ht.2.trans hα₅₈.le)).ne' (hκ₃_den t ht.2).ne')
      fun t ht => (div_pos (pow_pos hs'_pos 2)
        (mul_pos (hκ₁_den t (ht.2.trans hα₅₈.le)) (hκ₃_den t ht.2))).ne'
  have hg2_cont : ContinuousOn
      (fun t : ℝ => Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)))
      (Icc α₅ α₈) := by
    refine ContinuousOn.log ((continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_const).sub continuousOn_id)).div
      ((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
      fun t ht => (hκ₁_den t ht.2).ne') fun t ht => ?_
    have hnum : 0 < s' * (s' - 1 - t) :=
      mul_pos hs'_pos (by linarith [ht.2, hα₈_le_α₄, hα₄_lt_α₂])
    exact (div_pos hnum (hκ₁_den t ht.2)).ne'
  have hg3_cont : ContinuousOn
      (fun t : ℝ => Real.log ((s' - 1 - t) * (κ₂ * s' - s' - κ₂ * t) / s'))
      (Icc α₈ α₄) := by
    refine ContinuousOn.log ((((continuousOn_const.sub continuousOn_const).sub continuousOn_id).mul
      ((continuousOn_const.sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id))).div_const s') fun t ht => ?_
    have h1 : 0 < s' - 1 - t := by linarith [ht.2, hα₄_lt_α₂]
    exact (div_pos (mul_pos h1 (hκ₂_den t ht.2)) hs'_pos).ne'
  have hα₅_ge1 : 1 ≤ α₅ := hα₇1.trans hα₇_le_α₅
  have hα₈_ge1 : 1 ≤ α₈ := hα₅_ge1.trans hα₅₈.le
  have hα₄_le3 : α₄ ≤ 3 := hα₄_lt_α₂.le.trans hα₂_le3
  have hα₈_le3 : α₈ ≤ 3 := hα₈_le_α₄.trans hα₄_le3
  have hα₅_le3 : α₅ ≤ 3 := hα₅₈.le.trans hα₈_le3
  have hint1 : IntervalIntegrable
      (fun v => H v * (1 / (v * (1 - v / s')) *
        Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * v) * (κ₃ * s' - s' - κ₃ * v)))))
      volume α₇ α₅ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₇_le_α₅
      (hH_anti.mono (Icc_subset_Icc hα₇1 hα₅_le3))
      (hg1_cont.div (hd_cont α₇ α₅ hα₇1 (hα₅₈.le.trans hα₈_le_α₄))
        (hd_ne α₇ α₅ hα₇1 (hα₅₈.le.trans hα₈_le_α₄)))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint2 : IntervalIntegrable
      (fun v => H v * (1 / (v * (1 - v / s')) *
        Real.log (s' * (s' - 1 - v) / (κ₁ * s' - s' - κ₁ * v))))
      volume α₅ α₈ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₅₈.le
      (hH_anti.mono (Icc_subset_Icc hα₅_ge1 hα₈_le3))
      (hg2_cont.div (hd_cont α₅ α₈ hα₅_ge1 hα₈_le_α₄) (hd_ne α₅ α₈ hα₅_ge1 hα₈_le_α₄))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint3 : IntervalIntegrable
      (fun v => H v * (1 / (v * (1 - v / s')) *
        Real.log ((s' - 1 - v) * (κ₂ * s' - s' - κ₂ * v) / s')))
      volume α₈ α₄ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₈_le_α₄
      (hH_anti.mono (Icc_subset_Icc hα₈_ge1 hα₄_le3))
      (hg3_cont.div (hd_cont α₈ α₄ hα₈_ge1 le_rfl) (hd_ne α₈ α₄ hα₈_ge1 le_rfl))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint1' := hint1.congr (hpart1.symm.mono uIoc_subset_uIcc)
  have hint2' := hint2.congr (hpart2.symm.mono uIoc_subset_uIcc)
  have hint3' := hint3.congr (hpart3.symm.mono uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1'.trans hint2') hint3',
    ← intervalIntegral.integral_add_adjacent_intervals hint1' hint2',
    intervalIntegral.integral_congr hpart1, intervalIntegral.integral_congr hpart2,
    intervalIntegral.integral_congr hpart3]
  have hext1 : ∫ v in α₇..α₅, H v * (1 / (v * (1 - v / s')) *
        Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * v) * (κ₃ * s' - s' - κ₃ * v)))) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₇ α₅ t / (t * (1 - t / s')) *
        Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t)))) := by
    rw [← integral_indIccFn_mul hα₇1 hα₇_le_α₅ hα₅_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hext2 : ∫ v in α₅..α₈, H v * (1 / (v * (1 - v / s')) *
        Real.log (s' * (s' - 1 - v) / (κ₁ * s' - s' - κ₁ * v))) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₅ α₈ t / (t * (1 - t / s')) *
        Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t))) := by
    rw [← integral_indIccFn_mul hα₅_ge1 hα₅₈.le hα₈_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hext3 : ∫ v in α₈..α₄, H v * (1 / (v * (1 - v / s')) *
        Real.log ((s' - 1 - v) * (κ₂ * s' - s' - κ₂ * v) / s')) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₈ α₄ t / (t * (1 - t / s')) *
        Real.log ((s' - 1 - t) * (κ₂ * s' - s' - κ₂ * t) / s')) := by
    rw [← integral_indIccFn_mul hα₈_ge1 hα₈_le_α₄ hα₄_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hi1 := intervalIntegrable_H_ind_div_mul hα₇1 hα₇_le_α₅ hα₅_le3 hH_anti
    (hd_cont α₇ α₅ hα₇1 (hα₅₈.le.trans hα₈_le_α₄))
    (hd_ne α₇ α₅ hα₇1 (hα₅₈.le.trans hα₈_le_α₄)) hg1_cont
  have hi2 := intervalIntegrable_H_ind_div_mul hα₅_ge1 hα₅₈.le hα₈_le3 hH_anti
    (hd_cont α₅ α₈ hα₅_ge1 hα₈_le_α₄) (hd_ne α₅ α₈ hα₅_ge1 hα₈_le_α₄) hg2_cont
  have hi3 := intervalIntegrable_H_ind_div_mul hα₈_ge1 hα₈_le_α₄ hα₄_le3 hH_anti
    (hd_cont α₈ α₄ hα₈_ge1 le_rfl) (hd_ne α₈ α₄ hα₈_ge1 le_rfl) hg3_cont
  rw [hext1, hext2, hext3, ← intervalIntegral.integral_add hi1 hi2,
    ← intervalIntegral.integral_add (hi1.add hi2) hi3]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold L1Fn
  dsimp only [α₄, α₅, α₇, α₈]
  ring

/-- Wu (2004) eq. (6.8): second triangle double-integral identity for any antitone `H` on `[1, 3]`. -/
theorem fubini_eq_6_8 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₁ κ₂ : ℝ} (hs'5 : s' ≤ 5) (hκ₂2 : 2 ≤ κ₂) (hκ₂₁ : κ₂ < κ₁) (hκ₁s' : κ₁ ≤ s')
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hα₁₄ : κ₁ - 2 < s' - s' / κ₂ - 1) :
    ∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H ((1 - t - u) / t) / (u * (1 - t - u)) =
      ∫ t in (1 : ℝ)..3, H t * L2Fn s' κ₁ κ₂ t := by
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hinv_t : 1 / s' ≤ 1 / κ₁ := one_div_le_one_div_of_le hκ₁_pos hκ₁s'
  have hinv_12 : 1 / κ₁ < 1 / κ₂ := one_div_lt_one_div_of_lt hκ₂_pos hκ₂₁
  have hκ₁_div_κ₂_gt1 : 1 < κ₁ / κ₂ := (one_lt_div hκ₂_pos).mpr hκ₂₁
  have hs'_div_κ₂_gt1 : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr (hκ₂₁.trans_le hκ₁s')
  let α₁ := κ₁ - 2
  let α₂ := s' - 2
  let α₄ := s' - s' / κ₂ - 1
  let α₉ := κ₁ - κ₁ / κ₂ - 1
  have hα₉_lt_α₁ : α₉ < α₁ := by dsimp only [α₉, α₁]; linarith
  have hα₄_lt_α₂ : α₄ < α₂ := by dsimp only [α₄, α₂]; linarith
  have hα₂_le3 : α₂ ≤ 3 := by dsimp only [α₂]; linarith
  have hα₉_le_α₂ : α₉ ≤ α₂ := (hα₉_lt_α₁.trans (hα₁₄.trans hα₄_lt_α₂)).le
  have hsubst : EqOn
      (fun t => (1 / t) * ∫ u in t..(1 / κ₂), H ((1 - t - u) / t) / (u * (1 - t - u)))
      (fun t => ∫ v in ((1 - 1 / κ₂) / t - 1)..(1 / t - 2),
        (1 / (t * v * (1 - (v + 1) * t))) * H v) (uIcc (1 / s') (1 / κ₁)) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le hinv_t] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have hinv_t_ne : (1 / t) ≠ 0 := (one_div_pos.mpr ht_pos).ne'
    have hinner_rew : (fun u => H ((1 - t - u) / t) / (u * (1 - t - u))) =
        fun u => (1 / t) * (fun v => H v / (v * (1 - (v + 1) * t)))
          ((1 - t) / t - (1 / t) * u) := by
      ext u
      have harg : (1 - t) / t - (1 / t) * u = (1 - t - u) / t := by ring
      rw [harg]
      exact alg_subst_inv ht_pos.ne'
    rw [hinner_rew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_mul
        (fun v => H v / (v * (1 - (v + 1) * t))) hinv_t_ne ((1 - t) / t),
      smul_eq_mul, ← mul_assoc (1 / t) (1 / t)⁻¹, mul_inv_cancel₀ hinv_t_ne, one_mul,
      ← intervalIntegral.integral_const_mul]
    have hlim1 : (1 - t) / t - (1 / t) * (1 / κ₂) = (1 - 1 / κ₂) / t - 1 := by
      field_simp [ht_pos.ne', hκ₂_pos.ne']; ring
    have hlim2 : (1 - t) / t - (1 / t) * t = 1 / t - 2 := by
      field_simp [ht_pos.ne']; ring
    rw [hlim1, hlim2]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [one_div_mul_eq_div, div_div]
    have : v * (1 - (v + 1) * t) * t = t * v * (1 - (v + 1) * t) := by ring
    rw [this]; ring
  rw [intervalIntegral.integral_congr hsubst]
  let S : Set (ℝ × ℝ) := { z | (1 - 1 / κ₂) / z.1 - 1 ≤ z.2 ∧ z.2 ≤ 1 / z.1 - 2 }
  have hS : MeasurableSet S :=
    (measurableSet_le ((measurable_const.div measurable_fst).sub measurable_const)
        measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_const.div measurable_fst).sub measurable_const))
  let G : ℝ × ℝ → ℝ := fun z => 1 / (z.1 * z.2 * (1 - (z.2 + 1) * z.1))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (1 / s') (1 / κ₁))).prod (volume.restrict (Ioc α₉ α₂))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div ((measurable_fst.mul measurable_snd).mul
      (measurable_const.sub ((measurable_snd.add measurable_const).mul measurable_fst)))
  have hF_int : Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc (1 / s') (1 / κ₁))).prod (volume.restrict (Ioc α₉ α₂))) := by
    refine integrable_indicator_mul_antitone hα₉_le_α₂ hS hG_meas
      (hH_anti.mono (Icc_subset_Icc hα₉1 hα₂_le3)) (s' ^ 2) (by positivity) ?_
    intro z hz
    have hz1_lo : 1 / s' < z.1 := hz.2.1.1
    have hz1_pos : 0 < z.1 := lt_trans (by positivity) hz1_lo
    have hz2_lo : 1 < z.2 := lt_of_le_of_lt hα₉1 hz.2.2.1
    have hz_ub : z.2 ≤ 1 / z.1 - 2 := hz.1.2
    have hrem : 1 / s' < 1 - (z.2 + 1) * z.1 := by
      have h1 : (z.2 + 1) * z.1 ≤ (1 / z.1 - 1) * z.1 :=
        mul_le_mul_of_nonneg_right (by linarith) hz1_pos.le
      have h2 : (1 / z.1 - 1) * z.1 = 1 - z.1 := by field_simp [hz1_pos.ne']
      linarith
    have hden_ge : 1 / s' ^ 2 ≤ z.1 * z.2 * (1 - (z.2 + 1) * z.1) := by
      have h1 : 1 / s' ≤ z.1 * z.2 := by nlinarith [show (0 : ℝ) < 1 / s' by positivity]
      have h2 : (1 / s') * (1 / s') ≤ (z.1 * z.2) * (1 - (z.2 + 1) * z.1) :=
        mul_le_mul h1 hrem.le (by positivity) (by positivity)
      have h3 : (1 / s') * (1 / s') = 1 / s' ^ 2 := by ring
      linarith
    have hden_pos : 0 < z.1 * z.2 * (1 - (z.2 + 1) * z.1) :=
      lt_of_lt_of_le (by positivity) hden_ge
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hden_pos)]
    have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / s' ^ 2) hden_ge
    have heq : 1 / (1 / s' ^ 2) = s' ^ 2 := by field_simp [hs'_pos.ne']
    linarith
  have h1_bounds : ∀ t ∈ Ioc (1 / s') (1 / κ₁),
      α₉ ≤ (1 - 1 / κ₂) / t - 1 ∧ (1 - 1 / κ₂) / t - 1 ≤ 1 / t - 2 ∧ 1 / t - 2 ≤ α₂ := by
    intro t ht
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    have h1mt : 0 < 1 - 1 / κ₂ := by
      have : 1 / κ₂ < 1 := (div_lt_one hκ₂_pos).mpr (by linarith)
      linarith
    have hinv_ge : κ₁ ≤ 1 / t := by
      have := one_div_le_one_div_of_le ht_pos ht.2
      rwa [one_div_one_div] at this
    have hinv_le : 1 / t ≤ s' := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / s') ht.1.le
      rwa [one_div_one_div] at this
    have h1 : α₉ ≤ (1 - 1 / κ₂) / t - 1 := by
      have ha : (1 - 1 / κ₂) / t = (1 - 1 / κ₂) * (1 / t) := by ring
      have hb : κ₁ * (1 - 1 / κ₂) = κ₁ - κ₁ / κ₂ := by ring
      dsimp only [α₉]
      nlinarith
    have h2 : (1 - 1 / κ₂) / t - 1 ≤ 1 / t - 2 := by
      have ha : (1 / κ₂) / t ≥ 1 := by
        rw [ge_iff_le, one_le_div ht_pos]
        exact ht.2.trans hinv_12.le
      have hb : (1 - 1 / κ₂) / t = 1 / t - (1 / κ₂) / t := by ring
      linarith
    exact ⟨h1, h2, by dsimp only [α₂]; linarith⟩
  have h1_mem : ∀ t ∈ Ioc (1 / s') (1 / κ₁), ∀ v ∈ Ioo α₉ α₂,
      v ≠ (1 - 1 / κ₂) / t - 1 → v ≠ 1 / t - 2 →
      ((t, v) ∈ S ↔ (1 - 1 / κ₂) / t - 1 ≤ v ∧ v ≤ 1 / t - 2) :=
    fun _ _ _ _ _ _ => Iff.rfl
  let L₂ : ℝ → ℝ := fun v => max (1 / s') ((1 - 1 / κ₂) / (v + 1))
  let U₂ : ℝ → ℝ := fun v => min (1 / κ₁) (1 / (v + 2))
  have h1m_κ₂ : 0 < 1 - 1 / κ₂ := by
    have : 1 / κ₂ < 1 := (div_lt_one hκ₂_pos).mpr (by linarith)
    linarith
  have h2_bounds : ∀ v ∈ Ioc α₉ α₂, 1 / s' ≤ L₂ v ∧ L₂ v ≤ U₂ v ∧ U₂ v ≤ 1 / κ₁ := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le (by linarith) hv.1.le
    have hv1_pos : 0 < v + 1 := by linarith
    have hv2_pos : 0 < v + 2 := by linarith
    have h1 : 1 / s' ≤ 1 / (v + 2) :=
      one_div_le_one_div_of_le hv2_pos (by dsimp only [α₂] at hv; linarith [hv.2])
    have h2 : (1 - 1 / κ₂) / (v + 1) ≤ 1 / κ₁ := by
      rw [div_le_div_iff₀ hv1_pos hκ₁_pos]
      have ha : (1 - 1 / κ₂) * κ₁ = κ₁ - κ₁ / κ₂ := by ring
      dsimp only [α₉] at hv
      linarith [hv.1]
    have h3 : (1 - 1 / κ₂) / (v + 1) ≤ 1 / (v + 2) := by
      rw [div_le_div_iff₀ hv1_pos hv2_pos]
      have hκ₂_le : κ₂ ≤ v + 2 := by
        have ha : κ₂ * (1 - 1 / κ₂) ≤ κ₁ * (1 - 1 / κ₂) :=
          mul_le_mul_of_nonneg_right hκ₂₁.le h1m_κ₂.le
        have hb : κ₂ * (1 - 1 / κ₂) = κ₂ - 1 := by field_simp [hκ₂_pos.ne']
        have hc : κ₁ * (1 - 1 / κ₂) = κ₁ - κ₁ / κ₂ := by ring
        dsimp only [α₉] at hv
        linarith [hv.1]
      have h4 : 1 ≤ (1 / κ₂) * (v + 2) := by
        rw [one_div_mul_eq_div, one_le_div hκ₂_pos]; exact hκ₂_le
      linarith [show (1 - 1 / κ₂) * (v + 2) = v + 2 - (1 / κ₂) * (v + 2) by ring]
    exact ⟨le_max_left _ _, max_le (le_min hinv_t h1) (le_min h2 h3), min_le_left _ _⟩
  have h2_mem : ∀ v ∈ Ioc α₉ α₂, ∀ t ∈ Ioo (1 / s') (1 / κ₁),
      t ≠ L₂ v → t ≠ U₂ v → ((t, v) ∈ S ↔ L₂ v ≤ t ∧ t ≤ U₂ v) := by
    intro v hv t ht _ _
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    have hv1_pos : 0 < v + 1 := by linarith [hv.1]
    have hv2_pos : 0 < v + 2 := by linarith [hv.1]
    simp only [S, mem_ofPred_eq, L₂, U₂, max_le_iff, le_min_iff, ht.1.le, ht.2.le, true_and]
    have h1 : (1 - 1 / κ₂) / t - 1 ≤ v ↔ (1 - 1 / κ₂) / (v + 1) ≤ t := by
      rw [sub_le_iff_le_add, div_le_iff₀ ht_pos, div_le_iff₀ hv1_pos]
      constructor <;> intro h <;> linarith
    have h2 : v ≤ 1 / t - 2 ↔ t ≤ 1 / (v + 2) := by
      rw [le_sub_iff_add_le, le_div_iff₀ ht_pos, le_div_iff₀ hv2_pos]
      constructor <;> intro h <;> linarith
    exact and_congr h1 h2
  have hswap := fubini_interval_swap hinv_t hα₉_le_α₂ hF_int h1_bounds h1_mem h2_bounds h2_mem
  rw [hswap]
  have hrew_G : ∀ v : ℝ, (fun t => G (t, v) * H v) =
      fun t => (H v / v) * (1 / (t * (1 - (v + 1) * t))) := by
    intro v; ext t; exact alg_rew_G_inv t v (H v)
  have hpart1 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / v * Real.log ((v + 1) / ((κ₂ - 1) * (κ₁ - 1 - v)))))
      (uIcc α₉ α₁) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₉_lt_α₁.le] at hv
    have hv1_pos : 0 < v + 1 := by linarith [hv.1]
    have hL2 : L₂ v = (1 - 1 / κ₂) / (v + 1) := by
      refine max_eq_right ?_
      rw [div_le_div_iff₀ hs'_pos hv1_pos]
      have ha : s' * (1 - 1 / κ₂) = s' - s' / κ₂ := by ring
      dsimp only [α₁] at hv
      linarith [hv.2, hα₁₄]
    have hU2 : U₂ v = 1 / κ₁ := by
      refine min_eq_left ?_
      exact one_div_le_one_div_of_le (by linarith [hv.1]) (by dsimp only [α₁] at hv; linarith [hv.2])
    rw [hL2, hU2, hrew_G, intervalIntegral.integral_const_mul]
    have hLU : (1 - 1 / κ₂) / (v + 1) ≤ 1 / κ₁ := by
      rw [div_le_div_iff₀ hv1_pos hκ₁_pos]
      have ha : (1 - 1 / κ₂) * κ₁ = κ₁ - κ₁ / κ₂ := by ring
      dsimp only [α₉] at hv
      linarith [hv.1]
    have hBU : (v + 1) * (1 / κ₁) < 1 := by
      rw [mul_one_div, div_lt_one hκ₁_pos]
      dsimp only [α₁] at hv
      linarith [hv.2]
    rw [integral_inv_mul_sub_mul one_pos hv1_pos (div_pos h1m_κ₂ hv1_pos) hLU hBU]
    rw [alg_ratio_6_8_1 hκ₁_pos.ne' hκ₂_pos.ne' hv1_pos.ne' (by linarith)
      (by dsimp only [α₁] at hv; linarith [hv.2]) h1m_κ₂.ne' (by linarith), div_one, one_mul]
    ring
  have hpart2 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / v * Real.log ((v + 1) / (κ₂ - 1))))
      (uIcc α₁ α₄) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₁₄.le] at hv
    have hv1_pos : 0 < v + 1 := by linarith [hv.1, hα₉_lt_α₁]
    have hv2_pos : 0 < v + 2 := by linarith
    have hL2 : L₂ v = (1 - 1 / κ₂) / (v + 1) := by
      refine max_eq_right ?_
      rw [div_le_div_iff₀ hs'_pos hv1_pos]
      have ha : s' * (1 - 1 / κ₂) = s' - s' / κ₂ := by ring
      linarith [hv.2]
    have hU2 : U₂ v = 1 / (v + 2) := by
      refine min_eq_right ?_
      exact one_div_le_one_div_of_le hκ₁_pos (by linarith [hv.1])
    rw [hL2, hU2, hrew_G, intervalIntegral.integral_const_mul]
    have hLU : (1 - 1 / κ₂) / (v + 1) ≤ 1 / (v + 2) := by
      rw [div_le_div_iff₀ hv1_pos hv2_pos]
      have hκ₂_le : κ₂ ≤ v + 2 := by linarith [hv.1]
      have h1 : (1 / κ₂) * (v + 2) ≥ 1 := by
        rw [ge_iff_le, one_div_mul_eq_div, one_le_div hκ₂_pos]; exact hκ₂_le
      linarith [show (1 - 1 / κ₂) * (v + 2) = v + 2 - (1 / κ₂) * (v + 2) by ring]
    have hBU : (v + 1) * (1 / (v + 2)) < 1 := by
      rw [mul_one_div, div_lt_one hv2_pos]; linarith
    rw [integral_inv_mul_sub_mul one_pos hv1_pos (div_pos h1m_κ₂ hv1_pos) hLU hBU]
    rw [alg_ratio_6_8_2 hκ₂_pos.ne' hv1_pos.ne' hv2_pos.ne' (by linarith) h1m_κ₂.ne'
      (by linarith), div_one, one_mul]
    ring
  have hpart3 : EqOn (fun v => ∫ t in L₂ v..U₂ v, G (t, v) * H v)
      (fun v => H v * (1 / v * Real.log (s' - 1 - v)))
      (uIcc α₄ α₂) := by
    intro v hv
    dsimp only
    rw [uIcc_of_le hα₄_lt_α₂.le] at hv
    have hv1_pos : 0 < v + 1 := by linarith [hv.1, hα₉_lt_α₁, hα₁₄]
    have hv2_pos : 0 < v + 2 := by linarith
    have hL2 : L₂ v = 1 / s' := by
      refine max_eq_left ?_
      rw [div_le_div_iff₀ hv1_pos hs'_pos]
      have ha : (1 - 1 / κ₂) * s' = s' - s' / κ₂ := by ring
      dsimp only [α₄] at hv
      linarith [hv.1]
    have hU2 : U₂ v = 1 / (v + 2) := by
      refine min_eq_right ?_
      exact one_div_le_one_div_of_le hκ₁_pos (by linarith [hv.1, hα₁₄])
    rw [hL2, hU2, hrew_G, intervalIntegral.integral_const_mul]
    have hLU : 1 / s' ≤ 1 / (v + 2) :=
      one_div_le_one_div_of_le hv2_pos (by dsimp only [α₂] at hv; linarith [hv.2])
    have hBU : (v + 1) * (1 / (v + 2)) < 1 := by
      rw [mul_one_div, div_lt_one hv2_pos]; linarith
    rw [integral_inv_mul_sub_mul one_pos hv1_pos (by positivity) hLU hBU]
    rw [alg_ratio_6_8_3 hs'_pos.ne' hv2_pos.ne' (by linarith), div_one, one_mul]
    ring
  have hα₁_ge1 : 1 ≤ α₁ := hα₉1.trans hα₉_lt_α₁.le
  have hα₄_ge1 : 1 ≤ α₄ := hα₁_ge1.trans hα₁₄.le
  have hα₄_le3 : α₄ ≤ 3 := hα₄_lt_α₂.le.trans hα₂_le3
  have hα₁_le3 : α₁ ≤ 3 := hα₁₄.le.trans hα₄_le3
  have hg1_cont : ContinuousOn (fun t : ℝ => Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))))
      (Icc α₉ α₁) := by
    refine ContinuousOn.log ((continuousOn_id.add continuousOn_const).div
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_const).sub continuousOn_id))
      fun t ht => mul_ne_zero (by linarith : κ₂ - 1 ≠ 0)
        (by dsimp only [α₁] at ht; linarith [ht.2] : κ₁ - 1 - t ≠ 0))
      fun t ht => (div_pos (by linarith [ht.1])
        (mul_pos (by linarith) (by dsimp only [α₁] at ht; linarith [ht.2]))).ne'
  have hg2_cont : ContinuousOn (fun t : ℝ => Real.log ((t + 1) / (κ₂ - 1))) (Icc α₁ α₄) := by
    refine ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const (κ₂ - 1))
      fun t ht => (div_pos (by linarith [ht.1]) (by linarith)).ne'
  have hg3_cont : ContinuousOn (fun t : ℝ => Real.log (s' - 1 - t)) (Icc α₄ α₂) := by
    refine ContinuousOn.log ((continuousOn_const.sub continuousOn_const).sub continuousOn_id)
      fun t ht => (by dsimp only [α₂] at ht; linarith [ht.2] : s' - 1 - t ≠ 0)
  have hid_cont : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => t) (Icc a b) := fun _ _ => continuousOn_id
  have hint1 : IntervalIntegrable
      (fun v => H v * (1 / v * Real.log ((v + 1) / ((κ₂ - 1) * (κ₁ - 1 - v)))))
      volume α₉ α₁ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₉_lt_α₁.le
      (hH_anti.mono (Icc_subset_Icc hα₉1 hα₁_le3))
      (hg1_cont.div (hid_cont α₉ α₁) fun t ht => (by linarith [ht.1] : t ≠ 0))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint2 : IntervalIntegrable
      (fun v => H v * (1 / v * Real.log ((v + 1) / (κ₂ - 1)))) volume α₁ α₄ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₁₄.le
      (hH_anti.mono (Icc_subset_Icc hα₁_ge1 hα₄_le3))
      (hg2_cont.div (hid_cont α₁ α₄) fun t ht => (by linarith [ht.1] : t ≠ 0))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint3 : IntervalIntegrable
      (fun v => H v * (1 / v * Real.log (s' - 1 - v))) volume α₄ α₂ := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn hα₄_lt_α₂.le
      (hH_anti.mono (Icc_subset_Icc hα₄_ge1 hα₂_le3))
      (hg3_cont.div (hid_cont α₄ α₂) fun t ht => (by linarith [ht.1] : t ≠ 0))
    exact hbase.congr fun t _ => by simp only [Pi.div_apply]; ring
  have hint1' := hint1.congr (hpart1.symm.mono uIoc_subset_uIcc)
  have hint2' := hint2.congr (hpart2.symm.mono uIoc_subset_uIcc)
  have hint3' := hint3.congr (hpart3.symm.mono uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1'.trans hint2') hint3',
    ← intervalIntegral.integral_add_adjacent_intervals hint1' hint2',
    intervalIntegral.integral_congr hpart1, intervalIntegral.integral_congr hpart2,
    intervalIntegral.integral_congr hpart3]
  have hext1 : ∫ v in α₉..α₁, H v * (1 / v * Real.log ((v + 1) / ((κ₂ - 1) * (κ₁ - 1 - v)))) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₉ α₁ t / t *
        Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t)))) := by
    rw [← integral_indIccFn_mul hα₉1 hα₉_lt_α₁.le hα₁_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hext2 : ∫ v in α₁..α₄, H v * (1 / v * Real.log ((v + 1) / (κ₂ - 1))) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₁ α₄ t / t * Real.log ((t + 1) / (κ₂ - 1))) := by
    rw [← integral_indIccFn_mul hα₁_ge1 hα₁₄.le hα₄_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hext3 : ∫ v in α₄..α₂, H v * (1 / v * Real.log (s' - 1 - v)) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn α₄ α₂ t / t * Real.log (s' - 1 - t)) := by
    rw [← integral_indIccFn_mul hα₄_ge1 hα₄_lt_α₂.le hα₂_le3]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have hi1 := intervalIntegrable_H_ind_div_mul (d := fun t => t) hα₉1 hα₉_lt_α₁.le hα₁_le3 hH_anti
    (hid_cont α₉ α₁) (fun t ht => (by linarith [ht.1] : t ≠ 0)) hg1_cont
  have hi2 := intervalIntegrable_H_ind_div_mul (d := fun t => t) hα₁_ge1 hα₁₄.le hα₄_le3 hH_anti
    (hid_cont α₁ α₄) (fun t ht => (by linarith [ht.1] : t ≠ 0)) hg2_cont
  have hi3 := intervalIntegrable_H_ind_div_mul (d := fun t => t) hα₄_ge1 hα₄_lt_α₂.le hα₂_le3
    hH_anti (hid_cont α₄ α₂) (fun t ht => (by linarith [ht.1] : t ≠ 0)) hg3_cont
  rw [hext1, hext2, hext3, ← intervalIntegral.integral_add hi1 hi2,
    ← intervalIntegral.integral_add (hi1.add hi2) hi3]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold L2Fn
  dsimp only [α₁, α₂, α₄, α₉]
  ring

/-! ### Section 4B: Combined Proposition 3 and Proposition 4 Kernel Lower Bounds -/

private lemma alg_ratio_ab_spec {x s' : ℝ} (hx : x ≠ 0) (hs' : s' ≠ 0) (hx1 : x - 1 ≠ 0) :
    ((1 - 1 / s') - (1 - 1 / x) * (1 - 1 / s')) /
        ((1 - 1 / x) - (1 - 1 / x) * (1 - 1 / s')) =
      (s' - 1) / (x - 1) := by
  have hden : (1 - 1 / x) - (1 - 1 / x) * (1 - 1 / s') ≠ 0 := by
    have : (1 - 1 / x) - (1 - 1 / x) * (1 - 1 / s') = (x - 1) / (x * s') := by
      field_simp; ring
    rw [this]
    exact div_ne_zero hx1 (mul_ne_zero hx hs')
  rw [div_eq_div_iff hden hx1]
  field_simp
  ring

private lemma alg_ratio_t_spec {x s' t : ℝ} (hx : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hs't : s' - 1 - t ≠ 0) :
    (1 - (1 - 1 / x)) * (t + 1) / ((1 - 1 / x) * (s' - 1 - t)) =
      (t + 1) / ((x - 1) * (s' - 1 - t)) := by
  have h1mx : 1 - 1 / x ≠ 0 := by
    have : 1 - 1 / x = (x - 1) / x := by field_simp
    rw [this]; exact div_ne_zero hx1 hx
  rw [div_eq_div_iff (mul_ne_zero h1mx hs't) (mul_ne_zero hx1 hs't)]
  field_simp
  ring

/-- Specialized form of Wu (2004) eq. (6.3) with `a = 1 - 1 / x`, `b = 1 - 1 / s'`, `c = s'`,
returning both the single-integral bound and integrability of its integrand. -/
private lemma lemma_6_1_3_spec {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {x s' : ℝ} (hx2 : 2 ≤ x) (hxs' : x ≤ s') (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5)
    (hcond : 2 ≤ s' - s' / x) :
    (∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (x - 1)) +
          indIccFn (s' - s' / x - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((x - 1) * (s' - 1 - t))))) ≤
      (∫ t in (1 - 1 / x)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) ∧
    IntervalIntegrable (fun t => H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (x - 1)) +
          indIccFn (s' - s' / x - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((x - 1) * (s' - 1 - t))))) volume 1 3 := by
  have hx_pos : 0 < x := by linarith
  have hs'_pos : 0 < s' := by linarith
  have ha_pos : 0 < 1 - 1 / x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx2
    linarith
  have hab : 1 - 1 / x ≤ 1 - 1 / s' := by
    have : 1 / s' ≤ 1 / x := one_div_le_one_div_of_le hx_pos hxs'
    linarith
  have hb_lt1 : 1 - 1 / s' < 1 := by
    have : 0 < 1 / s' := one_div_pos.mpr hs'_pos
    linarith
  have hac_eq : (1 - 1 / x) * s' = s' - s' / x := by ring
  have hbc_eq : (1 - 1 / s') * s' = s' - 1 := by field_simp [hs'_pos.ne']
  have h63 := lemma_6_1_3_le hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H (c := s')
    ha_pos hab hb_lt1 (by linarith) (by linarith)
  have hrat1 : ((1 - 1 / s') - (1 - 1 / x) * (1 - 1 / s')) /
      ((1 - 1 / x) - (1 - 1 / x) * (1 - 1 / s')) = (s' - 1) / (x - 1) :=
    alg_ratio_ab_spec hx_pos.ne' hs'_pos.ne' (by linarith)
  have hH13 : AntitoneOn H (Icc 1 3) := hH_anti.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hid_cont : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => t) (Icc a b) := fun _ _ => continuousOn_id
  have hint_sig : IntervalIntegrable
      (fun t => H t * (sigma0Fn t / t * Real.log ((s' - 1) / (x - 1)))) volume 1 3 := by
    refine cs6_intervalIntegrable_antitone_mul_continuousOn (by norm_num) hH13 ?_
    exact (continuousOn_sigma0Fn.div (hid_cont 1 3) fun t ht => (by linarith [ht.1] : t ≠ 0)).mul
      continuousOn_const
  have hint_ind1 : IntervalIntegrable
      (fun t => H t * (indIccFn (s' - 2) 3 t / t * Real.log ((s' - 1) / (x - 1)))) volume 1 3 :=
    intervalIntegrable_H_ind_div_mul (d := fun t => t) (by linarith) (by linarith) le_rfl hH13
      (hid_cont (s' - 2) 3) (fun t ht => (by linarith [ht.1] : t ≠ 0)) continuousOn_const
  have hint_A : IntervalIntegrable
      (fun t => H t * ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (x - 1))))
      volume 1 3 := by
    exact (hint_sig.add hint_ind1).congr fun t _ => by ring
  have hs'x_le : s' - s' / x - 1 ≤ s' - 2 := by
    have : 1 ≤ s' / x := (one_le_div hx_pos).mpr hxs'
    linarith
  have hint_B : IntervalIntegrable
      (fun t => H t * (indIccFn (s' - s' / x - 1) (s' - 2) t / t *
        Real.log ((t + 1) / ((x - 1) * (s' - 1 - t))))) volume 1 3 := by
    refine intervalIntegrable_H_ind_div_mul (d := fun t => t) (by linarith) hs'x_le (by linarith)
      hH13 (hid_cont (s' - s' / x - 1) (s' - 2)) (fun t ht => (by linarith [ht.1] : t ≠ 0)) ?_
    refine ContinuousOn.log ((continuousOn_id.add continuousOn_const).div
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_const).sub continuousOn_id))
      fun t ht => mul_ne_zero (by linarith : x - 1 ≠ 0) (by linarith [ht.2] : s' - 1 - t ≠ 0))
      fun t ht => (div_pos (by linarith [ht.1])
        (mul_pos (by linarith) (by linarith [ht.2]))).ne'
  have hint_sum : IntervalIntegrable (fun t => H t *
      ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (x - 1)) +
        indIccFn (s' - s' / x - 1) (s' - 2) t / t *
          Real.log ((t + 1) / ((x - 1) * (s' - 1 - t))))) volume 1 3 :=
    (hint_A.add hint_B).congr fun t _ => by ring
  refine ⟨?_, hint_sum⟩
  have h1 : Real.log ((s' - 1) / (x - 1)) *
        (∫ t in (1 : ℝ)..3, H t * ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t)) =
      ∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (x - 1))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_; ring
  have h2 : ∫ t in (1 : ℝ)..3, H t * (indIccFn (s' - s' / x - 1) (s' - 2) t / t *
        Real.log ((1 - (1 - 1 / x)) * (t + 1) / ((1 - 1 / x) * (s' - 1 - t)))) =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn (s' - s' / x - 1) (s' - 2) t / t *
        Real.log ((t + 1) / ((x - 1) * (s' - 1 - t)))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : s' - s' / x - 1 ≤ t ∧ t ≤ s' - 2
    · rw [alg_ratio_t_spec hx_pos.ne' (by linarith) (by linarith [ht.2])]
    · simp only [indIccFn, ht, ↓reduceIte, zero_div, zero_mul, mul_zero]
  have hbc1 : (1 - 1 / s') * s' - 1 = s' - 2 := by linarith
  have hac1 : (1 - 1 / x) * s' - 1 = s' - s' / x - 1 := by linarith
  rw [hrat1, hbc1, hac1, h1, h2, ← intervalIntegral.integral_add hint_A hint_B] at h63
  have heq : (∫ t in (1 : ℝ)..3, H t *
      ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (x - 1)) +
        indIccFn (s' - s' / x - 1) (s' - 2) t / t *
          Real.log ((t + 1) / ((x - 1) * (s' - 1 - t))))) =
      ∫ t in (1 : ℝ)..3, (H t * ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t *
          Real.log ((s' - 1) / (x - 1))) +
        H t * (indIccFn (s' - s' / x - 1) (s' - 2) t / t *
          Real.log ((t + 1) / ((x - 1) * (s' - 1 - t))))) :=
    intervalIntegral.integral_congr fun t _ => by ring
  rw [heq]
  exact h63

/-- Integrability of the integrand of Wu (2004) eq. (6.2). -/
private lemma intervalIntegrable_6_2 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' : ℝ} (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5) :
    IntervalIntegrable (fun t => H t *
      (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
        indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) volume 1 3 := by
  have hid_cont : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => t) (Icc a b) := fun _ _ => continuousOn_id
  have h1 : IntervalIntegrable
      (fun t => H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)))) volume 1 3 := by
    refine cs6_intervalIntegrable_antitone_mul_continuousOn (by norm_num) hH_anti ?_
    exact (continuousOn_sigma0Fn.div (hid_cont 1 3) fun t ht => (by linarith [ht.1] : t ≠ 0)).mul
      continuousOn_const
  have h2 : IntervalIntegrable
      (fun t => H t * (indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) volume 1 3 := by
    refine intervalIntegrable_H_ind_div_mul (d := fun t => t) (by linarith) (by linarith) le_rfl
      hH_anti (hid_cont (s' - 2) 3) (fun t ht => (by linarith [ht.1] : t ≠ 0)) ?_
    exact ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const (s' - 1))
      fun t ht => (div_pos (by linarith [ht.1]) (by linarith)).ne'
  exact (h1.add h2).congr fun t _ => by ring

/-- Isolated log identity helper for Proposition 3. -/
private lemma log_comb_prop3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1 / 2) * Real.log (b / a) + Real.log (c / b) = (1 / 2) * Real.log (c ^ 2 / (a * b)) := by
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne',
    Real.log_div (pow_pos hc 2).ne' (mul_pos ha hb).ne', Real.log_pow,
    Real.log_mul ha.ne' hb.ne']
  push_cast
  ring

/-- Combined Proposition 3 kernel lower bound (Wu 2004 §6, Proof of Proposition 3). -/
theorem prop3_kernel_lower {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {s s' : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5)
    (hs_cond : 2 ≤ s' - s' / s) :
    ∫ t in (1 : ℝ)..3, H t * Xi1Fn s s' t ≤
      (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) + H s' := by
  have hH13 : AntitoneOn H (Icc 1 3) := hH_anti.mono (Icc_subset_Icc le_rfl (by norm_num))
  have h62 := lemma_6_1_2 hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H hs'3 hs'5
  have hi62 := intervalIntegrable_6_2 hH13 hs'3 hs'5
  obtain ⟨h63, hi63⟩ := lemma_6_1_3_spec hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
    hs2 (hs3.trans hs'3) hs'3 hs'5 hs_cond
  have hcomb : (1 / 2) * (∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (s - 1)) +
          indIccFn (s' - s' / s - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))))) +
      (∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
        indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) ≤
      (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) + H s' := by
    linarith
  have heq : ∫ t in (1 : ℝ)..3, H t * Xi1Fn s s' t =
      (1 / 2) * (∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (s - 1)) +
          indIccFn (s' - s' / s - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))))) +
      (∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
        indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi63.const_mul (1 / 2)) hi62]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht
    have hlog1 : (1 / 2) * Real.log ((s' - 1) / (s - 1)) + Real.log (4 / (s' - 1)) =
        (1 / 2) * Real.log (16 / ((s - 1) * (s' - 1))) := by
      have h := log_comb_prop3 (a := s - 1) (b := s' - 1) (c := 4)
        (by linarith) (by linarith) (by norm_num)
      norm_num at h
      exact h
    have hlog2 : (1 / 2) * Real.log ((s' - 1) / (s - 1)) + Real.log ((t + 1) / (s' - 1)) =
        (1 / 2) * Real.log ((t + 1) ^ 2 / ((s - 1) * (s' - 1))) :=
      log_comb_prop3 (by linarith) (by linarith) (by linarith [ht.1])
    unfold Xi1Fn
    dsimp only
    linear_combination
      -(H t * (sigma0Fn t / t)) * hlog1 -
      (H t * (indIccFn (s' - 2) 3 t / t)) * hlog2
  rw [heq]
  exact hcomb

/-- Isolated log identity for the `σ₀` and `[α₂, 3]` terms of Proposition 4. -/
private lemma log_comb_prop4_five {a b c d e x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hx : 0 < x) :
    4 * Real.log (x / b) + Real.log (x / c) +
        Real.log (b / a) + Real.log (b / d) + Real.log (b / e) =
      Real.log (x ^ 5 / (a * b * c * d * e)) := by
  rw [Real.log_div hx.ne' hb.ne', Real.log_div hx.ne' hc.ne',
    Real.log_div hb.ne' ha.ne', Real.log_div hb.ne' hd.ne', Real.log_div hb.ne' he.ne',
    Real.log_div (pow_pos hx 5).ne'
      (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hc) hd) he).ne',
    Real.log_pow,
    Real.log_mul (mul_pos (mul_pos (mul_pos ha hb) hc) hd).ne' he.ne',
    Real.log_mul (mul_pos (mul_pos ha hb) hc).ne' hd.ne',
    Real.log_mul (mul_pos ha hb).ne' hc.ne',
    Real.log_mul ha.ne' hb.ne']
  push_cast
  ring

/-- Isolated log identity for combining `1 / (κ₁ - 1)` and `1 / (κ₂ - 1)` on `[α₁, α₂]`. -/
private lemma log_comb_prop4_pair {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    Real.log (x / a) + Real.log (x / b) = Real.log (x ^ 2 / (a * b)) := by
  rw [Real.log_div hx.ne' ha.ne', Real.log_div hx.ne' hb.ne',
    Real.log_div (pow_pos hx 2).ne' (mul_pos ha hb).ne', Real.log_pow,
    Real.log_mul ha.ne' hb.ne']
  push_cast
  ring

/-- Isolated log cancellation on `[α₄, α₂]` between `f_63(κ₂)` and `L₂`. -/
private lemma log_cancel_prop4_L2 {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    Real.log (x / (a * b)) + Real.log b = Real.log (x / a) := by
  rw [Real.log_div hx.ne' (mul_pos ha hb).ne', Real.log_mul ha.ne' hb.ne',
    Real.log_div hx.ne' ha.ne']
  ring

/-- Isolated log cancellation on `[α₈, α₄]` between `(6.6)` and `L₁`. -/
private lemma log_cancel_prop4_L1 {s' a b : ℝ} (hs' : 0 < s') (ha : 0 < a) (hb : 0 < b) :
    Real.log (s' / b) + Real.log (a * b / s') = Real.log a := by
  rw [Real.log_div hs'.ne' hb.ne', Real.log_div (mul_pos ha hb).ne' hs'.ne',
    Real.log_mul ha.ne' hb.ne']
  ring

/-- Integrability of the `(6.6)` kernel multiplied by antitone `H` on `[1, 3]`. -/
private lemma intervalIntegrable_6_6 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₂ : ℝ} (hs'5 : s' ≤ 5) (hκ₂2 : 2 ≤ κ₂) (hκ₂s' : κ₂ < s')
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂) :
    IntervalIntegrable (fun t => H t *
      (indIccFn (s' - 2 * s' / κ₂) (s' - s' / κ₂ - 1) t / (t * (1 - t / s')) *
          Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
        indIccFn (s' - s' / κ₂ - 1) (s' - 2) t / (t * (1 - t / s')) *
          Real.log (s' - 1 - t))) volume 1 3 := by
  have hs'_pos : 0 < s' := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hs'_div_κ₂ : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr hκ₂s'
  have h2s' : 2 * s' / κ₂ = 2 * (s' / κ₂) := by ring
  have hd_cont : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => t * (1 - t / s')) (Icc a b) := fun _ _ =>
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const s'))
  have hd_ne : ∀ a b : ℝ, 1 ≤ a → b ≤ s' - 2 → ∀ t ∈ Icc a b, t * (1 - t / s') ≠ 0 := by
    intro a b ha hb t ht
    have : t / s' < 1 := (div_lt_one hs'_pos).mpr (by linarith [ht.2])
    exact mul_ne_zero (by linarith [ht.1]) (by linarith)
  have hi1 : IntervalIntegrable (fun t => H t *
      (indIccFn (s' - 2 * s' / κ₂) (s' - s' / κ₂ - 1) t / (t * (1 - t / s')) *
        Real.log (s' / (κ₂ * s' - s' - κ₂ * t)))) volume 1 3 := by
    refine intervalIntegrable_H_ind_div_mul hα₆1 (by linarith) (by linarith) hH_anti
      (hd_cont _ _) (hd_ne _ _ hα₆1 (by linarith)) ?_
    refine ContinuousOn.log (continuousOn_const.div
      ((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
      fun t ht => ?_) fun t ht => ?_
    · have h1 : κ₂ * (s' - s' / κ₂ - 1) = κ₂ * s' - s' - κ₂ := by field_simp [hκ₂_pos.ne']
      have h2 : κ₂ * t ≤ κ₂ * (s' - s' / κ₂ - 1) := mul_le_mul_of_nonneg_left ht.2 hκ₂_pos.le
      exact (by linarith : 0 < κ₂ * s' - s' - κ₂ * t).ne'
    · have h1 : κ₂ * (s' - s' / κ₂ - 1) = κ₂ * s' - s' - κ₂ := by field_simp [hκ₂_pos.ne']
      have h2 : κ₂ * t ≤ κ₂ * (s' - s' / κ₂ - 1) := mul_le_mul_of_nonneg_left ht.2 hκ₂_pos.le
      exact (div_pos hs'_pos (by linarith)).ne'
  have hi2 : IntervalIntegrable (fun t => H t *
      (indIccFn (s' - s' / κ₂ - 1) (s' - 2) t / (t * (1 - t / s')) *
        Real.log (s' - 1 - t))) volume 1 3 := by
    refine intervalIntegrable_H_ind_div_mul (by linarith) (by linarith) (by linarith) hH_anti
      (hd_cont _ _) (hd_ne _ _ (by linarith) le_rfl) ?_
    exact ContinuousOn.log ((continuousOn_const.sub continuousOn_const).sub continuousOn_id)
      fun t ht => (by linarith [ht.2] : s' - 1 - t ≠ 0)
  exact (hi1.add hi2).congr fun t _ => by ring

/-- Integrability of `H * L1Fn` on `[1, 3]`. -/
private lemma intervalIntegrable_L1 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₁ κ₂ κ₃ : ℝ} (hs'5 : s' ≤ 5)
    (hκ₃2 : 2 ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁) (hκ₁s' : κ₁ ≤ s')
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₅₈ : s' - s' / κ₃ - 1 < s' - s' / κ₁ - s' / κ₂) :
    IntervalIntegrable (fun t => H t * L1Fn s' κ₁ κ₂ κ₃ t) volume 1 3 := by
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hs'_div_κ₁ : 1 ≤ s' / κ₁ := (one_le_div hκ₁_pos).mpr hκ₁s'
  have hs'_div_κ₂ : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr (hκ₂₁.trans_le hκ₁s')
  have hd_cont : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => t * (1 - t / s')) (Icc a b) := fun _ _ =>
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const s'))
  have hd_ne : ∀ a b : ℝ, 1 ≤ a → b ≤ s' - 2 → ∀ t ∈ Icc a b, t * (1 - t / s') ≠ 0 := by
    intro a b ha hb t ht
    have : t / s' < 1 := (div_lt_one hs'_pos).mpr (by linarith [ht.2])
    exact mul_ne_zero (by linarith [ht.1]) (by linarith)
  have hκ₁_den : ∀ v ≤ s' - s' / κ₁ - s' / κ₂, 0 < κ₁ * s' - s' - κ₁ * v := by
    intro v hv
    have h1 : κ₁ * (s' - s' / κ₁ - s' / κ₂) = κ₁ * s' - s' - κ₁ * (s' / κ₂) := by
      field_simp [hκ₁_pos.ne']
    have h2 : 0 < κ₁ * (s' / κ₂) := mul_pos hκ₁_pos (div_pos hs'_pos hκ₂_pos)
    have h3 : κ₁ * v ≤ κ₁ * (s' - s' / κ₁ - s' / κ₂) := mul_le_mul_of_nonneg_left hv hκ₁_pos.le
    linarith
  have hκ₃_den : ∀ v ≤ s' - s' / κ₃ - 1, 0 < κ₃ * s' - s' - κ₃ * v := by
    intro v hv
    have h1 : κ₃ * (s' - s' / κ₃ - 1) = κ₃ * s' - s' - κ₃ := by field_simp [hκ₃_pos.ne']
    have h3 : κ₃ * v ≤ κ₃ * (s' - s' / κ₃ - 1) := mul_le_mul_of_nonneg_left hv hκ₃_pos.le
    linarith
  have hκ₂_den : ∀ v ≤ s' - s' / κ₂ - 1, 0 < κ₂ * s' - s' - κ₂ * v := by
    intro v hv
    have h1 : κ₂ * (s' - s' / κ₂ - 1) = κ₂ * s' - s' - κ₂ := by field_simp [hκ₂_pos.ne']
    have h3 : κ₂ * v ≤ κ₂ * (s' - s' / κ₂ - 1) := mul_le_mul_of_nonneg_left hv hκ₂_pos.le
    linarith
  have hi1 : IntervalIntegrable (fun t => H t *
      (indIccFn (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1) t / (t * (1 - t / s')) *
        Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))))) volume 1 3 := by
    refine intervalIntegrable_H_ind_div_mul hα₇1 (by linarith) (by linarith) hH_anti
      (hd_cont _ _) (hd_ne _ _ hα₇1 (by linarith)) ?_
    refine ContinuousOn.log (continuousOn_const.div
      (((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)).mul
        ((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id)))
      fun t ht => mul_ne_zero (hκ₁_den t (ht.2.trans hα₅₈.le)).ne' (hκ₃_den t ht.2).ne')
      fun t ht => (div_pos (pow_pos hs'_pos 2)
        (mul_pos (hκ₁_den t (ht.2.trans hα₅₈.le)) (hκ₃_den t ht.2))).ne'
  have hi2 := intervalIntegrable_H_ind_div_mul
    (a := s' - s' / κ₃ - 1) (b := s' - s' / κ₁ - s' / κ₂)
    (g := fun t => Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)))
    (by linarith) hα₅₈.le (by linarith) hH_anti
    (hd_cont _ _) (hd_ne _ _ (by linarith) (by linarith))
    (ContinuousOn.log ((continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_const).sub continuousOn_id)).div
      ((continuousOn_const.sub continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
      fun t ht => (hκ₁_den t ht.2).ne')
      fun t ht => (div_pos (mul_pos hs'_pos (by linarith [ht.2] : 0 < s' - 1 - t))
        (hκ₁_den t ht.2)).ne')
  have hi3 := intervalIntegrable_H_ind_div_mul
    (a := s' - s' / κ₁ - s' / κ₂) (b := s' - s' / κ₂ - 1)
    (g := fun t => Real.log ((s' - 1 - t) * (κ₂ * s' - s' - κ₂ * t) / s'))
    (by linarith) (by linarith) (by linarith) hH_anti
    (hd_cont _ _) (hd_ne _ _ (by linarith) (by linarith))
    (ContinuousOn.log ((((continuousOn_const.sub continuousOn_const).sub continuousOn_id).mul
      ((continuousOn_const.sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id))).div_const s')
      fun t ht => (div_pos (mul_pos (by linarith [ht.2] : 0 < s' - 1 - t) (hκ₂_den t ht.2))
        hs'_pos).ne')
  exact ((hi1.add hi2).add hi3).congr fun t _ => by unfold L1Fn; dsimp only; ring

/-- Integrability of `H * L2Fn` on `[1, 3]`. -/
private lemma intervalIntegrable_L2 {H : ℝ → ℝ} (hH_anti : AntitoneOn H (Icc 1 3))
    {s' κ₁ κ₂ : ℝ} (hs'5 : s' ≤ 5) (hκ₂2 : 2 ≤ κ₂) (hκ₂₁ : κ₂ < κ₁) (hκ₁s' : κ₁ ≤ s')
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hα₁₄ : κ₁ - 2 < s' - s' / κ₂ - 1) :
    IntervalIntegrable (fun t => H t * L2Fn s' κ₁ κ₂ t) volume 1 3 := by
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_div_κ₂ : 1 < κ₁ / κ₂ := (one_lt_div hκ₂_pos).mpr hκ₂₁
  have hs'_div_κ₂ : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr (hκ₂₁.trans_le hκ₁s')
  have hid_cont : ∀ a b : ℝ, ContinuousOn (fun t : ℝ => t) (Icc a b) := fun _ _ => continuousOn_id
  have hi1 := intervalIntegrable_H_ind_div_mul
    (a := κ₁ - κ₁ / κ₂ - 1) (b := κ₁ - 2) (d := fun t => t)
    (g := fun t => Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))))
    hα₉1 (by linarith) (by linarith) hH_anti (hid_cont _ _)
    (fun t ht => (by linarith [ht.1] : t ≠ 0))
    (ContinuousOn.log ((continuousOn_id.add continuousOn_const).div
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_const).sub continuousOn_id))
      fun t ht => mul_ne_zero (by linarith : κ₂ - 1 ≠ 0) (by linarith [ht.2] : κ₁ - 1 - t ≠ 0))
      fun t ht => (div_pos (by linarith [ht.1] : 0 < t + 1)
        (mul_pos (by linarith : 0 < κ₂ - 1) (by linarith [ht.2] : 0 < κ₁ - 1 - t))).ne')
  have hi2 := intervalIntegrable_H_ind_div_mul
    (a := κ₁ - 2) (b := s' - s' / κ₂ - 1) (d := fun t => t)
    (g := fun t => Real.log ((t + 1) / (κ₂ - 1)))
    (by linarith) hα₁₄.le (by linarith) hH_anti (hid_cont _ _)
    (fun t ht => (by linarith [ht.1] : t ≠ 0))
    (ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const (κ₂ - 1))
      fun t ht => (div_pos (by linarith [ht.1] : 0 < t + 1) (by linarith : 0 < κ₂ - 1)).ne')
  have hi3 := intervalIntegrable_H_ind_div_mul
    (a := s' - s' / κ₂ - 1) (b := s' - 2) (d := fun t => t)
    (g := fun t => Real.log (s' - 1 - t))
    (by linarith) (by linarith) (by linarith) hH_anti (hid_cont _ _)
    (fun t ht => (by linarith [ht.1] : t ≠ 0))
    (ContinuousOn.log ((continuousOn_const.sub continuousOn_const).sub continuousOn_id)
      fun t ht => (by linarith [ht.2] : s' - 1 - t ≠ 0))
  exact ((hi1.add hi2).add hi3).congr fun t _ => by unfold L2Fn; dsimp only; ring

/-- Combined Proposition 4 kernel lower bound (Wu 2004 §6, Proof of Proposition 4). -/
theorem prop4_kernel_lower {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {s s' κ₁ κ₂ κ₃ : ℝ}
    (hs2 : 2 ≤ s) (hs3 : s ≤ 3) (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5)
    (hsκ₃ : s ≤ κ₃) (hκ₃₂ : κ₃ < κ₂) (hκ₂₁ : κ₂ < κ₁) (hκ₁s' : κ₁ ≤ s')
    (hs_cond : 2 ≤ s' - s' / s)
    (hα₁1 : 1 ≤ κ₁ - 2)
    (hα₆1 : 1 ≤ s' - 2 * s' / κ₂)
    (hα₇1 : 1 ≤ s' - s' / κ₁ - s' / κ₃)
    (hα₉1 : 1 ≤ κ₁ - κ₁ / κ₂ - 1)
    (hα₁₄ : κ₁ - 2 < s' - s' / κ₂ - 1)
    (hα₅₈ : s' - s' / κ₃ - 1 < s' - s' / κ₁ - s' / κ₂) :
    ∫ t in (1 : ℝ)..3, H t * Xi2Fn s s' κ₁ κ₂ κ₃ t ≤
      (4 / 5) * H s' + (1 / 5) * H κ₁ +
      (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₂), (1 / t) *
        ∫ u in t..(1 / κ₂), H (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in (1 / κ₂)..(1 / κ₃), H (s' - s' * t - s' * u) / (u * (1 - t - u))) +
      (1 / 5) * (∫ t in (1 / s')..(1 / κ₁), (1 / t) *
        ∫ u in t..(1 / κ₂), H ((1 - t - u) / t) / (u * (1 - t - u))) := by
  have hs_pos : 0 < s := by linarith
  have hκ₃_pos : 0 < κ₃ := by linarith
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hs'_pos : 0 < s' := by linarith
  have hH13 : AntitoneOn H (Icc 1 3) := hH_anti.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hcond_κ₃ : 2 ≤ s' - s' / κ₃ := by
    have : s' / κ₃ ≤ s' / s := div_le_div_of_nonneg_left hs'_pos.le hs_pos hsκ₃
    linarith
  have hcond_κ₂ : 2 ≤ s' - s' / κ₂ := by
    have : s' / κ₂ ≤ s' / κ₃ := div_le_div_of_nonneg_left hs'_pos.le hκ₃_pos hκ₃₂.le
    linarith
  have h62_s' := lemma_6_1_2 hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H hs'3 hs'5
  have hi62_s' := intervalIntegrable_6_2 hH13 hs'3 hs'5
  have h62_κ₁ := lemma_6_1_2 hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
    (by linarith : 3 ≤ κ₁) (hκ₁s'.trans hs'5)
  have hi62_κ₁ := intervalIntegrable_6_2 hH13 (by linarith : 3 ≤ κ₁) (hκ₁s'.trans hs'5)
  obtain ⟨h63_s, hi63_s⟩ := lemma_6_1_3_spec hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
    hs2 (hs3.trans hs'3) hs'3 hs'5 hs_cond
  obtain ⟨h63_κ₂, hi63_κ₂⟩ := lemma_6_1_3_spec hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
    (by linarith : 2 ≤ κ₂) (hκ₂₁.le.trans hκ₁s') hs'3 hs'5 hcond_κ₂
  obtain ⟨h63_κ₃, hi63_κ₃⟩ := lemma_6_1_3_spec hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
    (by linarith : 2 ≤ κ₃) ((hκ₃₂.trans hκ₂₁).le.trans hκ₁s') hs'3 hs'5 hcond_κ₃
  have h66 := fubini_eq_6_6 hH13 hs'3 hs'5 (by linarith : 2 ≤ κ₂) (hκ₂₁.trans_le hκ₁s') hα₆1
  have hi66 := intervalIntegrable_6_6 hH13 hs'5 (by linarith : 2 ≤ κ₂) (hκ₂₁.trans_le hκ₁s') hα₆1
  have h67 := fubini_eq_6_7 hH13 hs'5 (by linarith : 2 ≤ κ₃) hκ₃₂ hκ₂₁ hκ₁s' hα₇1 hα₅₈
  have hi67 := intervalIntegrable_L1 hH13 hs'5 (by linarith : 2 ≤ κ₃) hκ₃₂ hκ₂₁ hκ₁s' hα₇1 hα₅₈
  have h68 := fubini_eq_6_8 hH13 hs'5 (by linarith : 2 ≤ κ₂) hκ₂₁ hκ₁s' hα₉1 hα₁₄
  have hi68 := intervalIntegrable_L2 hH13 hs'5 (by linarith : 2 ≤ κ₂) hκ₂₁ hκ₁s' hα₉1 hα₁₄
  rw [h66, h67, h68]
  have hsum_ineq :
      (4 / 5) * (∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
        indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t * Real.log (4 / (κ₁ - 1)) +
        indIccFn (κ₁ - 2) 3 t / t * Real.log ((t + 1) / (κ₁ - 1)))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (s - 1)) +
          indIccFn (s' - s' / s - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (κ₂ - 1)) +
          indIccFn (s' - s' / κ₂ - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((κ₂ - 1) * (s' - 1 - t))))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t *
        ((sigma0Fn t + indIccFn (s' - 2) 3 t) / t * Real.log ((s' - 1) / (κ₃ - 1)) +
          indIccFn (s' - s' / κ₃ - 1) (s' - 2) t / t *
            Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t *
        (indIccFn (s' - 2 * s' / κ₂) (s' - s' / κ₂ - 1) t / (t * (1 - t / s')) *
            Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
          indIccFn (s' - s' / κ₂ - 1) (s' - 2) t / (t * (1 - t / s')) *
            Real.log (s' - 1 - t))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t * L1Fn s' κ₁ κ₂ κ₃ t) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t * L2Fn s' κ₁ κ₂ t) ≤
      (4 / 5) * H s' + (1 / 5) * H κ₁ +
      (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₂)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / s'), h (s' * t) / (t * (1 - t))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t *
        (indIccFn (s' - 2 * s' / κ₂) (s' - s' / κ₂ - 1) t / (t * (1 - t / s')) *
            Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
          indIccFn (s' - s' / κ₂ - 1) (s' - 2) t / (t * (1 - t / s')) *
            Real.log (s' - 1 - t))) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t * L1Fn s' κ₁ κ₂ κ₃ t) +
      (1 / 5) * (∫ t in (1 : ℝ)..3, H t * L2Fn s' κ₁ κ₂ t) := by
    linarith
  refine le_trans ?_ hsum_ineq
  have hc1 := hi62_s'.const_mul (4 / 5)
  have hc2 := hi62_κ₁.const_mul (1 / 5)
  have hc3 := hi63_s.const_mul (1 / 5)
  have hc4 := hi63_κ₂.const_mul (1 / 5)
  have hc5 := hi63_κ₃.const_mul (1 / 5)
  have hc6 := hi66.const_mul (1 / 5)
  have hc7 := hi67.const_mul (1 / 5)
  have hc8 := hi68.const_mul (1 / 5)
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add hc1 hc2,
    ← intervalIntegral.integral_add (hc1.add hc2) hc3,
    ← intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4,
    ← intervalIntegral.integral_add (((hc1.add hc2).add hc3).add hc4) hc5,
    ← intervalIntegral.integral_add ((((hc1.add hc2).add hc3).add hc4).add hc5) hc6,
    ← intervalIntegral.integral_add (((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6) hc7,
    ← intervalIntegral.integral_add ((((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6).add hc7)
      hc8]
  refine le_of_eq (intervalIntegral.integral_congr_ae ?_)
  have hs'_div_κ₁ : 1 ≤ s' / κ₁ := (one_le_div hκ₁_pos).mpr hκ₁s'
  have hs'_div_κ₂ : 1 < s' / κ₂ := (one_lt_div hκ₂_pos).mpr (hκ₂₁.trans_le hκ₁s')
  have h2s' : 2 * s' / κ₂ = 2 * (s' / κ₂) := by ring
  have hα₆_le_α₈ : s' - 2 * s' / κ₂ ≤ s' - s' / κ₁ - s' / κ₂ := by
    have : s' / κ₁ ≤ s' / κ₂ := div_le_div_of_nonneg_left hs'_pos.le hκ₂_pos hκ₂₁.le
    linarith
  have hα₈_le_α₄ : s' - s' / κ₁ - s' / κ₂ ≤ s' - s' / κ₂ - 1 := by linarith
  have hα₄_le_α₂ : s' - s' / κ₂ - 1 ≤ s' - 2 := by linarith
  have hsp1 := indIccFn_split_ae (a := κ₁ - 2) (m := s' - 2) (b := 3) (by linarith) (by linarith)
  have hsp2 := indIccFn_split_ae (a := s' - 2 * s' / κ₂) (m := s' - s' / κ₁ - s' / κ₂)
    (b := s' - s' / κ₂ - 1) hα₆_le_α₈ hα₈_le_α₄
  have hsp3 := indIccFn_split_ae (a := s' - s' / κ₁ - s' / κ₂) (m := s' - s' / κ₂ - 1)
    (b := s' - 2) hα₈_le_α₄ hα₄_le_α₂
  have hsp4 := indIccFn_split_ae (a := κ₁ - 2) (m := s' - s' / κ₂ - 1) (b := s' - 2)
    hα₁₄.le hα₄_le_α₂
  filter_upwards [hsp1, hsp2, hsp3, hsp4] with t ht1 ht2 ht3 ht4 ht_mem
  rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht_mem
  have hlog_sig : 4 * Real.log (4 / (s' - 1)) + Real.log (4 / (κ₁ - 1)) +
        Real.log ((s' - 1) / (s - 1)) + Real.log ((s' - 1) / (κ₂ - 1)) +
        Real.log ((s' - 1) / (κ₃ - 1)) =
      Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) := by
    have h := log_comb_prop4_five (a := s - 1) (b := s' - 1) (c := κ₁ - 1) (d := κ₂ - 1)
      (e := κ₃ - 1) (x := 4) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by norm_num)
    norm_num at h
    exact h
  have hlog_a23 : 4 * Real.log ((t + 1) / (s' - 1)) + Real.log ((t + 1) / (κ₁ - 1)) +
        Real.log ((s' - 1) / (s - 1)) + Real.log ((s' - 1) / (κ₂ - 1)) +
        Real.log ((s' - 1) / (κ₃ - 1)) =
      Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) :=
    log_comb_prop4_five (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith [ht_mem.1])
  have hlog_pair : Real.log ((t + 1) / (κ₁ - 1)) + Real.log ((t + 1) / (κ₂ - 1)) =
      Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) :=
    log_comb_prop4_pair (by linarith) (by linarith) (by linarith [ht_mem.1])
  have hcancel_L2 : indIccFn (s' - s' / κ₂ - 1) (s' - 2) t *
        (Real.log ((t + 1) / ((κ₂ - 1) * (s' - 1 - t))) + Real.log (s' - 1 - t)) =
      indIccFn (s' - s' / κ₂ - 1) (s' - 2) t * Real.log ((t + 1) / (κ₂ - 1)) := by
    by_cases hmem : s' - s' / κ₂ - 1 ≤ t ∧ t ≤ s' - 2
    · rw [log_cancel_prop4_L2 (by linarith [ht_mem.1]) (by linarith) (by linarith [hmem.2])]
    · simp only [indIccFn, hmem, ↓reduceIte, zero_mul]
  have hcancel_L1 : indIccFn (s' - s' / κ₁ - s' / κ₂) (s' - s' / κ₂ - 1) t *
        (Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
          Real.log ((s' - 1 - t) * (κ₂ * s' - s' - κ₂ * t) / s')) =
      indIccFn (s' - s' / κ₁ - s' / κ₂) (s' - s' / κ₂ - 1) t * Real.log (s' - 1 - t) := by
    by_cases hmem : s' - s' / κ₁ - s' / κ₂ ≤ t ∧ t ≤ s' - s' / κ₂ - 1
    · have hκ₂_pos_den : 0 < κ₂ * s' - s' - κ₂ * t := by
        have h1 : κ₂ * (s' - s' / κ₂ - 1) = κ₂ * s' - s' - κ₂ := by field_simp [hκ₂_pos.ne']
        have h2 : κ₂ * t ≤ κ₂ * (s' - s' / κ₂ - 1) := mul_le_mul_of_nonneg_left hmem.2 hκ₂_pos.le
        linarith
      rw [log_cancel_prop4_L1 hs'_pos (by linarith [hmem.2, hα₄_le_α₂]) hκ₂_pos_den]
    · simp only [indIccFn, hmem, ↓reduceIte, zero_mul]
  unfold Xi2Fn L1Fn L2Fn
  dsimp only
  have h5d : ∀ x : ℝ, x / (5 * t * (1 - t / s')) = (1 / 5) * (x / (t * (1 - t / s'))) := fun x => by
    rw [mul_assoc, ← div_div]; ring
  have h5t : ∀ x : ℝ, x / (5 * t) = (1 / 5) * (x / t) := fun x => by
    rw [← div_div]; ring
  simp_rw [h5d, h5t]
  rw [ht1, ht2, ht3, ht4]
  linear_combination
    -(H t * (1 / 5) * (sigma0Fn t / t)) * hlog_sig -
    (H t * (1 / 5) * (indIccFn (s' - 2) 3 t / t)) * hlog_a23 -
    (H t * (1 / 5) * ((indIccFn (κ₁ - 2) (s' - s' / κ₂ - 1) t +
      indIccFn (s' - s' / κ₂ - 1) (s' - 2) t) / t)) * hlog_pair -
    (H t * (1 / 5) / t) * hcancel_L2 -
    (H t * (1 / 5) / (t * (1 - t / s'))) * hcancel_L1

end Chen1978

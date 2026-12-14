import Mathlib

open scoped Classical
open MeasureTheory Set Filter

namespace Chen1978

/-!
# Pure-Calculus Integral Identities and Inequalities from Wu (2004) §§5–6

This file contains all pure-calculus identities and inequalities needed for the
Wu (2004) double-sieve functional inequalities (Propositions 3 and 4) and the
elementary 1D/2D integral identities in Lemmas 5.2 and 6.1.
-/

/-! ### Core Definitions (Wu 2004 §§3, 6) -/

/-- Auxiliary logarithmic integral `σ(a, b, c) = ∫_a^b log(c / (t - 1)) / t dt`. -/
noncomputable def sigmaFn (a b c : ℝ) : ℝ :=
  ∫ t in a..b, Real.log (c / (t - 1)) / t

/-- Normalized auxiliary kernel `σ₀(t) = σ(3, t + 2, t + 1) / (1 - σ(3, 5, 4))`. -/
noncomputable def sigma0Fn (t : ℝ) : ℝ :=
  sigmaFn 3 (t + 2) (t + 1) / (1 - sigmaFn 3 5 4)

/-- Closed-interval characteristic function `1_{[a, b]}(t)`. -/
noncomputable def indIccFn (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then 1 else 0

/-- Proposition 3 integral kernel `Ξ₁(t; s, s')` (Wu 2004 eq. (3.21)). -/
noncomputable def Xi1Fn (s s' t : ℝ) : ℝ :=
  let α₂ := s' - 2
  let α₃ := s' - s' / s - 1
  sigma0Fn t / (2 * t) * Real.log (16 / ((s - 1) * (s' - 1))) +
  indIccFn α₂ 3 t / (2 * t) * Real.log ((t + 1) ^ 2 / ((s - 1) * (s' - 1))) +
  indIccFn α₃ α₂ t / (2 * t) * Real.log ((t + 1) / ((s - 1) * (s' - 1 - t)))

/-- Proposition 4 integral kernel `Ξ₂(t; s, s', κ₁, κ₂, κ₃)` (Wu 2004 eq. (3.22)). -/
noncomputable def Xi2Fn (s s' κ₁ κ₂ κ₃ t : ℝ) : ℝ :=
  let α₁ := κ₁ - 2
  let α₂ := s' - 2
  let α₃ := s' - s' / s - 1
  let α₅ := s' - s' / κ₃ - 1
  let α₆ := s' - 2 * s' / κ₂
  let α₇ := s' - s' / κ₁ - s' / κ₃
  let α₈ := s' - s' / κ₁ - s' / κ₂
  let α₉ := κ₁ - κ₁ / κ₂ - 1
  sigma0Fn t / (5 * t) *
    Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) +
  indIccFn α₂ 3 t / (5 * t) *
    Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) +
  indIccFn α₉ α₁ t / (5 * t) * Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) +
  indIccFn α₅ α₂ t / (5 * t) * Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))) +
  indIccFn α₃ α₂ t / (5 * t) * Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) +
  indIccFn α₁ α₂ t / (5 * t) * Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) +
  indIccFn α₇ α₅ t / (5 * t * (1 - t / s')) *
    Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) +
  indIccFn α₅ α₈ t / (5 * t * (1 - t / s')) *
    Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) +
  indIccFn α₆ α₈ t / (5 * t * (1 - t / s')) *
    Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
  indIccFn α₈ α₂ t / (5 * t * (1 - t / s')) * Real.log (s' - 1 - t)

/-- Kernel `L₁(t)` in Wu (2004) eq. (6.7). -/
noncomputable def L1Fn (s' κ₁ κ₂ κ₃ t : ℝ) : ℝ :=
  let α₄ := s' - s' / κ₂ - 1
  let α₅ := s' - s' / κ₃ - 1
  let α₇ := s' - s' / κ₁ - s' / κ₃
  let α₈ := s' - s' / κ₁ - s' / κ₂
  indIccFn α₇ α₅ t / (t * (1 - t / s')) *
    Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) +
  indIccFn α₅ α₈ t / (t * (1 - t / s')) *
    Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) +
  indIccFn α₈ α₄ t / (t * (1 - t / s')) *
    Real.log ((s' - 1 - t) * (κ₂ * s' - s' - κ₂ * t) / s')

/-- Kernel `L₂(t)` in Wu (2004) eq. (6.8). -/
noncomputable def L2Fn (s' κ₁ κ₂ t : ℝ) : ℝ :=
  let α₁ := κ₁ - 2
  let α₂ := s' - 2
  let α₄ := s' - s' / κ₂ - 1
  let α₉ := κ₁ - κ₁ / κ₂ - 1
  indIccFn α₉ α₁ t / t * Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) +
  indIccFn α₁ α₄ t / t * Real.log ((t + 1) / (κ₂ - 1)) +
  indIccFn α₄ α₂ t / t * Real.log (s' - 1 - t)

/-! ### Section 0: Reusable Calculus, Indicator, and Fubini Helpers -/

/-- Partial-fraction integral `∫_{t₁}^{t₂} 1 / (t * (A - B * t)) dt`. -/
lemma integral_inv_mul_sub_mul {A B t₁ t₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (hAt₂ : B * t₂ < A) :
    ∫ t in t₁..t₂, 1 / (t * (A - B * t)) =
      (1 / A) * Real.log (t₂ * (A - B * t₁) / (t₁ * (A - B * t₂))) := by
  have hAt₁ : 0 < A - B * t₁ := by nlinarith
  have hAt₂' : 0 < A - B * t₂ := by linarith
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht
  let F : ℝ → ℝ := fun t => (1 / A) * (Real.log t - Real.log (A - B * t))
  have hderiv : ∀ t ∈ uIcc t₁ t₂, HasDerivAt F (1 / (t * (A - B * t))) t := by
    intro t htmem
    rw [uIcc_of_le ht] at htmem
    have ht_pos : 0 < t := lt_of_lt_of_le ht₁ htmem.1
    have hAt_pos : 0 < A - B * t := by nlinarith [htmem.2]
    have h1 : HasDerivAt (fun x : ℝ => Real.log x) t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have h2 : HasDerivAt (fun x : ℝ => A - B * x) (0 - B * 1) t :=
      (hasDerivAt_const t A).sub ((hasDerivAt_id' t).const_mul B)
    have h3 : HasDerivAt (fun x : ℝ => Real.log (A - B * x)) ((0 - B * 1) / (A - B * t)) t :=
      h2.log hAt_pos.ne'
    have h4 : HasDerivAt F ((1 / A) * (t⁻¹ - (0 - B * 1) / (A - B * t))) t :=
      (h1.sub h3).const_mul (1 / A)
    refine h4.congr_deriv ?_
    have hAne : A ≠ 0 := hA.ne'
    have htne : t ≠ 0 := ht_pos.ne'
    have hAtne : A - B * t ≠ 0 := hAt_pos.ne'
    grind
  have hcont : ContinuousOn (fun t => 1 / (t * (A - B * t))) (uIcc t₁ t₂) := by
    rw [uIcc_of_le ht]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
    · intro t htmem
      have ht_pos : 0 < t := lt_of_lt_of_le ht₁ htmem.1
      have hAt_pos : 0 < A - B * t := by nlinarith [htmem.2]
      exact mul_ne_zero ht_pos.ne' hAt_pos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp only [F]
  have hlog : (Real.log t₂ - Real.log (A - B * t₂)) - (Real.log t₁ - Real.log (A - B * t₁)) =
      Real.log (t₂ * (A - B * t₁) / (t₁ * (A - B * t₂))) := by
    rw [Real.log_div (mul_pos ht₂ hAt₁).ne' (mul_pos ht₁ hAt₂').ne',
      Real.log_mul ht₂.ne' hAt₁.ne', Real.log_mul ht₁.ne' hAt₂'.ne']
    ring
  rw [← mul_sub, hlog]

/-- Integral of `1 / t` on `[a, b]` for `0 < a ≤ b`. -/
lemma integral_one_div_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / t = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  simp_rw [one_div]
  rw [integral_inv_of_pos ha hb]

/-- `indIccFn a b` equals the indicator of `Icc a b` of the constant `1`. -/
lemma indIccFn_eq_indicator (a b : ℝ) :
    indIccFn a b = (Icc a b).indicator (fun _ => (1 : ℝ)) := by
  ext t
  simp [indIccFn, Set.indicator, mem_Icc]

/-- Multiplying by `indIccFn c d` restricts an interval integral from `[a, b]` to `[c, d]`. -/
lemma integral_indIccFn_mul {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (f : ℝ → ℝ) :
    ∫ t in a..b, indIccFn c d t * f t = ∫ t in c..d, f t := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have heq : (fun t => indIccFn c d t * f t) = (Icc c d).indicator f := by
    ext t
    simp [indIccFn, Set.indicator, mem_Icc]
  rw [heq, setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Icc_subset_Icc hac hdb), ← setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Multiplying an interval-integrable function on `[c, d]` by `indIccFn c d` is integrable
on any larger `[a, b]`. -/
lemma intervalIntegrable_indIccFn_mul {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume c d) :
    IntervalIntegrable (fun t => indIccFn c d t * f t) volume a b := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have heq : (fun t => indIccFn c d t * f t) = (Icc c d).indicator f := by
    ext t
    simp [indIccFn, Set.indicator, mem_Icc]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    integrable_indicator_iff measurableSet_Icc, IntegrableOn,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Icc_subset_Icc hac hdb),
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hf

/-- `indIccFn a b` splits a.e. at any interior point `m ∈ [a, b]`. -/
lemma indIccFn_split_ae {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    ∀ᵐ t ∂(volume : Measure ℝ), indIccFn a b t = indIccFn a m t + indIccFn m b t := by
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ m := by
    rw [ae_iff]
    simp [measure_singleton]
  filter_upwards [hne] with t ht
  unfold indIccFn
  by_cases h1 : a ≤ t ∧ t ≤ m
  · have hmt : ¬ m ≤ t := fun h => ht (le_antisymm h1.2 h)
    have h3 : a ≤ t ∧ t ≤ b := ⟨h1.1, h1.2.trans hmb⟩
    simp [h1.1, h1.2, hmt, h3.2]
  · by_cases h2 : m ≤ t ∧ t ≤ b
    · have htm : ¬ t ≤ m := fun h => ht (le_antisymm h h2.1)
      have h3 : a ≤ t ∧ t ≤ b := ⟨ham.trans h2.1, h2.2⟩
      simp [h2.1, h2.2, htm, h3.1]
    · have h3 : ¬ (a ≤ t ∧ t ≤ b) := by
        rintro ⟨ha, hb⟩
        rcases le_total t m with htm | hmt
        · exact h1 ⟨ha, htm⟩
        · exact h2 ⟨hmt, hb⟩
      simp [h1, h2, h3]

/-- Helper: `Integrable` of `S.indicator (fun z => G z * H z.2)` on a product of compact
intervals when `G` is measurable and bounded on `S`, and `H` is antitone on `[c, d]`. -/
lemma integrable_indicator_mul_antitone {a b c d : ℝ} (hcd : c ≤ d)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {G : ℝ × ℝ → ℝ} {H : ℝ → ℝ}
    (hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    (hH_anti : AntitoneOn H (Icc c d))
    (C : ℝ) (hC : 0 ≤ C)
    (hGC : ∀ z ∈ S ∩ (Ioc a b ×ˢ Ioc c d), ‖G z‖ ≤ C) :
    Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  have hH_int : IntervalIntegrable H volume c d := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [uIcc_of_le hcd]
  have hH_meas : AEStronglyMeasurable H (volume.restrict (Ioc c d)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hH_int).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
    (hG_meas.mul hH_meas.comp_snd).indicator hS
  let M : ℝ := max |H c| |H d|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  refine Integrable.of_bound hmeas (C * M) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  by_cases hzS : z ∈ S
  · simp only [Set.indicator_of_mem hzS, Real.norm_eq_abs, abs_mul]
    have hGz : |G z| ≤ C := by
      simpa [Real.norm_eq_abs] using hGC z ⟨hzS, hz⟩
    have hy : z.2 ∈ Icc c d := Ioc_subset_Icc_self hz.2
    have hlo : H d ≤ H z.2 := hH_anti hy ⟨hcd, le_rfl⟩ hy.2
    have hhi : H z.2 ≤ H c := hH_anti ⟨le_rfl, hcd⟩ hy hy.1
    have hHz : |H z.2| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (H d), le_max_right |H c| |H d|],
             by linarith [le_abs_self (H c), le_max_left |H c| |H d|]⟩
    exact mul_le_mul hGz hHz (abs_nonneg _) hC
  · simp only [Set.indicator_of_notMem hzS, norm_zero]
    exact mul_nonneg hC hM

/-- Inner slice identity: restricting `S.indicator F (x, ·)` on `Ioc c d` to `Ioc (L₁ x) (U₁ x)`. -/
private lemma inner_indicator_eq_intervalIntegral {c d L U : ℝ} (hcL : c ≤ L) (hLU : L ≤ U)
    (hUd : U ≤ d) {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} (x : ℝ)
    (hmem : ∀ y ∈ Ioo c d, y ≠ L → y ≠ U → ((x, y) ∈ S ↔ L ≤ y ∧ y ≤ U)) :
    ∫ y in Ioc c d, S.indicator F (x, y) = ∫ y in L..U, F (x, y) := by
  rw [integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hLU]
  have hsub : Icc L U ⊆ Icc c d := Icc_subset_Icc hcL hUd
  have h1 : ∫ y in Ioo c d, S.indicator F (x, y) =
      ∫ y in Ioo c d, (Icc L U).indicator (fun y => F (x, y)) y := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hneL : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ L := by rw [ae_iff]; simp [measure_singleton]
    have hneU : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ U := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hneL, hneU] with y hyL hyU hyoo
    have hiff := hmem y hyoo hyL hyU
    by_cases hLUy : L ≤ y ∧ y ≤ U
    · have hS : (x, y) ∈ S := hiff.mpr hLUy
      have hIcc : y ∈ Icc L U := mem_Icc.mpr hLUy
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hIcc]
    · have hS : (x, y) ∉ S := fun h => hLUy (hiff.mp h)
      have hIcc : y ∉ Icc L U := fun h => hLUy (mem_Icc.mp h)
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hIcc]
  rw [h1, setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr hsub, ← setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Symmetric slice identity for the first coordinate. -/
private lemma inner_indicator_eq_intervalIntegral_fst {a b L U : ℝ} (haL : a ≤ L) (hLU : L ≤ U)
    (hUb : U ≤ b) {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} (y : ℝ)
    (hmem : ∀ x ∈ Ioo a b, x ≠ L → x ≠ U → ((x, y) ∈ S ↔ L ≤ x ∧ x ≤ U)) :
    ∫ x in Ioc a b, S.indicator F (x, y) = ∫ x in L..U, F (x, y) := by
  rw [integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hLU]
  have hsub : Icc L U ⊆ Icc a b := Icc_subset_Icc haL hUb
  have h1 : ∫ x in Ioo a b, S.indicator F (x, y) =
      ∫ x in Ioo a b, (Icc L U).indicator (fun x => F (x, y)) x := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hneL : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ L := by rw [ae_iff]; simp [measure_singleton]
    have hneU : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ U := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hneL, hneU] with x hxL hxU hxoo
    have hiff := hmem x hxoo hxL hxU
    by_cases hLUx : L ≤ x ∧ x ≤ U
    · have hS : (x, y) ∈ S := hiff.mpr hLUx
      have hIcc : x ∈ Icc L U := mem_Icc.mpr hLUx
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hIcc]
    · have hS : (x, y) ∉ S := fun h => hLUx (hiff.mp h)
      have hIcc : x ∉ Icc L U := fun h => hLUx (mem_Icc.mp h)
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hIcc]
  rw [h1, setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr hsub, ← setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Master Fubini swap theorem for iterated interval integrals over a measurable 2D region `S`. -/
lemma fubini_interval_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hF_int : Integrable (S.indicator F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    {L₁ U₁ L₂ U₂ : ℝ → ℝ}
    (h1_bounds : ∀ x ∈ Ioc a b, c ≤ L₁ x ∧ L₁ x ≤ U₁ x ∧ U₁ x ≤ d)
    (h1_mem : ∀ x ∈ Ioc a b, ∀ y ∈ Ioo c d,
      y ≠ L₁ x → y ≠ U₁ x → ((x, y) ∈ S ↔ L₁ x ≤ y ∧ y ≤ U₁ x))
    (h2_bounds : ∀ y ∈ Ioc c d, a ≤ L₂ y ∧ L₂ y ≤ U₂ y ∧ U₂ y ≤ b)
    (h2_mem : ∀ y ∈ Ioc c d, ∀ x ∈ Ioo a b,
      x ≠ L₂ y → x ≠ U₂ y → ((x, y) ∈ S ↔ L₂ y ≤ x ∧ x ≤ U₂ y)) :
    (∫ x in a..b, ∫ y in L₁ x..U₁ x, F (x, y)) =
      ∫ y in c..d, ∫ x in L₂ y..U₂ y, F (x, y) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hLHS : ∫ x in Ioc a b, ∫ y in L₁ x..U₁ x, F (x, y) =
      ∫ x in Ioc a b, ∫ y in Ioc c d, S.indicator F (x, y) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    obtain ⟨hcL, hLU, hUd⟩ := h1_bounds x hx
    exact (inner_indicator_eq_intervalIntegral hcL hLU hUd x (h1_mem x hx)).symm
  have hRHS : ∫ y in Ioc c d, ∫ x in L₂ y..U₂ y, F (x, y) =
      ∫ y in Ioc c d, ∫ x in Ioc a b, S.indicator F (x, y) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    obtain ⟨haL, hLU, hUb⟩ := h2_bounds y hy
    exact (inner_indicator_eq_intervalIntegral_fst haL hLU hUb y (h2_mem y hy)).symm
  rw [hLHS, hRHS]
  exact MeasureTheory.integral_integral_swap (f := fun x y => S.indicator F (x, y)) hF_int

/-- Companion integrability lemma: the outer integrand in `fubini_interval_swap` is
interval-integrable on `[a, b]`. -/
lemma fubini_interval_integrable_left {a b c d : ℝ} (hab : a ≤ b)
    {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hF_int : Integrable (S.indicator F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))))
    {L₁ U₁ : ℝ → ℝ}
    (h1_bounds : ∀ x ∈ Ioc a b, c ≤ L₁ x ∧ L₁ x ≤ U₁ x ∧ U₁ x ≤ d)
    (h1_mem : ∀ x ∈ Ioc a b, ∀ y ∈ Ioo c d,
      y ≠ L₁ x → y ≠ U₁ x → ((x, y) ∈ S ↔ L₁ x ≤ y ∧ y ≤ U₁ x)) :
    IntervalIntegrable (fun x => ∫ y in L₁ x..U₁ x, F (x, y)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h1 : IntegrableOn (fun x => ∫ y in Ioc c d, S.indicator F (x, y)) (Ioc a b) volume :=
    hF_int.integral_prod_left
  refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioc
  obtain ⟨hcL, hLU, hUd⟩ := h1_bounds x hx
  exact inner_indicator_eq_intervalIntegral hcL hLU hUd x (h1_mem x hx)

/-! ### Section 1: Closed-Form 1D Logarithmic Integrals with Weight `1 / u^2` -/

/-- `∫_a^b log(u / a) / u^2 du = 1 / a - (log(b / a) + 1) / b` for `0 < a ≤ b`. -/
theorem integral_log_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (u / a) / u ^ 2 = 1 / a - (Real.log (b / a) + 1) / b := by
  let F : ℝ → ℝ := fun u => -(Real.log (u / a) + 1) / u
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F (Real.log (u / a) / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hdiv : HasDerivAt (fun x : ℝ => x / a) (1 / a) u := (hasDerivAt_id' u).div_const a
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / a)) ((1 / a) / (u / a)) u :=
      hdiv.log (div_pos hu_pos ha).ne'
    have hnum : HasDerivAt (fun x : ℝ => -(Real.log (x / a) + 1)) (-((1 / a) / (u / a))) u :=
      (hlog.add_const 1).neg
    have hq := hnum.div (hasDerivAt_id' u) hu_pos.ne'
    refine hq.congr_deriv ?_
    have hane : a ≠ 0 := ha.ne'
    have hune : u ≠ 0 := hu_pos.ne'
    field_simp [hane, hune]
    ring
  have hcont : ContinuousOn (fun u => Real.log (u / a) / u ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) ?_
    · refine ContinuousOn.log (continuousOn_id.div_const a) fun u hu => ?_
      exact (div_pos (lt_of_lt_of_le ha hu.1) ha).ne'
    · intro u hu
      exact pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [div_self ha.ne', Real.log_one]
  ring

/-- `∫_a^b log(b / u) / u^2 du = (log(b / a) - 1) / a + 1 / b` for `0 < a ≤ b`. -/
theorem integral_log_rev_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (b / u) / u ^ 2 = (Real.log (b / a) - 1) / a + 1 / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let F : ℝ → ℝ := fun u => -(Real.log (b / u) - 1) / u
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F (Real.log (b / u) / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hdiv : HasDerivAt (fun x : ℝ => b / x) ((0 * u - b * 1) / u ^ 2) u :=
      (hasDerivAt_const u b).div (hasDerivAt_id' u) hu_pos.ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log (b / x)) (((0 * u - b * 1) / u ^ 2) / (b / u)) u :=
      hdiv.log (div_pos hb hu_pos).ne'
    have hnum : HasDerivAt (fun x : ℝ => -(Real.log (b / x) - 1))
        (-(((0 * u - b * 1) / u ^ 2) / (b / u))) u :=
      (hlog.sub_const 1).neg
    have hq := hnum.div (hasDerivAt_id' u) hu_pos.ne'
    refine hq.congr_deriv ?_
    have hbne : b ≠ 0 := hb.ne'
    have hune : u ≠ 0 := hu_pos.ne'
    field_simp [hbne, hune]
    ring
  have hcont : ContinuousOn (fun u => Real.log (b / u) / u ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) ?_
    · refine ContinuousOn.log (continuousOn_const.div continuousOn_id
        fun u hu => (lt_of_lt_of_le ha hu.1).ne') fun u hu => ?_
      exact (div_pos hb (lt_of_lt_of_le ha hu.1)).ne'
    · intro u hu
      exact pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [div_self hb.ne', Real.log_one]
  ring

/-- `∫_a^b (log(u / a))^2 / u^2 du = 2 / a - ((log(b / a))^2 + 2 log(b / a) + 2) / b`. -/
private lemma integral_log_sq_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (Real.log (u / a)) ^ 2 / u ^ 2 =
      2 / a - ((Real.log (b / a)) ^ 2 + 2 * Real.log (b / a) + 2) / b := by
  let F : ℝ → ℝ := fun u => -((Real.log (u / a)) ^ 2 + 2 * Real.log (u / a) + 2) / u
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F ((Real.log (u / a)) ^ 2 / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hdiv : HasDerivAt (fun x : ℝ => x / a) (1 / a) u := (hasDerivAt_id' u).div_const a
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / a)) ((1 / a) / (u / a)) u :=
      hdiv.log (div_pos hu_pos ha).ne'
    have hsq : HasDerivAt (fun x : ℝ => (Real.log (x / a)) ^ 2)
        (2 * Real.log (u / a) ^ (2 - 1) * ((1 / a) / (u / a))) u :=
      hlog.pow 2
    have hnum : HasDerivAt (fun x : ℝ => -((Real.log (x / a)) ^ 2 + 2 * Real.log (x / a) + 2))
        (-(2 * Real.log (u / a) ^ (2 - 1) * ((1 / a) / (u / a)) +
          2 * ((1 / a) / (u / a)))) u :=
      ((hsq.add (hlog.const_mul 2)).add_const 2).neg
    have hq := hnum.div (hasDerivAt_id' u) hu_pos.ne'
    refine hq.congr_deriv ?_
    have hane : a ≠ 0 := ha.ne'
    have hune : u ≠ 0 := hu_pos.ne'
    field_simp [hane, hune]
    ring
  have hcont : ContinuousOn (fun u => (Real.log (u / a)) ^ 2 / u ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) ?_
    · refine (ContinuousOn.log (continuousOn_id.div_const a) fun u hu => ?_).pow 2
      exact (div_pos (lt_of_lt_of_le ha hu.1) ha).ne'
    · intro u hu
      exact pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [div_self ha.ne', Real.log_one]
  ring

/-- `∫_a^b log(u / a) * log(b / u) / u^2 du` in closed form for `0 < a ≤ b`. -/
theorem integral_log_prod_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log (u / a) * Real.log (b / u) / u ^ 2 =
      (Real.log (b / a) * (1 - (Real.log (b / a) + 1) / (b / a)) -
        (2 - ((Real.log (b / a)) ^ 2 + 2 * Real.log (b / a) + 2) / (b / a))) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hcongr : EqOn (fun u => Real.log (u / a) * Real.log (b / u) / u ^ 2)
      (fun u => Real.log (b / a) * (Real.log (u / a) / u ^ 2) -
        (Real.log (u / a)) ^ 2 / u ^ 2) (uIcc a b) := by
    intro u hu
    dsimp only
    rw [uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have hsplit : Real.log (b / u) = Real.log (b / a) - Real.log (u / a) := by
      rw [Real.log_div hb.ne' hu_pos.ne', Real.log_div hb.ne' ha.ne',
        Real.log_div hu_pos.ne' ha.ne']
      ring
    rw [hsplit]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun u => Real.log (u / a) / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')
    exact ContinuousOn.log (continuousOn_id.div_const a)
      (fun u hu => (div_pos (lt_of_lt_of_le ha hu.1) ha).ne')
  have hint2 : IntervalIntegrable (fun u => (Real.log (u / a)) ^ 2 / u ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne')
    refine (ContinuousOn.log (continuousOn_id.div_const a) ?_).pow 2
    intro u hu
    exact (div_pos (lt_of_lt_of_le ha hu.1) ha).ne'
  rw [intervalIntegral.integral_sub (hint1.const_mul _) hint2,
    intervalIntegral.integral_const_mul,
    integral_log_div_sq ha hab, integral_log_sq_div_sq ha hab]
  have hane : a ≠ 0 := ha.ne'
  have hbne : b ≠ 0 := hb.ne'
  field_simp [hane, hbne]

/-! ### Section 2: Wu (2004) Lemma 5.2 Elementary 2D Fubini Identities -/

/-- Wu (2004) Lemma 5.2 triangle Fubini identity for `2 < b ≤ a`. -/
theorem fubini_triangle_id {a b : ℝ} (hb : 2 < b) (hba : b ≤ a) :
    ∫ t in (1 / a)..(1 / b), (1 / t) * ∫ u in t..(1 / b), 1 / (u * (1 - t - u)) =
      (∫ t in (1 - 1 / b)..(1 - 1 / a), Real.log (a * t - 1) / (t * (1 - t))) -
        ∫ t in (b - 1)..(a - 1), Real.log (t - 1) / t := by
  have ha : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab_inv : 1 / a ≤ 1 / b := one_div_le_one_div_of_le hb0 hba
  have hb_half : 1 / b < 1 / 2 := by rw [one_div_lt_one_div hb0 (by norm_num)]; linarith
  have h2b_eq : 1 / b + 1 / b = 2 / b := by ring
  have h12b : 0 < 1 - 2 / b := by
    have : 2 / b < 1 := (div_lt_one hb0).mpr hb
    linarith
  have hpull : EqOn (fun t => (1 / t) * ∫ u in t..(1 / b), 1 / (u * (1 - t - u)))
      (fun t => ∫ u in t..(1 / b), 1 / (t * u * (1 - t - u))) (uIcc (1 / a) (1 / b)) := by
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [one_div_mul_one_div, mul_assoc]
  rw [intervalIntegral.integral_congr hpull]
  let S : Set (ℝ × ℝ) := { z | z.1 ≤ z.2 }
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  let G : ℝ × ℝ → ℝ := fun z => 1 / (z.1 * z.2 * (1 - z.1 - z.2))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (1 / a) (1 / b))).prod (volume.restrict (Ioc (1 / a) (1 / b)))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div ((measurable_fst.mul measurable_snd).mul
      ((measurable_const.sub measurable_fst).sub measurable_snd))
  have hden_pos : 0 < (1 / a) * (1 / a) * (1 - 2 / b) := by positivity
  have hF_int : Integrable (S.indicator (fun z => G z * (1 : ℝ)))
      ((volume.restrict (Ioc (1 / a) (1 / b))).prod (volume.restrict (Ioc (1 / a) (1 / b)))) := by
    refine integrable_indicator_mul_antitone hab_inv hS hG_meas antitoneOn_const
      (1 / ((1 / a) * (1 / a) * (1 - 2 / b))) (by positivity) ?_
    intro z hz
    have hzt1 : 1 / a < z.1 := hz.2.1.1
    have hzt2 : z.1 ≤ 1 / b := hz.2.1.2
    have hzu1 : 1 / a < z.2 := hz.2.2.1
    have hzu2 : z.2 ≤ 1 / b := hz.2.2.2
    have h1tu : 1 - 2 / b ≤ 1 - z.1 - z.2 := by linarith
    have h1a_nn : (0 : ℝ) ≤ 1 / a := by positivity
    have hprod_le : (1 / a) * (1 / a) * (1 - 2 / b) ≤ z.1 * z.2 * (1 - z.1 - z.2) := by
      have h1 : (1 / a) * (1 / a) ≤ z.1 * z.2 :=
        mul_le_mul hzt1.le hzu1.le h1a_nn (le_trans h1a_nn hzt1.le)
      exact mul_le_mul h1 h1tu h12b.le (mul_nonneg (le_trans h1a_nn hzt1.le) (le_trans h1a_nn hzu1.le))
    have hprod_pos : 0 < z.1 * z.2 * (1 - z.1 - z.2) := lt_of_lt_of_le hden_pos hprod_le
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hprod_pos)]
    exact one_div_le_one_div_of_le hden_pos hprod_le
  have hswap := fubini_interval_swap hab_inv hab_inv hF_int
    (L₁ := fun t => t) (U₁ := fun _ => 1 / b)
    (L₂ := fun _ => 1 / a) (U₂ := fun u => u)
    (fun t ht => ⟨ht.1.le, ht.2, le_rfl⟩)
    (fun t _ u hu _ _ => by simp only [S, mem_ofPred_eq, hu.2.le, and_true])
    (fun u hu => ⟨le_rfl, hu.1.le, hu.2⟩)
    (fun u _ t ht _ _ => by simp only [S, mem_ofPred_eq, ht.1.le, true_and])
  simp only [mul_one] at hswap
  rw [hswap]
  have hinner : EqOn (fun u => ∫ t in (1 / a)..u, 1 / (t * u * (1 - t - u)))
      (fun u => Real.log (a - 1 - a * u) / (u * (1 - u)) -
        Real.log (1 / u - 2) / (u * (1 - u))) (uIcc (1 / a) (1 / b)) := by
    intro u hu
    dsimp only
    rw [uIcc_of_le hab_inv] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have h1mu : 0 < 1 - u := by linarith [hu.2, hb_half]
    have h1m2u : 0 < 1 - 2 * u := by linarith [hu.2, hb_half]
    have hrew : EqOn (fun t => 1 / (t * u * (1 - t - u)))
        (fun t => (1 / u) * (1 / (t * ((1 - u) - 1 * t)))) (uIcc (1 / a) u) := by
      intro t _
      dsimp only
      rw [one_div_mul_one_div]
      congr 1
      ring
    rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
      integral_inv_mul_sub_mul h1mu one_pos (by positivity) hu.1 (by linarith)]
    have ha1 : 0 < a - 1 - a * u := by
      have hba1 : 1 - 1 / b ≤ 1 - u := by linarith [hu.2]
      have h1 : a * (1 - u) ≥ b * (1 - 1 / b) :=
        mul_le_mul hba hba1 (by linarith) ha.le
      have h2 : b * (1 - 1 / b) = b - 1 := by field_simp [hb0.ne']
      linarith
    have hu2 : 0 < 1 / u - 2 := by
      have : 1 / u * u = 1 := one_div_mul_cancel hu_pos.ne'
      nlinarith
    have hratio : u * (1 - u - 1 * (1 / a)) / (1 / a * (1 - u - 1 * u)) =
        (a - 1 - a * u) / (1 / u - 2) := by
      have hane : a ≠ 0 := ha.ne'
      have hune : u ≠ 0 := hu_pos.ne'
      have h1m2ne : 1 - 2 * u ≠ 0 := h1m2u.ne'
      have hu2ne : 1 / u - 2 ≠ 0 := hu2.ne'
      grind
    rw [hratio, Real.log_div ha1.ne' hu2.ne']
    have hune : u ≠ 0 := hu_pos.ne'
    have h1mune : 1 - u ≠ 0 := h1mu.ne'
    grind
  rw [intervalIntegral.integral_congr hinner]
  have hcont1 : ContinuousOn (fun u => Real.log (a - 1 - a * u) / (u * (1 - u)))
      (uIcc (1 / a) (1 / b)) := by
    rw [uIcc_of_le hab_inv]
    refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    · refine ContinuousOn.log
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun u hu => ?_
      have hba1 : 1 - 1 / b ≤ 1 - u := by linarith [hu.2]
      have h1 : a * (1 - u) ≥ b * (1 - 1 / b) :=
        mul_le_mul hba hba1 (by linarith) ha.le
      have h2 : b * (1 - 1 / b) = b - 1 := by field_simp [hb0.ne']
      linarith
    · intro u hu
      exact mul_ne_zero (lt_of_lt_of_le (by positivity) hu.1).ne'
        (sub_ne_zero.mpr (by linarith [hu.2, hb_half] : (1 : ℝ) ≠ u))
  have hcont2 : ContinuousOn (fun u => Real.log (1 / u - 2) / (u * (1 - u)))
      (uIcc (1 / a) (1 / b)) := by
    rw [uIcc_of_le hab_inv]
    have hinv_cont : ContinuousOn (fun u : ℝ => 1 / u) (Icc (1 / a) (1 / b)) :=
      continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le (by positivity) hu.1).ne'
    refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    · refine ContinuousOn.log (hinv_cont.sub continuousOn_const) fun u hu => ?_
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
      have : 1 / u * u = 1 := one_div_mul_cancel hu_pos.ne'
      have : 1 - 2 * u > 0 := by linarith [hu.2, hb_half]
      nlinarith
    · intro u hu
      exact mul_ne_zero (lt_of_lt_of_le (by positivity) hu.1).ne'
        (sub_ne_zero.mpr (by linarith [hu.2, hb_half] : (1 : ℝ) ≠ u))
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
  congr 1
  · have hsub1 : ∫ u in (1 / a)..(1 / b), Real.log (a - 1 - a * u) / (u * (1 - u)) =
        ∫ u in (1 / a)..(1 / b),
          (fun t => Real.log (a * t - 1) / (t * (1 - t))) (1 - u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only
      congr 1
      · congr 1; ring
      · ring
    rw [hsub1, intervalIntegral.integral_comp_sub_left
      (fun t => Real.log (a * t - 1) / (t * (1 - t))) 1]
  · have hbm1 : b - 1 ≤ a - 1 := by linarith
    have hphi : ∀ t ∈ uIcc (b - 1) (a - 1),
        HasDerivAt (fun x : ℝ => (1 : ℝ) / (x + 1)) (-(1 / (t + 1) ^ 2)) t := by
      intro t ht
      rw [uIcc_of_le hbm1] at ht
      have ht1 : 0 < t + 1 := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) / (x + 1))
          ((0 * (t + 1) - 1 * 1) / (t + 1) ^ 2) t :=
        (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).add_const 1) ht1.ne'
      refine h1.congr_deriv ?_
      ring
    have hphi' : ContinuousOn (fun t : ℝ => -(1 / (t + 1) ^ 2)) (uIcc (b - 1) (a - 1)) := by
      rw [uIcc_of_le hbm1]
      refine (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
        fun t ht => ?_).neg
      exact pow_ne_zero 2 (by linarith [ht.1] : t + 1 ≠ 0)
    have himg : (fun x : ℝ => 1 / (x + 1)) '' uIcc (b - 1) (a - 1) ⊆ uIcc (1 / a) (1 / b) := by
      rintro u ⟨t, ht, rfl⟩
      rw [uIcc_of_le hbm1] at ht
      rw [uIcc_of_le hab_inv]
      exact ⟨one_div_le_one_div_of_le (by linarith [ht.1]) (by linarith [ht.2]),
             one_div_le_one_div_of_le hb0 (by linarith [ht.1])⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hphi hphi' (hcont2.mono himg)
    have hlim1 : (1 : ℝ) / (b - 1 + 1) = 1 / b := by ring
    have hlim2 : (1 : ℝ) / (a - 1 + 1) = 1 / a := by ring
    rw [hlim1, hlim2, intervalIntegral.integral_symm (1 / a) (1 / b)] at hcomp
    have hsimpl : EqOn (fun t =>
        ((fun u => Real.log (1 / u - 2) / (u * (1 - u))) ∘ fun x => 1 / (x + 1)) t *
          -(1 / (t + 1) ^ 2))
        (fun t => -(Real.log (t - 1) / t)) (uIcc (b - 1) (a - 1)) := by
      intro t ht
      rw [uIcc_of_le hbm1] at ht
      have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith [ht.1]
      simp only [Function.comp_apply]
      have harg : 1 / (1 / (t + 1)) - 2 = t - 1 := by grind
      rw [harg]
      grind
    rw [intervalIntegral.integral_congr hsimpl, intervalIntegral.integral_neg] at hcomp
    linarith

/-- Wu (2004) Lemma 5.2 rectangle Fubini identity for `2 < d ≤ c ≤ b ≤ a`. -/
theorem fubini_rect_id {a b c d : ℝ} (hd : 2 < d) (hdc : d ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    ∫ t in (1 / a)..(1 / b), (1 / t) * ∫ u in (1 / c)..(1 / d), 1 / (u * (1 - t - u)) =
      (∫ t in (1 - 1 / d)..(1 - 1 / c), Real.log (a * t - 1) / (t * (1 - t))) -
        ∫ t in (1 - 1 / d)..(1 - 1 / c), Real.log (b * t - 1) / (t * (1 - t)) := by
  have hd0 : 0 < d := by linarith
  have hc0 : 0 < c := by linarith
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hab_inv : 1 / a ≤ 1 / b := one_div_le_one_div_of_le hb0 hba
  have hcd_inv : 1 / c ≤ 1 / d := one_div_le_one_div_of_le hd0 hdc
  have hbc_inv : 1 / b ≤ 1 / c := one_div_le_one_div_of_le hc0 hcb
  have hd_half : 1 / d < 1 / 2 := by rw [one_div_lt_one_div hd0 (by norm_num)]; linarith
  have h2d_eq : 1 / d + 1 / d = 2 / d := by ring
  have h12d : 0 < 1 - 2 / d := by
    have : 2 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  have hpull : EqOn (fun t => (1 / t) * ∫ u in (1 / c)..(1 / d), 1 / (u * (1 - t - u)))
      (fun t => ∫ u in (1 / c)..(1 / d), 1 / (t * u * (1 - t - u))) (uIcc (1 / a) (1 / b)) := by
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [one_div_mul_one_div, mul_assoc]
  rw [intervalIntegral.integral_congr hpull]
  let G : ℝ × ℝ → ℝ := fun z => 1 / (z.1 * z.2 * (1 - z.1 - z.2))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (1 / a) (1 / b))).prod (volume.restrict (Ioc (1 / c) (1 / d)))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div ((measurable_fst.mul measurable_snd).mul
      ((measurable_const.sub measurable_fst).sub measurable_snd))
  have hden_pos : 0 < (1 / a) * (1 / c) * (1 - 2 / d) := by positivity
  have hF_int : Integrable (univ.indicator (fun z => G z * (1 : ℝ)))
      ((volume.restrict (Ioc (1 / a) (1 / b))).prod (volume.restrict (Ioc (1 / c) (1 / d)))) := by
    refine integrable_indicator_mul_antitone hcd_inv MeasurableSet.univ hG_meas
      antitoneOn_const (1 / ((1 / a) * (1 / c) * (1 - 2 / d))) (by positivity) ?_
    intro z hz
    have hzt1 : 1 / a < z.1 := hz.2.1.1
    have hzt2 : z.1 ≤ 1 / d := hz.2.1.2.trans (hbc_inv.trans hcd_inv)
    have hzu1 : 1 / c < z.2 := hz.2.2.1
    have hzu2 : z.2 ≤ 1 / d := hz.2.2.2
    have h1tu : 1 - 2 / d ≤ 1 - z.1 - z.2 := by linarith
    have h1a_nn : (0 : ℝ) ≤ 1 / a := by positivity
    have h1c_nn : (0 : ℝ) ≤ 1 / c := by positivity
    have hprod_le : (1 / a) * (1 / c) * (1 - 2 / d) ≤ z.1 * z.2 * (1 - z.1 - z.2) := by
      have h1 : (1 / a) * (1 / c) ≤ z.1 * z.2 :=
        mul_le_mul hzt1.le hzu1.le h1c_nn (le_trans h1a_nn hzt1.le)
      exact mul_le_mul h1 h1tu h12d.le
        (mul_nonneg (le_trans h1a_nn hzt1.le) (le_trans h1c_nn hzu1.le))
    have hprod_pos : 0 < z.1 * z.2 * (1 - z.1 - z.2) := lt_of_lt_of_le hden_pos hprod_le
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hprod_pos)]
    exact one_div_le_one_div_of_le hden_pos hprod_le
  have hswap := fubini_interval_swap hab_inv hcd_inv hF_int
    (L₁ := fun _ => 1 / c) (U₁ := fun _ => 1 / d)
    (L₂ := fun _ => 1 / a) (U₂ := fun _ => 1 / b)
    (fun _ _ => ⟨le_rfl, hcd_inv, le_rfl⟩)
    (fun _ _ u hu _ _ => by simp only [mem_univ, true_iff]; exact ⟨hu.1.le, hu.2.le⟩)
    (fun _ _ => ⟨le_rfl, hab_inv, le_rfl⟩)
    (fun _ _ t ht _ _ => by simp only [mem_univ, true_iff]; exact ⟨ht.1.le, ht.2.le⟩)
  simp only [mul_one] at hswap
  rw [hswap]
  have hinner : EqOn (fun u => ∫ t in (1 / a)..(1 / b), 1 / (t * u * (1 - t - u)))
      (fun u => Real.log (a - 1 - a * u) / (u * (1 - u)) -
        Real.log (b - 1 - b * u) / (u * (1 - u))) (uIcc (1 / c) (1 / d)) := by
    intro u hu
    dsimp only
    rw [uIcc_of_le hcd_inv] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have h1mu : 0 < 1 - u := by linarith [hu.2, hd_half]
    have h1mu_gt : 1 * (1 / b) < 1 - u := by
      have : 1 / b ≤ 1 / d := hbc_inv.trans hcd_inv
      linarith [hu.2, hd_half]
    have hrew : EqOn (fun t => 1 / (t * u * (1 - t - u)))
        (fun t => (1 / u) * (1 / (t * ((1 - u) - 1 * t)))) (uIcc (1 / a) (1 / b)) := by
      intro t _
      dsimp only
      rw [one_div_mul_one_div]
      congr 1
      ring
    rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
      integral_inv_mul_sub_mul h1mu one_pos (by positivity) hab_inv h1mu_gt]
    have hb1 : 0 < b - 1 - b * u := by
      have h1 : b * (1 - u) ≥ d * (1 - 1 / d) :=
        mul_le_mul (hdc.trans hcb) (by linarith [hu.2]) (by linarith) hb0.le
      have h2 : d * (1 - 1 / d) = d - 1 := by field_simp [hd0.ne']
      linarith
    have ha1 : 0 < a - 1 - a * u := by
      have h1 : a * (1 - u) ≥ b * (1 - u) := mul_le_mul_of_nonneg_right hba h1mu.le
      linarith
    have hratio : 1 / b * (1 - u - 1 * (1 / a)) / (1 / a * (1 - u - 1 * (1 / b))) =
        (a - 1 - a * u) / (b - 1 - b * u) := by
      have hane : a ≠ 0 := ha0.ne'
      have hbne : b ≠ 0 := hb0.ne'
      have hb1ne : b - 1 - b * u ≠ 0 := hb1.ne'
      have h1mu_b : 1 - u - 1 / b ≠ 0 := by linarith
      grind
    rw [hratio, Real.log_div ha1.ne' hb1.ne']
    have hune : u ≠ 0 := hu_pos.ne'
    have h1mune : 1 - u ≠ 0 := h1mu.ne'
    grind
  rw [intervalIntegral.integral_congr hinner]
  have hcont_fn : ∀ x : ℝ, d ≤ x →
      ContinuousOn (fun u => Real.log (x - 1 - x * u) / (u * (1 - u))) (uIcc (1 / c) (1 / d)) := by
    intro x hx
    rw [uIcc_of_le hcd_inv]
    refine ContinuousOn.div ?_ (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
    · refine ContinuousOn.log
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun u hu => ?_
      have h1 : x * (1 - u) ≥ d * (1 - 1 / d) :=
        mul_le_mul hx (by linarith [hu.2]) (by linarith) (by linarith)
      have h2 : d * (1 - 1 / d) = d - 1 := by field_simp [hd0.ne']
      linarith
    · intro u hu
      exact mul_ne_zero (lt_of_lt_of_le (by positivity) hu.1).ne'
        (sub_ne_zero.mpr (by linarith [hu.2, hd_half] : (1 : ℝ) ≠ u))
  rw [intervalIntegral.integral_sub
    (hcont_fn a (hdc.trans (hcb.trans hba))).intervalIntegrable
    (hcont_fn b (hdc.trans hcb)).intervalIntegrable]
  have hsub_fn : ∀ x : ℝ,
      ∫ u in (1 / c)..(1 / d), Real.log (x - 1 - x * u) / (u * (1 - u)) =
        ∫ t in (1 - 1 / d)..(1 - 1 / c), Real.log (x * t - 1) / (t * (1 - t)) := by
    intro x
    have h1 : ∫ u in (1 / c)..(1 / d), Real.log (x - 1 - x * u) / (u * (1 - u)) =
        ∫ u in (1 / c)..(1 / d),
          (fun t => Real.log (x * t - 1) / (t * (1 - t))) (1 - u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only
      congr 1
      · congr 1; ring
      · ring
    rw [h1, intervalIntegral.integral_comp_sub_left
      (fun t => Real.log (x * t - 1) / (t * (1 - t))) 1]
  rw [hsub_fn a, hsub_fn b]

/-! ### Section 3: Wu (2004) Lemma 6.1 -/

/-- `σ(3, 5, 4) < 1` (in fact `≤ 2 / 3`). -/
theorem sigmaFn_3_5_4_lt_one : sigmaFn 3 5 4 < 1 := by
  unfold sigmaFn
  have hcont : ContinuousOn (fun t : ℝ => Real.log (4 / (t - 1)) / t) (uIcc 3 5) := by
    rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (by linarith [ht.1] : t ≠ 0))
    refine ContinuousOn.log
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun t ht => (by linarith [ht.1] : t - 1 ≠ 0)) fun t ht => ?_
    exact (div_pos (by norm_num) (by linarith [ht.1])).ne'
  have hle : ∫ t in (3 : ℝ)..5, Real.log (4 / (t - 1)) / t ≤ ∫ _ in (3 : ℝ)..5, (1 / 3 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hcont.intervalIntegrable
      intervalIntegrable_const fun t ht => ?_
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    have h4_le2 : 4 / (t - 1) ≤ 2 := by
      rw [div_le_iff₀ ht1]
      linarith [ht.1]
    have hlog : Real.log (4 / (t - 1)) ≤ 1 := by
      calc Real.log (4 / (t - 1)) ≤ 4 / (t - 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by norm_num) ht1)
        _ ≤ 1 := by linarith
    have ht3 : (3 : ℝ) ≤ t := ht.1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hconst : ∫ _ in (3 : ℝ)..5, (1 / 3 : ℝ) = 2 / 3 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

/-- Closed-form split of `σ(3, t + 2, t + 1)` on `[1, 3]`, yielding continuity of `σ₀`. -/
lemma continuousOn_sigma0Fn : ContinuousOn sigma0Fn (Icc 1 3) := by
  have hrepr : EqOn (fun t : ℝ => sigmaFn 3 (t + 2) (t + 1))
      (fun t : ℝ => Real.log (t + 1) * Real.log ((t + 2) / 3) -
        ∫ u in (3 : ℝ)..(t + 2), Real.log (u - 1) / u) (Icc 1 3) := by
    intro t ht
    dsimp only
    unfold sigmaFn
    have h3le : (3 : ℝ) ≤ t + 2 := by linarith [ht.1]
    have hcongr : EqOn (fun u => Real.log ((t + 1) / (u - 1)) / u)
        (fun u => Real.log (t + 1) * (1 / u) - Real.log (u - 1) / u) (uIcc 3 (t + 2)) := by
      intro u hu
      dsimp only
      rw [uIcc_of_le h3le] at hu
      rw [Real.log_div (by linarith [ht.1]) (by linarith [hu.1])]
      ring
    have hcont1 : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (uIcc 3 (t + 2)) := by
      rw [uIcc_of_le h3le]
      exact continuousOn_const.div continuousOn_id (fun u hu => (by linarith [hu.1] : u ≠ 0))
    have hcont2 : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (uIcc 3 (t + 2)) := by
      rw [uIcc_of_le h3le]
      refine ContinuousOn.div ?_ continuousOn_id (fun u hu => (by linarith [hu.1] : u ≠ 0))
      exact ContinuousOn.log (continuousOn_id.sub continuousOn_const)
        fun u hu => (by linarith [hu.1] : u - 1 ≠ 0)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable.const_mul _)
        hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul, integral_one_div_eq_log (by norm_num) h3le]
  unfold sigma0Fn
  refine ContinuousOn.div ?_ continuousOn_const
    (fun _ _ => (sub_pos.mpr sigmaFn_3_5_4_lt_one).ne')
  refine ContinuousOn.congr ?_ hrepr
  have h1 : ContinuousOn (fun t : ℝ => Real.log (t + 1) * Real.log ((t + 2) / 3)) (Icc 1 3) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.log (continuousOn_id.add continuousOn_const)
        (fun t ht => (by linarith [ht.1] : t + 1 ≠ 0))
    · exact ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const 3)
        (fun t ht => (div_pos (by linarith [ht.1]) (by norm_num)).ne')
  have h2 : ContinuousOn (fun t : ℝ => ∫ u in (3 : ℝ)..(t + 2), Real.log (u - 1) / u) (Icc 1 3) := by
    have hint35 : IntegrableOn (fun u : ℝ => Real.log (u - 1) / u) (uIcc 3 5) volume := by
      rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
      refine ContinuousOn.integrableOn_Icc ?_
      refine ContinuousOn.div ?_ continuousOn_id (fun u hu => (by linarith [hu.1] : u ≠ 0))
      exact ContinuousOn.log (continuousOn_id.sub continuousOn_const)
        fun u hu => (by linarith [hu.1] : u - 1 ≠ 0)
    have hprim : ContinuousOn (fun x : ℝ => ∫ u in (3 : ℝ)..x, Real.log (u - 1) / u) (Icc 3 5) := by
      rw [← uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
      exact intervalIntegral.continuousOn_primitive_interval hint35
    exact hprim.comp (continuousOn_id.add continuousOn_const) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact h1.sub h2

/-- Helper: `IntervalIntegrable` of `t ↦ H t * (g t)` on `[a, b]` when `H` is antitone
and `g` is continuous on `[a, b]`. -/
lemma cs6_intervalIntegrable_antitone_mul_continuousOn {a b : ℝ} (hab : a ≤ b)
    {H g : ℝ → ℝ} (hH : AntitoneOn H (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => H t * g t) volume a b := by
  have hH_int : IntervalIntegrable H volume a b := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [uIcc_of_le hab]
  refine hH_int.mul_continuousOn ?_
  rwa [uIcc_of_le hab]

/-- Wu (2004) eq. (6.4): intermediate lower bound for `H s'` when `3 ≤ s' ≤ 5`. -/
lemma lemma_6_4 {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {s' : ℝ} (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5) :
    h 4 * Real.log (4 / (s' - 1)) +
      ∫ t in (1 : ℝ)..3, H t * (indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1))) ≤
      H s' := by
  have hs'1_le4 : s' - 1 ≤ 4 := by linarith
  have hs'2_le3 : s' - 2 ≤ 3 := by linarith
  have hs'1_pos : 0 < s' - 1 := by linarith
  have hstep1 : ∫ u in (s' - 1)..4, h u / u ≤ H s' := by
    have h1 := hP2_H s' 5 (by linarith) hs'5 le_rfl
    have hH5 : 0 ≤ H 5 := hH_nn 5 ⟨by norm_num, le_rfl⟩
    norm_num at h1
    linarith
  let S : Set (ℝ × ℝ) := { z | z.1 - 1 ≤ z.2 }
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
  let G : ℝ × ℝ → ℝ := fun z => 1 / (z.1 * z.2)
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (s' - 1) 4)).prod (volume.restrict (Ioc (s' - 2) 3))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div (measurable_fst.mul measurable_snd)
  have hF_int : Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc (s' - 1) 4)).prod (volume.restrict (Ioc (s' - 2) 3))) := by
    refine integrable_indicator_mul_antitone hs'2_le3 hS hG_meas
      (hH_anti.mono (Icc_subset_Icc (by linarith) (by norm_num)))
      (1 / 2) (by norm_num) ?_
    intro z hz
    have hz1 : 2 < z.1 := lt_of_le_of_lt (by linarith) hz.2.1.1
    have hz2 : 1 < z.2 := lt_of_le_of_lt (by linarith) hz.2.2.1
    have hprod_ge : (2 : ℝ) ≤ z.1 * z.2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith))]
    exact one_div_le_one_div_of_le (by norm_num) hprod_ge
  have h1_bounds : ∀ u ∈ Ioc (s' - 1) 4, s' - 2 ≤ u - 1 ∧ u - 1 ≤ 3 ∧ (3 : ℝ) ≤ 3 :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2], le_rfl⟩
  have h1_mem : ∀ u ∈ Ioc (s' - 1) 4, ∀ t ∈ Ioo (s' - 2) 3,
      t ≠ u - 1 → t ≠ 3 → ((u, t) ∈ S ↔ u - 1 ≤ t ∧ t ≤ 3) :=
    fun _ _ _ ht _ _ => by simp only [S, mem_ofPred_eq, ht.2.le, and_true]
  have h2_bounds : ∀ t ∈ Ioc (s' - 2) 3, s' - 1 ≤ s' - 1 ∧ s' - 1 ≤ t + 1 ∧ t + 1 ≤ 4 :=
    fun t ht => ⟨le_rfl, by linarith [ht.1], by linarith [ht.2]⟩
  have h2_mem : ∀ t ∈ Ioc (s' - 2) 3, ∀ u ∈ Ioo (s' - 1) 4,
      u ≠ s' - 1 → u ≠ t + 1 → ((u, t) ∈ S ↔ s' - 1 ≤ u ∧ u ≤ t + 1) := by
    intro t _ u hu _ _
    simp only [S, mem_ofPred_eq, hu.1.le, true_and]
    constructor <;> intro h <;> linarith
  have hswap := fubini_interval_swap hs'1_le4 hs'2_le3 hF_int h1_bounds h1_mem h2_bounds h2_mem
  have hint_inner : IntervalIntegrable
      (fun u => ∫ t in (u - 1)..3, G (u, t) * H t) volume (s' - 1) 4 :=
    fubini_interval_integrable_left hs'1_le4 hF_int h1_bounds h1_mem
  have hint_h4 : IntervalIntegrable (fun u : ℝ => h 4 / u) volume (s' - 1) 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs'1_le4]
    exact continuousOn_const.div continuousOn_id (fun u hu => (by linarith [hu.1] : u ≠ 0))
  have hint_hu : IntervalIntegrable (fun u : ℝ => h u / u) volume (s' - 1) 4 := by
    have h1 := cs6_intervalIntegrable_antitone_mul_continuousOn (g := fun u => 1 / u) hs'1_le4
      (hh_anti.mono (Icc_subset_Icc (by linarith) (by norm_num)))
      (continuousOn_const.div continuousOn_id fun u hu => (by linarith [hu.1] : u ≠ 0))
    exact h1.congr (fun u _ => by ring)
  have hmono : ∫ u in (s' - 1)..4, (h 4 / u + ∫ t in (u - 1)..3, G (u, t) * H t) ≤
      ∫ u in (s' - 1)..4, h u / u := by
    refine intervalIntegral.integral_mono_on hs'1_le4 (hint_h4.add hint_inner) hint_hu ?_
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hP2 := hP2_h u 4 (by linarith [hu.1]) hu.2 (by norm_num)
    norm_num at hP2
    have hrew : ∫ t in (u - 1)..3, G (u, t) * H t = (1 / u) * ∫ t in (u - 1)..3, H t / t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [G]
      rw [← div_div]
      ring
    rw [hrew]
    have hdiv : (h 4 + ∫ t in (u - 1)..3, H t / t) / u ≤ h u / u :=
      div_le_div_of_nonneg_right hP2 hu_pos.le
    linarith [show (h 4 + ∫ t in (u - 1)..3, H t / t) / u =
      h 4 / u + (1 / u) * ∫ t in (u - 1)..3, H t / t by ring]
  rw [intervalIntegral.integral_add hint_h4 hint_inner, hswap] at hmono
  have hfirst : ∫ u in (s' - 1)..4, h 4 / u = h 4 * Real.log (4 / (s' - 1)) := by
    have heq : (fun u : ℝ => h 4 / u) = fun u => h 4 * (1 / u) := by ext u; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_one_div_eq_log hs'1_pos hs'1_le4]
  have hsecond : ∫ t in (s' - 2)..3, ∫ u in (s' - 1)..(t + 1), G (u, t) * H t =
      ∫ t in (1 : ℝ)..3, H t * (indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1))) := by
    have hinner : EqOn (fun t => ∫ u in (s' - 1)..(t + 1), G (u, t) * H t)
        (fun t => H t * (1 / t * Real.log ((t + 1) / (s' - 1)))) (uIcc (s' - 2) 3) := by
      intro t ht
      dsimp only
      rw [uIcc_of_le hs'2_le3] at ht
      have hrew : (fun u => G (u, t) * H t) = fun u => (H t / t) * (1 / u) := by
        ext u; dsimp only [G]; rw [← div_div]; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_one_div_eq_log hs'1_pos (by linarith [ht.1])]
      ring
    rw [intervalIntegral.integral_congr hinner,
      ← integral_indIccFn_mul (by linarith : (1 : ℝ) ≤ s' - 2) hs'2_le3 le_rfl]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hfirst, hsecond] at hmono
  exact hmono.trans hstep1

/-- Wu (2004) Lemma 6.1 eq. (6.1): `∫_1^3 H(t) * (σ₀(t) / t) dt ≤ h(4)`. -/
theorem lemma_6_1_1 {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s) :
    ∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t) ≤ h 4 := by
  have hstep1 : ∫ v in (3 : ℝ)..5, H v / v ≤ h 4 := by
    have h1 := hP2_h 4 6 (by norm_num) (by norm_num) le_rfl
    have hh6 : 0 ≤ h 6 := hh_nn 6 ⟨by norm_num, le_rfl⟩
    norm_num at h1
    linarith
  let S : Set (ℝ × ℝ) := { z | z.1 - 2 ≤ z.2 }
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
  let G : ℝ × ℝ → ℝ := fun z => Real.log ((z.2 + 1) / (z.1 - 1)) / (z.1 * z.2)
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (3 : ℝ) 5)).prod (volume.restrict (Ioc (1 : ℝ) 3))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (Real.measurable_log.comp
      ((measurable_snd.add measurable_const).div (measurable_fst.sub measurable_const))).div
      (measurable_fst.mul measurable_snd)
  have hF_int : Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc (3 : ℝ) 5)).prod (volume.restrict (Ioc (1 : ℝ) 3))) := by
    refine integrable_indicator_mul_antitone (by norm_num : (1 : ℝ) ≤ 3) hS hG_meas
      (hH_anti.mono (Icc_subset_Icc le_rfl (by norm_num))) (1 / 3) (by norm_num) ?_
    intro z hz
    have hz1_lo : 3 < z.1 := hz.2.1.1
    have hz2_lo : 1 < z.2 := hz.2.2.1
    have hz2_hi : z.2 ≤ 3 := hz.2.2.2
    have hzS : z.1 - 2 ≤ z.2 := hz.1
    have hratio_ge1 : 1 ≤ (z.2 + 1) / (z.1 - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have hratio_le2 : (z.2 + 1) / (z.1 - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_nn : 0 ≤ Real.log ((z.2 + 1) / (z.1 - 1)) := Real.log_nonneg hratio_ge1
    have hlog_le1 : Real.log ((z.2 + 1) / (z.1 - 1)) ≤ 1 := by
      calc Real.log ((z.2 + 1) / (z.1 - 1)) ≤ (z.2 + 1) / (z.1 - 1) - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
        _ ≤ 1 := by linarith
    have hprod_ge3 : (3 : ℝ) ≤ z.1 * z.2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn (by linarith))]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have h1_bounds : ∀ v ∈ Ioc (3 : ℝ) 5, (1 : ℝ) ≤ v - 2 ∧ v - 2 ≤ 3 ∧ (3 : ℝ) ≤ 3 :=
    fun v hv => ⟨by linarith [hv.1], by linarith [hv.2], le_rfl⟩
  have h1_mem : ∀ v ∈ Ioc (3 : ℝ) 5, ∀ t ∈ Ioo (1 : ℝ) 3,
      t ≠ v - 2 → t ≠ 3 → ((v, t) ∈ S ↔ v - 2 ≤ t ∧ t ≤ 3) :=
    fun _ _ _ ht _ _ => by simp only [S, mem_ofPred_eq, ht.2.le, and_true]
  have h2_bounds : ∀ t ∈ Ioc (1 : ℝ) 3, (3 : ℝ) ≤ 3 ∧ 3 ≤ t + 2 ∧ t + 2 ≤ 5 :=
    fun t ht => ⟨le_rfl, by linarith [ht.1], by linarith [ht.2]⟩
  have h2_mem : ∀ t ∈ Ioc (1 : ℝ) 3, ∀ v ∈ Ioo (3 : ℝ) 5,
      v ≠ 3 → v ≠ t + 2 → ((v, t) ∈ S ↔ 3 ≤ v ∧ v ≤ t + 2) := by
    intro t _ v hv _ _
    simp only [S, mem_ofPred_eq, hv.1.le, true_and]
    constructor <;> intro h <;> linarith
  have hswap := fubini_interval_swap (by norm_num : (3 : ℝ) ≤ 5) (by norm_num : (1 : ℝ) ≤ 3)
    hF_int h1_bounds h1_mem h2_bounds h2_mem
  have hint_inner : IntervalIntegrable
      (fun v => ∫ t in (v - 2)..3, G (v, t) * H t) volume 3 5 :=
    fubini_interval_integrable_left (by norm_num) hF_int h1_bounds h1_mem
  have hint_first : IntervalIntegrable
      (fun v : ℝ => h 4 * (Real.log (4 / (v - 1)) / v)) volume 3 5 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)]
    refine continuousOn_const.mul (ContinuousOn.div ?_ continuousOn_id
      (fun v hv => (by linarith [hv.1] : v ≠ 0)))
    exact ContinuousOn.log
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        fun v hv => (by linarith [hv.1] : v - 1 ≠ 0))
      fun v hv => (div_pos (by norm_num) (by linarith [hv.1])).ne'
  have hint_Hv : IntervalIntegrable (fun v : ℝ => H v / v) volume 3 5 := by
    have h1 := cs6_intervalIntegrable_antitone_mul_continuousOn (g := fun v => 1 / v)
      (by norm_num : (3 : ℝ) ≤ 5)
      (hH_anti.mono (Icc_subset_Icc (by norm_num) le_rfl))
      (continuousOn_const.div continuousOn_id fun v hv => (by linarith [hv.1] : v ≠ 0))
    exact h1.congr (fun v _ => by ring)
  have hmono : ∫ v in (3 : ℝ)..5,
        (h 4 * (Real.log (4 / (v - 1)) / v) + ∫ t in (v - 2)..3, G (v, t) * H t) ≤
      ∫ v in (3 : ℝ)..5, H v / v := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hint_first.add hint_inner) hint_Hv ?_
    intro v hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have h64 := lemma_6_4 hH_nn hH_anti hh_anti hP2_h hP2_H hv.1 hv.2
    have hrew : ∫ t in (v - 2)..3, G (v, t) * H t =
        (1 / v) * ∫ t in (1 : ℝ)..3,
          H t * (indIccFn (v - 2) 3 t / t * Real.log ((t + 1) / (v - 1))) := by
      rw [← integral_indIccFn_mul (by linarith [hv.1] : (1 : ℝ) ≤ v - 2)
        (by linarith [hv.2] : v - 2 ≤ 3) le_rfl (fun t => G (v, t) * H t),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [G]
      rw [← div_div]
      ring
    rw [hrew]
    have hdiv := div_le_div_of_nonneg_right h64 hv_pos.le
    linarith [show (h 4 * Real.log (4 / (v - 1)) +
        ∫ t in (1 : ℝ)..3, H t * (indIccFn (v - 2) 3 t / t * Real.log ((t + 1) / (v - 1)))) / v =
      h 4 * (Real.log (4 / (v - 1)) / v) +
        (1 / v) * ∫ t in (1 : ℝ)..3,
          H t * (indIccFn (v - 2) 3 t / t * Real.log ((t + 1) / (v - 1))) by ring]
  rw [intervalIntegral.integral_add hint_first hint_inner,
    intervalIntegral.integral_const_mul, hswap] at hmono
  have hRHS_swap : ∫ t in (1 : ℝ)..3, ∫ v in (3 : ℝ)..(t + 2), G (v, t) * H t =
      ∫ t in (1 : ℝ)..3, H t * (sigmaFn 3 (t + 2) (t + 1) / t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hrew : (fun v => G (v, t) * H t) =
        fun v => (H t / t) * (Real.log ((t + 1) / (v - 1)) / v) := by
      ext v; dsimp only [G]; rw [← div_div]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    unfold sigmaFn
    ring
  rw [hRHS_swap] at hmono
  have hcomb : h 4 * sigmaFn 3 5 4 + ∫ t in (1 : ℝ)..3, H t * (sigmaFn 3 (t + 2) (t + 1) / t) ≤
      h 4 := by
    unfold sigmaFn
    exact hmono.trans hstep1
  have hden_pos : 0 < 1 - sigmaFn 3 5 4 := sub_pos.mpr sigmaFn_3_5_4_lt_one
  have hrew0 : ∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t) =
      (1 / (1 - sigmaFn 3 5 4)) * ∫ t in (1 : ℝ)..3, H t * (sigmaFn 3 (t + 2) (t + 1) / t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold sigma0Fn
    ring
  rw [hrew0, one_div_mul_eq_div, div_le_iff₀ hden_pos]
  linarith

/-- Wu (2004) Lemma 6.1 eq. (6.2) for `3 ≤ s' ≤ 5`. -/
theorem lemma_6_1_2 {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {s' : ℝ} (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5) :
    ∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
      indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1))) ≤ H s' := by
  have h64 := lemma_6_4 hH_nn hH_anti hh_anti hP2_h hP2_H hs'3 hs'5
  have h61 := lemma_6_1_1 hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
  have hlog_nn : 0 ≤ Real.log (4 / (s' - 1)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by linarith)]
    linarith
  have hint1 : IntervalIntegrable
      (fun t => H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)))) volume 1 3 := by
    refine cs6_intervalIntegrable_antitone_mul_continuousOn (by norm_num)
      (hH_anti.mono (Icc_subset_Icc le_rfl (by norm_num))) ?_
    exact (continuousOn_sigma0Fn.div continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0)).mul
      continuousOn_const
  have hint2 : IntervalIntegrable
      (fun t => H t * (indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) volume 1 3 := by
    have hbase : IntervalIntegrable
        (fun t => H t * (Real.log ((t + 1) / (s' - 1)) / t)) volume (s' - 2) 3 := by
      refine cs6_intervalIntegrable_antitone_mul_continuousOn (by linarith)
        (hH_anti.mono (Icc_subset_Icc (by linarith) (by norm_num))) ?_
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (by linarith [ht.1] : t ≠ 0))
      exact ContinuousOn.log ((continuousOn_id.add continuousOn_const).div_const (s' - 1))
        fun t ht => (div_pos (by linarith [ht.1]) (by linarith)).ne'
    have hind := intervalIntegrable_indIccFn_mul (by linarith : (1 : ℝ) ≤ s' - 2)
      (by linarith) le_rfl hbase
    exact hind.congr fun t _ => by ring
  have hsplit : ∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
        indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1))) =
      Real.log (4 / (s' - 1)) * (∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t)) +
        ∫ t in (1 : ℝ)..3, H t * (indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1))) := by
    have hcongr : (fun t => H t * (sigma0Fn t / t * Real.log (4 / (s' - 1)) +
          indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1)))) =
        fun t => H t * (sigma0Fn t / t * Real.log (4 / (s' - 1))) +
          H t * (indIccFn (s' - 2) 3 t / t * Real.log ((t + 1) / (s' - 1))) := by
      ext t; ring
    rw [hcongr, intervalIntegral.integral_add hint1 hint2]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left h61 hlog_nn
  linarith

/-- Wu (2004) Lemma 6.1 eq. (6.3) for `0 < a < b < 1`, `2 ≤ a * c`, `b * c ≤ 4`. -/
theorem lemma_6_1_3 {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hac : 2 ≤ a * c) (hbc : b * c ≤ 4) :
    Real.log ((b - a * b) / (a - a * b)) *
        (∫ t in (1 : ℝ)..3, H t * ((sigma0Fn t + indIccFn (b * c - 1) 3 t) / t)) +
      ∫ t in (1 : ℝ)..3, H t * (indIccFn (a * c - 1) (b * c - 1) t / t *
        Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))) ≤
      ∫ t in a..b, h (c * t) / (t * (1 - t)) := by
  have hc_pos : 0 < c := by nlinarith
  have hac_lt_bc : a * c < b * c := mul_lt_mul_of_pos_right hab hc_pos
  have hbc_lt_c : b * c < c := by nlinarith
  have hsubst : ∫ t in a..b, h (c * t) / (t * (1 - t)) =
      ∫ u in (a * c)..(b * c), c * h u / (u * (c - u)) := by
    have hrew : (fun t => h (c * t) / (t * (1 - t))) =
        fun t => c * (fun u => c * h u / (u * (c - u))) (c * t) := by
      ext t
      have hcne : c ≠ 0 := hc_pos.ne'
      grind
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => c * h u / (u * (c - u))) hc_pos.ne',
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_comm c a, mul_comm c b]
  rw [hsubst]
  let S : Set (ℝ × ℝ) := { z | z.1 - 1 ≤ z.2 }
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
  let G : ℝ × ℝ → ℝ := fun z => c / (z.1 * (c - z.1) * z.2)
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Ioc (a * c) (b * c))).prod (volume.restrict (Ioc (a * c - 1) 3))) := by
    refine Measurable.aestronglyMeasurable ?_
    exact measurable_const.div ((measurable_fst.mul (measurable_const.sub measurable_fst)).mul
      measurable_snd)
  have hc1mb : 0 < c * (1 - b) := mul_pos hc_pos (by linarith)
  have hF_int : Integrable (S.indicator (fun z => G z * H z.2))
      ((volume.restrict (Ioc (a * c) (b * c))).prod (volume.restrict (Ioc (a * c - 1) 3))) := by
    refine integrable_indicator_mul_antitone (by linarith : a * c - 1 ≤ 3) hS hG_meas
      (hH_anti.mono (Icc_subset_Icc (by linarith) (by norm_num)))
      (c / (2 * (c * (1 - b)))) (by positivity) ?_
    intro z hz
    have hz1_lo : 2 < z.1 := lt_of_le_of_lt hac hz.2.1.1
    have hz1_hi : z.1 ≤ b * c := hz.2.1.2
    have hz2_lo : 1 < z.2 := lt_of_le_of_lt (by linarith) hz.2.2.1
    have hcmu : c * (1 - b) ≤ c - z.1 := by nlinarith
    have hden_ge : 2 * (c * (1 - b)) ≤ z.1 * (c - z.1) * z.2 := by
      have h1 : 2 * (c * (1 - b)) ≤ z.1 * (c - z.1) :=
        mul_le_mul hz1_lo.le hcmu hc1mb.le (by linarith)
      have h2 : z.1 * (c - z.1) * 1 ≤ z.1 * (c - z.1) * z.2 :=
        mul_le_mul_of_nonneg_left hz2_lo.le (mul_nonneg (by linarith) (by linarith))
      linarith
    have hden_pos : 0 < z.1 * (c - z.1) * z.2 := lt_of_lt_of_le (by positivity) hden_ge
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hc_pos hden_pos)]
    exact div_le_div_of_nonneg_left hc_pos.le (by positivity) hden_ge
  have h1_bounds : ∀ u ∈ Ioc (a * c) (b * c),
      a * c - 1 ≤ u - 1 ∧ u - 1 ≤ 3 ∧ (3 : ℝ) ≤ 3 :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2], le_rfl⟩
  have h1_mem : ∀ u ∈ Ioc (a * c) (b * c), ∀ t ∈ Ioo (a * c - 1) 3,
      t ≠ u - 1 → t ≠ 3 → ((u, t) ∈ S ↔ u - 1 ≤ t ∧ t ≤ 3) :=
    fun _ _ _ ht _ _ => by simp only [S, mem_ofPred_eq, ht.2.le, and_true]
  have h2_bounds : ∀ t ∈ Ioc (a * c - 1) 3,
      a * c ≤ a * c ∧ a * c ≤ min (b * c) (t + 1) ∧ min (b * c) (t + 1) ≤ b * c :=
    fun t ht => ⟨le_rfl, le_min hac_lt_bc.le (by linarith [ht.1]), min_le_left _ _⟩
  have h2_mem : ∀ t ∈ Ioc (a * c - 1) 3, ∀ u ∈ Ioo (a * c) (b * c),
      u ≠ a * c → u ≠ min (b * c) (t + 1) →
      ((u, t) ∈ S ↔ a * c ≤ u ∧ u ≤ min (b * c) (t + 1)) := by
    intro t _ u hu _ _
    simp only [S, mem_ofPred_eq, hu.1.le, true_and, le_min_iff, hu.2.le]
    constructor <;> intro h <;> linarith
  have hswap := fubini_interval_swap hac_lt_bc.le (by linarith : a * c - 1 ≤ 3)
    hF_int h1_bounds h1_mem h2_bounds h2_mem
  have hint_inner : IntervalIntegrable
      (fun u => ∫ t in (u - 1)..3, G (u, t) * H t) volume (a * c) (b * c) :=
    fubini_interval_integrable_left hac_lt_bc.le hF_int h1_bounds h1_mem
  have hint_first : IntervalIntegrable
      (fun u : ℝ => h 4 * (c / (u * (c - u)))) volume (a * c) (b * c) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hac_lt_bc.le]
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) fun u hu => ?_)
    exact mul_ne_zero (by linarith [hu.1] : u ≠ 0) (by linarith [hu.2] : c - u ≠ 0)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ => c * h u / (u * (c - u))) volume (a * c) (b * c) := by
    have h1 := cs6_intervalIntegrable_antitone_mul_continuousOn
      (g := fun u => c / (u * (c - u))) hac_lt_bc.le
      (hh_anti.mono (Icc_subset_Icc hac (by linarith)))
      (continuousOn_const.div
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) fun u hu =>
          mul_ne_zero (by linarith [hu.1] : u ≠ 0) (by linarith [hu.2] : c - u ≠ 0))
    exact h1.congr fun u _ => by ring
  have hmono : ∫ u in (a * c)..(b * c),
        (h 4 * (c / (u * (c - u))) + ∫ t in (u - 1)..3, G (u, t) * H t) ≤
      ∫ u in (a * c)..(b * c), c * h u / (u * (c - u)) := by
    refine intervalIntegral.integral_mono_on hac_lt_bc.le (hint_first.add hint_inner) hint_rhs ?_
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hcmu_pos : 0 < c - u := by linarith [hu.2]
    have hP2 := hP2_h u 4 (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num)
    norm_num at hP2
    have hrew : ∫ t in (u - 1)..3, G (u, t) * H t =
        (c / (u * (c - u))) * ∫ t in (u - 1)..3, H t / t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [G]
      rw [← div_div]
      ring
    rw [hrew]
    have hfac_nn : 0 ≤ c / (u * (c - u)) := div_nonneg hc_pos.le (mul_pos hu_pos hcmu_pos).le
    have hmul := mul_le_mul_of_nonneg_left hP2 hfac_nn
    linarith [show c / (u * (c - u)) * h u = c * h u / (u * (c - u)) by ring]
  rw [intervalIntegral.integral_add hint_first hint_inner, hswap] at hmono
  have hlog_const_eval : ∫ u in (a * c)..(b * c), c / (u * (c - u)) =
      Real.log ((b - a * b) / (a - a * b)) := by
    have hrew : (fun u => c / (u * (c - u))) = fun u => c * (1 / (u * (c - 1 * u))) := by
      ext u; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_inv_mul_sub_mul hc_pos one_pos (by linarith) hac_lt_bc.le (by linarith)]
    have hratio : b * c * (c - 1 * (a * c)) / (a * c * (c - 1 * (b * c))) =
        (b - a * b) / (a - a * b) := by
      have hcne : c ≠ 0 := hc_pos.ne'
      have hane : a ≠ 0 := ha.ne'
      have h1mb : 1 - b ≠ 0 := by linarith
      have habne : a - a * b ≠ 0 := by nlinarith
      grind
    rw [hratio, ← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul]
  have hfirst_val : ∫ u in (a * c)..(b * c), h 4 * (c / (u * (c - u))) =
      h 4 * Real.log ((b - a * b) / (a - a * b)) := by
    rw [intervalIntegral.integral_const_mul, hlog_const_eval]
  have hpart1_eq : EqOn (fun t => ∫ u in (a * c)..(min (b * c) (t + 1)), G (u, t) * H t)
      (fun t => H t * (1 / t * Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))))
      (uIcc (a * c - 1) (b * c - 1)) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le (by linarith : a * c - 1 ≤ b * c - 1)] at ht
    have hmin : min (b * c) (t + 1) = t + 1 := min_eq_right (by linarith [ht.2])
    rw [hmin]
    have hrew : (fun u => G (u, t) * H t) =
        fun u => (c * H t / t) * (1 / (u * (c - 1 * u))) := by
      ext u; dsimp only [G]; rw [← div_div]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      integral_inv_mul_sub_mul hc_pos one_pos (by linarith) (by linarith [ht.1])
        (by linarith [ht.2])]
    have hratio : (t + 1) * (c - 1 * (a * c)) / (a * c * (c - 1 * (t + 1))) =
        (1 - a) * (t + 1) / (a * (c - 1 - t)) := by
      have hcne : c ≠ 0 := hc_pos.ne'
      have hane : a ≠ 0 := ha.ne'
      have hc1mt : c - 1 - t ≠ 0 := by linarith [ht.2]
      grind
    rw [hratio]
    have hcne : c ≠ 0 := hc_pos.ne'
    have htne : t ≠ 0 := by linarith [ht.1]
    grind
  have hpart2_eq : EqOn (fun t => ∫ u in (a * c)..(min (b * c) (t + 1)), G (u, t) * H t)
      (fun t => Real.log ((b - a * b) / (a - a * b)) * (H t / t))
      (uIcc (b * c - 1) 3) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le (by linarith : b * c - 1 ≤ 3)] at ht
    have hmin : min (b * c) (t + 1) = b * c := min_eq_left (by linarith [ht.1])
    rw [hmin]
    have hrew : (fun u => G (u, t) * H t) = fun u => (H t / t) * (c / (u * (c - u))) := by
      ext u; dsimp only [G]; rw [← div_div]; ring
    rw [hrew, intervalIntegral.integral_const_mul, hlog_const_eval]
    ring
  have hint_part1 : IntervalIntegrable
      (fun t => H t * (1 / t * Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))))
      volume (a * c - 1) (b * c - 1) := by
    refine cs6_intervalIntegrable_antitone_mul_continuousOn (by linarith)
      (hH_anti.mono (Icc_subset_Icc (by linarith) (by linarith))) ?_
    have hdiv_cont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Icc (a * c - 1) (b * c - 1)) :=
      continuousOn_const.div continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0)
    refine hdiv_cont.mul ?_
    refine ContinuousOn.log ?_ ?_
    · refine (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).div
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_const).sub continuousOn_id))
        fun t ht => ?_
      exact mul_ne_zero ha.ne' (by linarith [ht.2] : c - 1 - t ≠ 0)
    · intro t ht
      have hnum : 0 < (1 - a) * (t + 1) := mul_pos (by linarith) (by linarith [ht.1])
      have hden : 0 < a * (c - 1 - t) := mul_pos ha (by linarith [ht.2])
      exact (div_pos hnum hden).ne'
  have hint_part2 : IntervalIntegrable
      (fun t => Real.log ((b - a * b) / (a - a * b)) * (H t / t)) volume (b * c - 1) 3 := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn (g := fun t => 1 / t)
      (by linarith : b * c - 1 ≤ 3)
      (hH_anti.mono (Icc_subset_Icc (by linarith) (by norm_num)))
      (continuousOn_const.div continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0))
    exact (hbase.const_mul _).congr fun t _ => by ring
  have hswap_split : ∫ t in (a * c - 1)..3,
        ∫ u in (a * c)..(min (b * c) (t + 1)), G (u, t) * H t =
      (∫ t in (a * c - 1)..(b * c - 1),
        H t * (1 / t * Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t))))) +
      ∫ t in (b * c - 1)..3, Real.log ((b - a * b) / (a - a * b)) * (H t / t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_part1.congr (hpart1_eq.symm.mono uIoc_subset_uIcc))
      (hint_part2.congr (hpart2_eq.symm.mono uIoc_subset_uIcc)),
      intervalIntegral.integral_congr hpart1_eq, intervalIntegral.integral_congr hpart2_eq]
  rw [hfirst_val, hswap_split] at hmono
  have hlog_nn : 0 ≤ Real.log ((b - a * b) / (a - a * b)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by nlinarith : 0 < a - a * b)]
    linarith
  have h61 := lemma_6_1_1 hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H
  have h61_mul := mul_le_mul_of_nonneg_left h61 hlog_nn
  have h1_ext : ∫ t in (1 : ℝ)..3, H t * (indIccFn (a * c - 1) (b * c - 1) t / t *
        Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))) =
      ∫ t in (a * c - 1)..(b * c - 1),
        H t * (1 / t * Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))) := by
    rw [← integral_indIccFn_mul (by linarith : (1 : ℝ) ≤ a * c - 1)
      (by linarith) (by linarith : b * c - 1 ≤ 3)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have h2_ext : ∫ t in (1 : ℝ)..3, H t * (indIccFn (b * c - 1) 3 t / t) =
      ∫ t in (b * c - 1)..3, H t / t := by
    rw [← integral_indIccFn_mul (by linarith : (1 : ℝ) ≤ b * c - 1)
      (by linarith : b * c - 1 ≤ 3) le_rfl]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hint_sig : IntervalIntegrable (fun t => H t * (sigma0Fn t / t)) volume 1 3 := by
    refine cs6_intervalIntegrable_antitone_mul_continuousOn (by norm_num)
      (hH_anti.mono (Icc_subset_Icc le_rfl (by norm_num))) ?_
    exact continuousOn_sigma0Fn.div continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0)
  have hint_ind : IntervalIntegrable (fun t => H t * (indIccFn (b * c - 1) 3 t / t)) volume 1 3 := by
    have hbase := cs6_intervalIntegrable_antitone_mul_continuousOn (g := fun t => 1 / t)
      (by linarith : b * c - 1 ≤ 3)
      (hH_anti.mono (Icc_subset_Icc (by linarith) (by norm_num)))
      (continuousOn_const.div continuousOn_id fun t ht => (by linarith [ht.1] : t ≠ 0))
    have hind := intervalIntegrable_indIccFn_mul (by linarith : (1 : ℝ) ≤ b * c - 1)
      (by linarith) le_rfl hbase
    exact hind.congr fun t _ => by ring
  have hcomb_int : ∫ t in (1 : ℝ)..3, H t * ((sigma0Fn t + indIccFn (b * c - 1) 3 t) / t) =
      (∫ t in (1 : ℝ)..3, H t * (sigma0Fn t / t)) +
        ∫ t in (1 : ℝ)..3, H t * (indIccFn (b * c - 1) 3 t / t) := by
    have hcongr : (fun t => H t * ((sigma0Fn t + indIccFn (b * c - 1) 3 t) / t)) =
        fun t => H t * (sigma0Fn t / t) + H t * (indIccFn (b * c - 1) 3 t / t) := by
      ext t; ring
    rw [hcongr, intervalIntegral.integral_add hint_sig hint_ind]
  rw [hcomb_int, h1_ext, h2_ext]
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Non-strict version of Wu (2004) Lemma 6.1 eq. (6.3) allowing `a = b`. -/
lemma lemma_6_1_3_le {H h : ℝ → ℝ}
    (hH_nn : ∀ t ∈ Icc (1 : ℝ) 5, 0 ≤ H t)
    (hh_nn : ∀ t ∈ Icc (1 : ℝ) 6, 0 ≤ h t)
    (hH_anti : AntitoneOn H (Icc 1 5))
    (hh_anti : AntitoneOn h (Icc 2 5))
    (hP2_h : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 6 →
      h s' + ∫ t in (s - 1)..(s' - 1), H t / t ≤ h s)
    (hP2_H : ∀ s s', 2 ≤ s → s ≤ s' → s' ≤ 5 →
      H s' + ∫ t in (s - 1)..(s' - 1), h t / t ≤ H s)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hac : 2 ≤ a * c) (hbc : b * c ≤ 4) :
    Real.log ((b - a * b) / (a - a * b)) *
        (∫ t in (1 : ℝ)..3, H t * ((sigma0Fn t + indIccFn (b * c - 1) 3 t) / t)) +
      ∫ t in (1 : ℝ)..3, H t * (indIccFn (a * c - 1) (b * c - 1) t / t *
        Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))) ≤
      ∫ t in a..b, h (c * t) / (t * (1 - t)) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact lemma_6_1_3 hH_nn hh_nn hH_anti hh_anti hP2_h hP2_H ha hlt hb hac hbc
  · have hden : a - a * a ≠ 0 := by nlinarith
    rw [div_self hden, Real.log_one, zero_mul, zero_add, intervalIntegral.integral_same]
    have hzero : ∫ t in (1 : ℝ)..3, H t * (indIccFn (a * c - 1) (a * c - 1) t / t *
          Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))) = 0 := by
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a * c - 1 := by
        rw [ae_iff]; simp [measure_singleton]
      have hcongr : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (1 : ℝ) 3 →
          H t * (indIccFn (a * c - 1) (a * c - 1) t / t *
            Real.log ((1 - a) * (t + 1) / (a * (c - 1 - t)))) = 0 := by
        filter_upwards [hne] with t ht _
        have hnot : ¬ (a * c - 1 ≤ t ∧ t ≤ a * c - 1) := fun h => ht (le_antisymm h.2 h.1)
        simp only [indIccFn, hnot, ↓reduceIte, zero_div, zero_mul, mul_zero]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_zero]
    linarith

end Chen1978

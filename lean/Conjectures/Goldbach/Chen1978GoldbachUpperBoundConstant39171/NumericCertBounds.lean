import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.NumericCertAux

open scoped BigOperators Classical
open MeasureTheory intervalIntegral Chen1978.CertAux

namespace Chen1978

/-!
# Numerical Certification for Wu (2004) §7 Functional Inequality

Defines the exact closed-form Wu (2004) §7 objects (`C_om`, `int_tu_ord`,
`int_uv_ord`, `int_tuv_ord`, `vol_I2_3`, `vol_I2_456`, `Psi1_cf`, `Psi2_cf`,
`sigma_fn`, `sigma0_fn`, `indIcc`, `Xi1_fn`, `Xi2_fn`, `sGrid`, `sNode`,
`PsiRow`, `XiRow`) and proves `XiRow_nonneg`, `XiRow_intervalIntegrable`,
`sigma_354_lt_one`, and `H_22_ge_cert`.
-/

/-! ## Section 1: Exact Closed-Form Wu (2004) §7 Definitions -/

noncomputable def C_om : ℝ := 575 / 1000

noncomputable def int_tu_ord (a b : ℝ) : ℝ :=
  1 / a - (Real.log (b / a) + 1) / b

noncomputable def int_uv_ord (a b : ℝ) : ℝ :=
  (Real.log (b / a) - 1) / a + 1 / b

noncomputable def int_tuv_ord (a b : ℝ) : ℝ :=
  (Real.log (b / a) * (1 - (Real.log (b / a) + 1) / (b / a)) -
    (2 - ((Real.log (b / a)) ^ 2 + 2 * Real.log (b / a) + 2) / (b / a))) / a

noncomputable def vol_I2_3 (s s' κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  let a₀ := 1 / s'
  let a₁ := 1 / κ₁
  let a₂ := 1 / κ₂
  let a₃ := 1 / κ₃
  let a₄ := 1 / s
  int_tuv_ord a₁ a₃ + int_tu_ord a₁ a₂ * Real.log (a₄ / a₂) +
    Real.log (a₂ / a₁) * int_uv_ord a₂ a₃ + int_tu_ord a₀ a₁ * Real.log (a₄ / a₃) +
    Real.log (a₁ / a₀) * (1 / a₁ - 1 / a₂) * Real.log (a₄ / a₂) +
    Real.log (a₁ / a₀) * int_uv_ord a₂ a₄ +
    Real.log (a₂ / a₁) * (1 / a₂ - 1 / a₃) * Real.log (a₄ / a₃)

noncomputable def vol_I2_456 (s s' κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  let _ := s'
  let a₁ := 1 / κ₁
  let a₂ := 1 / κ₂
  let a₃ := 1 / κ₃
  let a₄ := 1 / s
  2 * ((1 / a₂) * (Real.log (a₃ / a₂)) ^ 4 / 24 +
      (1 / a₂) * (Real.log (a₃ / a₂)) ^ 3 / 6 * Real.log (a₄ / a₃) +
      (1 / a₃) * ((Real.log (a₃ / a₂)) ^ 2 / 2) * ((Real.log (a₄ / a₃)) ^ 2 / 2) +
      (1 / a₃) * Real.log (a₂ / a₁) * ((Real.log (a₄ / a₃)) ^ 3 / 6) +
      (1 / a₃) * Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 4 / 24) +
      (1 / a₃) * ((Real.log (a₄ / a₃)) ^ 6 / 720)) +
    2 * (Real.log (a₃ / a₂) * ((Real.log (a₄ / a₃)) ^ 3 / 6) * (1 / a₃) +
      ((Real.log (a₄ / a₃)) ^ 5 / 120) * (1 / a₃))

noncomputable def Psi1_cf (s s' : ℝ) : ℝ :=
  -(∫ t in (2 : ℝ)..(s' - 1), Real.log (t - 1) / t) +
    (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) -
    C_om * int_tuv_ord (1 / s') (1 / s)

noncomputable def Psi2_cf (s s' κ₁ κ₂ κ₃ : ℝ) : ℝ :=
  -(2 / 5) * (∫ t in (2 : ℝ)..(s' - 1), Real.log (t - 1) / t) -
    (2 / 5) * (∫ t in (2 : ℝ)..(κ₁ - 1), Real.log (t - 1) / t) -
    (1 / 5) * (∫ t in (2 : ℝ)..(κ₂ - 1), Real.log (t - 1) / t) +
    (1 / 5) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) +
    (1 / 5) * (∫ t in (1 - 1 / κ₃)..(1 - 1 / κ₁), Real.log (κ₁ * t - 1) / (t * (1 - t))) -
    (2 / 5) * (C_om * vol_I2_3 s s' κ₁ κ₂ κ₃ + vol_I2_456 s s' κ₁ κ₂ κ₃)

noncomputable def sigma_fn (a b c : ℝ) : ℝ :=
  ∫ t in a..b, Real.log (c / (t - 1)) / t

noncomputable def sigma0_fn (t : ℝ) : ℝ :=
  sigma_fn 3 (t + 2) (t + 1) / (1 - sigma_fn 3 5 4)

noncomputable def indIcc (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then 1 else 0

noncomputable def Xi1_fn (s s' t : ℝ) : ℝ :=
  let α₂ := s' - 2
  let α₃ := s' - s' / s - 1
  sigma0_fn t / (2 * t) * Real.log (16 / ((s - 1) * (s' - 1))) +
    indIcc α₂ 3 t / (2 * t) * Real.log ((t + 1) ^ 2 / ((s - 1) * (s' - 1))) +
    indIcc α₃ α₂ t / (2 * t) * Real.log ((t + 1) / ((s - 1) * (s' - 1 - t)))

noncomputable def Xi2_fn (s s' κ₁ κ₂ κ₃ t : ℝ) : ℝ :=
  let α₁ := κ₁ - 2
  let α₂ := s' - 2
  let α₃ := s' - s' / s - 1
  let α₅ := s' - s' / κ₃ - 1
  let α₆ := s' - 2 * s' / κ₂
  let α₇ := s' - s' / κ₁ - s' / κ₃
  let α₈ := s' - s' / κ₁ - s' / κ₂
  let α₉ := κ₁ - κ₁ / κ₂ - 1
  sigma0_fn t / (5 * t) *
      Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) +
    indIcc α₂ 3 t / (5 * t) *
      Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) +
    indIcc α₉ α₁ t / (5 * t) * Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) +
    indIcc α₅ α₂ t / (5 * t) * Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))) +
    indIcc α₃ α₂ t / (5 * t) * Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) +
    indIcc α₁ α₂ t / (5 * t) * Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) +
    indIcc α₇ α₅ t / (5 * t * (1 - t / s')) *
      Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) +
    indIcc α₅ α₈ t / (5 * t * (1 - t / s')) *
      Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) +
    indIcc α₆ α₈ t / (5 * t * (1 - t / s')) *
      Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) +
    indIcc α₈ α₂ t / (5 * t * (1 - t / s')) * Real.log (s' - 1 - t)

noncomputable def sGrid : ℕ → ℝ
  | 0 => 1
  | 1 => 22 / 10
  | 2 => 23 / 10
  | 3 => 24 / 10
  | 4 => 25 / 10
  | 5 => 26 / 10
  | 6 => 27 / 10
  | 7 => 28 / 10
  | 8 => 29 / 10
  | _ => 3

noncomputable def sNode (i : Fin 9) : ℝ := sGrid (i.val + 1)

noncomputable def PsiRow : Fin 9 → ℝ
  | ⟨0, _⟩ => Psi2_cf (22 / 10) (454 / 100) (353 / 100) (290 / 100) (244 / 100)
  | ⟨1, _⟩ => Psi2_cf (23 / 10) (450 / 100) (354 / 100) (288 / 100) (243 / 100)
  | ⟨2, _⟩ => Psi2_cf (24 / 10) (446 / 100) (357 / 100) (287 / 100) (240 / 100)
  | ⟨3, _⟩ => Psi2_cf (25 / 10) (412 / 100) (356 / 100) (291 / 100) (250 / 100)
  | ⟨4, _⟩ => Psi1_cf (26 / 10) (358 / 100)
  | ⟨5, _⟩ => Psi1_cf (27 / 10) (347 / 100)
  | ⟨6, _⟩ => Psi1_cf (28 / 10) (334 / 100)
  | ⟨7, _⟩ => Psi1_cf (29 / 10) (319 / 100)
  | ⟨8, _⟩ => 0

noncomputable def XiRow : Fin 9 → ℝ → ℝ
  | ⟨0, _⟩ => Xi2_fn (22 / 10) (454 / 100) (353 / 100) (290 / 100) (244 / 100)
  | ⟨1, _⟩ => Xi2_fn (23 / 10) (450 / 100) (354 / 100) (288 / 100) (243 / 100)
  | ⟨2, _⟩ => Xi2_fn (24 / 10) (446 / 100) (357 / 100) (287 / 100) (240 / 100)
  | ⟨3, _⟩ => Xi2_fn (25 / 10) (412 / 100) (356 / 100) (291 / 100) (250 / 100)
  | ⟨4, _⟩ => Xi1_fn (26 / 10) (358 / 100)
  | ⟨5, _⟩ => Xi1_fn (27 / 10) (347 / 100)
  | ⟨6, _⟩ => Xi1_fn (28 / 10) (334 / 100)
  | ⟨7, _⟩ => Xi1_fn (29 / 10) (319 / 100)
  | ⟨8, _⟩ => Xi1_fn 3 3

/-! ## Section 2: `sigma_fn`, `sigma_354_lt_one`, and `sigma0_fn` Properties -/

private lemma contOn_sub_const (c : ℝ) (s : Set ℝ) : ContinuousOn (fun x : ℝ => x - c) s :=
  continuousOn_id.sub continuousOn_const

lemma contOn_add_const (c : ℝ) (s : Set ℝ) : ContinuousOn (fun x : ℝ => x + c) s :=
  continuousOn_id.add continuousOn_const

lemma contOn_const_sub (c : ℝ) (s : Set ℝ) : ContinuousOn (fun x : ℝ => c - x) s :=
  continuousOn_const.sub continuousOn_id

lemma contOn_const_mul (c : ℝ) (s : Set ℝ) : ContinuousOn (fun x : ℝ => c * x) s :=
  continuousOn_const.mul continuousOn_id

lemma contOn_lin_sub (a b : ℝ) (s : Set ℝ) : ContinuousOn (fun x : ℝ => a - b * x) s :=
  continuousOn_const.sub (continuousOn_const.mul continuousOn_id)

private lemma sigma_fn_eq {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b) (hc : 0 < c) :
    sigma_fn a b c = Real.log c * Real.log (b / a) - ∫ t in a..b, Real.log (t - 1) / t := by
  unfold sigma_fn
  have hcongr : Set.EqOn (fun t : ℝ => Real.log (c / (t - 1)) / t)
      (fun t => Real.log c * (1 / t) - Real.log (t - 1) / t) (Set.uIcc a b) := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    dsimp only
    rw [Real.log_div hc.ne' ht1.ne']
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.log c * (1 / t)) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]
    exact ContinuousOn.mul continuousOn_const
      (ContinuousOn.div continuousOn_const continuousOn_id
        (fun x (hx : x ∈ Set.Icc a b) => ne_of_gt (by linarith [hx.1])))
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.log (t - 1) / t) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]
    exact ContinuousOn.div
      ((contOn_sub_const 1 _).log (fun x (hx : x ∈ Set.Icc a b) => ne_of_gt (by linarith [hx.1])))
      continuousOn_id (fun x (hx : x ∈ Set.Icc a b) => ne_of_gt (by linarith [hx.1]))
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_one_div_t (by linarith) hab]

private def s354Lo : ℤ :=
  ((logPos 4 1).mul (logPos 5 3)).lo - (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨3, 1⟩ ⟨5, 1⟩ 8).hi

private def s354Hi : ℤ :=
  ((logPos 4 1).mul (logPos 5 3)).hi - (intLogAffTLo ⟨1, 1⟩ ⟨-1, 1⟩ ⟨3, 1⟩ ⟨5, 1⟩ 8).lo

private lemma sigma_354_mem : (⟨s354Lo, s354Hi⟩ : Ival).mem (sigma_fn 3 5 4) := by
  rw [sigma_fn_eq (by norm_num) (by norm_num) (by norm_num)]
  have hlog4 : (logPos 4 1).mem (Real.log 4) := by
    simpa using logPos_mem (p := 4) (q := 1) (by decide) (by decide) (by decide) (by decide)
  have hlog53 : (logPos 5 3).mem (Real.log (5 / 3)) := by
    simpa using logPos_mem (p := 5) (q := 3) (by decide) (by decide) (by decide) (by decide)
  have hprod := Ival.mul_mem hlog4 hlog53
  have hok : affTOk ⟨1, 1⟩ ⟨-1, 1⟩ ⟨3, 1⟩ ⟨5, 1⟩ 8 = true := by decide
  have hi_hi := intLogAffTHi_ge hok
  have hi_lo := intLogAffTLo_le hok
  have heq_int : ∫ t in (⟨3, 1⟩ : Q).val..(⟨5, 1⟩ : Q).val,
      Real.log ((⟨1, 1⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / t =
      ∫ t in (3 : ℝ)..5, Real.log (t - 1) / t := by
    simp [Q.val, sub_eq_add_neg]
  rw [heq_int] at hi_hi hi_lo
  constructor
  · simp only [s354Lo, Int.cast_sub, sub_div]; linarith [hprod.1, hi_hi]
  · simp only [s354Hi, Int.cast_sub, sub_div]; linarith [hprod.2, hi_lo]

theorem sigma_354_bounds :
    (171 : ℝ) / 1000 < sigma_fn 3 5 4 ∧ sigma_fn 3 5 4 < 173 / 1000 := by
  have hmem := sigma_354_mem
  have h1 : (171 : ℤ) * (FPScale / 1000) < s354Lo := by decide
  have h2 : s354Hi < 173 * (FPScale / 1000) := by decide
  have hS : (FPScale : ℝ) = 10000000000 := by unfold FPScale; norm_num
  have h1R : (1710000000 : ℝ) < (s354Lo : ℝ) := by
    have : (1710000000 : ℤ) < s354Lo := by unfold FPScale at h1; omega
    exact_mod_cast this
  have h2R : (s354Hi : ℝ) < 1730000000 := by
    have : s354Hi < 1730000000 := by unfold FPScale at h2; omega
    exact_mod_cast this
  have hlo : (171 : ℝ) / 1000 < (s354Lo : ℝ) / (FPScale : ℝ) := by rw [hS]; linarith
  have hhi : (s354Hi : ℝ) / (FPScale : ℝ) < 173 / 1000 := by rw [hS]; linarith
  exact ⟨lt_of_lt_of_le hlo hmem.1, lt_of_le_of_lt hmem.2 hhi⟩

theorem sigma_354_lt_one : sigma_fn 3 5 4 < 1 :=
  lt_trans sigma_354_bounds.2 (by norm_num)

lemma sigma0_fn_nonneg {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3) : 0 ≤ sigma0_fn t := by
  unfold sigma0_fn
  apply div_nonneg
  · unfold sigma_fn
    apply intervalIntegral.integral_nonneg (by linarith [ht.1])
    intro u hu
    have hu1 : 0 < u - 1 := by linarith [hu.1]
    have hge1 : 1 ≤ (t + 1) / (u - 1) := (one_le_div hu1).mpr (by linarith [hu.2])
    exact div_nonneg (Real.log_nonneg hge1) (by linarith [hu.1])
  · linarith [sigma_354_lt_one]

private lemma sigma0_fn_mono : MonotoneOn sigma0_fn (Set.Icc (1 : ℝ) 3) := by
  intro t₁ ht₁ t₂ ht₂ hle
  unfold sigma0_fn
  apply div_le_div_of_nonneg_right _ (by linarith [sigma_354_lt_one])
  unfold sigma_fn
  have hint_sig : ∀ {c u v : ℝ}, 0 < c → 1 < u → u ≤ v →
      IntervalIntegrable (fun x => Real.log (c / (x - 1)) / x) volume u v := by
    intro c u v hc hu huv
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv]
    exact ContinuousOn.div
      ((ContinuousOn.div continuousOn_const (contOn_sub_const 1 _)
          (fun x (hx : x ∈ Set.Icc u v) => ne_of_gt (by linarith [hx.1]))).log
        (fun x (hx : x ∈ Set.Icc u v) => (div_pos hc (by linarith [hx.1])).ne'))
      continuousOn_id (fun x (hx : x ∈ Set.Icc u v) => ne_of_gt (by linarith [hx.1]))
  have hint1 := hint_sig (c := t₁ + 1) (u := 3) (v := t₁ + 2) (by linarith [ht₁.1]) (by norm_num) (by linarith [ht₁.1])
  have hint2a := hint_sig (c := t₂ + 1) (u := 3) (v := t₁ + 2) (by linarith [ht₂.1]) (by norm_num) (by linarith [ht₁.1])
  have hint2b := hint_sig (c := t₂ + 1) (u := t₁ + 2) (v := t₂ + 2) (by linarith [ht₂.1]) (by linarith [ht₁.1]) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint2a hint2b]
  have hpart1 : ∫ u in (3 : ℝ)..(t₁ + 2), Real.log ((t₁ + 1) / (u - 1)) / u ≤
      ∫ u in (3 : ℝ)..(t₁ + 2), Real.log ((t₂ + 1) / (u - 1)) / u := by
    apply intervalIntegral.integral_mono_on (by linarith [ht₁.1]) hint1 hint2a
    intro u hu
    apply div_le_div_of_nonneg_right _ (by linarith [hu.1])
    apply Real.log_le_log (div_pos (by linarith [ht₁.1]) (by linarith [hu.1]))
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [hu.1])
  have hpart2 : 0 ≤ ∫ u in (t₁ + 2)..(t₂ + 2), Real.log ((t₂ + 1) / (u - 1)) / u := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    have hu1 : 0 < u - 1 := by linarith [hu.1, ht₁.1]
    exact div_nonneg (Real.log_nonneg ((one_le_div hu1).mpr (by linarith [hu.2])))
      (by linarith [hu.1, ht₁.1])
  linarith

lemma sigma0_fn_continuousOn : ContinuousOn sigma0_fn (Set.Icc (1 : ℝ) 3) := by
  have heq : Set.EqOn sigma0_fn
      (fun t => (Real.log (t + 1) * Real.log ((t + 2) / 3) -
        ∫ u in (3 : ℝ)..(t + 2), Real.log (u - 1) / u) / (1 - sigma_fn 3 5 4))
      (Set.Icc (1 : ℝ) 3) := by
    intro t ht
    simp only [sigma0_fn]
    rw [sigma_fn_eq (by norm_num) (by linarith [ht.1]) (by linarith [ht.1])]
  apply ContinuousOn.congr _ heq
  have hcont_f : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.Icc 3 5) :=
    ContinuousOn.div
      ((contOn_sub_const 1 _).log (fun x (hx : x ∈ Set.Icc 3 5) => ne_of_gt (by linarith [hx.1])))
      continuousOn_id (fun x (hx : x ∈ Set.Icc 3 5) => ne_of_gt (by linarith [hx.1]))
  have hprim : ContinuousOn (fun x => ∫ u in (3 : ℝ)..x, Real.log (u - 1) / u) (Set.Icc 3 5) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (3 : ℝ)) (b := 5) (μ := volume)
      (by rw [Set.uIcc_of_le (by norm_num)]; exact hcont_f.integrableOn_Icc)
    rwa [Set.uIcc_of_le (by norm_num)] at h
  have hprim_comp : ContinuousOn (fun t : ℝ => ∫ u in (3 : ℝ)..(t + 2), Real.log (u - 1) / u)
      (Set.Icc 1 3) :=
    hprim.comp (contOn_add_const 2 _)
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hlead : ContinuousOn (fun t : ℝ => Real.log (t + 1) * Real.log ((t + 2) / 3)) (Set.Icc 1 3) :=
    ContinuousOn.mul
      ((contOn_add_const 1 _).log (fun x (hx : x ∈ Set.Icc 1 3) => ne_of_gt (by linarith [hx.1])))
      (((contOn_add_const 2 _).div_const 3).log (fun x (hx : x ∈ Set.Icc 1 3) => ne_of_gt (by linarith [hx.1])))
  exact (hlead.sub hprim_comp).div_const (1 - sigma_fn 3 5 4)

/-! ## Section 3: `indIcc` Helpers, `XiRow_nonneg`, and `XiRow_intervalIntegrable` -/

lemma intervalIntegrable_indIcc_mul {α β a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc α β)) :
    IntervalIntegrable (fun t => indIcc α β t * g t) volume a b := by
  have heq : (fun t => indIcc α β t * g t) = (Set.Icc α β).indicator g := by
    ext t; by_cases h : α ≤ t ∧ t ≤ β <;> simp [indIcc, Set.indicator, h]
  rw [heq]
  exact ((integrable_indicator_iff measurableSet_Icc).2 hg.integrableOn_Icc).intervalIntegrable

lemma intervalIntegrable_indIcc_div_mul {α β a b : ℝ} {d g : ℝ → ℝ}
    (hd : ContinuousOn d (Set.Icc α β)) (hd0 : ∀ x ∈ Set.Icc α β, d x ≠ 0)
    (hg : ContinuousOn g (Set.Icc α β)) :
    IntervalIntegrable (fun t => indIcc α β t / d t * g t) volume a b := by
  have heq : (fun t => indIcc α β t / d t * g t) = (fun t => indIcc α β t * (g t / d t)) := by
    ext t; ring
  rw [heq]
  exact intervalIntegrable_indIcc_mul (hg.div hd hd0)

lemma integral_indIcc_mul_eq {α β lo hi : ℝ} {g : ℝ → ℝ} (hlo : lo ≤ hi) :
    ∫ t in lo..hi, indIcc α β t * g t =
      if max lo α ≤ min hi β then ∫ t in (max lo α)..(min hi β), g t else 0 := by
  have heq : (fun t => indIcc α β t * g t) = (Set.Icc α β).indicator g := by
    ext t; by_cases h : α ≤ t ∧ t ≤ β <;> simp [indIcc, Set.indicator, h]
  rw [intervalIntegral.integral_of_le hlo, heq, setIntegral_indicator measurableSet_Icc]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h]
    apply setIntegral_congr_set
    rw [MeasureTheory.ae_eq_set]
    constructor
    · apply MeasureTheory.measure_mono_null _ (MeasureTheory.measure_singleton (max lo α))
      intro x hx
      rcases hx with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hnot⟩
      have hge : max lo α ≤ x := max_le h1.le h3
      have hle : x ≤ min hi β := le_min h2 h4
      have : ¬ max lo α < x := fun hlt => hnot ⟨hlt, hle⟩
      exact Set.mem_singleton_iff.mpr (le_antisymm (le_of_not_gt this) hge)
    · have hempty : Set.Ioc (max lo α) (min hi β) \ (Set.Ioc lo hi ∩ Set.Icc α β) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x ⟨⟨h1, h2⟩, hnot⟩
        exact hnot ⟨⟨lt_of_le_of_lt (le_max_left _ _) h1, h2.trans (min_le_left _ _)⟩,
          ⟨(le_max_right _ _).trans h1.le, h2.trans (min_le_right _ _)⟩⟩
      rw [hempty, measure_empty]
  · have hempty : Set.Ioc lo hi ∩ Set.Icc α β = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact h ((max_le h1.le h3).trans (le_min h2 h4))
    rw [hempty, setIntegral_empty]

private lemma indIcc_div_mul_nonneg {a b t d g : ℝ} (h : a ≤ t → t ≤ b → 0 ≤ g / d) :
    0 ≤ indIcc a b t / d * g := by
  unfold indIcc; split_ifs with ht
  · rw [one_div, inv_mul_eq_div]; exact h ht.1 ht.2
  · simp

private lemma Xi1_fn_nonneg {s s' t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3)
    (hs1 : 1 < s) (hss' : s ≤ s') (hsp3 : 3 ≤ s') (h16 : (s - 1) * (s' - 1) ≤ 16) :
    0 ≤ Xi1_fn s s' t := by
  unfold Xi1_fn
  have ht0 : 0 < t := by linarith [ht.1]
  have hs_pos : 0 < s - 1 := by linarith
  have hsp_pos : 0 < s' - 1 := by linarith
  have h0 : 0 ≤ sigma0_fn t / (2 * t) * Real.log (16 / ((s - 1) * (s' - 1))) :=
    mul_nonneg (div_nonneg (sigma0_fn_nonneg ht) (by linarith))
      (Real.log_nonneg ((one_le_div (mul_pos hs_pos hsp_pos)).mpr h16))
  have h1 : 0 ≤ indIcc (s' - 2) 3 t / (2 * t) * Real.log ((t + 1) ^ 2 / ((s - 1) * (s' - 1))) := by
    apply indIcc_div_mul_nonneg; intro hlo _
    apply div_nonneg _ (by linarith)
    apply Real.log_nonneg ((one_le_div (mul_pos hs_pos hsp_pos)).mpr _)
    have htp : s' - 1 ≤ t + 1 := by linarith
    nlinarith
  have h2 : 0 ≤ indIcc (s' - s' / s - 1) (s' - 2) t / (2 * t) *
      Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) := by
    apply indIcc_div_mul_nonneg; intro hlo hhi
    have hden : 0 < (s - 1) * (s' - 1 - t) := mul_pos hs_pos (by linarith)
    apply div_nonneg _ (by linarith)
    apply Real.log_nonneg ((one_le_div hden).mpr _)
    have hident : (t + 1) - (s - 1) * (s' - 1 - t) = s * (t - (s' - s' / s - 1)) := by
      field_simp [show s ≠ 0 by linarith]; ring
    nlinarith
  linarith

private lemma Xi2_fn_nonneg {s s' κ₁ κ₂ κ₃ t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3)
    (hs1 : 1 < s) (hsk3 : s ≤ κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁) (hk1s : κ₁ < s')
    (hs'3 : 3 < s') (h1024 : (s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1) ≤ 1024)
    (ha8a2 : s' - s' / κ₁ - s' / κ₂ ≤ s' - 2) :
    0 ≤ Xi2_fn s s' κ₁ κ₂ κ₃ t := by
  unfold Xi2_fn
  have ht0 : 0 < t := by linarith [ht.1]
  have hs0 : 0 < s := by linarith
  have hk30 : 0 < κ₃ := by linarith
  have hk20 : 0 < κ₂ := by linarith
  have hk10 : 0 < κ₁ := by linarith
  have hsp0 : 0 < s' := by linarith
  have h5t : 0 < 5 * t := by linarith
  have h1ts : 0 < 1 - t / s' := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith [ht.2]))
  have h5tq : 0 < 5 * t * (1 - t / s') := mul_pos h5t h1ts
  have hs_p : 0 < s - 1 := by linarith
  have hsp_p : 0 < s' - 1 := by linarith
  have hk1_p : 0 < κ₁ - 1 := by linarith
  have hk2_p : 0 < κ₂ - 1 := by linarith
  have hk3_p : 0 < κ₃ - 1 := by linarith
  have hP5_p : 0 < (s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1) := by positivity
  have h0 : 0 ≤ sigma0_fn t / (5 * t) *
      Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) :=
    mul_nonneg (div_nonneg (sigma0_fn_nonneg ht) h5t.le)
      (Real.log_nonneg ((one_le_div hP5_p).mpr h1024))
  have h1 : 0 ≤ indIcc (s' - 2) 3 t / (5 * t) *
      Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1))) := by
    apply indIcc_div_mul_nonneg; intro hlo _
    apply div_nonneg _ h5t.le
    apply Real.log_nonneg ((one_le_div hP5_p).mpr _)
    have htp : s' - 1 ≤ t + 1 := by linarith
    have hle1 : s - 1 ≤ t + 1 := by linarith
    have hle2 : κ₁ - 1 ≤ t + 1 := by linarith
    have hle3 : κ₂ - 1 ≤ t + 1 := by linarith
    have hle4 : κ₃ - 1 ≤ t + 1 := by linarith
    have p1 : (s - 1) * (s' - 1) ≤ (t + 1) * (t + 1) := mul_le_mul hle1 htp hsp_p.le (by linarith)
    have p2 : (s - 1) * (s' - 1) * (κ₁ - 1) ≤ (t + 1) * (t + 1) * (t + 1) :=
      mul_le_mul p1 hle2 hk1_p.le (by positivity)
    have p3 : (s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) ≤ (t + 1) * (t + 1) * (t + 1) * (t + 1) :=
      mul_le_mul p2 hle3 hk2_p.le (by positivity)
    have p4 : (s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1) ≤
        (t + 1) * (t + 1) * (t + 1) * (t + 1) * (t + 1) :=
      mul_le_mul p3 hle4 hk3_p.le (by positivity)
    linarith [show (t + 1) ^ 5 = (t + 1) * (t + 1) * (t + 1) * (t + 1) * (t + 1) by ring]
  have h2 : 0 ≤ indIcc (κ₁ - κ₁ / κ₂ - 1) (κ₁ - 2) t / (5 * t) *
      Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t))) := by
    apply indIcc_div_mul_nonneg; intro hlo hhi
    apply div_nonneg _ h5t.le
    apply Real.log_nonneg ((one_le_div (mul_pos hk2_p (by linarith))).mpr _)
    have hid : (t + 1) - (κ₂ - 1) * (κ₁ - 1 - t) = κ₂ * (t - (κ₁ - κ₁ / κ₂ - 1)) := by
      field_simp [show κ₂ ≠ 0 by linarith]; ring
    have hpos : 0 ≤ κ₂ * (t - (κ₁ - κ₁ / κ₂ - 1)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h3 : 0 ≤ indIcc (s' - s' / κ₃ - 1) (s' - 2) t / (5 * t) *
      Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t))) := by
    apply indIcc_div_mul_nonneg; intro hlo hhi
    apply div_nonneg _ h5t.le
    apply Real.log_nonneg ((one_le_div (mul_pos hk3_p (by linarith))).mpr _)
    have hid : (t + 1) - (κ₃ - 1) * (s' - 1 - t) = κ₃ * (t - (s' - s' / κ₃ - 1)) := by
      field_simp [show κ₃ ≠ 0 by linarith]; ring
    have hpos : 0 ≤ κ₃ * (t - (s' - s' / κ₃ - 1)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h4 : 0 ≤ indIcc (s' - s' / s - 1) (s' - 2) t / (5 * t) *
      Real.log ((t + 1) / ((s - 1) * (s' - 1 - t))) := by
    apply indIcc_div_mul_nonneg; intro hlo hhi
    apply div_nonneg _ h5t.le
    apply Real.log_nonneg ((one_le_div (mul_pos hs_p (by linarith))).mpr _)
    have hid : (t + 1) - (s - 1) * (s' - 1 - t) = s * (t - (s' - s' / s - 1)) := by
      field_simp [show s ≠ 0 by linarith]; ring
    have hpos : 0 ≤ s * (t - (s' - s' / s - 1)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h5 : 0 ≤ indIcc (κ₁ - 2) (s' - 2) t / (5 * t) *
      Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1))) := by
    apply indIcc_div_mul_nonneg; intro hlo _
    apply div_nonneg _ h5t.le
    apply Real.log_nonneg ((one_le_div (mul_pos hk1_p hk2_p)).mpr _)
    have h1 : κ₁ - 1 ≤ t + 1 := by linarith
    have h2 : κ₂ - 1 ≤ t + 1 := by linarith
    have hp := mul_le_mul h1 h2 hk2_p.le (by linarith)
    linarith [show (t + 1) ^ 2 = (t + 1) * (t + 1) by ring]
  have h6 : 0 ≤ indIcc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1) t / (5 * t * (1 - t / s')) *
      Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t))) := by
    apply indIcc_div_mul_nonneg; intro hlo hhi
    have hd3 : 0 < κ₃ * s' - s' - κ₃ * t := by
      have hid : κ₃ * s' - s' - κ₃ * t = κ₃ * ((s' - s' / κ₃ - 1) - t) + κ₃ := by
        field_simp [show κ₃ ≠ 0 by linarith]; ring
      have hpos : 0 ≤ κ₃ * ((s' - s' / κ₃ - 1) - t) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hd1 : 0 < κ₁ * s' - s' - κ₁ * t := by
      have hsub : (κ₁ * s' - s' - κ₁ * t) - (κ₃ * s' - s' - κ₃ * t) = (κ₁ - κ₃) * (s' - t) := by ring
      have hpos : 0 ≤ (κ₁ - κ₃) * (s' - t) := mul_nonneg (by linarith) (by linarith [ht.2])
      linarith
    apply div_nonneg _ h5tq.le
    apply Real.log_nonneg ((one_le_div (mul_pos hd1 hd3)).mpr _)
    have hf1 : κ₁ * s' - s' - κ₁ * t ≤ κ₁ * (s' / κ₃) := by
      have hid : κ₁ * (s' / κ₃) - (κ₁ * s' - s' - κ₁ * t) =
          κ₁ * (t - (s' - s' / κ₁ - s' / κ₃)) := by
        field_simp [show κ₁ ≠ 0 by linarith, show κ₃ ≠ 0 by linarith]; ring
      have hpos : 0 ≤ κ₁ * (t - (s' - s' / κ₁ - s' / κ₃)) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hf3 : κ₃ * s' - s' - κ₃ * t ≤ κ₃ * (s' / κ₁) := by
      have hid : κ₃ * (s' / κ₁) - (κ₃ * s' - s' - κ₃ * t) =
          κ₃ * (t - (s' - s' / κ₁ - s' / κ₃)) := by
        field_simp [show κ₁ ≠ 0 by linarith, show κ₃ ≠ 0 by linarith]; ring
      have hpos : 0 ≤ κ₃ * (t - (s' - s' / κ₁ - s' / κ₃)) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hprod := mul_le_mul hf1 hf3 hd3.le (by positivity)
    have hrhs : κ₁ * (s' / κ₃) * (κ₃ * (s' / κ₁)) = s' ^ 2 := by
      field_simp [show κ₁ ≠ 0 by linarith, show κ₃ ≠ 0 by linarith]
    linarith
  have h7 : 0 ≤ indIcc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂) t / (5 * t * (1 - t / s')) *
      Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t)) := by
    apply indIcc_div_mul_nonneg; intro _ hhi
    have hd1 : 0 < κ₁ * s' - s' - κ₁ * t := by
      have hid : κ₁ * s' - s' - κ₁ * t = κ₁ * ((s' - s' / κ₁ - s' / κ₂) - t) + κ₁ * s' / κ₂ := by
        field_simp [show κ₁ ≠ 0 by linarith, show κ₂ ≠ 0 by linarith]; ring
      have h1 : 0 ≤ κ₁ * ((s' - s' / κ₁ - s' / κ₂) - t) := mul_nonneg (by linarith) (by linarith)
      have hpos : 0 < κ₁ * s' / κ₂ := by positivity
      linarith
    apply div_nonneg _ h5tq.le
    apply Real.log_nonneg ((one_le_div hd1).mpr _)
    have hid : s' * (s' - 1 - t) - (κ₁ * s' - s' - κ₁ * t) = (s' - κ₁) * (s' - t) := by ring
    have hpos : 0 ≤ (s' - κ₁) * (s' - t) := mul_nonneg (by linarith) (by linarith [ht.2])
    linarith
  have h8 : 0 ≤ indIcc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂) t / (5 * t * (1 - t / s')) *
      Real.log (s' / (κ₂ * s' - s' - κ₂ * t)) := by
    apply indIcc_div_mul_nonneg; intro hlo hhi
    have hd2 : 0 < κ₂ * s' - s' - κ₂ * t := by
      have hid : κ₂ * s' - s' - κ₂ * t = κ₂ * ((s' - s' / κ₁ - s' / κ₂) - t) + κ₂ * s' / κ₁ := by
        field_simp [show κ₁ ≠ 0 by linarith, show κ₂ ≠ 0 by linarith]; ring
      have h1 : 0 ≤ κ₂ * ((s' - s' / κ₁ - s' / κ₂) - t) := mul_nonneg (by linarith) (by linarith)
      have hpos : 0 < κ₂ * s' / κ₁ := by positivity
      linarith
    apply div_nonneg _ h5tq.le
    apply Real.log_nonneg ((one_le_div hd2).mpr _)
    have hid : s' - (κ₂ * s' - s' - κ₂ * t) = κ₂ * (t - (s' - 2 * s' / κ₂)) := by
      field_simp [show κ₂ ≠ 0 by linarith]; ring
    have hpos : 0 ≤ κ₂ * (t - (s' - 2 * s' / κ₂)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h9 : 0 ≤ indIcc (s' - s' / κ₁ - s' / κ₂) (s' - 2) t / (5 * t * (1 - t / s')) *
      Real.log (s' - 1 - t) := by
    apply indIcc_div_mul_nonneg; intro _ hhi
    exact div_nonneg (Real.log_nonneg (by linarith)) h5tq.le
  linarith

theorem XiRow_nonneg (i : Fin 9) {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3) : 0 ≤ XiRow i t := by
  fin_cases i
  · exact Xi2_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi2_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi2_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi2_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_nonneg ht (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma Xi1_fn_intervalIntegrable {s s' a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hs1 : 1 < s) (hsp3 : 3 ≤ s') (ha3 : 0 < s' - s' / s - 1) :
    IntervalIntegrable (Xi1_fn s s') volume a b := by
  unfold Xi1_fn
  have hsub : Set.uIcc a b ⊆ Set.Icc (1 : ℝ) 3 := by
    rw [Set.uIcc_of_le hab]; intro t ht; exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  have h0 : IntervalIntegrable
      (fun t => sigma0_fn t / (2 * t) * Real.log (16 / ((s - 1) * (s' - 1)))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.mul
      (ContinuousOn.div (sigma0_fn_continuousOn.mono hsub) (contOn_const_mul 2 _)
        (fun x hx => ne_of_gt (show 0 < 2 * x by have := hsub hx; linarith [this.1])))
      continuousOn_const
  have h1 : IntervalIntegrable
      (fun t => indIcc (s' - 2) 3 t / (2 * t) * Real.log ((t + 1) ^ 2 / ((s - 1) * (s' - 1))))
      volume a b :=
    intervalIntegrable_indIcc_div_mul (contOn_const_mul 2 _)
      (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < 2 * x by linarith [hx.1]))
      ((((contOn_add_const 1 _).pow 2).div_const _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) ^ 2 / ((s - 1) * (s' - 1)) from
          div_pos (pow_pos (by linarith [hx.1]) 2) (mul_pos (by linarith) (by linarith)))))
  have h2 : IntervalIntegrable
      (fun t => indIcc (s' - s' / s - 1) (s' - 2) t / (2 * t) *
        Real.log ((t + 1) / ((s - 1) * (s' - 1 - t)))) volume a b :=
    intervalIntegrable_indIcc_div_mul (contOn_const_mul 2 _)
      (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < 2 * x by linarith [hx.1]))
      ((ContinuousOn.div (contOn_add_const 1 _)
          (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (s - 1) * (s' - 1 - x) from
            mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((s - 1) * (s' - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
  exact (h0.add h1).add h2

private lemma Xi2_fn_intervalIntegrable {s s' κ₁ κ₂ κ₃ a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hs1 : 1 < s) (hsk3 : s ≤ κ₃) (hk32 : κ₃ < κ₂) (hk21 : κ₂ < κ₁) (hk1s : κ₁ < s')
    (hs'3 : 3 < s')
    (ha1 : 0 < κ₁ - 2) (ha6 : 0 < s' - 2 * s' / κ₂) (ha7 : 0 < s' - s' / κ₁ - s' / κ₃)
    (ha9 : 0 < κ₁ - κ₁ / κ₂ - 1) (ha3 : 0 < s' - s' / s - 1) (ha5 : 0 < s' - s' / κ₃ - 1)
    (ha8 : 0 < s' - s' / κ₁ - s' / κ₂) (ha8a2 : s' - s' / κ₁ - s' / κ₂ ≤ s' - 2) :
    IntervalIntegrable (Xi2_fn s s' κ₁ κ₂ κ₃) volume a b := by
  unfold Xi2_fn
  have hs0 : 0 < s := by linarith
  have hk30 : 0 < κ₃ := by linarith
  have hk20 : 0 < κ₂ := by linarith
  have hk10 : 0 < κ₁ := by linarith
  have hsp0 : 0 < s' := by linarith
  have hsub : Set.uIcc a b ⊆ Set.Icc (1 : ℝ) 3 := by
    rw [Set.uIcc_of_le hab]; intro t ht; exact ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hden5t : ∀ {α β : ℝ}, 0 < α → ContinuousOn (fun t : ℝ => 5 * t) (Set.Icc α β) ∧
      ∀ x ∈ Set.Icc α β, 5 * x ≠ 0 := fun hα =>
    ⟨contOn_const_mul 5 _, fun x hx => ne_of_gt (show 0 < 5 * x by linarith [hx.1])⟩
  have hden5tq : ∀ {α β : ℝ}, 0 < α → β < s' →
      ContinuousOn (fun t : ℝ => 5 * t * (1 - t / s')) (Set.Icc α β) ∧
      ∀ x ∈ Set.Icc α β, 5 * x * (1 - x / s') ≠ 0 := fun hα hβ =>
    ⟨(contOn_const_mul 5 _).mul (continuousOn_const.sub (continuousOn_id.div_const s')),
      fun x hx => mul_ne_zero (ne_of_gt (show 0 < 5 * x by linarith [hx.1]))
        (ne_of_gt (sub_pos.mpr ((div_lt_one hsp0).mpr (by linarith [hx.2]))))⟩
  have h0 : IntervalIntegrable
      (fun t => sigma0_fn t / (5 * t) *
        Real.log (1024 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1)))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.mul
      (ContinuousOn.div (sigma0_fn_continuousOn.mono hsub) (contOn_const_mul 5 _)
        (fun x hx => ne_of_gt (show 0 < 5 * x by have := hsub hx; linarith [this.1])))
      continuousOn_const
  have h1 : IntervalIntegrable
      (fun t => indIcc (s' - 2) 3 t / (5 * t) *
        Real.log ((t + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1)))) volume a b := by
    have hP : 0 < (s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1) := by
      have : 0 < s - 1 := by linarith
      have : 0 < s' - 1 := by linarith
      have : 0 < κ₁ - 1 := by linarith
      have : 0 < κ₂ - 1 := by linarith
      have : 0 < κ₃ - 1 := by linarith
      positivity
    exact intervalIntegrable_indIcc_div_mul (hden5t (by linarith)).1 (hden5t (by linarith)).2
      ((((contOn_add_const 1 _).pow 5).div_const _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt
          (show 0 < (x + 1) ^ 5 / ((s - 1) * (s' - 1) * (κ₁ - 1) * (κ₂ - 1) * (κ₃ - 1)) from
            div_pos (pow_pos (by linarith [hx.1]) 5) hP)))
  have h2 : IntervalIntegrable
      (fun t => indIcc (κ₁ - κ₁ / κ₂ - 1) (κ₁ - 2) t / (5 * t) *
        Real.log ((t + 1) / ((κ₂ - 1) * (κ₁ - 1 - t)))) volume a b :=
    intervalIntegrable_indIcc_div_mul (hden5t ha9).1 (hden5t ha9).2
      ((ContinuousOn.div (contOn_add_const 1 _)
          (continuousOn_const.mul (contOn_const_sub (κ₁ - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (κ₂ - 1) * (κ₁ - 1 - x) from
            mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((κ₂ - 1) * (κ₁ - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
  have h3 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₃ - 1) (s' - 2) t / (5 * t) *
        Real.log ((t + 1) / ((κ₃ - 1) * (s' - 1 - t)))) volume a b :=
    intervalIntegrable_indIcc_div_mul (hden5t ha5).1 (hden5t ha5).2
      ((ContinuousOn.div (contOn_add_const 1 _)
          (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (κ₃ - 1) * (s' - 1 - x) from
            mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((κ₃ - 1) * (s' - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
  have h4 : IntervalIntegrable
      (fun t => indIcc (s' - s' / s - 1) (s' - 2) t / (5 * t) *
        Real.log ((t + 1) / ((s - 1) * (s' - 1 - t)))) volume a b :=
    intervalIntegrable_indIcc_div_mul (hden5t ha3).1 (hden5t ha3).2
      ((ContinuousOn.div (contOn_add_const 1 _)
          (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (s - 1) * (s' - 1 - x) from
            mul_pos (by linarith) (by linarith [hx.2])))).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < (x + 1) / ((s - 1) * (s' - 1 - x)) from
          div_pos (by linarith [hx.1]) (mul_pos (by linarith) (by linarith [hx.2])))))
  have h5 : IntervalIntegrable
      (fun t => indIcc (κ₁ - 2) (s' - 2) t / (5 * t) *
        Real.log ((t + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1)))) volume a b :=
    intervalIntegrable_indIcc_div_mul (hden5t ha1).1 (hden5t ha1).2
      ((((contOn_add_const 1 _).pow 2).div_const _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt
          (show 0 < (x + 1) ^ 2 / ((κ₁ - 1) * (κ₂ - 1)) from
            div_pos (pow_pos (by linarith [hx.1]) 2) (mul_pos (by linarith) (by linarith)))))
  have h6 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1) t / (5 * t * (1 - t / s')) *
        Real.log (s' ^ 2 / ((κ₁ * s' - s' - κ₁ * t) * (κ₃ * s' - s' - κ₃ * t)))) volume a b := by
    have hd_pos : ∀ x ∈ Set.Icc (s' - s' / κ₁ - s' / κ₃) (s' - s' / κ₃ - 1),
        0 < (κ₁ * s' - s' - κ₁ * x) * (κ₃ * s' - s' - κ₃ * x) := by
      intro x hx
      have hd3 : 0 < κ₃ * s' - s' - κ₃ * x := by
        have hid : κ₃ * s' - s' - κ₃ * x = κ₃ * ((s' - s' / κ₃ - 1) - x) + κ₃ := by
          field_simp [hk30.ne']; ring
        have hpos : 0 ≤ κ₃ * ((s' - s' / κ₃ - 1) - x) := mul_nonneg hk30.le (by linarith [hx.2])
        linarith
      have hx_lt : x < s' := by have : 0 < s' / κ₃ := div_pos hsp0 hk30; linarith [hx.2]
      have hd1 : 0 < κ₁ * s' - s' - κ₁ * x := by
        have hsub : (κ₁ * s' - s' - κ₁ * x) - (κ₃ * s' - s' - κ₃ * x) = (κ₁ - κ₃) * (s' - x) := by ring
        have hpos : 0 ≤ (κ₁ - κ₃) * (s' - x) := mul_nonneg (by linarith) (by linarith)
        linarith
      exact mul_pos hd1 hd3
    have hβ : s' - s' / κ₃ - 1 < s' := by have : 0 < s' / κ₃ := div_pos hsp0 hk30; linarith
    exact intervalIntegrable_indIcc_div_mul (hden5tq ha7 hβ).1 (hden5tq ha7 hβ).2
      ((ContinuousOn.div continuousOn_const
          ((contOn_lin_sub (κ₁ * s' - s') κ₁ _).mul (contOn_lin_sub (κ₃ * s' - s') κ₃ _))
          (fun x hx => ne_of_gt (hd_pos x hx))).log
        (fun x hx => ne_of_gt (show 0 < s' ^ 2 / ((κ₁ * s' - s' - κ₁ * x) * (κ₃ * s' - s' - κ₃ * x)) from
          div_pos (pow_pos hsp0 2) (hd_pos x hx))))
  have h7 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂) t / (5 * t * (1 - t / s')) *
        Real.log (s' * (s' - 1 - t) / (κ₁ * s' - s' - κ₁ * t))) volume a b := by
    have hd1 : ∀ x ∈ Set.Icc (s' - s' / κ₃ - 1) (s' - s' / κ₁ - s' / κ₂),
        0 < κ₁ * s' - s' - κ₁ * x := by
      intro x hx
      have hid : κ₁ * s' - s' - κ₁ * x = κ₁ * ((s' - s' / κ₁ - s' / κ₂) - x) + κ₁ * s' / κ₂ := by
        field_simp [hk10.ne', hk20.ne']; ring
      have h1 : 0 ≤ κ₁ * ((s' - s' / κ₁ - s' / κ₂) - x) := mul_nonneg hk10.le (by linarith [hx.2])
      have hpos : 0 < κ₁ * s' / κ₂ := div_pos (mul_pos hk10 hsp0) hk20
      linarith
    exact intervalIntegrable_indIcc_div_mul (hden5tq ha5 (by linarith)).1 (hden5tq ha5 (by linarith)).2
      ((ContinuousOn.div (continuousOn_const.mul (contOn_const_sub (s' - 1) _))
          (contOn_lin_sub (κ₁ * s' - s') κ₁ _) (fun x hx => ne_of_gt (hd1 x hx))).log
        (fun x hx => ne_of_gt (show 0 < s' * (s' - 1 - x) / (κ₁ * s' - s' - κ₁ * x) from
          div_pos (mul_pos hsp0 (by linarith [hx.2])) (hd1 x hx))))
  have h8 : IntervalIntegrable
      (fun t => indIcc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂) t / (5 * t * (1 - t / s')) *
        Real.log (s' / (κ₂ * s' - s' - κ₂ * t))) volume a b := by
    have hd2 : ∀ x ∈ Set.Icc (s' - 2 * s' / κ₂) (s' - s' / κ₁ - s' / κ₂),
        0 < κ₂ * s' - s' - κ₂ * x := by
      intro x hx
      have hid : κ₂ * s' - s' - κ₂ * x = κ₂ * ((s' - s' / κ₁ - s' / κ₂) - x) + κ₂ * s' / κ₁ := by
        field_simp [hk10.ne', hk20.ne']; ring
      have h1 : 0 ≤ κ₂ * ((s' - s' / κ₁ - s' / κ₂) - x) := mul_nonneg hk20.le (by linarith [hx.2])
      have hpos : 0 < κ₂ * s' / κ₁ := div_pos (mul_pos hk20 hsp0) hk10
      linarith
    exact intervalIntegrable_indIcc_div_mul (hden5tq ha6 (by linarith)).1 (hden5tq ha6 (by linarith)).2
      ((ContinuousOn.div continuousOn_const
          (contOn_lin_sub (κ₂ * s' - s') κ₂ _) (fun x hx => ne_of_gt (hd2 x hx))).log
        (fun x hx => ne_of_gt (show 0 < s' / (κ₂ * s' - s' - κ₂ * x) from
          div_pos hsp0 (hd2 x hx))))
  have h9 : IntervalIntegrable
      (fun t => indIcc (s' - s' / κ₁ - s' / κ₂) (s' - 2) t / (5 * t * (1 - t / s')) *
        Real.log (s' - 1 - t)) volume a b :=
    intervalIntegrable_indIcc_div_mul (hden5tq ha8 (by linarith)).1 (hden5tq ha8 (by linarith)).2
      ((contOn_const_sub (s' - 1) _).log
        (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < s' - 1 - x by linarith [hx.2])))
  exact ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9

theorem XiRow_intervalIntegrable (i : Fin 9) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    IntervalIntegrable (XiRow i) volume a b := by
  fin_cases i
  · exact Xi2_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi2_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi2_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi2_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num)
  · exact Xi1_fn_intervalIntegrable ha hab hb (by norm_num) (by norm_num) (by norm_num)


/-! ## Section 4: Certified Interval Bounds for `PsiRow` and Shared `sigma0` Integrals -/

def logPosOk (p q : ℤ) : Bool :=
  decide (0 < p) && decide (0 < q) &&
  decide (p ≤ q * 1000000000) && decide (q ≤ p * 1000000000)

lemma logPos_mem_of_ok {p q : ℤ} (h : logPosOk p q = true) :
    (logPos p q).mem (Real.log ((p : ℝ) / (q : ℝ))) := by
  simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact logPos_mem h.1.1.1 h.1.1.2 h.1.2 h.2

def qLogOk (q : Q) : Bool := logPosOk q.num q.den

lemma ivLog_mem_of_ok {q : Q} (h : qLogOk q = true) :
    (ivLog q).mem (Real.log q.val) :=
  logPos_mem_of_ok h

def sumN (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumN f n + f n

lemma sumN_eq_finset_sum (f : ℕ → ℤ) (n : ℕ) :
    sumN f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumN, Finset.sum_range_succ, ih]

def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allN p n && p n

lemma allN_iff {p : ℕ → Bool} {n : ℕ} :
    allN p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allN]
  | succ m ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h1 k hlt
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩

def sGridQ : ℕ → Q
  | 0 => ⟨1, 1⟩
  | 1 => ⟨22, 10⟩
  | 2 => ⟨23, 10⟩
  | 3 => ⟨24, 10⟩
  | 4 => ⟨25, 10⟩
  | 5 => ⟨26, 10⟩
  | 6 => ⟨27, 10⟩
  | 7 => ⟨28, 10⟩
  | 8 => ⟨29, 10⟩
  | _ => ⟨3, 1⟩

lemma sGridQ_val (k : ℕ) : (sGridQ k).val = sGrid k := by
  match k with
  | 0 => simp [sGridQ, sGrid, Q.val]
  | 1 => simp [sGridQ, sGrid, Q.val]
  | 2 => simp [sGridQ, sGrid, Q.val]
  | 3 => simp [sGridQ, sGrid, Q.val]
  | 4 => simp [sGridQ, sGrid, Q.val]
  | 5 => simp [sGridQ, sGrid, Q.val]
  | 6 => simp [sGridQ, sGrid, Q.val]
  | 7 => simp [sGridQ, sGrid, Q.val]
  | 8 => simp [sGridQ, sGrid, Q.val]
  | n + 9 => simp [sGridQ, sGrid, Q.val]

private lemma sGridQ_den_pos (k : ℕ) : 0 < (sGridQ k).den := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 => simp [sGridQ]

lemma sGrid_le_succ (j : Fin 9) : sGrid j.val ≤ sGrid (j.val + 1) := by
  fin_cases j <;> simp [sGrid] <;> norm_num

lemma sGrid_mem_Icc (k : ℕ) : sGrid k ∈ Set.Icc (1 : ℝ) 3 := by
  match k with
  | 0 => simp [sGrid]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [sGrid]; norm_num
  | _ + 9 => simp [sGrid]

/-- Interval evaluator for `int_tu_ord (100 / aN) (100 / bN)` where `aN ≥ bN > 0`. -/
private def ivTuCent (aN bN : ℤ) : Ival :=
  let L := logPos aN bN
  (Ival.ofRat aN 100).sub ((L.add (Ival.ofInt 1)).scaleQ bN 100)

private lemma ivTuCent_mem {aN bN : ℤ} (hL : logPosOk aN bN = true) :
    (ivTuCent aN bN).mem (int_tu_ord (1 / ((aN : ℝ) / 100)) (1 / ((bN : ℝ) / 100))) := by
  have ha : 0 < aN := by simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hL; exact hL.1.1.1
  have hb : 0 < bN := by simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hL; exact hL.1.1.2
  have haR : (aN : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbR : (bN : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hrat : (1 / ((bN : ℝ) / 100)) / (1 / ((aN : ℝ) / 100)) = (aN : ℝ) / (bN : ℝ) := by
    field_simp [haR, hbR]
  have h1a : 1 / (1 / ((aN : ℝ) / 100)) = (aN : ℝ) / 100 := by field_simp [haR]
  have h1b : ∀ x : ℝ, x / (1 / ((bN : ℝ) / 100)) = ((bN : ℝ) / 100) * x := fun x => by
    field_simp [hbR]
  unfold int_tu_ord ivTuCent
  rw [hrat, h1a, h1b]
  exact Ival.sub_mem (Ival.ofRat_mem (by decide))
    (Ival.scaleQ_mem (Ival.add_mem (logPos_mem_of_ok hL) (by simpa using Ival.ofInt_mem 1)) (by decide))

/-- Interval evaluator for `int_uv_ord (100 / aN) (100 / bN)`. -/
private def ivUvCent (aN bN : ℤ) : Ival :=
  let L := logPos aN bN
  ((L.sub (Ival.ofInt 1)).scaleQ aN 100).add (Ival.ofRat bN 100)

private lemma ivUvCent_mem {aN bN : ℤ} (hL : logPosOk aN bN = true) :
    (ivUvCent aN bN).mem (int_uv_ord (1 / ((aN : ℝ) / 100)) (1 / ((bN : ℝ) / 100))) := by
  have ha : 0 < aN := by simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hL; exact hL.1.1.1
  have hb : 0 < bN := by simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hL; exact hL.1.1.2
  have haR : (aN : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbR : (bN : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hrat : (1 / ((bN : ℝ) / 100)) / (1 / ((aN : ℝ) / 100)) = (aN : ℝ) / (bN : ℝ) := by
    field_simp [haR, hbR]
  have h1a : ∀ x : ℝ, x / (1 / ((aN : ℝ) / 100)) = ((aN : ℝ) / 100) * x := fun x => by
    field_simp [haR]
  have h1b : 1 / (1 / ((bN : ℝ) / 100)) = (bN : ℝ) / 100 := by field_simp [hbR]
  unfold int_uv_ord ivUvCent
  rw [hrat, h1a, h1b]
  exact Ival.add_mem
    (Ival.scaleQ_mem (Ival.sub_mem (logPos_mem_of_ok hL) (by simpa using Ival.ofInt_mem 1)) (by decide))
    (Ival.ofRat_mem (by decide))

/-- Interval evaluator for `int_tuv_ord (100 / aN) (100 / bN)`. -/
private def ivTuvCent (aN bN : ℤ) : Ival :=
  let L := logPos aN bN
  let L2 := L.mul L
  let t1 := L.mul ((Ival.ofInt 1).sub ((L.add (Ival.ofInt 1)).scaleQ bN aN))
  let t2 := (Ival.ofInt 2).sub (((L2.add (L.scaleQ 2 1)).add (Ival.ofInt 2)).scaleQ bN aN)
  (t1.sub t2).scaleQ aN 100

private lemma ivTuvCent_mem {aN bN : ℤ} (hL : logPosOk aN bN = true) :
    (ivTuvCent aN bN).mem (int_tuv_ord (1 / ((aN : ℝ) / 100)) (1 / ((bN : ℝ) / 100))) := by
  have ha : 0 < aN := by simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hL; exact hL.1.1.1
  have hb : 0 < bN := by simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hL; exact hL.1.1.2
  have haR : (aN : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbR : (bN : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hrat : (1 / ((bN : ℝ) / 100)) / (1 / ((aN : ℝ) / 100)) = (aN : ℝ) / (bN : ℝ) := by
    field_simp [haR, hbR]
  have hdiv : ∀ x : ℝ, x / ((aN : ℝ) / (bN : ℝ)) = ((bN : ℝ) / (aN : ℝ)) * x := fun x => by
    field_simp [haR, hbR]
  have h1a : ∀ x : ℝ, x / (1 / ((aN : ℝ) / 100)) = ((aN : ℝ) / 100) * x := fun x => by
    field_simp [haR]
  unfold int_tuv_ord ivTuvCent
  rw [hrat, hdiv, hdiv, h1a]
  have hLm := logPos_mem_of_ok hL
  have hL2 : (logPos aN bN |>.mul (logPos aN bN)).mem (Real.log ((aN : ℝ) / (bN : ℝ)) ^ 2) := by
    rw [sq]; exact Ival.mul_mem hLm hLm
  have h2L : ((logPos aN bN).scaleQ 2 1).mem (2 * Real.log ((aN : ℝ) / (bN : ℝ))) := by
    simpa using Ival.scaleQ_mem hLm (p := 2) (q := 1) (by decide)
  have ht1 := Ival.mul_mem hLm
    (Ival.sub_mem (by simpa using Ival.ofInt_mem 1)
      (Ival.scaleQ_mem (Ival.add_mem hLm (by simpa using Ival.ofInt_mem 1)) (p := bN) ha))
  have ht2 := Ival.sub_mem (by simpa using Ival.ofInt_mem 2)
    (Ival.scaleQ_mem (Ival.add_mem (Ival.add_mem hL2 h2L) (by simpa using Ival.ofInt_mem 2)) (p := bN) ha)
  exact Ival.scaleQ_mem (Ival.sub_mem ht1 ht2) (by decide)

private def ivVol3Cent (sN spN k1N k2N k3N : ℤ) : Ival :=
  let t1 := ivTuvCent k1N k3N
  let t2 := (ivTuCent k1N k2N).mul (logPos k2N sN)
  let t3 := (logPos k1N k2N).mul (ivUvCent k2N k3N)
  let t4 := (ivTuCent spN k1N).mul (logPos k3N sN)
  let t5 := ((logPos spN k1N).scaleQ (k1N - k2N) 100).mul (logPos k2N sN)
  let t6 := (logPos spN k1N).mul (ivUvCent k2N sN)
  let t7 := ((logPos k1N k2N).scaleQ (k2N - k3N) 100).mul (logPos k3N sN)
  (((((t1.add t2).add t3).add t4).add t5).add t6).add t7

private def volCentOk (sN spN k1N k2N k3N : ℤ) : Bool :=
  logPosOk k1N k3N && logPosOk k1N k2N && logPosOk k2N sN &&
  logPosOk k2N k3N && logPosOk spN k1N && logPosOk k3N sN

private lemma ivVol3Cent_mem {sN spN k1N k2N k3N : ℤ}
    (hok : volCentOk sN spN k1N k2N k3N = true) :
    (ivVol3Cent sN spN k1N k2N k3N).mem
      (vol_I2_3 ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
        ((k2N : ℝ) / 100) ((k3N : ℝ) / 100)) := by
  simp only [volCentOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨h13, h12⟩, h2s⟩, h23⟩, hsp1⟩, h3s⟩ := hok
  have hpos : ∀ {x y : ℤ}, logPosOk x y = true → (x : ℝ) ≠ 0 ∧ (y : ℝ) ≠ 0 := by
    intro x y h
    simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by exact_mod_cast h.1.1.1.ne', by exact_mod_cast h.1.1.2.ne'⟩
  have ⟨hk1, hk3⟩ := hpos h13
  have ⟨_, hk2⟩ := hpos h12
  have ⟨_, hs⟩ := hpos h2s
  have ⟨hsp, _⟩ := hpos hsp1
  have hrat : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (1 / (y / 100)) / (1 / (x / 100)) = x / y := by
    intro x y hx hy; field_simp [hx, hy]
  unfold vol_I2_3 ivVol3Cent
  dsimp only
  have ht1 := ivTuvCent_mem h13
  have ht2 : ((ivTuCent k1N k2N).mul (logPos k2N sN)).mem
      (int_tu_ord (1 / ((k1N : ℝ) / 100)) (1 / ((k2N : ℝ) / 100)) *
        Real.log ((1 / ((sN : ℝ) / 100)) / (1 / ((k2N : ℝ) / 100)))) := by
    rw [hrat hk2 hs]; exact Ival.mul_mem (ivTuCent_mem h12) (logPos_mem_of_ok h2s)
  have ht3 : ((logPos k1N k2N).mul (ivUvCent k2N k3N)).mem
      (Real.log ((1 / ((k2N : ℝ) / 100)) / (1 / ((k1N : ℝ) / 100))) *
        int_uv_ord (1 / ((k2N : ℝ) / 100)) (1 / ((k3N : ℝ) / 100))) := by
    rw [hrat hk1 hk2]; exact Ival.mul_mem (logPos_mem_of_ok h12) (ivUvCent_mem h23)
  have ht4 : ((ivTuCent spN k1N).mul (logPos k3N sN)).mem
      (int_tu_ord (1 / ((spN : ℝ) / 100)) (1 / ((k1N : ℝ) / 100)) *
        Real.log ((1 / ((sN : ℝ) / 100)) / (1 / ((k3N : ℝ) / 100)))) := by
    rw [hrat hk3 hs]; exact Ival.mul_mem (ivTuCent_mem hsp1) (logPos_mem_of_ok h3s)
  have ht5 : (((logPos spN k1N).scaleQ (k1N - k2N) 100).mul (logPos k2N sN)).mem
      (Real.log ((1 / ((k1N : ℝ) / 100)) / (1 / ((spN : ℝ) / 100))) *
        (1 / (1 / ((k1N : ℝ) / 100)) - 1 / (1 / ((k2N : ℝ) / 100))) *
        Real.log ((1 / ((sN : ℝ) / 100)) / (1 / ((k2N : ℝ) / 100)))) := by
    rw [hrat hsp hk1, hrat hk2 hs]
    have hdiff : 1 / (1 / ((k1N : ℝ) / 100)) - 1 / (1 / ((k2N : ℝ) / 100)) =
        ((k1N - k2N : ℤ) : ℝ) / 100 := by push_cast; field_simp [hk1, hk2]
    rw [hdiff, mul_comm (Real.log _)]
    exact Ival.mul_mem (Ival.scaleQ_mem (logPos_mem_of_ok hsp1) (by decide)) (logPos_mem_of_ok h2s)
  have ht6 : ((logPos spN k1N).mul (ivUvCent k2N sN)).mem
      (Real.log ((1 / ((k1N : ℝ) / 100)) / (1 / ((spN : ℝ) / 100))) *
        int_uv_ord (1 / ((k2N : ℝ) / 100)) (1 / ((sN : ℝ) / 100))) := by
    rw [hrat hsp hk1]; exact Ival.mul_mem (logPos_mem_of_ok hsp1) (ivUvCent_mem h2s)
  have ht7 : (((logPos k1N k2N).scaleQ (k2N - k3N) 100).mul (logPos k3N sN)).mem
      (Real.log ((1 / ((k2N : ℝ) / 100)) / (1 / ((k1N : ℝ) / 100))) *
        (1 / (1 / ((k2N : ℝ) / 100)) - 1 / (1 / ((k3N : ℝ) / 100))) *
        Real.log ((1 / ((sN : ℝ) / 100)) / (1 / ((k3N : ℝ) / 100)))) := by
    rw [hrat hk1 hk2, hrat hk3 hs]
    have hdiff : 1 / (1 / ((k2N : ℝ) / 100)) - 1 / (1 / ((k3N : ℝ) / 100)) =
        ((k2N - k3N : ℤ) : ℝ) / 100 := by push_cast; field_simp [hk2, hk3]
    rw [hdiff, mul_comm (Real.log _)]
    exact Ival.mul_mem (Ival.scaleQ_mem (logPos_mem_of_ok h12) (by decide)) (logPos_mem_of_ok h3s)
  exact Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem
    (Ival.add_mem ht1 ht2) ht3) ht4) ht5) ht6) ht7

private def ivVol456Cent (sN k1N k2N k3N : ℤ) : Ival :=
  let L21 := logPos k1N k2N
  let L32 := logPos k2N k3N
  let L43 := logPos k3N sN
  let L32_2 := L32.mul L32
  let L32_3 := L32_2.mul L32
  let L32_4 := L32_2.mul L32_2
  let L43_2 := L43.mul L43
  let L43_3 := L43_2.mul L43
  let L43_4 := L43_2.mul L43_2
  let L43_5 := L43_4.mul L43
  let L43_6 := L43_3.mul L43_3
  let p1 := (((((L32_4.scaleQ k2N 2400).add ((L32_3.mul L43).scaleQ k2N 600)).add
      ((L32_2.mul L43_2).scaleQ k3N 400)).add ((L21.mul L43_3).scaleQ k3N 600)).add
      ((L32.mul L43_4).scaleQ k3N 2400)).add (L43_6.scaleQ k3N 72000)
  let p2 := ((L32.mul L43_3).scaleQ k3N 600).add (L43_5.scaleQ k3N 12000)
  (p1.scaleQ 2 1).add (p2.scaleQ 2 1)

private lemma ivVol456Cent_mem {sN spN k1N k2N k3N : ℤ}
    (hok : volCentOk sN spN k1N k2N k3N = true) :
    (ivVol456Cent sN k1N k2N k3N).mem
      (vol_I2_456 ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
        ((k2N : ℝ) / 100) ((k3N : ℝ) / 100)) := by
  simp only [volCentOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨h13, h12⟩, h2s⟩, h23⟩, _⟩, h3s⟩ := hok
  have hpos : ∀ {x y : ℤ}, logPosOk x y = true → (x : ℝ) ≠ 0 ∧ (y : ℝ) ≠ 0 := by
    intro x y h
    simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by exact_mod_cast h.1.1.1.ne', by exact_mod_cast h.1.1.2.ne'⟩
  have ⟨hk1, hk3⟩ := hpos h13
  have ⟨_, hk2⟩ := hpos h12
  have ⟨_, hs⟩ := hpos h2s
  have hrat : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (1 / (y / 100)) / (1 / (x / 100)) = x / y := by
    intro x y hx hy; field_simp [hx, hy]
  unfold vol_I2_456 ivVol456Cent
  dsimp only
  rw [hrat hk1 hk2, hrat hk2 hk3, hrat hk3 hs,
    show 1 / (1 / ((k2N : ℝ) / 100)) = (k2N : ℝ) / 100 by field_simp [hk2],
    show 1 / (1 / ((k3N : ℝ) / 100)) = (k3N : ℝ) / 100 by field_simp [hk3]]
  have hL21 := logPos_mem_of_ok h12
  have hL32 := logPos_mem_of_ok h23
  have hL43 := logPos_mem_of_ok h3s
  set l21 := Real.log ((k1N : ℝ) / (k2N : ℝ))
  set l32 := Real.log ((k2N : ℝ) / (k3N : ℝ))
  set l43 := Real.log ((k3N : ℝ) / (sN : ℝ))
  have h32_2 : ((logPos k2N k3N).mul (logPos k2N k3N)).mem (l32 ^ 2) := by
    rw [sq]; exact Ival.mul_mem hL32 hL32
  have h32_3 : (((logPos k2N k3N).mul (logPos k2N k3N)).mul (logPos k2N k3N)).mem (l32 ^ 3) := by
    rw [show l32 ^ 3 = l32 ^ 2 * l32 by ring]; exact Ival.mul_mem h32_2 hL32
  have h32_4 : (((logPos k2N k3N).mul (logPos k2N k3N)).mul
      ((logPos k2N k3N).mul (logPos k2N k3N))).mem (l32 ^ 4) := by
    rw [show l32 ^ 4 = l32 ^ 2 * l32 ^ 2 by ring]; exact Ival.mul_mem h32_2 h32_2
  have h43_2 : ((logPos k3N sN).mul (logPos k3N sN)).mem (l43 ^ 2) := by
    rw [sq]; exact Ival.mul_mem hL43 hL43
  have h43_3 : (((logPos k3N sN).mul (logPos k3N sN)).mul (logPos k3N sN)).mem (l43 ^ 3) := by
    rw [show l43 ^ 3 = l43 ^ 2 * l43 by ring]; exact Ival.mul_mem h43_2 hL43
  have h43_4 : (((logPos k3N sN).mul (logPos k3N sN)).mul
      ((logPos k3N sN).mul (logPos k3N sN))).mem (l43 ^ 4) := by
    rw [show l43 ^ 4 = l43 ^ 2 * l43 ^ 2 by ring]; exact Ival.mul_mem h43_2 h43_2
  have h43_5 : ((((logPos k3N sN).mul (logPos k3N sN)).mul
      ((logPos k3N sN).mul (logPos k3N sN))).mul (logPos k3N sN)).mem (l43 ^ 5) := by
    rw [show l43 ^ 5 = l43 ^ 4 * l43 by ring]; exact Ival.mul_mem h43_4 hL43
  have h43_6 : ((((logPos k3N sN).mul (logPos k3N sN)).mul (logPos k3N sN)).mul
      (((logPos k3N sN).mul (logPos k3N sN)).mul (logPos k3N sN))).mem (l43 ^ 6) := by
    rw [show l43 ^ 6 = l43 ^ 3 * l43 ^ 3 by ring]; exact Ival.mul_mem h43_3 h43_3
  have ha1 := Ival.scaleQ_mem h32_4 (p := k2N) (q := 2400) (by decide)
  have ha2 := Ival.scaleQ_mem (Ival.mul_mem h32_3 hL43) (p := k2N) (q := 600) (by decide)
  have ha3 := Ival.scaleQ_mem (Ival.mul_mem h32_2 h43_2) (p := k3N) (q := 400) (by decide)
  have ha4 := Ival.scaleQ_mem (Ival.mul_mem hL21 h43_3) (p := k3N) (q := 600) (by decide)
  have ha5 := Ival.scaleQ_mem (Ival.mul_mem hL32 h43_4) (p := k3N) (q := 2400) (by decide)
  have ha6 := Ival.scaleQ_mem h43_6 (p := k3N) (q := 72000) (by decide)
  have hb1 := Ival.scaleQ_mem (Ival.mul_mem hL32 h43_3) (p := k3N) (q := 600) (by decide)
  have hb2 := Ival.scaleQ_mem h43_5 (p := k3N) (q := 12000) (by decide)
  have hp1 := Ival.scaleQ_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem
    (Ival.add_mem ha1 ha2) ha3) ha4) ha5) ha6) (p := 2) (q := 1) (by decide)
  have hp2 := Ival.scaleQ_mem (Ival.add_mem hb1 hb2) (p := 2) (q := 1) (by decide)
  have htot := Ival.add_mem hp1 hp2
  convert htot using 1; ring

/-- Certified lower bound on `1 / (1 - sigma_fn 3 5 4)`. -/
lemma max_zero_div_le {x : ℤ} {y : ℝ} (h0 : 0 ≤ y) (h : (x : ℝ) / (FPScale : ℝ) ≤ y) :
    ((max 0 x : ℤ) : ℝ) / (FPScale : ℝ) ≤ y := by
  rcases le_total 0 x with hx | hx
  · rwa [max_eq_right hx]
  · rw [max_eq_left hx, Int.cast_zero, zero_div]; exact h0

private def inv1mSigLo : ℤ := fdiv (FPScale * FPScale) (FPScale - s354Lo)

private lemma inv1mSigLo_le :
    (inv1mSigLo : ℝ) / (FPScale : ℝ) ≤ 1 / (1 - sigma_fn 3 5 4) ∧ 0 ≤ inv1mSigLo := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hs354 := sigma_354_mem
  have hs_lt : s354Lo < FPScale := by decide
  have hden_pos : 0 < FPScale - s354Lo := by omega
  have hden_R : 0 < 1 - sigma_fn 3 5 4 := by linarith [sigma_354_lt_one]
  have h1ms : 1 - sigma_fn 3 5 4 ≤ ((FPScale - s354Lo : ℤ) : ℝ) / (FPScale : ℝ) := by
    push_cast; rw [sub_div, div_self hS.ne']; linarith [hs354.1]
  have hfd := fdiv_le (a := FPScale * FPScale) hden_pos
  have hne : (FPScale : ℝ) - (s354Lo : ℝ) ≠ 0 := by
    have : (s354Lo : ℝ) < (FPScale : ℝ) := by exact_mod_cast hs_lt
    linarith
  constructor
  · calc (inv1mSigLo : ℝ) / (FPScale : ℝ)
        ≤ ((FPScale * FPScale : ℤ) : ℝ) / ((FPScale - s354Lo : ℤ) : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right hfd hS.le
      _ = 1 / (((FPScale - s354Lo : ℤ) : ℝ) / (FPScale : ℝ)) := by
          push_cast; field_simp [hS.ne', hne]
      _ ≤ 1 / (1 - sigma_fn 3 5 4) := one_div_le_one_div_of_le hden_R h1ms
  · exact Int.ediv_nonneg (mul_nonneg FPScale_int_pos.le FPScale_int_pos.le) hden_pos.le

private def sigmaLoQ (b c : Q) (n : ℕ) : ℤ :=
  ((ivLog c).mul (logPos b.num (3 * b.den))).lo -
    (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨3, 1⟩ b n).hi

private def sigmaLoQOk (b c : Q) (n : ℕ) : Bool :=
  qLogOk c && logPosOk b.num (3 * b.den) && affTOk ⟨1, 1⟩ ⟨-1, 1⟩ ⟨3, 1⟩ b n

private lemma sigmaLoQ_le {b c : Q} {n : ℕ} (hok : sigmaLoQOk b c n = true) :
    (sigmaLoQ b c n : ℝ) / (FPScale : ℝ) ≤ sigma_fn 3 b.val c.val := by
  simp only [sigmaLoQOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hc_ok, hb3_ok⟩, haff⟩ := hok
  have hb_gt3 : (3 : ℝ) < b.val := by
    simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at haff
    have hbd : 0 < b.den := haff.1.1.1.1.1.1.1.1.1.1.1.2
    have hlt : 3 * b.den < b.num := by simpa using haff.1.1.1.1.1.1.1.2
    rw [Q.val, lt_div_iff₀ (by exact_mod_cast hbd)]; exact_mod_cast hlt
  have hc_pos : 0 < c.val := by
    simp only [qLogOk, logPosOk, Bool.and_eq_true, decide_eq_true_eq] at hc_ok
    exact div_pos (by exact_mod_cast hc_ok.1.1.1) (by exact_mod_cast hc_ok.1.1.2)
  rw [sigma_fn_eq (by norm_num) hb_gt3.le hc_pos]
  have hlogc := ivLog_mem_of_ok hc_ok
  have hlogb3 : (logPos b.num (3 * b.den)).mem (Real.log (b.val / 3)) := by
    have h := logPos_mem_of_ok hb3_ok
    have heq : (b.num : ℝ) / ((3 * b.den : ℤ) : ℝ) = b.val / 3 := by
      simp only [Q.val, Int.cast_mul, Int.cast_ofNat]; ring
    rwa [heq] at h
  have hprod := Ival.mul_mem hlogc hlogb3
  have hi := intLogAffTHi_ge haff
  have heq_int : ∫ t in (⟨3, 1⟩ : Q).val..b.val,
      Real.log ((⟨1, 1⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / t =
      ∫ t in (3 : ℝ)..b.val, Real.log (t - 1) / t := by
    simp [Q.val, sub_eq_add_neg]
  rw [heq_int] at hi
  simp only [sigmaLoQ, Int.cast_sub, sub_div]; linarith [hprod.1, hi]

private def sigma0DivTLo (a b : Q) (n_out n_in : ℕ) : ℤ :=
  sumN (fun k =>
    let u := gridPt a b n_out k
    let v := gridPt a b n_out (k + 1)
    if u.num ≤ u.den then 0
    else
      let sigLo := max 0 (sigmaLoQ (u.add ⟨2, 1⟩) (u.add ⟨1, 1⟩) n_in)
      let sig0Lo := fdiv (sigLo * inv1mSigLo) FPScale
      let lvuLo := max 0 (logPos v.num u.num).lo
      fdiv (sig0Lo * lvuLo) FPScale) n_out

private def sigma0DivTLoOk (a b : Q) (n_out n_in : ℕ) : Bool :=
  decide (0 < n_out) && decide (0 < a.den) && decide (0 < b.den) &&
  decide (a.den ≤ a.num) && decide (a.num * b.den < b.num * a.den) &&
  decide (b.num ≤ 3 * b.den) &&
  allN (fun k =>
    let u := gridPt a b n_out k
    let v := gridPt a b n_out (k + 1)
    if u.num ≤ u.den then true
    else sigmaLoQOk (u.add ⟨2, 1⟩) (u.add ⟨1, 1⟩) n_in && logPosOk v.num u.num) n_out

private lemma sigma0DivTLo_le {a b : Q} {n_out n_in : ℕ}
    (hok : sigma0DivTLoOk a b n_out n_in = true) :
    (sigma0DivTLo a b n_out n_in : ℝ) / (FPScale : ℝ) ≤
      ∫ t in a.val..b.val, sigma0_fn t / t := by
  simp only [sigma0DivTLoOk, Bool.and_eq_true, decide_eq_true_eq, allN_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨hn, had⟩, hbd⟩, ha1⟩, hab⟩, hb3⟩, hall⟩ := hok
  have ha1R : (1 : ℝ) ≤ a.val := by rw [Q.val, one_le_div (by exact_mod_cast had)]; exact_mod_cast ha1
  have habR : a.val < b.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast had) (by exact_mod_cast hbd)]
    exact_mod_cast hab
  have hb3R : b.val ≤ 3 := by rw [Q.val, div_le_iff₀ (by exact_mod_cast hbd)]; exact_mod_cast hb3
  have hcell_sub : ∀ k < n_out,
      a.val ≤ (gridPt a b n_out k).val ∧
      (gridPt a b n_out k).val < (gridPt a b n_out (k + 1)).val ∧
      (gridPt a b n_out (k + 1)).val ≤ b.val := by
    intro k hk
    refine ⟨?_, ?_, ?_⟩
    · rw [gridPt_val had hbd hn]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) / (n_out : ℝ) by positivity]
    · rw [gridPt_val had hbd hn, gridPt_val had hbd hn]
      have hlt : (k : ℝ) / (n_out : ℝ) < ((k + 1 : ℕ) : ℝ) / (n_out : ℝ) :=
        div_lt_div_of_pos_right (by push_cast; linarith) (by exact_mod_cast hn)
      nlinarith
    · rw [gridPt_val had hbd hn]
      have hkn : ((k + 1 : ℕ) : ℝ) / (n_out : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hk
      nlinarith
  have hsplit : ∑ k ∈ Finset.range n_out,
      ∫ t in (gridPt a b n_out k).val..(gridPt a b n_out (k + 1)).val, sigma0_fn t / t =
      ∫ t in a.val..b.val, sigma0_fn t / t := by
    have h0 : (gridPt a b n_out 0).val = a.val := by rw [gridPt_val had hbd hn]; simp
    have hn_eq : (gridPt a b n_out n_out).val = b.val := by
      rw [gridPt_val had hbd hn]; rw [div_self (by exact_mod_cast hn.ne')]; ring
    rw [← h0, ← hn_eq]
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro k hk
    have ⟨hu_ge, huv, hv_le⟩ := hcell_sub k hk
    apply ContinuousOn.intervalIntegrable
    have hsub : Set.uIcc (gridPt a b n_out k).val (gridPt a b n_out (k + 1)).val ⊆ Set.Icc (1 : ℝ) 3 := by
      rw [Set.uIcc_of_le huv.le]; intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ContinuousOn.div (sigma0_fn_continuousOn.mono hsub) continuousOn_id
      (fun x hx => ne_of_gt (show 0 < x by have := hsub hx; linarith [this.1]))
  rw [← hsplit, sigma0DivTLo, sumN_eq_finset_sum, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro k hk_mem
  have hk : k < n_out := Finset.mem_range.mp hk_mem
  have ⟨hu_ge, huv, hv_le⟩ := hcell_sub k hk
  set u := gridPt a b n_out k
  set v := gridPt a b n_out (k + 1)
  have hD : 0 < u.den := gridPt_den_pos had hbd hn k
  have hden_eq : u.den = v.den := rfl
  have hk_ok := hall k hk
  dsimp only at hk_ok ⊢
  split_ifs at hk_ok ⊢ with hle1
  · simp only [Int.cast_zero, zero_div]
    apply intervalIntegral.integral_nonneg huv.le
    intro t ht
    exact div_nonneg (sigma0_fn_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith [ht.1])
  · simp only [Bool.and_eq_true] at hk_ok
    obtain ⟨hsig_ok, hvu_ok⟩ := hk_ok
    have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
    have hsig_val := sigmaLoQ_le hsig_ok
    rw [Q.add_val hD (by decide), Q.add_val hD (by decide)] at hsig_val
    rw [show (⟨2, 1⟩ : Q).val = 2 by simp [Q.val], show (⟨1, 1⟩ : Q).val = 1 by simp [Q.val]] at hsig_val
    have hsig_le : ((max 0 (sigmaLoQ (u.add ⟨2, 1⟩) (u.add ⟨1, 1⟩) n_in) : ℤ) : ℝ) / (FPScale : ℝ) ≤
        sigma_fn 3 (u.val + 2) (u.val + 1) := by
      have h0 : (0 : ℝ) ≤ sigma_fn 3 (u.val + 2) (u.val + 1) := by
        have := sigma0_fn_nonneg (t := u.val) ⟨by linarith, by linarith⟩
        unfold sigma0_fn at this
        have hpos : 0 < 1 - sigma_fn 3 5 4 := by linarith [sigma_354_lt_one]
        exact (div_nonneg_iff.mp this).elim And.left (fun h => by linarith)
      exact max_zero_div_le h0 hsig_val
    have ⟨hinv_le, hinv_nn⟩ := inv1mSigLo_le
    set sigLo := max 0 (sigmaLoQ (u.add ⟨2, 1⟩) (u.add ⟨1, 1⟩) n_in)
    set sig0Lo := fdiv (sigLo * inv1mSigLo) FPScale
    set lvuLo := max 0 (logPos v.num u.num).lo
    have hsigLo_nn : 0 ≤ sigLo := le_max_left _ _
    have hsig0_nn : 0 ≤ sig0Lo := Int.ediv_nonneg (mul_nonneg hsigLo_nn hinv_nn) FPScale_int_pos.le
    have hsig0_le : (sig0Lo : ℝ) / (FPScale : ℝ) ≤ sigma0_fn u.val := by
      have hfd := fdiv_le (a := sigLo * inv1mSigLo) FPScale_int_pos
      calc (sig0Lo : ℝ) / (FPScale : ℝ)
          ≤ ((sigLo * inv1mSigLo : ℤ) : ℝ) / (FPScale : ℝ) / (FPScale : ℝ) :=
            div_le_div_of_nonneg_right hfd hS.le
        _ = ((sigLo : ℝ) / (FPScale : ℝ)) * ((inv1mSigLo : ℝ) / (FPScale : ℝ)) := by push_cast; ring
        _ ≤ sigma_fn 3 (u.val + 2) (u.val + 1) * (1 / (1 - sigma_fn 3 5 4)) :=
            mul_le_mul hsig_le hinv_le (div_nonneg (by exact_mod_cast hinv_nn) hS.le)
              ((div_nonneg (by exact_mod_cast hsigLo_nn) hS.le).trans hsig_le)
        _ = sigma0_fn u.val := by unfold sigma0_fn; ring
    have hvu_eq : (v.num : ℝ) / (u.num : ℝ) = v.val / u.val := by
      simp only [Q.val, hden_eq]; field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne']
    have hLvu_mem := logPos_mem_of_ok hvu_ok
    rw [hvu_eq] at hLvu_mem
    have hlvu_nn : 0 ≤ lvuLo := le_max_left _ _
    have hlvu_le : (lvuLo : ℝ) / (FPScale : ℝ) ≤ Real.log (v.val / u.val) := by
      have h0 : 0 ≤ Real.log (v.val / u.val) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr huv.le)
      exact max_zero_div_le h0 hLvu_mem.1
    have hfd2 := fdiv_le (a := sig0Lo * lvuLo) FPScale_int_pos
    have hprod_le : (fdiv (sig0Lo * lvuLo) FPScale : ℝ) / (FPScale : ℝ) ≤
        sigma0_fn u.val * Real.log (v.val / u.val) := by
      calc (fdiv (sig0Lo * lvuLo) FPScale : ℝ) / (FPScale : ℝ)
          ≤ ((sig0Lo * lvuLo : ℤ) : ℝ) / (FPScale : ℝ) / (FPScale : ℝ) :=
            div_le_div_of_nonneg_right hfd2 hS.le
        _ = ((sig0Lo : ℝ) / (FPScale : ℝ)) * ((lvuLo : ℝ) / (FPScale : ℝ)) := by push_cast; ring
        _ ≤ sigma0_fn u.val * Real.log (v.val / u.val) :=
            mul_le_mul hsig0_le hlvu_le (div_nonneg (by exact_mod_cast hlvu_nn) hS.le)
              (sigma0_fn_nonneg ⟨by linarith, by linarith⟩)
    have hint_ge : sigma0_fn u.val * Real.log (v.val / u.val) ≤
        ∫ t in u.val..v.val, sigma0_fn t / t := by
      rw [← integral_one_div_t (by linarith) huv.le, ← intervalIntegral.integral_const_mul]
      have hsub : Set.uIcc u.val v.val ⊆ Set.Icc (1 : ℝ) 3 := by
        rw [Set.uIcc_of_le huv.le]; intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hintL : IntervalIntegrable (fun t => sigma0_fn u.val * (1 / t)) volume u.val v.val := by
        apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
        exact ContinuousOn.mul continuousOn_const
          (ContinuousOn.div continuousOn_const continuousOn_id
            (fun x (hx : x ∈ Set.Icc _ _) => ne_of_gt (show 0 < x by linarith [hx.1])))
      have hintR : IntervalIntegrable (fun t => sigma0_fn t / t) volume u.val v.val := by
        apply ContinuousOn.intervalIntegrable
        exact ContinuousOn.div (sigma0_fn_continuousOn.mono hsub) continuousOn_id
          (fun x hx => ne_of_gt (show 0 < x by have := hsub hx; linarith [this.1]))
      apply intervalIntegral.integral_mono_on huv.le hintL hintR
      intro t ht
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (sigma0_fn_mono ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1)
        (by linarith [ht.1])
    exact hprod_le.trans hint_ge

def S_lo (j : ℕ) : ℤ :=
  sigma0DivTLo (sGridQ j) (sGridQ (j + 1)) (if j = 0 then 24 else 2) 2

private lemma S_lo_all_ok :
    allN (fun j => sigma0DivTLoOk (sGridQ j) (sGridQ (j + 1)) (if j = 0 then 24 else 2) 2) 9 = true := by
  decide

lemma S_lo_le (j : Fin 9) :
    (S_lo j.val : ℝ) / (FPScale : ℝ) ≤ ∫ t in sGrid j.val..sGrid (j.val + 1), sigma0_fn t / t := by
  have hok := allN_iff.mp S_lo_all_ok j.val j.isLt
  have h := sigma0DivTLo_le hok
  rwa [sGridQ_val, sGridQ_val] at h

/-- Certified lower bound for `Psi1_cf (sN/100) (spN/100)`. -/
private def Psi1LoCent (sN spN : ℤ) : ℤ :=
  let i1 := (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12).hi
  let j1 := (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo
  let v := (ivTuvCent spN sN).scaleQ 575 1000
  fdiv j1 2 - i1 - v.hi

private def Psi1OkCent (sN spN : ℤ) : Bool :=
  affTOk ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12 &&
  affQuadOk ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12 &&
  logPosOk spN sN

private lemma Psi1LoCent_le {sN spN : ℤ} (hok : Psi1OkCent sN spN = true) :
    (Psi1LoCent sN spN : ℝ) / (FPScale : ℝ) ≤ Psi1_cf ((sN : ℝ) / 100) ((spN : ℝ) / 100) := by
  simp only [Psi1OkCent, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  have ⟨hsp_pos, hs_pos⟩ : (0 : ℝ) < (spN : ℝ) ∧ (0 : ℝ) < (sN : ℝ) := by
    simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at h3
    exact ⟨by exact_mod_cast h3.1.1.1, by exact_mod_cast h3.1.1.2⟩
  have hi1 := intLogAffTHi_ge h1
  have hj1 := intLogAffQuadLo_le h2
  have hv := Ival.scaleQ_mem (ivTuvCent_mem h3) (p := 575) (q := 1000) (by decide)
  have heq1 : ∫ t in (⟨2, 1⟩ : Q).val..(⟨spN - 100, 100⟩ : Q).val,
      Real.log ((⟨1, 1⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / t =
      ∫ t in (2 : ℝ)..((spN : ℝ) / 100 - 1), Real.log (t - 1) / t := by
    have hhi : (⟨spN - 100, 100⟩ : Q).val = (spN : ℝ) / 100 - 1 := by
      simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring
    rw [hhi]; simp [Q.val, sub_eq_add_neg]
  have heq2 : ∫ t in (⟨sN - 100, sN⟩ : Q).val..(⟨spN - 100, spN⟩ : Q).val,
      Real.log ((⟨spN, 100⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / (t * (1 - t / (⟨1, 1⟩ : Q).val)) =
      ∫ t in (1 - 1 / ((sN : ℝ) / 100))..(1 - 1 / ((spN : ℝ) / 100)),
        Real.log (((spN : ℝ) / 100) * t - 1) / (t * (1 - t)) := by
    have hlo : (⟨sN - 100, sN⟩ : Q).val = 1 - 1 / ((sN : ℝ) / 100) := by
      simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; field_simp [hs_pos.ne']
    have hhi : (⟨spN - 100, spN⟩ : Q).val = 1 - 1 / ((spN : ℝ) / 100) := by
      simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; field_simp [hsp_pos.ne']
    rw [hlo, hhi]; simp [Q.val, sub_eq_add_neg]
  rw [heq1] at hi1
  rw [heq2] at hj1
  have hfdiv := fdiv_le (a := (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo) (b := 2) (by decide)
  have hfdivS : (fdiv (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo 2 : ℝ) / (FPScale : ℝ) ≤
      (1 / 2) * (((intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo : ℝ) / (FPScale : ℝ)) := by
    have h := div_le_div_of_nonneg_right (by simpa using hfdiv) FPScale_pos.le
    linarith [show ((intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo : ℝ) / 2 / (FPScale : ℝ) =
      (1 / 2) * (((intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo : ℝ) / (FPScale : ℝ)) by ring]
  unfold Psi1_cf C_om Psi1LoCent
  dsimp only
  push_cast
  have hsplit : ((fdiv (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo 2 : ℝ) -
      ((intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12).hi : ℝ) -
      (((ivTuvCent spN sN).scaleQ 575 1000).hi : ℝ)) / (FPScale : ℝ) =
      (fdiv (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo 2 : ℝ) / (FPScale : ℝ) -
      ((intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12).hi : ℝ) / (FPScale : ℝ) -
      (((ivTuvCent spN sN).scaleQ 575 1000).hi : ℝ) / (FPScale : ℝ) := by ring
  rw [hsplit]
  have hv2 : (575 : ℝ) / 1000 * int_tuv_ord (1 / ((spN : ℝ) / 100)) (1 / ((sN : ℝ) / 100)) ≤
      (((ivTuvCent spN sN).scaleQ 575 1000).hi : ℝ) / (FPScale : ℝ) := by
    simpa using hv.2
  linarith [hi1, hj1, hfdivS, hv2]

/-- Certified lower bound for `Psi2_cf (sN/100) (spN/100) (k1N/100) (k2N/100) (k3N/100)`. -/
private def Psi2LoCent (sN spN k1N k2N k3N : ℤ) : ℤ :=
  let i_sp := (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12).hi
  let i_k1 := (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨k1N - 100, 100⟩ 12).hi
  let i_k2 := (intLogAffTLo ⟨1, 1⟩ ⟨-1, 1⟩ ⟨k2N - 100, 100⟩ ⟨2, 1⟩ 1).lo
  let j1 := (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo
  let j2 := (intLogAffQuadLo ⟨1, 1⟩ ⟨k1N, 100⟩ ⟨-1, 1⟩ ⟨k3N - 100, k3N⟩ ⟨k1N - 100, k1N⟩ 12).lo
  let v := ((ivVol3Cent sN spN k1N k2N k3N).scaleQ 575 1000).add (ivVol456Cent sN k1N k2N k3N)
  fdiv (-2 * i_sp - 2 * i_k1 + i_k2 + j1 + j2 - 2 * v.hi) 5

private def Psi2OkCent (sN spN k1N k2N k3N : ℤ) : Bool :=
  affTOk ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12 &&
  affTOk ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨k1N - 100, 100⟩ 12 &&
  affTOk ⟨1, 1⟩ ⟨-1, 1⟩ ⟨k2N - 100, 100⟩ ⟨2, 1⟩ 1 &&
  affQuadOk ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12 &&
  affQuadOk ⟨1, 1⟩ ⟨k1N, 100⟩ ⟨-1, 1⟩ ⟨k3N - 100, k3N⟩ ⟨k1N - 100, k1N⟩ 12 &&
  volCentOk sN spN k1N k2N k3N

private lemma Psi2LoCent_le {sN spN k1N k2N k3N : ℤ}
    (hok : Psi2OkCent sN spN k1N k2N k3N = true) :
    (Psi2LoCent sN spN k1N k2N k3N : ℝ) / (FPScale : ℝ) ≤
      Psi2_cf ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
        ((k2N : ℝ) / 100) ((k3N : ℝ) / 100) := by
  simp only [Psi2OkCent, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hv_ok⟩ := hok
  have hpos : ∀ {x y : ℤ}, logPosOk x y = true → (x : ℝ) ≠ 0 ∧ (y : ℝ) ≠ 0 := by
    intro x y h
    simp only [logPosOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by exact_mod_cast h.1.1.1.ne', by exact_mod_cast h.1.1.2.ne'⟩
  have hv_ok0 := hv_ok
  simp only [volCentOk, Bool.and_eq_true] at hv_ok
  have ⟨hk1, hk3⟩ := hpos hv_ok.1.1.1.1.1
  have ⟨_, hs⟩ := hpos hv_ok.1.1.1.2
  have ⟨hsp, _⟩ := hpos hv_ok.1.2
  have hi_sp := intLogAffTHi_ge h1
  have hi_k1 := intLogAffTHi_ge h2
  have hi_k2 := intLogAffTLo_le h3
  have hj1 := intLogAffQuadLo_le h4
  have hj2 := intLogAffQuadLo_le h5
  have hv3 := Ival.scaleQ_mem (ivVol3Cent_mem hv_ok0) (p := 575) (q := 1000) (by decide)
  have hv4 := ivVol456Cent_mem hv_ok0
  have hv := Ival.add_mem hv3 hv4
  have heq_t : ∀ (xN : ℤ),
      ∫ t in (⟨2, 1⟩ : Q).val..(⟨xN - 100, 100⟩ : Q).val,
        Real.log ((⟨1, 1⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / t =
      ∫ t in (2 : ℝ)..((xN : ℝ) / 100 - 1), Real.log (t - 1) / t := fun xN => by
    rw [show (⟨xN - 100, 100⟩ : Q).val = (xN : ℝ) / 100 - 1 by
      simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring]
    simp [Q.val, sub_eq_add_neg]
  rw [heq_t] at hi_sp hi_k1
  have heq_k2 : ∫ t in (⟨k2N - 100, 100⟩ : Q).val..(⟨2, 1⟩ : Q).val,
      Real.log ((⟨1, 1⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / t =
      -(∫ t in (2 : ℝ)..((k2N : ℝ) / 100 - 1), Real.log (t - 1) / t) := by
    rw [show (⟨k2N - 100, 100⟩ : Q).val = (k2N : ℝ) / 100 - 1 by
      simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; ring]
    simp only [Q.val, Int.cast_ofNat, Int.cast_one, Int.cast_neg, div_one, one_mul, ← sub_eq_add_neg]
    exact intervalIntegral.integral_symm 2 ((k2N : ℝ) / 100 - 1)
  rw [heq_k2] at hi_k2
  have heq_q : ∀ {aN bN : ℤ}, (aN : ℝ) ≠ 0 → (bN : ℝ) ≠ 0 →
      ∫ t in (⟨aN - 100, aN⟩ : Q).val..(⟨bN - 100, bN⟩ : Q).val,
        Real.log ((⟨bN, 100⟩ : Q).val * t + (⟨-1, 1⟩ : Q).val) / (t * (1 - t / (⟨1, 1⟩ : Q).val)) =
      ∫ t in (1 - 1 / ((aN : ℝ) / 100))..(1 - 1 / ((bN : ℝ) / 100)),
        Real.log (((bN : ℝ) / 100) * t - 1) / (t * (1 - t)) := by
    intro aN bN ha hb
    rw [show (⟨aN - 100, aN⟩ : Q).val = 1 - 1 / ((aN : ℝ) / 100) by
        simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; field_simp [ha],
      show (⟨bN - 100, bN⟩ : Q).val = 1 - 1 / ((bN : ℝ) / 100) by
        simp only [Q.val, Int.cast_sub, Int.cast_ofNat]; field_simp [hb]]
    simp [Q.val, sub_eq_add_neg]
  rw [heq_q hs hsp] at hj1
  rw [heq_q hk3 hk1] at hj2
  unfold Psi2LoCent Psi2_cf C_om
  dsimp only
  set num := -2 * (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12).hi -
    2 * (intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨k1N - 100, 100⟩ 12).hi +
    (intLogAffTLo ⟨1, 1⟩ ⟨-1, 1⟩ ⟨k2N - 100, 100⟩ ⟨2, 1⟩ 1).lo +
    (intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo +
    (intLogAffQuadLo ⟨1, 1⟩ ⟨k1N, 100⟩ ⟨-1, 1⟩ ⟨k3N - 100, k3N⟩ ⟨k1N - 100, k1N⟩ 12).lo -
    2 * (((ivVol3Cent sN spN k1N k2N k3N).scaleQ 575 1000).add (ivVol456Cent sN k1N k2N k3N)).hi
  have hfd := div_le_div_of_nonneg_right (fdiv_le (a := num) (b := 5) (by decide)) FPScale_pos.le
  have hv_hi : (575 : ℝ) / 1000 * vol_I2_3 ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
        ((k2N : ℝ) / 100) ((k3N : ℝ) / 100) +
      vol_I2_456 ((sN : ℝ) / 100) ((spN : ℝ) / 100) ((k1N : ℝ) / 100)
        ((k2N : ℝ) / 100) ((k3N : ℝ) / 100) ≤
      ((((ivVol3Cent sN spN k1N k2N k3N).scaleQ 575 1000).add
        (ivVol456Cent sN k1N k2N k3N)).hi : ℝ) / (FPScale : ℝ) := by
    simpa using hv.2
  have hnum_split : (num : ℝ) / (5 : ℝ) / (FPScale : ℝ) =
      -(2 / 5) * (((intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨spN - 100, 100⟩ 12).hi : ℝ) / (FPScale : ℝ)) -
      (2 / 5) * (((intLogAffTHi ⟨1, 1⟩ ⟨-1, 1⟩ ⟨2, 1⟩ ⟨k1N - 100, 100⟩ 12).hi : ℝ) / (FPScale : ℝ)) +
      (1 / 5) * (((intLogAffTLo ⟨1, 1⟩ ⟨-1, 1⟩ ⟨k2N - 100, 100⟩ ⟨2, 1⟩ 1).lo : ℝ) / (FPScale : ℝ)) +
      (1 / 5) * (((intLogAffQuadLo ⟨1, 1⟩ ⟨spN, 100⟩ ⟨-1, 1⟩ ⟨sN - 100, sN⟩ ⟨spN - 100, spN⟩ 12).lo : ℝ) / (FPScale : ℝ)) +
      (1 / 5) * (((intLogAffQuadLo ⟨1, 1⟩ ⟨k1N, 100⟩ ⟨-1, 1⟩ ⟨k3N - 100, k3N⟩ ⟨k1N - 100, k1N⟩ 12).lo : ℝ) / (FPScale : ℝ)) -
      (2 / 5) * (((((ivVol3Cent sN spN k1N k2N k3N).scaleQ 575 1000).add
        (ivVol456Cent sN k1N k2N k3N)).hi : ℝ) / (FPScale : ℝ)) := by
    simp only [num]; push_cast; ring
  have hfd' : (fdiv num 5 : ℝ) / (FPScale : ℝ) ≤ (num : ℝ) / 5 / (FPScale : ℝ) := by simpa using hfd
  linarith [hfd', hnum_split, hi_sp, hi_k1, hi_k2, hj1, hj2, hv_hi]

def Psi_lo : ℕ → ℤ
  | 0 => Psi2LoCent 220 454 353 290 244
  | 1 => Psi2LoCent 230 450 354 288 243
  | 2 => Psi2LoCent 240 446 357 287 240
  | 3 => Psi2LoCent 250 412 356 291 250
  | 4 => Psi1LoCent 260 358
  | 5 => Psi1LoCent 270 347
  | 6 => Psi1LoCent 280 334
  | 7 => Psi1LoCent 290 319
  | _ => 0

lemma Psi_lo_le (i : Fin 9) : (Psi_lo i.val : ℝ) / (FPScale : ℝ) ≤ PsiRow i := by
  fin_cases i
  · simpa [Psi_lo, PsiRow, show (220 : ℝ) / 100 = 22 / 10 by norm_num] using
      Psi2LoCent_le (sN := 220) (spN := 454) (k1N := 353) (k2N := 290) (k3N := 244) (by decide)
  · simpa [Psi_lo, PsiRow, show (230 : ℝ) / 100 = 23 / 10 by norm_num] using
      Psi2LoCent_le (sN := 230) (spN := 450) (k1N := 354) (k2N := 288) (k3N := 243) (by decide)
  · simpa [Psi_lo, PsiRow, show (240 : ℝ) / 100 = 24 / 10 by norm_num] using
      Psi2LoCent_le (sN := 240) (spN := 446) (k1N := 357) (k2N := 287) (k3N := 240) (by decide)
  · simpa [Psi_lo, PsiRow, show (250 : ℝ) / 100 = 25 / 10 by norm_num] using
      Psi2LoCent_le (sN := 250) (spN := 412) (k1N := 356) (k2N := 291) (k3N := 250) (by decide)
  · simpa [Psi_lo, PsiRow, show (260 : ℝ) / 100 = 26 / 10 by norm_num] using
      Psi1LoCent_le (sN := 260) (spN := 358) (by decide)
  · simpa [Psi_lo, PsiRow, show (270 : ℝ) / 100 = 27 / 10 by norm_num] using
      Psi1LoCent_le (sN := 270) (spN := 347) (by decide)
  · simpa [Psi_lo, PsiRow, show (280 : ℝ) / 100 = 28 / 10 by norm_num] using
      Psi1LoCent_le (sN := 280) (spN := 334) (by decide)
  · simpa [Psi_lo, PsiRow, show (290 : ℝ) / 100 = 29 / 10 by norm_num] using
      Psi1LoCent_le (sN := 290) (spN := 319) (by decide)
  · simp [Psi_lo, PsiRow]

end Chen1978

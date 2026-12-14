import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.WeightedInequalities
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1And2
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedTermsEval
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.CalculusSection6
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.NumericCert

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory intervalIntegral

namespace Chen1978

/-!
# Wu (2004) Lemma 5.1 and Proposition 3 Assembly

Unifies the `CalculusSection6`, `SwitchedTermsEval`, and `NumericCert` definitions,
provides shared fixed-level integral convergence lemmas (also reused by `Prop4Assembly`),
proves Wu (2004) Lemma 5.1 and Proposition 3 for `H_lim`, and discharges the
integrability and Table 1 rows `i = 4, 5, 6, 7, 8` of `NumericCert.H_22_ge_cert`.
-/

/-! ### 1. Definitional Bridges & Buchstab Identity Helpers -/

lemma Xi1Fn_eq_Xi1_fn (s s' t : ℝ) : Xi1Fn s s' t = Xi1_fn s s' t := rfl

lemma Xi2Fn_eq_Xi2_fn (s s' κ₁ κ₂ κ₃ t : ℝ) :
    Xi2Fn s s' κ₁ κ₂ κ₃ t = Xi2_fn s s' κ₁ κ₂ κ₃ t := rfl

lemma sw_int_tuv_eq (a b : ℝ) : sw_int_tuv a b = int_tuv_ord a b := rfl

lemma sw_vol_I2_3_eq (s s' κ₁ κ₂ κ₃ : ℝ) :
    sw_vol_I2_3 s s' κ₁ κ₂ κ₃ = vol_I2_3 s s' κ₁ κ₂ κ₃ := rfl

lemma sw_vol_I2_456_eq (s s' κ₁ κ₂ κ₃ : ℝ) :
    sw_vol_I2_456 s s' κ₁ κ₂ κ₃ = vol_I2_456 s s' κ₁ κ₂ κ₃ := rfl

/-- Exact formula `a_sieve u = log (u - 1)` for `2 ≤ u ≤ 4` (Wu 2004 eq. (5.10)). -/
lemma a_sieve_eq_log {u : ℝ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    a_sieve u = Real.log (u - 1) := by
  unfold a_sieve
  have h1 := BjsBridge.u_f_integral_eq (a := 2) le_rfl hu2
  rw [BjsBridge.u_f_le_two le_rfl, sub_zero] at h1
  rw [h1]
  have hcongr : ∫ t in (2 : ℝ)..u, BjsBridge.u_F (t - 1) / (t - 1) =
      ∫ t in (2 : ℝ)..u, (t - 1)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hu2] at ht
    rw [BjsBridge.u_F_on_zero_three (by linarith [ht.1]) (by linarith [ht.2]), one_div]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) u, HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hu2] at ht
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    have h := (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).sub_const (1 : ℝ))
    change HasDerivAt (Real.log ∘ fun x : ℝ => x - 1) (t - 1)⁻¹ t
    simpa using h
  have hint : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) volume (2 : ℝ) u := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hu2]
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => by
      change t - 1 ≠ 0; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Exact formula `A_sieve u = 1 + ∫_2^{u - 1} log (t - 1) / t dt` for `3 ≤ u ≤ 5` (Wu eq. (5.10)). -/
lemma A_sieve_eq_one_add_integral {u : ℝ} (hu3 : 3 ≤ u) (hu5 : u ≤ 5) :
    A_sieve u = 1 + ∫ t in (2 : ℝ)..(u - 1), Real.log (t - 1) / t := by
  unfold A_sieve
  have h1 := BjsBridge.u_F_integral_eq (a := 3) (by norm_num) hu3
  rw [BjsBridge.u_F_on_zero_three (by norm_num) le_rfl] at h1
  have hcongr : ∫ t in (3 : ℝ)..u, BjsBridge.u_f (t - 1) / (t - 1) =
      ∫ t in (3 : ℝ)..u, Real.log ((t - 1) - 1) / (t - 1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hu3] at ht
    have ha := a_sieve_eq_log (u := t - 1) (by linarith [ht.1]) (by linarith [ht.2])
    unfold a_sieve at ha
    rw [ha]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun y : ℝ => Real.log (y - 1) / y) (1 : ℝ) (a := (3 : ℝ)) (b := u)
  norm_num at hshift
  linarith

/-! ### 2. Integrability & Dominated Convergence for Fixed-Level Integrals -/

lemma H_lim_mul_XiRow_integrable (i j : Fin 9) :
    IntervalIntegrable (fun t => H_lim t * XiRow i t) volume (sGrid j.val) (sGrid (j.val + 1)) := by
  have hj_le : sGrid j.val ≤ sGrid (j.val + 1) := by fin_cases j <;> simp [sGrid] <;> norm_num
  have hj1 : 1 ≤ sGrid j.val := by fin_cases j <;> simp [sGrid] <;> norm_num
  have hj3 : sGrid (j.val + 1) ≤ 3 := by fin_cases j <;> simp [sGrid] <;> norm_num
  have hsub : Set.Icc (sGrid j.val) (sGrid (j.val + 1)) ⊆ Set.Icc (1 : ℝ) 10 :=
    Set.Icc_subset_Icc hj1 (hj3.trans (by norm_num))
  have hanti : AntitoneOn H_lim (Set.Icc (sGrid j.val) (sGrid (j.val + 1))) :=
    H_lim_antitone.mono hsub
  have hXi_int : IntervalIntegrable (XiRow i) volume (sGrid j.val) (sGrid (j.val + 1)) :=
    XiRow_intervalIntegrable i hj1 hj_le hj3
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hj_le] at hXi_int ⊢
  have hH_int : IntervalIntegrable H_lim volume (sGrid j.val) (sGrid (j.val + 1)) := by
    refine AntitoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hj_le]
  have hmeas_H : AEStronglyMeasurable H_lim (volume.restrict (Set.Ioc (sGrid j.val) (sGrid (j.val + 1)))) :=
    hH_int.1.aestronglyMeasurable
  refine (hXi_int.const_mul (H_lim 1)).mono'
    (hmeas_H.mul hXi_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht13 : t ∈ Set.Icc (1 : ℝ) 10 := ⟨hj1.trans ht.1.le, (ht.2.trans hj3).trans (by norm_num)⟩
  have hnnH : 0 ≤ H_lim t := H_lim_nonneg ht13.1 ht13.2
  have hleH : H_lim t ≤ H_lim 1 := H_lim_antitone ⟨le_rfl, by norm_num⟩ ht13 ht13.1
  have hnnX : 0 ≤ XiRow i t := XiRow_nonneg i ⟨hj1.trans ht.1.le, ht.2.trans hj3⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnnH hnnX)]
  exact mul_le_mul_of_nonneg_right hleH hnnX

lemma intervalIntegrable_monotone_fixed {φ : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hac : 1 ≤ c * a) (hbc : c * b ≤ 10)
    (hφ : MonotoneOn φ (Set.Icc 1 10)) :
    IntervalIntegrable (fun t : ℝ => φ (c * t) / (t * (1 - t))) volume a b := by
  have hc : 0 < c := by nlinarith
  have hmono : MonotoneOn (fun t : ℝ => φ (c * t)) (Set.Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ h12
    exact hφ ⟨hac.trans (mul_le_mul_of_nonneg_left ht₁.1 hc.le),
      (mul_le_mul_of_nonneg_left ht₁.2 hc.le).trans hbc⟩
      ⟨hac.trans (mul_le_mul_of_nonneg_left ht₂.1 hc.le),
        (mul_le_mul_of_nonneg_left ht₂.2 hc.le).trans hbc⟩
      (mul_le_mul_of_nonneg_left h12 hc.le)
  have hφ_int : IntervalIntegrable (fun t : ℝ => φ (c * t)) volume a b := by
    refine MonotoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  have hcont_w : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (1 - t))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun t ht => by
        change t * (1 - t) ≠ 0
        exact (mul_pos (lt_of_lt_of_le ha ht.1) (by linarith [ht.2])).ne'
  exact (hφ_int.mul_continuousOn hcont_w).congr fun t _ => by ring

lemma intervalIntegrable_a_fixed {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hac : 1 ≤ c * a) :
    IntervalIntegrable (fun t : ℝ => a_sieve (c * t) / (t * (1 - t))) volume a b := by
  have hc : 0 < c := by nlinarith
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  have hcont_a : ContinuousOn (fun t : ℝ => a_sieve (c * t)) (Set.Icc a b) :=
    BjsBridge.u_f_continuousOn.comp (continuousOn_const.mul continuousOn_id) fun t ht => by
      change (0 : ℝ) < c * t
      have := hac.trans (mul_le_mul_of_nonneg_left ht.1 hc.le)
      linarith
  exact hcont_a.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
    fun t ht => (mul_pos (lt_of_lt_of_le ha ht.1) (by linarith [ht.2])).ne'

lemma intervalIntegrable_h_kN_fixed (k N₀ : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hac : 1 ≤ c * a) (hbc : c * b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => h_kN k N₀ (c * t) / (t * (1 - t))) volume a b :=
  ((intervalIntegrable_monotone_fixed ha hab hb hac hbc (a_add_h_kN_monotoneOn k N₀)).sub
    (intervalIntegrable_a_fixed ha hab hb hac)).congr fun t _ => by ring

lemma intervalIntegrable_h_k_fixed (k : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hac : 1 ≤ c * a) (hbc : c * b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => h_k k (c * t) / (t * (1 - t))) volume a b :=
  ((intervalIntegrable_monotone_fixed ha hab hb hac hbc (a_add_h_k_monotoneOn k)).sub
    (intervalIntegrable_a_fixed ha hab hb hac)).congr fun t _ => by ring

lemma intervalIntegrable_h_lim_fixed {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hac : 1 ≤ c * a) (hbc : c * b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => h_lim (c * t) / (t * (1 - t))) volume a b :=
  ((intervalIntegrable_monotone_fixed ha hab hb hac hbc a_add_h_lim_monotoneOn).sub
    (intervalIntegrable_a_fixed ha hab hb hac)).congr fun t _ => by ring

lemma tendsto_integral_h_kN_fixed (k : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hac : 1 ≤ c * a) (hbc : c * b ≤ 10) :
    Tendsto (fun N₀ : ℕ => ∫ t in a..b, h_kN k N₀ (c * t) / (t * (1 - t))) atTop
      (𝓝 (∫ t in a..b, h_k k (c * t) / (t * (1 - t)))) := by
  have hc : 0 < c := by nlinarith
  simp_rw [intervalIntegral.integral_of_le hab]
  set C : ℝ := 10 / (a * (1 - b))
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun N₀ => (intervalIntegrable_h_kN_fixed k N₀ ha hab hb hac hbc).1.aestronglyMeasurable)
    (MeasureTheory.integrableOn_const (by simp))
    (fun N₀ => ?_) ?_
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht_mem : c * t ∈ Set.Icc (1 : ℝ) 10 :=
      ⟨hac.trans (mul_le_mul_of_nonneg_left ht.1.le hc.le),
        (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hbc⟩
    have hhi : h_kN k N₀ (c * t) ≤ 10 := by
      have h1 := h_kN_le_A_sub_a k N₀ ht_mem.1 ht_mem.2
      have h2 : A_sieve (c * t) ≤ 10 := (BjsBridge.u_F_le_self ht_mem.1).trans ht_mem.2
      have h3 : 0 ≤ a_sieve (c * t) := BjsBridge.u_f_nonneg (c * t)
      linarith
    have hlo : -10 ≤ h_kN k N₀ (c * t) := by
      have h1 := a_add_h_kN_nonneg k N₀ (c * t)
      have h2 : a_sieve (c * t) ≤ 10 := (BjsBridge.u_f_le_self ht_mem.1).trans ht_mem.2
      linarith
    have hden_pos : 0 < a * (1 - b) := mul_pos ha (by linarith)
    have hden_le : a * (1 - b) ≤ t * (1 - t) :=
      mul_le_mul ht.1.le (by linarith [ht.2]) (by linarith) (by linarith [ht.1])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hden_pos hden_le)]
    exact div_le_div₀ (by norm_num) (abs_le.mpr ⟨hlo, hhi⟩) hden_pos hden_le
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht_mem : c * t ∈ Set.Icc (1 : ℝ) 10 :=
      ⟨hac.trans (mul_le_mul_of_nonneg_left ht.1.le hc.le),
        (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hbc⟩
    exact (tendsto_h_kN_atTop k ht_mem.1 ht_mem.2).div_const (t * (1 - t))

lemma integral_a_sieve_fixed_eq_log {s s' : ℝ}
    (hs2 : 2 ≤ s) (hss' : s < s') (hs'5 : s' ≤ 5) (hge2 : 2 ≤ s' - s' / s) :
    ∫ t in (1 - 1 / s)..(1 - 1 / s'), a_sieve (s' * t) / (t * (1 - t)) =
      ∫ t in (1 - 1 / s)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t)) := by
  have hab : 1 - 1 / s ≤ 1 - 1 / s' := by
    have := one_div_lt_one_div_of_lt (by linarith : 0 < s) hss'; linarith
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  have hs'_pos : 0 < s' := by linarith
  have h1 : s' * (1 - 1 / s) ≤ s' * t := mul_le_mul_of_nonneg_left ht.1 hs'_pos.le
  have h2 : s' * t ≤ s' * (1 - 1 / s') := mul_le_mul_of_nonneg_left ht.2 hs'_pos.le
  have h3 : s' * (1 - 1 / s) = s' - s' / s := by ring
  have h4 : s' * (1 - 1 / s') = s' - 1 := by field_simp [hs'_pos.ne']
  rw [a_sieve_eq_log (by linarith) (by linarith)]

/-! ### 3. Wu (2004) Lemma 5.1 and Proposition 3 -/

/-- Wu (2004) Lemma 5.1: first functional inequality for `H_lim`. -/
theorem lemma_5_1 {s s' : ℝ}
    (hs : 25 / 10 ≤ s) (hs3 : s ≤ 3) (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5)
    (hss' : s < s') (hs_cond : 2 ≤ s' - s' / s) :
    Psi1_cf s s' + H_lim s' +
      (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_lim (s' * t) / (t * (1 - t))) ≤
    H_lim s := by
  have hs2 : 2 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hs'_pos : 0 < s' := by linarith
  have ha : 0 < 1 - 1 / s := by
    have : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2; linarith
  have hab : 1 - 1 / s ≤ 1 - 1 / s' := by
    have := one_div_lt_one_div_of_lt hs_pos hss'; linarith
  have hb : 1 - 1 / s' < 1 := by
    have : 0 < 1 / s' := div_pos zero_lt_one hs'_pos; linarith
  have hac : 1 ≤ s' * (1 - 1 / s) := by
    have : s' * (1 - 1 / s) = s' - s' / s := by ring
    linarith
  have hbc : s' * (1 - 1 / s') ≤ 10 := by
    have : s' * (1 - 1 / s') = s' - 1 := by field_simp [hs'_pos.ne']
    linarith
  have hAs : A_sieve s = 1 := BjsBridge.u_F_on_zero_three (by linarith) hs3
  have hAs' : A_sieve s' = 1 + ∫ t in (2 : ℝ)..(s' - 1), Real.log (t - 1) / t :=
    A_sieve_eq_one_add_integral hs'3 hs'5
  have halog := integral_a_sieve_fixed_eq_log hs2 hss' hs'5 hs_cond
  have hstep_k : ∀ k : ℕ,
      Psi1_cf s s' + H_k k s' +
        (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t))) ≤
      H_k k s := fun k => by
    have hstep_N0 : ∀ N₀ : ℕ,
        Psi1_cf s s' + H_kN k N₀ s' +
          (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) ≤
        H_k k s := fun N₀ => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N₁, hN₁4, hOm2⟩ := sum_siftBand_fixed_lower k N₀ hs2 hss' hs'5 hs_cond (half_pos hε)
      obtain ⟨N₂, _, hOm3⟩ := sum_Omega3_upper k hs hss' hs'5 (half_pos hε)
      set N₃ : ℕ := max N₀ (max N₁ N₂)
      have h_inf :
          Psi1_cf s s' + H_kN k N₀ s' +
            (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) - ε ≤
          H_kN k N₃ s := by
        conv_rhs => unfold H_kN
        refine le_csInf ⟨A_sieve s - Phi (2 * (N₃ + 2)) [] s / Theta (2 * (N₃ + 2)) [],
          2 * (N₃ + 2), by omega, ⟨N₃ + 2, by omega⟩, FactorSpec.empty k _,
          Theta_empty_pos (by omega), rfl⟩ ?_
        rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
        have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
        have hN_N₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
        have hN_N₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
        have hN4 : 4 ≤ N := hN₁4.trans hN_N₁
        -- Multiply Wu Lemma 4.1 by `sigmaWeight N spec.Vs d ≥ 0` and sum over `d ∈ [1, N]`
        have h41_sum :
            2 * Phi N spec.Vs s ≤
              2 * Phi N spec.Vs s' -
              (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
                Omega2 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s))) +
              (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
                Omega3 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s))) := by
          unfold Phi
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun d _ => ?_
          by_cases hw : sigmaWeight N spec.Vs d = 0
          · simp [hw]
          · have hdBar1 : 1 ≤ dBar N d := (Wlevel_ge_one k (by omega)).trans (dBar_ge_W (by omega) spec hw)
            have hz : (dBar N d) ^ (1 / s') ≤ (dBar N d) ^ (1 / s) :=
              Real.rpow_le_rpow_of_exponent_le hdBar1 (one_div_le_one_div_of_le hs_pos hss'.le)
            have h41 := lemma_4_1 N d hz
            unfold Omega1 at h41
            have hmul := mul_le_mul_of_nonneg_left h41 (sigmaWeight_nonneg N spec.Vs d)
            linarith
        have hPhi_s' : Phi N spec.Vs s' ≤ (A_sieve s' - H_kN k N₀ s') * Theta N spec.Vs :=
          Phi_le_of_H_kN (by linarith) (by linarith) hN_N₀ hEven spec hΘ
        have hS2 := hOm2 N hN_N₁ hEven spec
        have hS3 := hOm3 N hN_N₂ hEven spec
        have hsplit_int :
            (∫ t in (1 - 1 / s)..(1 - 1 / s'),
                (a_sieve (s' * t) + h_kN (k + 1) N₀ (s' * t)) / (t * (1 - t))) =
              (∫ t in (1 - 1 / s)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) +
              (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) := by
          rw [← halog, ← intervalIntegral.integral_add
            (intervalIntegrable_a_fixed ha hab hb hac)
            (intervalIntegrable_h_kN_fixed (k + 1) N₀ ha hab hb hac hbc)]
          exact intervalIntegral.integral_congr fun t _ => by ring
        have hOm2_eq :
            (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
              Omega2 N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s))) =
            ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
              ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
                siftCount N (d * p) ((dBar N d) ^ (1 / s')) := rfl
        rw [hOm2_eq] at h41_sum
        rw [hsplit_int] at hS2
        rw [sw_int_tuv_eq] at hS3
        have hPhi_ub :
            Phi N spec.Vs s ≤
              (A_sieve s - (Psi1_cf s s' + H_kN k N₀ s' +
                (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'),
                  h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) - ε)) * Theta N spec.Vs := by
          have hcoeff :
              2 * (A_sieve s - (Psi1_cf s s' + H_kN k N₀ s' +
                (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'),
                  h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) - ε)) =
              2 * (A_sieve s' - H_kN k N₀ s') -
                ((∫ t in (1 - 1 / s)..(1 - 1 / s'), Real.log (s' * t - 1) / (t * (1 - t))) +
                 (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) - ε / 2) +
                (2 * ((575 / 1000 : ℝ) * int_tuv_ord (1 / s') (1 / s)) + ε / 2) + ε := by
            rw [hAs, hAs']; unfold Psi1_cf C_om; ring
          have hεΘ : 0 ≤ ε * Theta N spec.Vs := mul_nonneg hε.le hΘ.le
          have h2le : 2 * Phi N spec.Vs s ≤
              (2 * (A_sieve s - (Psi1_cf s s' + H_kN k N₀ s' +
                (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'),
                  h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))) - ε))) * Theta N spec.Vs := by
            rw [hcoeff]
            linarith
          linarith
        have hdiv := (div_le_iff₀ hΘ).mpr hPhi_ub
        linarith
      have hle_Hk := H_kN_le_H_k k N₃ (by linarith : 1 ≤ s) (by linarith : s ≤ 10)
      linarith
    have htend :
        Tendsto (fun N₀ : ℕ =>
          Psi1_cf s s' + H_kN k N₀ s' +
            (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_kN (k + 1) N₀ (s' * t) / (t * (1 - t))))
          atTop
          (𝓝 (Psi1_cf s s' + H_k k s' +
            (1 / 2) * (∫ t in (1 - 1 / s)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t))))) :=
      (tendsto_const_nhds.add (tendsto_H_kN_atTop k (by linarith) (by linarith))).add
        ((tendsto_integral_h_kN_fixed (k + 1) ha hab hb hac hbc).const_mul (1 / 2))
    exact le_of_tendsto htend (Eventually.of_forall hstep_N0)
  conv_rhs => unfold H_lim
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have h1 : H_lim s' ≤ H_k k s' := H_lim_le_H_k k (by linarith) (by linarith)
  have h2 :
      ∫ t in (1 - 1 / s)..(1 - 1 / s'), h_lim (s' * t) / (t * (1 - t)) ≤
      ∫ t in (1 - 1 / s)..(1 - 1 / s'), h_k (k + 1) (s' * t) / (t * (1 - t)) := by
    refine intervalIntegral.integral_mono_on hab
      (intervalIntegrable_h_lim_fixed ha hab hb hac hbc)
      (intervalIntegrable_h_k_fixed (k + 1) ha hab hb hac hbc) fun t ht => ?_
    have hct1 : 1 ≤ s' * t := hac.trans (mul_le_mul_of_nonneg_left ht.1 hs'_pos.le)
    have hct10 : s' * t ≤ 10 := (mul_le_mul_of_nonneg_left ht.2 hs'_pos.le).trans hbc
    exact div_le_div_of_nonneg_right (h_lim_le_h_k (k + 1) hct1 hct10)
      (mul_nonneg (ha.le.trans ht.1) (by linarith [ht.2]))
  linarith [hstep_k k]

/-- Wu (2004) Proposition 3 for `H_lim`. -/
theorem prop3_H_lim {s s' : ℝ}
    (hs : 25 / 10 ≤ s) (hs3 : s ≤ 3) (hs'3 : 3 ≤ s') (hs'5 : s' ≤ 5)
    (hss' : s < s') (hs_cond : 2 ≤ s' - s' / s) :
    Psi1_cf s s' + ∫ t in (1 : ℝ)..3, H_lim t * Xi1_fn s s' t ≤ H_lim s := by
  have h51 := lemma_5_1 hs hs3 hs'3 hs'5 hss' hs_cond
  have hkern := prop3_kernel_lower
    (H := H_lim) (h := h_lim)
    (fun t ht => H_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (fun t ht => h_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (H_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (h_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (fun a b ha hab hb => prop2_h ha hab (hb.trans (by norm_num)))
    (fun a b ha hab hb => prop2_H ha hab (hb.trans (by norm_num)))
    (by linarith) hs3 hs'3 hs'5 hs_cond
  have hxi : (∫ t in (1 : ℝ)..3, H_lim t * Xi1_fn s s' t) =
      ∫ t in (1 : ℝ)..3, H_lim t * Xi1Fn s s' t := rfl
  linarith

/-! ### 4. Table 1 Rows `i = 4, 5, 6, 7, 8` -/

theorem prop3_row4 :
    PsiRow ⟨4, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨4, by decide⟩ t ≤
      H_lim (sNode ⟨4, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop3_H_lim (s := 26 / 10) (s' := 358 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem prop3_row5 :
    PsiRow ⟨5, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨5, by decide⟩ t ≤
      H_lim (sNode ⟨5, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop3_H_lim (s := 27 / 10) (s' := 347 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem prop3_row6 :
    PsiRow ⟨6, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨6, by decide⟩ t ≤
      H_lim (sNode ⟨6, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop3_H_lim (s := 28 / 10) (s' := 334 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem prop3_row7 :
    PsiRow ⟨7, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨7, by decide⟩ t ≤
      H_lim (sNode ⟨7, by decide⟩) := by
  simpa [PsiRow, XiRow, sNode, sGrid] using
    prop3_H_lim (s := 29 / 10) (s' := 319 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem prop3_row8 :
    PsiRow ⟨8, by decide⟩ + ∫ t in (1 : ℝ)..3, H_lim t * XiRow ⟨8, by decide⟩ t ≤
      H_lim (sNode ⟨8, by decide⟩) := by
  have hkern := prop3_kernel_lower
    (H := H_lim) (h := h_lim)
    (fun t ht => H_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (fun t ht => h_lim_nonneg ht.1 (ht.2.trans (by norm_num)))
    (H_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (h_lim_antitone.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
    (fun a b ha hab hb => prop2_h ha hab (hb.trans (by norm_num)))
    (fun a b ha hab hb => prop2_H ha hab (hb.trans (by norm_num)))
    (s := 3) (s' := 3) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
  simp only [intervalIntegral.integral_same, mul_zero, zero_add] at hkern
  simpa [PsiRow, XiRow, sNode, sGrid, Xi1Fn_eq_Xi1_fn] using hkern

end Chen1978

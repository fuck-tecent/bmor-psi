import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtHalaszC

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology MeasureTheory
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

/-!
# MrtHalaszD: Odd-Supported and General Halász Mean-Value Theorem (c_H = 1 / 20)

Completes Halász's Mean-Value Theorem from MrtHalaszC.sum_prime_log_S_le_integral and
MrtHalaszB2.tenenbaum_A1_L2_bound:
1. AM-GM integral Cauchy–Schwarz + δ-split giving halasz_odd_bound.
2. Peeling powers of 2 (n = 2^a * m, Odd m) yielding **halasz_mean_value_bound** matching
   L1Interface.HalaszMeanValueHyp (c_H = 1 / 20, T^(-1/4) + (log M)^(-1/4)).
-/

/-! ## Section 4: Odd-Supported Halász Mean-Value Bound (`c = 1/8 ≥ 1/20`) -/

/-- Helper for `halasz_odd_bound`: splits `∫_0^{log M} ‖S(⌊e^v⌋)‖ e^{-v} dv` at `v₀ = δ * log M`
and applies AM-GM Cauchy–Schwarz + `tenenbaum_A1_L2_bound` on `[v₀, log M]`. -/
private lemma halasz_odd_integral_bound {C_T : ℝ} (hCT_pos : 0 < C_T)
    {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {M : ℕ} {δ Δ₀ : ℝ}
    (hlogM_pos : 0 < Real.log (M : ℝ)) (hδ_pos : 0 < δ) (hΔ₀_pos : 0 < Δ₀)
    (hδ_le14 : δ ≤ 1 / 4) (hv₀_ge_log2 : Real.log 2 ≤ δ * Real.log (M : ℝ))
    (hTen_sq : (∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)),
      ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) ≤ C_T * (Real.log (M : ℝ)) ^ 2 * Δ₀ ^ 2) :
    (∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) ≤
      δ * Real.log (M : ℝ) +
      Real.sqrt C_T * Real.log (M : ℝ) * Δ₀ * Real.sqrt (Real.log (1 / δ)) +
      5 * Real.log (1 / δ) := by
  set v₀ : ℝ := δ * Real.log (M : ℝ)
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le (Real.log_pos (by norm_num)) hv₀_ge_log2
  have hv₀_le : v₀ ≤ Real.log (M : ℝ) := by dsimp [v₀]; nlinarith
  have hlog_inv_δ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_div, one_lt_inv_iff₀]; exact ⟨hδ_pos, by linarith⟩)
  have hint_S_full : IntegrableOn (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v))
      (Set.Icc (0 : ℝ) (Real.log (M : ℝ))) := by
    have hmeas : Measurable (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) :=
      (((measurable_of_countable (S_sum g)).comp
        (Monotone.measurable fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h))).norm).mul (by fun_prop)
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v _
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖S_sum g ⌊Real.exp v⌋₊‖ ≤ Real.exp v :=
      (norm_S_sum_le hg _).trans (Nat.floor_le (Real.exp_pos v).le)
    calc
      ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsplit_int : (∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) =
      (∫ v in Set.Icc (0 : ℝ) v₀, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) +
      (∫ v in Set.Icc v₀ (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← Set.Ioc_union_Ioc_eq_Ioc hv₀_pos.le hv₀_le]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((hint_S_full.mono_set (Set.Icc_subset_Icc_right hv₀_le)).mono_set Set.Ioc_subset_Icc_self)
      ((hint_S_full.mono_set (Set.Icc_subset_Icc_left hv₀_pos.le)).mono_set Set.Ioc_subset_Icc_self)
  have hpart_lo : (∫ v in Set.Icc (0 : ℝ) v₀, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) ≤ δ * Real.log (M : ℝ) := by
    have h1 : (∫ v in Set.Icc (0 : ℝ) v₀, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) ≤
        ∫ _v in Set.Icc (0 : ℝ) v₀, (1 : ℝ) :=
      setIntegral_mono_on (hint_S_full.mono_set (Set.Icc_subset_Icc_right hv₀_le))
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun v _ => by
          have hS : ‖S_sum g ⌊Real.exp v⌋₊‖ ≤ Real.exp v :=
            (norm_S_sum_le hg _).trans (Nat.floor_le (Real.exp_pos v).le)
          calc ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
                mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    refine h1.trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, mul_one, sub_zero]
  set lam : ℝ := Real.sqrt (Real.log (1 / δ)) / (Real.sqrt C_T * Real.log (M : ℝ) * Δ₀)
  have hlam_pos : 0 < lam := by positivity
  have hpart_hi : (∫ v in Set.Icc v₀ (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) ≤
      Real.sqrt C_T * Real.log (M : ℝ) * Δ₀ * Real.sqrt (Real.log (1 / δ)) + 5 * Real.log (1 / δ) := by
    have hcont_inv : ContinuousOn (fun v : ℝ => 1 / v) (Set.uIcc v₀ (Real.log (M : ℝ))) := by
      rw [Set.uIcc_of_le hv₀_le]
      exact continuousOn_const.div continuousOn_id fun v hv =>
        (lt_of_lt_of_le hv₀_pos (Set.mem_Icc.mp hv).1).ne'
    have hint_inv : IntegrableOn (fun v : ℝ => 1 / v) (Set.Icc v₀ (Real.log (M : ℝ))) :=
      ContinuousOn.integrableOn_Icc (Set.uIcc_of_le hv₀_le ▸ hcont_inv)
    have hval_inv : (∫ v in Set.Icc v₀ (Real.log (M : ℝ)), 1 / v) = Real.log (1 / δ) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv₀_le]
      have hderiv : ∀ v ∈ Set.uIcc v₀ (Real.log (M : ℝ)), HasDerivAt Real.log (1 / v) v := fun v hv => by
        rw [Set.uIcc_of_le hv₀_le] at hv
        simpa [one_div] using Real.hasDerivAt_log (lt_of_lt_of_le hv₀_pos (Set.mem_Icc.mp hv).1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_inv.intervalIntegrable,
        ← Real.log_div hlogM_pos.ne' hv₀_pos.ne']
      congr 1; dsimp [v₀]; field_simp [hlogM_pos.ne', hδ_pos.ne']
    have hint_A1sq : IntegrableOn (fun v : ℝ => ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v)))
        (Set.Icc (Real.log 2) (Real.log (M : ℝ))) := by
      have hmeas : Measurable (fun v : ℝ => ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) :=
        ((measurable_A1_sum g).norm.pow_const 2).div (by fun_prop)
      refine (integrableOn_const (C := Real.log (M : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      obtain ⟨hv1, hv2⟩ := hv
      have hv_pos : 0 < v := lt_of_lt_of_le (Real.log_pos (by norm_num)) hv1
      rw [Real.norm_of_nonneg (by positivity)]
      have hA2 : ‖A1_sum g v‖ ^ 2 ≤ v ^ 2 * Real.exp (2 * v) := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_A1_sum_le hg hv_pos.le) 2
        rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at this
      have hdiv : ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v)) ≤ v := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show v * (v * Real.exp (2 * v)) = v ^ 2 * Real.exp (2 * v) by ring]
      exact hdiv.trans hv2
    have hpt_amgm : ∀ v ∈ Set.Icc v₀ (Real.log (M : ℝ)),
        ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) ≤
          (lam / 2) * (‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) + (1 / (2 * lam) + 5) * (1 / v) := by
      intro v hv
      have hv_ge : Real.log 2 ≤ v := hv₀_ge_log2.trans (Set.mem_Icc.mp hv).1
      have hv_pos : 0 < v := lt_of_lt_of_le (Real.log_pos (by norm_num)) hv_ge
      have hS := norm_S_sum_le_A1_div hg hv_ge
      have h1 : ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) ≤
          (‖A1_sum g v‖ / (v * Real.exp v)) + 5 * (1 / v) := by
        have hmul := mul_le_mul_of_nonneg_right hS (Real.exp_pos (-v)).le
        refine hmul.trans_eq ?_
        rw [add_mul, Real.exp_neg]
        field_simp [hv_pos.ne', (Real.exp_pos v).ne']
      have h2 : ‖A1_sum g v‖ / (v * Real.exp v) ≤
          (lam / 2) * (‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) + (1 / (2 * lam)) * (1 / v) := by
        set a : ℝ := ‖A1_sum g v‖ / (Real.sqrt v * Real.exp v)
        set b : ℝ := 1 / Real.sqrt v
        have hab : a * b = ‖A1_sum g v‖ / (v * Real.exp v) := by
          dsimp [a, b]; field_simp [(Real.sqrt_pos.mpr hv_pos).ne', (Real.exp_pos v).ne']
          rw [Real.sq_sqrt hv_pos.le]
        have ha2 : a ^ 2 = ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v)) := by
          dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt hv_pos.le, ← Real.exp_nat_mul]; push_cast; rfl
        have hb2 : b ^ 2 = 1 / v := by
          dsimp [b]; rw [div_pow, one_pow, Real.sq_sqrt hv_pos.le]
        have hamgm : a * b ≤ (lam / 2) * a ^ 2 + (1 / (2 * lam)) * b ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt lam * a - (1 / Real.sqrt lam) * b) ^ 2 := sq_nonneg _
          have h1' : (Real.sqrt lam * a - (1 / Real.sqrt lam) * b) ^ 2 =
              lam * a ^ 2 - 2 * (a * b) + (1 / lam) * b ^ 2 := by
            ring_nf
            rw [Real.sq_sqrt hlam_pos.le]
            have hne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
            field_simp [hne]; rw [Real.sq_sqrt hlam_pos.le]; ring
          have hhalf : (1 / (2 * lam)) * b ^ 2 = (1 / 2) * ((1 / lam) * b ^ 2) := by ring
          linarith
        rw [hab, ha2, hb2] at hamgm; exact hamgm
      linarith
    have hsub_log2 : Set.Icc v₀ (Real.log (M : ℝ)) ⊆ Set.Icc (Real.log 2) (Real.log (M : ℝ)) :=
      Set.Icc_subset_Icc_left hv₀_ge_log2
    have hmono := setIntegral_mono_on (hint_S_full.mono_set (Set.Icc_subset_Icc_left hv₀_pos.le))
      (((hint_A1sq.mono_set hsub_log2).const_mul _).add (hint_inv.const_mul _)) measurableSet_Icc hpt_amgm
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add ((hint_A1sq.mono_set hsub_log2).const_mul _) (hint_inv.const_mul _),
      integral_const_mul, integral_const_mul, hval_inv] at hmono
    have hA1_nn : ∀ᵐ v ∂volume.restrict (Set.Icc (Real.log 2) (Real.log (M : ℝ))),
        0 ≤ ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hv_pos : 0 < v := lt_of_lt_of_le (Real.log_pos (by norm_num)) hv.1
      positivity
    have hA1_le : (∫ v in Set.Icc v₀ (Real.log (M : ℝ)), ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) ≤
        C_T * (Real.log (M : ℝ)) ^ 2 * Δ₀ ^ 2 :=
      (setIntegral_mono_set hint_A1sq hA1_nn (Filter.Eventually.of_forall fun _ h => hsub_log2 h)).trans hTen_sq
    have h1 : (lam / 2) * (C_T * (Real.log (M : ℝ)) ^ 2 * Δ₀ ^ 2) + (1 / (2 * lam)) * Real.log (1 / δ) =
        Real.sqrt C_T * Real.log (M : ℝ) * Δ₀ * Real.sqrt (Real.log (1 / δ)) := by
      dsimp only [lam]
      have hCT_ne : Real.sqrt C_T ≠ 0 := (Real.sqrt_pos.mpr hCT_pos).ne'
      have hlog_ne : Real.sqrt (Real.log (1 / δ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_inv_δ_pos).ne'
      field_simp [hCT_ne, hlog_ne, hlogM_pos.ne', hΔ₀_pos.ne']
      rw [Real.sq_sqrt hCT_pos.le, Real.sq_sqrt hlog_inv_δ_pos.le]; ring
    have h2 := mul_le_mul_of_nonneg_left hA1_le (show 0 ≤ lam / 2 by positivity)
    linarith [hmono, h1, h2]
  linarith [hsplit_int, hpart_lo, hpart_hi]

/-- Halász Mean-Value Theorem for 1-bounded multiplicative `g` vanishing on powers of `2` (`g(2^k) = 0`). -/
theorem halasz_odd_bound :
    ∃ C_odd : ℝ, 0 < C_odd ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ (g : ℕ → ℂ) (T : ℝ),
        (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) →
        (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b) →
        g 1 = 1 → (∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) → 1 ≤ T →
        ‖S_sum g M‖ ≤ (M : ℝ) * C_odd *
          (Real.exp (-(1 / 20 : ℝ) *
            sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
              r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
                (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}) +
            T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_T, hCT_pos, hTen⟩ := tenenbaum_A1_L2_bound
  -- Choose M₀ so that log M ≥ 256 (hence (log M)^(-1/4) ≤ 1/4, (log M)^(3/4) ≥ 64 ≥ log 2, 16*(log M)^(1/2) ≤ M)
  -- Actually M ≥ ⌈exp 256⌉₊ works cleanly; prove ∃ M₀ via Tendsto!
  have hex_M₀ : ∃ M₀ : ℕ, 256 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (256 : ℝ) ≤ Real.log (M : ℝ) ∧ 16 * Real.sqrt (Real.log (M : ℝ)) ≤ (M : ℝ) := by
    refine ⟨max 256 ⌈Real.exp 256⌉₊, le_max_left _ _, fun M hM => ?_⟩
    have hM_exp : Real.exp 256 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 256 _).trans hM))
    have hlogM : (256 : ℝ) ≤ Real.log (M : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 256) hM_exp
    have hsqrt : 16 * Real.sqrt (Real.log (M : ℝ)) ≤ (M : ℝ) := by
      have hM_ge : (256 ^ 2 : ℝ) ≤ (M : ℝ) := by
        have h256 : (256 : ℝ) ≤ Real.exp 16 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (256 : ℝ) = 2 ^ 8 := by norm_num
            _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he1 8
            _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp 16 := Real.exp_le_exp.mpr (by norm_num)
        have h256_sq : (256 ^ 2 : ℝ) ≤ Real.exp 32 := by
          calc (256 ^ 2 : ℝ) ≤ (Real.exp 16) ^ 2 := pow_le_pow_left₀ (by norm_num) h256 2
            _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
        exact h256_sq.trans ((Real.exp_le_exp.mpr (by norm_num : (32 : ℝ) ≤ 256)).trans hM_exp)
      have hlog_le_M : 256 * Real.log (M : ℝ) ≤ (M : ℝ) ^ 2 := by
        have h := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < (M : ℝ))
        nlinarith
      have hrt := Real.sqrt_le_sqrt hlog_le_M
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 256), show Real.sqrt 256 = 16 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
        Real.sqrt_sq (by positivity)] at hrt
      exact hrt
    exact ⟨hlogM, hsqrt⟩
  obtain ⟨M₀, hM₀_256, hM₀_all⟩ := hex_M₀
  let C_odd : ℝ := 100000 + 10000 * Real.sqrt C_T + 1000 * (Real.log 16 + mertensOneBound)
  have hCodd_pos : 0 < C_odd := by
    dsimp [C_odd]
    linarith [Real.sqrt_nonneg C_T, mertensOneBound_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
  refine ⟨C_odd, hCodd_pos, M₀, ?_⟩
  intro M hM g T hg hg_mul hg1 hg2 hT
  obtain ⟨hlogM_256, h16sqrt⟩ := hM₀_all M hM
  have hM_ge256 : 256 ≤ M := hM₀_256.trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  set D_inf : ℝ := sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
    r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}
  have hD_nn : 0 ≤ D_inf := by
    refine Real.sInf_nonneg ?_
    rintro r ⟨t, _, rfl⟩
    refine Finset.sum_nonneg fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
        ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hg p hpp.pos
    exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm]) (Nat.cast_nonneg p)
  set Δ₀ : ℝ := Real.exp (-(1 / 4 : ℝ) * D_inf) + T ^ (-(1 / 2 : ℝ))
  have hΔ₀_pos : 0 < Δ₀ := by positivity
  have hsqrt_Δ₀ : Real.sqrt Δ₀ ≤ Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) := by
    have h1 : Real.sqrt Δ₀ ≤ Real.sqrt (Real.exp (-(1 / 4 : ℝ) * D_inf)) + Real.sqrt (T ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_le_left (by positivity)]
      have ha : 0 ≤ Real.sqrt (Real.exp (-(1 / 4 : ℝ) * D_inf)) := Real.sqrt_nonneg _
      have hb : 0 ≤ Real.sqrt (T ^ (-(1 / 2 : ℝ))) := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (Real.exp (-(1 / 4 : ℝ) * D_inf)) + Real.sqrt (T ^ (-(1 / 2 : ℝ)))) ^ 2 =
          Real.exp (-(1 / 4 : ℝ) * D_inf) + T ^ (-(1 / 2 : ℝ)) +
          2 * Real.sqrt (Real.exp (-(1 / 4 : ℝ) * D_inf)) * Real.sqrt (T ^ (-(1 / 2 : ℝ))) := by
        ring_nf; rw [Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (by positivity)]; ring
      dsimp [Δ₀]; nlinarith
    have h2 : Real.sqrt (Real.exp (-(1 / 4 : ℝ) * D_inf)) ≤ Real.exp (-(1 / 20 : ℝ) * D_inf) := by
      rw [← Real.exp_half]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.sqrt (T ^ (-(1 / 2 : ℝ))) = T ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
    linarith
  -- Case 1: Δ₀ ≥ 1 / 16 → trivial bound ‖S_sum g M‖ ≤ M!
  by_cases hbig : (1 / 16 : ℝ) ≤ Δ₀
  · have htriv := norm_S_sum_le hg M
    have hrt_ge : (1 / 4 : ℝ) ≤ Real.sqrt Δ₀ := by
      rw [Real.le_sqrt (by norm_num) hΔ₀_pos.le]; norm_num; exact hbig
    have h1 : (1 : ℝ) ≤ 4 * (Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
      have : 0 ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by positivity
      linarith
    have hC4 : (4 : ℝ) ≤ C_odd := by
      dsimp [C_odd]
      linarith [Real.sqrt_nonneg C_T, mertensOneBound_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
    have hE_nn : 0 ≤ Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      positivity
    have hCE : (1 : ℝ) ≤ C_odd * (Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
      nlinarith [h1, hC4, hE_nn]
    calc
      ‖S_sum g M‖ ≤ (M : ℝ) := htriv
      _ = (M : ℝ) * 1 := (mul_one _).symm
      _ ≤ (M : ℝ) * (C_odd * (Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hCE hM_pos.le
      _ = (M : ℝ) * C_odd * (Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
          ring
  · push Not at hbig
    -- Case 2: Δ₀ < 1 / 16; set δ := max ((log M)^(-1/4)) (√Δ₀) ∈ (0, 1/4]
    set δ : ℝ := max ((Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) (Real.sqrt Δ₀)
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hlog_m14_le : (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
      have h256 : (4 : ℝ) ≤ (256 : ℝ) ^ (1 / 4 : ℝ) := by
        have h4 : (4 : ℝ) ^ (4 : ℕ) = 256 := by norm_num
        rw [← h4, ← Real.rpow_natCast (4 : ℝ), ← Real.rpow_mul (by norm_num)]
        norm_num
      have h4le : (4 : ℝ) ≤ (Real.log (M : ℝ)) ^ (1 / 4 : ℝ) :=
        h256.trans (Real.rpow_le_rpow (by norm_num) hlogM_256 (by norm_num))
      rw [Real.rpow_neg hlogM_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4le
    have hsqrt_lt14 : Real.sqrt Δ₀ ≤ 1 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
    have hδ_le14 : δ ≤ 1 / 4 := max_le hlog_m14_le hsqrt_lt14
    have hδ_ge_log : (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ δ := le_max_left _ _
    have hδ_ge_rt : Real.sqrt Δ₀ ≤ δ := le_max_right _ _
    have h16_le_M : 16 / (δ ^ 2) ≤ (M : ℝ) := by
      have hsq_ge : (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ δ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hδ_ge_log 2
        rwa [← Real.rpow_natCast ((Real.log (M : ℝ)) ^ _), ← Real.rpow_mul hlogM_pos.le,
          show -(1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num] at h1
      have hdiv : 16 / (δ ^ 2) ≤ 16 * Real.sqrt (Real.log (M : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log (M : ℝ)) * δ ^ 2 := by
          have h2 : Real.sqrt (Real.log (M : ℝ)) * (Real.log (M : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlogM_pos]; norm_num
          nlinarith [Real.sqrt_nonneg (Real.log (M : ℝ))]
        linarith
      exact hdiv.trans h16sqrt
    -- Step A: Bound ∫_0^{log M} ‖S(⌊e^v⌋)‖ e^{-v} dv via split at v₀ = δ * log M + AM-GM Cauchy–Schwarz!
    have hv₀_ge_log2 : Real.log 2 ≤ δ * Real.log (M : ℝ) := by
      have h1 : (Real.log (M : ℝ)) ^ (3 / 4 : ℝ) ≤ δ * Real.log (M : ℝ) := by
        have := mul_le_mul_of_nonneg_right hδ_ge_log hlogM_pos.le
        refine (le_of_eq ?_).trans this
        rw [← Real.rpow_add_one hlogM_pos.ne']; congr 1; norm_num
      have h2 : (1 : ℝ) ≤ (Real.log (M : ℝ)) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
      linarith
    have hTen_M := hTen g hg hg_mul hg1 hg2 M T (by omega : 64 ≤ M) hT
    have hTen_sq : (∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)),
          ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) ≤ C_T * (Real.log (M : ℝ)) ^ 2 * Δ₀ ^ 2 := by
      have hΔ_sq : Real.exp (-(1 / 2 : ℝ) * D_inf) + 1 / T ≤ Δ₀ ^ 2 := by
        have h1 : (Real.exp (-(1 / 4 : ℝ) * D_inf)) ^ 2 = Real.exp (-(1 / 2 : ℝ) * D_inf) := by
          rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
        have h2 : (T ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / T := by
          rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul (by linarith : 0 ≤ T),
            show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
        dsimp [Δ₀]; nlinarith [Real.exp_pos (-(1 / 4 : ℝ) * D_inf), show (0 : ℝ) ≤ T ^ (-(1 / 2 : ℝ)) by positivity]
      exact hTen_M.trans (mul_le_mul_of_nonneg_left hΔ_sq (by positivity))
    have hI_full := halasz_odd_integral_bound hCT_pos hg hlogM_pos hδ_pos hΔ₀_pos hδ_le14 hv₀_ge_log2 hTen_sq
    -- Step B: Combine everything into ‖S_sum g M‖ ≤ ‖A1_sum g (log M)‖ / log M + 5 M / log M!
    have hlogM_ge2 : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ M))
    have hS_to_A1 := norm_S_sum_le_A1_div hg hlogM_ge2
    rw [Real.exp_log hM_pos, Nat.floor_natCast] at hS_to_A1
    have hA1_to_P := norm_A1_sum_le_prime_sum hg hg_mul hg1 hg2 (by omega : 2 ≤ M)
    have hP_to_I := sum_prime_log_S_le_integral hg hM_ge256 hδ_pos hδ_le14 h16_le_M
    -- Clean scalar bounds on Δ₀ * √(log(1/δ)) ≤ δ and log(1/δ) / log M ≤ δ!
    have hlog_inv_le : Real.log (1 / δ) ≤ 1 / δ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity)]
    have hsqrt_log_le : Real.sqrt (Real.log (1 / δ)) ≤ 1 / Real.sqrt δ :=
      (Real.sqrt_le_sqrt hlog_inv_le).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
    have hΔ_sqrt_log : Δ₀ * Real.sqrt (Real.log (1 / δ)) ≤ δ := by
      have h1 : Δ₀ ≤ δ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hδ_ge_rt 2
        rwa [Real.sq_sqrt hΔ₀_pos.le] at this
      have h2 : Δ₀ * Real.sqrt (Real.log (1 / δ)) ≤ δ ^ 2 * (1 / Real.sqrt δ) :=
        mul_le_mul h1 hsqrt_log_le (Real.sqrt_nonneg _) (by positivity)
      have h3 : δ ^ 2 * (1 / Real.sqrt δ) ≤ δ := by
        rw [mul_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hδ_pos)]
        have hδ_le_rt : δ ≤ Real.sqrt δ := by
          rw [Real.le_sqrt hδ_pos.le hδ_pos.le]
          have : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
          linarith [sq δ]
        have hmul := mul_le_mul_of_nonneg_left hδ_le_rt hδ_pos.le
        linarith [sq δ]
      exact h2.trans h3
    have hlog_inv_div : Real.log (1 / δ) / Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      have h1 : 1 / δ ≤ (Real.log (M : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ hδ_pos]
        have hmul := mul_le_mul_of_nonneg_left hδ_ge_log (show 0 ≤ (Real.log (M : ℝ)) ^ (1 / 4 : ℝ) by positivity)
        rwa [← Real.rpow_add hlogM_pos, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by norm_num, Real.rpow_zero] at hmul
      have h2 : Real.log (1 / δ) / Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(3 / 4 : ℝ)) := by
        calc
          Real.log (1 / δ) / Real.log (M : ℝ)
            ≤ (Real.log (M : ℝ)) ^ (1 / 4 : ℝ) / Real.log (M : ℝ) :=
              div_le_div_of_nonneg_right (hlog_inv_le.trans h1) hlogM_pos.le
          _ = (Real.log (M : ℝ)) ^ (-(3 / 4 : ℝ)) := by
              rw [← Real.rpow_sub_one hlogM_pos.ne']; congr 1; norm_num
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hinv_logM : 1 / Real.log (M : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hδ_le_sum : δ ≤ Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) :=
      max_le (by linarith [Real.exp_pos (-(1 / 20 : ℝ) * D_inf), show (0 : ℝ) ≤ T ^ (-(1 / 4 : ℝ)) by positivity])
        (hsqrt_Δ₀.trans (by linarith [show (0 : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) by positivity]))
    have hI_div_log : (∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) /
          Real.log (M : ℝ) ≤ (1 + Real.sqrt C_T) * δ + 5 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
      have hb := div_le_div_of_nonneg_right hI_full hlogM_pos.le
      have ha : (δ * Real.log (M : ℝ) +
            Real.sqrt C_T * Real.log (M : ℝ) * Δ₀ * Real.sqrt (Real.log (1 / δ)) +
            5 * Real.log (1 / δ)) / Real.log (M : ℝ) =
          δ + Real.sqrt C_T * (Δ₀ * Real.sqrt (Real.log (1 / δ))) + 5 * (Real.log (1 / δ) / Real.log (M : ℝ)) := by
        field_simp [hlogM_pos.ne']
      rw [ha] at hb
      have hc := mul_le_mul_of_nonneg_left hΔ_sqrt_log (Real.sqrt_nonneg C_T)
      linarith
    -- Put all pieces together!
    set E_rhs : ℝ := Real.exp (-(1 / 20 : ℝ) * D_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))
    have hE_ge_log : (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ E_rhs := by
      dsimp [E_rhs]; linarith [Real.exp_pos (-(1 / 20 : ℝ) * D_inf), show (0 : ℝ) ≤ T ^ (-(1 / 4 : ℝ)) by positivity]
    have hA1_div : ‖A1_sum g (Real.log (M : ℝ))‖ / Real.log (M : ℝ) ≤
        (M : ℝ) * ((2 + Real.log 16 + mertensOneBound + 736 + 1600) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) +
          (480 + 320 * (1 + Real.sqrt C_T)) * δ) := by
      have h1 : ‖A1_sum g (Real.log (M : ℝ))‖ ≤
          (M : ℝ) * (2 * Real.log (1 / δ) + (Real.log 16 + mertensOneBound + 736) +
            480 * δ * Real.log (M : ℝ) +
            320 * ∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) := by
        linarith [hA1_to_P, hP_to_I]
      have h2 := div_le_div_of_nonneg_right h1 hlogM_pos.le
      have hrew : ((M : ℝ) * (2 * Real.log (1 / δ) + (Real.log 16 + mertensOneBound + 736) +
            480 * δ * Real.log (M : ℝ) +
            320 * ∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v))) / Real.log (M : ℝ) =
          (M : ℝ) * (2 * (Real.log (1 / δ) / Real.log (M : ℝ)) +
            (Real.log 16 + mertensOneBound + 736) * (1 / Real.log (M : ℝ)) +
            480 * δ +
            320 * ((∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) / Real.log (M : ℝ))) := by
        field_simp [hlogM_pos.ne']
      rw [hrew] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ hM_pos.le)
      have hm1 := mul_le_mul_of_nonneg_left hinv_logM
        (show 0 ≤ Real.log 16 + mertensOneBound + 736 by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16), mertensOneBound_pos])
      linarith [hlog_inv_div, hm1, hI_div_log]
    have h5_div : 5 * (M : ℝ) / Real.log (M : ℝ) ≤ (M : ℝ) * (5 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
      rw [show 5 * (M : ℝ) / Real.log (M : ℝ) = (M : ℝ) * (5 * (1 / Real.log (M : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
    have hcomb : ‖S_sum g M‖ ≤ (M : ℝ) * ((2343 + Real.log 16 + mertensOneBound + 480 + 320 * (1 + Real.sqrt C_T)) * E_rhs) := by
      have ha : 0 ≤ 2 + Real.log 16 + mertensOneBound + 736 + 1600 + 5 := by
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16), mertensOneBound_pos]
      have hb : 0 ≤ 480 + 320 * (1 + Real.sqrt C_T) := by positivity
      have hm_a := mul_le_mul_of_nonneg_left hE_ge_log ha
      have hm_b := mul_le_mul_of_nonneg_left hδ_le_sum hb
      have h1 : (2 + Real.log 16 + mertensOneBound + 736 + 1600 + 5) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) +
          (480 + 320 * (1 + Real.sqrt C_T)) * δ ≤
          (2343 + Real.log 16 + mertensOneBound + 480 + 320 * (1 + Real.sqrt C_T)) * E_rhs := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hM_pos.le
      linarith [hS_to_A1, hA1_div, h5_div, h2]
    refine hcomb.trans ?_
    have hC_ge : 2343 + Real.log 16 + mertensOneBound + 480 + 320 * (1 + Real.sqrt C_T) ≤ C_odd := by
      dsimp [C_odd]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16), mertensOneBound_pos, Real.sqrt_nonneg C_T]
    have hE_nn : 0 ≤ E_rhs := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_ge hE_nn) hM_pos.le
    linarith [show (M : ℝ) * (C_odd * E_rhs) = (M : ℝ) * C_odd * E_rhs by ring]

/-! ## Section 5: Peeling Powers of `2` → Full Halász Mean-Value Theorem (`c_H = 1/20`) -/

/-- **Halász Mean-Value Theorem** (full 1-bounded multiplicative `h` with `h 1 = 1`, explicit `c_H = 1 / 20`):
matches `L1Interface.HalaszMeanValueHyp` verbatim. -/
theorem halasz_mean_value_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∀ (h : ℕ → ℂ) (T : ℝ),
        (∀ n : ℕ, 0 < n → ‖h n‖ ≤ 1) →
        (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → h (a * b) = h a * h b) →
        h 1 = 1 → 1 ≤ T →
        ‖∑ n ∈ Finset.Icc 1 M, h n‖ ≤
          (M : ℝ) * C *
            (Real.exp (-(1 / 20 : ℝ) *
              sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
                r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
                  (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}) +
              T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_odd, hCodd_pos, M₁, hOdd⟩ := halasz_odd_bound
  let C_shift : ℝ := 1 + 2 * Real.log 2 + 8 * mertensOneBound
  let C_fin : ℝ := 4 * C_odd * Real.exp (C_shift / 20) + 4
  -- Choose M₀ so that √M ≥ max M₁ 4 and (log M)^(1/2) ≤ √M (i.e. log M ≤ M) and log M ≥ 4
  let M₀ : ℕ := max ((max M₁ 4) ^ 2) 64
  refine ⟨C_fin, by positivity, M₀, ?_⟩
  intro M hM h T hh_bdd hh_mul hh1 hT
  have hM_ge64 : 64 ≤ M := (le_max_right _ 64).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_ge4 : 4 ≤ Real.log (M : ℝ) := by
    have he4 : Real.exp 4 ≤ 64 := by
      have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have : (2.8 : ℝ) ^ 4 < 64 := by norm_num
      nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans (by exact_mod_cast hM_ge64))
  -- Define odd restriction g m = if Odd m then h m else 0
  let g : ℕ → ℂ := fun m => if Odd m then h m else 0
  have hg_bdd : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1 := fun n hn => by
    dsimp [g]
    split_ifs
    · exact hh_bdd n hn
    · simp
  have hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b := fun a b ha hb hcop => by
    dsimp [g]
    by_cases hao : Odd a <;> by_cases hbo : Odd b
    · have hab : Odd (a * b) := hao.mul hbo
      simp only [hab, hao, hbo, ↓reduceIte]; exact hh_mul a b ha hb hcop
    · have hne : ¬ Odd (a * b) := fun hab => hbo ((Nat.odd_mul.mp hab).2)
      simp only [hne, hao, hbo, ↓reduceIte, mul_zero]
    · have hne : ¬ Odd (a * b) := fun hab => hao ((Nat.odd_mul.mp hab).1)
      simp only [hne, hao, hbo, ↓reduceIte, zero_mul]
    · have hne : ¬ Odd (a * b) := fun hab => hao ((Nat.odd_mul.mp hab).1)
      simp only [hne, hao, hbo, ↓reduceIte, zero_mul]
  have hg1 : g 1 = 1 := by simp [g, odd_one, hh1]
  have hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0 := fun k hk => by
    dsimp [g]
    have hnot : ¬ Odd (2 ^ k) := by
      rw [Nat.not_odd_iff_even]
      exact Even.pow_of_ne_zero even_two (by omega)
    simp [hnot]
  -- Peel 2^a from every n ∈ Icc 1 M: n = 2^a * m with Odd m
  let K : ℕ := Nat.log 2 M + 1
  have hpeel : (∑ n ∈ Finset.Icc 1 M, h n) =
      ∑ a ∈ Finset.range K, h (2 ^ a) * S_sum g (M / 2 ^ a) := by
    have hmaps : ∀ n ∈ Finset.Icc 1 M, n.factorization 2 ∈ Finset.range K := fun n hn => by
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      have hpow_le : 2 ^ n.factorization 2 ≤ M := (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 (Nat.ordProj_dvd n 2)).trans hnM
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow_le))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun a ha => ?_
    unfold S_sum
    rw [Finset.mul_sum]
    have hfilt : (∑ m ∈ Finset.Icc 1 (M / 2 ^ a), h (2 ^ a) * g m) =
        ∑ m ∈ (Finset.Icc 1 (M / 2 ^ a)).filter Odd, h (2 ^ a) * h m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by dsimp [g]; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun n _ => n / 2 ^ a) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hfac⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnI
      have hpow_dvd : 2 ^ a ∣ n := hfac ▸ Nat.ordProj_dvd n 2
      have hodd : Odd (n / 2 ^ a) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        exact hfac ▸ Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hpow_dvd) (pow_pos (by norm_num) a),
        Nat.div_le_div_right hnM⟩, hodd⟩
    · intro n₁ h1 n₂ h2 heq
      have hd1 : 2 ^ a ∣ n₁ := (Finset.mem_filter.mp h1).2 ▸ Nat.ordProj_dvd n₁ 2
      have hd2 : 2 ^ a ∣ n₂ := (Finset.mem_filter.mp h2).2 ▸ Nat.ordProj_dvd n₂ 2
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd1).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd2
    · intro m hm
      obtain ⟨hmI, hmodd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hmI
      have hnot2 : ¬ 2 ∣ m := by rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even]; exact fun h => h hmodd
      refine ⟨2 ^ a * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos (by norm_num) a) hm1,
        (Nat.mul_le_mul_left _ hmM).trans (Nat.mul_div_le M (2 ^ a))⟩, ?_⟩, Nat.mul_div_cancel_left m (pow_pos (by norm_num) a)⟩
      rw [Nat.factorization_mul (pow_pos (by norm_num) a).ne' (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul, Nat.prime_two.factorization_self, mul_one]
    · intro n hn
      obtain ⟨hnI, hfac⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hpow_dvd : 2 ^ a ∣ n := hfac ▸ Nat.ordProj_dvd n 2
      have hnot2 : ¬ 2 ∣ n / 2 ^ a := hfac ▸ Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      have hcop : Nat.Coprime (2 ^ a) (n / 2 ^ a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left a
      have hm_pos : 0 < n / 2 ^ a := Nat.div_pos (Nat.le_of_dvd hn1 hpow_dvd) (pow_pos (by norm_num) a)
      conv_lhs => rw [← Nat.mul_div_cancel' hpow_dvd]
      exact hh_mul (2 ^ a) (n / 2 ^ a) (pow_pos (by norm_num) a) hm_pos hcop
  rw [hpeel]
  -- Split a ∈ range K at 2^a ≤ ⌊√(log M)⌋₊
  let A_cut : ℕ := ⌊Real.sqrt (Real.log (M : ℝ))⌋₊
  let S_lo := (Finset.range K).filter (fun a => 2 ^ a ≤ A_cut)
  let S_hi := (Finset.range K).filter (fun a => ¬ 2 ^ a ≤ A_cut)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun a => 2 ^ a ≤ A_cut)]
  refine (norm_add_le _ _).trans ?_
  -- Tail S_hi: 2^a > A_cut ≥ √(log M) / 2 → ∑ (M / 2^a) ≤ 4 M / √(log M) ≤ 4 M (log M)^(-1/4)
  have htail_bd : ‖∑ a ∈ S_hi, h (2 ^ a) * S_sum g (M / 2 ^ a)‖ ≤ 4 * (M : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    by_cases hhi0 : S_hi = ∅
    · rw [hhi0, Finset.sum_empty]; positivity
    · have hne : S_hi.Nonempty := Finset.nonempty_iff_ne_empty.mpr hhi0
      let a₀ := S_hi.min' hne
      have ha₀_mem := Finset.min'_mem S_hi hne
      have ha₀_gt : A_cut < 2 ^ a₀ := Nat.lt_of_not_ge (Finset.mem_filter.mp ha₀_mem).2
      have h2a0_ge : Real.sqrt (Real.log (M : ℝ)) ≤ ((2 ^ a₀ : ℕ) : ℝ) := by
        have h1 : Real.sqrt (Real.log (M : ℝ)) < (A_cut : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (A_cut : ℝ) + 1 ≤ ((2 ^ a₀ : ℕ) : ℝ) := by exact_mod_cast ha₀_gt
        linarith
      have hterm : ∀ a ∈ S_hi, ‖h (2 ^ a) * S_sum g (M / 2 ^ a)‖ ≤ (M : ℝ) * ((1 / 2 : ℝ) ^ a) := by
        intro a _
        rw [norm_mul]
        have h1 := hh_bdd (2 ^ a) (pow_pos (by norm_num) a)
        have h2 : ‖S_sum g (M / 2 ^ a)‖ ≤ (M : ℝ) / ((2 ^ a : ℕ) : ℝ) := (norm_S_sum_le hg_bdd _).trans Nat.cast_div_le
        calc
          ‖h (2 ^ a)‖ * ‖S_sum g (M / 2 ^ a)‖ ≤ 1 * ((M : ℝ) / ((2 ^ a : ℕ) : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = (M : ℝ) * ((1 / 2 : ℝ) ^ a) := by push_cast; rw [one_div_pow]; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      have hsub_hi : S_hi ⊆ Finset.Ico a₀ K := fun a ha =>
        Finset.mem_Ico.mpr ⟨Finset.min'_le S_hi a ha, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩
      have hsum_2 : (∑ a ∈ S_hi, (1 / 2 : ℝ) ^ a) ≤ 2 / ((2 ^ a₀ : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun _ _ _ => by positivity)).trans ?_
        have hrew : (∑ a ∈ Finset.Ico a₀ K, (1 / 2 : ℝ) ^ a) =
            (1 / 2 : ℝ) ^ a₀ * ∑ j ∈ Finset.range (K - a₀), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun a _ => a - a₀) ?_ ?_ ?_ ?_
          · intro a ha; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ha; exact Finset.mem_range.mpr (by omega)
          · intro a₁ h1 a₂ h2 heq; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
          · intro j hj; refine ⟨j + a₀, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
          · intro a ha; rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp ha).1]
        rw [hrew, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have h1 : ((1 / 2 : ℝ) ^ (K - a₀) - 1) / ((1 / 2 : ℝ) - 1) ≤ 2 := by
          have : ((1 / 2 : ℝ) ^ (K - a₀) - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (K - a₀)) := by ring
          rw [this]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (K - a₀)]
        calc
          (1 / 2 : ℝ) ^ a₀ * _ ≤ (1 / 2 : ℝ) ^ a₀ * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 / ((2 ^ a₀ : ℕ) : ℝ) := by push_cast; rw [one_div_pow]; ring
      have h2_le : 2 / ((2 ^ a₀ : ℕ) : ℝ) ≤ 4 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
        have h1 : 2 / ((2 ^ a₀ : ℕ) : ℝ) ≤ 2 / Real.sqrt (Real.log (M : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) h2a0_ge
        have h2 : 1 / Real.sqrt (Real.log (M : ℝ)) ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by linarith)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith [show 2 / Real.sqrt (Real.log (M : ℝ)) = 2 * (1 / Real.sqrt (Real.log (M : ℝ))) by ring,
          show (0 : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) by positivity]
      calc
        (M : ℝ) * ∑ a ∈ S_hi, (1 / 2 : ℝ) ^ a ≤ (M : ℝ) * (4 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_2.trans h2_le) hM_pos.le
        _ = 4 * (M : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by ring
  -- Main part S_lo: apply halasz_odd_bound to each M' = M / 2^a (note M' ≥ √M ≥ M₁)!
  set D_M_inf : ℝ := sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
    r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
      (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}
  have hDM_bdd : BddBelow {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
      r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨t, _, rfl⟩
    refine Finset.sum_nonneg fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hnorm : ‖h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
        ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hh_bdd p hpp.pos
    exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm]) (Nat.cast_nonneg p)
  have hmain_bd : ‖∑ a ∈ S_lo, h (2 ^ a) * S_sum g (M / 2 ^ a)‖ ≤
      (M : ℝ) * (4 * C_odd * Real.exp (C_shift / 20)) *
        (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
    refine (norm_sum_le _ _).trans ?_
    have heach : ∀ a ∈ S_lo,
        ‖h (2 ^ a) * S_sum g (M / 2 ^ a)‖ ≤
          ((M : ℝ) * ((1 / 2 : ℝ) ^ a)) * (2 * C_odd * Real.exp (C_shift / 20)) *
            (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
      intro a ha
      have h2a_le : 2 ^ a ≤ A_cut := (Finset.mem_filter.mp ha).2
      have h2a_R : ((2 ^ a : ℕ) : ℝ) ≤ Real.sqrt (Real.log (M : ℝ)) :=
        (by exact_mod_cast h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (A_cut : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
      -- Show M' := M / 2^a ≥ √M / 2 and M' ≥ M₁ and M' ≥ 2!
      set M' : ℕ := M / 2 ^ a
      have hlogM_le_rtM : Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (M : ℝ) / 2 := by
        have h1 : 4 * Real.log (M : ℝ) ≤ (M : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) / 16 by positivity)
          rw [Real.log_div hM_pos.ne' (by norm_num)] at h
          have hlog16 : Real.log 16 ≤ 4 := by
            have : (16 : ℝ) ≤ Real.exp 4 := by
              have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              calc (16 : ℝ) = 2 ^ 4 := by norm_num
                _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he1 4
                _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
            simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
          have hM64R : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge64
          linarith
        have hrt := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hrt
        linarith
      have hM'_ge_rtM : Real.sqrt (M : ℝ) ≤ (M' : ℝ) := by
        have hdiv : (M : ℝ) / ((2 ^ a : ℕ) : ℝ) - 1 < (M' : ℝ) := by
          have hd := Nat.div_add_mod M (2 ^ a)
          have hmod : M % 2 ^ a < 2 ^ a := Nat.mod_lt M (pow_pos (by norm_num) a)
          have hcast : ((2 ^ a : ℕ) : ℝ) * (M' : ℝ) + ((M % 2 ^ a : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hd
          have hmodR : ((M % 2 ^ a : ℕ) : ℝ) < ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hmod
          rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith
        have hratio : 2 * Real.sqrt (M : ℝ) ≤ (M : ℝ) / ((2 ^ a : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          calc
            2 * Real.sqrt (M : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ 2 * Real.sqrt (M : ℝ) * (Real.sqrt (M : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (h2a_R.trans hlogM_le_rtM) (by positivity)
            _ = Real.sqrt (M : ℝ) ^ 2 := by ring
            _ = (M : ℝ) := Real.sq_sqrt hM_pos.le
        have hrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ M))
        linarith
      have hM'_ge_M1 : M₁ ≤ M' := by
        have h1 : ((max M₁ 4 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hM_pos.le]
          have hnat : (max M₁ 4) ^ 2 ≤ M := (le_max_left _ 64).trans hM
          exact_mod_cast hnat
        have h2 : (M₁ : ℝ) ≤ (M' : ℝ) := (by exact_mod_cast le_max_left M₁ 4 : (M₁ : ℝ) ≤ ((max M₁ 4 : ℕ) : ℝ)).trans (h1.trans hM'_ge_rtM)
        exact_mod_cast h2
      have hM'_ge4 : 4 ≤ M' := by
        have h1 : ((max M₁ 4 : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hM_pos.le]
          exact_mod_cast ((le_max_left _ 64).trans hM)
        have h2 : (4 : ℝ) ≤ (M' : ℝ) := (by exact_mod_cast le_max_right M₁ 4 : (4 : ℝ) ≤ ((max M₁ 4 : ℕ) : ℝ)).trans (h1.trans hM'_ge_rtM)
        exact_mod_cast h2
      have hM'_le_M : M' ≤ M := Nat.div_le_self M (2 ^ a)
      -- Compare D_inf(M', g, T) ≥ D_M_inf - C_shift
      set D_g_inf : ℝ := sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 M').filter Nat.Prime,
          (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}
      have hD_shift : D_M_inf - C_shift ≤ D_g_inf := by
        refine le_csInf ⟨_, ⟨0, by simpa using (by linarith : (0 : ℝ) ≤ T), rfl⟩⟩ ?_
        rintro r ⟨t, htT, rfl⟩
        have hDM_le : D_M_inf ≤ ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
            (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ) :=
          csInf_le hDM_bdd ⟨t, htT, rfl⟩
        have hsplit : (Finset.Icc 2 M).filter Nat.Prime =
            (Finset.Icc 2 M').filter Nat.Prime ∪ (Finset.Ioc M' M).filter Nat.Prime := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hle : p ≤ M'
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 2 M').filter Nat.Prime) ((Finset.Ioc M' M).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
        rw [hsplit, Finset.sum_union hdisj] at hDM_le
        -- Compare p ∈ Icc 2 M': g p = h p for all odd primes p ≥ 3, and at p = 2 difference is ≤ 1!
        have hdiff_2 : (∑ p ∈ (Finset.Icc 2 M').filter Nat.Prime,
              (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) -
            (∑ p ∈ (Finset.Icc 2 M').filter Nat.Prime,
              (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ≤ 1 := by
          rw [← Finset.sum_sub_distrib]
          have h2mem : 2 ∈ (Finset.Icc 2 M').filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
          rw [Finset.sum_eq_single 2]
          · have hg2_0 : g 2 = 0 := by simpa using hg2 1 le_rfl
            have hnorm : ‖h 2 * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (2 : ℝ) : ℂ))‖ ≤ 1 := by
              rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (2 : ℝ) : ℂ) =
                ((-(t * Real.log (2 : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hh_bdd 2 (by norm_num)
            have hre : -1 ≤ (h 2 * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (2 : ℝ) : ℂ))).re := by
              linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
            rw [hg2_0, zero_mul, Complex.zero_re, Nat.cast_ofNat]; linarith
          · intro p hp hp2
            have hpp := (Finset.mem_filter.mp hp).2
            have hodd : Odd p := hpp.odd_of_ne_two hp2
            simp [g, hodd]
          · intro h; exact absurd h2mem h
        -- Tail M' < p ≤ M: ≤ 2 * (log(log M / log M') + 4 * mertensOneBound / log M') ≤ 2 log 2 + 8 mertensOneBound
        have htail_D : (∑ p ∈ (Finset.Ioc M' M).filter Nat.Prime,
              (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ≤
            2 * Real.log 2 + 8 * mertensOneBound := by
          have hle2 : (∑ p ∈ (Finset.Ioc M' M).filter Nat.Prime,
                (1 - (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ≤
              2 * ∑ p ∈ (Finset.Ioc M' M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp => ?_
            have hpp := (Finset.mem_filter.mp hp).2
            have hnorm : ‖h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
              rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
                ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hh_bdd p hpp.pos
            have hre : -1 ≤ (h p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re := by
              linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
            rw [show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
          refine hle2.trans ?_
          have hm := sum_inv_primes_Ioc_le (by omega : 2 ≤ M') hM'_le_M
          have hlogM'_ge : Real.log (M : ℝ) / 2 ≤ Real.log (M' : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hM'_ge_rtM
            rwa [Real.log_sqrt hM_pos.le] at h1
          have hlogM'_ge1 : (1 : ℝ) ≤ Real.log (M' : ℝ) := by linarith
          have hrat : Real.log (M : ℝ) / Real.log (M' : ℝ) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hlog_rat : Real.log (Real.log (M : ℝ) / Real.log (M' : ℝ)) ≤ Real.log 2 :=
            Real.log_le_log (by positivity) hrat
          have herr : (4 * mertensOneBound) / Real.log (M' : ℝ) ≤ 4 * mertensOneBound :=
            div_le_self (by linarith [mertensOneBound_pos]) hlogM'_ge1
          linarith
        dsimp only [C_shift]; linarith
      have hexp_sh : Real.exp (-(1 / 20 : ℝ) * D_g_inf) ≤ Real.exp (C_shift / 20) * Real.exp (-(1 / 20 : ℝ) * D_M_inf) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hlogM'_rpow : (Real.log (M' : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
        have hlogM'_ge : Real.log (M : ℝ) / 2 ≤ Real.log (M' : ℝ) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hM'_ge_rtM
          rwa [Real.log_sqrt hM_pos.le] at h1
        calc
          (Real.log (M' : ℝ)) ^ (-(1 / 4 : ℝ))
            ≤ (Real.log (M : ℝ) / 2) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlogM'_ge (by norm_num)
          _ = 2 ^ (1 / 4 : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
              rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
                neg_neg, mul_comm]
          _ ≤ 2 * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      have hodd_M' := hOdd M' hM'_ge_M1 g T hg_bdd hg_mul hg1 hg2 hT
      have hM'_le_div : (M' : ℝ) ≤ (M : ℝ) * ((1 / 2 : ℝ) ^ a) := by
        refine (Nat.cast_div_le (m := M) (n := 2 ^ a) (α := ℝ)).trans_eq ?_
        push_cast; rw [one_div_pow]; ring
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C_shift / 20) := Real.one_le_exp (by
        dsimp [C_shift]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), mertensOneBound_pos])
      rw [norm_mul]
      calc
        ‖h (2 ^ a)‖ * ‖S_sum g M'‖ ≤ 1 * ‖S_sum g M'‖ := mul_le_mul_of_nonneg_right (hh_bdd _ (pow_pos (by norm_num) a)) (norm_nonneg _)
        _ = ‖S_sum g M'‖ := one_mul _
        _ ≤ (M' : ℝ) * C_odd * (Real.exp (-(1 / 20 : ℝ) * D_g_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M' : ℝ)) ^ (-(1 / 4 : ℝ))) := hodd_M'
        _ ≤ ((M : ℝ) * ((1 / 2 : ℝ) ^ a)) * C_odd *
              (2 * Real.exp (C_shift / 20) * (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hM'_le_div hCodd_pos.le) ?_ (by positivity) (by positivity)
            nlinarith [hexp_sh, hlogM'_rpow, hexp_ge1, Real.exp_pos (-(1 / 20 : ℝ) * D_M_inf),
              show (0 : ℝ) ≤ T ^ (-(1 / 4 : ℝ)) by positivity, show (0 : ℝ) ≤ (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) by positivity]
        _ = ((M : ℝ) * ((1 / 2 : ℝ) ^ a)) * (2 * C_odd * Real.exp (C_shift / 20)) *
              (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by ring
    refine (Finset.sum_le_sum heach).trans ?_
    have hsum_2 : (∑ a ∈ S_lo, (1 / 2 : ℝ) ^ a) ≤ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have : ((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by ring
      rw [this]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
    have hfac : (∑ a ∈ S_lo, ((M : ℝ) * ((1 / 2 : ℝ) ^ a)) * (2 * C_odd * Real.exp (C_shift / 20)) *
          (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) =
        (∑ a ∈ S_lo, (1 / 2 : ℝ) ^ a) * ((M : ℝ) * (2 * C_odd * Real.exp (C_shift / 20)) *
          (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)))) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_right hsum_2 (show 0 ≤ (M : ℝ) * (2 * C_odd * Real.exp (C_shift / 20)) *
      (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) by positivity)
    linarith
  have hlog_le : 4 * (M : ℝ) * (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ)) ≤
      (M : ℝ) * 4 * (Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) + (Real.log (M : ℝ)) ^ (-(1 / 4 : ℝ))) := by
    have : 0 ≤ Real.exp (-(1 / 20 : ℝ) * D_M_inf) + T ^ (-(1 / 4 : ℝ)) := by positivity
    nlinarith
  dsimp only [C_fin]
  linarith [hmain_bd, htail_bd, hlog_le]

end
end Conjectures.Goldbach.Ogp07.Mrt

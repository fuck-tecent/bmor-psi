import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtHalaszB

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology MeasureTheory
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

/-! ## Section 3: Real-Line Parseval for `A₁(e^v)` via Gaussian Mollification -/

/-- Log-weighted truncated sum `A₁(e^v) = ∑_{1 ≤ n ≤ ⌊e^v⌋} g(n) log n`. -/
def A1_sum (g : ℕ → ℂ) (v : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, g n * (Real.log (n : ℝ) : ℂ)

lemma measurable_A1_sum (g : ℕ → ℂ) : Measurable (A1_sum g) := by
  let F_nat : ℕ → ℂ := fun N => ∑ n ∈ Finset.Icc 1 N, g n * (Real.log (n : ℝ) : ℂ)
  have h1 : Measurable F_nat := measurable_of_countable F_nat
  have h2 : Measurable (fun v : ℝ => ⌊Real.exp v⌋₊) :=
    Monotone.measurable fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)
  exact h1.comp h2

lemma norm_A1_sum_le {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) {v : ℝ} (hv : 0 ≤ v) :
    ‖A1_sum g v‖ ≤ v * Real.exp v := by
  unfold A1_sum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, ‖g n * (Real.log (n : ℝ) : ℂ)‖ ≤ v := by
    intro n hn
    obtain ⟨hn1, hnhi⟩ := Finset.mem_Icc.mp hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    have hle_exp : (n : ℝ) ≤ Real.exp v := (Nat.cast_le.mpr hnhi).trans (Nat.floor_le (Real.exp_pos v).le)
    have hlog_le : Real.log (n : ℝ) ≤ v := by
      simpa [Real.log_exp] using Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hle_exp
    exact (mul_le_mul (hg n (by omega)) hlog_le hlog_nn zero_le_one).trans_eq (one_mul v)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos v).le) hv

/-- Fourier transform of `v ↦ A₁(e^v) e^{-σ v}` on `(0, ∞)` equals `G₁(σ + i t) / (σ + i t)`. -/
lemma integral_A1_cexp_eq {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (∫ v in Set.Ioi (0 : ℝ), A1_sum g v * Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (v : ℂ))) =
      dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ)) := by
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hs_re : s.re = σ := by simp [s]
  have hs_ne : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hs_re] at this; simp at this; linarith
  -- Expand A1_sum g v * exp(-s v) = ∑' n, (if 1 ≤ n ∧ log n ≤ v then g n * log n * exp(-s v) else 0)
  let hterm : ℕ → ℝ → ℂ := fun n v =>
    if 1 ≤ n ∧ Real.log (n : ℝ) ≤ v then g n * (Real.log (n : ℝ) : ℂ) * Complex.exp (-s * (v : ℂ)) else 0
  have hpt : ∀ v ∈ Set.Ioi (0 : ℝ),
      A1_sum g v * Complex.exp (-s * (v : ℂ)) = ∑' n : ℕ, hterm n v := by
    intro v hv
    unfold A1_sum
    rw [Finset.sum_mul]
    symm
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp v⌋₊)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnhi⟩ := Finset.mem_Icc.mp hn
      have hle : Real.log (n : ℝ) ≤ v := by
        have h1 : (n : ℝ) ≤ Real.exp v := (Nat.cast_le.mpr hnhi).trans (Nat.floor_le (Real.exp_pos v).le)
        simpa [Real.log_exp] using Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h1
      simp [hterm, hn1, hle]
    · intro n hn
      have hnot : ¬ (1 ≤ n ∧ Real.log (n : ℝ) ≤ v) := by
        rintro ⟨hn1, hle⟩
        apply hn
        refine Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor ?_⟩
        have := Real.exp_le_exp.mpr hle
        rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < n))] at this
      simp [hterm, hnot]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  -- Swap ∫_{Ioi 0} and ∑'_n via integral_tsum!
  have hneg_s_re : (-s).re < 0 := by simp [hs_re]; linarith
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (hterm n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n => by
    unfold hterm
    by_cases hn1 : 1 ≤ n
    · have hrew : (fun v : ℝ => if 1 ≤ n ∧ Real.log (n : ℝ) ≤ v then
          g n * (Real.log (n : ℝ) : ℂ) * Complex.exp (-s * (v : ℂ)) else 0) =
          Set.indicator (Set.Ici (Real.log (n : ℝ))) (fun v => g n * (Real.log (n : ℝ) : ℂ) * Complex.exp (-s * (v : ℂ))) := by
        ext v; simp [Set.indicator, hn1]
      rw [hrew]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici
    · have : (fun v : ℝ => if 1 ≤ n ∧ Real.log (n : ℝ) ≤ v then
          g n * (Real.log (n : ℝ) : ℂ) * Complex.exp (-s * (v : ℂ)) else 0) = 0 := by ext v; simp [hn1]
      rw [this]; exact aestronglyMeasurable_zero
  have hint_norm : ∀ n : ℕ,
      (∫⁻ v in Set.Ioi (0 : ℝ), ‖hterm n v‖ₑ) =
        ENNReal.ofReal (‖dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) s n‖ / σ) := by
    intro n
    by_cases hn1 : 1 ≤ n
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hrew : ∀ v : ℝ, ‖hterm n v‖ =
          Set.indicator (Set.Ici (Real.log (n : ℝ)))
            (fun v => ‖g n * (Real.log (n : ℝ) : ℂ)‖ * Real.exp (-σ * v)) v := fun v => by
        unfold hterm
        by_cases hlv : Real.log (n : ℝ) ≤ v
        · simp only [hn1, hlv, and_self, ↓reduceIte]
          rw [Set.indicator_of_mem (Set.mem_Ici.mpr hlv), norm_mul, Complex.norm_exp]
          congr 2; simp [s]
        · simp only [hlv, and_false, ↓reduceIte, norm_zero]
          rw [Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hlv)]
      have hval : (∫ v in Set.Ioi (0 : ℝ), ‖hterm n v‖) =
          ‖dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) s n‖ / σ := by
        simp_rw [hrew]
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, integral_const_mul]
        have hae : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log (n : ℝ)) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log (n : ℝ)) := by
          rw [MeasureTheory.ae_eq_set]
          constructor
          · refine measure_mono_null (t := {(Real.log (n : ℝ))}) (fun x hx => ?_) Real.volume_singleton
            rcases hx with ⟨⟨_, hge⟩, hnotgt⟩
            exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp hnotgt) hge)
          · refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
            exact hx.2 ⟨Set.mem_Ioi.mpr (lt_of_le_of_lt hlog_nn (Set.mem_Ioi.mp hx.1)),
              Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx.1))⟩
        rw [MeasureTheory.setIntegral_congr_set hae,
          integral_exp_mul_Ioi (by linarith : -σ < 0) (Real.log (n : ℝ))]
        simp only [norm_dirTerm, hn1, ↓reduceIte, hs_re]
        rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n))]
        have harg : -σ * Real.log (n : ℝ) = Real.log (n : ℝ) * -σ := by ring
        rw [harg]; field_simp [show σ ≠ 0 by linarith]
      have hint_n : IntegrableOn (fun v => ‖hterm n v‖) (Set.Ioi (0 : ℝ)) := by
        simp_rw [hrew]
        exact ((integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0).const_mul _).indicator measurableSet_Ici
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_n (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      simp_rw [ofReal_norm]
    · have h0 : ∀ v, ‖hterm n v‖ₑ = 0 := fun v => by simp [hterm, hn1]
      simp [h0, dirTerm, hn1]
  have hsum_lint : (∑' n : ℕ, ∫⁻ v in Set.Ioi (0 : ℝ), ‖hterm n v‖ₑ) ≠ ⊤ := by
    simp_rw [hint_norm]
    have hsumG1 := (summable_dirTerm_log_mul hg (by rw [hs_re]; exact hσ1) (by rw [hs_re]; exact hσ2)).div_const σ
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumG1]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hsum_lint]
  unfold dirSeries
  rw [← tsum_div_const]
  refine tsum_congr fun n => ?_
  by_cases hn1 : 1 ≤ n
  · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hrew : hterm n = Set.indicator (Set.Ici (Real.log (n : ℝ)))
        (fun v => g n * (Real.log (n : ℝ) : ℂ) * Complex.exp (-s * (v : ℂ))) := by
      ext v; simp [hterm, Set.indicator, hn1]
    rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Ici, integral_const_mul]
    have hae : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log (n : ℝ)) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log (n : ℝ)) := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null (t := {(Real.log (n : ℝ))}) (fun x hx => ?_) Real.volume_singleton
        rcases hx with ⟨⟨_, hge⟩, hnotgt⟩
        exact Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp hnotgt) hge)
      · refine measure_mono_null (t := ∅) (fun x hx => ?_) measure_empty
        exact hx.2 ⟨Set.mem_Ioi.mpr (lt_of_le_of_lt hlog_nn (Set.mem_Ioi.mp hx.1)),
          Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx.1))⟩
    rw [MeasureTheory.setIntegral_congr_set hae, integral_exp_mul_complex_Ioi hneg_s_re (Real.log (n : ℝ))]
    simp only [dirTerm, hn1, ↓reduceIte, neg_div_neg_eq]
    ring
  · simp [hterm, dirTerm, hn1]

/-- Mollified Fubini step for `parseval_A1_le` at fixed Gaussian width `ε > 0`. -/
private lemma parseval_A1_mollified_le {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2)
    (F : ℝ → ℂ) (hF_def : ∀ v : ℝ, F v = if 0 < v then A1_sum g v * Complex.exp (-(σ : ℂ) * (v : ℂ)) else 0)
    (hF_meas : Measurable F) (hF_int : Integrable F)
    (hRHS_int : Integrable (fun t : ℝ =>
      ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    (∫ v : ℝ, (star (F v) * ∫ u : ℝ, F u * ((gaussKer ε (v - u) : ℝ) : ℂ)).re) ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
  have hF_hat : ∀ t : ℝ, (∫ u : ℝ, F u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) =
      dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ)) := fun t => by
    have hrew : (fun u : ℝ => F u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun u => A1_sum g u * Complex.exp (-((σ : ℂ) + Complex.I * (t : ℂ)) * (u : ℂ))) := by
      ext u; rw [hF_def u]
      by_cases hu : 0 < u
      · simp only [hu, ↓reduceIte]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), mul_assoc, ← Complex.exp_add]; congr 2; ring
      · simp only [hu, ↓reduceIte, zero_mul]
        rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hu)]
    rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioi]
    exact integral_A1_cexp_eq hg hσ1 hσ2 t
  have hdrop : (1 / (2 * Real.pi)) *
      (∫ t : ℝ, Real.exp (-(ε * t ^ 2)) *
        ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine integral_mono ?_ hRHS_int (fun t => ?_)
    · exact hRHS_int.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hRHS_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
            (sq_nonneg _)).trans_eq (one_mul _))
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
        (sq_nonneg _)).trans_eq (one_mul _)
  refine le_trans (le_of_eq ?_) hdrop
  let K : ℝ × ℝ → ℝ → ℂ := fun uv t =>
    star (F uv.1) * F uv.2 * Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2 + Complex.I * ((uv.1 - uv.2 : ℝ) : ℂ) * (t : ℂ))
  have hK_int : Integrable (Function.uncurry K) ((volume.prod volume).prod volume) := by
    have hnorm_K : ∀ p : (ℝ × ℝ) × ℝ, ‖Function.uncurry K p‖ =
        (‖F p.1.1‖ * ‖F p.1.2‖) * Real.exp (-ε * p.2 ^ 2) := fun p => by
      dsimp only [Function.uncurry, K]
      rw [norm_mul, norm_mul, norm_star, Complex.norm_exp]
      congr 1; simp [Complex.mul_re, sq]
    have h_exp : Integrable (fun x : ℝ => Real.exp (-ε * x ^ 2)) volume := integrable_exp_neg_mul_sq hε
    have hprod_int : Integrable (fun p : (ℝ × ℝ) × ℝ => (‖F p.1.1‖ * ‖F p.1.2‖) * Real.exp (-ε * p.2 ^ 2))
        ((volume.prod volume).prod volume) :=
      (hF_int.norm.mul_prod hF_int.norm).mul_prod h_exp
    refine hprod_int.mono' ?_ (Filter.Eventually.of_forall fun p => by rw [hnorm_K])
    dsimp only [Function.uncurry, K]
    refine ((Complex.conjCLE.continuous.measurable.comp (hF_meas.comp (measurable_fst.comp measurable_fst))).mul
      (hF_meas.comp (measurable_snd.comp measurable_fst))).mul ?_ |>.aestronglyMeasurable
    fun_prop
  have h1 : (∫ v : ℝ, (star (F v) * ∫ u : ℝ, F u * ((gaussKer ε (v - u) : ℝ) : ℂ)).re) =
      ((1 / (2 * Real.pi) : ℝ) * (∫ uv : ℝ × ℝ, ∫ t : ℝ, K uv t).re) := by
    have hinner_t : ∀ uv : ℝ × ℝ, (∫ t : ℝ, K uv t) =
        ((2 * Real.pi : ℝ) : ℂ) * (star (F uv.1) * (F uv.2 * ((gaussKer ε (uv.1 - uv.2) : ℝ) : ℂ))) := by
      intro uv
      dsimp only [K]
      rw [integral_const_mul, integral_cexp_neg_mul_sq_add_I_mul hε (uv.1 - uv.2)]
      unfold gaussKer
      have hsq : Real.sqrt (Real.pi / ε) = 2 * Real.pi / Real.sqrt (4 * Real.pi * ε) := by
        have h1 : Real.sqrt (4 * Real.pi * ε) = 2 * Real.sqrt (Real.pi * ε) := by
          rw [show 4 * Real.pi * ε = 4 * (Real.pi * ε) by ring, Real.sqrt_mul (by norm_num)]
          norm_num
        rw [h1, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
        have hspi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hse := (Real.sqrt_pos.mpr hε).ne'
        field_simp [hspi, hse]
        rw [Real.sq_sqrt Real.pi_pos.le]
      rw [hsq]; push_cast; ring
    simp_rw [hinner_t]
    rw [Measure.volume_eq_prod ℝ ℝ, integral_const_mul, MeasureTheory.integral_prod]
    · simp_rw [integral_const_mul]
      have hre_pull : (∫ v : ℝ, (star (F v) * ∫ u : ℝ, F u * ((gaussKer ε (v - u) : ℝ) : ℂ)).re) =
          (∫ v : ℝ, star (F v) * ∫ u : ℝ, F u * ((gaussKer ε (v - u) : ℝ) : ℂ)).re := by
        have hprod2 : Integrable (fun uv : ℝ × ℝ => star (F uv.1) * (F uv.2 * ((gaussKer ε (uv.1 - uv.2) : ℝ) : ℂ)))
            (volume.prod volume) := by
          have := hK_int.integral_prod_left
          have hrew : (fun uv : ℝ × ℝ => star (F uv.1) * (F uv.2 * ((gaussKer ε (uv.1 - uv.2) : ℝ) : ℂ))) =
              fun uv => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, K uv t := by
            ext uv; rw [hinner_t uv]; push_cast; field_simp [Real.pi_ne_zero]
          rw [hrew]; exact this.const_mul _
        have hint_v : Integrable (fun v : ℝ => star (F v) * ∫ u : ℝ, F u * ((gaussKer ε (v - u) : ℝ) : ℂ)) volume := by
          simpa [integral_const_mul] using hprod2.integral_prod_left
        exact Complex.reCLM.integral_comp_comm hint_v
      rw [hre_pull]
      simp [Complex.mul_re]
      field_simp [Real.pi_ne_zero]
    · have := hK_int.integral_prod_left
      have hrew : (fun uv : ℝ × ℝ => star (F uv.1) * (F uv.2 * ((gaussKer ε (uv.1 - uv.2) : ℝ) : ℂ))) =
          fun uv => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, K uv t := by
        ext uv; rw [hinner_t uv]; push_cast; field_simp [Real.pi_ne_zero]
      rw [hrew]; exact this.const_mul _
  have hswap : (∫ uv : ℝ × ℝ, ∫ t : ℝ, K uv t) = ∫ t : ℝ, ∫ uv : ℝ × ℝ, K uv t := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.integral_integral_swap hK_int
  have hinner_uv : ∀ t : ℝ, (∫ uv : ℝ × ℝ, K uv t) =
      ((Real.exp (-(ε * t ^ 2)) *
        ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    have hfactor : ∀ uv : ℝ × ℝ, K uv t =
        Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
          ((star (F uv.1) * Complex.exp (Complex.I * (t : ℂ) * (uv.1 : ℂ))) *
            (F uv.2 * Complex.exp (-Complex.I * (t : ℂ) * (uv.2 : ℂ)))) := fun uv => by
      dsimp only [K]
      have : Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
          (star (F uv.1) * Complex.exp (Complex.I * (t : ℂ) * (uv.1 : ℂ)) *
            (F uv.2 * Complex.exp (-Complex.I * (t : ℂ) * (uv.2 : ℂ)))) =
          star (F uv.1) * F uv.2 *
            (Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2) *
              (Complex.exp (Complex.I * (t : ℂ) * (uv.1 : ℂ)) *
                Complex.exp (-Complex.I * (t : ℂ) * (uv.2 : ℂ)))) := by ring
      rw [this, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hfactor]
    rw [Measure.volume_eq_prod ℝ ℝ, integral_const_mul,
      MeasureTheory.integral_prod_mul
        (fun v : ℝ => star (F v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)))
        (fun u : ℝ => F u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))]
    have hstar_int : (∫ v : ℝ, star (F v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) =
        star (∫ u : ℝ, F u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) := by
      have hconj := Complex.conjCLE.integral_comp_comm (μ := volume)
        (fun u : ℝ => F u * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)))
      simp only [Complex.conjCLE_apply, ← Complex.star_def] at hconj
      have hfn : (fun v : ℝ => star (F v) * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) =
          (fun v : ℝ => star (F v * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)))) := by
        ext v
        rw [Complex.star_def, map_mul, ← Complex.exp_conj]
        have harg : (starRingEnd ℂ) (-Complex.I * (t : ℂ) * (v : ℂ)) = Complex.I * (t : ℂ) * (v : ℂ) := by
          simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [harg]
      rw [hfn, hconj]
    rw [hstar_int, hF_hat t, mul_comm (star _), Complex.star_def, Complex.mul_conj',
      show -(ε : ℂ) * (t : ℂ) ^ 2 = ((-(ε * t ^ 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [h1, hswap]
  simp_rw [hinner_uv]
  have hint_e : Integrable (fun t : ℝ => Real.exp (-(ε * t ^ 2)) *
      ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) volume :=
    hRHS_int.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hRHS_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
          (sq_nonneg _)).trans_eq (one_mul _))
  have hof := Complex.ofRealCLM.integral_comp_comm hint_e
  simp only [Complex.ofRealCLM_apply] at hof
  rw [hof, Complex.ofReal_re]

/-- **Real-line Parseval inequality for `A₁(e^v)`** via Gaussian mollification `e^{-ε t^2}`:
`∫_{v > 0} ‖A₁(e^v)‖² e^{-2 σ v} dv ≤ (1 / (2 π)) ∫_ℝ ‖G₁(σ + i t) / (σ + i t)‖² dt`. -/
theorem parseval_A1_le {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (hg1 : g 1 = 1) (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    (∫ v in Set.Ioi (0 : ℝ), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) ≤
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 := by
  let F : ℝ → ℂ := fun v => if 0 < v then A1_sum g v * Complex.exp (-(σ : ℂ) * (v : ℂ)) else 0
  have hF_meas : Measurable F :=
    ((measurable_A1_sum g).mul (by fun_prop)).ite measurableSet_Ioi measurable_const
  -- Uniform bound ‖F v‖ ≤ 1 / (σ - 1) and exponential decay ‖F v‖ ≤ (2/(σ-1)) * exp(-((σ-1)/2) * v)
  have hF_bd : ∀ v : ℝ, ‖F v‖ ≤ 1 / (σ - 1) := fun v => by
    dsimp only [F]
    split_ifs with hv
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-(σ : ℂ) * (v : ℂ)).re = -(σ * v) := by simp
      rw [hre]
      have hA := norm_A1_sum_le hg hv.le
      have h1 : (σ - 1) * v ≤ Real.exp ((σ - 1) * v) := by linarith [Real.add_one_le_exp ((σ - 1) * v)]
      have h2 : v * Real.exp (-((σ - 1) * v)) ≤ 1 / (σ - 1) := by
        rw [Real.exp_neg, le_div_iff₀ (by linarith : 0 < σ - 1)]
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((σ - 1) * v))).le
        rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
        linarith [show (σ - 1) * v * (Real.exp ((σ - 1) * v))⁻¹ = v * (Real.exp ((σ - 1) * v))⁻¹ * (σ - 1) by ring]
      calc
        ‖A1_sum g v‖ * Real.exp (-(σ * v))
          ≤ (v * Real.exp v) * Real.exp (-(σ * v)) := mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
        _ = v * Real.exp (-((σ - 1) * v)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 1 / (σ - 1) := h2
    · rw [norm_zero]; positivity
  have hF_int : Integrable F := by
    let g_dom : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ))
      (fun v => (2 / (σ - 1)) * Real.exp (-((σ - 1) / 2) * v))
    have hg_int : Integrable g_dom :=
      MeasureTheory.IntegrableOn.integrable_indicator
        ((integrableOn_exp_mul_Ioi (by linarith : -((σ - 1) / 2) < 0) 0).const_mul _) measurableSet_Ioi
    refine hg_int.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [F, g_dom]
    by_cases hv : 0 < v
    · simp only [hv, ↓reduceIte]
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv), norm_mul, Complex.norm_exp]
      have hre : (-(σ : ℂ) * (v : ℂ)).re = -(σ * v) := by simp
      rw [hre]
      have hA := norm_A1_sum_le hg hv.le
      have h1 : ((σ - 1) / 2) * v ≤ Real.exp (((σ - 1) / 2) * v) := by linarith [Real.add_one_le_exp (((σ - 1) / 2) * v)]
      have h2 : v ≤ (2 / (σ - 1)) * Real.exp (((σ - 1) / 2) * v) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / (σ - 1) by positivity)
        have hEq : 2 / (σ - 1) * ((σ - 1) / 2 * v) = v := by field_simp [show σ - 1 ≠ 0 by linarith]
        linarith
      calc
        ‖A1_sum g v‖ * Real.exp (-(σ * v))
          ≤ (v * Real.exp v) * Real.exp (-(σ * v)) := mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
        _ = v * Real.exp (-((σ - 1) * v)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ ((2 / (σ - 1)) * Real.exp (((σ - 1) / 2) * v)) * Real.exp (-((σ - 1) * v)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = (2 / (σ - 1)) * Real.exp (-((σ - 1) / 2) * v) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · simp only [hv, ↓reduceIte, norm_zero]
      rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hv)]
  -- Integrability of RHS ‖G1(σ+it)/(σ+it)‖²
  have hRHS_int : Integrable (fun t : ℝ =>
      ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
    have hL_int := (integrable_and_integral_norm_sq_lambdaG_div hg hg2 hσ1 hσ2).1
    have hsumG1_real : Summable (fun n => ‖dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) (σ : ℂ) n‖) :=
      summable_dirTerm_log_mul hg (by simpa using hσ1) (by simpa using hσ2)
    have hcont_G1 : Continuous (fun t : ℝ =>
        ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) := by
      have hden_ne : ∀ t : ℝ, ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      exact ((continuous_dirSeries_im hsumG1_real).div (by fun_prop) hden_ne).norm.pow 2
    refine (hL_int.const_mul ((6 / (σ - 1)) ^ 2)).mono' hcont_G1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hs_re : s.re = σ := by simp [s]
    rw [dirSeries_mul_lambdaG_eq hg hg_mul hg1 hg2 (by rw [hs_re]; exact hσ1) (by rw [hs_re]; exact hσ2),
      mul_div_right_comm, norm_mul, mul_pow, mul_comm]
    have hG_bd : ‖dirSeries g s‖ ≤ 6 / (σ - 1) := by
      have hsumG := summable_dirTerm_bdd zero_le_one (fun n hn => hg n (by omega))
        (by rw [hs_re]; exact hσ1) (by rw [hs_re]; exact hσ2)
      refine (norm_tsum_le_tsum_norm hsumG.1).trans ?_
      simpa [hs_re] using hsumG.2
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hG_bd 2) (sq_nonneg _)
  -- Step 1: For every ε > 0, apply mollified Fubini bound
  have hFubini_le : ∀ ε : ℝ, 0 < ε →
      (∫ v : ℝ, (star (F v) * ∫ u : ℝ, F u * ((gaussKer ε (v - u) : ℝ) : ℂ)).re) ≤
        (1 / (2 * Real.pi)) *
          ∫ t : ℝ, ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
            ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 :=
    fun _ hε => parseval_A1_mollified_le hg hσ1 hσ2 F (fun _ => rfl) hF_meas hF_int hRHS_int hε
  -- Step 2: Take ε = 1 / (k + 1) → 0 via dominated convergence!
  have hconv_eps : Tendsto (fun k : ℕ =>
      ∫ v : ℝ, (star (F v) * ∫ u : ℝ, F u * ((gaussKer (1 / ((k : ℝ) + 1)) (v - u) : ℝ) : ℂ)).re)
      atTop (𝓝 (∫ v : ℝ, ‖F v‖ ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun v => (1 / (σ - 1)) * ‖F v‖)
      (fun k => ?_)
      (hF_int.norm.const_mul (1 / (σ - 1)))
      (fun k => Filter.Eventually.of_forall fun v => ?_)
      ?_
    · -- Measurability of integrand for fixed k via Fubini integrability on ℝ × ℝ
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hprod_int : Integrable (fun vu : ℝ × ℝ =>
          star (F vu.1) * (F vu.2 * ((gaussKer (1 / ((k : ℝ) + 1)) (vu.1 - vu.2) : ℝ) : ℂ)))
          (volume.prod volume) := by
        have hbd_ker : ∀ x : ℝ, gaussKer (1 / ((k : ℝ) + 1)) x ≤ 1 / Real.sqrt (4 * Real.pi * (1 / ((k : ℝ) + 1))) := fun x => by
          unfold gaussKer
          exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by
            have : 0 ≤ x ^ 2 / (4 * (1 / ((k : ℝ) + 1))) := by positivity
            linarith [show -(x ^ 2) / (4 * (1 / ((k : ℝ) + 1))) = -(x ^ 2 / (4 * (1 / ((k : ℝ) + 1)))) by ring]))
            (Real.sqrt_nonneg _)
        have hdom : Integrable (fun vu : ℝ × ℝ =>
            (1 / Real.sqrt (4 * Real.pi * (1 / ((k : ℝ) + 1)))) * (‖F vu.1‖ * ‖F vu.2‖))
            (volume.prod volume) :=
          (hF_int.norm.mul_prod hF_int.norm).const_mul _
        refine hdom.mono' ?_ (Filter.Eventually.of_forall fun vu => ?_)
        · exact ((Complex.conjCLE.continuous.measurable.comp (hF_meas.comp measurable_fst)).mul
            ((hF_meas.comp measurable_snd).mul
              (Continuous.measurable (by unfold gaussKer; fun_prop)))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (gaussKer_nonneg hε _),
            mul_comm (1 / _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbd_ker _) (norm_nonneg _)) (norm_nonneg _)
      have h1 := hprod_int.integral_prod_left
      have hrew : (fun v : ℝ => (star (F v) * ∫ u : ℝ, F u * ((gaussKer (1 / ((k : ℝ) + 1)) (v - u) : ℝ) : ℂ)).re) =
          fun v => (∫ u : ℝ, star (F v) * (F u * ((gaussKer (1 / ((k : ℝ) + 1)) (v - u) : ℝ) : ℂ))).re := by
        ext v; rw [integral_const_mul]
      rw [hrew]
      exact (Complex.reCLM.integrable_comp h1).aestronglyMeasurable
    · -- Domination: |(star (F v) * ∫ u, F u * gaussKer ε (v - u)).re| ≤ (1 / (σ - 1)) * ‖F v‖
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ u : ℝ, ‖F u * ((gaussKer (1 / ((k : ℝ) + 1)) (v - u) : ℝ) : ℂ)‖ ≤
          (1 / (σ - 1)) * gaussKer (1 / ((k : ℝ) + 1)) (v - u) := fun u => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKer_nonneg hε _)]
        exact mul_le_mul_of_nonneg_right (hF_bd u) (gaussKer_nonneg hε _)
      have hgk_shift : Integrable (fun u : ℝ => gaussKer (1 / ((k : ℝ) + 1)) (v - u)) :=
        (integrable_gaussKer hε).comp_sub_left v
      refine (integral_mono ?_ (hgk_shift.const_mul _) hpt).trans_eq ?_
      · exact (hgk_shift.const_mul (1 / (σ - 1))).mono'
          ((hF_meas.aestronglyMeasurable.mul
            (Continuous.aestronglyMeasurable (by unfold gaussKer; fun_prop))).norm)
          (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
      · rw [integral_const_mul, MeasureTheory.integral_sub_left_eq_self (gaussKer (1 / ((k : ℝ) + 1))) volume v,
          integral_gaussKer hε, mul_one]
    · -- A.e. pointwise convergence at every v ∉ {0} ∪ {log n : n ∈ ℕ}
      have hE_zero : volume ({(0 : ℝ)} ∪ Set.range (fun n : ℕ => Real.log (n : ℝ))) = 0 :=
        ((Set.countable_singleton 0).union (Set.countable_range _)).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hE_zero] with v hv
      have hcont_v : ContinuousAt F v := by
        have hv0 : v ≠ 0 := fun h => hv (Or.inl h)
        by_cases hvp : 0 < v
        · set m : ℕ := ⌊Real.exp v⌋₊
          have hne_m : Real.exp v ≠ (m : ℝ) := fun heq => by
            apply hv; right; refine ⟨m, ?_⟩
            dsimp only; rw [← heq, Real.log_exp]
          have hm_lt : (m : ℝ) < Real.exp v := lt_of_le_of_ne (Nat.floor_le (Real.exp_pos v).le) hne_m.symm
          have hlt_m1 : Real.exp v < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp v)
          have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ (Real.exp ⁻¹' Set.Ioo (m : ℝ) ((m : ℝ) + 1))) :=
            isOpen_Ioi.inter (isOpen_Ioo.preimage Real.continuous_exp)
          have hmem : v ∈ Set.Ioi (0 : ℝ) ∩ (Real.exp ⁻¹' Set.Ioo (m : ℝ) ((m : ℝ) + 1)) := ⟨hvp, hm_lt, hlt_m1⟩
          have hloc_eq : ∀ u ∈ Set.Ioi (0 : ℝ) ∩ (Real.exp ⁻¹' Set.Ioo (m : ℝ) ((m : ℝ) + 1)),
              F u = (∑ n ∈ Finset.Icc 1 m, g n * (Real.log (n : ℝ) : ℂ)) * Complex.exp (-(σ : ℂ) * (u : ℂ)) := by
            intro u ⟨hu0, hlo, hhi⟩
            have hu0' : 0 < u := Set.mem_Ioi.mp hu0
            have hfl : ⌊Real.exp u⌋₊ = m := Nat.floor_eq_iff (Real.exp_pos u).le |>.mpr ⟨hlo.le, hhi⟩
            simp [F, hu0', A1_sum, hfl]
          have hcont_c : ContinuousAt (fun u : ℝ => (∑ n ∈ Finset.Icc 1 m, g n * (Real.log (n : ℝ) : ℂ)) *
              Complex.exp (-(σ : ℂ) * (u : ℂ))) v := by fun_prop
          exact hcont_c.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun u hu => (hloc_eq u hu).symm)
        · have hvn : v < 0 := lt_of_le_of_ne (not_lt.mp hvp) hv0
          exact (continuousAt_const (y := (0 : ℂ))).congr
            (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hvn)
              fun u (hu : u < 0) => by simp [F, not_lt.mpr hu.le])
      -- Gaussian mollifier converges to F v at continuity point v
      have hmoll : Tendsto (fun k : ℕ => ∫ u : ℝ, F u * ((gaussKer (1 / ((k : ℝ) + 1)) (v - u) : ℝ) : ℂ))
          atTop (𝓝 (F v)) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨r, hr, hcont_r⟩ := Metric.continuousAt_iff.mp hcont_v (η / 2) (by linarith)
        -- Pick K such that (2 / (σ - 1)) * √2 * exp(-r^2 * (K+1) / 8) < η / 2
        have htail_0 : Tendsto (fun k : ℕ => (2 / (σ - 1)) * (Real.sqrt 2 * Real.exp (-(r ^ 2) / (8 * (1 / ((k : ℝ) + 1))))))
            atTop (𝓝 0) := by
          have hrew : ∀ k : ℕ, -(r ^ 2) / (8 * (1 / ((k : ℝ) + 1))) = -((r ^ 2 / 8) * ((k : ℝ) + 1)) := fun k => by
            field_simp
          simp_rw [hrew]
          have harg : Tendsto (fun k : ℕ => -((r ^ 2 / 8) * ((k : ℝ) + 1))) atTop atBot :=
            tendsto_neg_atTop_atBot.comp
              (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
                (by positivity : (0 : ℝ) < r ^ 2 / 8))
          simpa using ((Real.tendsto_exp_atBot.comp harg).const_mul (Real.sqrt 2)).const_mul (2 / (σ - 1))
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_0) (η / 2) (by linarith)
        refine ⟨K, fun k hk => ?_⟩
        set ε : ℝ := 1 / ((k : ℝ) + 1)
        have hε : 0 < ε := by positivity
        rw [dist_eq_norm]
        have hgk_shift : Integrable (fun u : ℝ => gaussKer ε (v - u)) :=
          (integrable_gaussKer hε).comp_sub_left v
        have hFv_int : F v = ∫ u : ℝ, F v * ((gaussKer ε (v - u) : ℝ) : ℂ) := by
          have hof := Complex.ofRealCLM.integral_comp_comm hgk_shift
          simp only [Complex.ofRealCLM_apply] at hof
          rw [integral_const_mul, hof, MeasureTheory.integral_sub_left_eq_self (gaussKer ε) volume v,
            integral_gaussKer hε]; simp
        have hint_Fu : Integrable (fun u : ℝ => F u * ((gaussKer ε (v - u) : ℝ) : ℂ)) :=
          (hgk_shift.const_mul (1 / (σ - 1))).mono'
            (hF_meas.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by unfold gaussKer; fun_prop)))
            (Filter.Eventually.of_forall fun u => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKer_nonneg hε _)]
              exact mul_le_mul_of_nonneg_right (hF_bd u) (gaussKer_nonneg hε _))
        have hint_Fv : Integrable (fun u : ℝ => F v * ((gaussKer ε (v - u) : ℝ) : ℂ)) :=
          (hgk_shift.ofReal).const_mul (F v)
        conv_lhs => arg 1; arg 2; rw [hFv_int]
        rw [← integral_sub hint_Fu hint_Fv]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_lt ?_
        have hpt_sub : ∀ u : ℝ, ‖F u * ((gaussKer ε (v - u) : ℝ) : ℂ) - F v * ((gaussKer ε (v - u) : ℝ) : ℂ)‖ ≤
            (η / 2) * gaussKer ε (v - u) +
              Set.indicator {u : ℝ | r ≤ |v - u|} (fun u => (2 / (σ - 1)) * gaussKer ε (v - u)) u := by
          intro u
          rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussKer_nonneg hε _)]
          by_cases hlt : |v - u| < r
          · rw [Set.indicator_of_notMem (not_le.mpr hlt), add_zero]
            have hdist_u : dist u v < r := by rw [Real.dist_eq, abs_sub_comm]; exact hlt
            exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa [dist_eq_norm] using hcont_r hdist_u)) (gaussKer_nonneg hε _)
          · have hge : r ≤ |v - u| := not_lt.mp hlt
            rw [Set.indicator_of_mem hge]
            have htri : ‖F u - F v‖ ≤ 2 / (σ - 1) := by
              have h11 : 1 / (σ - 1) + 1 / (σ - 1) = 2 / (σ - 1) := by ring
              exact (norm_sub_le (F u) (F v)).trans (by linarith [hF_bd u, hF_bd v])
            have h1 := mul_le_mul_of_nonneg_right htri (gaussKer_nonneg hε (v - u))
            have h2 : 0 ≤ (η / 2) * gaussKer ε (v - u) := mul_nonneg (by linarith) (gaussKer_nonneg hε _)
            linarith
        have hmeas_r : MeasurableSet {u : ℝ | r ≤ |v - u|} :=
          measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
        have hint_dom : Integrable (fun u : ℝ => (η / 2) * gaussKer ε (v - u) +
            Set.indicator {u : ℝ | r ≤ |v - u|} (fun u => (2 / (σ - 1)) * gaussKer ε (v - u)) u) :=
          (hgk_shift.const_mul _).add ((hgk_shift.const_mul _).indicator hmeas_r)
        refine (integral_mono (hint_Fu.sub hint_Fv).norm hint_dom hpt_sub).trans_lt ?_
        rw [integral_add (hgk_shift.const_mul _) ((hgk_shift.const_mul _).indicator hmeas_r),
          integral_const_mul, MeasureTheory.integral_sub_left_eq_self (gaussKer ε) volume v,
          integral_gaussKer hε, mul_one,
          MeasureTheory.integral_indicator hmeas_r, integral_const_mul]
        -- Shift v - u ↦ x in the tail set integral
        have hshift_tail : (∫ u in {u : ℝ | r ≤ |v - u|}, gaussKer ε (v - u)) =
            ∫ x in {x : ℝ | r ≤ |x|}, gaussKer ε x := by
          rw [← MeasureTheory.integral_indicator hmeas_r,
            ← MeasureTheory.integral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
          exact MeasureTheory.integral_sub_left_eq_self
            (Set.indicator {x : ℝ | r ≤ |x|} (gaussKer ε)) volume v
        rw [hshift_tail]
        have htail_bd := integral_gaussKer_tail_le hε hr
        have hKk := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hKk
        have hmul := mul_le_mul_of_nonneg_left htail_bd (show 0 ≤ 2 / (σ - 1) by positivity)
        linarith
      have hmul_lim : Tendsto (fun k : ℕ =>
          (star (F v) * ∫ u : ℝ, F u * ((gaussKer (1 / ((k : ℝ) + 1)) (v - u) : ℝ) : ℂ)).re)
          atTop (𝓝 ((star (F v) * F v).re)) :=
        Complex.continuous_re.continuousAt.tendsto.comp (hmoll.const_mul (star (F v)))
      have hre_eq : (star (F v) * F v).re = ‖F v‖ ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rwa [hre_eq] at hmul_lim
  -- Combine hFubini_le and hconv_eps
  have hnorm_F_int : (∫ v : ℝ, ‖F v‖ ^ 2) = ∫ v in Set.Ioi (0 : ℝ), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v) := by
    have hrew : (fun v : ℝ => ‖F v‖ ^ 2) =
        Set.indicator (Set.Ioi (0 : ℝ)) (fun v => ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) := by
      ext v; dsimp only [F]
      by_cases hv : 0 < v
      · simp only [hv, ↓reduceIte]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv), norm_mul, mul_pow, Complex.norm_exp]
        have hre : (-(σ : ℂ) * (v : ℂ)).re = -(σ * v) := by simp
        rw [hre, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      · simp only [hv, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hv)]
    rw [hrew, MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [← hnorm_F_int]
  exact le_of_tendsto hconv_eps (Filter.Eventually.of_forall fun k => hFubini_le (1 / ((k : ℝ) + 1)) (by positivity))

/-! ## Section 4: Tenenbaum `σ`-Integration (`σ ∈ [1 + 1/log M, 3/2]`) -/

/-- Fixed-`σ` Parseval + Euler + Gallagher bound for `tenenbaum_A1_L2_bound`. -/
private lemma tenenbaum_fixed_sigma_bound {C_E : ℝ} (hCE_pos : 0 < C_E)
    (hEuler : ∀ (g : ℕ → ℂ),
      (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b) →
      g 1 = 1 → (∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) →
      ∀ (σ t : ℝ), 1 < σ → σ ≤ 3 / 2 →
        let X : ℕ := ⌊Real.exp (1 / (σ - 1))⌋₊
        ‖dirSeries g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
          (C_E / (σ - 1)) * Real.exp (-∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
            (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)))
    {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (hg1 : g 1 = 1) (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {M : ℕ} {T σ : ℝ} (hM : 64 ≤ M) (hT : 1 ≤ T)
    (hlogM_ge4 : 4 ≤ Real.log (M : ℝ))
    (hσ_lo : 1 + 1 / Real.log (M : ℝ) ≤ σ) (hσ_hi : σ ≤ 3 / 2) :
    let K_a : ℝ := 2 * C_E ^ 2 * Real.exp (4 * mertensOneBound) * (20000000 / (2 * Real.pi))
    let K_b : ℝ := 36 * (40000000 / (2 * Real.pi))
    let D_inf : ℝ := sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
      r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}
    (∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) ≤
      K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) / ((σ - 1) ^ 2) +
      K_b * (1 / T) / ((σ - 1) ^ 3) := by
  intro K_a K_b D_inf
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hσ₀_gt1 : (1 : ℝ) < 1 + 1 / Real.log (M : ℝ) := by linarith [show (0 : ℝ) < 1 / Real.log (M : ℝ) by positivity]
  have hD_bdd : BddBelow {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
      r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    refine Finset.sum_nonneg fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
        ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hg p hpp.pos
    exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm]) (Nat.cast_nonneg p)
  have hσ1 : 1 < σ := lt_of_lt_of_le hσ₀_gt1 hσ_lo
  have hσ2 : σ ≤ 2 := by linarith
  have hsub_v : Set.Icc (Real.log 2) (Real.log (M : ℝ)) ⊆ Set.Ioi (0 : ℝ) := fun v hv =>
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (Set.mem_Icc.mp hv).1
  have hint_A1_Ioi : IntegrableOn (fun v : ℝ => ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun v : ℝ => (4 / ((σ - 1) ^ 2)) * Real.exp (-(σ - 1) * v)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(σ - 1) < 0) 0).const_mul _
    refine hdom.mono' (((measurable_A1_sum g).norm.pow_const 2).mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.norm_of_nonneg (by positivity)]
    have hA := norm_A1_sum_le hg hv0.le
    have h1 : ((σ - 1) / 2) * v ≤ Real.exp (((σ - 1) / 2) * v) := by linarith [Real.add_one_le_exp (((σ - 1) / 2) * v)]
    have h2 : v ≤ (2 / (σ - 1)) * Real.exp (((σ - 1) / 2) * v) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / (σ - 1) by positivity)
      have hEq : 2 / (σ - 1) * ((σ - 1) / 2 * v) = v := by field_simp [show σ - 1 ≠ 0 by linarith]
      linarith
    have hA2 : ‖A1_sum g v‖ ^ 2 ≤ (4 / ((σ - 1) ^ 2)) * Real.exp ((σ + 1) * v) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hA.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos v).le)) 2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, div_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 1
      · norm_num
      · congr 1; push_cast; ring
    calc
      ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)
        ≤ ((4 / ((σ - 1) ^ 2)) * Real.exp ((σ + 1) * v)) * Real.exp (-2 * σ * v) :=
          mul_le_mul_of_nonneg_right hA2 (Real.exp_pos _).le
      _ = (4 / ((σ - 1) ^ 2)) * Real.exp (-(σ - 1) * v) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hstep_v := (setIntegral_mono_set hint_A1_Ioi (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall fun _ h => hsub_v h)).trans (parseval_A1_le hg hg_mul hg1 hg2 hσ1 hσ2)
  refine hstep_v.trans ?_
  let h_int : ℝ → ℝ := fun t =>
    ‖dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  let h_L : ℝ → ℝ := fun t =>
    ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  have hL_all := integrable_and_integral_norm_sq_lambdaG_div hg hg2 hσ1 hσ2
  have hG_triv : ∀ t : ℝ, ‖dirSeries g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤ 36 / ((σ - 1) ^ 2) := fun t => by
    set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hs_re : s.re = σ := by simp [s]
    have hsumG := summable_dirTerm_bdd zero_le_one (fun n hn => hg n (by omega))
      (by rw [hs_re]; exact hσ1) (by rw [hs_re]; exact hσ2)
    have h1 : ‖dirSeries g s‖ ≤ 6 / (σ - 1) := by
      refine (norm_tsum_le_tsum_norm hsumG.1).trans ?_
      simpa [hs_re] using hsumG.2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [div_pow] at h2; norm_num at h2; exact h2
  have h_factor : ∀ t : ℝ, h_int t = ‖dirSeries g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 * h_L t := fun t => by
    dsimp only [h_int, h_L]
    set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hs_re : s.re = σ := by simp [s]
    rw [dirSeries_mul_lambdaG_eq hg hg_mul hg1 hg2 (by rw [hs_re]; exact hσ1) (by rw [hs_re]; exact hσ2),
      mul_div_right_comm, norm_mul, mul_pow, mul_comm]
  have hint_h : Integrable h_int := by
    have hsumG1_real : Summable (fun n => ‖dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) (σ : ℂ) n‖) :=
      summable_dirTerm_log_mul hg (by simpa using hσ1) (by simpa using hσ2)
    have hcont : Continuous h_int := by
      have hden_ne : ∀ t : ℝ, ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      exact ((continuous_dirSeries_im hsumG1_real).div (by fun_prop) hden_ne).norm.pow 2
    refine (hL_all.1.const_mul (36 / ((σ - 1) ^ 2))).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    have hnn : 0 ≤ h_int t := sq_nonneg _
    rw [Real.norm_of_nonneg hnn, h_factor t]
    exact mul_le_mul_of_nonneg_right (hG_triv t) (sq_nonneg _)
  set X : ℕ := ⌊Real.exp (1 / (σ - 1))⌋₊
  have hX_le_M : X ≤ M := by
    refine Nat.floor_le_of_le ?_
    have h1 : 1 / (σ - 1) ≤ Real.log (M : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 / Real.log (M : ℝ) ≤ σ - 1 := by linarith
      have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ Real.log (M : ℝ))
      rw [one_div_mul_cancel (by linarith : Real.log (M : ℝ) ≠ 0)] at this
      linarith
    simpa [Real.exp_log hM_pos] using Real.exp_le_exp.mpr h1
  have hX_ge4 : 4 ≤ X := by
    refine Nat.le_floor ?_
    have h2le : (2 : ℝ) ≤ 1 / (σ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (1 / (σ - 1)) := Real.exp_le_exp.mpr h2le
  have hlogX_ge : 1 / (2 * (σ - 1)) ≤ Real.log (X : ℝ) := by
    have hX_gt : Real.exp (1 / (σ - 1)) / 2 ≤ (X : ℝ) := by
      have hlt : Real.exp (1 / (σ - 1)) < (X : ℝ) + 1 := Nat.lt_floor_add_one _
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      linarith
    have hlog_div := Real.log_le_log (by positivity) hX_gt
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_div
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have h2le : (2 : ℝ) ≤ 1 / (σ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have hhalf : 1 / (2 * (σ - 1)) = (1 / (σ - 1)) / 2 := by field_simp [show σ - 1 ≠ 0 by linarith]
    linarith
  have hG_sup_T : ∀ t : ℝ, |t| ≤ T →
      ‖dirSeries g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
        (2 * C_E ^ 2 * Real.exp (4 * mertensOneBound)) * Real.exp (-(1 / 2 : ℝ) * D_inf) *
          Real.log (M : ℝ) / (σ - 1) := by
    intro t htT
    have hEu := hEuler g hg hg_mul hg1 hg2 σ t hσ1 hσ_hi
    set D_X : ℝ := ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)
    set D_M : ℝ := ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)
    have hD_inf_le : D_inf ≤ D_M := csInf_le hD_bdd ⟨t, htT, rfl⟩
    have hD_diff : D_M - D_X ≤ 2 * Real.log (2 * (σ - 1) * Real.log (M : ℝ)) + 8 * mertensOneBound := by
      have hsplit : (Finset.Icc 2 M).filter Nat.Prime =
          (Finset.Icc 2 X).filter Nat.Prime ∪ (Finset.Ioc X M).filter Nat.Prime := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hle : p ≤ X
          · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint ((Finset.Icc 2 X).filter Nat.Prime) ((Finset.Ioc X M).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      have hsub_eq : D_M - D_X = ∑ p ∈ (Finset.Ioc X M).filter Nat.Prime,
          (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ) := by
        dsimp only [D_M, D_X]; rw [hsplit, Finset.sum_union hdisj]; ring
      rw [hsub_eq]
      have hle2 : (∑ p ∈ (Finset.Ioc X M).filter Nat.Prime,
            (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) ≤
          2 * ∑ p ∈ (Finset.Ioc X M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
          rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
            ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hg p hpp.pos
        have hre_ge : -1 ≤ (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re := by
          linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
        rw [show 2 * ((1 : ℝ) / (p : ℝ)) = 2 / (p : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg p)
      refine hle2.trans ?_
      have hm := sum_inv_primes_Ioc_le (by omega : 2 ≤ X) hX_le_M
      have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have : (2 : ℝ) ≤ 1 / (σ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
        have hhalf : 1 / (2 * (σ - 1)) = (1 / (σ - 1)) / 2 := by field_simp [show σ - 1 ≠ 0 by linarith]
        linarith
      have hratio : Real.log (M : ℝ) / Real.log (X : ℝ) ≤ 2 * (σ - 1) * Real.log (M : ℝ) := by
        rw [div_le_iff₀ (by linarith : 0 < Real.log (X : ℝ))]
        have h1 := mul_le_mul_of_nonneg_left hlogX_ge (show 0 ≤ 2 * (σ - 1) * Real.log (M : ℝ) by positivity)
        have h2 : 2 * (σ - 1) * Real.log (M : ℝ) * (1 / (2 * (σ - 1))) = Real.log (M : ℝ) := by
          field_simp [show σ - 1 ≠ 0 by linarith]
        linarith
      have hlog_rat : Real.log (Real.log (M : ℝ) / Real.log (X : ℝ)) ≤ Real.log (2 * (σ - 1) * Real.log (M : ℝ)) :=
        Real.log_le_log (by positivity) hratio
      have herr : (4 * mertensOneBound) / Real.log (X : ℝ) ≤ 4 * mertensOneBound :=
        div_le_self (by linarith [mertensOneBound_pos]) hlogX_ge1
      linarith
    have hD_X_nn : 0 ≤ D_X := Finset.sum_nonneg fun p hp => by
      have hpp := (Finset.mem_filter.mp hp).2
      have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
        rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
          ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hg p hpp.pos
      exact div_nonneg (by linarith [(Complex.re_le_norm _).trans hnorm]) (Nat.cast_nonneg p)
    have hexp_sq : Real.exp (-D_X) ^ 2 ≤
        Real.exp (4 * mertensOneBound) * (2 * (σ - 1) * Real.log (M : ℝ)) * Real.exp (-(1 / 2 : ℝ) * D_inf) := by
      rw [← Real.exp_nat_mul]
      have h1 : Real.exp ((2 : ℕ) * -D_X) ≤ Real.exp (-(1 / 2 : ℝ) * D_X) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      have h2 : -(1 / 2 : ℝ) * D_X ≤ -(1 / 2 : ℝ) * D_inf + Real.log (2 * (σ - 1) * Real.log (M : ℝ)) + 4 * mertensOneBound := by
        linarith
      refine h1.trans ((Real.exp_le_exp.mpr h2).trans_eq ?_)
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hEu 2
    rw [mul_pow, div_pow] at hsq
    refine hsq.trans ((mul_le_mul_of_nonneg_left hexp_sq (by positivity)).trans_eq ?_)
    have hne : σ - 1 ≠ 0 := by linarith
    field_simp [hne]
  have hmeas_T : MeasurableSet {t : ℝ | T ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
  rw [← MeasureTheory.integral_add_compl hmeas_T hint_h]
  have hT_tail : (∫ t in {t : ℝ | T ≤ |t|}, h_int t) ≤ (36 * 40000000) * (1 / T) / ((σ - 1) ^ 3) := by
    have h1 : (∫ t in {t : ℝ | T ≤ |t|}, h_int t) ≤
        ∫ t in {t : ℝ | T ≤ |t|}, (36 / ((σ - 1) ^ 2)) * h_L t :=
      setIntegral_mono_on hint_h.integrableOn (hL_all.1.const_mul _).integrableOn hmeas_T fun t _ => by
        rw [h_factor t]; exact mul_le_mul_of_nonneg_right (hG_triv t) (sq_nonneg _)
    rw [integral_const_mul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hL_all.2.2 T hT) (by positivity)).trans_eq ?_)
    have hne : σ - 1 ≠ 0 := by linarith
    field_simp [hne, show T ≠ 0 by linarith]
  have hT_main : (∫ t in {t : ℝ | T ≤ |t|}ᶜ, h_int t) ≤
      (2 * C_E ^ 2 * Real.exp (4 * mertensOneBound) * 20000000) *
        Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) / ((σ - 1) ^ 2) := by
    let B_sup : ℝ := (2 * C_E ^ 2 * Real.exp (4 * mertensOneBound)) * Real.exp (-(1 / 2 : ℝ) * D_inf) *
        Real.log (M : ℝ) / (σ - 1)
    have h1 : (∫ t in {t : ℝ | T ≤ |t|}ᶜ, h_int t) ≤ ∫ t in {t : ℝ | T ≤ |t|}ᶜ, B_sup * h_L t :=
      setIntegral_mono_on hint_h.integrableOn (hL_all.1.const_mul _).integrableOn hmeas_T.compl fun t ht => by
        rw [h_factor t]
        have hlt : |t| < T := not_le.mp ht
        exact mul_le_mul_of_nonneg_right (hG_sup_T t hlt.le) (sq_nonneg _)
    rw [integral_const_mul] at h1
    have h2 : (∫ t in {t : ℝ | T ≤ |t|}ᶜ, h_L t) ≤ 20000000 / (σ - 1) :=
      (setIntegral_le_integral hL_all.1 (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans hL_all.2.1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    dsimp only [B_sup]
    have hne : σ - 1 ≠ 0 := by linarith
    field_simp [hne]
  have hcomb := add_le_add hT_tail hT_main
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 1 / (2 * Real.pi) by positivity)
  refine hmul.trans_eq ?_
  dsimp only [K_a, K_b]; ring

/-- **Tenenbaum `σ`-integrated `L²` bound on `A₁(e^v)`**:
for 1-bounded multiplicative `g` (`g 1 = 1`, `g(2^k) = 0`), `M ≥ 64`, `T ≥ 1`:
`∫_{log 2}^{log M} ‖A₁(e^v)‖² / (v e^{2v}) dv ≤ C_T (log M)² (exp(-D_T(M)/2) + 1/T)`. -/
theorem tenenbaum_A1_L2_bound :
    ∃ C_T : ℝ, 0 < C_T ∧
      ∀ (g : ℕ → ℂ),
        (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) →
        (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b) →
        g 1 = 1 → (∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) →
        ∀ (M : ℕ) (T : ℝ), 64 ≤ M → 1 ≤ T →
          (∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)),
            ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) ≤
            C_T * (Real.log (M : ℝ)) ^ 2 *
              (Real.exp (-(1 / 2 : ℝ) *
                sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
                  r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
                    (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}) +
                1 / T) := by
  obtain ⟨C_E, hCE_pos, hEuler⟩ := norm_dirSeries_le_euler_bound
  let K_a : ℝ := 2 * C_E ^ 2 * Real.exp (4 * mertensOneBound) * (20000000 / (2 * Real.pi))
  let K_b : ℝ := 36 * (40000000 / (2 * Real.pi))
  let C_1 : ℝ := (K_a + K_b) * 80
  refine ⟨C_1, by positivity, ?_⟩
  intro g hg hg_mul hg1 hg2 M T hM hT
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_ge4 : 4 ≤ Real.log (M : ℝ) := by
    have h64 : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have he4 : Real.exp 4 ≤ 64 := by
      have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have : (2.8 : ℝ) ^ 4 < 64 := by norm_num
      nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) (he4.trans h64)
  have hlog2_le : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ M))
  set σ₀ : ℝ := 1 + 1 / Real.log (M : ℝ)
  have hσ₀_gt1 : 1 < σ₀ := by dsimp [σ₀]; linarith [show 0 < 1 / Real.log (M : ℝ) by positivity]
  have hσ₀_le : σ₀ ≤ 5 / 4 := by
    dsimp [σ₀]
    have : 1 / Real.log (M : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hlogM_ge4
    linarith
  set D_inf : ℝ := sInf {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
    r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
      (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)}
  have hD_bdd : BddBelow {r : ℝ | ∃ t : ℝ, |t| ≤ T ∧
      r = ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
        (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨t, _, rfl⟩
    refine Finset.sum_nonneg fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
      rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
        ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hg p hpp.pos
    have hre : (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re ≤ 1 :=
      (Complex.re_le_norm _).trans hnorm
    exact div_nonneg (by linarith) (Nat.cast_nonneg p)
  -- Step 1: Pointwise-in-σ bound for every σ ∈ Icc σ₀ (3/2)
  have hσ_bound : ∀ σ ∈ Set.Icc σ₀ (3 / 2 : ℝ),
      (∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) ≤
        K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) / ((σ - 1) ^ 2) +
        K_b * (1 / T) / ((σ - 1) ^ 3) := fun σ hσ =>
    tenenbaum_fixed_sigma_bound hCE_pos hEuler hg hg_mul hg1 hg2 hM hT hlogM_ge4
      (Set.mem_Icc.mp hσ).1 (Set.mem_Icc.mp hσ).2
  -- Step 2: Integrate both sides over σ ∈ Icc σ₀ (3/2) and apply Fubini on the compact rectangle!
  have hσ₀_le32 : σ₀ ≤ 3 / 2 := by linarith
  have hrect_int : IntegrableOn (fun p : ℝ × ℝ => ‖A1_sum g p.2‖ ^ 2 * Real.exp (-2 * p.1 * p.2))
      (Set.Icc σ₀ (3 / 2 : ℝ) ×ˢ Set.Icc (Real.log 2) (Real.log (M : ℝ))) := by
    let B_rect : ℝ := ((Real.log (M : ℝ) * (M : ℝ)) ^ 2)
    have hmeas_p : Measurable (fun p : ℝ × ℝ => ‖A1_sum g p.2‖ ^ 2 * Real.exp (-2 * p.1 * p.2)) :=
      (((measurable_A1_sum g).comp measurable_snd).norm.pow_const 2).mul (by fun_prop)
    have hvol_fin : volume (Set.Icc σ₀ (3 / 2 : ℝ) ×ˢ Set.Icc (Real.log 2) (Real.log (M : ℝ))) ≠ ⊤ := by
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    refine (integrableOn_const (C := B_rect) (hs := hvol_fin)).mono' hmeas_p.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    obtain ⟨⟨hσ1, _⟩, ⟨hv1, hv2⟩⟩ := hp
    have hv_nn : 0 ≤ p.2 := (Real.log_nonneg (by norm_num)).trans hv1
    rw [Real.norm_of_nonneg (by positivity)]
    have hA : ‖A1_sum g p.2‖ ≤ Real.log (M : ℝ) * (M : ℝ) := by
      refine (norm_A1_sum_le hg hv_nn).trans ?_
      have hexp : Real.exp p.2 ≤ (M : ℝ) := by
        simpa [Real.exp_log hM_pos] using Real.exp_le_exp.mpr hv2
      exact mul_le_mul hv2 hexp (Real.exp_pos _).le (by linarith)
    have hexp_le1 : Real.exp (-2 * p.1 * p.2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ p.1 by linarith])
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2) hexp_le1 (Real.exp_pos _).le (by positivity)).trans_eq
      (mul_one B_rect)
  have hrect_prod : Integrable (fun p : ℝ × ℝ => ‖A1_sum g p.2‖ ^ 2 * Real.exp (-2 * p.1 * p.2))
      ((volume.restrict (Set.Icc σ₀ (3 / 2 : ℝ))).prod (volume.restrict (Set.Icc (Real.log 2) (Real.log (M : ℝ))))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact hrect_int
  have hLHS_int : IntegrableOn (fun σ : ℝ =>
      ∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v))
      (Set.Icc σ₀ (3 / 2 : ℝ)) :=
    hrect_prod.integral_prod_left
  have hRHS_int : IntegrableOn (fun σ : ℝ =>
      K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) / ((σ - 1) ^ 2) +
      K_b * (1 / T) / ((σ - 1) ^ 3)) (Set.Icc σ₀ (3 / 2 : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) fun σ hσ =>
        pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hσ₀_gt1 (Set.mem_Icc.mp hσ).1)))
    · refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3) fun σ hσ =>
        pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hσ₀_gt1 (Set.mem_Icc.mp hσ).1)))
  have hint_mono := setIntegral_mono_on hLHS_int hRHS_int measurableSet_Icc hσ_bound
  -- Evaluate RHS integral over σ ∈ Icc σ₀ (3/2) via FTC!
  have hRHS_eval : (∫ σ in Set.Icc σ₀ (3 / 2 : ℝ),
        (K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) / ((σ - 1) ^ 2) +
        K_b * (1 / T) / ((σ - 1) ^ 3))) ≤
      (K_a + K_b) * (Real.log (M : ℝ)) ^ 2 * (Real.exp (-(1 / 2 : ℝ) * D_inf) + 1 / T) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hσ₀_le32]
    have hint1 : IntervalIntegrable (fun σ : ℝ => 1 / ((σ - 1) ^ 2)) volume σ₀ (3 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hσ₀_le32]
      exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) fun σ hσ =>
        pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hσ₀_gt1 (Set.mem_Icc.mp hσ).1)))
    have hint2 : IntervalIntegrable (fun σ : ℝ => 1 / ((σ - 1) ^ 3)) volume σ₀ (3 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hσ₀_le32]
      exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3) fun σ hσ =>
        pow_ne_zero 3 (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hσ₀_gt1 (Set.mem_Icc.mp hσ).1)))
    have hval1 : (∫ σ in σ₀..(3 / 2 : ℝ), 1 / ((σ - 1) ^ 2)) ≤ Real.log (M : ℝ) := by
      have hderiv : ∀ σ ∈ Set.uIcc σ₀ (3 / 2 : ℝ), HasDerivAt (fun x : ℝ => -(x - 1)⁻¹) (1 / ((σ - 1) ^ 2)) σ := by
        intro σ hσ
        rw [Set.uIcc_of_le hσ₀_le32] at hσ
        have hne : σ - 1 ≠ 0 := by linarith [(Set.mem_Icc.mp hσ).1]
        have hd := ((hasDerivAt_id σ).sub_const 1).inv hne |>.neg
        convert hd using 1
        · ext x; simp
        · simp only [id_eq]; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]
      have hσ0_sub : σ₀ - 1 = 1 / Real.log (M : ℝ) := by dsimp [σ₀]; ring
      have hc : -((3 / 2 : ℝ) - 1)⁻¹ = -2 := by norm_num
      rw [hσ0_sub, hc, one_div, inv_inv]; linarith
    have hval2 : (∫ σ in σ₀..(3 / 2 : ℝ), 1 / ((σ - 1) ^ 3)) ≤ (Real.log (M : ℝ)) ^ 2 := by
      have hderiv : ∀ σ ∈ Set.uIcc σ₀ (3 / 2 : ℝ), HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * ((x - 1) ^ 2)⁻¹) (1 / ((σ - 1) ^ 3)) σ := by
        intro σ hσ
        rw [Set.uIcc_of_le hσ₀_le32] at hσ
        have hne : σ - 1 ≠ 0 := by linarith [(Set.mem_Icc.mp hσ).1]
        have hsq_ne : (σ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
        have hd1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (σ - 1)) σ := by
          convert ((hasDerivAt_id σ).sub_const 1).pow 2 using 1
          · ext x; simp
          · simp only [id_eq]; ring
        have hd2 := (hd1.inv hsq_ne).const_mul (-(1 / 2 : ℝ))
        convert hd2 using 1
        field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
      have hσ0_sub : σ₀ - 1 = 1 / Real.log (M : ℝ) := by dsimp [σ₀]; ring
      have hc : -(1 / 2 : ℝ) * (((3 / 2 : ℝ) - 1) ^ 2)⁻¹ = -2 := by norm_num
      rw [hσ0_sub, hc, one_div (Real.log (M : ℝ)), inv_pow, inv_inv]
      linarith [sq_nonneg (Real.log (M : ℝ))]
    have hrew : (fun σ : ℝ =>
          K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) / ((σ - 1) ^ 2) +
          K_b * (1 / T) / ((σ - 1) ^ 3)) =
        fun σ => (K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ)) * (1 / ((σ - 1) ^ 2)) +
          (K_b * (1 / T)) * (1 / ((σ - 1) ^ 3)) := by ext σ; ring
    rw [hrew, intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hval1 (show 0 ≤ K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * Real.log (M : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hval2 (show 0 ≤ K_b * (1 / T) by positivity)
    have h3 : K_a * Real.exp (-(1 / 2 : ℝ) * D_inf) * (Real.log (M : ℝ)) ^ 2 +
        K_b * (1 / T) * (Real.log (M : ℝ)) ^ 2 ≤
        (K_a + K_b) * (Real.log (M : ℝ)) ^ 2 * (Real.exp (-(1 / 2 : ℝ) * D_inf) + 1 / T) := by
      have ha_nn : 0 ≤ K_a * (Real.log (M : ℝ)) ^ 2 * (1 / T) := by positivity
      have hb_nn : 0 ≤ K_b * (Real.log (M : ℝ)) ^ 2 * Real.exp (-(1 / 2 : ℝ) * D_inf) := by positivity
      linarith
    linarith
  -- Swap LHS via Fubini and bound ∫_{σ₀}^{3/2} e^{-2 σ v} dσ ≥ (1/80) / (v * e^{2 v})
  have hLHS_swap : (∫ σ in Set.Icc σ₀ (3 / 2 : ℝ),
        ∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) =
      ∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)),
        ‖A1_sum g v‖ ^ 2 * ∫ σ in Set.Icc σ₀ (3 / 2 : ℝ), Real.exp (-2 * σ * v) := by
    rw [MeasureTheory.integral_integral_swap hrect_prod]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    rw [integral_const_mul]
  have hLHS_lower : (1 / 80 : ℝ) * (∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)),
        ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) ≤
      ∫ v in Set.Icc (Real.log 2) (Real.log (M : ℝ)),
        ‖A1_sum g v‖ ^ 2 * ∫ σ in Set.Icc σ₀ (3 / 2 : ℝ), Real.exp (-2 * σ * v) := by
    rw [← integral_const_mul]
    have hint_lo : IntegrableOn (fun v : ℝ => (1 / 80 : ℝ) * (‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))))
        (Set.Icc (Real.log 2) (Real.log (M : ℝ))) := by
      have hden_m : Measurable (fun v : ℝ => v * Real.exp (2 * v)) :=
        (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
      have hnum_m : Measurable (fun v : ℝ => ‖A1_sum g v‖ ^ 2) := (measurable_A1_sum g).norm.pow_const 2
      have hquot_m : Measurable (fun v : ℝ => ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) := hnum_m.div hden_m
      have hmeas_v : Measurable (fun v : ℝ => (1 / 80 : ℝ) * (‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v)))) :=
        hquot_m.const_mul (1 / 80)
      refine (integrableOn_const (C := Real.log (M : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hmeas_v.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      obtain ⟨hv1, hv2⟩ := hv
      have hv_pos : 0 < v := lt_of_lt_of_le (Real.log_pos (by norm_num)) hv1
      rw [Real.norm_of_nonneg (by positivity)]
      have hA : ‖A1_sum g v‖ ≤ v * Real.exp v := norm_A1_sum_le hg hv_pos.le
      have hA2 : ‖A1_sum g v‖ ^ 2 ≤ v ^ 2 * Real.exp (2 * v) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hA 2
        rwa [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at this
      have hdiv : ‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v)) ≤ v := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show v * (v * Real.exp (2 * v)) = v ^ 2 * Real.exp (2 * v) by ring]
      exact (mul_le_mul_of_nonneg_left (hdiv.trans hv2) (by norm_num)).trans (by linarith : (1 / 80 : ℝ) * Real.log (M : ℝ) ≤ Real.log (M : ℝ))
    have hint_hi : IntegrableOn (fun v : ℝ => ‖A1_sum g v‖ ^ 2 * ∫ σ in Set.Icc σ₀ (3 / 2 : ℝ), Real.exp (-2 * σ * v))
        (Set.Icc (Real.log 2) (Real.log (M : ℝ))) := by
      have h1 := hrect_prod.integral_prod_right
      have hrew : (fun v : ℝ => ∫ σ in Set.Icc σ₀ (3 / 2 : ℝ), ‖A1_sum g v‖ ^ 2 * Real.exp (-2 * σ * v)) =
          fun v : ℝ => ‖A1_sum g v‖ ^ 2 * ∫ σ in Set.Icc σ₀ (3 / 2 : ℝ), Real.exp (-2 * σ * v) := by
        ext v; exact integral_const_mul _ _
      rwa [hrew] at h1
    refine setIntegral_mono_on hint_lo hint_hi measurableSet_Icc fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := hv
    have hv_gt_half : (1 / 2 : ℝ) < v := by
      have : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    have hv_pos : 0 < v := by linarith
    -- Evaluate ∫_{σ₀}^{3/2} exp(-2 σ v) dσ = (exp(-2 σ₀ v) - exp(-3 v)) / (2 v) ≥ (1 / 80) / (v * exp(2 v))
    have hint_exp : (∫ σ in Set.Icc σ₀ (3 / 2 : ℝ), Real.exp (-2 * σ * v)) =
        (Real.exp (-2 * σ₀ * v) - Real.exp (-3 * v)) / (2 * v) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hσ₀_le32]
      have hderiv : ∀ σ ∈ Set.uIcc σ₀ (3 / 2 : ℝ),
          HasDerivAt (fun x : ℝ => -Real.exp (-2 * x * v) / (2 * v)) (Real.exp (-2 * σ * v)) σ := fun σ _ => by
        have hd1 : HasDerivAt (fun x : ℝ => -2 * x * v) (-2 * v) σ := by
          have := ((hasDerivAt_id σ).const_mul (-2 : ℝ)).mul_const v
          simpa using this
        have hd2 := ((hd1.exp).neg).div_const (2 * v)
        convert hd2 using 1
        field_simp [hv_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h32 : -2 * (3 / 2 : ℝ) * v = -3 * v := by ring
      rw [h32]; ring
    rw [hint_exp]
    have hlow_exp : (1 / 80 : ℝ) / (v * Real.exp (2 * v)) ≤ (Real.exp (-2 * σ₀ * v) - Real.exp (-3 * v)) / (2 * v) := by
      -- 1 - exp(-(3 - 2 σ₀) v) ≥ 1 - exp(-1/4) ≥ 1/5, and exp(-2 (σ₀ - 1) v) ≥ exp(-2) ≥ 1/8
      have h1_4 : (1 / 4 : ℝ) ≤ (3 - 2 * σ₀) * v := by nlinarith
      have hexp14 : Real.exp (-((3 - 2 * σ₀) * v)) ≤ 4 / 5 := by
        have h1 : Real.exp (-((3 - 2 * σ₀) * v)) ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        have h2 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        have h3 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
          rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)
        linarith
      have hdiff_ge : (1 / 5 : ℝ) * Real.exp (-2 * σ₀ * v) ≤ Real.exp (-2 * σ₀ * v) - Real.exp (-3 * v) := by
        have hfac : Real.exp (-3 * v) = Real.exp (-2 * σ₀ * v) * Real.exp (-((3 - 2 * σ₀) * v)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hfac]
        nlinarith [Real.exp_pos (-2 * σ₀ * v)]
      have he2_ge : (1 / 8 : ℝ) * Real.exp (-2 * v) ≤ Real.exp (-2 * σ₀ * v) := by
        have h1 : Real.exp (-2 * σ₀ * v) = Real.exp (-2 * v) * Real.exp (-2 * (σ₀ - 1) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]
        have h2 : -2 ≤ -2 * (σ₀ - 1) * v := by
          have hσ0_sub : σ₀ - 1 = 1 / Real.log (M : ℝ) := by dsimp [σ₀]; ring
          have hvr : v / Real.log (M : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hv2
          rw [hσ0_sub]; linarith [show -2 * (1 / Real.log (M : ℝ)) * v = -2 * (v / Real.log (M : ℝ)) by ring]
        have h3 : (1 / 8 : ℝ) ≤ Real.exp (-2 : ℝ) := by
          have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have he2 : Real.exp 2 < 8 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith [Real.exp_pos 1]
          rw [Real.exp_neg]
          exact (by norm_num : (1 / 8 : ℝ) ≤ (8 : ℝ)⁻¹).trans (inv_anti₀ (Real.exp_pos 2) he2.le)
        rw [mul_comm (1 / 8 : ℝ)]
        exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.mpr h2)) (Real.exp_pos _).le
      have hnum : (1 / 40 : ℝ) * Real.exp (-2 * v) ≤ Real.exp (-2 * σ₀ * v) - Real.exp (-3 * v) := by linarith
      have hlhs_eq : (1 / 80 : ℝ) / (v * Real.exp (2 * v)) = ((1 / 40 : ℝ) * Real.exp (-2 * v)) / (2 * v) := by
        rw [show (-2 * v : ℝ) = -(2 * v) by ring, Real.exp_neg]
        field_simp [hv_pos.ne', (Real.exp_pos (2 * v)).ne']
        ring
      rw [hlhs_eq]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlow_exp (sq_nonneg ‖A1_sum g v‖)
    linarith [show (1 / 80 : ℝ) * (‖A1_sum g v‖ ^ 2 / (v * Real.exp (2 * v))) =
        ‖A1_sum g v‖ ^ 2 * ((1 / 80 : ℝ) / (v * Real.exp (2 * v))) by ring]
  have htot := hLHS_lower.trans (hLHS_swap.symm.trans_le (hint_mono.trans hRHS_eval))
  have hfin := mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 80)
  dsimp only [C_1]
  linarith

end
end Conjectures.Goldbach.Ogp07.Mrt

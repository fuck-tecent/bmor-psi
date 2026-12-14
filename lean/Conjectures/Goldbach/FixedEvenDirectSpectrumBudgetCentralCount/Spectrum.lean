import Mathlib
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Window
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Mellin
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Model
import Conjectures.Goldbach.FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic
import Conjectures.Goldbach.FixedEvenTwoScaleTransformFullTime

open MeasureTheory Real Filter Set Topology
open FixedEvenDirectSpectrumBudgetCentralCount.Window
open FixedEvenDirectSpectrumBudgetCentralCount.Mellin

noncomputable section
namespace FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic

private lemma budget_integrable_of_exp_decay {F : ℝ → ℂ} {B K_NB : ℝ} (θ : ℝ)
    (hB0 : 0 < B) (hK_pos : 0 < K_NB) (hcont : Continuous F)
    (hK_bd : ∀ u : ℝ, ‖F u‖ ≤ K_NB * Real.exp (-|u|)) :
    Integrable (fun u : ℝ => max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ))) := by
  have hBθ_pos : 0 < B ^ θ := Real.rpow_pos_of_pos hB0 θ
  set R : ℝ := max 1 (12 * K_NB / B ^ θ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 12 * K_NB / B ^ θ ≤ R := le_max_right _ _
  let φ : ℝ → ℝ := fun u => max 0 (Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ))
  have hφ_meas : Measurable φ :=
    measurable_const.max (Real.measurable_log.comp
      (((measurable_const.add (measurable_id.pow_const 2)).mul
        hcont.norm.measurable).div_const _))
  have hφ_zero : ∀ u : ℝ, R ≤ |u| → φ u = 0 := by
    intro u hu
    have hu1 : 1 ≤ |u| := hR1.trans hu
    have hexp_ge : |u| ^ 3 / 6 ≤ Real.exp |u| := by
      have h := Real.sum_le_exp_of_nonneg (abs_nonneg u) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      have hnn : 0 ≤ 1 + |u| + u ^ 2 / 2 := by positivity
      linarith
    have h1u : 1 + u ^ 2 ≤ 2 * |u| ^ 2 := by
      rw [← sq_abs u]; nlinarith
    have hprod_le : (1 + u ^ 2) * Real.exp (-|u|) ≤ 12 / |u| := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
      have h1 : (1 + u ^ 2) * |u| ≤ 2 * |u| ^ 3 := by nlinarith
      nlinarith
    have harg_le : (1 + u ^ 2) * ‖F u‖ / B ^ θ ≤ 1 := by
      have hstep1 : (1 + u ^ 2) * ‖F u‖ / B ^ θ ≤ (1 + u ^ 2) * (K_NB * Real.exp (-|u|)) / B ^ θ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hK_bd u) (by positivity)) hBθ_pos.le
      calc (1 + u ^ 2) * ‖F u‖ / B ^ θ
          ≤ (1 + u ^ 2) * (K_NB * Real.exp (-|u|)) / B ^ θ := hstep1
        _ = (K_NB / B ^ θ) * ((1 + u ^ 2) * Real.exp (-|u|)) := by ring
        _ ≤ (K_NB / B ^ θ) * (12 / |u|) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (12 * K_NB / B ^ θ) / |u| := by ring
        _ ≤ R / |u| := div_le_div_of_nonneg_right hR2 (by linarith)
        _ ≤ 1 := (div_le_one (by linarith)).mpr hu
    have hlog_le : Real.log ((1 + u ^ 2) * ‖F u‖ / B ^ θ) ≤ 0 := by
      by_cases h0 : (1 + u ^ 2) * ‖F u‖ / B ^ θ = 0
      · rw [h0, Real.log_zero]
      · exact Real.log_nonpos (by positivity) harg_le
    exact max_eq_left hlog_le
  set M_R : ℝ := max 0 (Real.log ((1 + R ^ 2) * K_NB / B ^ θ))
  have hdom_int : Integrable ((Icc (-R) R).indicator (fun _ : ℝ => M_R)) :=
    (integrableOn_const (hs := (measure_Icc_lt_top (μ := volume)).ne)).integrable_indicator measurableSet_Icc
  refine hdom_int.mono' hφ_meas.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  by_cases hu : |u| ≤ R
  · have hmem : u ∈ Icc (-R) R := abs_le.mp hu
    rw [indicator_of_mem hmem]
    refine max_le (le_max_left _ _) ?_
    by_cases h0 : (1 + u ^ 2) * ‖F u‖ / B ^ θ = 0
    · rw [h0, Real.log_zero]; exact le_max_left _ _
    · have hpos : 0 < (1 + u ^ 2) * ‖F u‖ / B ^ θ :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hu2 : u ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      have hfu : ‖F u‖ ≤ K_NB :=
        (hK_bd u).trans (by
          have hle1 : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg u))
          nlinarith)
      have harg : (1 + u ^ 2) * ‖F u‖ / B ^ θ ≤ (1 + R ^ 2) * K_NB / B ^ θ :=
        div_le_div_of_nonneg_right (mul_le_mul (by linarith) hfu (norm_nonneg _) (by positivity)) hBθ_pos.le
      exact (Real.log_le_log hpos harg).trans (le_max_right _ _)
  · change φ u ≤ _
    rw [hφ_zero u (le_of_not_ge hu), indicator_of_notMem (fun h => hu (abs_le.mpr h))]

lemma f_dirichlet_and_budget {N : ℕ} {B C_W : ℝ}
    (hN : 16 ≤ N) (he : Even N) (hB : 1 ≤ B) (hCW : 0 < C_W)
    (hM : 0 < M B (1 / 2))
    (hW : ∀ x : ℝ, 0 < x →
      W B (1 / 2) x ≤ C_W * B * (2 * x) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-2 * η₀ * |Real.log (2 * x)|) / (1 + B * |Real.log (2 * x)|) ^ 2) :
    Continuous (f N B) ∧
    (∀ θ : ℝ, Integrable (fun u : ℝ => max 0 (Real.log ((1 + u ^ 2) * ‖f N B u‖ / B ^ θ)))) ∧
    (∀ u : ℝ,
      let z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      2 * (Real.pi : ℂ) * f N B u =
        (1 - (2 : ℂ) ^ (-z)) * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B u) ∧
    (∀ u : ℝ, Summable (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖)) ∧
    (∀ u : ℝ, (∑' k : ℕ, if N ≤ k then
        ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) ≤
      (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ)))) *
        B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ))) := by
  have hN2 : 2 ≤ N := by omega
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h16 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h16
    simpa [Real.log_exp] using this
  have hlogN_sq1 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hA_info : ∀ k : ℕ,
      IntegrableOn (fun v : ℝ => v ^ (1 / 100 : ℝ) * |A N (k + 1) B v|) (Ioi (0 : ℝ)) ∧
      (∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |A N (k + 1) B v|) ≤
        4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2 *
          ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) ∧
      (∀ u : ℝ,
        let z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
        (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (z - 1) * (A N (k + 1) B v : ℂ)) = cCoeff N (k + 1) B u) := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hinfo := A_integrable_and_mellin hN2 he hk1 hB hCW hM hW
    refine ⟨hinfo.1, hinfo.2.1.trans ?_, hinfo.2.2⟩
    have hj1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
    have hj_rpow1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) :=
      Real.one_le_rpow hj1 (by norm_num)
    have hlog_j : Real.log ((k + 1 : ℕ) : ℝ) ≤ 400 * ((k + 1 : ℕ) : ℝ) ^ (1 / 400 : ℝ) :=
      real_log_le_rpow_quarter _ hj1
    have hlog_sq : (Real.log (((k + 1) * N : ℕ) : ℝ)) ^ 2 ≤
        320002 * (Real.log (N : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hsq_add : (Real.log ((k + 1 : ℕ) : ℝ) + Real.log (N : ℝ)) ^ 2 ≤
          2 * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 + 2 * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (N : ℝ))]
      have hj_sq : (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 160000 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
        have hnn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg hj1
        have hs := pow_le_pow_left₀ hnn hlog_j 2
        refine hs.trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (((k + 1 : ℕ) : ℝ) ^ (1 / 400 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
      have hterm_a : 2 * (Real.log ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
          320000 * (Real.log (N : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
        have : 320000 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) ≤
            320000 * (Real.log (N : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (1 / 200 : ℝ)]
        linarith
      have hterm_b : 2 * (Real.log (N : ℝ)) ^ 2 ≤
          2 * (Real.log (N : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
        nlinarith [sq_nonneg (Real.log (N : ℝ))]
      linarith
    have hB_log : (1 : ℝ) ≤ B * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hmod_le : 4 * C_W ^ 2 * (2 : ℝ) ^ 205 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) ≤
        4 * C_W ^ 2 * (2 : ℝ) ^ 205 * B * (Real.log (N : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
      have : 0 ≤ 4 * C_W ^ 2 * (2 : ℝ) ^ 205 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by positivity
      nlinarith
    have hact_le : 4 * C_W ^ 2 * B * (Real.log (((k + 1) * N : ℕ) : ℝ)) ^ 2 ≤
        4 * C_W ^ 2 * 320002 * B * (Real.log (N : ℝ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_sq (by positivity : 0 ≤ 4 * C_W ^ 2 * B)
      linarith
    linarith
  have hsum_201 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))) :=
    summable_nat_add_one_rpow (201 / 200) (by norm_num)
  have hsum_401 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ))) :=
    summable_nat_add_one_rpow (401 / 400) (by norm_num)
  -- Apply FixedEvenTwoScaleTransformFullTime
  let AC : ℕ → ℝ → ℂ := fun k v => (A N (k + 1) B v : ℂ)
  have hAC_meas : ∀ k, Measurable (AC k) := fun k =>
    Complex.continuous_ofReal.measurable.comp (measurable_A N (k + 1) B)
  have hAC_int : ∀ k, IntegrableOn (fun v => v ^ ((101 / 100 : ℝ) - 1) * ‖AC k v‖) (Ioi (0 : ℝ)) := by
    intro k
    refine (hA_info k).1.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp only [AC]
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hL_sum : Summable (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) *
        ∫ v in Ioi (0 : ℝ), v ^ ((101 / 100 : ℝ) - 1) * ‖AC k v‖) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (norm_nonneg _))) ?_
      (hsum_201.mul_left (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2))
    intro k
    have heq : (∫ v in Ioi (0 : ℝ), v ^ ((101 / 100 : ℝ) - 1) * ‖AC k v‖) =
        ∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |A N (k + 1) B v| := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      dsimp only [AC]; rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left (hA_info k).2.1
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (-(101 / 100 : ℝ)))
    refine hmul.trans_eq ?_
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]; norm_num
    calc ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) *
            (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2 *
              ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ))
        = (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2) *
            (((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ = _ := by rw [hrpow]
  have htwo := Conjectures.Goldbach.FixedEvenTwoScaleTransformFullTime AC (101 / 100 : ℝ)
    hAC_meas hAC_int hL_sum
  set gτ : ℝ → ℂ := fun τ => ∑' k : ℕ, (Real.exp ((101 / 100 : ℝ) * τ) : ℂ) *
    (AC k (((k + 1 : ℕ) : ℝ) * Real.exp τ) - AC k (2 * ((k + 1 : ℕ) : ℝ) * Real.exp τ))
  have hgτ_eq : ∀ τ : ℝ,
      (((Real.exp ((101 / 100 : ℝ) * τ) *
        (∑' k : ℕ, (A N (k + 1) B (((k + 1 : ℕ) : ℝ) * Real.exp τ) -
          A N (k + 1) B (2 * ((k + 1 : ℕ) : ℝ) * Real.exp τ)))) : ℝ) : ℂ) = gτ τ := by
    intro τ
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp only [AC]
    rw [Complex.ofReal_sub]
  have hf_eq_int : ∀ u : ℝ,
      f N B u = (∫ τ : ℝ, gτ τ * Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)) / (2 * (Real.pi : ℂ)) := by
    intro u
    unfold f
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [hgτ_eq τ]
  have hf_dir : ∀ u : ℝ,
      let z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
      2 * (Real.pi : ℂ) * f N B u =
        (1 - (2 : ℂ) ^ (-z)) * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B u := by
    intro u z
    rw [hf_eq_int u, mul_div_cancel₀ _ (by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
    rw [htwo.2.2 u]
    congr 1
    refine tsum_congr fun k => ?_
    congr 1
    exact (hA_info k).2.2 u
  have hf_cont : Continuous (f N B) := by
    have hcont_int : Continuous (fun u : ℝ => ∫ τ : ℝ, gτ τ * Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun τ => ‖gτ τ‖) ?_ ?_ htwo.1.norm ?_
      · intro u
        exact htwo.1.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
      · intro u
        refine Eventually.of_forall fun τ => ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      · refine Eventually.of_forall fun τ => ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))
    have : f N B = fun u => (∫ τ : ℝ, gτ τ * Complex.exp (((u * τ : ℝ) : ℂ) * Complex.I)) / (2 * (Real.pi : ℂ)) :=
      funext hf_eq_int
    rw [this]
    exact hcont_int.div_const _
  -- Pointwise norm bound on cCoeff from I_k
  have hcCoeff_le_Ik : ∀ k : ℕ, ∀ u : ℝ,
      ‖cCoeff N (k + 1) B u‖ ≤
        4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2 *
          ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) := by
    intro k u
    rw [← (hA_info k).2.2 u]
    refine (norm_integral_le_integral_norm _).trans ?_
    have heq : (∫ v in Ioi (0 : ℝ), ‖(v : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
        (A N (k + 1) B v : ℂ)‖) = ∫ v in Ioi (0 : ℝ), v ^ (1 / 100 : ℝ) * |A N (k + 1) B v| := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := mem_Ioi.mp hv
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_real, Real.norm_eq_abs]
      have hre : ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1).re = 1 / 100 := by simp; norm_num
      rw [hre]
    rw [heq]
    exact (hA_info k).2.1
  have hsum_c : ∀ u : ℝ, Summable (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖) := by
    intro u
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (norm_nonneg _)) ?_
      (hsum_201.mul_left (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2))
    intro k
    have hmul := mul_le_mul_of_nonneg_left (hcCoeff_le_Ik k u)
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (-(101 / 100 : ℝ)))
    refine hmul.trans_eq ?_
    have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]; norm_num
    calc ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) *
            (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2 *
              ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ))
        = (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2) *
            (((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ)) := by ring
      _ = _ := by rw [hrpow]
  -- High-k tail bound
  have htail_hi : ∀ u : ℝ, (∑' k : ℕ, if N ≤ k then
        ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) ≤
      (4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ)))) *
        B * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 400 : ℝ)) := by
    intro u
    set M_const := 4 * C_W ^ 2 * (320002 + (2 : ℝ) ^ 205) * B * (Real.log (N : ℝ)) ^ 2
    have hterm : ∀ k : ℕ, (if N ≤ k then
        ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) ≤
        M_const * (N : ℝ) ^ (-(1 / 400 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ)) := by
      intro k
      by_cases hkN : N ≤ k
      · rw [ite_eq_left hkN]
        have hjN : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ k + 1 by omega)
        have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
        have hj0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hrpow_split : ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) =
            ((k + 1 : ℕ) : ℝ) ^ (-(1 / 400 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ)) := by
          rw [← Real.rpow_add hj0, ← Real.rpow_add hj0]; norm_num
        have hdec : ((k + 1 : ℕ) : ℝ) ^ (-(1 / 400 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 400 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hN0 hjN (by norm_num)
        have h1 := mul_le_mul_of_nonneg_left (hcCoeff_le_Ik k u)
          (Real.rpow_nonneg hj0.le (-(101 / 100 : ℝ)))
        calc ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖
            ≤ M_const * (((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ)) := by
              linarith
          _ = M_const * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 400 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ))) := by
              rw [hrpow_split]
          _ ≤ M_const * ((N : ℝ) ^ (-(1 / 400 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdec (by positivity)) (by positivity)
          _ = M_const * (N : ℝ) ^ (-(1 / 400 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(401 / 400 : ℝ)) := by ring
      · rw [ite_eq_right hkN]; positivity
    have hsum_ite : Summable (fun k : ℕ => if N ≤ k then
        ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ‖cCoeff N (k + 1) B u‖ else 0) :=
      Summable.of_nonneg_of_le
        (fun k => by
          by_cases h : N ≤ k
          · rw [ite_eq_left h]; positivity
          · rw [ite_eq_right h])
        hterm (hsum_401.mul_left _)
    have hle := hsum_ite.tsum_le_tsum hterm (hsum_401.mul_left _)
    rw [tsum_mul_left] at hle
    exact hle.trans_eq (by unfold M_const; ring)
  -- Exponential decay of f N B u and budget integrability
  have hf_exp : ∃ K_NB : ℝ, 0 < K_NB ∧ ∀ u : ℝ, ‖f N B u‖ ≤ K_NB * Real.exp (-|u|) := by
    obtain ⟨C_B, hCB_pos, hCB⟩ := Hc_exp_decay hM
    have hMod_exp : ∀ u : ℝ, ‖ModC B u‖ ≤ C_B * Real.exp (-|u|) := by
      intro u
      have hMod_eq := (Mellin.Mod_bounds hB hCW hM hW).2.2.2.2.1 u
      rw [hMod_eq]
      have hconst_int : IntegrableOn (fun _ : ℝ => C_B * Real.exp (-|u|)) (Ioo (0 : ℝ) 1) :=
        integrableOn_const (hs := (measure_Ioo_lt_top (μ := volume)).ne)
      have hle := norm_integral_le_integral_norm (fun r => Hc B r u) (μ := volume.restrict (Ioo (0 : ℝ) 1))
      have hint_Hc : IntegrableOn (fun r => ‖Hc B r u‖) (Ioo (0 : ℝ) 1) := by
        have hdom_r : IntegrableOn (fun r : ℝ => 4 * C_W ^ 2 * B / (1 + 2 * B * |r - 1 / 2|) ^ 2) (Ioo (0 : ℝ) 1) := by
          have hcont : Continuous (fun r : ℝ => 4 * C_W ^ 2 * B / (1 + 2 * B * |r - 1 / 2|) ^ 2) :=
            continuous_const.div (((continuous_const.add (continuous_const.mul
              (continuous_id.sub continuous_const).abs)).pow 2))
              (fun r => pow_ne_zero 2 (add_pos_of_pos_of_nonneg zero_lt_one
                (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _))).ne')
          exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hmeas_Hc : AEStronglyMeasurable (fun r => ‖Hc B r u‖) (volume.restrict (Ioo (0 : ℝ) 1)) := by
          have hP := measurable_Pwin B
          have h2 : Measurable (fun p : ℝ × ℝ =>
              (p.1 : ℂ) ^ ((((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I) - 1) *
                ((p.1 * Pwin B p.1 p.2 : ℝ) : ℂ)) :=
            ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _).mul
              (Complex.continuous_ofReal.measurable.comp (measurable_fst.mul hP))
          exact h2.stronglyMeasurable.integral_prod_left.norm.aestronglyMeasurable
        exact hdom_r.mono' hmeas_Hc ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have hH0 := H0_integrable_and_bound hB hCW hM hW hr.1 hr.2
          exact (Hc_norm_le hM hH0.1 u).trans hH0.2)
      calc ‖∫ r in Ioo (0 : ℝ) 1, Hc B r u‖
          ≤ ∫ r in Ioo (0 : ℝ) 1, ‖Hc B r u‖ := hle
        _ ≤ ∫ _r in Ioo (0 : ℝ) 1, C_B * Real.exp (-|u|) :=
            setIntegral_mono_on hint_Hc hconst_int measurableSet_Ioo fun r hr => hCB r hr u
        _ = C_B * Real.exp (-|u|) := by
            rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0)]
            ring
    have hcCoeff_exp : ∀ k : ℕ, ∀ u : ℝ,
        ‖cCoeff N (k + 1) B u‖ ≤
          C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 *
            ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|) := by
      intro k u
      set j := k + 1
      set X := j * N
      have hj1 : 1 ≤ j := Nat.succ_pos k
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
      let F := (Finset.Ico 1 X).filter (fun m => (m * (X - m)).Coprime N)
      have hact : ‖actualC N j B u‖ ≤ C_B * (Real.log (X : ℝ)) ^ 2 * Real.exp (-|u|) := by
        unfold actualC
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hsum_le : ‖∑ m ∈ F, ((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
            Hc B ((m : ℝ) / (X : ℝ)) u‖ ≤
            (F.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (C_B * Real.exp (-|u|))) := by
          refine (norm_sum_le _ _).trans ?_
          calc (∑ m ∈ F, ‖((ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (X - m) : ℝ) : ℂ) *
                  Hc B ((m : ℝ) / (X : ℝ)) u‖)
              ≤ ∑ _m ∈ F, ((Real.log (X : ℝ)) ^ 2 * (C_B * Real.exp (-|u|))) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
                rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)]
                have hr : (m : ℝ) / (X : ℝ) ∈ Ioo (0 : ℝ) 1 :=
                  ⟨div_pos (by exact_mod_cast hmI.1) hXpos, (div_lt_one hXpos).mpr (by exact_mod_cast hmI.2)⟩
                exact mul_le_mul (vonMangoldt_mul_le_sq_log hmI.1 hmI.2) (hCB _ hr u) (norm_nonneg _) (sq_nonneg _)
            _ = (F.card : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (C_B * Real.exp (-|u|))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (F.card : ℝ) ≤ (X : ℝ) := by
          have h1 : F.card ≤ (Finset.Ico 1 X).card := Finset.card_le_card (Finset.filter_subset _ _)
          rw [Nat.card_Ico] at h1
          exact_mod_cast (h1.trans (Nat.sub_le X 1))
        have hpref_le : (N.totient : ℝ) / ((j : ℝ) * (N : ℝ) ^ 2) * (X : ℝ) ≤ 1 := by
          have hXeq : (X : ℝ) = (j : ℝ) * (N : ℝ) := by unfold X; push_cast; rfl
          rw [hXeq]
          rw [show (N.totient : ℝ) / ((j : ℝ) * (N : ℝ) ^ 2) * ((j : ℝ) * (N : ℝ)) =
              (N.totient : ℝ) / (N : ℝ) by field_simp [(by positivity : (j : ℝ) ≠ 0), (by positivity : (N : ℝ) ≠ 0)]]
          exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le N)
        calc (N.totient : ℝ) / ((j : ℝ) * (N : ℝ) ^ 2) * ‖∑ m ∈ F, _‖
            ≤ (N.totient : ℝ) / ((j : ℝ) * (N : ℝ) ^ 2) *
                ((X : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (C_B * Real.exp (-|u|)))) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
                (by positivity)
          _ = ((N.totient : ℝ) / ((j : ℝ) * (N : ℝ) ^ 2) * (X : ℝ)) *
                (C_B * (Real.log (X : ℝ)) ^ 2 * Real.exp (-|u|)) := by ring
          _ ≤ 1 * (C_B * (Real.log (X : ℝ)) ^ 2 * Real.exp (-|u|)) :=
              mul_le_mul_of_nonneg_right hpref_le (by positivity)
          _ = C_B * (Real.log (X : ℝ)) ^ 2 * Real.exp (-|u|) := one_mul _
      have hmod : ‖(((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * ModC B u‖ ≤
          C_B * (2 : ℝ) ^ 205 * (j : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (S_nonneg X))]
        have hS := totient_mul_S_rpow_le hN2 he hj1
        have hMexp := hMod_exp u
        calc (N.totient : ℝ) / (N : ℝ) * S X * ‖ModC B u‖
            ≤ ((2 : ℝ) ^ 205 * (j : ℝ) ^ (1 / 200 : ℝ)) * (C_B * Real.exp (-|u|)) :=
              mul_le_mul hS hMexp (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hlog_sq : (Real.log (X : ℝ)) ^ 2 ≤ 320002 * (Real.log (N : ℝ)) ^ 2 * (j : ℝ) ^ (1 / 200 : ℝ) := by
        unfold X; rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        have hj_rpow1 : (1 : ℝ) ≤ (j : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow hjR (by norm_num)
        have hlog_j := real_log_le_rpow_quarter (j : ℝ) hjR
        have hj_sq : (Real.log (j : ℝ)) ^ 2 ≤ 160000 * (j : ℝ) ^ (1 / 200 : ℝ) := by
          have hs := pow_le_pow_left₀ (Real.log_nonneg hjR) hlog_j 2
          refine hs.trans_eq ?_
          rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ (1 / 400 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
          norm_num
        nlinarith [sq_nonneg (Real.log (j : ℝ) - Real.log (N : ℝ)),
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ)) (1 / 200 : ℝ)]
      have htri := norm_sub_le (actualC N j B u) ((((N.totient : ℝ) / (N : ℝ) * S X : ℝ) : ℂ) * ModC B u)
      have h1 : C_B * (Real.log (X : ℝ)) ^ 2 * Real.exp (-|u|) ≤
          C_B * 320002 * (Real.log (N : ℝ)) ^ 2 * (j : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_sq (Real.exp_pos (-|u|)).le) hCB_pos.le
        linarith
      have h2 : C_B * (2 : ℝ) ^ 205 * (j : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|) ≤
          C_B * (2 : ℝ) ^ 205 * (Real.log (N : ℝ)) ^ 2 * (j : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|) := by
        have : 0 ≤ C_B * (2 : ℝ) ^ 205 * (j : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|) := by positivity
        nlinarith
      unfold cCoeff
      linarith
    set Z201 := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ))
    have hZ_pos : 0 < Z201 := by
      have h0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by norm_num
      exact lt_of_lt_of_le h0 (hsum_201.le_tsum 0 fun k _ => by positivity)
    refine ⟨(1 / Real.pi) * (C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 * Z201),
      by positivity, fun u => ?_⟩
    set z : ℂ := ((101 / 100 : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hdir := hf_dir u
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hnorm_eq : 2 * Real.pi * ‖f N B u‖ =
        ‖1 - (2 : ℂ) ^ (-z)‖ * ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B u‖ := by
      have h := congrArg norm hdir
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le] at h
      exact h
    have hfac2 : ‖1 - (2 : ℂ) ^ (-z)‖ ≤ 2 := by
      refine (norm_sub_le 1 _).trans ?_
      rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hre : (-z).re = -(101 / 100 : ℝ) := by unfold z; simp
      rw [hre]
      have hle1 : (2 : ℝ) ^ (-(101 / 100 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      linarith
    have hsum_bd : ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B u‖ ≤
        C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 * Z201 * Real.exp (-|u|) := by
      have hsum_norm : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) ^ (-z) * cCoeff N (k + 1) B u‖) := by
        refine (hsum_c u).congr fun k => ?_
        rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hre : (-z).re = -(101 / 100 : ℝ) := by unfold z; simp
        rw [hre]
      refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
      have hle := hsum_norm.tsum_le_tsum (fun k => by
        rw [norm_mul, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        have hre : (-z).re = -(101 / 100 : ℝ) := by unfold z; simp
        rw [hre]
        have h1 := mul_le_mul_of_nonneg_left (hcCoeff_exp k u)
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) (-(101 / 100 : ℝ)))
        refine h1.trans_eq ?_
        have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) =
            ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]; norm_num
        calc ((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) *
                (C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 *
                  ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ) * Real.exp (-|u|))
            = C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 * Real.exp (-|u|) *
                (((k + 1 : ℕ) : ℝ) ^ (-(101 / 100 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / 200 : ℝ)) := by ring
          _ = C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 * Real.exp (-|u|) *
                ((k + 1 : ℕ) : ℝ) ^ (-(201 / 200 : ℝ)) := by rw [hrpow])
        (hsum_201.mul_left _)
      rw [tsum_mul_left] at hle
      exact hle.trans_eq (by ring)
    have hmul_bd : 2 * Real.pi * ‖f N B u‖ ≤
        2 * (C_B * (320002 + (2 : ℝ) ^ 205) * (Real.log (N : ℝ)) ^ 2 * Z201 * Real.exp (-|u|)) := by
      rw [hnorm_eq]
      exact mul_le_mul hfac2 hsum_bd (norm_nonneg _) (by norm_num)
    have hdiv := (le_div_iff₀' h2pi_pos).mpr hmul_bd
    refine hdiv.trans_eq ?_
    field_simp [Real.pi_ne_zero]
  -- Budget integrability from continuity + compact support of max 0 (log(...))
  have hbudget_int : ∀ θ : ℝ,
      Integrable (fun u : ℝ => max 0 (Real.log ((1 + u ^ 2) * ‖f N B u‖ / B ^ θ))) := by
    intro θ
    obtain ⟨K_NB, hK_pos, hK_bd⟩ := hf_exp
    exact budget_integrable_of_exp_decay θ (by linarith) hK_pos hf_cont hK_bd
  exact ⟨hf_cont, hbudget_int, hf_dir, hsum_c, htail_hi⟩


end FixedEvenDirectSpectrumBudgetCentralCount.Arithmetic
end

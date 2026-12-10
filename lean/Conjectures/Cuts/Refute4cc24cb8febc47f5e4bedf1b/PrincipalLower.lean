import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.Algebra
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.AbelPsi

namespace RefuteMatchingBudget
noncomputable section

open Finset MeasureTheory Set Filter
open scoped Topology

/-! ### Principal-character prime sum and model -/

def rateC (θ : ℝ) : ℂ :=
  (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I

def modelF (N j : ℕ) (θ t : ℝ) : ℂ :=
  (((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * ((t ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
    Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))

def modelF' (N j : ℕ) (θ t : ℝ) : ℂ :=
  (((N : ℝ) ^ (j + 1))⁻¹ : ℂ) *
    ((((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
      Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ)) -
  (((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * ((t ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
    (rateC θ / (N : ℂ)) * Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))

def mainModel (N j : ℕ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    (rateC θ) ^ (-(((j : ℝ) + 3 / 2 : ℝ) : ℂ)) *
    Complex.Gamma (((j : ℝ) + 3 / 2 : ℝ) : ℂ)

def principalSum (p N j : ℕ) (η θ : ℝ) : ℂ :=
  ∑' n : ℕ, (if p ∣ n then (0 : ℂ) else (aReal N j η n : ℂ)) *
    Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

def fullPrimeSum (N j : ℕ) (η θ : ℝ) : ℂ :=
  ∑' n : ℕ, (aReal N j η n : ℂ) *
    Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

lemma norm_rateC_sq (θ : ℝ) : ‖rateC θ‖ ^ 2 = 84 ^ 2 + (2 * Real.pi * θ) ^ 2 := by
  have hre : (rateC θ).re = 84 := by simp [rateC]
  have him : (rateC θ).im = -(2 * Real.pi * θ) := by simp [rateC]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

lemma norm_rateC_pos (θ : ℝ) : 0 < ‖rateC θ‖ := by
  have hsq : 0 < ‖rateC θ‖ ^ 2 := by
    rw [norm_rateC_sq]
    positivity
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hsq; norm_num at hsq)

lemma norm_rateC_le_85 {θ : ℝ} (hθ : |θ| ≤ 1) : ‖rateC θ‖ ≤ 85 := by
  have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hθsq : θ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg θ]
  have hsq : ‖rateC θ‖ ^ 2 ≤ 85 ^ 2 := by
    rw [norm_rateC_sq]
    have h1 : (2 * Real.pi * θ) ^ 2 = 4 * Real.pi ^ 2 * θ ^ 2 := by ring
    have h2 : Real.pi ^ 2 ≤ 3.15 ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith
  nlinarith [norm_nonneg (rateC θ)]

lemma norm_exp_neg_rateC (θ x : ℝ) :
    ‖Complex.exp (-rateC θ * (x : ℂ))‖ = Real.exp (-84 * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [rateC]

private lemma norm_inv_nat_pow_c (N k : ℕ) :
    ‖(((N : ℝ) ^ k)⁻¹ : ℂ)‖ = ((N : ℝ) ^ k)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N)]

private lemma integrableOn_Ioi_comp_mul_left {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    IntegrableOn (fun x : ℝ => f (c * x)) (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator f) MeasureTheory.volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have h2 : Integrable (fun x : ℝ => (Set.Ioi (0 : ℝ)).indicator f (c * x)) MeasureTheory.volume :=
    h1.comp_mul_left' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos hc hx)),
      Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
  · have hcx : ¬ (0 < c * x) := fun h => hx (pos_of_mul_pos_right h hc.le)
    rw [Set.indicator_of_notMem (show c * x ∉ Set.Ioi (0 : ℝ) from hcx),
      Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]

lemma norm_mainModel (N j : ℕ) (θ : ℝ) :
    ‖mainModel N j θ‖ =
      Real.sqrt (N : ℝ) * ‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2)) *
        Real.Gamma ((j : ℝ) + 3 / 2) := by
  unfold mainModel
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcpow : ‖(rateC θ) ^ (-(((j : ℝ) + 3 / 2 : ℝ) : ℂ))‖ =
      ‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2)) := by
    have hr_ne : rateC θ ≠ 0 := norm_pos_iff.mp (norm_rateC_pos θ)
    rw [Complex.norm_cpow_of_ne_zero hr_ne]
    simp
  have hgam : ‖Complex.Gamma (((j : ℝ) + 3 / 2 : ℝ) : ℂ)‖ = Real.Gamma ((j : ℝ) + 3 / 2) := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  rw [hcpow, hgam]

lemma vonMangoldt_div_sqrt_le_two (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp [ArithmeticFunction.map_zero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_sq : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos hsq_pos
        linarith
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [Real.log_sqrt hn_pos.le]
        ring
      linarith
    have hvm : ArithmeticFunction.vonMangoldt n ≤ 2 * Real.sqrt (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans hlog_sq
    rw [div_le_iff₀ hsq_pos]
    exact hvm

lemma tsum_inv_sq_le_two : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
    simp [one_div]
  have hfin : ∀ K : ℕ, (∑ n ∈ Finset.range K, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 := by
    intro K
    induction K with
    | zero => norm_num
    | succ m _ =>
      have hbound : ∀ M : ℕ, 1 ≤ M →
          (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / ((n : ℝ) ^ 2)) ≤ 2 - 1 / (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ihk =>
          by_cases hk0 : k = 0
          · subst hk0
            norm_num
          · have hk1 : 1 ≤ k := by omega
            have hprev := ihk hk1
            have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
            rw [hset, Finset.sum_insert hnot]
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast
              have hk1p : (0 : ℝ) < (k : ℝ) + 1 := by linarith
              rw [div_sub_div _ _ hk_pos.ne' hk1p.ne', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
      by_cases hm0 : m = 0
      · subst hm0
        norm_num
      · have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
          ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have h0 : 0 ∉ Finset.Icc 1 m := by simp
        rw [hrange, Finset.sum_insert h0]
        have h1 := hbound m (by omega)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hinv : 0 ≤ 1 / (m : ℝ) := by positivity
        simp only [one_div] at h1 hinv
        norm_num
        linarith
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hfin)

lemma factorial_div_84_le_gamma {j : ℕ} (hj : j ≤ 60) :
    ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) ≤
      1220 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
  have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.Gamma_nat_eq_factorial]
    push_cast
    ring
  have hgam : Real.Gamma ((j : ℝ) + 1) ≤ 2 * Real.Gamma ((j : ℝ) + 3 / 2) :=
    gamma_nat_le_two_mul_half j
  have hpow : (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) = ((84 : ℝ) ^ (j + 1))⁻¹ * (Real.sqrt 84)⁻¹ := by
    have hsplit : -((j : ℝ) + 3 / 2) = -((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) := by
      push_cast
      ring
    rw [hsplit, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hsq84 : Real.sqrt 84 ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hj61 : (j : ℝ) + 1 ≤ 61 := by exact_mod_cast Nat.succ_le_succ hj
  have hgp : 0 ≤ Real.Gamma ((j : ℝ) + 3 / 2) := (Real.Gamma_pos_of_pos (by positivity)).le
  rw [hfac, hpow, div_eq_mul_inv]
  have h1 : ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) ≤ 122 * Real.Gamma ((j : ℝ) + 3 / 2) := by
    nlinarith
  have h2 : (1 : ℝ) ≤ 10 * (Real.sqrt 84)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr (by norm_num))]
    exact hsq84
  have h3 : (122 : ℝ) * Real.Gamma ((j : ℝ) + 3 / 2) * ((84 : ℝ) ^ (j + 1))⁻¹ ≤
      1220 * (((84 : ℝ) ^ (j + 1))⁻¹ * (Real.sqrt 84)⁻¹) * Real.Gamma ((j : ℝ) + 3 / 2) := by
    calc
      (122 : ℝ) * Real.Gamma ((j : ℝ) + 3 / 2) * ((84 : ℝ) ^ (j + 1))⁻¹
          = (122 * Real.Gamma ((j : ℝ) + 3 / 2) * ((84 : ℝ) ^ (j + 1))⁻¹) * 1 := by ring
      _ ≤ (122 * Real.Gamma ((j : ℝ) + 3 / 2) * ((84 : ℝ) ^ (j + 1))⁻¹) * (10 * (Real.sqrt 84)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1220 * (((84 : ℝ) ^ (j + 1))⁻¹ * (Real.sqrt 84)⁻¹) * Real.Gamma ((j : ℝ) + 3 / 2) := by ring
  have h4 : ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) * ((84 : ℝ) ^ (j + 1))⁻¹ ≤
      122 * Real.Gamma ((j : ℝ) + 3 / 2) * ((84 : ℝ) ^ (j + 1))⁻¹ :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  exact h4.trans h3

/-! ### Integral evaluation and Abel error for `modelF` -/

lemma modelF_hasDerivAt {N j : ℕ} (hN : 0 < N) (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (modelF N j θ) (modelF' N j θ t) t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp_r : HasDerivAt (fun s : ℝ => s ^ ((j : ℝ) + 1 / 2))
      (((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2)) t := by
    have h := Real.hasDerivAt_rpow_const (p := (j : ℝ) + 1 / 2) (Or.inl ht.ne')
    convert h using 1
    congr 2
    ring
  have hp_c : HasDerivAt (fun s : ℝ => ((s ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ))
      ((((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) t := hp_r.ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ => s / (N : ℝ)) (1 / (N : ℝ)) t := by
    simpa using (hasDerivAt_id t).div_const (N : ℝ)
  have harg : HasDerivAt (fun s : ℝ => -rateC θ * ((s / (N : ℝ) : ℝ) : ℂ))
      (-rateC θ * ((1 / (N : ℝ) : ℝ) : ℂ)) t :=
    hlin.ofReal_comp.const_mul (-rateC θ)
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-rateC θ * ((s / (N : ℝ) : ℝ) : ℂ)))
      (Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ)) * (-rateC θ * ((1 / (N : ℝ) : ℝ) : ℂ))) t :=
    harg.cexp
  have hprod := (hp_c.mul hexp).const_mul ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ))
  have hfun : (fun s : ℝ => (((N : ℝ) ^ (j + 1))⁻¹ : ℂ) *
      (((fun s : ℝ => ((s ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) *
        (fun s : ℝ => Complex.exp (-rateC θ * ((s / (N : ℝ) : ℝ) : ℂ)))) s)) = modelF N j θ := by
    ext s; unfold modelF; simp [Pi.mul_apply, mul_assoc]
  rw [hfun] at hprod
  convert hprod using 1
  unfold modelF'
  push_cast
  ring

lemma modelF_integral_eq {N j : ℕ} (hN : 0 < N) (θ : ℝ) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), modelF N j θ t) = mainModel N j θ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hchange := MeasureTheory.integral_comp_mul_left_Ioi (modelF N j θ) (0 : ℝ) hN_pos
  simp only [mul_zero] at hchange
  have hrew : (∫ x : ℝ in Set.Ioi (0 : ℝ), modelF N j θ ((N : ℝ) * x)) =
      (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        ConcentratedKernel84.transform (((j : ℝ) + 3 / 2 : ℝ) : ℂ) (rateC θ) := by
    unfold ConcentratedKernel84.transform ConcentratedKernel84.kernel
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    unfold modelF
    have hdiv : (N : ℝ) * x / (N : ℝ) = x := mul_div_cancel_left₀ x hN_pos.ne'
    have hrpow : ((N : ℝ) * x) ^ ((j : ℝ) + 1 / 2) =
        (N : ℝ) ^ ((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) + 1 / 2) :=
      Real.mul_rpow hN_pos.le hx_pos.le
    have hNpow : ((N : ℝ) ^ (j + 1))⁻¹ * (N : ℝ) ^ ((j : ℝ) + 1 / 2) = (Real.sqrt (N : ℝ))⁻¹ := by
      rw [show (j : ℝ) + 1 / 2 = ((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
        Real.rpow_add hN_pos, Real.rpow_natCast, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hcpow : (x : ℂ) ^ ((((j : ℝ) + 3 / 2 : ℝ) : ℂ) - 1) = ((x ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) := by
      rw [show (((j : ℝ) + 3 / 2 : ℝ) : ℂ) - 1 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow hx_pos.le]
    rw [hdiv, hrpow, hcpow]
    have hNpow_c : ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((N : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) =
        (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hNpow]
    calc
      (((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((N : ℝ) ^ ((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
          Complex.exp (-rateC θ * (x : ℂ))
          = ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((N : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) *
              ((x ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.exp (-rateC θ * (x : ℂ)) := by
        push_cast; ring
      _ = (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
            (((x ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.exp (-rateC θ * (x : ℂ))) := by
        rw [hNpow_c]; ring
  have htr := ConcentratedKernel84.transform_eq (s := (((j : ℝ) + 3 / 2 : ℝ) : ℂ)) (r := rateC θ)
    (by simp; positivity) (by simp [rateC])
  have hsc : (∫ t : ℝ in Set.Ioi (0 : ℝ), modelF N j θ t) =
      (N : ℂ) * ∫ x : ℝ in Set.Ioi (0 : ℝ), modelF N j θ ((N : ℝ) * x) := by
    have h1 := congr_arg (fun z : ℂ => (N : ℂ) * z) hchange
    rw [Complex.real_smul, ← mul_assoc] at h1
    have hinv : (N : ℂ) * (((N : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hN_pos.ne',
        Complex.ofReal_one]
    rw [hinv, one_mul] at h1
    exact h1.symm
  rw [hsc, hrew, htr]
  unfold mainModel
  have hsq : (N : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) = ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    calc
      (N : ℝ) * (Real.sqrt (N : ℝ))⁻¹
          = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [Real.mul_self_sqrt hN_pos.le]
      _ = Real.sqrt (N : ℝ) := by
        rw [mul_assoc, mul_inv_cancel₀ hsq_pos.ne', mul_one]
  calc
    (N : ℂ) * ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) *
        (rateC θ ^ (-(((j : ℝ) + 3 / 2 : ℝ) : ℂ)) * Complex.Gamma (((j : ℝ) + 3 / 2 : ℝ) : ℂ)))
        = ((N : ℂ) * (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ)) *
          rateC θ ^ (-(((j : ℝ) + 3 / 2 : ℝ) : ℂ)) * Complex.Gamma (((j : ℝ) + 3 / 2 : ℝ) : ℂ) := by
      ring
    _ = _ := by rw [hsq]

lemma modelF_integrableOn {N j : ℕ} (hN : 0 < N) (θ : ℝ) :
    IntegrableOn (modelF N j θ) (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hg := gamma_rpow_integrableOn (s := (j : ℝ) + 3 / 2) (by positivity)
  have hsc : IntegrableOn (fun t : ℝ =>
      ((N : ℝ) ^ (j + 1))⁻¹ * (t / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * (N : ℝ) ^ ((j : ℝ) + 1 / 2) *
        Real.exp (-84 * (t / (N : ℝ)))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    have h1 : IntegrableOn (fun x : ℝ => x ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * x))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
      convert hg using 2 with x
      ring_nf
    have h2 := integrableOn_Ioi_comp_mul_left (inv_pos.mpr hN_pos) h1
    have h3 : IntegrableOn (fun t : ℝ =>
        (((N : ℝ) ^ (j + 1))⁻¹ * (N : ℝ) ^ ((j : ℝ) + 1 / 2)) *
          (((N : ℝ)⁻¹ * t) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * ((N : ℝ)⁻¹ * t))))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
      h2.const_mul (((N : ℝ) ^ (j + 1))⁻¹ * (N : ℝ) ^ ((j : ℝ) + 1 / 2))
    refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [inv_mul_eq_div]
    ring
  have hmeas : AEStronglyMeasurable (modelF N j θ) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    unfold modelF
    have hc : ContinuousOn (fun t : ℝ =>
        (((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * ((t ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
          Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))) (Set.Ioi (0 : ℝ)) := by
      have h1 : Continuous (fun t : ℝ => t ^ ((j : ℝ) + 1 / 2)) :=
        continuous_id.rpow_const (fun _ => Or.inr (by positivity))
      have h2 : Continuous (fun t : ℝ => Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))) := by
        fun_prop
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp h1)).mul h2).continuousOn
    exact hc.aestronglyMeasurable measurableSet_Ioi
  refine hsc.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  unfold modelF
  rw [norm_mul, norm_mul, norm_exp_neg_rateC, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  rw [norm_inv_nat_pow_c]
  have hdiv : t ^ ((j : ℝ) + 1 / 2) = (t / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * (N : ℝ) ^ ((j : ℝ) + 1 / 2) := by
    rw [← Real.mul_rpow (by positivity) hN_pos.le, div_mul_cancel₀ t hN_pos.ne']
  rw [hdiv]
  ring_nf
  exact le_rfl

private def modelG (N j : ℕ) (x : ℝ) : ℝ :=
  (370 / Real.sqrt (N : ℝ) * (((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) - 1 / 2) + 85 * x ^ ((j : ℝ) + 1 / 2)) +
    (3872 / 24) * (((j : ℝ) + 1 / 2) * x ^ (j : ℝ) + 85 * x ^ ((j : ℝ) + 1)) +
    (2 / 24) * (((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) + 2) + 85 * x ^ ((j : ℝ) + 3))) *
    Real.exp (-84 * x)

private lemma modelG_integrableOn_and_val {N j : ℕ}
    (hN1 : 4000000000000000000 ≤ N) (hj : j ≤ 60) :
    IntegrableOn (modelG N j) (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    (∫ x : ℝ in Set.Ioi (0 : ℝ), modelG N j x) ≤
      400001 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1r : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hsqN : (2000000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNr_pos.le]
    linarith
  have i1 := gamma_rpow_integrableOn (s := (j : ℝ) + 1 / 2) (by positivity)
  have i2 := gamma_rpow_integrableOn (s := (j : ℝ) + 3 / 2) (by positivity)
  have i3 := gamma_rpow_integrableOn (s := (j : ℝ) + 1) (by positivity)
  have i4 := gamma_rpow_integrableOn (s := (j : ℝ) + 2) (by positivity)
  have i5 := gamma_rpow_integrableOn (s := (j : ℝ) + 3) (by positivity)
  have i6 := gamma_rpow_integrableOn (s := (j : ℝ) + 4) (by positivity)
  have heq : modelG N j = fun x =>
      (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-84 * x)) +
      (370 / Real.sqrt (N : ℝ) * 85) * (x ^ (((j : ℝ) + 3 / 2) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * 85) * (x ^ (((j : ℝ) + 2) - 1) * Real.exp (-84 * x)) +
      ((2 / 24) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 3) - 1) * Real.exp (-84 * x)) +
      ((2 / 24) * 85) * (x ^ (((j : ℝ) + 4) - 1) * Real.exp (-84 * x)) := by
    ext x; unfold modelG
    rw [show ((j : ℝ) + 1 / 2) - 1 = (j : ℝ) - 1 / 2 by ring,
      show ((j : ℝ) + 3 / 2) - 1 = (j : ℝ) + 1 / 2 by ring,
      show ((j : ℝ) + 1) - 1 = (j : ℝ) by ring,
      show ((j : ℝ) + 2) - 1 = (j : ℝ) + 1 by ring,
      show ((j : ℝ) + 3) - 1 = (j : ℝ) + 2 by ring,
      show ((j : ℝ) + 4) - 1 = (j : ℝ) + 3 by ring]
    ring
  have k1 : IntegrableOn (fun x : ℝ => (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) *
      (x ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-84 * x))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    i1.const_mul _
  have k2 : IntegrableOn (fun x : ℝ => (370 / Real.sqrt (N : ℝ) * 85) *
      (x ^ (((j : ℝ) + 3 / 2) - 1) * Real.exp (-84 * x))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    i2.const_mul _
  have k3 : IntegrableOn (fun x : ℝ => ((3872 / 24) * ((j : ℝ) + 1 / 2)) *
      (x ^ (((j : ℝ) + 1) - 1) * Real.exp (-84 * x))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    i3.const_mul _
  have k4 : IntegrableOn (fun x : ℝ => ((3872 / 24) * 85) *
      (x ^ (((j : ℝ) + 2) - 1) * Real.exp (-84 * x))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    i4.const_mul _
  have k5 : IntegrableOn (fun x : ℝ => ((2 / 24) * ((j : ℝ) + 1 / 2)) *
      (x ^ (((j : ℝ) + 3) - 1) * Real.exp (-84 * x))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    i5.const_mul _
  have k6 : IntegrableOn (fun x : ℝ => ((2 / 24) * 85) *
      (x ^ (((j : ℝ) + 4) - 1) * Real.exp (-84 * x))) (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
    i6.const_mul _
  have k12 : IntegrableOn (fun x : ℝ =>
      (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-84 * x)) +
      (370 / Real.sqrt (N : ℝ) * 85) * (x ^ (((j : ℝ) + 3 / 2) - 1) * Real.exp (-84 * x)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := k1.add k2
  have k13 : IntegrableOn (fun x : ℝ =>
      (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-84 * x)) +
      (370 / Real.sqrt (N : ℝ) * 85) * (x ^ (((j : ℝ) + 3 / 2) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1) - 1) * Real.exp (-84 * x)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := k12.add k3
  have k14 : IntegrableOn (fun x : ℝ =>
      (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-84 * x)) +
      (370 / Real.sqrt (N : ℝ) * 85) * (x ^ (((j : ℝ) + 3 / 2) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * 85) * (x ^ (((j : ℝ) + 2) - 1) * Real.exp (-84 * x)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := k13.add k4
  have k15 : IntegrableOn (fun x : ℝ =>
      (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1 / 2) - 1) * Real.exp (-84 * x)) +
      (370 / Real.sqrt (N : ℝ) * 85) * (x ^ (((j : ℝ) + 3 / 2) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 1) - 1) * Real.exp (-84 * x)) +
      ((3872 / 24) * 85) * (x ^ (((j : ℝ) + 2) - 1) * Real.exp (-84 * x)) +
      ((2 / 24) * ((j : ℝ) + 1 / 2)) * (x ^ (((j : ℝ) + 3) - 1) * Real.exp (-84 * x)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := k14.add k5
  refine ⟨by rw [heq]; exact k15.add k6, ?_⟩
  rw [heq]
  dsimp only
  rw [integral_add k15 k6, integral_add k14 k5, integral_add k13 k4, integral_add k12 k3,
    integral_add k1 k2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gamma_rpow_integral_real (by positivity), gamma_rpow_integral_real (by positivity),
    gamma_rpow_integral_real (by positivity), gamma_rpow_integral_real (by positivity),
    gamma_rpow_integral_real (by positivity), gamma_rpow_integral_real (by positivity)]
  set B := (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by positivity))
  have hj60 : (j : ℝ) ≤ 60 := by exact_mod_cast hj
  have hsq84_lt : Real.sqrt 84 < 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq84_gt : (9 : ℝ) < Real.sqrt 84 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hg1 : ((j : ℝ) + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) = Real.Gamma ((j : ℝ) + 3 / 2) := by
    rw [show (j : ℝ) + 3 / 2 = ((j : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hg2 : Real.Gamma ((j : ℝ) + 2) = ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) := by
    rw [show (j : ℝ) + 2 = ((j : ℝ) + 1) + 1 by ring, Real.Gamma_add_one (by positivity)]
  have hg3 : Real.Gamma ((j : ℝ) + 3) = ((j : ℝ) + 2) * (((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1)) := by
    rw [show (j : ℝ) + 3 = ((j : ℝ) + 2) + 1 by ring, Real.Gamma_add_one (by positivity), hg2]
  have hg4 : Real.Gamma ((j : ℝ) + 4) =
      ((j : ℝ) + 3) * (((j : ℝ) + 2) * (((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1))) := by
    rw [show (j : ℝ) + 4 = ((j : ℝ) + 3) + 1 by ring, Real.Gamma_add_one (by positivity), hg3]
  have hp1 : (84 : ℝ) ^ (-((j : ℝ) + 1 / 2)) = 84 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := by
    rw [show -((j : ℝ) + 1 / 2) = 1 + (-((j : ℝ) + 3 / 2)) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have hp3 : (84 : ℝ) ^ (-((j : ℝ) + 1)) = Real.sqrt 84 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := by
    rw [show -((j : ℝ) + 1) = (1 / 2 : ℝ) + (-((j : ℝ) + 3 / 2)) by ring,
      Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow]
  have hp4 : (84 : ℝ) ^ (-((j : ℝ) + 2)) = (Real.sqrt 84)⁻¹ * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := by
    rw [show -((j : ℝ) + 2) = (-(1 / 2 : ℝ)) + (-((j : ℝ) + 3 / 2)) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hp5 : (84 : ℝ) ^ (-((j : ℝ) + 3)) = (84 * Real.sqrt 84)⁻¹ * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := by
    rw [show -((j : ℝ) + 3) = (-1 : ℝ) + (-(1 / 2 : ℝ)) + (-((j : ℝ) + 3 / 2)) by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_neg_one,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, mul_inv]
  have hp6 : (84 : ℝ) ^ (-((j : ℝ) + 4)) = (84 ^ 2 * Real.sqrt 84)⁻¹ * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := by
    rw [show -((j : ℝ) + 4) = (-2 : ℝ) + (-(1 / 2 : ℝ)) + (-((j : ℝ) + 3 / 2)) by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, mul_inv]
    ring
  have h370_le : 370 / Real.sqrt (N : ℝ) ≤ 1 / 1000000 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hNr_pos) (by norm_num)]
    linarith
  have h84_pos : 0 < (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := Real.rpow_pos_of_pos (by norm_num) _
  have hgam_B : (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1) ≤ 2 * B := by
    calc
      (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1)
          ≤ (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * (2 * Real.Gamma ((j : ℝ) + 3 / 2)) :=
        mul_le_mul_of_nonneg_left (gamma_nat_le_two_mul_half j) h84_pos.le
      _ = 2 * B := by dsimp only [B]; ring
  have ht1 : (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) *
      ((84 : ℝ) ^ (-((j : ℝ) + 1 / 2)) * Real.Gamma ((j : ℝ) + 1 / 2)) ≤ 1 * B := by
    have heq1 : (370 / Real.sqrt (N : ℝ) * ((j : ℝ) + 1 / 2)) *
        ((84 : ℝ) ^ (-((j : ℝ) + 1 / 2)) * Real.Gamma ((j : ℝ) + 1 / 2)) =
        (370 / Real.sqrt (N : ℝ) * 84) * B := by
      rw [hp1]; dsimp only [B]; rw [← hg1]; ring
    rw [heq1]
    exact mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
  have ht2 : (370 / Real.sqrt (N : ℝ) * 85) *
      ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) ≤ 1 * B :=
    mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
  have ht3 : ((3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2)) *
      ((84 : ℝ) ^ (-((j : ℝ) + 1)) * Real.Gamma ((j : ℝ) + 1)) ≤ 200000 * B := by
    rw [hp3]
    have hc : (3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * Real.sqrt 84 * 2 ≤ 200000 := by
      calc
        (3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * Real.sqrt 84 * 2
            ≤ (3872 / 24 : ℝ) * (60 + 1 / 2) * 10 * 2 := by gcongr
        _ ≤ 200000 := by norm_num
    calc
      (3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * (Real.sqrt 84 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1))
          = ((3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * Real.sqrt 84) *
              ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1)) := by ring
      _ ≤ ((3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * Real.sqrt 84) * (2 * B) :=
        mul_le_mul_of_nonneg_left hgam_B (by positivity)
      _ = ((3872 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * Real.sqrt 84 * 2) * B := by ring
      _ ≤ 200000 * B := mul_le_mul_of_nonneg_right hc hB_pos.le
  have hinv_sq : (Real.sqrt 84)⁻¹ ≤ 1 / 9 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have ht4 : ((3872 / 24 : ℝ) * 85) *
      ((84 : ℝ) ^ (-((j : ℝ) + 2)) * Real.Gamma ((j : ℝ) + 2)) ≤ 190000 * B := by
    rw [hp4, hg2]
    have hc : (3872 / 24 : ℝ) * 85 * (Real.sqrt 84)⁻¹ * ((j : ℝ) + 1) * 2 ≤ 190000 := by
      calc
        (3872 / 24 : ℝ) * 85 * (Real.sqrt 84)⁻¹ * ((j : ℝ) + 1) * 2
            ≤ (3872 / 24 : ℝ) * 85 * (1 / 9) * (60 + 1) * 2 := by gcongr
        _ ≤ 190000 := by norm_num
    calc
      (3872 / 24 : ℝ) * 85 * ((Real.sqrt 84)⁻¹ * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) *
          (((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1)))
          = ((3872 / 24 : ℝ) * 85 * (Real.sqrt 84)⁻¹ * ((j : ℝ) + 1)) *
              ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1)) := by ring
      _ ≤ ((3872 / 24 : ℝ) * 85 * (Real.sqrt 84)⁻¹ * ((j : ℝ) + 1)) * (2 * B) :=
        mul_le_mul_of_nonneg_left hgam_B (by positivity)
      _ = ((3872 / 24 : ℝ) * 85 * (Real.sqrt 84)⁻¹ * ((j : ℝ) + 1) * 2) * B := by ring
      _ ≤ 190000 * B := mul_le_mul_of_nonneg_right hc hB_pos.le
  have ht5 : ((2 / 24 : ℝ) * ((j : ℝ) + 1 / 2)) *
      ((84 : ℝ) ^ (-((j : ℝ) + 3)) * Real.Gamma ((j : ℝ) + 3)) ≤ 5000 * B := by
    rw [hp5, hg3]
    have hinv84 : (84 * Real.sqrt 84)⁻¹ ≤ 1 / (84 * 9) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hc : (2 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * (84 * Real.sqrt 84)⁻¹ *
        ((j : ℝ) + 2) * ((j : ℝ) + 1) * 2 ≤ 5000 := by
      calc
        (2 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * (84 * Real.sqrt 84)⁻¹ *
            ((j : ℝ) + 2) * ((j : ℝ) + 1) * 2
            ≤ (2 / 24 : ℝ) * (60 + 1 / 2) * (1 / (84 * 9)) * (60 + 2) * (60 + 1) * 2 := by
          gcongr
        _ ≤ 5000 := by norm_num
    calc
      (2 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * ((84 * Real.sqrt 84)⁻¹ * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) *
          (((j : ℝ) + 2) * (((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1))))
          = ((2 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * (84 * Real.sqrt 84)⁻¹ *
              ((j : ℝ) + 2) * ((j : ℝ) + 1)) *
              ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1)) := by ring
      _ ≤ ((2 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * (84 * Real.sqrt 84)⁻¹ *
              ((j : ℝ) + 2) * ((j : ℝ) + 1)) * (2 * B) :=
        mul_le_mul_of_nonneg_left hgam_B (by positivity)
      _ = ((2 / 24 : ℝ) * ((j : ℝ) + 1 / 2) * (84 * Real.sqrt 84)⁻¹ *
              ((j : ℝ) + 2) * ((j : ℝ) + 1) * 2) * B := by ring
      _ ≤ 5000 * B := mul_le_mul_of_nonneg_right hc hB_pos.le
  have ht6 : ((2 / 24 : ℝ) * 85) *
      ((84 : ℝ) ^ (-((j : ℝ) + 4)) * Real.Gamma ((j : ℝ) + 4)) ≤ 4999 * B := by
    rw [hp6, hg4]
    have hinv842 : (84 ^ 2 * Real.sqrt 84)⁻¹ ≤ 1 / (84 ^ 2 * 9) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hc : (2 / 24 : ℝ) * 85 * (84 ^ 2 * Real.sqrt 84)⁻¹ *
        ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * 2 ≤ 4999 := by
      calc
        (2 / 24 : ℝ) * 85 * (84 ^ 2 * Real.sqrt 84)⁻¹ *
            ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * 2
            ≤ (2 / 24 : ℝ) * 85 * (1 / (84 ^ 2 * 9)) * (60 + 3) * (60 + 2) * (60 + 1) * 2 := by
          gcongr
        _ ≤ 4999 := by norm_num
    calc
      (2 / 24 : ℝ) * 85 * ((84 ^ 2 * Real.sqrt 84)⁻¹ * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) *
          (((j : ℝ) + 3) * (((j : ℝ) + 2) * (((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1)))))
          = ((2 / 24 : ℝ) * 85 * (84 ^ 2 * Real.sqrt 84)⁻¹ *
              ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) *
              ((84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 1)) := by ring
      _ ≤ ((2 / 24 : ℝ) * 85 * (84 ^ 2 * Real.sqrt 84)⁻¹ *
              ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1)) * (2 * B) :=
        mul_le_mul_of_nonneg_left hgam_B (by positivity)
      _ = ((2 / 24 : ℝ) * 85 * (84 ^ 2 * Real.sqrt 84)⁻¹ *
              ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((j : ℝ) + 1) * 2) * B := by ring
      _ ≤ 4999 * B := mul_le_mul_of_nonneg_right hc hB_pos.le
  linarith

lemma modelF_abel_error_bound (hpsi : SchoenfeldPsiHyp) {N j : ℕ}
    (hN1 : 4000000000000000000 ≤ N) (hN2 : N ≤ 8000000000000000000)
    (hj : j ≤ 60) {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) -
        mainModel N j θ‖ ≤
      400002 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1r : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN2r : (N : ℝ) ≤ (8000000000000000000 : ℝ) := by exact_mod_cast hN2
  have hsqN : (2000000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNr_pos.le]
    linarith
  have hr85 : ‖rateC θ‖ ≤ 85 := norm_rateC_le_85 hθ
  have hf'_bound : ∀ t : ℝ, 0 < t →
      ‖modelF' N j θ t‖ ≤
        ((N : ℝ) ^ (j + 1))⁻¹ *
          (((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2) + (85 / (N : ℝ)) * t ^ ((j : ℝ) + 1 / 2)) *
          Real.exp (-84 * (t / (N : ℝ))) := by
    intro t ht
    unfold modelF'
    have hNinv := norm_inv_nat_pow_c N (j + 1)
    have h1 : ‖(((N : ℝ) ^ (j + 1))⁻¹ : ℂ) *
        ((((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
        Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))‖ =
        ((N : ℝ) ^ (j + 1))⁻¹ * (((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2)) *
          Real.exp (-84 * (t / (N : ℝ))) := by
      rw [norm_mul, norm_mul, hNinv, norm_exp_neg_rateC, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _))]
    have h2 : ‖(((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * ((t ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
        (rateC θ / (N : ℂ)) * Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))‖ ≤
        ((N : ℝ) ^ (j + 1))⁻¹ * ((85 / (N : ℝ)) * t ^ ((j : ℝ) + 1 / 2)) *
          Real.exp (-84 * (t / (N : ℝ))) := by
      rw [norm_mul, norm_mul, norm_mul, hNinv, norm_exp_neg_rateC, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), norm_div, Complex.norm_natCast]
      have hdiv : ‖rateC θ‖ / (N : ℝ) ≤ 85 / (N : ℝ) :=
        div_le_div_of_nonneg_right hr85 hNr_pos.le
      have hnn1 : 0 ≤ ((N : ℝ) ^ (j + 1))⁻¹ * t ^ ((j : ℝ) + 1 / 2) := by positivity
      have hnn2 : 0 ≤ Real.exp (-84 * (t / (N : ℝ))) := (Real.exp_pos _).le
      have hstep := mul_le_mul_of_nonneg_left hdiv hnn1
      have hstep2 := mul_le_mul_of_nonneg_right hstep hnn2
      linarith
    have htri := norm_sub_le
      ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * ((((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
        Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ)))
      ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * ((t ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
        (rateC θ / (N : ℂ)) * Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ)))
    linarith
  -- Dominating function on (0, ∞) via x = t / N
  let G : ℝ → ℝ := modelG N j
  obtain ⟨hG_int, hG_val⟩ := modelG_integrableOn_and_val hN1 hj
  -- Pointwise domination of |psiDef t - t| * ‖modelF' N j θ t‖ by (1/N) * G(t/N)
  have hpt_err : ∀ t : ℝ, 0 < t →
      ‖((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t‖ ≤ (N : ℝ)⁻¹ * G (t / (N : ℝ)) := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpb := psiDef_sub_bound_global hpsi hN1r hN2r ht.le
    have hfb := hf'_bound t ht
    set x := t / (N : ℝ)
    have hx_pos : 0 < x := div_pos ht hNr_pos
    have ht_eq : t = (N : ℝ) * x := by dsimp only [x]; field_simp [hNr_pos.ne']
    have hsq_t : Real.sqrt t = Real.sqrt (N : ℝ) * Real.sqrt x := by
      rw [ht_eq, Real.sqrt_mul hNr_pos.le]
    have hfb_x :
        ((N : ℝ) ^ (j + 1))⁻¹ *
          (((j : ℝ) + 1 / 2) * t ^ ((j : ℝ) - 1 / 2) + (85 / (N : ℝ)) * t ^ ((j : ℝ) + 1 / 2)) *
          Real.exp (-84 * x) =
        ((N : ℝ)⁻¹ / Real.sqrt (N : ℝ)) *
          (((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) - 1 / 2) + 85 * x ^ ((j : ℝ) + 1 / 2)) *
          Real.exp (-84 * x) := by
      have h1 : t ^ ((j : ℝ) - 1 / 2) = (N : ℝ) ^ ((j : ℝ) - 1 / 2) * x ^ ((j : ℝ) - 1 / 2) := by
        rw [ht_eq, Real.mul_rpow hNr_pos.le hx_pos.le]
      have h2 : t ^ ((j : ℝ) + 1 / 2) = (N : ℝ) ^ ((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) + 1 / 2) := by
        rw [ht_eq, Real.mul_rpow hNr_pos.le hx_pos.le]
      have hN1_eq : ((N : ℝ) ^ (j + 1))⁻¹ * (N : ℝ) ^ ((j : ℝ) - 1 / 2) =
          (N : ℝ)⁻¹ / Real.sqrt (N : ℝ) := by
        rw [show (j : ℝ) - 1 / 2 = ((j + 1 : ℕ) : ℝ) + ((-1 : ℝ) + (-(1 / 2 : ℝ))) by push_cast; ring,
          Real.rpow_add hNr_pos, Real.rpow_natCast, Real.rpow_add hNr_pos,
          Real.rpow_neg_one, Real.rpow_neg hNr_pos.le, ← Real.sqrt_eq_rpow,
          ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, div_eq_mul_inv]
      have hN2_eq : ((N : ℝ) ^ (j + 1))⁻¹ * ((85 / (N : ℝ)) * (N : ℝ) ^ ((j : ℝ) + 1 / 2)) =
          ((N : ℝ)⁻¹ / Real.sqrt (N : ℝ)) * 85 := by
        rw [show (j : ℝ) + 1 / 2 = ((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
          Real.rpow_add hNr_pos, Real.rpow_natCast, Real.rpow_neg hNr_pos.le, ← Real.sqrt_eq_rpow]
        field_simp [hNr_pos.ne']
      rw [h1, h2]
      calc
        ((N : ℝ) ^ (j + 1))⁻¹ *
            (((j : ℝ) + 1 / 2) * ((N : ℝ) ^ ((j : ℝ) - 1 / 2) * x ^ ((j : ℝ) - 1 / 2)) +
              85 / (N : ℝ) * ((N : ℝ) ^ ((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) + 1 / 2))) *
            Real.exp (-84 * x)
            = (((N : ℝ) ^ (j + 1))⁻¹ * (N : ℝ) ^ ((j : ℝ) - 1 / 2) * ((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) - 1 / 2) +
              ((N : ℝ) ^ (j + 1))⁻¹ * ((85 / (N : ℝ)) * (N : ℝ) ^ ((j : ℝ) + 1 / 2)) * x ^ ((j : ℝ) + 1 / 2)) *
              Real.exp (-84 * x) := by ring
        _ = _ := by rw [hN1_eq, hN2_eq]; ring
    have hmul : |psiDef t - t| * ‖modelF' N j θ t‖ ≤
        (370 + Real.sqrt (N : ℝ) * Real.sqrt x * (3872 + 2 * x ^ 2) / 24) *
          (((N : ℝ)⁻¹ / Real.sqrt (N : ℝ)) *
            (((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) - 1 / 2) + 85 * x ^ ((j : ℝ) + 1 / 2)) *
            Real.exp (-84 * x)) := by
      rw [← hfb_x, ← hsq_t]
      exact mul_le_mul hpb hfb (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
    have hx_a : Real.sqrt x * x ^ ((j : ℝ) - 1 / 2) = x ^ (j : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      congr 1; ring
    have hx_b : Real.sqrt x * x ^ ((j : ℝ) + 1 / 2) = x ^ ((j : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      congr 1; ring
    have hx_c : x ^ 2 * x ^ (j : ℝ) = x ^ ((j : ℝ) + 2) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    have hx_d : x ^ 2 * x ^ ((j : ℝ) + 1) = x ^ ((j : ℝ) + 3) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    dsimp only [G, modelG]
    calc
      (370 + Real.sqrt (N : ℝ) * Real.sqrt x * (3872 + 2 * x ^ 2) / 24) *
          ((N : ℝ)⁻¹ / Real.sqrt (N : ℝ) *
            (((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) - 1 / 2) + 85 * x ^ ((j : ℝ) + 1 / 2)) *
            Real.exp (-84 * x))
          = (N : ℝ)⁻¹ * (370 / Real.sqrt (N : ℝ) *
              (((j : ℝ) + 1 / 2) * x ^ ((j : ℝ) - 1 / 2) + 85 * x ^ ((j : ℝ) + 1 / 2)) +
            (3872 / 24) * (((j : ℝ) + 1 / 2) * (Real.sqrt x * x ^ ((j : ℝ) - 1 / 2)) +
              85 * (Real.sqrt x * x ^ ((j : ℝ) + 1 / 2))) +
            (2 / 24) * (((j : ℝ) + 1 / 2) * (x ^ 2 * (Real.sqrt x * x ^ ((j : ℝ) - 1 / 2))) +
              85 * (x ^ 2 * (Real.sqrt x * x ^ ((j : ℝ) + 1 / 2))))) *
            Real.exp (-84 * x) := by
        field_simp [hsqN_ne, hNr_pos.ne']
        ring
      _ = _ := by rw [hx_a, hx_b, hx_c, hx_d]; ring
  -- Verify all hypotheses of abel_sum_vonMangoldt_Ioi_complex
  have hG_scaled_int : IntegrableOn (fun t : ℝ => (N : ℝ)⁻¹ * G (t / (N : ℝ)))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    have h2 := integrableOn_Ioi_comp_mul_left (inv_pos.mpr hNr_pos) hG_int
    have h3 : IntegrableOn (fun t : ℝ => (N : ℝ)⁻¹ * G ((N : ℝ)⁻¹ * t))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume := h2.const_mul (N : ℝ)⁻¹
    refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [inv_mul_eq_div]
  have hG_scaled_eq : (∫ t : ℝ in Set.Ioi (0 : ℝ), (N : ℝ)⁻¹ * G (t / (N : ℝ))) =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), G x := by
    have hc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => (N : ℝ)⁻¹ * G (t / (N : ℝ))) (0 : ℝ) hNr_pos
    simp only [mul_zero] at hc
    rw [MeasureTheory.integral_const_mul] at hc
    have hrew : (∫ x : ℝ in Set.Ioi (0 : ℝ), G ((N : ℝ) * x / (N : ℝ))) =
        ∫ x : ℝ in Set.Ioi (0 : ℝ), G x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [mul_div_cancel_left₀ x hNr_pos.ne']
    rw [hrew, smul_eq_mul] at hc
    exact (mul_left_cancel₀ (inv_pos.mpr hNr_pos).ne' hc).symm
  have hie : IntegrableOn (fun t : ℝ => ((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t)
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => ((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t)
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
      have hm1 : Measurable (fun t : ℝ => ((psiDef t - t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (psiDef_measurable.sub measurable_id)
      have hm2 : Measurable (modelF' N j θ) := by
        unfold modelF'
        have h1 : Measurable (fun t : ℝ => t ^ ((j : ℝ) - 1 / 2)) :=
          measurable_id.pow_const _
        have h2 : Measurable (fun t : ℝ => t ^ ((j : ℝ) + 1 / 2)) :=
          measurable_id.pow_const _
        have h3 : Measurable (fun t : ℝ => Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))) := by
          fun_prop
        exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul h1))).mul h3).sub
          (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp h2)).mul
            measurable_const).mul h3)
      exact (hm1.mul hm2).aestronglyMeasurable
    refine (hG_scaled_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpt_err t (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))
  have hc' : ContinuousOn (modelF' N j θ) (Set.Ici (1 : ℝ)) := by
    unfold modelF'
    have h1 : ContinuousOn (fun t : ℝ => t ^ ((j : ℝ) - 1 / 2)) (Set.Ici (1 : ℝ)) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
    have h2 : ContinuousOn (fun t : ℝ => t ^ ((j : ℝ) + 1 / 2)) (Set.Ici (1 : ℝ)) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
    have h3 : ContinuousOn (fun t : ℝ => Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ)))
        (Set.Ici (1 : ℝ)) := by
      have : Continuous (fun t : ℝ => Complex.exp (-rateC θ * ((t / (N : ℝ) : ℝ) : ℂ))) := by
        fun_prop
      exact this.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul h1))).mul h3).sub
      (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2)).mul
        continuousOn_const).mul h3)
  have hsum : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) := by
    let C : ℝ := 2 * ((j + 3).factorial : ℝ) / (84 : ℝ) ^ (j + 3) * (N : ℝ) ^ 2
    have hdom : Summable (fun n : ℕ => C / (n : ℝ) ^ 2) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
    refine Summable.of_norm_bounded (g := fun n : ℕ => C / (n : ℝ) ^ 2) hdom fun n => ?_
    by_cases hn : n = 0
    · subst hn
      simp [ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      unfold modelF
      rw [norm_mul, norm_mul, norm_exp_neg_rateC, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      have hNinv := norm_inv_nat_pow_c N (j + 1)
      rw [hNinv]
      have hvm := vonMangoldt_div_sqrt_le_two n
      have hsplit : ((N : ℝ) ^ (j + 1))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 1 / 2) =
          (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) := by
        rw [show (j : ℝ) + 1 / 2 = ((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
          Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_neg hn_pos.le,
          ← Real.sqrt_eq_rpow, div_pow]
        ring
      have hpow := pow_mul_exp_neg_84_le (j + 3) (x := (n : ℝ) / (N : ℝ)) (by positivity)
      have hexp : ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) =
          (((n : ℝ) / (N : ℝ)) ^ (j + 3) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) *
            ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
        rw [div_pow, div_pow]; field_simp [hn_pos.ne', hNr_pos.ne']; ring
      calc
        ArithmeticFunction.vonMangoldt n *
            (((N : ℝ) ^ (j + 1))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))))
            = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
                (((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) := by
          rw [hsplit, div_eq_mul_inv]; ring
        _ ≤ 2 * (((j + 3).factorial : ℝ) / (84 : ℝ) ^ (j + 3) * ((N : ℝ) ^ 2 / (n : ℝ) ^ 2)) := by
          rw [hexp]
          have h1 : (((n : ℝ) / (N : ℝ)) ^ (j + 3) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) *
              ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
              (((j + 3).factorial : ℝ) / (84 : ℝ) ^ (j + 3)) * ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          exact mul_le_mul hvm h1 (by positivity) (by norm_num)
        _ = C / (n : ℝ) ^ 2 := by dsimp only [C]; ring
  have htend : Tendsto (fun K : ℕ => ((psiDef (K : ℝ) - (K : ℝ) : ℝ) : ℂ) * modelF N j θ (K : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom_t : Tendsto (fun K : ℕ =>
        (370 + 3872 / 24 + 2 / 24) * (((j + 5).factorial : ℝ) / (84 : ℝ) ^ (j + 5)) *
          ((N : ℝ) ^ 4 / (K : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => ((K : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul ((370 + 3872 / 24 + 2 / 24) *
        (((j + 5).factorial : ℝ) / (84 : ℝ) ^ (j + 5)) * (N : ℝ) ^ 4)
      rw [mul_zero] at h2
      refine h2.congr fun K => by ring
    refine squeeze_zero_norm' ?_ hdom_t
    filter_upwards [eventually_ge_atTop (max 1 N)] with K hK
    have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
    have hKN : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hx1 : (1 : ℝ) ≤ (K : ℝ) / (N : ℝ) := (one_le_div hNr_pos).mpr hKN
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpb := psiDef_sub_bound_global hpsi hN1r hN2r hK_pos.le
    set x := (K : ℝ) / (N : ℝ)
    have hpb2 : |psiDef (K : ℝ) - (K : ℝ)| ≤ (370 + 3872 / 24 + 2 / 24) * (K : ℝ) * x ^ 2 := by
      have hK1' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hsqK : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        rw [Real.sqrt_le_left hK_pos.le, sq]
        calc
          (K : ℝ) = (K : ℝ) * 1 := by ring
          _ ≤ (K : ℝ) * (K : ℝ) := by gcongr
      have h1le : (1 : ℝ) ≤ x ^ 2 := by
        rw [sq]
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ x * x := by gcongr
      have h370 : (370 : ℝ) ≤ 370 * (K : ℝ) * x ^ 2 := by
        calc
          (370 : ℝ) = 370 * 1 * 1 := by ring
          _ ≤ 370 * (K : ℝ) * x ^ 2 := by gcongr
      have hmid : Real.sqrt (K : ℝ) * (3872 + 2 * x ^ 2) / 24 ≤
          (3872 / 24 + 2 / 24) * (K : ℝ) * x ^ 2 := by
        have : Real.sqrt (K : ℝ) * (3872 + 2 * x ^ 2) ≤ (K : ℝ) * ((3872 + 2) * x ^ 2) := by
          have : 3872 + 2 * x ^ 2 ≤ (3872 + 2) * x ^ 2 := by linarith
          exact mul_le_mul hsqK this (by positivity) hK_pos.le
        linarith
      linarith
    have hmf : ‖modelF N j θ (K : ℝ)‖ ≤ x ^ (j + 1) * Real.exp (-84 * x) := by
      unfold modelF
      rw [norm_mul, norm_mul, norm_exp_neg_rateC, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hK_pos.le _)]
      have hNinv := norm_inv_nat_pow_c N (j + 1)
      rw [hNinv]
      have hKpow : (K : ℝ) ^ ((j : ℝ) + 1 / 2) ≤ (K : ℝ) ^ (j + 1) := by
        rw [← Real.rpow_natCast (K : ℝ) (j + 1)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by push_cast; linarith)
      have hdiv : ((N : ℝ) ^ (j + 1))⁻¹ * (K : ℝ) ^ (j + 1) = x ^ (j + 1) := by
        dsimp only [x]; rw [div_pow]; ring
      calc
        ((N : ℝ) ^ (j + 1))⁻¹ * (K : ℝ) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * x)
            ≤ ((N : ℝ) ^ (j + 1))⁻¹ * (K : ℝ) ^ (j + 1) * Real.exp (-84 * x) := by gcongr
        _ = x ^ (j + 1) * Real.exp (-84 * x) := by rw [hdiv]
    have hpow5 := pow_mul_exp_neg_84_le (j + 5) (x := x) (by positivity)
    have hprod_eq : (K : ℝ) * x ^ 2 * (x ^ (j + 1) * Real.exp (-84 * x)) =
        (x ^ (j + 5) * Real.exp (-84 * x)) * ((N : ℝ) ^ 2 / (K : ℝ)) := by
      dsimp only [x]
      rw [div_pow, div_pow, div_pow]
      field_simp [hK_pos.ne', hNr_pos.ne']
      ring
    have hN24 : (N : ℝ) ^ 2 / (K : ℝ) ≤ (N : ℝ) ^ 4 / (K : ℝ) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      have : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
        calc
          (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 ^ 2 := by ring
          _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by gcongr
          _ = (N : ℝ) ^ 4 := by ring
      exact div_le_div_of_nonneg_right this hK_pos.le
    calc
      |psiDef (K : ℝ) - (K : ℝ)| * ‖modelF N j θ (K : ℝ)‖
          ≤ ((370 + 3872 / 24 + 2 / 24) * (K : ℝ) * x ^ 2) * (x ^ (j + 1) * Real.exp (-84 * x)) :=
        mul_le_mul hpb2 hmf (norm_nonneg _) (by positivity)
      _ = (370 + 3872 / 24 + 2 / 24) * ((x ^ (j + 5) * Real.exp (-84 * x)) * ((N : ℝ) ^ 2 / (K : ℝ))) := by
        rw [← hprod_eq]; ring
      _ ≤ (370 + 3872 / 24 + 2 / 24) * ((((j + 5).factorial : ℝ) / (84 : ℝ) ^ (j + 5)) * ((N : ℝ) ^ 4 / (K : ℝ))) := by
        have h1 : (x ^ (j + 5) * Real.exp (-84 * x)) * ((N : ℝ) ^ 2 / (K : ℝ)) ≤
            (((j + 5).factorial : ℝ) / (84 : ℝ) ^ (j + 5)) * ((N : ℝ) ^ 4 / (K : ℝ)) :=
          mul_le_mul hpow5 hN24 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring
  have habel := abel_sum_vonMangoldt_Ioi_complex
    (fun t ht => modelF_hasDerivAt hN_pos θ (lt_of_lt_of_le zero_lt_one ht))
    hc' hsum (modelF_integrableOn hN_pos θ) hie htend
  rw [modelF_integral_eq hN_pos θ] at habel
  rw [habel]
  -- Bound the three RHS pieces: f(1), ∫_0^1 f, and ∫_1^∞ (psi-t) f'
  have hf_on_01 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖modelF N j θ t‖ ≤ ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ) := by
    intro t ht0 ht1
    unfold modelF
    rw [norm_mul, norm_mul, norm_exp_neg_rateC, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
    have hNinv := norm_inv_nat_pow_c N (j + 1)
    rw [hNinv]
    have ht_le : t ^ ((j : ℝ) + 1 / 2) ≤ 1 := by
      by_cases h0 : t = 0
      · subst h0
        rw [Real.zero_rpow (by positivity)]
        norm_num
      · exact Real.rpow_le_one ht0 ht1 (by positivity)
    have hexp_le : Real.exp (-84 * (t / (N : ℝ))) ≤ 1 := by
      have : 0 ≤ t / (N : ℝ) := div_nonneg ht0 hNr_pos.le
      exact Real.exp_le_one_iff.mpr (by linarith)
    have h1 : ((N : ℝ) ^ (j + 1))⁻¹ * t ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * (t / (N : ℝ))) ≤
        ((N : ℝ) ^ (j + 1))⁻¹ := by
      have hmul : t ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * (t / (N : ℝ))) ≤ 1 := by
        calc
          t ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * (t / (N : ℝ))) ≤ 1 * 1 :=
            mul_le_mul ht_le hexp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      calc
        ((N : ℝ) ^ (j + 1))⁻¹ * t ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * (t / (N : ℝ)))
            = ((N : ℝ) ^ (j + 1))⁻¹ * (t ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * (t / (N : ℝ)))) := by
          ring
        _ ≤ ((N : ℝ) ^ (j + 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ((N : ℝ) ^ (j + 1))⁻¹ := mul_one _
    have h2 : ((N : ℝ) ^ (j + 1))⁻¹ ≤ ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ) := by
      have hfac1 : (1 : ℝ) ≤ ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
      have h84N : (84 : ℝ) ^ (j + 1) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (j + 1) := by
        have hsqle : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 84 := by
          have : (84 : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
            calc
              (84 : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
              _ = (N : ℝ) := Real.mul_self_sqrt hNr_pos.le
          exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
        have h84le : (84 : ℝ) ≤ (N : ℝ) := by linarith
        calc
          (84 : ℝ) ^ (j + 1) * Real.sqrt (N : ℝ)
              ≤ (84 : ℝ) ^ (j + 1) * ((N : ℝ) / 84) := by gcongr
          _ = (84 : ℝ) ^ j * (N : ℝ) := by rw [pow_succ]; ring
          _ ≤ (N : ℝ) ^ j * (N : ℝ) := by gcongr
          _ = (N : ℝ) ^ (j + 1) := by rw [pow_succ]
      rw [div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul hfac1 h84N (by positivity) (by positivity)
    exact h1.trans h2
  have hf1 : ‖modelF N j θ 1‖ ≤ ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ) :=
    hf_on_01 1 zero_le_one le_rfl
  have hf01 : ‖∫ t : ℝ in (0 : ℝ)..1, modelF N j θ t‖ ≤
      ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ))
      (a := (0 : ℝ)) (b := 1) (f := modelF N j θ) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hf_on_01 t ht.1.le ht.2
    simpa using hle
  have herr_int : ‖∫ t : ℝ in Set.Ioi (1 : ℝ), ((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t‖ ≤
      400001 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
    calc
      ‖∫ t : ℝ in Set.Ioi (1 : ℝ), ((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t‖
          ≤ ∫ t : ℝ in Set.Ioi (1 : ℝ), ‖((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Set.Ioi (1 : ℝ), (N : ℝ)⁻¹ * G (t / (N : ℝ)) := by
        refine setIntegral_mono_on hie.norm (hG_scaled_int.mono_set (Set.Ioi_subset_Ioi zero_le_one))
          measurableSet_Ioi fun t ht => hpt_err t (lt_trans zero_lt_one (Set.mem_Ioi.mp ht))
      _ ≤ ∫ t : ℝ in Set.Ioi (0 : ℝ), (N : ℝ)⁻¹ * G (t / (N : ℝ)) := by
        refine setIntegral_mono_set hG_scaled_int ?_ (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hx_pos : 0 < t / (N : ℝ) := div_pos (Set.mem_Ioi.mp ht) hNr_pos
        dsimp only [G, modelG]
        positivity
      _ = ∫ x : ℝ in Set.Ioi (0 : ℝ), G x := hG_scaled_eq
      _ ≤ 400001 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := hG_val
  have hsmall : 2 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ)) ≤
      1 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
    have hf84 := factorial_div_84_le_gamma hj
    have hdiv : 2 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ)) ≤
        2 * (1220 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) / 2000000000 := by
      have h1 : ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ) ≤
          (1220 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) / 2000000000 := by
        calc
          ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) / Real.sqrt (N : ℝ)
              ≤ (1220 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) /
                Real.sqrt (N : ℝ) := div_le_div_of_nonneg_right hf84 (Real.sqrt_nonneg _)
          _ ≤ (1220 * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)) / 2000000000 :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num)
              (Real.rpow_pos_of_pos (by norm_num) _).le) (Real.Gamma_pos_of_pos (by positivity)).le)
              (by norm_num) hsqN
      linarith
    have hBp : 0 ≤ (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) :=
      mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (Real.Gamma_pos_of_pos (by positivity)).le
    linarith
  have htri1 := norm_sub_le (modelF N j θ 1 - ∫ t : ℝ in (0 : ℝ)..1, modelF N j θ t)
    (∫ t : ℝ in Set.Ioi (1 : ℝ), ((psiDef t - t : ℝ) : ℂ) * modelF' N j θ t)
  have htri2 := norm_sub_le (modelF N j θ 1) (∫ t : ℝ in (0 : ℝ)..1, modelF N j θ t)
  linarith

/-! ### Principal sum approximation and `avgDef` lower bound -/

lemma fullPrimeSum_sub_model_bound {N j : ℕ} (hN : 0 < N) (_hj : j ≤ 60)
    {η θ : ℝ} (hη1 : η ≤ 1 / 16) :
    ‖fullPrimeSum N j η θ -
        ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)‖ ≤
      4 * ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs1 : Summable (fun n : ℕ => (aReal N j η n : ℂ) *
      Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    refine Summable.of_norm ?_
    have hnorm : (fun n : ℕ => ‖(aReal N j η n : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖) = aReal N j η := by
      ext n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm]
    exact summable_aReal hN hη1
  have hs_diff : Summable (fun n : ℕ =>
      (aReal N j η n : ℂ) * Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
        (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) := by
    let C : ℝ := 2 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1))
    have hdom : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) := by
      simpa [one_div] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
    refine Summable.of_norm_bounded hdom fun n => ?_
    by_cases hn : n = 0
    · subst hn
      simp [aReal, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hterm_eq :
          (aReal N j η n : ℂ) * Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
            (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ) =
          -((((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (n : ℝ) ^ (η - 5 / 2) *
              ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
        unfold aReal modelF
        simp only [hn, ite_false]
        have hexp_eq : Complex.exp (-rateC θ * (((n : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
            (Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
              Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          unfold rateC
          push_cast
          ring
        have hpow_eq : ((N : ℝ) ^ (j + 1))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 1 / 2) =
            (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) := by
          rw [show (j : ℝ) + 1 / 2 = ((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
            Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_neg hn_pos.le,
            ← Real.sqrt_eq_rpow, div_pow]
          ring
        rw [hexp_eq]
        have hpow_c : ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) =
            (((Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow_eq]
        calc
          (((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - (n : ℝ) ^ (η - 5 / 2)) *
              ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
                ((Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
                  Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)))
              = (((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - (n : ℝ) ^ (η - 5 / 2)) *
                  ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
                (ArithmeticFunction.vonMangoldt n : ℂ) *
                  ((((Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) : ℝ) : ℂ) *
                    ((Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
                      Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))) := by
            rw [hpow_c]
          _ = _ := by
            push_cast
            rw [div_eq_mul_inv]
            ring
      rw [hterm_eq, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by
          have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
          positivity)]
      have hvm := vonMangoldt_div_sqrt_le_two n
      have hnp : (n : ℝ) ^ (η - 5 / 2) ≤ 1 / (n : ℝ) ^ 2 := by
        have h1 : (n : ℝ) ^ (η - 5 / 2) ≤ (n : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have h2 : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
            one_div]
          ring
        linarith
      have hpow := pow_mul_exp_neg_84_le (j + 1) (x := (n : ℝ) / (N : ℝ)) (by positivity)
      calc
        ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (n : ℝ) ^ (η - 5 / 2) *
            ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))
            = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (n : ℝ) ^ (η - 5 / 2)) *
              (((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) := by ring
        _ ≤ (2 * (1 / (n : ℝ) ^ 2)) * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) := by
          have h1 : ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (n : ℝ) ^ (η - 5 / 2) ≤
              2 * (1 / (n : ℝ) ^ 2) :=
            mul_le_mul hvm hnp (Real.rpow_nonneg hn_pos.le _) (by norm_num)
          exact mul_le_mul h1 hpow (by positivity) (by positivity)
        _ = C * (1 / (n : ℝ) ^ 2) := by dsimp only [C]; ring
  have hs2 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) := by
    have h := hs1.sub hs_diff
    refine h.congr fun n => ?_
    ring
  unfold fullPrimeSum
  rw [← hs1.tsum_sub hs2]
  let C : ℝ := 2 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1))
  have hdom : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) := by
    simpa [one_div] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
  have hle : ‖∑' n : ℕ, ((aReal N j η n : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
      (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ))‖ ≤
      ∑' n : ℕ, C * (1 / (n : ℝ) ^ 2) := by
    refine (norm_tsum_le_tsum_norm hs_diff.norm).trans ?_
    refine hs_diff.norm.tsum_le_tsum (fun n => ?_) hdom
    by_cases hn : n = 0
    · subst hn
      simp [aReal, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hterm_eq :
          (aReal N j η n : ℂ) * Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
            (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ) =
          -((((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (n : ℝ) ^ (η - 5 / 2) *
              ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
        unfold aReal modelF
        simp only [hn, ite_false]
        have hexp_eq : Complex.exp (-rateC θ * (((n : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
            (Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
              Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; unfold rateC; push_cast; ring
        have hpow_eq : ((N : ℝ) ^ (j + 1))⁻¹ * (n : ℝ) ^ ((j : ℝ) + 1 / 2) =
            (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) := by
          rw [show (j : ℝ) + 1 / 2 = ((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
            Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_neg hn_pos.le,
            ← Real.sqrt_eq_rpow, div_pow]
          ring
        rw [hexp_eq]
        have hpow_c : ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ)) =
            (((Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow_eq]
        calc
          (((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - (n : ℝ) ^ (η - 5 / 2)) *
              ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              ((((N : ℝ) ^ (j + 1))⁻¹ : ℂ) * (((n : ℝ) ^ ((j : ℝ) + 1 / 2) : ℝ) : ℂ) *
                ((Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
                  Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)))
              = (((ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * (1 - (n : ℝ) ^ (η - 5 / 2)) *
                  ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℝ) : ℂ) *
                  Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
                (ArithmeticFunction.vonMangoldt n : ℂ) *
                  ((((Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) / (N : ℝ)) ^ (j + 1) : ℝ) : ℂ) *
                    ((Real.exp (-84 * ((n : ℝ) / (N : ℝ))) : ℂ) *
                      Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I))) := by
            rw [hpow_c]
          _ = _ := by push_cast; rw [div_eq_mul_inv]; ring
      rw [hterm_eq, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by
          have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
          positivity)]
      have hvm := vonMangoldt_div_sqrt_le_two n
      have hnp : (n : ℝ) ^ (η - 5 / 2) ≤ 1 / (n : ℝ) ^ 2 := by
        have h1 : (n : ℝ) ^ (η - 5 / 2) ≤ (n : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have h2 : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
            one_div]
          ring
        linarith
      have hpow := pow_mul_exp_neg_84_le (j + 1) (x := (n : ℝ) / (N : ℝ)) (by positivity)
      calc
        ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (n : ℝ) ^ (η - 5 / 2) *
            ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))
            = (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (n : ℝ) ^ (η - 5 / 2)) *
              (((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) := by ring
        _ ≤ (2 * (1 / (n : ℝ) ^ 2)) * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) := by
          have h1 : ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * (n : ℝ) ^ (η - 5 / 2) ≤
              2 * (1 / (n : ℝ) ^ 2) :=
            mul_le_mul hvm hnp (Real.rpow_nonneg hn_pos.le _) (by norm_num)
          exact mul_le_mul h1 hpow (by positivity) (by positivity)
        _ = C * (1 / (n : ℝ) ^ 2) := by dsimp only [C]; ring
  rw [tsum_mul_left] at hle
  have h2 := tsum_inv_sq_le_two
  have hC_nn : 0 ≤ C := by positivity
  calc
    ‖∑' n : ℕ, ((aReal N j η n : ℂ) *
          Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
        (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ))‖
        ≤ C * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hle
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left h2 hC_nn
    _ = 4 * ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) := by dsimp only [C]; ring

lemma principalSum_sub_full_bound {p N j : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (hN : 0 < N)
    {η θ : ℝ} (hη1 : η ≤ 1 / 16) :
    ‖principalSum p N j η θ - fullPrimeSum N j η θ‖ ≤
      4 * ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hs_full : Summable (fun n : ℕ => (aReal N j η n : ℂ) *
      Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    refine Summable.of_norm ?_
    have hnorm : (fun n : ℕ => ‖(aReal N j η n : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)‖) = aReal N j η := by
      ext n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm]
    exact summable_aReal hN hη1
  have hs_prin : Summable (fun n : ℕ =>
      (if p ∣ n then (0 : ℂ) else (aReal N j η n : ℂ)) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    refine Summable.of_norm_bounded (g := aReal N j η) (summable_aReal hN hη1) fun n => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    split_ifs
    · rw [norm_zero]; exact aReal_nonneg hη1 n
    · rw [Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n)]
  unfold principalSum fullPrimeSum
  rw [← hs_prin.tsum_sub hs_full]
  have hrew : (fun n : ℕ =>
      (if p ∣ n then (0 : ℂ) else (aReal N j η n : ℂ)) *
          Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
        (aReal N j η n : ℂ) *
          Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) =
      fun n => if p ∣ n then -((aReal N j η n : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) else 0 := by
    ext n; split_ifs <;> ring
  rw [hrew]
  have hs_del : Summable (fun n : ℕ => if p ∣ n then aReal N j η n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact aReal_nonneg hη1 n; exact le_rfl])
      (fun n => by split_ifs <;> [exact le_rfl; exact aReal_nonneg hη1 n])
      (summable_aReal hN hη1)
  have hnorm_le : ‖∑' n : ℕ, (if p ∣ n then -((aReal N j η n : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) else 0)‖ ≤
      ∑' n : ℕ, (if p ∣ n then aReal N j η n else 0) := by
    have hns : Summable (fun n : ℕ => ‖if p ∣ n then -((aReal N j η n : ℂ) *
        Complex.exp (((2 * Real.pi * θ * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)) else 0‖) := by
      refine hs_del.congr fun n => ?_
      split_ifs
      · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · simp
    refine (norm_tsum_le_tsum_norm hns).trans_eq ?_
    refine tsum_congr fun n => ?_
    split_ifs
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · simp
  -- Reindex the nonzero terms n = p ^ k (k ≥ 1) via k ↦ p ^ k
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsqp_ge2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp_pos.le]
    exact_mod_cast hp4
  have hlogp_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      linarith
    have h2 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
      rw [Real.log_sqrt hp_pos.le]; ring
    linarith
  let C : ℝ := ((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)
  have hC_nn : 0 ≤ C := by positivity
  let termK : ℕ → ℝ := fun k => if k = 0 then 0 else aReal N j η (p ^ k)
  have htermK_le : ∀ k : ℕ, termK k ≤ 4 * C * (1 / 2 : ℝ) ^ k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [termK]; positivity
    · unfold termK
      simp only [hk, ite_false]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpk_ne
      unfold aReal
      simp only [hpk_ne, ite_false]
      have hsub : 1 - ((p ^ k : ℕ) : ℝ) ^ (η - 5 / 2) ≤ 1 := by
        have := Real.rpow_nonneg hpk_pos.le (η - 5 / 2)
        linarith
      have hsub_nn : 0 ≤ 1 - ((p ^ k : ℕ) : ℝ) ^ (η - 5 / 2) := by
        have := Real.rpow_le_one_of_one_le_of_nonpos
          (show (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hpk_ne)
          (show η - 5 / 2 ≤ 0 by linarith)
        linarith
      have hvm : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hsq_pow : Real.sqrt ((p ^ k : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ k := by
        rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) k,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) k,
          ← Real.rpow_mul hp_pos.le]
        congr 1; ring
      have hdiv_le : Real.log (p : ℝ) / Real.sqrt ((p ^ k : ℕ) : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ k := by
        rw [hsq_pow]
        have hsplit : (Real.sqrt (p : ℝ)) ^ k = Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ)) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hsplit, ← div_div]
        have h1 : Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ 2 :=
          (div_le_iff₀ (Real.sqrt_pos.mpr hp_pos)).mpr hlogp_le
        have h2 : (2 : ℝ) ^ (k - 1) ≤ (Real.sqrt (p : ℝ)) ^ (k - 1) :=
          pow_le_pow_left₀ (by norm_num) hsqp_ge2 _
        have h4 : (2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1) = 4 * (1 / 2 : ℝ) ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        calc
          Real.log (p : ℝ) / Real.sqrt (p : ℝ) / (Real.sqrt (p : ℝ)) ^ (k - 1)
              ≤ 2 / (Real.sqrt (p : ℝ)) ^ (k - 1) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ 2 / (2 : ℝ) ^ (k - 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
          _ = 2 * (1 / 2 : ℝ) ^ (k - 1) := by rw [one_div, inv_pow, div_eq_mul_inv]
          _ = 4 * (1 / 2 : ℝ) ^ k := h4
      have hpow := pow_mul_exp_neg_84_le (j + 1) (x := ((p ^ k : ℕ) : ℝ) / (N : ℝ)) (by positivity)
      rw [hvm]
      calc
        Real.log (p : ℝ) / Real.sqrt ((p ^ k : ℕ) : ℝ) *
            (1 - ((p ^ k : ℕ) : ℝ) ^ (η - 5 / 2)) *
            (((p ^ k : ℕ) : ℝ) / (N : ℝ)) ^ (j + 1) *
            Real.exp (-84 * (((p ^ k : ℕ) : ℝ) / (N : ℝ)))
            = (Real.log (p : ℝ) / Real.sqrt ((p ^ k : ℕ) : ℝ) *
                (1 - ((p ^ k : ℕ) : ℝ) ^ (η - 5 / 2))) *
              ((((p ^ k : ℕ) : ℝ) / (N : ℝ)) ^ (j + 1) *
                Real.exp (-84 * (((p ^ k : ℕ) : ℝ) / (N : ℝ)))) := by ring
        _ ≤ (4 * (1 / 2 : ℝ) ^ k * 1) * C := by
          have h1 := mul_le_mul hdiv_le hsub hsub_nn (by positivity)
          exact mul_le_mul h1 hpow (by positivity) (by positivity)
        _ = 4 * C * (1 / 2 : ℝ) ^ k := by ring
  have hgeom : Summable (fun k : ℕ => 4 * C * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (4 * C)
  have htermK_sum : Summable termK :=
    Summable.of_nonneg_of_le (fun k => by unfold termK; split_ifs <;> [exact le_rfl; exact aReal_nonneg hη1 _])
      htermK_le hgeom
  have hsum_le_termK : (∑' n : ℕ, if p ∣ n then aReal N j η n else 0) ≤ ∑' k : ℕ, termK k := by
    have hfin : ∀ s : Finset ℕ,
        (∑ n ∈ s, if p ∣ n then aReal N j η n else 0) ≤ ∑' k : ℕ, termK k := by
      intro s
      let t : Finset ℕ := s.filter (fun n => p ∣ n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
      have hseq : (∑ n ∈ s, if p ∣ n then aReal N j η n else 0) = ∑ n ∈ t, aReal N j η n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h1 h2 h3
        · rfl
        · have hvm : ArithmeticFunction.vonMangoldt n = 0 := by
            by_contra hne; exact h2 ⟨h1, hne⟩
          unfold aReal
          split_ifs
          · rfl
          · rw [hvm, zero_div, zero_mul, zero_mul, zero_mul]
        · exact absurd h3.1 h1
        · rfl
      rw [hseq]
      let K := (s.sup id) + 1
      have hmap : ∀ n ∈ t, ∃ k ∈ Finset.Icc 1 K, n = p ^ k := by
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn'.2.2
        obtain ⟨q, k, hq, hk, hqk⟩ := hpp
        have hq' : q.Prime := Nat.prime_iff.mpr hq
        have hpq : p = q := by
          have hd : p ∣ q ^ k := by rw [hqk]; exact hn'.2.1
          exact (hq'.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hd) |>.symm
        subst hpq
        have hk_le : k ≤ n := by
          rw [← hqk]
          exact le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp.two_le k)
        have hn_le : n ≤ s.sup id := Finset.le_sup (f := id) hn'.1
        exact ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, hqk.symm⟩
      have hsub_img : t ⊆ (Finset.Icc 1 K).image (fun k => p ^ k) := by
        intro n hn
        obtain ⟨k, hk, rfl⟩ := hmap n hn
        exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
      have hinj : Set.InjOn (fun k : ℕ => p ^ k) (Finset.Icc 1 K : Set ℕ) := by
        intro a _ b _ hab
        exact Nat.pow_right_injective hp.two_le hab
      have h1 : (∑ n ∈ t, aReal N j η n) ≤ ∑ k ∈ Finset.Icc 1 K, termK k := by
        calc
          (∑ n ∈ t, aReal N j η n) ≤ ∑ n ∈ (Finset.Icc 1 K).image (fun k => p ^ k), aReal N j η n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => aReal_nonneg hη1 _
          _ = ∑ k ∈ Finset.Icc 1 K, aReal N j η (p ^ k) := Finset.sum_image hinj
          _ = ∑ k ∈ Finset.Icc 1 K, termK k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            simp [termK, hk0]
      exact h1.trans (htermK_sum.sum_le_tsum (Finset.Icc 1 K)
        (fun k _ => by unfold termK; split_ifs <;> [exact le_rfl; exact aReal_nonneg hη1 _]))
    exact Real.tsum_le_of_sum_le
      (fun n => by split_ifs <;> [exact aReal_nonneg hη1 n; exact le_rfl]) hfin
  have htermK_bound : (∑' k : ℕ, termK k) ≤ 4 * C := by
    have hs_pos : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else 4 * C * (1 / 2 : ℝ) ^ k) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [positivity; exact le_rfl]) hgeom
    have h1 : (∑' k : ℕ, termK k) ≤ ∑' k : ℕ, if k = 0 then (0 : ℝ) else 4 * C * (1 / 2 : ℝ) ^ k :=
      htermK_sum.tsum_le_tsum (fun k => by
        by_cases hk : k = 0
        · subst hk; simp [termK]
        · simp only [hk, ite_false]; exact htermK_le k) hs_pos
    have hgeom_val : (∑' k : ℕ, if k = 0 then (0 : ℝ) else 4 * C * (1 / 2 : ℝ) ^ k) = 4 * C := by
      have hsplit := hgeom.tsum_eq_zero_add
      have hfull : (∑' k : ℕ, 4 * C * (1 / 2 : ℝ) ^ k) = 8 * C := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      have hzero : (∑' k : ℕ, if k = 0 then (0 : ℝ) else 4 * C * (1 / 2 : ℝ) ^ k) =
          ∑' k : ℕ, 4 * C * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [hs_pos.tsum_eq_zero_add]
        simp
      rw [hzero]
      have hshift : (∑' k : ℕ, 4 * C * (1 / 2 : ℝ) ^ (k + 1)) =
          (4 * C * (1 / 2 : ℝ)) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => by rw [pow_succ]; ring
      rw [hshift, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith
  have htot := (hnorm_le.trans hsum_le_termK).trans htermK_bound
  dsimp only [C] at htot
  rw [← mul_div_assoc] at htot
  exact htot

lemma rpow_85_div_84_le_three {j : ℕ} (hj : j ≤ 60) :
    ((85 : ℝ) / 84) ^ ((j : ℝ) + 3 / 2) ≤ 3 := by
  have h1 : ((85 : ℝ) / 84) ^ ((j : ℝ) + 3 / 2) ≤ ((85 : ℝ) / 84) ^ (62 : ℕ) := by
    rw [← Real.rpow_natCast ((85 : ℝ) / 84) 62]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (j : ℝ) ≤ 60 := by exact_mod_cast hj
      push_cast; linarith)
  have h2 : ((85 : ℝ) / 84) ^ (62 : ℕ) ≤ 3 := by norm_num
  exact h1.trans h2

lemma principalSum_approx (hpsi : SchoenfeldPsiHyp) {p N j : ℕ}
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η θ : ℝ} (hη1 : η ≤ 1 / 16) (hθ : |θ| ≤ 1) :
    ‖principalSum p N j η θ - mainModel N j θ‖ ≤ (1 / 1000 : ℝ) * ‖mainModel N j θ‖ := by
  have hN1 : 4000000000000000000 ≤ N := by omega
  have hN2 : N ≤ 8000000000000000000 := by omega
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp4 : 4 ≤ p := by omega
  have he1 := principalSum_sub_full_bound hp hp4 hN_pos hη1 (θ := θ) (j := j)
  have he2 := fullPrimeSum_sub_model_bound hN_pos hj hη1 (θ := θ)
  have he3 := modelF_abel_error_bound hpsi hN1 hN2 hj hθ
  have hfac := factorial_div_84_le_gamma hj
  set B := (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by positivity))
  have htri1 := norm_sub_le (principalSum p N j η θ - fullPrimeSum N j η θ)
    (mainModel N j θ - fullPrimeSum N j η θ)
  have hsub_id : principalSum p N j η θ - mainModel N j θ =
      (principalSum p N j η θ - fullPrimeSum N j η θ) +
      (fullPrimeSum N j η θ - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) +
      ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) - mainModel N j θ) := by
    ring
  have herr_tot : ‖principalSum p N j η θ - mainModel N j θ‖ ≤ 420000 * B := by
    rw [hsub_id]
    have h1 := norm_add_le
      ((principalSum p N j η θ - fullPrimeSum N j η θ) +
        (fullPrimeSum N j η θ - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)))
      ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ)) - mainModel N j θ)
    have h2 := norm_add_le
      (principalSum p N j η θ - fullPrimeSum N j η θ)
      (fullPrimeSum N j η θ - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j θ (n : ℝ))
    have h8 : 8 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) ≤ 9760 * B := by
      dsimp only [B]; linarith
    rw [mul_div_assoc] at he1 he2
    dsimp only [B] at he3 h8 ⊢
    linarith
  have hsqN : (2000000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hNr_pos.le]
    exact_mod_cast hN1
  have hr85 := norm_rateC_le_85 hθ
  have hr_pow : (85 : ℝ) ^ (-((j : ℝ) + 3 / 2)) ≤ ‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (norm_rateC_pos θ).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (norm_rateC_pos θ) _)
      (Real.rpow_le_rpow (norm_nonneg _) hr85 (by positivity))
  have hratio : (1 / 3 : ℝ) * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) ≤ (85 : ℝ) ^ (-((j : ℝ) + 3 / 2)) := by
    have hr3 := rpow_85_div_84_le_three hj
    rw [Real.div_rpow (by norm_num) (by norm_num), div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hr3
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    have h85p : 0 < (85 : ℝ) ^ ((j : ℝ) + 3 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h84p : 0 < (84 : ℝ) ^ ((j : ℝ) + 3 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← div_eq_mul_inv, div_le_iff₀ h84p, inv_mul_eq_div, le_div_iff₀ h85p]
    linarith
  have hM_lb : (2000000000 / 3 : ℝ) * B ≤ ‖mainModel N j θ‖ := by
    rw [norm_mainModel]
    have hgp : 0 < Real.Gamma ((j : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    calc
      (2000000000 / 3 : ℝ) * B
          = 2000000000 * ((1 / 3 : ℝ) * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2))) * Real.Gamma ((j : ℝ) + 3 / 2) := by
        dsimp only [B]; ring
      _ ≤ Real.sqrt (N : ℝ) * ‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
        have h1 : (1 / 3 : ℝ) * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) ≤ ‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2)) :=
          hratio.trans hr_pow
        have h2 := mul_le_mul hsqN h1 (by positivity) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right h2 hgp.le
  linarith

lemma sum_aReal_le (hpsi : SchoenfeldPsiHyp) {p N j : ℕ}
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    (∑' n : ℕ, aReal N j η n) ≤
      2 * Real.sqrt (N : ℝ) * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
  have hN1 : 4000000000000000000 ≤ N := by omega
  have hN2 : N ≤ 8000000000000000000 := by omega
  have hN_pos : 0 < N := by omega
  have he2 := fullPrimeSum_sub_model_bound hN_pos hj hη1 (θ := 0)
  have he3 := modelF_abel_error_bound hpsi hN1 hN2 hj (θ := 0) (by norm_num)
  have hfac := factorial_div_84_le_gamma hj
  have hfull0 : fullPrimeSum N j η 0 = ((∑' n : ℕ, aReal N j η n : ℝ) : ℂ) := by
    unfold fullPrimeSum
    simp only [mul_zero, zero_mul, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact (Complex.ofRealCLM.map_tsum (summable_aReal hN_pos hη1)).symm
  have hnn : 0 ≤ ∑' n : ℕ, aReal N j η n := tsum_nonneg (aReal_nonneg hη1)
  have hnorm0 : ‖fullPrimeSum N j η 0‖ = ∑' n : ℕ, aReal N j η n := by
    rw [hfull0, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hr0 : ‖rateC 0‖ = 84 := by
    unfold rateC
    simp
  have hM0 : ‖mainModel N j 0‖ =
      Real.sqrt (N : ℝ) * (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2) := by
    rw [norm_mainModel, hr0]
  have hsqN : (2000000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast hN1
  set B := (84 : ℝ) ^ (-((j : ℝ) + 3 / 2)) * Real.Gamma ((j : ℝ) + 3 / 2)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.Gamma_pos_of_pos (by positivity))
  have htri : ‖fullPrimeSum N j η 0‖ ≤ ‖mainModel N j 0‖ +
      ‖fullPrimeSum N j η 0 - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ)‖ +
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ)) - mainModel N j 0‖ := by
    have hid : fullPrimeSum N j η 0 = mainModel N j 0 +
        (fullPrimeSum N j η 0 - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ)) +
        ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ)) - mainModel N j 0) := by
      ring
    conv_lhs => rw [hid]
    have h1 := norm_add_le
      (mainModel N j 0 +
        (fullPrimeSum N j η 0 - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ)))
      ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ)) - mainModel N j 0)
    have h2 := norm_add_le (mainModel N j 0)
      (fullPrimeSum N j η 0 - ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * modelF N j 0 (n : ℝ))
    linarith
  rw [hnorm0, hM0] at htri
  have h4 : 4 * (((j + 1).factorial : ℝ) / (84 : ℝ) ^ (j + 1)) ≤ 4880 * B := by
    dsimp only [B]; linarith
  have hle_M : 405000 * B ≤ Real.sqrt (N : ℝ) * B := by nlinarith
  rw [mul_div_assoc] at he2
  dsimp only [B] at he3 h4 hle_M ⊢
  rw [mul_assoc] at htri ⊢
  linarith

private lemma tent_half_integral :
    (∫ θ : ℝ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 - |θ|)) = 3 / 4 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  have hc_tent : Continuous (fun θ : ℝ => 1 - |θ|) := continuous_const.sub continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc_tent.intervalIntegrable (-(1 / 2)) 0)
    (hc_tent.intervalIntegrable 0 (1 / 2))]
  have h1 : (∫ θ : ℝ in (-(1 / 2 : ℝ))..0, (1 - |θ|)) = 3 / 8 := by
    have heq : Set.EqOn (fun θ : ℝ => 1 - |θ|) (fun θ : ℝ => 1 + θ) (Set.uIcc (-(1 / 2)) 0) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by norm_num)] at hθ
      dsimp only
      rw [abs_of_nonpos hθ.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ θ ∈ Set.uIcc (-(1 / 2 : ℝ)) 0, HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + θ) θ := by
      intro θ _
      refine ((hasDerivAt_id' θ).add ((hasDerivAt_pow 2 θ).div_const 2)).congr_deriv ?_
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have h2 : (∫ θ : ℝ in (0 : ℝ)..(1 / 2), (1 - |θ|)) = 3 / 8 := by
    have heq : Set.EqOn (fun θ : ℝ => 1 - |θ|) (fun θ : ℝ => 1 - θ) (Set.uIcc 0 (1 / 2)) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by norm_num)] at hθ
      dsimp only
      rw [abs_of_nonneg hθ.1]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - θ) θ := by
      intro θ _
      refine ((hasDerivAt_id' θ).sub ((hasDerivAt_pow 2 θ).div_const 2)).congr_deriv ?_
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [h1, h2]; norm_num

private lemma tent_full_integral :
    (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1 - |θ|)) = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact ConcentratedKernel84.triangle_integral

lemma principalSum_continuous {p N j : ℕ} (hN : 0 < N) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    Continuous (principalSum p N j η) := by
  unfold principalSum
  refine continuous_tsum (fun n => by fun_prop) (summable_aReal (j := j) hN hη1) (fun n θ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  split_ifs
  · rw [norm_zero]; exact aReal_nonneg hη1 n
  · rw [Complex.norm_real, Real.norm_of_nonneg (aReal_nonneg hη1 n)]

lemma principal_avg_lower (hpsi : SchoenfeldPsiHyp) {p N j : ℕ}
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    (995 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
        ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
          (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) ≤
      avgDef (principalSum p N j η) := by
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hpi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hr7066 : ∀ θ : ℝ, |θ| ≤ 1 / 2 → ‖rateC θ‖ ^ 2 ≤ 7066 := by
    intro θ hθ
    rw [norm_rateC_sq]
    have hθsq : θ ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg θ]
    have hpisq : Real.pi ^ 2 ≤ 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
    have h1 : (2 * Real.pi * θ) ^ 2 = 4 * Real.pi ^ 2 * θ ^ 2 := by ring
    nlinarith
  have hr7096 : ∀ θ : ℝ, |θ| ≤ 1 → ‖rateC θ‖ ^ 2 ≤ 7096 := by
    intro θ hθ
    rw [norm_rateC_sq]
    have hθsq : θ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg θ]
    have hpisq : Real.pi ^ 2 ≤ 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
    have h1 : (2 * Real.pi * θ) ^ 2 = 4 * Real.pi ^ 2 * θ ^ 2 := by ring
    nlinarith
  have hpow_le : ∀ (θ : ℝ) (M sM : ℝ), 0 < M → ‖rateC θ‖ ^ 2 ≤ M → Real.sqrt M ≤ sM →
      1 / (M ^ (j + 1) * sM) ≤ (‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2))) ^ 2 := by
    intro θ M sM hM hle hsM
    have hrp := norm_rateC_pos θ
    have h1 : (‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2))) ^ 2 = (‖rateC θ‖ ^ 2) ^ (-((j : ℝ) + 3 / 2)) := by
      rw [← Real.rpow_natCast (‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2))) 2,
        ← Real.rpow_mul hrp.le, ← Real.rpow_natCast ‖rateC θ‖ 2, ← Real.rpow_mul hrp.le]
      congr 1; ring
    rw [h1, Real.rpow_neg (by positivity)]
    have h2 : (‖rateC θ‖ ^ 2) ^ ((j : ℝ) + 3 / 2) ≤ M ^ ((j : ℝ) + 3 / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hle (by positivity)
    have h3 : M ^ ((j : ℝ) + 3 / 2) = M ^ (j + 1) * Real.sqrt M := by
      rw [show (j : ℝ) + 3 / 2 = ((j + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) by push_cast; ring,
        Real.rpow_add hM, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have h4 : M ^ ((j : ℝ) + 3 / 2) ≤ M ^ (j + 1) * sM := by
      rw [h3]
      exact mul_le_mul_of_nonneg_left hsM (by positivity)
    rw [one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) (h2.trans h4)
  have hsq7066 : Real.sqrt 7066 ≤ 8406 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq7096 : Real.sqrt 7096 ≤ 8424 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  set K : ℝ := (995 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2
  set c1 : ℝ := 1 / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ))
  set c2 : ℝ := 1 / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))
  have hc2_le_c1 : c2 ≤ c1 := by
    dsimp only [c1, c2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
      (by norm_num) (by positivity)
  have hpt : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      K * (c2 + Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ => c1 - c2) θ) ≤
        ‖principalSum p N j η θ‖ ^ 2 := by
    intro θ hθ
    have hθ1 : |θ| ≤ 1 := abs_le.mpr hθ
    have hap := principalSum_approx hpsi hp hp1 hp2 hN hj hη1 hθ1
    have hlb : (999 / 1000 : ℝ) * ‖mainModel N j θ‖ ≤ ‖principalSum p N j η θ‖ := by
      have htri := norm_sub_norm_le (mainModel N j θ) (principalSum p N j η θ)
      rw [norm_sub_rev] at htri
      linarith
    have hsq : (995 / 1000 : ℝ) * ‖mainModel N j θ‖ ^ 2 ≤ ‖principalSum p N j η θ‖ ^ 2 := by
      have h1 : ((999 / 1000 : ℝ) * ‖mainModel N j θ‖) ^ 2 ≤ ‖principalSum p N j η θ‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlb 2
      have h2 : (995 / 1000 : ℝ) ≤ (999 / 1000 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_nonneg ‖mainModel N j θ‖]
    have hMsq : ‖mainModel N j θ‖ ^ 2 =
        (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 * (‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2))) ^ 2 := by
      rw [norm_mainModel, mul_pow, mul_pow, Real.sq_sqrt hNr_pos.le]
      ring
    rw [hMsq] at hsq
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    by_cases hmid : θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hmid, add_sub_cancel]
      have hp1 := hpow_le θ 7066 (8406 / 100) (by norm_num) (hr7066 θ (abs_le.mpr hmid)) hsq7066
      have hmul : K * c1 ≤ (995 / 1000 : ℝ) * ((N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
          (‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2))) ^ 2) := by
        dsimp only [K, c1]
        have := mul_le_mul_of_nonneg_left hp1 hK_nn
        dsimp only [K] at this
        linarith
      exact hmul.trans hsq
    · rw [Set.indicator_of_notMem hmid, add_zero]
      have hp2 := hpow_le θ 7096 (8424 / 100) (by norm_num) (hr7096 θ hθ1) hsq7096
      have hmul : K * c2 ≤ (995 / 1000 : ℝ) * ((N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
          (‖rateC θ‖ ^ (-((j : ℝ) + 3 / 2))) ^ 2) := by
        dsimp only [K, c2]
        have := mul_le_mul_of_nonneg_left hp2 hK_nn
        dsimp only [K] at this
        linarith
      exact hmul.trans hsq
  let lowFn : ℝ → ℝ := fun θ =>
    (1 - |θ|) * (K * (c2 + Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ => c1 - c2) θ))
  have hi_low : IntegrableOn lowFn (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
    have h1 : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (K * c2)) (Set.Icc (-1 : ℝ) 1)
        MeasureTheory.volume :=
      ((continuous_const.sub continuous_abs).mul continuous_const).integrableOn_Icc
    have h2 : IntegrableOn (Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
        (fun θ : ℝ => (1 - |θ|) * (K * (c1 - c2)))) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
      have hcont : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (K * (c1 - c2)))
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) MeasureTheory.volume :=
        ((continuous_const.sub continuous_abs).mul continuous_const).integrableOn_Icc
      exact (hcont.integrable_indicator measurableSet_Icc).integrableOn
    have heq : lowFn = fun θ => (1 - |θ|) * (K * c2) +
        Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun θ : ℝ => (1 - |θ|) * (K * (c1 - c2))) θ := by
      ext θ
      dsimp only [lowFn]
      by_cases h : θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
    rw [heq]
    exact h1.add h2
  have hi_avg : IntegrableOn (fun θ : ℝ => (1 - |θ|) * ‖principalSum p N j η θ‖ ^ 2)
      (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume :=
    ((continuous_const.sub continuous_abs).mul
      ((principalSum_continuous hN_pos hη1).norm.pow 2)).integrableOn_Icc
  have hmono : (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, lowFn θ) ≤ avgDef (principalSum p N j η) := by
    unfold avgDef
    refine setIntegral_mono_on hi_low hi_avg measurableSet_Icc fun θ hθ => ?_
    have h1 : 0 ≤ 1 - |θ| := sub_nonneg.mpr (abs_le.mpr hθ)
    exact mul_le_mul_of_nonneg_left (hpt θ hθ) h1
  have heval : (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, lowFn θ) = K * ((3 / 4 : ℝ) * c1 + (1 / 4 : ℝ) * c2) := by
    have h1 : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (K * c2)) (Set.Icc (-1 : ℝ) 1)
        MeasureTheory.volume :=
      ((continuous_const.sub continuous_abs).mul continuous_const).integrableOn_Icc
    have h2 : IntegrableOn (Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
        (fun θ : ℝ => (1 - |θ|) * (K * (c1 - c2)))) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
      have hcont : IntegrableOn (fun θ : ℝ => (1 - |θ|) * (K * (c1 - c2)))
          (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) MeasureTheory.volume :=
        ((continuous_const.sub continuous_abs).mul continuous_const).integrableOn_Icc
      exact (hcont.integrable_indicator measurableSet_Icc).integrableOn
    have heq : lowFn = fun θ => (1 - |θ|) * (K * c2) +
        Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun θ : ℝ => (1 - |θ|) * (K * (c1 - c2))) θ := by
      ext θ; dsimp only [lowFn]
      by_cases h : θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; ring
    rw [heq, integral_add h1 h2, integral_mul_const, tent_full_integral,
      MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hinter : Set.Icc (-1 : ℝ) 1 ∩ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =
        Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
    rw [hinter, integral_mul_const, tent_half_integral]
    ring
  rw [heval] at hmono
  calc
    (995 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
        ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
          (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ)))
        = K * ((3 / 4 : ℝ) * c1 + (1 / 4 : ℝ) * c2) := by
      dsimp only [K, c1, c2]; ring
    _ ≤ avgDef (principalSum p N j η) := hmono

end
end RefuteMatchingBudget

import Mathlib
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common
import Conjectures.Goldbach.KcOmegaWindowPoisson.AtypicalSieve
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIISignedShift
import Conjectures.Goldbach.KcOmegaWindowPoisson.WindowHelpers
import Conjectures.Goldbach.KcOmegaWindowPoisson.TypeIAndSelberg

namespace KcOmegaWindowPoissonTop

open Complex Real Filter Finset Topology ArithmeticFunction
open KcOmegaWindowPoisson KcOmegaWindowPoissonHelpers
open scoped BigOperators Classical

noncomputable section

private lemma rWeight_le_rho (flat : Bool) (b : ℤ) (m : ℕ) : rWeight flat b m ≤ rho m := by
  have hrf : rfun b m ≤ rho m := by
    unfold rfun; split_ifs; exact le_rfl; exact rho_nonneg m
  unfold rWeight
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrf
  · simp only [↓reduceIte]; unfold rflat
    by_cases hsq : Squarefree m
    · simp only [hsq, ↓reduceIte, one_mul]; exact hrf
    · simp only [hsq, ↓reduceIte, zero_mul]; exact rho_nonneg m

private lemma rWeight_le_rfun (flat : Bool) (b : ℤ) (m : ℕ) : rWeight flat b m ≤ rfun b m := by
  unfold rWeight
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  · simp only [↓reduceIte]; unfold rflat
    by_cases hsq : Squarefree m
    · simp only [hsq, ↓reduceIte, one_mul]; exact le_rfl
    · simp only [hsq, ↓reduceIte, zero_mul]; exact rfun_nonneg b m

private lemma shiftNat_succ_of_gt {b : ℤ} {n : ℕ} (hn : Int.natAbs b < n) :
    shiftNat b (n + 1) = shiftNat b n + 1 := by
  have h1 := shiftNat_cast_of_gt (b := b) (n := n) (le_of_lt hn)
  have h2 := shiftNat_cast_of_gt (b := b) (n := n + 1) (by omega)
  omega

private lemma sum_Icc_shiftNat_diff_le {b : ℤ} {x : ℕ} (hx : Int.natAbs b < x)
    (f : ℕ → ℝ) (hf_nn : ∀ m, 0 ≤ f m) {B : ℝ} (hB : ∀ m, 1 ≤ m → m ≤ x + Int.natAbs b → f m ≤ B) :
    |(∑ m ∈ Finset.Icc 1 (shiftNat b x), f m) - (∑ m ∈ Finset.Icc 1 x, f m)| ≤
      (Int.natAbs b : ℝ) * B := by
  have hcast := shiftNat_cast_of_gt (b := b) (n := x) (le_of_lt hx)
  by_cases hle : shiftNat b x ≤ x
  · have hsplit : Finset.Icc 1 x = Finset.Icc 1 (shiftNat b x) ∪ Finset.Ioc (shiftNat b x) x := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpos : 1 ≤ shiftNat b x := shiftNat_pos_of_gt hx
      omega
    have hdisj : Disjoint (Finset.Icc 1 (shiftNat b x)) (Finset.Ioc (shiftNat b x) x) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg fun m _ => hf_nn m)]
    have hcard : (Finset.Ioc (shiftNat b x) x).card ≤ Int.natAbs b := by
      simp only [Nat.card_Ioc]; omega
    calc (∑ m ∈ Finset.Ioc (shiftNat b x) x, f m)
        ≤ ∑ _m ∈ Finset.Ioc (shiftNat b x) x, B := by
          refine Finset.sum_le_sum fun m hm => hB m (by have := (Finset.mem_Ioc.mp hm).1; omega)
            ((Finset.mem_Ioc.mp hm).2.trans (by omega))
      _ = ((Finset.Ioc (shiftNat b x) x).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Int.natAbs b : ℝ) * B := by
          have hBnn : 0 ≤ B := (hf_nn 1).trans (hB 1 le_rfl (by omega))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hBnn
  · have hgt : x ≤ shiftNat b x := by omega
    have hsplit : Finset.Icc 1 (shiftNat b x) = Finset.Icc 1 x ∪ Finset.Ioc x (shiftNat b x) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 x) (Finset.Ioc x (shiftNat b x)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun m _ => hf_nn m)]
    have hcard : (Finset.Ioc x (shiftNat b x)).card ≤ Int.natAbs b := by
      simp only [Nat.card_Ioc]; omega
    calc (∑ m ∈ Finset.Ioc x (shiftNat b x), f m)
        ≤ ∑ _m ∈ Finset.Ioc x (shiftNat b x), B := by
          refine Finset.sum_le_sum fun m hm => hB m (by have := (Finset.mem_Ioc.mp hm).1; omega)
            ((Finset.mem_Ioc.mp hm).2.trans (shiftNat_le_add (b := b) x))
      _ = ((Finset.Ioc x (shiftNat b x)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Int.natAbs b : ℝ) * B := by
          have hBnn : 0 ≤ B := (hf_nn 1).trans (hB 1 le_rfl (by omega))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hBnn

set_option maxHeartbeats 800000 in
private lemma dyadic_to_full_window_asymp (b : ℤ) (hb : b ≠ 0) (flat : Bool)
    (c_val : ℝ) (hc_pos : 0 < c_val) (K : ℝ) (hK : 0 < K) (ε₁ : ℝ) (hε₁ : 0 < ε₁)
    (hcirc_dyadic : ∃ C_circ : ℝ, 0 ≤ C_circ ∧ ∃ u₀ : ℕ, 16 ≤ u₀ ∧ Int.natAbs b < u₀ ∧
      ∀ u : ℕ, u₀ ≤ u → ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖(∑ n ∈ Finset.Ioc u (2 * u),
            (if flat then if Squarefree (shiftNat b n) then (1 : ℂ) else 0 else 1) *
              z ^ ArithmeticFunction.cardFactors (shiftNat b n) *
              (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (Sb b : ℂ) * (∑ m ∈ shiftIoc b u,
            (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m)‖ ≤
          C_circ * (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2)
    (hSD : ∃ x_sd : ℕ, ∀ x : ℕ, x_sd ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let M_int : ℝ := c_val * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |Sb b * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) - M_int| ≤
        (ε₁ / 2) * M_int) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let M_int : ℝ := c_val * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |(∑ n ∈ Finset.Icc 1 x,
          if (if flat then Squarefree (shiftNat b n) else True) ∧
              ArithmeticFunction.cardFactors (shiftNat b n) = j
          then ArithmeticFunction.vonMangoldt n else 0) - M_int| ≤ ε₁ * M_int := by
  let h := Int.natAbs b
  have hSb_pos : 0 < Sb b := Sb_pos b
  rcases hcirc_dyadic with ⟨C_circ, hC_nn, u₀, hu₀16, hu₀h, hcirc⟩
  rcases hSD with ⟨x_sd, hx_sd⟩
  let cK : ℝ := Real.exp (-2 * K ^ 2) / (Real.exp 1 * Real.sqrt 2)
  have hcK_pos : 0 < cK := by positivity
  let L₀ : ℝ := max 16 (16 * K ^ 2)
  have hL_top : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2_top : Filter.Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL_top
  -- Thresholds for large x
  have hev_L2 : ∀ᶠ x : ℕ in Filter.atTop, max (max L₀ 4) ((8 * (4 * C_circ + 1) / (ε₁ * cK * c_val)) ^ (2 : ℝ)) ≤ Real.log (Real.log (x : ℝ)) :=
    hL2_top.eventually_ge_atTop _
  have hev_l6 : ∀ᶠ x : ℕ in Filter.atTop, (Real.log (x : ℝ)) ^ (6 : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) < 1 / 4 := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact h1.eventually (gt_mem_nhds (by norm_num))
  have hev_blo : ∀ᶠ x : ℕ in Filter.atTop, ((2 * u₀ + 2 * h + 16 : ℕ) : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact h1.eventually_gt_atTop _
  have hev_pt : ∀ᶠ x : ℕ in Filter.atTop,
      (Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ)) * (Real.log (x : ℝ)) ^ 6 * (Real.log (Real.log (x : ℝ))) ^ 2 / (x : ℝ) < 1 / 16 := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (9 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.const_mul (1 + 4 * Sb b)).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    have hlim : Filter.Tendsto
        (fun x : ℕ => (Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ)) * (Real.log (x : ℝ)) ^ 6 * (Real.log (Real.log (x : ℝ))) ^ 2 / (x : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [Filter.eventually_ge_atTop 16] with x hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hL1 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
        have h16 : (Real.exp 2 : ℝ) ≤ (x : ℝ) := by
          have : Real.exp 2 < 9 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          linarith [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx]
        have := Real.log_le_log (Real.exp_pos 2) h16; rwa [Real.log_exp] at this
      have hL2_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
      have hL2_le_L : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (x : ℝ) by linarith only [hL1])]
      have hsq_eq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x : ℝ)
      have hsq1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
      have hL_le_sqL : Real.log (x : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) := by nlinarith
      have hdiv : (x : ℝ) ^ (1 / 2 : ℝ) / (x : ℝ) = 1 / (x : ℝ) ^ (1 / 2 : ℝ) := by
        have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
        conv_lhs => rhs; rw [hsplit]
        field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Function.comp_apply]
      have hrp9 : (Real.log (x : ℝ)) ^ (9 : ℝ) = (Real.log (x : ℝ)) ^ 9 := by
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrp9]
      have h1' : Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ) ≤ (1 + 4 * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
        rw [hsq_eq]
        have h1a : 4 * Sb b * (x : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * Sb b * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) := by
          have hpos : 0 ≤ 4 * Sb b * (x : ℝ) ^ (1 / 2 : ℝ) := by positivity
          nlinarith only [hL1, hpos]
        linarith only [hL_le_sqL, h1a]
      have h2' : (Real.log (Real.log (x : ℝ))) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 := pow_le_pow_left₀ hL2_nn hL2_le_L 2
      have hnum : (Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ)) * (Real.log (x : ℝ)) ^ 6 * (Real.log (Real.log (x : ℝ))) ^ 2 ≤
          (1 + 4 * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 9 := by
        have hm1 := mul_le_mul_of_nonneg_right h1' (pow_nonneg (show 0 ≤ Real.log (x : ℝ) by linarith) 6)
        have hm2 := mul_le_mul hm1 h2' (sq_nonneg _) (by positivity)
        exact hm2.trans_eq (by ring)
      calc _ ≤ ((1 + 4 * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 9) / (x : ℝ) :=
            div_le_div_of_nonneg_right hnum hxpos.le
        _ = (1 + 4 * Sb b) * ((Real.log (x : ℝ)) ^ 9 / (x : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [show (1 + 4 * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 9 / (x : ℝ) =
              (1 + 4 * Sb b) * ((x : ℝ) ^ (1 / 2 : ℝ) / (x : ℝ)) * (Real.log (x : ℝ)) ^ 9 by ring, hdiv]; ring
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  have hev_mlo : ∀ᶠ x : ℕ in Filter.atTop,
      (1 + 3 * Sb b) / (Real.log (x : ℝ)) ^ 4 < (ε₁ / 16) * (cK * c_val) := by
    have h4 : Filter.Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 4) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hL_top
    exact (tendsto_const_nhds.div_atTop h4).eventually (gt_mem_nhds (by positivity))
  have hev_bdry : ∀ᶠ x : ℕ in Filter.atTop,
      (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b * Real.sqrt (x : ℝ)) * Real.sqrt (Real.log (Real.log (x : ℝ))) / (x : ℝ) < (ε₁ / 16) * (cK * c_val) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.const_mul (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b)).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    have hlim : Filter.Tendsto
        (fun x : ℕ => (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b * Real.sqrt (x : ℝ)) * Real.sqrt (Real.log (Real.log (x : ℝ))) / (x : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [Filter.eventually_ge_atTop 16] with x hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hL1 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
        have h16 : (Real.exp 2 : ℝ) ≤ (x : ℝ) := by
          have : Real.exp 2 < 9 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          linarith [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx]
        have := Real.log_le_log (Real.exp_pos 2) h16; rwa [Real.log_exp] at this
      have hL2_le : Real.sqrt (Real.log (Real.log (x : ℝ))) ≤ Real.log (x : ℝ) := by
        have h1' : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
          linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (x : ℝ) by linarith only [hL1])]
        have h2' : Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith only [h1', hL1]
        exact (Real.sqrt_le_sqrt h2').trans_eq (Real.sqrt_sq (by linarith only [hL1]))
      have hsq_eq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x : ℝ)
      have hsq1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
      have hdiv : (x : ℝ) ^ (1 / 2 : ℝ) / (x : ℝ) = 1 / (x : ℝ) ^ (1 / 2 : ℝ) := by
        have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
        conv_lhs => rhs; rw [hsplit]
        field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Function.comp_apply]
      rw [Real.rpow_one]
      have h1' : 3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b * Real.sqrt (x : ℝ) ≤
          (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hsq_eq]
        have h1a : 3 * Sb b * (h : ℝ) ≤ 3 * Sb b * (h : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
          have hnn : 0 ≤ 3 * Sb b * (h : ℝ) := by positivity
          nlinarith only [hsq1, hnn]
        linarith only [h1a]
      have hnum := mul_le_mul h1' hL2_le (Real.sqrt_nonneg _) (by positivity)
      calc _ ≤ ((3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ)) / (x : ℝ) :=
            div_le_div_of_nonneg_right hnum hxpos.le
        _ = (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b) * (Real.log (x : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [show (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b) * (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (x : ℝ) / (x : ℝ) =
              (3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b) * ((x : ℝ) ^ (1 / 2 : ℝ) / (x : ℝ)) * Real.log (x : ℝ) by ring, hdiv]; ring
    exact hlim.eventually (gt_mem_nhds (by positivity))
  have hall := ((((((hev_L2.and hev_l6).and hev_blo).and hev_pt).and hev_mlo).and hev_bdry).and
    (Filter.eventually_ge_atTop (max (max x_sd (max u₀ (h + 1))) 16)))
  rcases Filter.eventually_atTop.mp hall with ⟨x₀, hx₀⟩
  refine ⟨x₀, fun x hx j hj hwin => ?_⟩
  rcases hx₀ x hx with ⟨⟨⟨⟨⟨⟨hL2_ge, hl6_lt⟩, hblo_lt⟩, hpt_lt⟩, hmlo_lt⟩, hbdry_lt⟩, hx_ge⟩
  have hx_sd' : x_sd ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_ge
  have hx_h : h < x := by
    have : h + 1 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx_ge
    omega
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  dsimp only
  set L2 : ℝ := Real.log (Real.log (x : ℝ))
  set r' : ℕ := j - 1 - varpi b
  set M_int : ℝ := c_val * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
  have hL2_L0 : L₀ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_ge
  have hL2_4 : (4 : ℝ) ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_ge
  have hL2_pow : (8 * (4 * C_circ + 1) / (ε₁ * cK * c_val)) ^ (2 : ℝ) ≤ L2 := le_trans (le_max_right _ _) hL2_ge
  have hL1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
    have : Real.exp 4 ≤ Real.log (x : ℝ) := by
      have := Real.exp_le_exp.mpr hL2_4; rwa [Real.exp_log hLpos] at this
    linarith [Real.add_one_le_exp (4 : ℝ)]
  have hr'_cast : (r' : ℝ) = (j : ℝ) - 1 - (varpi b : ℝ) := by
    dsimp only [r']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hM_int_lb : cK * c_val * (x : ℝ) / Real.sqrt L2 ≤ M_int := by
    have hp := top_poisson_window_lower_bound hK hL2_L0 (by rwa [hr'_cast])
    have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hc_pos.le hxpos.le)
    calc cK * c_val * (x : ℝ) / Real.sqrt L2
        = (c_val * (x : ℝ)) * (cK / Real.sqrt L2) := by ring
      _ ≤ (c_val * (x : ℝ)) * (Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)) := hm
      _ = M_int := by dsimp only [M_int]; ring
  have hM_int_pos : 0 < M_int := lt_of_lt_of_le (by positivity) hM_int_lb
  -- Dyadic cutoff B_lo = floor(x / log^6 x)
  let B_lo : ℕ := Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
  have hBlo_le_real : (B_lo : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := Nat.floor_le (by positivity)
  have hl6_bd : (Real.log (x : ℝ)) ^ 6 ≤ (1 / 4 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
    have h1' := (div_lt_iff₀ (Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ))).mp hl6_lt
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1'
    exact h1'.le
  have hBlo_ge_2sq : 2 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (B_lo : ℝ) := by
    have hsq_t : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hdiv_ge : 4 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := by
      rw [le_div_iff₀ (by positivity)]; conv_rhs => rw [hsq_t]
      nlinarith [Real.rpow_nonneg hxpos.le (1 / 2 : ℝ)]
    have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
    have h1' : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
    dsimp only [B_lo]; linarith
  have hBlo_ge_u0 : 2 * u₀ + 2 * h + 16 ≤ B_lo := by
    have : ((2 * u₀ + 2 * h + 16 : ℕ) : ℝ) ≤ (B_lo : ℝ) := by
      have hsq_nn : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
      linarith only [hblo_lt, hBlo_ge_2sq, hsq_nn]
    exact_mod_cast this
  have hBlo_half_ge : (x : ℝ) / (8 * (Real.log (x : ℝ)) ^ 6) ≤ ((B_lo / 2 : ℕ) : ℝ) := by
    have hhalf_x : (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) ≤ (B_lo : ℝ) := by
      have h1' : (1 : ℝ) ≤ (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) := by
        rw [one_le_div (by positivity)]
        have hx1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ (x : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        linarith
      have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
      have heq : (x : ℝ) / (Real.log (x : ℝ)) ^ 6 = 2 * ((x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6)) := by ring
      dsimp only [B_lo]; linarith
    have hdiv2 : (B_lo : ℝ) - 1 ≤ 2 * ((B_lo / 2 : ℕ) : ℝ) := by
      have hmod : B_lo ≤ 2 * (B_lo / 2) + 1 := by omega
      have hmodR : (B_lo : ℝ) ≤ 2 * ((B_lo / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hmod
      linarith
    have hge4 : (4 : ℝ) ≤ (B_lo : ℝ) := by exact_mod_cast (show 4 ≤ B_lo by omega)
    have h1' : (1 / 2 : ℝ) * (B_lo : ℝ) ≤ 2 * ((B_lo / 2 : ℕ) : ℝ) := by linarith
    have h2' : (x : ℝ) / (8 * (Real.log (x : ℝ)) ^ 6) = (1 / 4 : ℝ) * ((x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6)) := by ring
    linarith only [hhalf_x, h1', h2']
  -- Define Δ(n) for strong dyadic induction
  let wP_j : ℕ → ℝ := fun k =>
    if (if flat then Squarefree (shiftNat b k) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b k) = j
    then ArithmeticFunction.vonMangoldt k else 0
  let wI_j : ℕ → ℝ := fun m =>
    if ArithmeticFunction.cardFactors m = j then Sb b * rWeight flat b m else 0
  let Δ : ℕ → ℝ := fun n =>
    (∑ k ∈ Finset.Icc 1 n, wP_j k) - (∑ m ∈ Finset.Icc 1 (shiftNat b n), wI_j m)
  let M_lo : ℝ := (B_lo : ℝ) * Real.log (x : ℝ) + 3 * Sb b * ((B_lo : ℝ) + (h : ℝ))
  let η : ℝ := (4 * C_circ + 1) / L2 ^ 2
  have hη_nn : 0 ≤ η := by positivity
  have hbase : ∀ n, n ≤ B_lo → |Δ n| ≤ M_lo := by
    intro n hn
    have hP_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, wP_j k := Finset.sum_nonneg fun k _ => by
      dsimp only [wP_j]
      by_cases hc : (if flat then Squarefree (shiftNat b k) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b k) = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact ArithmeticFunction.vonMangoldt_nonneg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hI_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (shiftNat b n), wI_j m := Finset.sum_nonneg fun m _ => by
      dsimp only [wI_j]
      by_cases hc : ArithmeticFunction.cardFactors m = j
      · simp only [hc, ↓reduceIte]; exact mul_nonneg hSb_pos.le (rWeight_nonneg flat b m)
      · simp only [hc, ↓reduceIte]; exact le_rfl
    have hP_le : (∑ k ∈ Finset.Icc 1 n, wP_j k) ≤ (B_lo : ℝ) * Real.log (x : ℝ) := by
      have hn_le_x : n ≤ x := hn.trans (by exact_mod_cast hBlo_le_real.trans (div_le_self hxpos.le (one_le_pow₀ hL1)))
      calc (∑ k ∈ Finset.Icc 1 n, wP_j k)
          ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log (x : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ x := (Finset.mem_Icc.mp hk).2.trans hn_le_x
            dsimp only [wP_j]
            by_cases hc : (if flat then Squarefree (shiftNat b k) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b k) = j
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              exact ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hk).1) (by exact_mod_cast hk_le))
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact hLpos.le
        _ = ((Finset.Icc 1 n).card : ℝ) * Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B_lo : ℝ) * Real.log (x : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hLpos.le
            have : (Finset.Icc 1 n).card = n := by simp
            rw [this]; exact_mod_cast hn
    have hI_le : (∑ m ∈ Finset.Icc 1 (shiftNat b n), wI_j m) ≤ 3 * Sb b * ((B_lo : ℝ) + (h : ℝ)) := by
      have hsub : Finset.Icc 1 (shiftNat b n) ⊆ Finset.Icc 1 (B_lo + h) := fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨hm'.1, hm'.2.trans ((shiftNat_le_add (b := b) n).trans (by omega))⟩
      calc (∑ m ∈ Finset.Icc 1 (shiftNat b n), wI_j m)
          ≤ ∑ m ∈ Finset.Icc 1 (shiftNat b n), Sb b * rho m := by
            refine Finset.sum_le_sum fun m _ => ?_
            dsimp only [wI_j]; split_ifs
            · exact mul_le_mul_of_nonneg_left (rWeight_le_rho flat b m) hSb_pos.le
            · exact mul_nonneg hSb_pos.le (rho_nonneg m)
        _ ≤ ∑ m ∈ Finset.Icc 1 (B_lo + h), Sb b * rho m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg hSb_pos.le (rho_nonneg m)
        _ = Sb b * ∑ m ∈ Finset.Icc 1 (B_lo + h), rho m := (Finset.mul_sum _ _ _).symm
        _ ≤ Sb b * (3 * ((B_lo + h : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (sum_rho_Icc_le (B_lo + h)) hSb_pos.le
        _ = 3 * Sb b * ((B_lo : ℝ) + (h : ℝ)) := by push_cast; ring
    dsimp only [Δ, M_lo]
    rw [abs_le]; constructor <;> linarith only [hP_nn, hI_nn, hP_le, hI_le]
  have hstep : ∀ n, B_lo < n → n ≤ x → |Δ n - Δ (n / 2)| ≤ η * ((n / 2 : ℕ) : ℝ) := by
    intro n hn_gt hn_le
    set u : ℕ := n / 2
    have hu_ge_blo2 : B_lo / 2 ≤ u := Nat.div_le_div_right hn_gt.le
    have hu_u0 : u₀ ≤ u := by omega
    have hu_h : h < u := by omega
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hu_ge_sq : (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (u : ℝ) := by
      have h1' : (B_lo : ℝ) - 1 ≤ 2 * ((B_lo / 2 : ℕ) : ℝ) := by
        have : B_lo ≤ 2 * (B_lo / 2) + 1 := by omega
        have : (B_lo : ℝ) ≤ 2 * ((B_lo / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have h2' : ((B_lo / 2 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge_blo2
      have h3' : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
      linarith only [hBlo_ge_2sq, h1', h2', h3']
    have hlog2u_ge : (1 / 2 : ℝ) * L2 ≤ Real.log (Real.log (u : ℝ)) := by
      have hlu : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (u : ℝ) := by
        have h1' := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) hu_ge_sq
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hxpos _).ne',
          Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, Real.log_rpow hxpos] at h1'
        have hL_ge4 : (4 : ℝ) ≤ Real.log (x : ℝ) := by
          have : Real.exp 4 ≤ Real.log (x : ℝ) := by
            have := Real.exp_le_exp.mpr hL2_4; rwa [Real.exp_log hLpos] at this
          linarith [Real.add_one_le_exp (4 : ℝ)]
        linarith only [h1', Real.log_two_lt_d9, hL_ge4]
      have hll := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * Real.log (x : ℝ)) hlu
      rw [Real.log_mul (by norm_num) hLpos.ne', Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hll
      have hl4 : Real.log 4 ≤ 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring_nf; exact le_rfl
      linarith only [hll, hl4, Real.log_two_lt_d9, hL2_4]
    -- Part 1: dyadic block Δ(2u) - Δ(u)
    have hblock_eq : Δ (2 * u) - Δ u =
        (∑ k ∈ Finset.Ioc u (2 * u), wP_j k) -
        Sb b * (∑ m ∈ shiftIoc b u, if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) := by
      have hP_split : Finset.Icc 1 (2 * u) = Finset.Icc 1 u ∪ Finset.Ioc u (2 * u) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hP_disj : Disjoint (Finset.Icc 1 u) (Finset.Ioc u (2 * u)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      have hsu_pos : 1 ≤ shiftNat b u := shiftNat_pos_of_gt hu_h
      have hsu_le : shiftNat b u ≤ shiftNat b (2 * u) := by
        have h1 := shiftNat_cast_of_gt (b := b) (n := u) (le_of_lt hu_h)
        have h2 := shiftNat_cast_of_gt (b := b) (n := 2 * u) (by omega)
        omega
      have hI_split : Finset.Icc 1 (shiftNat b (2 * u)) = Finset.Icc 1 (shiftNat b u) ∪ shiftIoc b u := by
        unfold shiftIoc; ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hI_disj : Disjoint (Finset.Icc 1 (shiftNat b u)) (shiftIoc b u) := by
        unfold shiftIoc; rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      dsimp only [Δ]
      rw [hP_split, Finset.sum_union hP_disj, hI_split, Finset.sum_union hI_disj]
      have hI_fac : (∑ m ∈ shiftIoc b u, wI_j m) =
          Sb b * (∑ m ∈ shiftIoc b u, if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [wI_j]; split_ifs <;> ring
      rw [hI_fac]; ring
    have hblock_bd : |Δ (2 * u) - Δ u| ≤ (4 * C_circ / L2 ^ 2) * (u : ℝ) := by
      rw [hblock_eq]
      have htr := unit_circle_coeff_transfer b flat hu_h
        (by positivity : 0 ≤ C_circ * (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2) (hcirc u hu_u0) j
      have hsq_ge : (1 / 4 : ℝ) * L2 ^ 2 ≤ (Real.log (Real.log (u : ℝ))) ^ 2 := by
        nlinarith only [hlog2u_ge, hL2_4]
      have hdiv_le : C_circ * (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 ≤ (4 * C_circ / L2 ^ 2) * (u : ℝ) := by
        have heq : (4 * C_circ / L2 ^ 2) * (u : ℝ) = C_circ * (u : ℝ) / ((1 / 4 : ℝ) * L2 ^ 2) := by
          field_simp [show L2 ≠ 0 by linarith only [hL2_4]]
        rw [heq]
        exact div_le_div_of_nonneg_left (mul_nonneg hC_nn hu_pos.le) (by positivity) hsq_ge
      exact htr.trans hdiv_le
    -- Part 2: parity remainder Δ(n) - Δ(2u)
    have hpar_bd : |Δ n - Δ (2 * u)| ≤ (1 / L2 ^ 2) * (u : ℝ) := by
      by_cases heven : n = 2 * u
      · rw [heven, sub_self, abs_zero]; positivity
      · have hodd : n = 2 * u + 1 := by omega
        have hP_ins : Finset.Icc 1 n = insert n (Finset.Icc 1 (2 * u)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsn_succ : shiftNat b n = shiftNat b (2 * u) + 1 := by
          rw [hodd]; exact shiftNat_succ_of_gt (by omega)
        have hI_ins : Finset.Icc 1 (shiftNat b n) = insert (shiftNat b n) (Finset.Icc 1 (shiftNat b (2 * u))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hdiff_eq : Δ n - Δ (2 * u) = wP_j n - wI_j (shiftNat b n) := by
          dsimp only [Δ]
          rw [hP_ins, Finset.sum_insert (by simp; omega), hI_ins, Finset.sum_insert (by simp; omega)]
          ring
        rw [hdiff_eq]
        have hP_pt : |wP_j n| ≤ Real.log (x : ℝ) := by
          dsimp only [wP_j]
          by_cases hc : (if flat then Squarefree (shiftNat b n) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b n) = j
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn_le : (n : ℝ) ≤ (x : ℝ)))
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), abs_zero]; exact hLpos.le
        have hI_pt : |wI_j (shiftNat b n)| ≤ 4 * Sb b * Real.sqrt (x : ℝ) := by
          dsimp only [wI_j]; split_ifs
          · rw [abs_of_nonneg (mul_nonneg hSb_pos.le (rWeight_nonneg flat b _))]
            have hsn_pos : 1 ≤ shiftNat b n := shiftNat_pos_of_gt (by omega)
            have hsn_le : shiftNat b n ≤ 2 * x := (shiftNat_le_add (b := b) n).trans (by omega)
            have h1' := mul_le_mul_of_nonneg_left ((rWeight_le_rho flat b _).trans (rho_le_two_mul_sqrt hsn_pos)) hSb_pos.le
            have h2' : Real.sqrt ((shiftNat b n : ℕ) : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
              have hle : ((shiftNat b n : ℕ) : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast (hsn_le.trans (by omega))
              calc Real.sqrt ((shiftNat b n : ℕ) : ℝ) ≤ Real.sqrt (4 * (x : ℝ)) := Real.sqrt_le_sqrt hle
                _ = Real.sqrt 4 * Real.sqrt (x : ℝ) := Real.sqrt_mul (by norm_num) (x : ℝ)
                _ = 2 * Real.sqrt (x : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            nlinarith only [h1', h2', hSb_pos]
          · rw [abs_zero]; positivity
        have hsum_pt : |wP_j n - wI_j (shiftNat b n)| ≤ Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ) :=
          (abs_sub _ _).trans (add_le_add hP_pt hI_pt)
        have hpt_u : Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ) ≤ (1 / L2 ^ 2) * (u : ℝ) := by
          have hu_lb : (x : ℝ) / (8 * (Real.log (x : ℝ)) ^ 6) ≤ (u : ℝ) :=
            hBlo_half_ge.trans (by exact_mod_cast hu_ge_blo2)
          have h1' := (div_lt_iff₀ hxpos).mp hpt_lt
          have h2' : (Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ)) * L2 ^ 2 ≤
              (x : ℝ) / (8 * (Real.log (x : ℝ)) ^ 6) := by
            rw [le_div_iff₀ (by positivity)]
            have heq : (Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ)) * L2 ^ 2 * (8 * (Real.log (x : ℝ)) ^ 6) =
                8 * ((Real.log (x : ℝ) + 4 * Sb b * Real.sqrt (x : ℝ)) * (Real.log (x : ℝ)) ^ 6 * L2 ^ 2) := by ring
            rw [heq]; linarith only [h1', hxpos]
          rw [show (1 / L2 ^ 2) * (u : ℝ) = (u : ℝ) / L2 ^ 2 by ring, le_div_iff₀ (by positivity)]
          exact h2'.trans hu_lb
        exact hsum_pt.trans hpt_u
    have htri := abs_add_le (Δ n - Δ (2 * u)) (Δ (2 * u) - Δ u)
    rw [sub_add_sub_cancel] at htri
    have heq_η : (1 / L2 ^ 2) * (u : ℝ) + (4 * C_circ / L2 ^ 2) * (u : ℝ) = η * (u : ℝ) := by dsimp only [η]; ring
    linarith only [htri, hblock_bd, hpar_bd, heq_η]
  -- Apply dyadic strong induction at n = x
  have hΔx : |Δ x| ≤ M_lo + η * (x : ℝ) := dyadic_strong_induction hη_nn hbase hstep x le_rfl
  -- Bound M_lo + η * x + boundary shift diff by (ε₁ / 2) * M_int
  have hsqL2_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr (by linarith only [hL2_4])
  have hηx_le : η * (x : ℝ) ≤ (ε₁ / 8) * M_int := by
    have hL2_rt : 8 * (4 * C_circ + 1) / (ε₁ * cK * c_val) ≤ Real.sqrt L2 := by
      have h1' := Real.sqrt_le_sqrt hL2_pow
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sqrt_sq (by positivity)] at h1'
    have hL2_ge_rt : Real.sqrt L2 ≤ L2 ^ (3 / 2 : ℝ) := by
      have h1' : (1 : ℝ) ≤ L2 := by linarith only [hL2_4]
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1' (by norm_num)
    have hdiv_le : (4 * C_circ + 1) / L2 ^ 2 ≤ (ε₁ / 8) * (cK * c_val / Real.sqrt L2) := by
      have hL2_split : L2 ^ 2 = Real.sqrt L2 * (L2 * Real.sqrt L2) := by
        have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt (by linarith only [hL2_4])
        nlinarith only [hsq]
      have h2' : 8 * (4 * C_circ + 1) ≤ (ε₁ * cK * c_val) * Real.sqrt L2 := by
        have hpos_den : 0 < ε₁ * cK * c_val := by positivity
        have h := (div_le_iff₀ hpos_den).mp hL2_rt
        linarith only [h]
      have h3' : Real.sqrt L2 ≤ L2 * Real.sqrt L2 := by nlinarith only [hL2_4, hsqL2_pos]
      rw [show (ε₁ / 8) * (cK * c_val / Real.sqrt L2) = (ε₁ * cK * c_val) / (8 * Real.sqrt L2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      rw [hL2_split]
      have h4' : (4 * C_circ + 1) * (8 * Real.sqrt L2) = (8 * (4 * C_circ + 1)) * Real.sqrt L2 := by ring
      rw [h4']
      have h5' : (8 * (4 * C_circ + 1)) * Real.sqrt L2 ≤ ((ε₁ * cK * c_val) * Real.sqrt L2) * Real.sqrt L2 :=
        mul_le_mul_of_nonneg_right h2' hsqL2_pos.le
      have h6' : ((ε₁ * cK * c_val) * Real.sqrt L2) * Real.sqrt L2 ≤
          (ε₁ * cK * c_val) * (Real.sqrt L2 * (L2 * Real.sqrt L2)) := by
        have : Real.sqrt L2 * Real.sqrt L2 ≤ Real.sqrt L2 * (L2 * Real.sqrt L2) :=
          mul_le_mul_of_nonneg_left h3' hsqL2_pos.le
        have hpos_c : 0 ≤ ε₁ * cK * c_val := by positivity
        nlinarith only [this, hpos_c]
      exact h5'.trans h6'
    calc η * (x : ℝ)
        ≤ ((ε₁ / 8) * (cK * c_val / Real.sqrt L2)) * (x : ℝ) := mul_le_mul_of_nonneg_right hdiv_le hxpos.le
      _ = (ε₁ / 8) * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by ring
      _ ≤ (ε₁ / 8) * M_int := mul_le_mul_of_nonneg_left hM_int_lb (by positivity)
  have hMlo_bdry_le : M_lo + (h : ℝ) * (4 * Sb b * Real.sqrt (x : ℝ)) ≤ (ε₁ / 8) * M_int := by
    have hBlo_part : (B_lo : ℝ) * Real.log (x : ℝ) + 3 * Sb b * (B_lo : ℝ) ≤ (ε₁ / 16) * M_int := by
      have h1' : (B_lo : ℝ) * Real.log (x : ℝ) + 3 * Sb b * (B_lo : ℝ) ≤ (1 + 3 * Sb b) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) := by
        have hBlo_L : (B_lo : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := by
          have := mul_le_mul_of_nonneg_right hBlo_le_real hLpos.le
          exact this.trans_eq (by field_simp [hLpos.ne'])
        have hBlo_le5 : (B_lo : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 :=
          hBlo_le_real.trans (div_le_div_of_nonneg_left hxpos.le (pow_pos hLpos 5)
            (by rw [show (Real.log (x : ℝ)) ^ 6 = (Real.log (x : ℝ)) ^ 5 * Real.log (x : ℝ) by ring]; nlinarith only [hL1, pow_pos hLpos 5]))
        nlinarith only [hBlo_L, hBlo_le5, hSb_pos]
      have hsqL2_le_L : Real.sqrt L2 ≤ Real.log (x : ℝ) := by
        have h1'' : L2 ≤ Real.log (x : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hLpos]
        have h2'' : L2 ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith only [h1'', hL1]
        exact (Real.sqrt_le_sqrt h2'').trans_eq (Real.sqrt_sq hLpos.le)
      have h2' : (1 + 3 * Sb b) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 5) ≤ (ε₁ / 16) * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by
        have hL4_pos : 0 < (Real.log (x : ℝ)) ^ 4 := pow_pos hLpos 4
        have hdiv : 1 / (Real.log (x : ℝ)) ^ 5 ≤ (1 / (Real.log (x : ℝ)) ^ 4) / Real.sqrt L2 := by
          rw [div_div]
          refine one_div_le_one_div_of_le (mul_pos hL4_pos hsqL2_pos) ?_
          rw [show (Real.log (x : ℝ)) ^ 5 = (Real.log (x : ℝ)) ^ 4 * Real.log (x : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left hsqL2_le_L hL4_pos.le
        calc (1 + 3 * Sb b) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 5)
            = ((1 + 3 * Sb b) * (x : ℝ)) * (1 / (Real.log (x : ℝ)) ^ 5) := by ring
          _ ≤ ((1 + 3 * Sb b) * (x : ℝ)) * ((1 / (Real.log (x : ℝ)) ^ 4) / Real.sqrt L2) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = ((1 + 3 * Sb b) / (Real.log (x : ℝ)) ^ 4) * ((x : ℝ) / Real.sqrt L2) := by ring
          _ ≤ ((ε₁ / 16) * (cK * c_val)) * ((x : ℝ) / Real.sqrt L2) :=
              mul_le_mul_of_nonneg_right hmlo_lt.le (by positivity)
          _ = (ε₁ / 16) * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by ring
      exact h1'.trans (h2'.trans (mul_le_mul_of_nonneg_left hM_int_lb (by positivity)))
    have hh_part : 3 * Sb b * (h : ℝ) + (h : ℝ) * (4 * Sb b * Real.sqrt (x : ℝ)) ≤ (ε₁ / 16) * M_int := by
      have h1' := (div_lt_iff₀ hxpos).mp hbdry_lt
      have h2' : 3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b * Real.sqrt (x : ℝ) ≤
          (ε₁ / 16) * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by
        rw [show (ε₁ / 16) * (cK * c_val * (x : ℝ) / Real.sqrt L2) = ((ε₁ / 16) * (cK * c_val) * (x : ℝ)) / Real.sqrt L2 by ring,
          le_div_iff₀ hsqL2_pos]
        exact h1'.le
      have heq : 3 * Sb b * (h : ℝ) + (h : ℝ) * (4 * Sb b * Real.sqrt (x : ℝ)) =
          3 * Sb b * (h : ℝ) + 4 * (h : ℝ) * Sb b * Real.sqrt (x : ℝ) := by ring
      rw [heq]
      exact h2'.trans (mul_le_mul_of_nonneg_left hM_int_lb (by positivity))
    dsimp only [M_lo]; linarith only [hBlo_part, hh_part]
  -- Boundary shift diff |∑_{1..shiftNat b x} wI_j - ∑_{1..x} wI_j|
  have hbdry_diff : |(∑ m ∈ Finset.Icc 1 (shiftNat b x), wI_j m) - (∑ m ∈ Finset.Icc 1 x, wI_j m)| ≤
      (h : ℝ) * (4 * Sb b * Real.sqrt (x : ℝ)) := by
    refine sum_Icc_shiftNat_diff_le hx_h wI_j (fun m => by dsimp only [wI_j]; split_ifs; exact mul_nonneg hSb_pos.le (rWeight_nonneg flat b m); exact le_rfl) ?_
    intro m hm1 hmle
    dsimp only [wI_j]; split_ifs
    · have h1' := mul_le_mul_of_nonneg_left ((rWeight_le_rho flat b m).trans (rho_le_two_mul_sqrt hm1)) hSb_pos.le
      have h2' : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
        have hm4x : (m : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast (hmle.trans (by omega))
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt (4 * (x : ℝ)) := Real.sqrt_le_sqrt hm4x
          _ = Real.sqrt 4 * Real.sqrt (x : ℝ) := Real.sqrt_mul (by norm_num) (x : ℝ)
          _ = 2 * Real.sqrt (x : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      nlinarith only [h1', h2', hSb_pos]
    · positivity
  -- Combine with Selberg-Delange main term
  have hSD_x : |(∑ m ∈ Finset.Icc 1 x, wI_j m) - M_int| ≤ (ε₁ / 2) * M_int := by
    have heq : (∑ m ∈ Finset.Icc 1 x, wI_j m) =
        Sb b * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [wI_j]; split_ifs <;> ring
    rw [heq]; exact hx_sd x hx_sd' j hj hwin
  have htri1 := abs_add_le (Δ x) ((∑ m ∈ Finset.Icc 1 (shiftNat b x), wI_j m) - (∑ m ∈ Finset.Icc 1 x, wI_j m))
  have htri2 := abs_add_le
    ((∑ k ∈ Finset.Icc 1 x, wP_j k) - (∑ m ∈ Finset.Icc 1 x, wI_j m))
    ((∑ m ∈ Finset.Icc 1 x, wI_j m) - M_int)
  dsimp only [Δ] at htri1 hΔx
  rw [sub_add_sub_cancel] at htri1 htri2
  have hεM_nn : 0 ≤ ε₁ * M_int := mul_nonneg hε₁.le hM_int_pos.le
  have hfinal_w : |(∑ k ∈ Finset.Icc 1 x, wP_j k) - M_int| ≤ ε₁ * M_int := by
    linarith only [htri1, htri2, hΔx, hηx_le, hMlo_bdry_le, hbdry_diff, hSD_x, hεM_nn]
  exact hfinal_w

private lemma choose_le_pow (n m : ℕ) : Nat.choose n m ≤ n ^ m := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n m
  calc Nat.choose n m
      ≤ Nat.factorial m * Nat.choose n m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
    _ = Nat.descFactorial n m := h1.symm
    _ ≤ n ^ m := Nat.descFactorial_le_pow n m

set_option maxHeartbeats 800000 in
private lemma assemble_unit_circle_dyadic_bound (b : ℤ) (hb : b ≠ 0) (flat : Bool)
    (hT1 : ∀ (k : ℕ), 1 ≤ k → ∀ (A_tot : ℝ), 1 ≤ A_tot →
      ∃ x₀ : ℕ, 16 ≤ x₀ ∧ Int.natAbs b < x₀ ∧
        ∀ x : ℕ, x₀ ≤ x → ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
        ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
          ‖vaughanT1 x (Int.natAbs b) (fun n => F_J flat x (Int.natAbs b) k J z_c (shiftNat b n)) -
            ∑ m ∈ (shiftIoc b x).filter (fun m => Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ))),
              (S0 (Int.natAbs b * m) : ℂ) * F_J flat x (Int.natAbs b) k J z_c m‖ ≤
            (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot)
    (hT2 : ∀ (k : ℕ), 1 ≤ k → ∀ (A_tot : ℝ), 1 ≤ A_tot →
      ∃ x₀ : ℕ, 16 ≤ x₀ ∧ Int.natAbs b < x₀ ∧
        ∀ x : ℕ, x₀ ≤ x → ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
        ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
          ‖vaughanT2 x (Int.natAbs b) (fun n => F_J flat x (Int.natAbs b) k J z_c (shiftNat b n))‖ ≤
            (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot) :
    ∃ C_circ : ℝ, 0 ≤ C_circ ∧ ∃ u₀ : ℕ, 16 ≤ u₀ ∧ Int.natAbs b < u₀ ∧
      ∀ u : ℕ, u₀ ≤ u → ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖(∑ n ∈ Finset.Ioc u (2 * u),
            (if flat then if Squarefree (shiftNat b n) then (1 : ℂ) else 0 else 1) *
              z ^ ArithmeticFunction.cardFactors (shiftNat b n) *
              (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (Sb b : ℂ) * (∑ m ∈ shiftIoc b u,
            (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m)‖ ≤
          C_circ * (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 := by
  let h := Int.natAbs b
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
  have hSb_pos : 0 < Sb b := Sb_pos b
  rcases typeII_signed_bound b hb flat 10 (by norm_num) with ⟨k, hk1, x_II, hx_II16, hx_IIh, hII⟩
  rcases hT1 k hk1 10 (by norm_num) with ⟨x_T1, _, _, hT1'⟩
  rcases hT2 k hk1 10 (by norm_num) with ⟨x_T2, _, _, hT2'⟩
  rcases atypical_prime_dyadic_bound b hb k with ⟨x_ap, _, _, hap⟩
  rcases atypical_int_dyadic_bound b hb k with ⟨x_ai, _, _, hai⟩
  have hL_top : Filter.Tendsto (fun u : ℕ => Real.log (u : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2_top : Filter.Tendsto (fun u : ℕ => Real.log (Real.log (u : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hev_L2 : ∀ᶠ u : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.log (Real.log (u : ℝ)) :=
    hL2_top.eventually_ge_atTop 2
  have hev_q1n : ∀ᶠ u : ℕ in Filter.atTop, (Real.log (u : ℝ)) ^ (3 / 10 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (u : ℝ) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)).comp hL_top
    refine (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and (hL_top.eventually_gt_atTop 1) |>.mono fun u ⟨hu1, hu2⟩ => ?_
    dsimp only [Function.comp_apply] at hu1
    have hmul : (Real.log (u : ℝ)) ^ (3 / 10 : ℝ) = (Real.log (u : ℝ)) ^ (-(7 / 10 : ℝ)) * Real.log (u : ℝ) := by
      conv_rhs => rhs; rw [← Real.rpow_one (Real.log (u : ℝ))]
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [hmul]; exact mul_le_mul_of_nonneg_right hu1.le (by linarith)
  have hev_rough : ∀ᶠ u : ℕ in Filter.atTop,
      2 * ((Real.sqrt (u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) * (Real.log (u : ℝ)) ^ 10 / (u : ℝ) < 1 := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (12 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.const_mul 20).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    have hlim : Filter.Tendsto
        (fun u : ℕ => 2 * ((Real.sqrt (u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) * (Real.log (u : ℝ)) ^ 10 / (u : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [Filter.eventually_ge_atTop 16] with u hu
      have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      have hL1 : (2 : ℝ) ≤ Real.log (u : ℝ) := by
        have h16 : (Real.exp 2 : ℝ) ≤ (u : ℝ) := by
          have : Real.exp 2 < 9 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          linarith [show (16 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu]
        have := Real.log_le_log (Real.exp_pos 2) h16; rwa [Real.log_exp] at this
      have hsq_eq : Real.sqrt (u : ℝ) = (u : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (u : ℝ)
      have hsq1 : (1 : ℝ) ≤ (u : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ u by omega)) (by norm_num)
      have hL2u : Real.log ((2 * u : ℕ) : ℝ) ≤ 2 * Real.log (u : ℝ) := by
        push_cast; rw [Real.log_mul (by norm_num) hupos.ne']
        linarith [Real.log_two_lt_d9, hL1]
      have hdiv : (u : ℝ) ^ (1 / 2 : ℝ) / (u : ℝ) = 1 / (u : ℝ) ^ (1 / 2 : ℝ) := by
        have hsplit : (u : ℝ) = (u : ℝ) ^ (1 / 2 : ℝ) * (u : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hupos]; norm_num
        conv_lhs => rhs; rw [hsplit]
        field_simp [(Real.rpow_pos_of_pos hupos _).ne']
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Function.comp_apply]
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1' : Real.sqrt (u : ℝ) + 4 * Real.log (u : ℝ) ≤ 5 * (u : ℝ) ^ (1 / 2 : ℝ) * Real.log (u : ℝ) := by
        rw [hsq_eq]; nlinarith [hL1, hsq1]
      have hnum : 2 * ((Real.sqrt (u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) * (Real.log (u : ℝ)) ^ 10 ≤
          20 * (u : ℝ) ^ (1 / 2 : ℝ) * (Real.log (u : ℝ)) ^ 12 := by
        have hm1 := mul_le_mul h1' hL2u (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * u by omega))) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2)) (pow_nonneg (show 0 ≤ Real.log (u : ℝ) by linarith) 10)
        exact hm2.trans_eq (by ring)
      calc _ ≤ (20 * (u : ℝ) ^ (1 / 2 : ℝ) * (Real.log (u : ℝ)) ^ 12) / (u : ℝ) :=
            div_le_div_of_nonneg_right hnum hupos.le
        _ = 20 * ((Real.log (u : ℝ)) ^ 12 / (u : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [show 20 * (u : ℝ) ^ (1 / 2 : ℝ) * (Real.log (u : ℝ)) ^ 12 / (u : ℝ) =
              20 * ((u : ℝ) ^ (1 / 2 : ℝ) / (u : ℝ)) * (Real.log (u : ℝ)) ^ 12 by ring, hdiv]; ring
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  have hev_pow : ∀ᶠ u : ℕ in Filter.atTop,
      4 * (Real.log (Real.log (u : ℝ))) ^ (3 * k + 2) / (Real.log (u : ℝ)) ^ 10 < 1 := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop ((3 * k + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 10)).tendsto_div_nhds_zero.const_mul 4).comp hL_top
    rw [mul_zero] at h1
    refine (h1.eventually (gt_mem_nhds zero_lt_one)).mono fun u hu => ?_
    dsimp only [Function.comp_apply] at hu
    rw [Real.rpow_natCast, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hu
    simpa [mul_div_assoc] using hu
  let hbase_u0 : ℕ := max (max (max x_II x_T1) (max x_T2 x_ap)) (max x_ai (max 16 (h + 1)))
  have hall := ((((hev_L2.and hev_q1n).and hev_rough).and hev_pow).and (Filter.eventually_ge_atTop hbase_u0))
  rcases Filter.eventually_atTop.mp hall with ⟨u₀, hu₀⟩
  refine ⟨2 + Sb b, by positivity, max u₀ hbase_u0,
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _),
    by
      have h1' : h + 1 ≤ max u₀ hbase_u0 :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
      omega, ?_⟩
  intro u hu z hz
  rcases hu₀ u (le_trans (le_max_left _ _) hu) with ⟨⟨⟨⟨hL2_ge2, hq1n_exp⟩, hrough_lt⟩, hpow_lt⟩, hubase⟩
  have hu_II : x_II ≤ u := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hubase
  have hu_T1 : x_T1 ≤ u := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hubase
  have hu_T2 : x_T2 ≤ u := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hubase
  have hu_ap : x_ap ≤ u := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hubase
  have hu_ai : x_ai ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hubase
  have hu16 : 16 ≤ u := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hubase
  have huh : h < u := by
    have : h + 1 ≤ u := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hubase
    omega
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hLpos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  -- Rewrite LHS prime sum in terms of multWeight
  have hP_eq : (∑ n ∈ Finset.Ioc u (2 * u),
      (if flat then if Squarefree (shiftNat b n) then (1 : ℂ) else 0 else 1) *
        z ^ ArithmeticFunction.cardFactors (shiftNat b n) *
        (ArithmeticFunction.vonMangoldt n : ℂ)) =
      ∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * multWeight flat z (shiftNat b n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold multWeight; cases flat <;> by_cases hsq : Squarefree (shiftNat b n) <;> simp [hsq] <;> ring
  -- Rewrite RHS integer sum in terms of S0 * multWeight
  have hI_eq : (Sb b : ℂ) * (∑ m ∈ shiftIoc b u, (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m) =
      ∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
        (S0 (h * m) : ℂ) * multWeight flat z m := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    unfold shiftIoc at hm; rw [Finset.mem_Ioc] at hm
    have hm_ne : m ≠ 0 := by have := shiftNat_pos_of_gt huh; omega
    have hfac := S0_filter_mul_multWeight_eq hb flat z hm_ne
    dsimp only [h]
    rw [show (if Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ)) then (S0 (Int.natAbs b * m) : ℂ) * multWeight flat z m else 0) =
      (if Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ)) then (S0 (Int.natAbs b * m) : ℂ) else 0) * multWeight flat z m by
        split_ifs <;> ring]
    rw [hfac]; ring
  rw [hP_eq, hI_eq]
  -- Split both sums into typical (`qhl`) and atypical (`¬ qhl`) parts
  let P_typ : ℂ := ∑ n ∈ Finset.Ioc u (2 * u),
    (ArithmeticFunction.vonMangoldt n : ℂ) * (if GoldbachTypeI.qhl u h k (shiftNat b n) then multWeight flat z (shiftNat b n) else 0)
  let P_atyp : ℂ := ∑ n ∈ Finset.Ioc u (2 * u),
    (ArithmeticFunction.vonMangoldt n : ℂ) * (if ¬ GoldbachTypeI.qhl u h k (shiftNat b n) then multWeight flat z (shiftNat b n) else 0)
  let I_typ : ℂ := ∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
    (S0 (h * m) : ℂ) * (if GoldbachTypeI.qhl u h k m then multWeight flat z m else 0)
  let I_atyp : ℂ := ∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
    (S0 (h * m) : ℂ) * (if ¬ GoldbachTypeI.qhl u h k m then multWeight flat z m else 0)
  have hsplit_P : (∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * multWeight flat z (shiftNat b n)) =
      P_typ + P_atyp := by
    dsimp only [P_typ, P_atyp]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hq : GoldbachTypeI.qhl u h k (shiftNat b n) <;> simp [hq]
  have hsplit_I : (∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
      (S0 (h * m) : ℂ) * multWeight flat z m) = I_typ + I_atyp := by
    dsimp only [I_typ, I_atyp]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hq : GoldbachTypeI.qhl u h k m <;> simp [hq]
  -- Bound atypical prime part
  have hPatyp_bd : ‖P_atyp‖ ≤ (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 := by
    calc ‖P_atyp‖
        ≤ ∑ n ∈ Finset.Ioc u (2 * u),
            ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (if ¬ GoldbachTypeI.qhl u h k (shiftNat b n) then multWeight flat z (shiftNat b n) else 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc u (2 * u), if ¬ GoldbachTypeI.qhl u h k (shiftNat b n) then ArithmeticFunction.vonMangoldt n else 0 := by
          refine Finset.sum_le_sum fun n _ => ?_
          by_cases hq : GoldbachTypeI.qhl u h k (shiftNat b n)
          · simp [hq]
          · simp only [hq, not_false_eq_true, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_multWeight_le_one hz _)
      _ ≤ (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 := hap u hu_ap
  -- Bound atypical integer part
  have hIatyp_bd : ‖I_atyp‖ ≤ Sb b * ((u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2) := by
    have hI_rw : I_atyp = ∑ m ∈ shiftIoc b u,
        if ¬ GoldbachTypeI.qhl u h k m then
          (Sb b : ℂ) * (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m else 0 := by
      dsimp only [I_atyp]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      unfold shiftIoc at hm; rw [Finset.mem_Ioc] at hm
      have hm_ne : m ≠ 0 := by have := shiftNat_pos_of_gt huh; omega
      by_cases hq : GoldbachTypeI.qhl u h k m
      · simp [hq]
      · simp only [hq, not_false_eq_true, ↓reduceIte]
        have hfac := S0_filter_mul_multWeight_eq hb flat z hm_ne
        dsimp only [h]
        rw [show (if Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ)) then (S0 (Int.natAbs b * m) : ℂ) * multWeight flat z m else 0) =
          (if Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ)) then (S0 (Int.natAbs b * m) : ℂ) else 0) * multWeight flat z m by
            split_ifs <;> ring, hfac]
    rw [hI_rw]
    calc ‖∑ m ∈ shiftIoc b u, if ¬ GoldbachTypeI.qhl u h k m then (Sb b : ℂ) * (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m else 0‖
        ≤ ∑ m ∈ shiftIoc b u, ‖if ¬ GoldbachTypeI.qhl u h k m then (Sb b : ℂ) * (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ shiftIoc b u, Sb b * (if ¬ GoldbachTypeI.qhl u h k m then rfun b m else 0) := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases hq : GoldbachTypeI.qhl u h k m
          · simp [hq]
          · simp only [hq, not_false_eq_true, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hSb_pos.le, abs_of_nonneg (rWeight_nonneg flat b m), norm_pow]
            calc Sb b * rWeight flat b m * ‖z‖ ^ ArithmeticFunction.cardFactors m
                ≤ Sb b * rWeight flat b m * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (mul_nonneg hSb_pos.le (rWeight_nonneg flat b m))
              _ = Sb b * rWeight flat b m := mul_one _
              _ ≤ Sb b * rfun b m := mul_le_mul_of_nonneg_left (rWeight_le_rfun flat b m) hSb_pos.le
      _ = Sb b * ∑ m ∈ shiftIoc b u, if ¬ GoldbachTypeI.qhl u h k m then rfun b m else 0 := (Finset.mul_sum _ _ _).symm
      _ ≤ Sb b * ((u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2) := mul_le_mul_of_nonneg_left (hai u hu_ai) hSb_pos.le
  -- Bound typical part via sum over J ∈ powersetCard (3*k)
  let JS := (Finset.range (GoldbachTypeI.q6j u)).powersetCard (3 * k)
  have htyp_eq : P_typ - I_typ =
      ∑ J ∈ JS,
        ((∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J flat u h k J z (shiftNat b n)) -
         (∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
            (S0 (h * m) : ℂ) * F_J flat u h k J z m)) := by
    have hP_typ_eq : P_typ = ∑ J ∈ JS, ∑ n ∈ Finset.Ioc u (2 * u),
        (ArithmeticFunction.vonMangoldt n : ℂ) * F_J flat u h k J z (shiftNat b n) := by
      dsimp only [P_typ, JS]
      simp_rw [← sum_F_J_eq_typical flat u h k z, Finset.mul_sum]
      exact Finset.sum_comm
    have hI_typ_eq : I_typ = ∑ J ∈ JS, ∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
        (S0 (h * m) : ℂ) * F_J flat u h k J z m := by
      dsimp only [I_typ, JS]
      simp_rw [← sum_F_J_eq_typical flat u h k z, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hP_typ_eq, hI_typ_eq, Finset.sum_sub_distrib]
  have hJ_bd : ∀ J ∈ JS,
      ‖(∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J flat u h k J z (shiftNat b n)) -
       (∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
          (S0 (h * m) : ℂ) * F_J flat u h k J z m)‖ ≤ 4 * ((u : ℝ) / (Real.log (u : ℝ)) ^ 10) := by
    intro J hJ
    let W : ℕ → ℂ := fun n => F_J flat u h k J z (shiftNat b n)
    have hW1 : ∀ n, ‖W n‖ ≤ 1 := fun n => norm_F_J_le_one hz _
    have hrough_bd : ‖(∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) -
        (∑ n ∈ Finset.Ioc u (2 * u),
          ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n u) h n : ℝ) : ℂ) * W n)‖ ≤
        (u : ℝ) / (Real.log (u : ℝ)) ^ 10 := by
      have hh2 : h ≤ u ^ 2 := by nlinarith
      have h1' := norm_sum_vonMangoldt_sub_rough_le hu16 hh1 hh2 W hW1
      have hq1n_le_sq : (GoldbachTypeI.q1n u : ℝ) ≤ Real.sqrt (u : ℝ) := by
        unfold GoldbachTypeI.q1n
        have hfl := Nat.floor_le (Real.exp_nonneg ((Real.log (u : ℝ)) ^ (3 / 10 : ℝ)))
        have hexp : Real.exp ((Real.log (u : ℝ)) ^ (3 / 10 : ℝ)) ≤ Real.sqrt (u : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hupos]
          exact Real.exp_le_exp.mpr (by linarith only [hq1n_exp])
        exact hfl.trans hexp
      have h2' : 2 * (((GoldbachTypeI.q1n u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) ≤
          2 * ((Real.sqrt (u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) := by
        have hL2_nn : 0 ≤ Real.log ((2 * u : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * u by omega))
        nlinarith only [hq1n_le_sq, hL2_nn]
      have h3' : 2 * ((Real.sqrt (u : ℝ) + 4 * Real.log (u : ℝ)) * Real.log ((2 * u : ℕ) : ℝ)) ≤
          (u : ℝ) / (Real.log (u : ℝ)) ^ 10 := by
        rw [le_div_iff₀ (pow_pos hLpos 10)]
        exact ((div_lt_iff₀ hupos).mp hrough_lt).le.trans (by linarith only [hupos])
      exact h1'.trans (h2'.trans h3')
    have hvaugh := vaughan_rough_decomp_complex hu16 (h := h) W
    have h1 := hT1' u hu_T1 z hz J hJ
    have h2 := hT2' u hu_T2 z hz J hJ
    have h3 := hII u hu_II z hz J hJ
    have hrp10 : (Real.log (u : ℝ)) ^ (10 : ℝ) = (Real.log (u : ℝ)) ^ 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrp10] at h1 h2 h3
    set R := ∑ n ∈ Finset.Ioc u (2 * u),
      ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n u) h n : ℝ) : ℂ) * W n
    set Msum := ∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
      (S0 (h * m) : ℂ) * F_J flat u h k J z m
    have hdecomp : (∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) - Msum =
        ((∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) - R) +
        (vaughanT1 u h W - Msum) - vaughanT2 u h W + vaughanTypeII u h W := by
      rw [hvaugh]; ring
    rw [hdecomp]
    have htri1 := norm_add_le
      (((∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) - R) +
        (vaughanT1 u h W - Msum) - vaughanT2 u h W) (vaughanTypeII u h W)
    have htri2 := norm_sub_le
      (((∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) - R) +
        (vaughanT1 u h W - Msum)) (vaughanT2 u h W)
    have htri3 := norm_add_le
      ((∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) - R)
      (vaughanT1 u h W - Msum)
    linarith only [htri1, htri2, htri3, hrough_bd, h1, h2, h3]
  have htyp_bd : ‖P_typ - I_typ‖ ≤ (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 := by
    rw [htyp_eq]
    have hcard_le : (JS.card : ℝ) ≤ (Real.log (Real.log (u : ℝ))) ^ (3 * k) := by
      have h1' : JS.card = Nat.choose (GoldbachTypeI.q6j u) (3 * k) := by
        dsimp only [JS]; rw [Finset.card_powersetCard, Finset.card_range]
      have h2' : Nat.choose (GoldbachTypeI.q6j u) (3 * k) ≤ (GoldbachTypeI.q6j u) ^ (3 * k) := choose_le_pow _ _
      have hq6j_le : (GoldbachTypeI.q6j u : ℝ) ≤ Real.log (Real.log (u : ℝ)) := by
        unfold GoldbachTypeI.q6j
        have hfl := Nat.floor_le (show (0 : ℝ) ≤ (1 / 10 : ℝ) * Real.log (Real.log (u : ℝ)) / Real.log 2 by
          have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          positivity)
        have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : (1 / 10 : ℝ) * Real.log (Real.log (u : ℝ)) / Real.log 2 ≤ Real.log (Real.log (u : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith only [hl2, hL2_ge2]
        exact hfl.trans hdiv
      calc (JS.card : ℝ) ≤ ((GoldbachTypeI.q6j u : ℝ)) ^ (3 * k) := by
            rw [h1']; exact_mod_cast h2'
        _ ≤ (Real.log (Real.log (u : ℝ))) ^ (3 * k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hq6j_le _
    calc ‖∑ J ∈ JS,
            ((∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J flat u h k J z (shiftNat b n)) -
             (∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
                (S0 (h * m) : ℂ) * F_J flat u h k J z m))‖
        ≤ ∑ J ∈ JS,
            ‖(∑ n ∈ Finset.Ioc u (2 * u), (ArithmeticFunction.vonMangoldt n : ℂ) * F_J flat u h k J z (shiftNat b n)) -
             (∑ m ∈ (shiftIoc b u).filter (fun m => Nat.Coprime m h ∧ Even (b * (m : ℤ))),
                (S0 (h * m) : ℂ) * F_J flat u h k J z m)‖ := norm_sum_le _ _
      _ ≤ ∑ _J ∈ JS, 4 * ((u : ℝ) / (Real.log (u : ℝ)) ^ 10) := Finset.sum_le_sum hJ_bd
      _ = (JS.card : ℝ) * (4 * ((u : ℝ) / (Real.log (u : ℝ)) ^ 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log (Real.log (u : ℝ))) ^ (3 * k) * (4 * ((u : ℝ) / (Real.log (u : ℝ)) ^ 10)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (4 * (Real.log (Real.log (u : ℝ))) ^ (3 * k + 2) / (Real.log (u : ℝ)) ^ 10) *
            ((u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2) := by
          have hL2_ne : Real.log (Real.log (u : ℝ)) ≠ 0 := by linarith only [hL2_ge2]
          rw [pow_add]; field_simp [hL2_ne, (pow_pos hLpos 10).ne']
      _ ≤ 1 * ((u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_lt.le (by positivity)
      _ = (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 := one_mul _
  -- Combine typical + atypical prime + atypical int
  rw [hsplit_P, hsplit_I]
  have hrearr : (P_typ + P_atyp) - (I_typ + I_atyp) = (P_typ - I_typ) + (P_atyp - I_atyp) := by ring
  rw [hrearr]
  have htri1 := norm_add_le (P_typ - I_typ) (P_atyp - I_atyp)
  have htri2 := norm_sub_le P_atyp I_atyp
  have heq_rhs : (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 +
      (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 +
      Sb b * ((u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2) =
      (2 + Sb b) * (u : ℝ) / (Real.log (Real.log (u : ℝ))) ^ 2 := by ring
  linarith only [htri1, htri2, htyp_bd, hPatyp_bd, hIatyp_bd, heq_rhs]

lemma window_poisson_of_type1
    (hT1 : ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (k : ℕ), 1 ≤ k → ∀ (A_tot : ℝ), 1 ≤ A_tot →
      ∃ x₀ : ℕ, 16 ≤ x₀ ∧ Int.natAbs b < x₀ ∧
        ∀ x : ℕ, x₀ ≤ x → ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
        ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
          ‖vaughanT1 x (Int.natAbs b) (fun n => F_J flat x (Int.natAbs b) k J z_c (shiftNat b n)) -
            ∑ m ∈ (shiftIoc b x).filter (fun m => Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ))),
              (S0 (Int.natAbs b * m) : ℂ) * F_J flat x (Int.natAbs b) k J z_c m‖ ≤
            (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot)
    (hT2 : ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (k : ℕ), 1 ≤ k → ∀ (A_tot : ℝ), 1 ≤ A_tot →
      ∃ x₀ : ℕ, 16 ≤ x₀ ∧ Int.natAbs b < x₀ ∧
        ∀ x : ℕ, x₀ ≤ x → ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
        ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
          ‖vaughanT2 x (Int.natAbs b) (fun n => F_J flat x (Int.natAbs b) k J z_c (shiftNat b n))‖ ≤
            (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot)
    (hSD : ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (K : ℝ), 0 < K → ∀ (ε : ℝ), 0 < ε →
      ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
        |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
        let L2 : ℝ := Real.log (Real.log (x : ℝ))
        let r' : ℕ := j - 1 - varpi b
        let M_int : ℝ := (if flat then flatConst b else 1) * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
        |Sb b * (∑ m ∈ Finset.Icc 1 x, if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) - M_int| ≤
          ε * M_int) :
    (by
      classical
      exact
        let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
        let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
        let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
        let pi : ℕ → ℕ := fun x => ((Finset.range (x+1)).filter Nat.Prime).card
        ∀ b : ℤ, b ≠ 0 →
          ∃ c : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)), ((1 : ℝ) - 1/((p:ℝ)*((p:ℝ)-1)))) Filter.atTop (nhds c) ∧
            ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
              |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x:ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x:ℝ))) →
              let L2 : ℝ := Real.log (Real.log (x:ℝ))
              let r' : ℕ := j - 1 - varpi b
              let M : ℝ := (pi x : ℝ) * Real.exp (-L2) * L2^(r') / ((Nat.factorial r' : ℝ))
              |(pib b j x : ℝ) - M| ≤ ε * M ∧ |(pibb b j x : ℝ) - c * M| ≤ ε * c * M) := by
  classical
  dsimp only
  intro b hb
  refine ⟨flatConst b, flatConst_tendsto b, ?_⟩
  intro K hK ε hε
  have hcirc_f := assemble_unit_circle_dyadic_bound b hb false (hT1 b hb false) (hT2 b hb false)
  have hcirc_t := assemble_unit_circle_dyadic_bound b hb true (hT1 b hb true) (hT2 b hb true)
  have hVM_f : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let M_int : ℝ := (1 : ℝ) * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |(∑ n ∈ Finset.Icc 1 x,
          if (if false then Squarefree (shiftNat b n) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b n) = j
          then ArithmeticFunction.vonMangoldt n else 0) - M_int| ≤ ε₁ * M_int := by
    intro ε₁ hε₁
    refine dyadic_to_full_window_asymp b hb false 1 zero_lt_one K hK ε₁ hε₁ hcirc_f ?_
    simpa only [Bool.false_eq_true, ↓reduceIte] using hSD b hb false K hK (ε₁ / 2) (by linarith)
  have hVM_t : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let M_int : ℝ := flatConst b * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |(∑ n ∈ Finset.Icc 1 x,
          if (if true then Squarefree (shiftNat b n) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b n) = j
          then ArithmeticFunction.vonMangoldt n else 0) - M_int| ≤ ε₁ * M_int := by
    intro ε₁ hε₁
    refine dyadic_to_full_window_asymp b hb true (flatConst b) (flatConst_pos b) K hK ε₁ hε₁ hcirc_t ?_
    simpa only [↓reduceIte] using hSD b hb true K hK (ε₁ / 2) (by linarith)
  rcases vonMangoldt_window_to_prime_count b false 1 zero_lt_one K hK ε hε hVM_f with ⟨x₀f, hx₀f⟩
  rcases vonMangoldt_window_to_prime_count b true (flatConst b) (flatConst_pos b) K hK ε hε hVM_t with ⟨x₀t, hx₀t⟩
  refine ⟨max x₀f x₀t, fun x hx j hj hwin => ?_⟩
  have h1 := hx₀f x (le_trans (le_max_left _ _) hx) j hj hwin
  have h2 := hx₀t x (le_trans (le_max_right _ _) hx) j hj hwin
  dsimp only at h1 h2 ⊢
  constructor
  · have hcnt : ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card =
        ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ (if false then Squarefree (shiftNat b p) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j)).card := by
      apply congrArg Finset.card; ext p; simp [shiftNat]
    have hMeq : (1 : ℝ) * (KcOmegaWindowPoisson.pi x : ℝ) * Real.exp (-Real.log (Real.log (x : ℝ))) *
          Real.log (Real.log (x : ℝ)) ^ (j - 1 - varpi b) / ((j - 1 - varpi b).factorial : ℝ) =
        ((((Finset.range (x + 1)).filter Nat.Prime).card : ℕ) : ℝ) * Real.exp (-Real.log (Real.log (x : ℝ))) *
          Real.log (Real.log (x : ℝ)) ^ (j - 1 - (if Even b then 0 else 1)) / ((j - 1 - (if Even b then 0 else 1)).factorial : ℝ) := by
      unfold KcOmegaWindowPoisson.pi varpi; ring
    rw [hcnt, ← hMeq]; exact h1
  · have hcnt : ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p : ℤ) - b)) ∧ (Int.natAbs ((p : ℤ) - b)).primeFactors.card = j)).card =
        ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ (if true then Squarefree (shiftNat b p) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j)).card := by
      congr 1; ext p
      simp only [Finset.mem_filter, ↓reduceIte, shiftNat]
      constructor
      · rintro ⟨hr, hp, hsq, hj'⟩
        exact ⟨hr, hp, hsq, by rwa [cardFactors_eq_primeFactors_card_of_sqf hsq]⟩
      · rintro ⟨hr, hp, hsq, hj'⟩
        exact ⟨hr, hp, hsq, by rwa [← cardFactors_eq_primeFactors_card_of_sqf hsq]⟩
    have hMeq : flatConst b * (KcOmegaWindowPoisson.pi x : ℝ) * Real.exp (-Real.log (Real.log (x : ℝ))) *
          Real.log (Real.log (x : ℝ)) ^ (j - 1 - varpi b) / ((j - 1 - varpi b).factorial : ℝ) =
        flatConst b * ((((Finset.range (x + 1)).filter Nat.Prime).card : ℕ) : ℝ) * Real.exp (-Real.log (Real.log (x : ℝ))) *
          Real.log (Real.log (x : ℝ)) ^ (j - 1 - (if Even b then 0 else 1)) / ((j - 1 - (if Even b then 0 else 1)).factorial : ℝ) := by
      unfold KcOmegaWindowPoisson.pi varpi; ring
    have hMeq2 : flatConst b * ((((Finset.range (x + 1)).filter Nat.Prime).card : ℕ) : ℝ) * Real.exp (-Real.log (Real.log (x : ℝ))) *
          Real.log (Real.log (x : ℝ)) ^ (j - 1 - (if Even b then 0 else 1)) / ((j - 1 - (if Even b then 0 else 1)).factorial : ℝ) =
        flatConst b * (((((Finset.range (x + 1)).filter Nat.Prime).card : ℕ) : ℝ) * Real.exp (-Real.log (Real.log (x : ℝ))) *
          Real.log (Real.log (x : ℝ)) ^ (j - 1 - (if Even b then 0 else 1)) / ((j - 1 - (if Even b then 0 else 1)).factorial : ℝ)) := by
      ring
    rw [hcnt, mul_assoc ε, ← hMeq2, ← hMeq]
    exact h2

end

end KcOmegaWindowPoissonTop

theorem Conjectures.Goldbach.KcOmegaWindowPoisson : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun x => ((Finset.range (x+1)).filter Nat.Prime).card
    ∀ b : ℤ, b ≠ 0 →
      ∃ c : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)), ((1 : ℝ) - 1/((p:ℝ)*((p:ℝ)-1)))) Filter.atTop (nhds c) ∧
        ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
          |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x:ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x:ℝ))) →
          let L2 : ℝ := Real.log (Real.log (x:ℝ))
          let r' : ℕ := j - 1 - varpi b
          let M : ℝ := (pi x : ℝ) * Real.exp (-L2) * L2^(r') / ((Nat.factorial r' : ℝ))
          |(pib b j x : ℝ) - M| ≤ ε * M ∧ |(pibb b j x : ℝ) - c * M| ≤ ε * c * M) := by
  exact KcOmegaWindowPoissonTop.window_poisson_of_type1
    KcOmegaWindowPoisson.typeI_T1_signed_asymp
    KcOmegaWindowPoisson.typeI_T2_signed_bound
    (fun b hb flat K hK ε hε =>
      let ⟨x₀, _, hx₀⟩ := KcOmegaWindowPoisson.selberg_delange_unit_circle_coeff_asymp b hb flat K hK ε hε
      ⟨x₀, hx₀⟩)

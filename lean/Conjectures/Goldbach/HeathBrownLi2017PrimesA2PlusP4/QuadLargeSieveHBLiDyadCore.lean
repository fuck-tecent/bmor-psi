import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLiBootstrapCore

/-!
# Heath-Brown (1995) Quadratic Large Sieve: Trilinear `C^2` Separation & Dyadic Partition Engine

This module provides the shared infrastructure for all three Heath-Brown (1995) bootstrap error
slices (`M₃` tail, `M₃` remainder, `M₄` remainder):
- `trilinear_separate_C2`: 1D Fourier separation for `z`-indexed `C^2([0, 2])` families
- `oddSqfDyad`, `dyadic_Icc_partition`, `dyadic_tail_tsum_partition`
- `quadSieveBound_symm_two` and `quadSieveBound_IH_symm`: symmetric inductive hypothesis
- `coprime_bilinear_div_bound`: factored coprime bilinear bound on `u₁ = e₁ v₁, u₂ = e₂ v₂`
- `sqrt_prod_four_terms` and `heath_brown_rpow_bounds`: exact Heath-Brown exponent algebra
- `divisors_trilinear_C2_dyadic_bound`: universal dyadic-divisor + `C^2` Fourier separation engine
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 0: Trilinear `C^2([0, 2])` Fourier separation -/

private lemma trilinear_periodic_C2_fourierCoeff_nz
    {G G' G'' : ℝ → ℝ} {B : ℝ}
    (hG02 : G 0 = G 2) (hG'02 : G' 0 = G' 2)
    (hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G (G' t) t)
    (hG'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G' (G'' t) t)
    (hG''_cont : ContinuousOn G'' (Set.Icc (0 : ℝ) 2))
    (hG''_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G'' t| ≤ 2 * B)
    (n : ℤ) (hn : n ≠ 0) :
    ‖(1 / 2 : ℂ) * ∫ t in (0 : ℝ)..2,
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) * (G t : ℂ)‖ ≤
      (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
  have hG'_cont : ContinuousOn G' (Set.Icc (0 : ℝ) 2) :=
    fun t ht => (hG'_deriv t ht).continuousAt.continuousWithinAt
  set ω : ℂ := -(Real.pi : ℂ) * Complex.I * (n : ℂ)
  have hω_ne : ω ≠ 0 := by
    dsimp only [ω]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero)
      (by exact_mod_cast hn)
  have he2 : Complex.exp (ω * (2 : ℂ)) = 1 := by
    dsimp only [ω]
    have harg : -(Real.pi : ℂ) * Complex.I * (n : ℂ) * 2 = ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hE_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω) (Complex.exp (ω * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) ω t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ω
    convert (h1.cexp).div_const ω using 1
    field_simp [hω_ne]
  have hG_C_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ => (G x : ℂ)) (G' t : ℂ) t := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hG_deriv t ht)
  have hG'_C_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ => (G' x : ℂ)) (G'' t : ℂ) t := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hG'_deriv t ht)
  have hint_E : IntervalIntegrable (fun x : ℝ => Complex.exp (ω * (x : ℂ))) volume 0 2 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 2
  have hint_G' : IntervalIntegrable (fun x : ℝ => (G' x : ℂ)) volume 0 2 :=
    (Complex.continuous_ofReal.comp_continuousOn hG'_cont).intervalIntegrable_of_Icc (by norm_num)
  have hint_G'' : IntervalIntegrable (fun x : ℝ => (G'' x : ℂ)) volume 0 2 :=
    (Complex.continuous_ofReal.comp_continuousOn hG''_cont).intervalIntegrable_of_Icc (by norm_num)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hG_C_deriv (fun t _ => hE_deriv t) hint_G' hint_E
  simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero, he2] at hibp1
  have hbd1 : (G 2 : ℂ) * (1 / ω) - (G 0 : ℂ) * (1 / ω) = 0 := by rw [hG02, sub_self]
  rw [hbd1, zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hG'_C_deriv (fun t _ => hE_deriv t) hint_G'' hint_E
  simp only [Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero, he2] at hibp2
  have hbd2 : (G' 2 : ℂ) * (1 / ω) - (G' 0 : ℂ) * (1 / ω) = 0 := by rw [hG'02, sub_self]
  rw [hbd2, zero_sub] at hibp2
  have hpull1 : (∫ x in (0 : ℝ)..2, (G' x : ℂ) * (Complex.exp (ω * (x : ℂ)) / ω)) =
      (1 / ω) * ∫ x in (0 : ℝ)..2, (G' x : ℂ) * Complex.exp (ω * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => by ring)
  have hpull2 : (∫ x in (0 : ℝ)..2, (G'' x : ℂ) * (Complex.exp (ω * (x : ℂ)) / ω)) =
      (1 / ω) * ∫ x in (0 : ℝ)..2, (G'' x : ℂ) * Complex.exp (ω * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x _ => by ring)
  have hcomm : (∫ t in (0 : ℝ)..2, Complex.exp (ω * (t : ℂ)) * (G t : ℂ)) =
      ∫ t in (0 : ℝ)..2, (G t : ℂ) * Complex.exp (ω * (t : ℂ)) :=
    intervalIntegral.integral_congr (fun t _ => mul_comm _ _)
  rw [hcomm, hibp1, hpull1, hibp2, hpull2]
  have hnorm_w : ‖ω‖ = Real.pi * |(n : ℝ)| := by
    dsimp only [ω]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_intCast]
  have hint_norm : ‖∫ x in (0 : ℝ)..2, (G'' x : ℂ) * Complex.exp (ω * (x : ℂ))‖ ≤ 4 * B := by
    calc _ ≤ ∫ x in (0 : ℝ)..2, ‖(G'' x : ℂ) * Complex.exp (ω * (x : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _ in (0 : ℝ)..2, (2 * B : ℝ) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (((Complex.continuous_ofReal.comp_continuousOn hG''_cont).mul
              (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).norm).intervalIntegrable_of_Icc
              (by norm_num)
          · exact intervalIntegrable_const
          · intro t ht
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hre : (ω * (t : ℂ)).re = 0 := by
              dsimp only [ω]
              have : -(Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) =
                  (((-(Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
              rw [this]; simp
            rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
            exact hG''_bd t ht
      _ = 4 * B := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [norm_mul, norm_neg, norm_mul, norm_neg, norm_mul, norm_div, norm_div, norm_one,
    Complex.norm_ofNat, hnorm_w]
  have hpi_n : 0 < Real.pi * |(n : ℝ)| := mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hn))
  calc (1 / 2 : ℝ) * (1 / (Real.pi * |(n : ℝ)|) * (1 / (Real.pi * |(n : ℝ)|) *
        ‖∫ x in (0 : ℝ)..2, (G'' x : ℂ) * Complex.exp (ω * (x : ℂ))‖))
      ≤ (1 / 2 : ℝ) * (1 / (Real.pi * |(n : ℝ)|) * (1 / (Real.pi * |(n : ℝ)|) * (4 * B))) := by
        gcongr
    _ = (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
        have hsq_abs : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have habs_ne : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr hn_ne
        field_simp [hpi_ne, hn_ne, habs_ne]
        rw [hsq_abs]; ring

private lemma tsum_int_norm_le_of_inv_sq {c : ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hc0 : ‖c 0‖ ≤ 7 * B)
    (hcnz : ∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2)) :
    Summable (fun n : ℤ => ‖c n‖) ∧ (∑' n : ℤ, ‖c n‖) ≤ 10 * B := by
  have hinv2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).congr
      (fun n => by simp [one_div])
  have hsum_rhs : Summable (fun n : ℕ => ((2 * B) / Real.pi ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    hinv2.mul_left ((2 * B) / Real.pi ^ 2)
  have hbd_s : ∀ (sign : ℤ), sign = 1 ∨ sign = -1 → ∀ n : ℕ,
      ‖c (sign * ((n + 1 : ℕ) : ℤ))‖ ≤ ((2 * B) / Real.pi ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro sign hsign n
    have hne : sign * ((n + 1 : ℕ) : ℤ) ≠ 0 := by rcases hsign with rfl | rfl <;> omega
    have h1 := hcnz _ hne
    have hsq : ((sign * ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rcases hsign with rfl | rfl <;> push_cast <;> ring
    rw [hsq] at h1
    exact h1.trans (le_of_eq (by ring))
  have hfc_sum_norm : Summable (fun n : ℤ => ‖c n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ => ‖c (n : ℤ)‖) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_rhs
      simpa using hbd_s 1 (Or.inl rfl) n
    have hneg : Summable (fun n : ℕ => ‖c (-(n : ℤ))‖) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_rhs
      have h1 := hbd_s (-1) (Or.inr rfl) n
      have heq : (-1 : ℤ) * ((n + 1 : ℕ) : ℤ) = -(((n + 1 : ℕ) : ℤ)) := by ring
      rwa [heq] at h1
    exact ⟨hnat, hneg⟩
  refine ⟨hfc_sum_norm, ?_⟩
  have hpos : Summable (fun n : ℕ => ‖c (n : ℤ)‖) := hfc_sum_norm.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ => ‖c (-((n : ℤ) + 1))‖) :=
    hfc_sum_norm.comp_injective (fun a b h => by omega)
  have hsplit : (∑' n : ℤ, ‖c n‖) = (∑' n : ℕ, ‖c (n : ℤ)‖) + ∑' n : ℕ, ‖c (-((n : ℤ) + 1))‖ :=
    tsum_of_nat_of_neg_add_one hpos hneg
  have hzero : (∑' n : ℕ, ‖c (n : ℤ)‖) = ‖c ((0 : ℕ) : ℤ)‖ + ∑' n : ℕ, ‖c (((n + 1 : ℕ) : ℤ))‖ :=
    hpos.tsum_eq_zero_add
  rw [hsplit, hzero]
  have htail : ∀ (sign : ℤ), sign = 1 ∨ sign = -1 →
      (∑' n : ℕ, ‖c (sign * ((n + 1 : ℕ) : ℤ))‖) ≤ (4 * B) / Real.pi ^ 2 := by
    intro sign hsign
    have hsum_s : Summable (fun n : ℕ => ‖c (sign * ((n + 1 : ℕ) : ℤ))‖) :=
      hfc_sum_norm.comp_injective (fun a b h => by rcases hsign with rfl | rfl <;> omega)
    calc ∑' n : ℕ, ‖c (sign * ((n + 1 : ℕ) : ℤ))‖
        ≤ ∑' n : ℕ, ((2 * B) / Real.pi ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
          hsum_s.tsum_le_tsum (hbd_s sign hsign) hsum_rhs
      _ = ((2 * B) / Real.pi ^ 2) * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ ((2 * B) / Real.pi ^ 2) * 2 := mul_le_mul_of_nonneg_left tsum_inv_succ_sq_le_two (by positivity)
      _ = (4 * B) / Real.pi ^ 2 := by ring
  have ht1 : (∑' n : ℕ, ‖c (((n + 1 : ℕ) : ℤ))‖) ≤ (4 * B) / Real.pi ^ 2 := by
    have heq : (fun n : ℕ => ‖c (((n + 1 : ℕ) : ℤ))‖) =
        fun n : ℕ => ‖c ((1 : ℤ) * ((n + 1 : ℕ) : ℤ))‖ := by ext n; simp
    rw [heq]; exact htail 1 (Or.inl rfl)
  have ht2 : (∑' n : ℕ, ‖c (-((n : ℤ) + 1))‖) ≤ (4 * B) / Real.pi ^ 2 := by
    have heq : (fun n : ℕ => ‖c (-((n : ℤ) + 1))‖) =
        fun n : ℕ => ‖c ((-1 : ℤ) * ((n + 1 : ℕ) : ℤ))‖ := by
      ext n; congr 2; omega
    rw [heq]; exact htail (-1) (Or.inr rfl)
  have hpi9 : (9 : ℝ) ≤ Real.pi ^ 2 := by
    have h3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    nlinarith
  have hdiv : (8 * B) / Real.pi ^ 2 ≤ 3 * B := by
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have h0eq : ‖c ((0 : ℕ) : ℤ)‖ ≤ 7 * B := by simpa using hc0
  have hsum_le : ‖c ((0 : ℕ) : ℤ)‖ + (∑' n : ℕ, ‖c (((n + 1 : ℕ) : ℤ))‖) +
      (∑' n : ℕ, ‖c (-((n : ℤ) + 1))‖) ≤ 7 * B + (4 * B) / Real.pi ^ 2 + (4 * B) / Real.pi ^ 2 := by
    linarith [h0eq, ht1, ht2]
  have hcomb : 7 * B + (4 * B) / Real.pi ^ 2 + (4 * B) / Real.pi ^ 2 = 7 * B + (8 * B) / Real.pi ^ 2 := by ring
  exact hsum_le.trans (by linarith [hcomb, hdiv])

set_option maxHeartbeats 600000 in
private lemma trilinear_periodic_C2_fourier_expansion
    {G G' G'' : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hG02 : G 0 = G 2) (hG'02 : G' 0 = G' 2)
    (hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G (G' t) t)
    (hG'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G' (G'' t) t)
    (hG''_cont : ContinuousOn G'' (Set.Icc (0 : ℝ) 2))
    (hG_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G t| ≤ 7 * B)
    (hG''_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G'' t| ≤ 2 * B) :
    ∃ c : ℤ → ℂ,
      ‖c 0‖ ≤ 7 * B ∧
      (∀ n : ℤ, n ≠ 0 → ‖c n‖ ≤ (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2)) ∧
      Summable (fun n : ℤ => ‖c n‖) ∧
      (∑' n : ℤ, ‖c n‖) ≤ 10 * B ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2,
        (G t : ℂ) = ∑' n : ℤ, c n * Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 2) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  let gLift : AddCircle (2 : ℝ) → ℂ := AddCircle.liftIco 2 0 (fun t : ℝ => (G t : ℂ))
  have hgLift_cont : Continuous gLift :=
    AddCircle.liftIco_continuous (by simpa using congr_arg (fun r : ℝ => (r : ℂ)) hG02)
      (Complex.continuous_ofReal.comp_continuousOn (by rwa [zero_add]))
  let gC : C(AddCircle (2 : ℝ), ℂ) := ⟨gLift, hgLift_cont⟩
  have hfc_eq : ∀ n : ℤ, fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n =
      (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..2, Complex.exp (-(Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) * (G t : ℂ) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral (gC : AddCircle (2 : ℝ) → ℂ) n 0]
    simp only [zero_add, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    refine congrArg ((1 / 2 : ℂ) * ·) ?_
    refine intervalIntegral.integral_congr_ae ?_
    have hmeas_sing : ({(2 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact Set.Countable.measure_zero (Set.countable_singleton 2) volume
    filter_upwards [hmeas_sing] with t ht hmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hmem
    have ht_lt : t < 2 := lt_of_le_of_ne hmem.2 (by simpa using ht)
    have ht_ico : t ∈ Set.Ico (0 : ℝ) (0 + 2) := ⟨hmem.1.le, by linarith⟩
    change (fourier (-n) (t : AddCircle (2 : ℝ))) • gLift (t : AddCircle (2 : ℝ)) = _
    dsimp only [gLift]
    rw [AddCircle.liftIco_coe_apply ht_ico, fourier_coe_apply, smul_eq_mul]
    refine congrArg (· * (G t : ℂ)) (congrArg Complex.exp ?_)
    push_cast; ring
  have hfc_0 : ‖fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) 0‖ ≤ 7 * B := by
    rw [hfc_eq 0, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hsimp : (∫ t in (0 : ℝ)..2, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (t : ℂ)) * (G t : ℂ)) =
        ∫ t in (0 : ℝ)..2, (G t : ℂ) :=
      intervalIntegral.integral_congr (fun t _ => by simp)
    rw [hsimp]
    have hint : ‖∫ t in (0 : ℝ)..2, (G t : ℂ)‖ ≤ ∫ _ in (0 : ℝ)..2, (7 * B : ℝ) := by
      calc _ ≤ ∫ t in (0 : ℝ)..2, ‖(G t : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ _ in (0 : ℝ)..2, (7 * B : ℝ) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact ((Complex.continuous_ofReal.comp_continuousOn hG_cont).norm).intervalIntegrable_of_Icc (by norm_num)
            · exact intervalIntegrable_const
            · intro t ht
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact hG_bd t ht
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith
  have hfc_nz : ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n‖ ≤ (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2) := fun n hn => by
    rw [hfc_eq n]
    exact trilinear_periodic_C2_fourierCoeff_nz hG02 hG'02 hG_deriv hG'_deriv hG''_cont hG''_bd n hn
  obtain ⟨hfc_sum_norm, hfc_l1⟩ := tsum_int_norm_le_of_inv_sq hB hfc_0 hfc_nz
  have hhasSum : HasSum (fun n : ℤ => fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n • fourier n) gC :=
    hasSum_fourier_series_of_summable (Summable.of_norm hfc_sum_norm)
  refine ⟨fun n => fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n, hfc_0, hfc_nz, hfc_sum_norm, hfc_l1, ?_⟩
  intro t ht
  have heval := (ContinuousMap.evalCLM ℂ (t : AddCircle (2 : ℝ))).hasSum hhasSum
  have htsum := heval.tsum_eq.symm
  simp only [ContinuousMap.evalCLM_apply] at htsum
  have hg_val : gC (t : AddCircle (2 : ℝ)) = (G t : ℂ) := by
    change AddCircle.liftIco (2 : ℝ) 0 (fun s : ℝ => (G s : ℂ)) (t : AddCircle (2 : ℝ)) = (G t : ℂ)
    by_cases ht2 : t < 2
    · exact AddCircle.liftIco_coe_apply ⟨ht.1, by linarith⟩
    · have hteq : t = 2 := le_antisymm ht.2 (not_lt.mp ht2)
      subst hteq
      have hcoe : ((2 : ℝ) : AddCircle (2 : ℝ)) = ((0 : ℝ) : AddCircle (2 : ℝ)) := by
        rw [QuotientAddGroup.eq]; simp
      rw [hcoe, AddCircle.liftIco_coe_apply (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Ico 0 (0 + 2)), hG02]
  rw [hg_val] at htsum
  rw [htsum]
  refine tsum_congr (fun n => ?_)
  change fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n * (fourier n (t : AddCircle (2 : ℝ)) : ℂ) = _
  rw [fourier_coe_apply]
  dsimp only
  refine congrArg (fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n * ·) (congrArg Complex.exp ?_)
  push_cast; ring

private lemma c2_fourier_decompose {F F' F'' : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF' : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F (F' t) t)
    (hF'' : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc (0 : ℝ) 2))
    (hF_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |F t| ≤ B ∧ |F' t| ≤ B ∧ |F'' t| ≤ B) :
    ∃ (a₁ a₂ : ℝ) (fc : ℤ → ℂ),
      |a₁| ≤ 2 * B ∧ |a₂| ≤ B / 2 ∧
      ‖fc 0‖ ≤ 7 * B ∧
      (∀ n : ℤ, n ≠ 0 → ‖fc n‖ ≤ (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2)) ∧
      Summable (fun n : ℤ => ‖fc n‖) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 2,
        (F t : ℂ) = (a₁ : ℂ) * (t : ℂ) + (a₂ : ℂ) * ((t ^ 2 : ℝ) : ℂ) +
          ∑' n : ℤ, fc n * Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)) := by
  let a₂ : ℝ := (F' 2 - F' 0) / 4
  let a₁ : ℝ := (F 2 - F 0) / 2 - (F' 2 - F' 0) / 2
  have ha₂_le : |a₂| ≤ B / 2 := by
    dsimp only [a₂]
    have h0 := (hF_bd 0 ⟨le_rfl, by norm_num⟩).2.1
    have h2 := (hF_bd 2 ⟨by norm_num, le_rfl⟩).2.1
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
    linarith [abs_sub (F' 2) (F' 0)]
  have ha₁_le : |a₁| ≤ 2 * B := by
    dsimp only [a₁]
    have h0 := hF_bd 0 ⟨le_rfl, by norm_num⟩
    have h2 := hF_bd 2 ⟨by norm_num, le_rfl⟩
    calc |a₁| ≤ |(F 2 - F 0) / 2| + |(F' 2 - F' 0) / 2| := abs_sub _ _
      _ = |F 2 - F 0| / 2 + |F' 2 - F' 0| / 2 := by rw [abs_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ (|F 2| + |F 0|) / 2 + (|F' 2| + |F' 0|) / 2 := by linarith [abs_sub (F 2) (F 0), abs_sub (F' 2) (F' 0)]
      _ ≤ 2 * B := by linarith [h0.1, h2.1, h0.2.1, h2.2.1]
  let G : ℝ → ℝ := fun t => F t - a₁ * t - a₂ * t ^ 2
  let G' : ℝ → ℝ := fun t => F' t - a₁ - 2 * a₂ * t
  let G'' : ℝ → ℝ := fun t => F'' t - 2 * a₂
  have hG02 : G 0 = G 2 := by dsimp only [G, a₁, a₂]; ring
  have hG'02 : G' 0 = G' 2 := by dsimp only [G', a₁, a₂]; ring
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G (G' t) t := fun t ht => by
    have h1 := (hF' t ht).sub ((hasDerivAt_id t).const_mul a₁)
    have h2 := h1.sub ((hasDerivAt_pow 2 t).const_mul a₂)
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall (fun x => by simp [G]))).congr_deriv (by dsimp only [G']; ring)
  have hG'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G' (G'' t) t := fun t ht => by
    have h1 := ((hF'' t ht).sub (hasDerivAt_const t a₁)).sub ((hasDerivAt_id t).const_mul (2 * a₂))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall (fun x => by simp [G']))).congr_deriv (by dsimp only [G'']; ring)
  have hG''_cont : ContinuousOn G'' (Set.Icc (0 : ℝ) 2) := hF''_cont.sub continuousOn_const
  have hG_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G t| ≤ 7 * B := fun t ht => by
    have ht_le : |t| ≤ 2 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hsq : |t| ^ 2 ≤ 4 := (pow_le_pow_left₀ (abs_nonneg t) ht_le 2).trans (by norm_num)
    have hmul1 : |a₁ * t| ≤ 4 * B := by
      rw [abs_mul]; exact (mul_le_mul ha₁_le ht_le (abs_nonneg t) (by linarith)).trans (by linarith)
    have hmul2 : |a₂ * t ^ 2| ≤ 2 * B := by
      rw [abs_mul, abs_pow]; exact (mul_le_mul ha₂_le hsq (sq_nonneg _) (by linarith)).trans (by linarith)
    change |F t - a₁ * t - a₂ * t ^ 2| ≤ 7 * B
    linarith [abs_sub (F t - a₁ * t) (a₂ * t ^ 2), abs_sub (F t) (a₁ * t), (hF_bd t ht).1, hmul1, hmul2]
  have hG''_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G'' t| ≤ 2 * B := fun t ht => by
    have h1 : |F'' t - 2 * a₂| ≤ |F'' t| + |2 * a₂| := abs_sub _ _
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
    change |F'' t - 2 * a₂| ≤ 2 * B
    linarith [(hF_bd t ht).2.2, ha₂_le]
  obtain ⟨fc, hfc0, hfc_nz, hfc_sum, _, hG_rep⟩ :=
    trilinear_periodic_C2_fourier_expansion hB hG02 hG'02 hG_deriv hG'_deriv hG''_cont hG_bd hG''_bd
  refine ⟨a₁, a₂, fc, ha₁_le, ha₂_le, hfc0, hfc_nz, hfc_sum, fun t ht => ?_⟩
  have h1 := hG_rep t ht
  dsimp only [G] at h1
  push_cast at h1 ⊢
  linear_combination h1

/-- **1D Fourier separation for `z`-indexed `C^2([0, 2])` families**:
separates `F z (t₁ x + t₂ y)` inside any trilinear form on `S₁ × S₂ × S₃` with `t₁ x, t₂ y ∈ [0, 1]`,
absorbing the `z`-dependent Fourier coefficients into a bounded multiplier `γ z` (`‖γ z‖ ≤ 1`). -/
theorem trilinear_separate_C2 {ι₁ ι₂ ι₃ : Type*}
    (S₁ : Finset ι₁) (S₂ : Finset ι₂) (S₃ : Finset ι₃)
    (t₁ : ι₁ → ℝ) (t₂ : ι₂ → ℝ)
    (ht₁ : ∀ x ∈ S₁, t₁ x ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : ∀ y ∈ S₂, t₂ y ∈ Set.Icc (0 : ℝ) 1)
    (w₁ : ι₁ → ℂ) (w₂ : ι₂ → ℂ) (K : ι₁ → ι₂ → ι₃ → ℂ)
    {F F' F'' : ι₃ → ℝ → ℝ} {B M_bilin : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M_bilin)
    (hF' : ∀ z ∈ S₃, ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (F z) (F' z t) t)
    (hF'' : ∀ z ∈ S₃, ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (F' z) (F'' z t) t)
    (hF''_cont : ∀ z ∈ S₃, ContinuousOn (F'' z) (Set.Icc (0 : ℝ) 2))
    (hF_bd : ∀ z ∈ S₃, ∀ t ∈ Set.Icc (0 : ℝ) 2, |F z t| ≤ B ∧ |F' z t| ≤ B ∧ |F'' z t| ≤ B)
    (hbilin : ∀ (α : ι₁ → ℂ) (β : ι₂ → ℂ) (γ : ι₃ → ℂ),
      (∀ x ∈ S₁, ‖α x‖ ≤ 1) → (∀ y ∈ S₂, ‖β y‖ ≤ 1) → (∀ z ∈ S₃, ‖γ z‖ ≤ 1) →
      ‖∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, α x * β y * γ z * w₁ x * w₂ y * K x y z‖ ≤ M_bilin) :
    ‖∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (F z (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y z‖ ≤
      40 * B * M_bilin := by
  by_cases hB0 : B = 0
  · subst hB0
    have hzero : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃, (F z (t₁ x + t₂ y) : ℂ) = 0 := fun x hx y hy z hz => by
      have hm : t₁ x + t₂ y ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [(ht₁ x hx).1, (ht₂ y hy).1],
        by linarith [(ht₁ x hx).2, (ht₂ y hy).2]⟩
      have habs : |F z (t₁ x + t₂ y)| ≤ 0 := (hF_bd z hz _ hm).1
      rw [abs_le] at habs; exact_mod_cast (show F z (t₁ x + t₂ y) = 0 by linarith)
    have hsum0 : (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (F z (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y z) = 0 := by
      apply Finset.sum_eq_zero; intro x hx; apply Finset.sum_eq_zero; intro y hy
      apply Finset.sum_eq_zero; intro z hz; rw [hzero x hx y hy z hz]; ring
    rw [hsum0, norm_zero]; norm_num
  have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  classical
  have hdec : ∀ z : ι₃, ∃ (a₁ a₂ : ℝ) (fc : ℤ → ℂ),
      |a₁| ≤ 2 * B ∧ |a₂| ≤ B / 2 ∧
      ‖fc 0‖ ≤ 7 * B ∧
      (∀ n : ℤ, n ≠ 0 → ‖fc n‖ ≤ (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2)) ∧
      Summable (fun n : ℤ => ‖fc n‖) ∧
      (z ∈ S₃ → ∀ t ∈ Set.Icc (0 : ℝ) 2,
        (F z t : ℂ) = (a₁ : ℂ) * (t : ℂ) + (a₂ : ℂ) * ((t ^ 2 : ℝ) : ℂ) +
          ∑' n : ℤ, fc n * Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
    intro z
    by_cases hz : z ∈ S₃
    · obtain ⟨a₁, a₂, fc, h1, h2, h3, h4, h5, h6⟩ :=
        c2_fourier_decompose hB (hF' z hz) (hF'' z hz) (hF''_cont z hz) (hF_bd z hz)
      exact ⟨a₁, a₂, fc, h1, h2, h3, h4, h5, fun _ => h6⟩
    · exact ⟨0, 0, fun _ => 0, by simp; positivity, by simp; positivity, by simp; positivity,
        fun _ _ => by simp; positivity, by simp [summable_zero], fun h => (hz h).elim⟩
  choose a₁ a₂ fc ha₁ ha₂ hfc0 hfc_nz hfc_sum hF_rep using hdec
  let W : ℤ → ℝ := fun n => if n = 0 then 7 else 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2)
  have hW_pos : ∀ n : ℤ, 0 < W n := fun n => by
    dsimp only [W]; split_ifs with hn
    · norm_num
    · have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      positivity
  have hW_sum_bd : Summable W ∧ (∑' n : ℤ, W n) ≤ 10 := by
    have h := tsum_int_norm_le_of_inv_sq (B := 1) zero_le_one (c := fun n => (W n : ℂ))
      (by dsimp only [W]; norm_num)
      (fun n hn => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hW_pos n).le]
        dsimp only [W]; simp [hn])
    have heq : (fun n : ℤ => ‖(W n : ℂ)‖) = W := funext (fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hW_pos n).le])
    rw [heq] at h; simpa using h
  have hfc_le_W : ∀ z : ι₃, ∀ n : ℤ, ‖fc z n‖ ≤ W n * B := fun z n => by
    dsimp only [W]; split_ifs with hn
    · subst hn; exact hfc0 z
    · calc ‖fc z n‖ ≤ (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2) := hfc_nz z n hn
        _ = 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) * B := by ring
  have hF_split : (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (F z (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y z) =
      ((2 * B : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (t₁ x : ℂ) * (1 : ℂ) * ((a₁ z / (2 * B) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z) +
      ((2 * B : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (1 : ℂ) * (t₂ y : ℂ) * ((a₁ z / (2 * B) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z) +
      ((B / 2 : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, ((t₁ x ^ 2 : ℝ) : ℂ) * (1 : ℂ) * ((a₂ z / (B / 2) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z) +
      (B : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (t₁ x : ℂ) * (t₂ y : ℂ) * ((a₂ z / (B / 2) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z) +
      ((B / 2 : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (1 : ℂ) * ((t₂ y ^ 2 : ℝ) : ℂ) * ((a₂ z / (B / 2) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z) +
      ∑' n : ℤ, ((W n * B : ℝ) : ℂ) *
        (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) *
          (fc z n / ((W n * B : ℝ) : ℂ)) * w₁ x * w₂ y * K x y z) := by
    have hterm_sum : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃,
        Summable (fun n : ℤ => fc z n *
          (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z)) := by
      intro x _ y _ z _
      refine Summable.of_norm_bounded ((hfc_sum z).mul_right (‖w₁ x‖ * ‖w₂ y‖ * ‖K x y z‖)) (fun n => ?_)
      have he1 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ))‖ = 1 := by
        rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ) = (((Real.pi * (n : ℝ) * t₁ x : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have he2 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ))‖ = 1 := by
        rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ) = (((Real.pi * (n : ℝ) * t₂ y : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he1, he2, one_mul, one_mul]
    have hG_part : (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
          (∑' n : ℤ, fc z n * Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t₁ x + t₂ y : ℝ) : ℂ))) *
            w₁ x * w₂ y * K x y z) =
        ∑' n : ℤ, ((W n * B : ℝ) : ℂ) *
          (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) *
            (fc z n / ((W n * B : ℝ) : ℂ)) * w₁ x * w₂ y * K x y z) := by
      have hs1 : (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
            (∑' n : ℤ, fc z n * Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t₁ x + t₂ y : ℝ) : ℂ))) *
              w₁ x * w₂ y * K x y z) =
          ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, ∑' n : ℤ, fc z n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z) := by
        apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro z _
        rw [← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr (fun n => ?_)
        rw [← Complex.exp_add, show (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t₁ x + t₂ y : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ) + (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ) by
          push_cast; ring]; ring
      rw [hs1]
      have hsw1 : (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, ∑' n : ℤ, fc z n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z)) =
          ∑' n : ℤ, ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, fc z n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z) := by
        have step_z : ∀ x ∈ S₁, ∀ y ∈ S₂,
            (∑ z ∈ S₃, ∑' n : ℤ, fc z n * (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z)) =
            ∑' n : ℤ, ∑ z ∈ S₃, fc z n * (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z) :=
          fun x hx y hy => (Summable.tsum_finsetSum (fun z hz => hterm_sum x hx y hy z hz)).symm
        have step_y : ∀ x ∈ S₁,
            (∑ y ∈ S₂, ∑' n : ℤ, ∑ z ∈ S₃, fc z n * (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z)) =
            ∑' n : ℤ, ∑ y ∈ S₂, ∑ z ∈ S₃, fc z n * (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y z) :=
          fun x hx => (Summable.tsum_finsetSum (fun y hy => summable_sum (fun z hz => hterm_sum x hx y hy z hz))).symm
        calc _ = ∑ x ∈ S₁, ∑ y ∈ S₂, ∑' n : ℤ, ∑ z ∈ S₃, _ :=
              Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => step_z x hx y hy))
          _ = ∑ x ∈ S₁, ∑' n : ℤ, ∑ y ∈ S₂, ∑ z ∈ S₃, _ :=
              Finset.sum_congr rfl (fun x hx => step_y x hx)
          _ = _ := (Summable.tsum_finsetSum (fun x hx =>
              summable_sum (fun y hy => summable_sum (fun z hz => hterm_sum x hx y hy z hz)))).symm
      rw [hsw1]
      refine tsum_congr (fun n => ?_)
      have hWB_ne : ((W n * B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos (hW_pos n) hB_pos).ne'
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
      field_simp [hWB_ne]
    rw [← hG_part]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    apply Finset.sum_congr rfl; intro z hz
    have hm : t₁ x + t₂ y ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [(ht₁ x hx).1, (ht₂ y hy).1],
      by linarith [(ht₁ x hx).2, (ht₂ y hy).2]⟩
    rw [hF_rep z hz (t₁ x + t₂ y) hm]
    have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    push_cast; field_simp [hB_ne]; ring
  rw [hF_split]
  have ht1_norm : ∀ x ∈ S₁, ‖(t₁ x : ℂ)‖ ≤ 1 := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg (ht₁ x hx).1]; exact (ht₁ x hx).2
  have ht2_norm : ∀ y ∈ S₂, ‖(t₂ y : ℂ)‖ ≤ 1 := fun y hy => by
    rw [Complex.norm_real, Real.norm_of_nonneg (ht₂ y hy).1]; exact (ht₂ y hy).2
  have ht1_sq_norm : ∀ x ∈ S₁, ‖((t₁ x ^ 2 : ℝ) : ℂ)‖ ≤ 1 := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(ht₁ x hx).1, (ht₁ x hx).2]
  have ht2_sq_norm : ∀ y ∈ S₂, ‖((t₂ y ^ 2 : ℝ) : ℂ)‖ ≤ 1 := fun y hy => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(ht₂ y hy).1, (ht₂ y hy).2]
  have ha1_norm : ∀ z ∈ S₃, ‖((a₁ z / (2 * B) : ℝ) : ℂ)‖ ≤ 1 := fun z _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * B),
      div_le_one (by positivity)]; exact ha₁ z
  have ha2_norm : ∀ z ∈ S₃, ‖((a₂ z / (B / 2) : ℝ) : ℂ)‖ ≤ 1 := fun z _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < B / 2),
      div_le_one (by positivity)]; exact ha₂ z
  have hb1 := hbilin (fun x => (t₁ x : ℂ)) (fun _ => 1) (fun z => ((a₁ z / (2 * B) : ℝ) : ℂ))
    ht1_norm (fun _ _ => by simp) ha1_norm
  have hb2 := hbilin (fun _ => 1) (fun y => (t₂ y : ℂ)) (fun z => ((a₁ z / (2 * B) : ℝ) : ℂ))
    (fun _ _ => by simp) ht2_norm ha1_norm
  have hb3 := hbilin (fun x => ((t₁ x ^ 2 : ℝ) : ℂ)) (fun _ => 1) (fun z => ((a₂ z / (B / 2) : ℝ) : ℂ))
    ht1_sq_norm (fun _ _ => by simp) ha2_norm
  have hb4 := hbilin (fun x => (t₁ x : ℂ)) (fun y => (t₂ y : ℂ)) (fun z => ((a₂ z / (B / 2) : ℝ) : ℂ))
    ht1_norm ht2_norm ha2_norm
  have hb5 := hbilin (fun _ => 1) (fun y => ((t₂ y ^ 2 : ℝ) : ℂ)) (fun z => ((a₂ z / (B / 2) : ℝ) : ℂ))
    (fun _ _ => by simp) ht2_sq_norm ha2_norm
  have hb_exp : ∀ n : ℤ,
      ‖∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) *
        (fc z n / ((W n * B : ℝ) : ℂ)) * w₁ x * w₂ y * K x y z‖ ≤ M_bilin := by
    intro n
    refine hbilin (fun x => Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)))
      (fun y => Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)))
      (fun z => fc z n / ((W n * B : ℝ) : ℂ)) ?_ ?_ ?_
    · intro x _
      rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ) = (((Real.pi * (n : ℝ) * t₁ x : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · intro y _
      rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ) = (((Real.pi * (n : ℝ) * t₂ y : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · intro z _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos (hW_pos n) hB_pos).le,
        div_le_one (mul_pos (hW_pos n) hB_pos)]
      exact hfc_le_W z n
  have hsum_G_bd : ‖∑' n : ℤ, ((W n * B : ℝ) : ℂ) *
      (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) *
        (fc z n / ((W n * B : ℝ) : ℂ)) * w₁ x * w₂ y * K x y z)‖ ≤ 10 * B * M_bilin := by
    have hterm_le : ∀ n : ℤ,
        ‖((W n * B : ℝ) : ℂ) *
          (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) *
            (fc z n / ((W n * B : ℝ) : ℂ)) * w₁ x * w₂ y * K x y z)‖ ≤ (W n * B) * M_bilin := by
      intro n; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos (hW_pos n) hB_pos).le]
      exact mul_le_mul_of_nonneg_left (hb_exp n) (mul_pos (hW_pos n) hB_pos).le
    have hdom : Summable (fun n : ℤ => (W n * B) * M_bilin) := (hW_sum_bd.1.mul_right B).mul_right M_bilin
    have hsum_n : Summable (fun n : ℤ => ‖((W n * B : ℝ) : ℂ) *
        (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) *
          (fc z n / ((W n * B : ℝ) : ℂ)) * w₁ x * w₂ y * K x y z)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom
    calc _ ≤ ∑' n : ℤ, ‖((W n * B : ℝ) : ℂ) * _‖ := norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' n : ℤ, (W n * B) * M_bilin := hsum_n.tsum_le_tsum hterm_le hdom
      _ = (∑' n : ℤ, W n) * B * M_bilin := by rw [tsum_mul_right, tsum_mul_right]
      _ ≤ 10 * B * M_bilin := by
          have : (∑' n : ℤ, W n) * B ≤ 10 * B := mul_le_mul_of_nonneg_right hW_sum_bd.2 hB
          exact mul_le_mul_of_nonneg_right this hM
  have hp1 : ‖((2 * B : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (t₁ x : ℂ) * (1 : ℂ) * ((a₁ z / (2 * B) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z)‖ ≤ (2 * B) * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hp2 : ‖((2 * B : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (1 : ℂ) * (t₂ y : ℂ) * ((a₁ z / (2 * B) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z)‖ ≤ (2 * B) * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  have hp3 : ‖((B / 2 : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, ((t₁ x ^ 2 : ℝ) : ℂ) * (1 : ℂ) * ((a₂ z / (B / 2) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z)‖ ≤ (B / 2) * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hb3 (by positivity)
  have hp4 : ‖(B : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (t₁ x : ℂ) * (t₂ y : ℂ) * ((a₂ z / (B / 2) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z)‖ ≤ B * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]; exact mul_le_mul_of_nonneg_left hb4 hB
  have hp5 : ‖((B / 2 : ℝ) : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, (1 : ℂ) * ((t₂ y ^ 2 : ℝ) : ℂ) * ((a₂ z / (B / 2) : ℝ) : ℂ) * w₁ x * w₂ y * K x y z)‖ ≤ (B / 2) * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hb5 (by positivity)
  have htri : ∀ z₁ z₂ z₃ z₄ z₅ z₆ : ℂ, ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ := fun z₁ z₂ z₃ z₄ z₅ z₆ => by
    linarith [norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅) z₆, norm_add_le (z₁ + z₂ + z₃ + z₄) z₅,
      norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  have hBM : 0 ≤ B * M_bilin := mul_nonneg hB hM
  refine (htri _ _ _ _ _ _).trans ?_
  linarith [hp1, hp2, hp3, hp4, hp5, hsum_G_bd, hBM]

/-! ## Section 1: Dyadic blocks, factored bilinear engine, and Heath-Brown exponent algebra -/

/-- Odd squarefree integers in the dyadic interval `[X, 2 * X]`. -/
noncomputable def oddSqfDyad (X : ℕ) : Finset ℕ :=
  (oddSqf (2 * X)).filter (fun n => X ≤ n)

/-- Dyadic partition of `Finset.Icc 1 X` into `Nat.log 2 X + 1` blocks `[2^j, 2 * 2^j) ∩ [1, X]`. -/
lemma dyadic_Icc_partition {β : Type*} [AddCommMonoid β] {X : ℕ} (_hX : 1 ≤ X) (f : ℕ → β) :
    (∑ n ∈ Finset.Icc 1 X, f n) =
      ∑ j ∈ Finset.range (Nat.log 2 X + 1),
        ∑ n ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ X), f n := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (Nat.log 2 X + 1)))
      (fun j => (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (· ≤ X)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      omega
    · have h2 : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      omega
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hle⟩
    refine ⟨Nat.log 2 n, Nat.lt_succ_of_le (Nat.log_mono_right hle), ⟨?_, ?_⟩, hle⟩
    · exact Nat.pow_log_le_self 2 (by omega)
    · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      rw [pow_succ'] at hlt; exact hlt
  · rintro ⟨j, _, ⟨hge, _⟩, hle⟩
    exact ⟨le_trans (Nat.one_le_pow j 2 (by norm_num)) hge, hle⟩

/-- Dyadic partition of an infinite tail `∑'_{m > K} f m` into blocks `[2^j (K+1), 2 * 2^j (K+1))`. -/
lemma dyadic_tail_tsum_partition {K : ℕ} {f : ℕ → ℂ}
    (hsum : Summable (fun m : ℕ => if K < m then f m else 0)) :
    (∑' m : ℕ, if K < m then f m else 0) =
      ∑' j : ℕ, ∑ m ∈ Finset.Ico (2 ^ j * (K + 1)) (2 * (2 ^ j * (K + 1))), f m := by
  let g : ℕ → ℂ := fun m => if K < m then f m else 0
  let p : ℕ → ℕ := fun m => Nat.log 2 (m / (K + 1))
  have hfib := (hsum.hasSum.tsum_fiberwise p).tsum_eq
  rw [← hfib]
  refine tsum_congr (fun j => ?_)
  set A := 2 ^ j * (K + 1)
  have hmem_iff : ∀ m : ℕ, (K < m ∧ p m = j) ↔ m ∈ Finset.Ico A (2 * A) := by
    intro m
    simp only [Finset.mem_Ico, p, A]
    constructor
    · rintro ⟨hm, hlog⟩
      have hq_pos : 0 < m / (K + 1) := Nat.div_pos (by omega) (Nat.succ_pos K)
      have h1 : 2 ^ j ≤ m / (K + 1) := by rw [← hlog]; exact Nat.pow_log_le_self 2 hq_pos.ne'
      have h2 : m / (K + 1) < 2 ^ (j + 1) := by rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos K)] at h1
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos K), pow_succ'] at h2
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hm_gt : K < m := by nlinarith
      refine ⟨hm_gt, ?_⟩
      have hq1 : 2 ^ j ≤ m / (K + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mpr h1
      have hq2 : m / (K + 1) < 2 ^ (j + 1) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos K), pow_succ']; linarith
      exact Nat.log_eq_of_pow_le_of_lt_pow hq1 hq2
  let F : Finset ↑(p ⁻¹' {j}) := (Finset.Ico A (2 * A)).attach.map
    ⟨fun (x : ↥(Finset.Ico A (2 * A))) => ⟨x.1, ((hmem_iff x.1).mpr x.2).2⟩,
      by intro x y h; cases x; cases y; injection h with hval; exact Subtype.ext hval⟩
  rw [tsum_eq_sum (s := F)]
  · rw [Finset.sum_map]
    refine (Finset.sum_attach (Finset.Ico A (2 * A)) (fun m => g m)).trans ?_
    apply Finset.sum_congr rfl; intro m hm
    have hgt : K < m := ((hmem_iff m).mpr hm).1
    simp [g, hgt]
  · intro x hx
    by_contra hne
    have hgt : K < x.1 := by by_contra h; exact hne (ite_eq_right_of_eq_false _ _ (eq_false h))
    have hmem : x.1 ∈ Finset.Ico A (2 * A) := (hmem_iff x.1).mp ⟨hgt, x.2⟩
    apply hx
    simp only [F, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨⟨x.1, hmem⟩, Subtype.ext rfl⟩

/-- Sharpened symmetry of `QuadSieveBound` (`2 * B`) via `quadSieveBound_flip` and `matrix_l2_duality`. -/
lemma quadSieveBound_symm_two {M N : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : QuadSieveBound N M B) : QuadSieveBound M N (2 * B) := by
  intro b
  have hflip := quadSieveBound_flip hB h
  have hdual := matrix_l2_duality (oddSqf N) (oddSqf M)
    (fun n m => (jacobiSym (n : ℤ) m : ℂ)) (2 * B) (by positivity) hflip b
  simpa only [map_intCast] using hdual

/-- Symmetric `QuadSieveBound` from the inductive hypothesis, handling `N₁ = 0` gracefully. -/
lemma quadSieveBound_IH_symm {C_IH δ ξ : ℝ} (hC : 0 < C_IH) (_hξ : 0 ≤ ξ)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    {M₀ N₁ : ℕ} (hM₀ : 1 ≤ M₀) :
    QuadSieveBound M₀ N₁ (4 * C_IH * (((M₀ * max 1 N₁ : ℕ) : ℝ) ^ δ) * ((N₁ : ℝ) + (M₀ : ℝ) ^ ξ)) := by
  by_cases hN₁ : N₁ = 0
  · subst hN₁
    intro a
    have hemp : oddSqf 0 = ∅ := by
      ext n; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    simp only [hemp, Finset.sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      Finset.sum_const_zero, mul_zero, le_rfl]
  · have hN₁_ge : 1 ≤ N₁ := Nat.pos_of_ne_zero hN₁
    have hmax : max 1 N₁ = N₁ := max_eq_right hN₁_ge
    rw [hmax]
    have hsym := quadSieveBound_symm (by positivity) (hIH N₁ M₀ hN₁_ge hM₀)
    have hEq : 4 * (C_IH * (((N₁ : ℝ) * (M₀ : ℝ)) ^ δ) * ((N₁ : ℝ) + (M₀ : ℝ) ^ ξ)) =
        4 * C_IH * (((M₀ * N₁ : ℕ) : ℝ) ^ δ) * ((N₁ : ℝ) + (M₀ : ℝ) ^ ξ) := by
      rw [Nat.cast_mul, mul_comm (M₀ : ℝ) (N₁ : ℝ)]; ring
    rw [hEq] at hsym
    exact hsym

/-- Factored coprime bilinear bound: dividing `u₁ ∈ S₁(e₁)` by `e₁ ≥ E₁` and `u₂ ∈ S₂(e₂)` by `e₂ ≥ E₂`
reduces the `N'`-ranges in `coprime_bilinear_bound` to `N' / E₁` and `N' / E₂`. -/
theorem coprime_bilinear_div_bound {M₀ N' E₁ E₂ e₁ e₂ : ℕ} {B₁ B₂ D_max : ℝ}
    (hE₁ : 1 ≤ E₁) (hE₂ : 1 ≤ E₂) (he₁ : E₁ ≤ e₁) (he₂ : E₂ ≤ e₂)
    (hB1_nn : 0 ≤ B₁) (hB2_nn : 0 ≤ B₂) (hD_nn : 0 ≤ D_max)
    (hQ1 : QuadSieveBound M₀ (N' / E₁) B₁) (hQ2 : QuadSieveBound M₀ (N' / E₂) B₂)
    (S_m : Finset ℕ) (hSm : S_m ⊆ oddSqf M₀)
    (c : ℕ → ℂ) (hc : ∀ m ∈ S_m, ‖c m‖ ≤ 1)
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf N') (hS2 : S₂ ⊆ oddSqf N')
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (w₁ w₂ : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
      if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) else 0‖ ≤
      2 * D_max * Real.sqrt (B₁ * B₂) *
        Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2) *
        Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2) := by
  have he1_pos : 0 < e₁ := lt_of_lt_of_le hE₁ he₁
  have he2_pos : 0 < e₂ := lt_of_lt_of_le hE₂ he₂
  by_cases hcop_e : Nat.Coprime e₁ e₂
  · let V₁ : Finset ℕ := (S₁.filter (fun u => e₁ ∣ u)).image (· / e₁)
    let V₂ : Finset ℕ := (S₂.filter (fun u => e₂ ∣ u)).image (· / e₂)
    have hV_sub : ∀ {S : Finset ℕ} {E e : ℕ}, 1 ≤ E → E ≤ e → S ⊆ oddSqf N' →
        (S.filter (fun u => e ∣ u)).image (· / e) ⊆ oddSqf (N' / E) := by
      intro S E e hE he hS v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huS, hedvd⟩
      have hu_mem := hS huS
      simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hu_mem ⊢
      have he_p : 0 < e := lt_of_lt_of_le hE he
      have hu_eq : e * (u / e) = u := Nat.mul_div_cancel' hedvd
      have hv_pos : 1 ≤ u / e := Nat.div_pos (Nat.le_of_dvd (by omega) hedvd) he_p
      have hv_le : u / e ≤ N' / E :=
        (Nat.le_div_iff_mul_le hE).mpr (calc (u / e) * E ≤ (u / e) * e := Nat.mul_le_mul_left _ he
          _ = e * (u / e) := mul_comm _ _
          _ = u := hu_eq
          _ ≤ N' := hu_mem.1.2)
      have hv_odd : Odd (u / e) := by
        have h1 := hu_mem.2.1; rw [← hu_eq, Nat.odd_mul] at h1; exact h1.2
      have hv_sqf : Squarefree (u / e) :=
        Squarefree.of_mul_right (hu_eq ▸ hu_mem.2.2)
      exact ⟨⟨hv_pos, hv_le⟩, hv_odd, hv_sqf⟩
    have hV_div : ∀ {S : Finset ℕ} {e : ℕ}, 0 < e → S ⊆ oddSqf N' →
        (∀ u ∈ S, (u.divisors.card : ℝ) ≤ D_max) →
        ∀ v ∈ (S.filter (fun u => e ∣ u)).image (· / e), (v.divisors.card : ℝ) ≤ D_max := by
      intro S e _ hS hD v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_filter.mp hu with ⟨huS, hedvd⟩
      have hu_pos : 0 < u := by
        have := hS huS; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have hdvd : (u / e) ∣ u := Nat.div_dvd_of_dvd hedvd
      have hsub : (u / e).divisors ⊆ u.divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdvd, hu_pos.ne'⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hD u huS)
    let c' : ℕ → ℂ := fun m => c m * (jacobiSym (m : ℤ) (e₁ * e₂) : ℂ)
    have hc' : ∀ m ∈ S_m, ‖c' m‖ ≤ 1 := fun m hm => by
      dsimp only [c']; rw [norm_mul, Complex.norm_intCast]
      have hj : (|jacobiSym (m : ℤ) (e₁ * e₂)| : ℝ) ≤ 1 := by
        have : |jacobiSym (m : ℤ) (e₁ * e₂)| ≤ 1 := by
          rcases jacobiSym.trichotomy (m : ℤ) (e₁ * e₂) with h | h | h <;> simp [h]
        exact_mod_cast this
      calc ‖c m‖ * |(jacobiSym (m : ℤ) (e₁ * e₂) : ℝ)| ≤ 1 * 1 :=
            mul_le_mul (hc m hm) (by exact_mod_cast hj) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    let w₁' : ℕ → ℂ := fun v => if Nat.Coprime v e₂ then w₁ (e₁ * v) else 0
    let w₂' : ℕ → ℂ := fun v => if Nat.Coprime e₁ v then w₂ (e₂ * v) else 0
    have hinj1 : Set.InjOn (· / e₁) ↑(S₁.filter (fun u => e₁ ∣ u)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
    have hinj2 : Set.InjOn (· / e₂) ↑(S₂.filter (fun u => e₂ ∣ u)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hy).2, hxy]
    have hsum_eq :
        (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
          if Nat.Coprime u₁ u₂ then
            w₁ u₁ * w₂ u₂ * (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) else 0) =
        ∑ v₁ ∈ V₁, ∑ v₂ ∈ V₂,
          if Nat.Coprime v₁ v₂ then
            w₁' v₁ * w₂' v₂ * (∑ m ∈ S_m, c' m * (jacobiSym (m : ℤ) (v₁ * v₂) : ℂ)) else 0 := by
      dsimp only [V₁, V₂]
      rw [Finset.sum_image hinj1]
      apply Finset.sum_congr rfl; intro u₁ hu1
      rw [Finset.sum_image hinj2]
      apply Finset.sum_congr rfl; intro u₂ hu2
      have hd1 := (Finset.mem_filter.mp hu1).2
      have hd2 := (Finset.mem_filter.mp hu2).2
      have hu1_eq : e₁ * (u₁ / e₁) = u₁ := Nat.mul_div_cancel' hd1
      have hu2_eq : e₂ * (u₂ / e₂) = u₂ := Nat.mul_div_cancel' hd2
      have hcop_iff : Nat.Coprime u₁ u₂ ↔
          (Nat.Coprime (u₁ / e₁) e₂ ∧ Nat.Coprime e₁ (u₂ / e₂) ∧ Nat.Coprime (u₁ / e₁) (u₂ / e₂)) := by
        conv_lhs => rw [← hu1_eq, ← hu2_eq]
        rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
        exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, h3⟩⟩ => ⟨h2, h1, h3⟩,
               fun ⟨h2, h1, h3⟩ => ⟨⟨hcop_e, h1⟩, ⟨h2, h3⟩⟩⟩
      dsimp only [w₁', w₂', c']
      rw [hu1_eq, hu2_eq]
      by_cases h1 : Nat.Coprime (u₁ / e₁) e₂
      · by_cases h2 : Nat.Coprime e₁ (u₂ / e₂)
        · by_cases h3 : Nat.Coprime (u₁ / e₁) (u₂ / e₂)
          · have hc12 : Nat.Coprime u₁ u₂ := hcop_iff.mpr ⟨h1, h2, h3⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc12), ite_eq_left_of_eq_true _ _ (eq_true h1),
              ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true h3)]
            refine congrArg (w₁ u₁ * w₂ u₂ * ·) (Finset.sum_congr rfl (fun m _ => ?_))
            have hprod : u₁ * u₂ = (e₁ * e₂) * ((u₁ / e₁) * (u₂ / e₂)) := by
              conv_lhs => rw [← hu1_eq, ← hu2_eq]
              ring
            have : NeZero (e₁ * e₂) := ⟨(mul_pos he1_pos he2_pos).ne'⟩
            have hu1_p : 0 < u₁ := by
              have := hS1 (Finset.mem_filter.mp hu1).1
              simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1
            have hu2_p : 0 < u₂ := by
              have := hS2 (Finset.mem_filter.mp hu2).1
              simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1
            have hv1_p : 0 < u₁ / e₁ := Nat.div_pos (Nat.le_of_dvd hu1_p hd1) he1_pos
            have hv2_p : 0 < u₂ / e₂ := Nat.div_pos (Nat.le_of_dvd hu2_p hd2) he2_pos
            have : NeZero ((u₁ / e₁) * (u₂ / e₂)) := ⟨(mul_pos hv1_p hv2_p).ne'⟩
            rw [hprod, jacobiSym.mul_right, Int.cast_mul]; ring
          · have hnc : ¬ Nat.Coprime u₁ u₂ := fun hc => h3 (hcop_iff.mp hc).2.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnc), ite_eq_right_of_eq_false _ _ (eq_false h3)]
        · have hnc : ¬ Nat.Coprime u₁ u₂ := fun hc => h2 (hcop_iff.mp hc).2.1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnc), ite_eq_right_of_eq_false _ _ (eq_false h2),
            mul_zero, zero_mul, ite_self]
      · have hnc : ¬ Nat.Coprime u₁ u₂ := fun hc => h1 (hcop_iff.mp hc).1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnc), ite_eq_right_of_eq_false _ _ (eq_false h1),
          zero_mul, zero_mul, ite_self]
    have hnorm1 : (∑ v₁ ∈ V₁, ‖w₁' v₁‖ ^ 2) ≤ ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2 := by
      dsimp only [V₁]; rw [Finset.sum_image hinj1]
      refine Finset.sum_le_sum (fun u₁ hu1 => ?_)
      dsimp only [w₁']; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hu1).2]
      split_ifs
      · exact le_rfl
      · simp
    have hnorm2 : (∑ v₂ ∈ V₂, ‖w₂' v₂‖ ^ 2) ≤ ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2 := by
      dsimp only [V₂]; rw [Finset.sum_image hinj2]
      refine Finset.sum_le_sum (fun u₂ hu2 => ?_)
      dsimp only [w₂']; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hu2).2]
      split_ifs
      · exact le_rfl
      · simp
    rw [hsum_eq]
    have hbd := coprime_bilinear_bound hB1_nn hB2_nn hD_nn hQ1 hQ2 S_m hSm c' hc'
      V₁ V₂ (hV_sub hE₁ he₁ hS1) (hV_sub hE₂ he₂ hS2)
      (hV_div he1_pos hS1 hD1) (hV_div he2_pos hS2 hD2) w₁' w₂'
    refine hbd.trans ?_
    have h1 := Real.sqrt_le_sqrt hnorm1
    have h2 := Real.sqrt_le_sqrt hnorm2
    have hc_nn : 0 ≤ 2 * D_max * Real.sqrt (B₁ * B₂) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc_nn) h2 (Real.sqrt_nonneg _) (by positivity)
  · have hzero : (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
        if Nat.Coprime u₁ u₂ then
          w₁ u₁ * w₂ u₂ * (∑ m ∈ S_m, c m * (jacobiSym (m : ℤ) (u₁ * u₂) : ℂ)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u₁ hu1
      apply Finset.sum_eq_zero; intro u₂ hu2
      have hnc : ¬ Nat.Coprime u₁ u₂ := fun hc =>
        hcop_e ((hc.coprime_dvd_left (Finset.mem_filter.mp hu1).2).coprime_dvd_right (Finset.mem_filter.mp hu2).2)
      simp [hnc]
    rw [hzero, norm_zero]
    positivity

/-! ## Section 2: Heath-Brown exponent algebra -/

/-- Elementary four-term square-root bound:
`√((a₁ + b)(a₂ + b)) ≤ √(a₁ a₂) + √a₁ √b + √a₂ √b + b` for `a₁, a₂, b ≥ 0`. -/
lemma sqrt_prod_four_terms {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb : 0 ≤ b) :
    Real.sqrt ((a₁ + b) * (a₂ + b)) ≤
      Real.sqrt (a₁ * a₂) + Real.sqrt a₁ * Real.sqrt b + Real.sqrt a₂ * Real.sqrt b + b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : Real.sqrt (a₁ * a₂) ^ 2 = a₁ * a₂ := Real.sq_sqrt (mul_nonneg ha₁ ha₂)
  have h2 : (Real.sqrt a₁ * Real.sqrt b) ^ 2 = a₁ * b := by
    rw [mul_pow, Real.sq_sqrt ha₁, Real.sq_sqrt hb]
  have h3 : (Real.sqrt a₂ * Real.sqrt b) ^ 2 = a₂ * b := by
    rw [mul_pow, Real.sq_sqrt ha₂, Real.sq_sqrt hb]
  have hcross : 0 ≤ 2 * (Real.sqrt (a₁ * a₂) * (Real.sqrt a₁ * Real.sqrt b + Real.sqrt a₂ * Real.sqrt b + b) +
      (Real.sqrt a₁ * Real.sqrt b) * (Real.sqrt a₂ * Real.sqrt b + b) +
      (Real.sqrt a₂ * Real.sqrt b) * b) := by positivity
  nlinarith

/-- Core Heath-Brown exponent inequalities for `1 < ξ ≤ 2` and `M ≥ N₀ ^ (2 - 1 / ξ)`. -/
lemma heath_brown_rpow_bounds {ξ M N₀ : ℝ} (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2)
    (hN₀ : 1 ≤ N₀) (hM_ge : N₀ ^ (2 - 1 / ξ) ≤ M) :
    N₀ ≤ M ∧
    (∀ M₀ : ℝ, 0 < M₀ → M₀ ≤ N₀ ^ 2 / M →
      Real.sqrt M * M₀ ^ (ξ - 1 / 2) ≤ M ∧
      Real.sqrt M * M₀ ^ ((ξ - 1) / 2) * Real.sqrt N₀ ≤ M) ∧
    (∀ (j : ℕ) (M₀ : ℝ), (2 : ℝ) ^ j * (N₀ ^ 2 / M) ≤ M₀ →
      N₀ ^ 6 / (M₀ ^ 3 * M ^ 2) ≤ M * ((2 : ℝ) ^ j)⁻¹ ∧
      N₀ ^ 5 * M₀ ^ ξ / (M₀ ^ 3 * M ^ 2) ≤ M * ((2 : ℝ) ^ j)⁻¹ ∧
      N₀ ^ 5 * Real.sqrt N₀ * M₀ ^ (ξ / 2) / (M₀ ^ 3 * M ^ 2) ≤ M * ((2 : ℝ) ^ j)⁻¹) := by
  have hξ_pos : 0 < ξ := by linarith
  have hN₀_pos : 0 < N₀ := by linarith
  have hexp_ge1 : 1 ≤ 2 - 1 / ξ := by
    have : 1 / ξ ≤ 1 := (div_le_one hξ_pos).mpr hξ1.le
    linarith
  have hN₀_le_M : N₀ ≤ M := calc N₀ = N₀ ^ (1 : ℝ) := (Real.rpow_one N₀).symm
    _ ≤ N₀ ^ (2 - 1 / ξ) := Real.rpow_le_rpow_of_exponent_le hN₀ hexp_ge1
    _ ≤ M := hM_ge
  have hM_pos : 0 < M := lt_of_lt_of_le hN₀_pos hN₀_le_M
  have hkey1 : N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ) ≤ M := by
    have h1 : N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ) = (N₀ ^ (2 - 1 / ξ) / M) ^ ξ * M := by
      rw [Real.div_rpow (by positivity) hM_pos.le, ← Real.rpow_mul hN₀_pos.le]
      have hexp : (2 - 1 / ξ) * ξ = 2 * ξ - 1 := by field_simp [hξ_pos.ne']
      rw [hexp, div_eq_mul_inv _ (M ^ ξ), ← Real.rpow_neg hM_pos.le, mul_assoc,
        ← Real.rpow_add_one hM_pos.ne', show -ξ + 1 = 1 - ξ by ring]
    rw [h1]
    have hrat : N₀ ^ (2 - 1 / ξ) / M ≤ 1 := (div_le_one hM_pos).mpr hM_ge
    have hrat_pow : (N₀ ^ (2 - 1 / ξ) / M) ^ ξ ≤ 1 :=
      Real.rpow_le_one (by positivity) hrat hξ_pos.le
    nlinarith
  have hkey2 : N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2) ≤ M := by
    have h1 : N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2) = (N₀ ^ (2 - 1 / ξ) / M) ^ (ξ / 2) * M := by
      rw [Real.div_rpow (by positivity) hM_pos.le, ← Real.rpow_mul hN₀_pos.le]
      have hexp : (2 - 1 / ξ) * (ξ / 2) = ξ - 1 / 2 := by field_simp [hξ_pos.ne']
      rw [hexp, div_eq_mul_inv _ (M ^ (ξ / 2)), ← Real.rpow_neg hM_pos.le, mul_assoc,
        ← Real.rpow_add_one hM_pos.ne', show -(ξ / 2) + 1 = 1 - ξ / 2 by ring]
    rw [h1]
    have hrat : N₀ ^ (2 - 1 / ξ) / M ≤ 1 := (div_le_one hM_pos).mpr hM_ge
    have hrat_pow : (N₀ ^ (2 - 1 / ξ) / M) ^ (ξ / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) hrat (by positivity)
    nlinarith
  refine ⟨hN₀_le_M, ?_, ?_⟩
  · intro M₀ hM₀ hM₀_le
    constructor
    · have hpow : M₀ ^ (ξ - 1 / 2) ≤ (N₀ ^ 2 / M) ^ (ξ - 1 / 2) :=
        Real.rpow_le_rpow hM₀.le hM₀_le (by linarith)
      have heq : Real.sqrt M * (N₀ ^ 2 / M) ^ (ξ - 1 / 2) = N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ) := by
        rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hM_pos.le,
          show N₀ ^ 2 = N₀ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN₀_pos.le,
          show 2 * (ξ - 1 / 2) = 2 * ξ - 1 by ring,
          div_eq_mul_inv _ (M ^ (ξ - 1 / 2)), ← Real.rpow_neg hM_pos.le]
        calc M ^ (1 / 2 : ℝ) * (N₀ ^ (2 * ξ - 1) * M ^ (-(ξ - 1 / 2)))
            = N₀ ^ (2 * ξ - 1) * (M ^ (1 / 2 : ℝ) * M ^ (-(ξ - 1 / 2))) := by ring
          _ = N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ) := by
              rw [← Real.rpow_add hM_pos, show (1 / 2 : ℝ) + -(ξ - 1 / 2) = 1 - ξ by ring]
      calc Real.sqrt M * M₀ ^ (ξ - 1 / 2)
          ≤ Real.sqrt M * (N₀ ^ 2 / M) ^ (ξ - 1 / 2) := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
        _ = N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ) := heq
        _ ≤ M := hkey1
    · have hpow : M₀ ^ ((ξ - 1) / 2) ≤ (N₀ ^ 2 / M) ^ ((ξ - 1) / 2) :=
        Real.rpow_le_rpow hM₀.le hM₀_le (by linarith)
      have heq : Real.sqrt M * (N₀ ^ 2 / M) ^ ((ξ - 1) / 2) * Real.sqrt N₀ =
          N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hM_pos.le,
          show N₀ ^ 2 = N₀ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN₀_pos.le,
          show 2 * ((ξ - 1) / 2) = ξ - 1 by ring,
          div_eq_mul_inv _ (M ^ ((ξ - 1) / 2)), ← Real.rpow_neg hM_pos.le]
        calc M ^ (1 / 2 : ℝ) * (N₀ ^ (ξ - 1) * M ^ (-((ξ - 1) / 2))) * N₀ ^ (1 / 2 : ℝ)
            = (N₀ ^ (ξ - 1) * N₀ ^ (1 / 2 : ℝ)) * (M ^ (1 / 2 : ℝ) * M ^ (-((ξ - 1) / 2))) := by ring
          _ = N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2) := by
              rw [← Real.rpow_add hN₀_pos, ← Real.rpow_add hM_pos,
                show ξ - 1 + 1 / 2 = ξ - 1 / 2 by ring,
                show (1 / 2 : ℝ) + -((ξ - 1) / 2) = 1 - ξ / 2 by ring]
      calc Real.sqrt M * M₀ ^ ((ξ - 1) / 2) * Real.sqrt N₀
          ≤ Real.sqrt M * (N₀ ^ 2 / M) ^ ((ξ - 1) / 2) * Real.sqrt N₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2) := heq
        _ ≤ M := hkey2
  · intro j M₀ hM₀_ge
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) hM₀_ge
    refine ⟨?_, ?_, ?_⟩
    · have hcube : ((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ 3 ≤ M₀ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hM₀_ge 3
      have hdiv : N₀ ^ 6 / (M₀ ^ 3 * M ^ 2) ≤ N₀ ^ 6 / (((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ 3 * M ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hcube (sq_nonneg M))
      have heq : N₀ ^ 6 / (((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ 3 * M ^ 2) = M * (((2 : ℝ) ^ j) ^ 3)⁻¹ := by
        field_simp [h2j_pos.ne', hN₀_pos.ne', hM_pos.ne']
      have hinv : (((2 : ℝ) ^ j) ^ 3)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) h2j_pos]
        exact le_self_pow₀ h2j_ge1 (by norm_num)
      exact hdiv.trans (heq.le.trans (mul_le_mul_of_nonneg_left hinv hM_pos.le))
    · have hrew : N₀ ^ 5 * M₀ ^ ξ / (M₀ ^ 3 * M ^ 2) = N₀ ^ 5 / (M₀ ^ (3 - ξ) * M ^ 2) := by
        have hM3 : M₀ ^ (3 : ℕ) = M₀ ^ (3 : ℝ) := (Real.rpow_natCast M₀ 3).symm
        rw [hM3, div_eq_div_iff (by positivity) (by positivity)]
        calc N₀ ^ 5 * M₀ ^ ξ * (M₀ ^ (3 - ξ) * M ^ 2)
            = N₀ ^ 5 * (M₀ ^ ξ * M₀ ^ (3 - ξ)) * M ^ 2 := by ring
          _ = N₀ ^ 5 * M₀ ^ (3 : ℝ) * M ^ 2 := by rw [← Real.rpow_add hM₀_pos, show ξ + (3 - ξ) = 3 by ring]
          _ = N₀ ^ 5 * (M₀ ^ (3 : ℝ) * M ^ 2) := by ring
      rw [hrew]
      have hpow : ((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ (3 - ξ) ≤ M₀ ^ (3 - ξ) :=
        Real.rpow_le_rpow (by positivity) hM₀_ge (by linarith)
      have hdiv : N₀ ^ 5 / (M₀ ^ (3 - ξ) * M ^ 2) ≤
          N₀ ^ 5 / (((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ (3 - ξ) * M ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hpow (sq_nonneg M))
      have heq : N₀ ^ 5 / (((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ (3 - ξ) * M ^ 2) =
          (N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ)) * (((2 : ℝ) ^ j) ^ (3 - ξ))⁻¹ := by
        rw [Real.mul_rpow h2j_pos.le (by positivity), Real.div_rpow (by positivity) hM_pos.le,
          show N₀ ^ 2 = N₀ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN₀_pos.le,
          show N₀ ^ 5 = N₀ ^ (5 : ℝ) by norm_cast, show M ^ 2 = M ^ (2 : ℝ) by norm_cast]
        rw [div_eq_iff (by positivity)]
        calc N₀ ^ (5 : ℝ)
            = (N₀ ^ (2 * ξ - 1) * N₀ ^ (2 * (3 - ξ))) * (M ^ (1 - ξ) * M ^ (-(3 - ξ) + 2)) *
                ((((2 : ℝ) ^ j) ^ (3 - ξ))⁻¹ * ((2 : ℝ) ^ j) ^ (3 - ξ)) := by
              rw [← Real.rpow_add hN₀_pos, ← Real.rpow_add hM_pos, inv_mul_cancel₀ (by positivity)]
              have h1 : 2 * ξ - 1 + 2 * (3 - ξ) = (5 : ℝ) := by ring
              have h2 : 1 - ξ + (-(3 - ξ) + 2) = (0 : ℝ) := by ring
              rw [h1, h2, Real.rpow_zero]; ring
          _ = N₀ ^ (2 * ξ - 1) * M ^ (1 - ξ) * (((2 : ℝ) ^ j) ^ (3 - ξ))⁻¹ *
                (((2 : ℝ) ^ j) ^ (3 - ξ) * (N₀ ^ (2 * (3 - ξ)) / M ^ (3 - ξ)) * M ^ (2 : ℝ)) := by
              rw [div_eq_mul_inv _ (M ^ (3 - ξ)), ← Real.rpow_neg hM_pos.le,
                show -(3 - ξ) + 2 = -(3 - ξ) + (2 : ℝ) by rfl, Real.rpow_add hM_pos]; ring
      have hinv : (((2 : ℝ) ^ j) ^ (3 - ξ))⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) h2j_pos]
        calc (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((2 : ℝ) ^ j) ^ (3 - ξ) := Real.rpow_le_rpow_of_exponent_le h2j_ge1 (by linarith)
      exact hdiv.trans (heq.le.trans (mul_le_mul hkey1 hinv (by positivity) hM_pos.le))
    · have hrew : N₀ ^ 5 * Real.sqrt N₀ * M₀ ^ (ξ / 2) / (M₀ ^ 3 * M ^ 2) =
          N₀ ^ (11 / 2 : ℝ) / (M₀ ^ (3 - ξ / 2) * M ^ 2) := by
        have hN : N₀ ^ 5 * Real.sqrt N₀ = N₀ ^ (11 / 2 : ℝ) := by
          rw [show N₀ ^ 5 = N₀ ^ (5 : ℝ) by norm_cast, Real.sqrt_eq_rpow, ← Real.rpow_add hN₀_pos]
          norm_num
        have hM3 : M₀ ^ (3 : ℕ) = M₀ ^ (3 : ℝ) := (Real.rpow_natCast M₀ 3).symm
        rw [hN, hM3, div_eq_div_iff (by positivity) (by positivity)]
        calc N₀ ^ (11 / 2 : ℝ) * M₀ ^ (ξ / 2) * (M₀ ^ (3 - ξ / 2) * M ^ 2)
            = N₀ ^ (11 / 2 : ℝ) * (M₀ ^ (ξ / 2) * M₀ ^ (3 - ξ / 2)) * M ^ 2 := by ring
          _ = N₀ ^ (11 / 2 : ℝ) * M₀ ^ (3 : ℝ) * M ^ 2 := by
              rw [← Real.rpow_add hM₀_pos, show ξ / 2 + (3 - ξ / 2) = 3 by ring]
          _ = N₀ ^ (11 / 2 : ℝ) * (M₀ ^ (3 : ℝ) * M ^ 2) := by ring
      rw [hrew]
      have hpow : ((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ (3 - ξ / 2) ≤ M₀ ^ (3 - ξ / 2) :=
        Real.rpow_le_rpow (by positivity) hM₀_ge (by linarith)
      have hdiv : N₀ ^ (11 / 2 : ℝ) / (M₀ ^ (3 - ξ / 2) * M ^ 2) ≤
          N₀ ^ (11 / 2 : ℝ) / (((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ (3 - ξ / 2) * M ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hpow (sq_nonneg M))
      have heq : N₀ ^ (11 / 2 : ℝ) / (((2 : ℝ) ^ j * (N₀ ^ 2 / M)) ^ (3 - ξ / 2) * M ^ 2) =
          (N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2)) * (((2 : ℝ) ^ j) ^ (3 - ξ / 2))⁻¹ := by
        rw [Real.mul_rpow h2j_pos.le (by positivity), Real.div_rpow (by positivity) hM_pos.le,
          show N₀ ^ 2 = N₀ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hN₀_pos.le,
          show M ^ 2 = M ^ (2 : ℝ) by norm_cast]
        rw [div_eq_iff (by positivity)]
        calc N₀ ^ (11 / 2 : ℝ)
            = (N₀ ^ (ξ - 1 / 2) * N₀ ^ (2 * (3 - ξ / 2))) * (M ^ (1 - ξ / 2) * M ^ (-(3 - ξ / 2) + 2)) *
                ((((2 : ℝ) ^ j) ^ (3 - ξ / 2))⁻¹ * ((2 : ℝ) ^ j) ^ (3 - ξ / 2)) := by
              rw [← Real.rpow_add hN₀_pos, ← Real.rpow_add hM_pos, inv_mul_cancel₀ (by positivity)]
              have h1 : ξ - 1 / 2 + 2 * (3 - ξ / 2) = (11 / 2 : ℝ) := by ring
              have h2 : 1 - ξ / 2 + (-(3 - ξ / 2) + 2) = (0 : ℝ) := by ring
              rw [h1, h2, Real.rpow_zero]; ring
          _ = N₀ ^ (ξ - 1 / 2) * M ^ (1 - ξ / 2) * (((2 : ℝ) ^ j) ^ (3 - ξ / 2))⁻¹ *
                (((2 : ℝ) ^ j) ^ (3 - ξ / 2) * (N₀ ^ (2 * (3 - ξ / 2)) / M ^ (3 - ξ / 2)) * M ^ (2 : ℝ)) := by
              rw [div_eq_mul_inv _ (M ^ (3 - ξ / 2)), ← Real.rpow_neg hM_pos.le,
                show -(3 - ξ / 2) + 2 = -(3 - ξ / 2) + (2 : ℝ) by rfl, Real.rpow_add hM_pos]; ring
      have hinv : (((2 : ℝ) ^ j) ^ (3 - ξ / 2))⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) h2j_pos]
        calc (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((2 : ℝ) ^ j) ^ (3 - ξ / 2) := Real.rpow_le_rpow_of_exponent_le h2j_ge1 (by linarith)
      exact hdiv.trans (heq.le.trans (mul_le_mul hkey2 hinv (by positivity) hM_pos.le))

/-! ## Section 3: Universal dyadic-divisor + `C^2` Fourier separation engine -/

/-- Helper: swap `e₁ ∈ u₁.divisors, e₂ ∈ u₂.divisors` outside `u₁ ∈ S₁, u₂ ∈ S₂, m₀ ∈ S_m`. -/
private lemma swap_divisors_trilinear {N' : ℕ}
    (S₁ S₂ S_m : Finset ℕ) (hS1 : S₁ ⊆ oddSqf N') (hS2 : S₂ ⊆ oddSqf N')
    (w₁ w₂ : ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ S_m, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) * F e₁ e₂ m₀ u₁ u₂
      else 0) =
      ∑ e₁ ∈ Finset.Icc 1 N', ∑ e₂ ∈ Finset.Icc 1 N',
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
            ∑ m₀ ∈ S_m, F e₁ e₂ m₀ u₁ u₂ * w₁ u₁ * w₂ u₂ *
              (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0) := by
  have hS1_pos : ∀ u ∈ S₁, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hS2_pos : ∀ u ∈ S₂, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS2 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hstep1 : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ S_m, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) * F e₁ e₂ m₀ u₁ u₂
      else 0) =
      ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ e₁ ∈ Finset.Icc 1 N', ∑ e₂ ∈ Finset.Icc 1 N',
        if e₁ ∣ u₁ ∧ e₂ ∣ u₂ then
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ∑ m₀ ∈ S_m, F e₁ e₂ m₀ u₁ u₂ * w₁ u₁ * w₂ u₂ *
              (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)
        else 0 := by
    apply Finset.sum_congr rfl; intro u₁ hu1
    apply Finset.sum_congr rfl; intro u₂ hu2
    have hd1_eq : u₁.divisors = (Finset.Icc 1 N').filter (fun e => e ∣ u₁) := by
      ext e; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (hS1_pos u₁ hu1).1,
              (Nat.le_of_dvd (hS1_pos u₁ hu1).1 hd).trans (hS1_pos u₁ hu1).2⟩, hd⟩,
             fun ⟨_, hd⟩ => ⟨hd, (hS1_pos u₁ hu1).1.ne'⟩⟩
    have hd2_eq : u₂.divisors = (Finset.Icc 1 N').filter (fun e => e ∣ u₂) := by
      ext e; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (hS2_pos u₂ hu2).1,
              (Nat.le_of_dvd (hS2_pos u₂ hu2).1 hd).trans (hS2_pos u₂ hu2).2⟩, hd⟩,
             fun ⟨_, hd⟩ => ⟨hd, (hS2_pos u₂ hu2).1.ne'⟩⟩
    by_cases hcop : Nat.Coprime u₁ u₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), hd1_eq, hd2_eq, Finset.mul_sum]
      calc (∑ m₀ ∈ S_m, w₁ u₁ * w₂ u₂ * ((jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
            ∑ e₁ ∈ (Finset.Icc 1 N').filter (fun e => e ∣ u₁),
              ∑ e₂ ∈ (Finset.Icc 1 N').filter (fun e => e ∣ u₂),
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) * F e₁ e₂ m₀ u₁ u₂))
          = ∑ m₀ ∈ S_m, ∑ e₁ ∈ Finset.Icc 1 N', ∑ e₂ ∈ Finset.Icc 1 N',
              if e₁ ∣ u₁ ∧ e₂ ∣ u₂ then
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  (F e₁ e₂ m₀ u₁ u₂ * w₁ u₁ * w₂ u₂ * (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ))
              else 0 := by
            apply Finset.sum_congr rfl; intro m₀ _
            rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e₁ _
            by_cases he1 : e₁ ∣ u₁
            · rw [ite_eq_left_of_eq_true _ _ (eq_true he1), Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro e₂ _
              by_cases he2 : e₂ ∣ u₂
              · rw [ite_eq_left_of_eq_true _ _ (eq_true he2),
                    ite_eq_left_of_eq_true _ _ (eq_true ⟨he1, he2⟩)]; ring
              · rw [ite_eq_right_of_eq_false _ _ (eq_false he2),
                    ite_eq_right_of_eq_false _ _ (eq_false (fun h => he2 h.2))]; ring
            · rw [ite_eq_right_of_eq_false _ _ (eq_false he1), mul_zero, mul_zero]
              symm; apply Finset.sum_eq_zero; intro e₂ _
              rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => he1 h.1))]
        _ = ∑ e₁ ∈ Finset.Icc 1 N', ∑ m₀ ∈ S_m, ∑ e₂ ∈ Finset.Icc 1 N', _ := Finset.sum_comm
        _ = ∑ e₁ ∈ Finset.Icc 1 N', ∑ e₂ ∈ Finset.Icc 1 N', ∑ m₀ ∈ S_m, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := by
            apply Finset.sum_congr rfl; intro e₁ _; apply Finset.sum_congr rfl; intro e₂ _
            by_cases he : e₁ ∣ u₁ ∧ e₂ ∣ u₂
            · rw [ite_eq_left_of_eq_true _ _ (eq_true he), Finset.mul_sum]
              apply Finset.sum_congr rfl; intro m₀ _
              rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
              apply Finset.sum_eq_zero; intro m₀ _; rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
      symm; apply Finset.sum_eq_zero; intro e₁ _; apply Finset.sum_eq_zero; intro e₂ _
      split_ifs
      · rw [Finset.sum_eq_zero (fun m₀ _ => mul_zero _), mul_zero]
      · rfl
  rw [hstep1]
  have hsw : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℂ),
      (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ e₁ ∈ Finset.Icc 1 N', ∑ e₂ ∈ Finset.Icc 1 N', f u₁ u₂ e₁ e₂) =
      ∑ e₁ ∈ Finset.Icc 1 N', ∑ e₂ ∈ Finset.Icc 1 N', ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, f u₁ u₂ e₁ e₂ := fun f => by
    calc _ = ∑ u₁ ∈ S₁, ∑ e₁ ∈ Finset.Icc 1 N', ∑ u₂ ∈ S₂, ∑ e₂ ∈ Finset.Icc 1 N', f u₁ u₂ e₁ e₂ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e₁ ∈ Finset.Icc 1 N', ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ e₂ ∈ Finset.Icc 1 N', f u₁ u₂ e₁ e₂ := Finset.sum_comm
      _ = ∑ e₁ ∈ Finset.Icc 1 N', ∑ u₁ ∈ S₁, ∑ e₂ ∈ Finset.Icc 1 N', ∑ u₂ ∈ S₂, f u₁ u₂ e₁ e₂ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hsw]
  apply Finset.sum_congr rfl; intro e₁ _; apply Finset.sum_congr rfl; intro e₂ _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro u₁ _
  by_cases he1 : e₁ ∣ u₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he1), Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro u₂ _
    by_cases he2 : e₂ ∣ u₂
    · rw [ite_eq_left_of_eq_true _ _ (eq_true he2), ite_eq_left_of_eq_true _ _ (eq_true ⟨he1, he2⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false he2), ite_eq_right_of_eq_false _ _ (eq_false (fun h => he2 h.2))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he1)]
    apply Finset.sum_eq_zero; intro u₂ _; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => he1 h.1))]

/-- Helper: single dyadic `(j₁, j₂)` block bound inside `divisors_trilinear_C2_dyadic_bound`. -/
private lemma dyadic_e1_e2_block_bound {N' M_hi j₁ j₂ : ℕ} {N'_r D_max B_blk B₁ B₂ : ℝ}
    (hNr_pos : 0 < N'_r) (hD_nn : 0 ≤ D_max) (hB_nn : 0 ≤ B_blk) (hB1_nn : 0 ≤ B₁) (hB2_nn : 0 ≤ B₂)
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf N') (hS2 : S₂ ⊆ oddSqf N')
    (hS1_rng : ∀ u ∈ S₁, N'_r ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * N'_r)
    (hS2_rng : ∀ u ∈ S₂, N'_r ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * N'_r)
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (S_m : Finset ℕ) (hSm : S_m ⊆ oddSqf M_hi)
    (w₁ w₂ : ℕ → ℂ) (Φ : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hQ1 : QuadSieveBound M_hi (N' / 2 ^ j₁) B₁)
    (hQ2 : QuadSieveBound M_hi (N' / 2 ^ j₂) B₂)
    (hC2 : ∀ e₁ ∈ (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N'),
      ∀ e₂ ∈ (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N'),
      ∀ m₀ ∈ S_m,
        ∃ F' F'' : ℝ → ℝ,
          (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (Φ e₁ e₂ m₀) (F' t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t) ∧
          ContinuousOn F'' (Set.Icc (0 : ℝ) 2) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 2, |Φ e₁ e₂ m₀ t| ≤ B_blk ∧ |F' t| ≤ B_blk ∧ |F'' t| ≤ B_blk) :
    ‖∑ e₁ ∈ (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N'),
      ∑ e₂ ∈ (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N'),
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
            ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ) * w₁ u₁ * w₂ u₂ *
              (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)‖ ≤
      80 * D_max ^ 2 * (B_blk * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ * B₂)) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
  have hS1_pos : ∀ u ∈ S₁, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS1 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  have hS2_pos : ∀ u ∈ S₂, 0 < u ∧ u ≤ N' := fun u hu => by
    have hm := hS2 hu; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm; exact hm.1
  let tFun : ℕ → ℝ := fun u => Real.log ((u : ℝ) / N'_r)
  have ht_mem : ∀ {S : Finset ℕ}, (∀ u ∈ S, N'_r ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * N'_r) →
      ∀ u ∈ S, tFun u ∈ Set.Icc (0 : ℝ) 1 := by
    intro S hS u hu
    dsimp only [tFun]
    have h1 : (1 : ℝ) ≤ (u : ℝ) / N'_r := (one_le_div hNr_pos).mpr (hS u hu).1
    have h2 : (u : ℝ) / N'_r ≤ 2 := (div_le_iff₀ hNr_pos).mpr (hS u hu).2
    refine ⟨Real.log_nonneg h1, ?_⟩
    calc Real.log ((u : ℝ) / N'_r) ≤ Real.log 2 := Real.log_le_log (by positivity) h2
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  set I₁ := (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N')
  set I₂ := (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N')
  have hE1 : 1 ≤ 2 ^ j₁ := Nat.one_le_pow j₁ 2 (by norm_num)
  have hE2 : 1 ≤ 2 ^ j₂ := Nat.one_le_pow j₂ 2 (by norm_num)
  have hpair_bd : ∀ e₁ ∈ I₁, ∀ e₂ ∈ I₂,
      ‖(ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
        ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
          ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (tFun u₁ + tFun u₂) : ℂ) * w₁ u₁ * w₂ u₂ *
            (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)‖ ≤
        80 * B_blk * D_max * Real.sqrt (B₁ * B₂) *
          Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2) *
          Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2) := by
    intro e₁ he₁ e₂ he₂
    have he1_ge : 2 ^ j₁ ≤ e₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₁).1).1
    have he2_ge : 2 ^ j₂ ≤ e₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₂).1).1
    have hmu1 : ‖(ArithmeticFunction.moebius e₁ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius e₁| ≤ 1 := by
        by_cases hs : Squarefree e₁
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
      exact_mod_cast this
    have hmu2 : ‖(ArithmeticFunction.moebius e₂ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |ArithmeticFunction.moebius e₂| ≤ 1 := by
        by_cases hs : Squarefree e₂
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
      exact_mod_cast this
    rw [norm_mul, norm_mul]
    classical
    have hF_choice : ∀ m₀ : ℕ, ∃ F' F'' : ℝ → ℝ,
        m₀ ∈ S_m →
          (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (Φ e₁ e₂ m₀) (F' t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t) ∧
          ContinuousOn F'' (Set.Icc (0 : ℝ) 2) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 2, |Φ e₁ e₂ m₀ t| ≤ B_blk ∧ |F' t| ≤ B_blk ∧ |F'' t| ≤ B_blk := by
      intro m₀
      by_cases hm : m₀ ∈ S_m
      · obtain ⟨F', F'', h1, h2, h3, h4⟩ := hC2 e₁ he₁ e₂ he₂ m₀ hm
        exact ⟨F', F'', fun _ => ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨fun _ => 0, fun _ => 0, fun h => (hm h).elim⟩
    choose F' F'' hFF using hF_choice
    set M_bi : ℝ := 2 * D_max * Real.sqrt (B₁ * B₂) *
      Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2) *
      Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2)
    have htri := trilinear_separate_C2
      (S₁.filter (fun u => e₁ ∣ u)) (S₂.filter (fun u => e₂ ∣ u)) S_m
      tFun tFun
      (fun u hu => ht_mem hS1_rng u (Finset.mem_filter.mp hu).1)
      (fun u hu => ht_mem hS2_rng u (Finset.mem_filter.mp hu).1)
      w₁ w₂ (fun u₁ u₂ m₀ => if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)
      (F := fun m₀ => Φ e₁ e₂ m₀) (F' := F') (F'' := F'')
      hB_nn (by positivity : 0 ≤ M_bi)
      (fun m₀ hm => (hFF m₀ hm).1) (fun m₀ hm => (hFF m₀ hm).2.1)
      (fun m₀ hm => (hFF m₀ hm).2.2.1) (fun m₀ hm => (hFF m₀ hm).2.2.2)
      (fun α β γ hα hβ hγ => by
        have hrew_bi : (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
            ∑ m₀ ∈ S_m, α u₁ * β u₂ * γ m₀ * w₁ u₁ * w₂ u₂ *
              (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)) =
            ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
              if Nat.Coprime u₁ u₂ then
                (α u₁ * w₁ u₁) * (β u₂ * w₂ u₂) * ∑ m₀ ∈ S_m, γ m₀ * (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ)
              else 0 := by
          apply Finset.sum_congr rfl; intro u₁ _; apply Finset.sum_congr rfl; intro u₂ _
          by_cases hcop : Nat.Coprime u₁ u₂
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), Finset.mul_sum]
            apply Finset.sum_congr rfl; intro m₀ _; rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]; ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
            apply Finset.sum_eq_zero; intro m₀ _; rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]; ring
        rw [hrew_bi]
        have hcb := coprime_bilinear_div_bound hE1 hE2 he1_ge he2_ge hB1_nn hB2_nn hD_nn
          hQ1 hQ2 S_m hSm γ hγ S₁ S₂ hS1 hS2 hD1 hD2
          (fun u => α u * w₁ u) (fun u => β u * w₂ u)
        refine hcb.trans ?_
        have hn1 : (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖α u₁ * w₁ u₁‖ ^ 2) ≤
            ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2 :=
          Finset.sum_le_sum (fun u₁ hu1 => by
            rw [norm_mul, mul_pow]
            have h1 : ‖α u₁‖ ^ 2 ≤ 1 := by have := hα u₁ hu1; nlinarith [norm_nonneg (α u₁)]
            nlinarith [sq_nonneg ‖w₁ u₁‖])
        have hn2 : (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖β u₂ * w₂ u₂‖ ^ 2) ≤
            ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2 :=
          Finset.sum_le_sum (fun u₂ hu2 => by
            rw [norm_mul, mul_pow]
            have h2 : ‖β u₂‖ ^ 2 ≤ 1 := by have := hβ u₂ hu2; nlinarith [norm_nonneg (β u₂)]
            nlinarith [sq_nonneg ‖w₂ u₂‖])
        dsimp only [M_bi]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn1) (by positivity))
          (Real.sqrt_le_sqrt hn2) (Real.sqrt_nonneg _) (by positivity))
    calc ‖(ArithmeticFunction.moebius e₁ : ℂ)‖ * ‖(ArithmeticFunction.moebius e₂ : ℂ)‖ *
          ‖∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
            ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (tFun u₁ + tFun u₂) : ℂ) * w₁ u₁ * w₂ u₂ *
              (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)‖
        ≤ (1 * 1) * (40 * B_blk * M_bi) :=
          mul_le_mul (mul_le_mul hmu1 hmu2 (norm_nonneg _) zero_le_one) htri (norm_nonneg _) (by norm_num)
      _ = 80 * B_blk * D_max * Real.sqrt (B₁ * B₂) *
            Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2) *
            Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2) := by dsimp only [M_bi]; ring
  have hsum1 : (∑ e₁ ∈ I₁, Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2)) ≤
      Real.sqrt ((2 ^ j₁ : ℕ) : ℝ) * Real.sqrt D_max * Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)).trans ?_
    exact sum_dyadic_divisors_l2_le hD_nn S₁ (fun u hu => (hS1_pos u hu).1) hD1 w₁
  have hsum2 : (∑ e₂ ∈ I₂, Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2)) ≤
      Real.sqrt ((2 ^ j₂ : ℕ) : ℝ) * Real.sqrt D_max * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)).trans ?_
    exact sum_dyadic_divisors_l2_le hD_nn S₂ (fun u hu => (hS2_pos u hu).1) hD2 w₂
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))).trans ?_
  calc ∑ e₁ ∈ I₁, ∑ e₂ ∈ I₂,
        ‖(ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
            ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (tFun u₁ + tFun u₂) : ℂ) * w₁ u₁ * w₂ u₂ *
              (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)‖
      ≤ ∑ e₁ ∈ I₁, ∑ e₂ ∈ I₂,
          (80 * B_blk * D_max * Real.sqrt (B₁ * B₂) *
            Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2) *
            Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2)) :=
        Finset.sum_le_sum (fun e₁ he₁ => Finset.sum_le_sum (fun e₂ he₂ => hpair_bd e₁ he₁ e₂ he₂))
    _ = (80 * B_blk * D_max * Real.sqrt (B₁ * B₂)) *
          (∑ e₁ ∈ I₁, Real.sqrt (∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ‖w₁ u₁‖ ^ 2)) *
          (∑ e₂ ∈ I₂, Real.sqrt (∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u), ‖w₂ u₂‖ ^ 2)) := by
        rw [Finset.mul_sum I₁, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro e₁ _
        rw [Finset.mul_sum]
    _ ≤ (80 * B_blk * D_max * Real.sqrt (B₁ * B₂)) *
          (Real.sqrt ((2 ^ j₁ : ℕ) : ℝ) * Real.sqrt D_max * Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2)) *
          (Real.sqrt ((2 ^ j₂ : ℕ) : ℝ) * Real.sqrt D_max * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) := by
        have hc_nn : 0 ≤ 80 * B_blk * D_max * Real.sqrt (B₁ * B₂) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum1 hc_nn) hsum2
          (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (by positivity)
    _ = 80 * D_max * (Real.sqrt D_max * Real.sqrt D_max) *
          (B_blk * (Real.sqrt ((2 ^ j₁ : ℕ) : ℝ) * Real.sqrt ((2 ^ j₂ : ℕ) : ℝ)) * Real.sqrt (B₁ * B₂)) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by ring
    _ = 80 * D_max ^ 2 * (B_blk * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ * B₂)) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
        rw [Real.mul_self_sqrt hD_nn, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]; ring

/-- **Universal dyadic-divisor + `C^2` Fourier separation + quadratic large sieve engine**:
handles the `(u₁, u₂, m₀, e₁ ∣ u₁, e₂ ∣ u₂)` sum for all three Heath-Brown error slices
(`M₃` tail, `M₃` remainder, and `M₄` remainder) in one shot. -/
theorem divisors_trilinear_C2_dyadic_bound {N' M_hi : ℕ} {N'_r D_max : ℝ}
    (hN' : 1 ≤ N') (hNr_pos : 0 < N'_r) (hD_nn : 0 ≤ D_max)
    (S₁ S₂ : Finset ℕ) (hS1 : S₁ ⊆ oddSqf N') (hS2 : S₂ ⊆ oddSqf N')
    (hS1_rng : ∀ u ∈ S₁, N'_r ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * N'_r)
    (hS2_rng : ∀ u ∈ S₂, N'_r ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * N'_r)
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (S_m : Finset ℕ) (hSm : S_m ⊆ oddSqf M_hi)
    (w₁ w₂ : ℕ → ℂ)
    (Φ : ℕ → ℕ → ℕ → ℝ → ℝ)
    (B_dyad : ℕ → ℕ → ℝ) (hB_dyad_nn : ∀ j₁ j₂, 0 ≤ B_dyad j₁ j₂)
    (B₁ B₂ : ℕ → ℝ) (hB1_nn : ∀ j₁, 0 ≤ B₁ j₁) (hB2_nn : ∀ j₂, 0 ≤ B₂ j₂)
    (hQ1 : ∀ j₁ ∈ Finset.range (Nat.log 2 N' + 1), QuadSieveBound M_hi (N' / 2 ^ j₁) (B₁ j₁))
    (hQ2 : ∀ j₂ ∈ Finset.range (Nat.log 2 N' + 1), QuadSieveBound M_hi (N' / 2 ^ j₂) (B₂ j₂))
    (hC2 : ∀ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∀ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
      ∀ e₁ ∈ (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N'),
      ∀ e₂ ∈ (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N'),
      ∀ m₀ ∈ S_m,
        ∃ F' F'' : ℝ → ℝ,
          (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt (Φ e₁ e₂ m₀) (F' t) t) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t) ∧
          ContinuousOn F'' (Set.Icc (0 : ℝ) 2) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 2, |Φ e₁ e₂ m₀ t| ≤ B_dyad j₁ j₂ ∧ |F' t| ≤ B_dyad j₁ j₂ ∧ |F'' t| ≤ B_dyad j₁ j₂) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        w₁ u₁ * w₂ u₂ * ∑ m₀ ∈ S_m, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ)
      else 0‖ ≤
      80 * D_max ^ 2 *
        (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2) := by
  rw [swap_divisors_trilinear S₁ S₂ S_m hS1 hS2 w₁ w₂
      (fun e₁ e₂ m₀ u₁ u₂ => (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ))]
  rw [dyadic_Icc_partition hN']
  simp_rw [dyadic_Icc_partition hN']
  have hcomm_e1_j2 : ∀ j₁ : ℕ,
      (∑ e₁ ∈ (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N'),
        ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
          ∑ e₂ ∈ (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N'),
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
                ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ) * w₁ u₁ * w₂ u₂ *
                  (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)) =
      ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
        ∑ e₁ ∈ (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N'),
          ∑ e₂ ∈ (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N'),
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
                ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ) * w₁ u₁ * w₂ u₂ *
                  (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0) :=
    fun _ => Finset.sum_comm
  simp_rw [hcomm_e1_j2]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))).trans ?_
  have hle : (∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
      ‖∑ e₁ ∈ (Finset.Ico (2 ^ j₁) (2 * 2 ^ j₁)).filter (· ≤ N'),
        ∑ e₂ ∈ (Finset.Ico (2 ^ j₂) (2 * 2 ^ j₂)).filter (· ≤ N'),
          (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ∑ u₁ ∈ S₁.filter (fun u => e₁ ∣ u), ∑ u₂ ∈ S₂.filter (fun u => e₂ ∣ u),
              ∑ m₀ ∈ S_m, (Φ e₁ e₂ m₀ (Real.log ((u₁ : ℝ) / N'_r) + Real.log ((u₂ : ℝ) / N'_r)) : ℂ) * w₁ u₁ * w₂ u₂ *
                (if Nat.Coprime u₁ u₂ then (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) else 0)‖) ≤
      ∑ j₁ ∈ Finset.range (Nat.log 2 N' + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 N' + 1),
        (80 * D_max ^ 2 * (B_dyad j₁ j₂ * Real.sqrt ((2 ^ j₁ * 2 ^ j₂ : ℕ) : ℝ) * Real.sqrt (B₁ j₁ * B₂ j₂)) *
          Real.sqrt (∑ u₁ ∈ S₁, ‖w₁ u₁‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖w₂ u₂‖ ^ 2)) :=
    Finset.sum_le_sum (fun j₁ hj₁ => Finset.sum_le_sum (fun j₂ hj₂ =>
      dyadic_e1_e2_block_bound hNr_pos hD_nn (hB_dyad_nn j₁ j₂) (hB1_nn j₁) (hB2_nn j₂)
        S₁ S₂ hS1 hS2 hS1_rng hS2_rng hD1 hD2 S_m hSm w₁ w₂ Φ (hQ1 j₁ hj₁) (hQ2 j₂ hj₂) (hC2 j₁ hj₁ j₂ hj₂)))
  refine hle.trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j₁ _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

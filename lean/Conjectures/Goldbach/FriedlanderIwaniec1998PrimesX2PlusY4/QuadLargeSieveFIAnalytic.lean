import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIAnalyticBasis

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ## Section 4: 1D Fourier separation on `[0, 2]` via quadratic boundary cancellation -/

/-- Helper: 2× integration by parts gives `‖fourierCoeff gC n‖ ≤ 2 B / (π^2 n^2)` for `n ≠ 0`. -/
private lemma periodic_C2_fourierCoeff_nz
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
    exact (hG_deriv t ht).ofReal_comp
  have hG'_C_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ => (G' x : ℂ)) (G'' t : ℂ) t := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    exact (hG'_deriv t ht).ofReal_comp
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
  simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat, hnorm_w]
  have hpi_n : 0 < Real.pi * |(n : ℝ)| := mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hn))
  calc (1 / 2 : ℝ) * (1 / (Real.pi * |(n : ℝ)|) * (1 / (Real.pi * |(n : ℝ)|) *
        ‖∫ x in (0 : ℝ)..2, (G'' x : ℂ) * Complex.exp (ω * (x : ℂ))‖))
      ≤ (1 / 2 : ℝ) * (1 / (Real.pi * |(n : ℝ)|) * (1 / (Real.pi * |(n : ℝ)|) * (4 * B))) := by
        gcongr
    _ = (2 * B) / (Real.pi ^ 2 * (n : ℝ) ^ 2) := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        have habs_ne : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr hn_ne
        field_simp [hpi_ne, hn_ne, habs_ne]
        rw [sq_abs]
        ring

/-- Helper: any `c : ℤ → ℂ` with `‖c 0‖ ≤ 7 B` and `‖c n‖ ≤ 2 B / (π^2 n^2)` (`n ≠ 0`)
is absolutely summable with `∑' n, ‖c n‖ ≤ 10 B`. -/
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

/-- Helper: a `2`-periodic `C^2` function `G : ℝ → ℝ` on `[0, 2]` with `|G| ≤ 7 B` and `|G''| ≤ 2 B`
has absolutely summable Fourier series on `AddCircle 2` with `ℓ¹` norm `≤ 10 B`. -/
private lemma periodic_C2_fourier_expansion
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
    exact periodic_C2_fourierCoeff_nz hG02 hG'02 hG_deriv hG'_deriv hG''_cont hG''_bd n hn
  obtain ⟨hfc_sum_norm, hfc_l1⟩ := tsum_int_norm_le_of_inv_sq hB hfc_0 hfc_nz
  have hhasSum : HasSum (fun n : ℤ => fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n • fourier n) gC :=
    hasSum_fourier_series_of_summable (Summable.of_norm hfc_sum_norm)
  refine ⟨fun n => fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n, hfc_0, hfc_nz, hfc_sum_norm, hfc_l1, ?_⟩
  intro t ht
  have heval := (ContinuousMap.evalCLM ℂ (t : AddCircle (2 : ℝ))).hasSum hhasSum
  have htsum := heval.tsum_eq.symm
  have hg_val : gC (t : AddCircle (2 : ℝ)) = (G t : ℂ) := by
    by_cases ht2 : t < 2
    · change AddCircle.liftIco 2 0 (fun s : ℝ => (G s : ℂ)) (t : AddCircle (2 : ℝ)) = (G t : ℂ)
      exact AddCircle.liftIco_coe_apply (⟨ht.1, by linarith⟩ : t ∈ Set.Ico (0 : ℝ) (0 + 2))
    · have hteq : t = 2 := le_antisymm ht.2 (not_lt.mp ht2)
      subst hteq
      have hcoe : ((2 : ℝ) : AddCircle (2 : ℝ)) = ((0 : ℝ) : AddCircle (2 : ℝ)) := by
        rw [QuotientAddGroup.eq]; simp
      change gLift ((2 : ℝ) : AddCircle (2 : ℝ)) = (G 2 : ℂ)
      rw [hcoe]
      dsimp only [gLift]
      rw [AddCircle.liftIco_coe_apply (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Ico 0 (0 + 2)), hG02]
  change gC (t : AddCircle (2 : ℝ)) = _ at htsum
  rw [hg_val] at htsum
  rw [htsum]
  refine tsum_congr (fun n => ?_)
  change fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n * (fourier n (t : AddCircle (2 : ℝ)) : ℂ) = _
  rw [fourier_coe_apply]
  refine congrArg (fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n * ·) (congrArg Complex.exp ?_)
  push_cast; ring

/-- **1D Fourier separation for `C^2([0, 2])` functions**:
separates `F (t₁ x + t₂ y)` inside any bilinear form on `S₁ × S₂` with `t₁ x, t₂ y ∈ [0, 1]`. -/
theorem bilinear_separate_C2 {ι₁ ι₂ : Type*}
    (S₁ : Finset ι₁) (S₂ : Finset ι₂)
    (t₁ : ι₁ → ℝ) (t₂ : ι₂ → ℝ)
    (ht₁ : ∀ x ∈ S₁, t₁ x ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : ∀ y ∈ S₂, t₂ y ∈ Set.Icc (0 : ℝ) 1)
    (w₁ : ι₁ → ℂ) (w₂ : ι₂ → ℂ) (K : ι₁ → ι₂ → ℂ)
    {F F' F'' : ℝ → ℝ} {B M_bilin : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M_bilin)
    (hF' : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F (F' t) t)
    (hF'' : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt F' (F'' t) t)
    (hF''_cont : ContinuousOn F'' (Set.Icc (0 : ℝ) 2))
    (hF_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |F t| ≤ B ∧ |F' t| ≤ B ∧ |F'' t| ≤ B)
    (hbilin : ∀ (α : ι₁ → ℂ) (β : ι₂ → ℂ),
      (∀ x ∈ S₁, ‖α x‖ ≤ 1) → (∀ y ∈ S₂, ‖β y‖ ≤ 1) →
      ‖∑ x ∈ S₁, ∑ y ∈ S₂, α x * β y * w₁ x * w₂ y * K x y‖ ≤ M_bilin) :
    ‖∑ x ∈ S₁, ∑ y ∈ S₂, (F (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y‖ ≤
      40 * B * M_bilin := by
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
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G (G' t) t := by
    intro t ht
    have h1 := (hF' t ht).sub ((hasDerivAt_id t).const_mul a₁)
    have h2 := h1.sub ((hasDerivAt_pow 2 t).const_mul a₂)
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall (fun x => by simp [G]))).congr_deriv
      (by dsimp only [G']; ring)
  have hG'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 2, HasDerivAt G' (G'' t) t := by
    intro t ht
    have h1 := ((hF'' t ht).sub (hasDerivAt_const t a₁)).sub ((hasDerivAt_id t).const_mul (2 * a₂))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall (fun x => by simp [G']))).congr_deriv
      (by dsimp only [G'']; ring)
  have hG''_cont : ContinuousOn G'' (Set.Icc (0 : ℝ) 2) :=
    hF''_cont.sub continuousOn_const
  have hG_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G t| ≤ 7 * B := by
    intro t ht
    have h1 := (hF_bd t ht).1
    have ht_le : |t| ≤ 2 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hsq : |t| ^ 2 ≤ 4 := by
      calc |t| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_le 2
        _ = 4 := by norm_num
    have hstep1 : |F t - a₁ * t - a₂ * t ^ 2| ≤ |F t - a₁ * t| + |a₂ * t ^ 2| := abs_sub _ _
    have hstep2 : |F t - a₁ * t| ≤ |F t| + |a₁ * t| := abs_sub _ _
    have hmul1 : |a₁ * t| ≤ 4 * B := by
      rw [abs_mul]
      calc |a₁| * |t| ≤ (2 * B) * 2 := mul_le_mul ha₁_le ht_le (abs_nonneg t) (by linarith)
        _ = 4 * B := by ring
    have hmul2 : |a₂ * t ^ 2| ≤ 2 * B := by
      rw [abs_mul, abs_pow]
      calc |a₂| * |t| ^ 2 ≤ (B / 2) * 4 := mul_le_mul ha₂_le hsq (sq_nonneg _) (by linarith)
        _ = 2 * B := by ring
    change |F t - a₁ * t - a₂ * t ^ 2| ≤ 7 * B
    linarith
  have hG''_bd : ∀ t ∈ Set.Icc (0 : ℝ) 2, |G'' t| ≤ 2 * B := by
    intro t ht
    have h1 : |F'' t - 2 * a₂| ≤ |F'' t| + |2 * a₂| := abs_sub _ _
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h1
    change |F'' t - 2 * a₂| ≤ 2 * B
    linarith [(hF_bd t ht).2.2, ha₂_le]
  obtain ⟨fc, _, _, hfc_sum_norm, hfc_l1, hG_rep⟩ :=
    periodic_C2_fourier_expansion hB hG02 hG'02 hG_deriv hG'_deriv hG''_cont hG_bd hG''_bd
  -- Now separate `F (t₁ x + t₂ y) = a₁ (t₁ x + t₂ y) + a₂ (t₁ x + t₂ y)^2 + G (t₁ x + t₂ y)`!
  have hF_split : (∑ x ∈ S₁, ∑ y ∈ S₂, (F (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y) =
      (a₁ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, (t₁ x : ℂ) * (1 : ℂ) * w₁ x * w₂ y * K x y) +
      (a₁ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, (1 : ℂ) * (t₂ y : ℂ) * w₁ x * w₂ y * K x y) +
      (a₂ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ((t₁ x ^ 2 : ℝ) : ℂ) * (1 : ℂ) * w₁ x * w₂ y * K x y) +
      (2 * (a₂ : ℂ)) * (∑ x ∈ S₁, ∑ y ∈ S₂, (t₁ x : ℂ) * (t₂ y : ℂ) * w₁ x * w₂ y * K x y) +
      (a₂ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, (1 : ℂ) * ((t₂ y ^ 2 : ℝ) : ℂ) * w₁ x * w₂ y * K x y) +
      ∑' n : ℤ, fc n *
        (∑ x ∈ S₁, ∑ y ∈ S₂, Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y) := by
    have hG_part : (∑ x ∈ S₁, ∑ y ∈ S₂, (G (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y) =
        ∑' n : ℤ, fc n *
          (∑ x ∈ S₁, ∑ y ∈ S₂, Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y) := by
      have hterm_sum : ∀ x ∈ S₁, ∀ y ∈ S₂,
          Summable (fun n : ℤ => fc n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y)) := by
        intro x _ y _
        refine Summable.of_norm_bounded (hfc_sum_norm.mul_right (‖w₁ x‖ * ‖w₂ y‖ * ‖K x y‖)) (fun n => ?_)
        have he1 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ))‖ = 1 := by
          rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ) = (((Real.pi * (n : ℝ) * t₁ x : ℝ) : ℂ)) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have he2 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ))‖ = 1 := by
          rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ) = (((Real.pi * (n : ℝ) * t₂ y : ℝ) : ℂ)) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he1, he2, one_mul, one_mul]
      have hstep1 : (∑ x ∈ S₁, ∑ y ∈ S₂, (G (t₁ x + t₂ y) : ℂ) * w₁ x * w₂ y * K x y) =
          ∑ x ∈ S₁, ∑ y ∈ S₂, ∑' n : ℤ, fc n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y) := by
        apply Finset.sum_congr rfl; intro x hx
        apply Finset.sum_congr rfl; intro y hy
        have hmem : t₁ x + t₂ y ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [(ht₁ x hx).1, (ht₂ y hy).1],
          by linarith [(ht₁ x hx).2, (ht₂ y hy).2]⟩
        rw [hG_rep (t₁ x + t₂ y) hmem, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr (fun n => ?_)
        rw [← Complex.exp_add]
        have harg : (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((t₁ x + t₂ y : ℝ) : ℂ) =
            (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ) + (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ) := by
          push_cast; ring
        rw [harg]; ring
      rw [hstep1]
      have hswap1 : (∑ x ∈ S₁, ∑ y ∈ S₂, ∑' n : ℤ, fc n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y)) =
          ∑ x ∈ S₁, ∑' n : ℤ, ∑ y ∈ S₂, fc n *
            (Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
              Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y) := by
        apply Finset.sum_congr rfl; intro x hx
        exact (Summable.tsum_finsetSum (fun y hy => hterm_sum x hx y hy)).symm
      rw [hswap1, ← Summable.tsum_finsetSum (fun x hx => summable_sum (fun y hy => hterm_sum x hx y hy))]
      refine tsum_congr (fun n => ?_)
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
    rw [← hG_part]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    dsimp only [G]; push_cast; ring
  rw [hF_split]
  have ht1_norm : ∀ x ∈ S₁, ‖(t₁ x : ℂ)‖ ≤ 1 := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg (ht₁ x hx).1]; exact (ht₁ x hx).2
  have ht2_norm : ∀ y ∈ S₂, ‖(t₂ y : ℂ)‖ ≤ 1 := fun y hy => by
    rw [Complex.norm_real, Real.norm_of_nonneg (ht₂ y hy).1]; exact (ht₂ y hy).2
  have ht1_sq_norm : ∀ x ∈ S₁, ‖((t₁ x ^ 2 : ℝ) : ℂ)‖ ≤ 1 := fun x hx => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(ht₁ x hx).1, (ht₁ x hx).2]
  have ht2_sq_norm : ∀ y ∈ S₂, ‖((t₂ y ^ 2 : ℝ) : ℂ)‖ ≤ 1 := fun y hy => by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(ht₂ y hy).1, (ht₂ y hy).2]
  have hb1 := hbilin (fun x => (t₁ x : ℂ)) (fun _ => 1) ht1_norm (fun _ _ => by simp)
  have hb2 := hbilin (fun _ => 1) (fun y => (t₂ y : ℂ)) (fun _ _ => by simp) ht2_norm
  have hb3 := hbilin (fun x => ((t₁ x ^ 2 : ℝ) : ℂ)) (fun _ => 1) ht1_sq_norm (fun _ _ => by simp)
  have hb4 := hbilin (fun x => (t₁ x : ℂ)) (fun y => (t₂ y : ℂ)) ht1_norm ht2_norm
  have hb5 := hbilin (fun _ => 1) (fun y => ((t₂ y ^ 2 : ℝ) : ℂ)) (fun _ _ => by simp) ht2_sq_norm
  have hb_exp : ∀ n : ℤ,
      ‖∑ x ∈ S₁, ∑ y ∈ S₂, Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y‖ ≤ M_bilin := by
    intro n
    refine hbilin (fun x => Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)))
      (fun y => Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ))) ?_ ?_
    · intro x _
      rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ) = (((Real.pi * (n : ℝ) * t₁ x : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · intro y _
      rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ) = (((Real.pi * (n : ℝ) * t₂ y : ℝ) : ℂ)) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsum_G_bd : ‖∑' n : ℤ, fc n *
      (∑ x ∈ S₁, ∑ y ∈ S₂, Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y)‖ ≤
      10 * B * M_bilin := by
    have hterm_le : ∀ n : ℤ,
        ‖fc n *
          (∑ x ∈ S₁, ∑ y ∈ S₂, Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y)‖ ≤
          ‖fc n‖ * M_bilin := by
      intro n; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb_exp n) (norm_nonneg _)
    have hsum_n : Summable (fun n : ℤ => ‖fc n *
        (∑ x ∈ S₁, ∑ y ∈ S₂, Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₁ x : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (t₂ y : ℂ)) * w₁ x * w₂ y * K x y)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hfc_sum_norm.mul_right M_bilin)
    calc _ ≤ ∑' n : ℤ, ‖fc n * _‖ := norm_tsum_le_tsum_norm hsum_n
      _ ≤ ∑' n : ℤ, ‖fc n‖ * M_bilin :=
          hsum_n.tsum_le_tsum hterm_le (hfc_sum_norm.mul_right M_bilin)
      _ = (∑' n : ℤ, ‖fc n‖) * M_bilin := tsum_mul_right
      _ ≤ (10 * B) * M_bilin := mul_le_mul_of_nonneg_right hfc_l1 hM
  have hp1 : ‖(a₁ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, (t₁ x : ℂ) * (1 : ℂ) * w₁ x * w₂ y * K x y)‖ ≤ |a₁| * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
  have hp2 : ‖(a₁ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, (1 : ℂ) * (t₂ y : ℂ) * w₁ x * w₂ y * K x y)‖ ≤ |a₁| * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
  have hp3 : ‖(a₂ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, ((t₁ x ^ 2 : ℝ) : ℂ) * (1 : ℂ) * w₁ x * w₂ y * K x y)‖ ≤ |a₂| * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb3 (abs_nonneg _)
  have hp4 : ‖(2 * (a₂ : ℂ)) * (∑ x ∈ S₁, ∑ y ∈ S₂, (t₁ x : ℂ) * (t₂ y : ℂ) * w₁ x * w₂ y * K x y)‖ ≤
      2 * |a₂| * M_bilin := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb4 (by positivity)
  have hp5 : ‖(a₂ : ℂ) * (∑ x ∈ S₁, ∑ y ∈ S₂, (1 : ℂ) * ((t₂ y ^ 2 : ℝ) : ℂ) * w₁ x * w₂ y * K x y)‖ ≤ |a₂| * M_bilin := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hb5 (abs_nonneg _)
  have htri : ∀ z₁ z₂ z₃ z₄ z₅ z₆ : ℂ, ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ := fun z₁ z₂ z₃ z₄ z₅ z₆ => by
    linarith [norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅) z₆, norm_add_le (z₁ + z₂ + z₃ + z₄) z₅,
      norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  have h1a : |a₁| * M_bilin ≤ (2 * B) * M_bilin := mul_le_mul_of_nonneg_right ha₁_le hM
  have h2a : |a₂| * M_bilin ≤ (B / 2) * M_bilin := mul_le_mul_of_nonneg_right ha₂_le hM
  have hBM : 0 ≤ B * M_bilin := mul_nonneg hB hM
  refine (htri _ _ _ _ _ _).trans ?_
  linarith [hp1, hp2, hp3, hp4, hp5, hsum_G_bd, h1a, h2a, hBM]

/-- Helper: `C^2([0, 2])` decomposition `F t = a₁ t + a₂ t² + ∑' n, fc n * e(n t / 2)` with uniform pointwise bounds. -/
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
    periodic_C2_fourier_expansion hB hG02 hG'02 hG_deriv hG'_deriv hG''_cont hG_bd hG''_bd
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

/-! ## Section 5: Exact Möbius squarefree-core cancellation for `M₃ - M₄` -/

/-- For a squarefree integer `n ≥ 1`, `∑_{d ∣ n} μ(d) / d = φ(n) / n`. -/
lemma qls_sum_moebius_div_eq_totient_div {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (Nat.totient n : ℝ) / (n : ℝ) := by
  have hphi_Z : (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((n / d : ℕ) : ℤ) := by
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun k => (Nat.totient k : ℤ)) (g := fun k => (k : ℤ))).mp
      (fun k _ => by exact_mod_cast Nat.sum_totient k) n hn
    simp only [Int.cast_id] at hinv
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (b : ℤ))] at hinv
    exact hinv.symm
  have hphi_R : (Nat.totient n : ℝ) = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ((n / d : ℕ) : ℝ) := by
    have h := congr_arg (Int.cast : ℤ → ℝ) hphi_Z
    push_cast at h
    exact h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hphi_R, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd_dvd hn
  have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd_dvd
  field_simp [hn_pos.ne', hd_pos.ne']
  linear_combination -(ArithmeticFunction.moebius d : ℝ) * hmul

/-- The unique odd squarefree partner `k₀` for `d ∣ g` and odd squarefree `m₀` such that `sqfCore (d * k₀) = m₀`. -/
def pairK0 (m₀ d : ℕ) : ℕ :=
  (m₀ / Nat.gcd d m₀) * (d / Nat.gcd d m₀)

/-- Specification and uniqueness of `pairK0 m₀ d`. -/
lemma pairK0_spec {d m₀ : ℕ} (hd_odd : Odd d) (hd_sqf : Squarefree d)
    (hm_odd : Odd m₀) (hm_sqf : Squarefree m₀) :
    Odd (pairK0 m₀ d) ∧
    Squarefree (pairK0 m₀ d) ∧
    d * pairK0 m₀ d = m₀ * (d / Nat.gcd d m₀) ^ 2 ∧
    sqfCore (d * pairK0 m₀ d) = m₀ ∧
    (∀ k₀ : ℕ, Odd k₀ → Squarefree k₀ → sqfCore (d * k₀) = m₀ → k₀ = pairK0 m₀ d) := by
  set a := Nat.gcd d m₀
  set b := d / a
  set c := m₀ / a
  have ha_dvd_d : a ∣ d := Nat.gcd_dvd_left d m₀
  have ha_dvd_m : a ∣ m₀ := Nat.gcd_dvd_right d m₀
  have hd_eq : d = a * b := (Nat.mul_div_cancel' ha_dvd_d).symm
  have hm_eq : m₀ = a * c := (Nat.mul_div_cancel' ha_dvd_m).symm
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hm_pos : 0 < m₀ := by rcases hm_odd with ⟨t, rfl⟩; omega
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left m₀ hd_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hd_pos ha_dvd_d) ha_pos
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hm_pos ha_dvd_m) ha_pos
  have hcop_bc : Nat.Coprime b c := Nat.coprime_div_gcd_div_gcd ha_pos
  have hb_odd : Odd b := by
    rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ b := by omega
    rcases h2 with ⟨t, ht⟩; rcases hd_odd with ⟨k, hk⟩; have : d = 2 * (a * t) := by rw [hd_eq, ht]; ring
    omega
  have hc_odd : Odd c := by
    rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ c := by omega
    rcases h2 with ⟨t, ht⟩; rcases hm_odd with ⟨k, hk⟩; have : m₀ = 2 * (a * t) := by rw [hm_eq, ht]; ring
    omega
  have hb_sqf : Squarefree b := hd_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd ha_dvd_d)
  have hc_sqf : Squarefree c := hm_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd ha_dvd_m)
  have hk0_odd : Odd (pairK0 m₀ d) := hc_odd.mul hb_odd
  have hk0_sqf : Squarefree (pairK0 m₀ d) :=
    (Nat.squarefree_mul hcop_bc.symm).mpr ⟨hc_sqf, hb_sqf⟩
  have hprod : d * pairK0 m₀ d = m₀ * b ^ 2 := by
    unfold pairK0; calc d * (c * b) = (a * b) * (c * b) := by rw [hd_eq]
      _ = (a * c) * b ^ 2 := by ring
      _ = m₀ * b ^ 2 := by rw [hm_eq]
  have hcore : sqfCore (d * pairK0 m₀ d) = m₀ := by
    rw [hprod]
    have hsq : IsSquare (m₀ * b ^ 2 * m₀) := ⟨m₀ * b, by ring⟩
    have h1 := sqfCore_eq_of_isSquare_mul (mul_pos hm_pos (pow_pos hb_pos 2)) hm_pos hsq
    rw [h1]
    obtain ⟨r, hr_eq⟩ := eq_sqfCore_mul_sq hm_pos
    have hr1 : r = 1 := by
      have hr2_dvd : r * r ∣ m₀ := ⟨sqfCore m₀, by rw [← sq, mul_comm]; exact hr_eq⟩
      exact Nat.isUnit_iff.mp (hm_sqf r hr2_dvd)
    rw [hr1, one_pow, mul_one] at hr_eq
    exact hr_eq.symm
  refine ⟨hk0_odd, hk0_sqf, hprod, hcore, ?_⟩
  intro k₀ hk_odd hk_sqf hck
  have hk_pos : 0 < k₀ := by rcases hk_odd with ⟨t, rfl⟩; omega
  obtain ⟨r, hr_eq⟩ := eq_sqfCore_mul_sq (mul_pos hd_pos hk_pos)
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    rw [hr0', zero_pow (by norm_num), mul_zero] at hr_eq
    exact (mul_pos hd_pos hk_pos).ne' hr_eq
  rw [hck] at hr_eq
  -- `d * k₀ = m₀ * r^2` with `d, k₀, m₀` squarefree!
  -- Show `k₀ = c * b` by checking prime factorizations (`Nat.eq_of_factorization_eq`)!
  apply Nat.eq_of_factorization_eq hk_pos.ne' (mul_pos hc_pos hb_pos).ne'
  intro p
  by_cases hp : Nat.Prime p
  · have hval : ∀ n : ℕ, 0 < n → Squarefree n → n.factorization p ≤ 1 := fun n hn hsq => by
      by_contra hgt; push Not at hgt
      have hp2 : p * p ∣ n := by
        rw [← sq]
        exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr hgt
      exact hp.not_isUnit (hsq p hp2)
    have h1 := congr_arg (fun n => n.factorization p) hr_eq
    rw [Nat.factorization_mul hd_pos.ne' hk_pos.ne', Nat.factorization_mul hm_pos.ne' (pow_ne_zero 2 hr_pos.ne'),
      Nat.factorization_pow] at h1
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hpk_ne : pairK0 m₀ d ≠ 0 := (mul_pos hc_pos hb_pos).ne'
    have h2 := congr_arg (fun n => n.factorization p) hprod
    rw [Nat.factorization_mul hd_pos.ne' hpk_ne,
      Nat.factorization_mul hm_pos.ne' (pow_ne_zero 2 hb_pos.ne'), Nat.factorization_pow] at h2
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    have hkd : k₀.factorization p ≤ 1 := hval k₀ hk_pos hk_sqf
    have hpd : (pairK0 m₀ d).factorization p ≤ 1 := hval (pairK0 m₀ d) (mul_pos hc_pos hb_pos) hk0_sqf
    have hmod : (d.factorization p + k₀.factorization p) % 2 = (d.factorization p + (pairK0 m₀ d).factorization p) % 2 := by
      omega
    change k₀.factorization p = (pairK0 m₀ d).factorization p
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Exact Möbius squarefree-core cancellation identity**:
for odd squarefree `g ≥ 1` and odd squarefree `m₀ ≥ 1`,
`∑_{d ∣ g} μ(d) / √(d * pairK0 m₀ d) = 1_{Coprime m₀ g} * (φ(g) / g) / √m₀`. -/
theorem moebius_sqfCore_inv_sqrt_sum {g m₀ : ℕ}
    (hg_odd : Odd g) (hg_sqf : Squarefree g) (hm_odd : Odd m₀) (hm_sqf : Squarefree m₀) :
    (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) =
      if Nat.Coprime m₀ g then ((Nat.totient g : ℝ) / (g : ℝ)) / Real.sqrt (m₀ : ℝ) else 0 := by
  have hg_pos : 0 < g := by rcases hg_odd with ⟨t, rfl⟩; omega
  have hm_pos : 0 < m₀ := by rcases hm_odd with ⟨t, rfl⟩; omega
  set G₁ := Nat.gcd g m₀
  set G₂ := g / G₁
  have hG1_dvd : G₁ ∣ g := Nat.gcd_dvd_left g m₀
  have hg_eq : g = G₁ * G₂ := (Nat.mul_div_cancel' hG1_dvd).symm
  have hG1_pos : 0 < G₁ := Nat.gcd_pos_of_pos_left m₀ hg_pos
  have hG2_pos : 0 < G₂ := Nat.div_pos (Nat.le_of_dvd hg_pos hG1_dvd) hG1_pos
  have hcop_G : Nat.Coprime G₁ G₂ := by
    -- Since `g = G₁ * G₂` is squarefree, `G₁` and `G₂` are coprime!
    rw [Nat.coprime_iff_gcd_eq_one]
    have hsq : Nat.gcd G₁ G₂ * Nat.gcd G₁ G₂ ∣ g := by
      rw [hg_eq]; exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact Nat.isUnit_iff.mp (hg_sqf _ hsq)
  -- Rewrite every summand using `d * pairK0 m₀ d = m₀ * (d / gcd d m₀)^2`.
  have hrew : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) / Real.sqrt ((d * pairK0 m₀ d : ℕ) : ℝ)) =
      (1 / Real.sqrt (m₀ : ℝ)) *
        ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) / ((d / Nat.gcd d m₀ : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d hd
    have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd_odd : Odd d := by
      rw [Nat.odd_iff]; by_contra h; have h2 : 2 ∣ d := by omega
      rcases h2.trans hd_dvd with ⟨k, hk⟩; rcases hg_odd with ⟨t, ht⟩; omega
    have hd_sqf : Squarefree d := hg_sqf.squarefree_of_dvd hd_dvd
    have hprod := (pairK0_spec hd_odd hd_sqf hm_odd hm_sqf).2.2.1
    rw [hprod, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg m₀),
      Real.sqrt_sq (Nat.cast_nonneg _)]
    ring
  rw [hrew]
  -- Factor `d ∈ g.divisors` uniquely as `d = d₁ * d₂` with `d₁ ∈ G₁.divisors, d₂ ∈ G₂.divisors`!
  have hfac_sum : (∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) / ((d / Nat.gcd d m₀ : ℕ) : ℝ)) =
      (∑ d₁ ∈ G₁.divisors, (ArithmeticFunction.moebius d₁ : ℝ)) *
      (∑ d₂ ∈ G₂.divisors, (ArithmeticFunction.moebius d₂ : ℝ) / (d₂ : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun d _ => (Nat.gcd d G₁, Nat.gcd d G₂)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d G₁, hG1_pos.ne'⟩, ⟨Nat.gcd_dvd_right d G₂, hG2_pos.ne'⟩⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsplit : ∀ d ∈ g.divisors, d = Nat.gcd d G₁ * Nat.gcd d G₂ := by
        intro d hd
        have hd_dvd : d ∣ G₁ * G₂ := by rw [← hg_eq]; exact Nat.dvd_of_mem_divisors hd
        have hcop_d := (hcop_G.coprime_dvd_left (Nat.gcd_dvd_right d G₁)).coprime_dvd_right (Nat.gcd_dvd_right d G₂)
        apply Nat.dvd_antisymm
        · have h1 : d ∣ Nat.gcd d G₁ * G₂ := by
            have h2 : d ∣ Nat.gcd (d * G₂) (G₁ * G₂) := Nat.dvd_gcd (dvd_mul_right d G₂) hd_dvd
            rwa [Nat.gcd_mul_right] at h2
          have h2 : d ∣ Nat.gcd (Nat.gcd d G₁ * d) (Nat.gcd d G₁ * G₂) := Nat.dvd_gcd (dvd_mul_left d _) h1
          rwa [Nat.gcd_mul_left] at h2
        · exact hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d G₁) (Nat.gcd_dvd_left d G₂)
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      dsimp only at h1 h2
      rw [hsplit d₁ hd₁, hsplit d₂ hd₂, h1, h2]
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Nat.mem_divisors] at hab
      refine ⟨a * b, Nat.mem_divisors.mpr ⟨by rw [hg_eq]; exact mul_dvd_mul hab.1.1 hab.2.1, hg_pos.ne'⟩, ?_⟩
      have hca : Nat.Coprime b G₁ := (hcop_G.coprime_dvd_right hab.2.1).symm
      have hcb : Nat.Coprime a G₂ := hcop_G.coprime_dvd_left hab.1.1
      ext
      · dsimp only
        rw [Nat.Coprime.gcd_mul_right_cancel a hca, Nat.gcd_eq_left hab.1.1]
      · dsimp only
        rw [Nat.Coprime.gcd_mul_left_cancel b hcb, Nat.gcd_eq_left hab.2.1]
    · intro d hd
      have hd_dvd : d ∣ G₁ * G₂ := by rw [← hg_eq]; exact Nat.dvd_of_mem_divisors hd
      set a := Nat.gcd d G₁
      set b := Nat.gcd d G₂
      have hcop_ab : Nat.Coprime a b := (hcop_G.coprime_dvd_left (Nat.gcd_dvd_right d G₁)).coprime_dvd_right
        (Nat.gcd_dvd_right d G₂)
      have hd_ab : d = a * b := by
        apply Nat.dvd_antisymm
        · have h1 : d ∣ a * G₂ := by
            have h2 : d ∣ Nat.gcd (d * G₂) (G₁ * G₂) := Nat.dvd_gcd (dvd_mul_right d G₂) hd_dvd
            rwa [Nat.gcd_mul_right] at h2
          have h2 : d ∣ Nat.gcd (a * d) (a * G₂) := Nat.dvd_gcd (dvd_mul_left d a) h1
          rwa [Nat.gcd_mul_left] at h2
        · exact hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d G₁) (Nat.gcd_dvd_left d G₂)
      have hcop_bm : Nat.Coprime b m₀ := by
        -- `gcd(b, m₀) ∣ gcd(G₂, m₀)` and `gcd(G₂, m₀) ∣ gcd(g, m₀) = G₁`, while `gcd(G₁, G₂) = 1`!
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : Nat.gcd b m₀ ∣ G₁ := Nat.dvd_gcd ((Nat.gcd_dvd_left b m₀).trans
          ((Nat.gcd_dvd_right d G₂).trans (Nat.div_dvd_of_dvd hG1_dvd))) (Nat.gcd_dvd_right b m₀)
        have h2 : Nat.gcd b m₀ ∣ G₂ := (Nat.gcd_dvd_left b m₀).trans (Nat.gcd_dvd_right d G₂)
        exact Nat.dvd_one.mp (hcop_G.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
      have hgcd_dm : Nat.gcd d m₀ = a := by
        rw [hd_ab, Nat.Coprime.gcd_mul_right_cancel a hcop_bm,
          Nat.gcd_eq_left ((Nat.gcd_dvd_right d G₁).trans (Nat.gcd_dvd_right g m₀))]
      have ha_pos : 0 < a := Nat.gcd_pos_of_pos_right d hG1_pos
      have hdiv_eq : d / Nat.gcd d m₀ = b := by
        rw [hgcd_dm, hd_ab, Nat.mul_div_cancel_left b ha_pos]
      have hmu : ArithmeticFunction.moebius d = ArithmeticFunction.moebius a * ArithmeticFunction.moebius b := by
        rw [hd_ab]; exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab
      rw [hdiv_eq, hmu, Int.cast_mul]; ring
  rw [hfac_sum]
  by_cases hcop : Nat.Coprime m₀ g
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
    have hG1_one : G₁ = 1 := hcop.symm.gcd_eq_one
    have hG2_eq : G₂ = g := by dsimp only [G₂]; rw [hG1_one, Nat.div_one]
    rw [hG1_one, hG2_eq]
    simp only [Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, one_mul]
    rw [qls_sum_moebius_div_eq_totient_div hg_pos]; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
    have hG1_ne1 : G₁ ≠ 1 := fun h1 => hcop (Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm]; exact h1))
    have hmu0 : (∑ d₁ ∈ G₁.divisors, (ArithmeticFunction.moebius d₁ : ℝ)) = 0 := by
      have hZ : ∑ d₁ ∈ G₁.divisors, ArithmeticFunction.moebius d₁ = 0 := by
        have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) G₁ = 0 := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hG1_ne1]
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b =>
          ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at h1
        rw [← h1]
        apply Finset.sum_congr rfl; intro d hd
        have hne0 : G₁ / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hG1_pos (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hG1_pos)).ne'
        simp [ArithmeticFunction.zeta_apply, hne0]
      have hR := congr_arg (Int.cast : ℤ → ℝ) hZ
      push_cast at hR
      exact hR
    rw [hmu0, zero_mul, mul_zero]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

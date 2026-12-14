import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.BezoutPhaseIdentity
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.SieveBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorRect

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


section ReboundRange1

-- Adapted from Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Range1
open Finset BigOperators
open scoped ComplexConjugate Classical

namespace SwitchSqrt

 
lemma rChen_sum_inv_totient_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ) ≤
      (2 * Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
  calc ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 N, (2 * Real.log (N : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have htot := div_totient_le_two_log_add_one m hm1
        have hlog : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hmpos (by exact_mod_cast hmN)
        have h1 : (m : ℝ) / (Nat.totient m : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by linarith
        calc (1 : ℝ) / (Nat.totient m : ℝ)
            = ((m : ℝ) / (Nat.totient m : ℝ)) * ((1 : ℝ) / (m : ℝ)) := by field_simp [hmpos.ne']
          _ ≤ (2 * Real.log (N : ℝ) + 1) * ((1 : ℝ) / (m : ℝ)) := by gcongr
    _ = (2 * Real.log (N : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * Real.log (N : ℝ) + 1) * (Real.log (N : ℝ) + 1) := by
        have hpos : 0 ≤ 2 * Real.log (N : ℝ) + 1 := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one N hN) hpos

 
lemma rChen_abel_Ioc_norm_le {a b : ℕ} (hab : a < b) (f : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ i, a < i → i ≤ b → 0 ≤ w i)
    (hdec : ∀ i, a < i → i < b → w (i + 1) ≤ w i)
    {M : ℝ} (h : ∀ j, a ≤ j → j ≤ b → ‖∑ i ∈ Finset.Ioc 0 j, f i‖ ≤ M) :
    ‖∑ i ∈ Finset.Ioc a b, (w i : ℂ) * f i‖ ≤ 2 * w (a + 1) * M := by
  let g (i : ℕ) : ℂ := if i = 0 then 0 else f i
  have hprefix : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), g i = ∑ i ∈ Finset.Ioc 0 j, f i := by
    intro j
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le j)]
    simp only [g, ite_true, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ioc.mp hi).1; omega
    simp [hi0]
  let S (j : ℕ) : ℂ := ∑ i ∈ Finset.range (j + 1), g i
  have hS : ∀ j, a ≤ j → j ≤ b → ‖S j‖ ≤ M := by
    intro j hja hjb
    dsimp only [S]
    rw [hprefix j]
    exact h j hja hjb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h a le_rfl hab.le)
  have hsum_eq : ∑ i ∈ Finset.Ioc a b, (w i : ℂ) * f i = ∑ i ∈ Finset.Ioc a b, w i • g i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ioc.mp hi).1; omega
    simp [g, hi0, Complex.real_smul]
  rw [hsum_eq, Finset.sum_Ioc_by_parts w g hab]
  have hi : Finset.Ioc a (b - 1) = Finset.Ico (a + 1) b := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hi]
  have ha : a + 1 ≤ b := by omega
  have hvar : ‖∑ i ∈ Finset.Ico (a + 1) b, (w (i + 1) - w i) • S i‖ ≤ (w (a + 1) - w b) * M := by
    calc ‖∑ i ∈ Finset.Ico (a + 1) b, (w (i + 1) - w i) • S i‖
        ≤ ∑ i ∈ Finset.Ico (a + 1) b, ‖(w (i + 1) - w i) • S i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Ico (a + 1) b, (w i - w (i + 1)) * M := by
          apply Finset.sum_le_sum
          intro i hi_mem
          obtain ⟨hia, hib⟩ := Finset.mem_Ico.mp hi_mem
          have hd := hdec i (by omega) hib
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hd), neg_sub]
          exact mul_le_mul_of_nonneg_left (hS i (by omega) hib.le) (sub_nonneg.mpr hd)
      _ = (∑ i ∈ Finset.Ico (a + 1) b, (w i - w (i + 1))) * M := by rw [← Finset.sum_mul]
      _ = (w (a + 1) - w b) * M := by
          congr 1
          simpa only [neg_sub_neg] using Finset.sum_Ico_sub (fun i => -w i) ha
  have hbend : ‖w b • S b‖ ≤ w b * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw b hab le_rfl)]
    exact mul_le_mul_of_nonneg_left (hS b hab.le le_rfl) (hw b hab le_rfl)
  have haend : ‖w (a + 1) • S a‖ ≤ w (a + 1) * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _ (by omega) ha)]
    exact mul_le_mul_of_nonneg_left (hS a le_rfl hab.le) (hw _ (by omega) ha)
  change ‖w b • S b - w (a + 1) • S a - ∑ i ∈ Finset.Ico (a + 1) b, (w (i + 1) - w i) • S i‖ ≤ _
  calc ‖w b • S b - w (a + 1) • S a - ∑ i ∈ Finset.Ico (a + 1) b, (w (i + 1) - w i) • S i‖
      ≤ (‖w b • S b‖ + ‖w (a + 1) • S a‖) +
          ‖∑ i ∈ Finset.Ico (a + 1) b, (w (i + 1) - w i) • S i‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (w b * M + w (a + 1) * M) + (w (a + 1) - w b) * M := add_le_add (add_le_add hbend haend) hvar
    _ = 2 * w (a + 1) * M := by ring

private lemma eventually_log_rpow_le_rpow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ᶠ y : ℝ in Filter.atTop, (Real.log y) ^ a ≤ y ^ b := by
  let ε : ℝ := b / (2 * (a + 1))
  have hε : 0 < ε := by positivity
  have haε : a * ε ≤ b / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (a + 1) := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  let K : ℝ := (1 / ε) ^ a
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) a
  filter_upwards [Filter.eventually_ge_atTop (max 2 (K ^ (2 / b)))] with y hy
  have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hy1 : 1 ≤ y := by linarith
  have hypos : 0 < y := by linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlog_le : Real.log y ≤ (1 / ε) * y ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hypos ε)
    rw [Real.log_rpow hypos] at h1
    have h2 : ε * Real.log y ≤ y ^ ε := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / ε)
    have h4 : (1 / ε) * (ε * Real.log y) = Real.log y := by field_simp [hε.ne']
    linarith
  have hpow1 : (Real.log y) ^ a ≤ K * y ^ (a * ε) := by
    calc (Real.log y) ^ a
        ≤ ((1 / ε) * y ^ ε) ^ a := Real.rpow_le_rpow hlog_nn hlog_le ha
      _ = (1 / ε) ^ a * (y ^ ε) ^ a := Real.mul_rpow (by positivity) (by positivity)
      _ = K * y ^ (a * ε) := by rw [← Real.rpow_mul hypos.le, mul_comm ε a]
  have hpow2 : y ^ (a * ε) ≤ y ^ (b / 2) := Real.rpow_le_rpow_of_exponent_le hy1 haε
  have hK_le : K ≤ y ^ (b / 2) := by
    have hyK : K ^ (2 / b) ≤ y := (le_max_right _ _).trans hy
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hyK (by positivity : 0 ≤ b / 2)
    rw [← Real.rpow_mul hK.le, show (2 / b) * (b / 2) = 1 by field_simp [hb.ne'], Real.rpow_one] at h1
    exact h1
  calc (Real.log y) ^ a
      ≤ K * y ^ (a * ε) := hpow1
    _ ≤ y ^ (b / 2) * y ^ (b / 2) := mul_le_mul hK_le hpow2 (by positivity) (by positivity)
    _ = y ^ b := by rw [← Real.rpow_add hypos]; congr 1; ring

 
theorem rChen_prime_char_sum_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ (M : ℝ) (Y₀ : ℕ), 0 < M ∧ 16 ≤ Y₀ ∧
      ∀ (Y₁ Y₂ q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        Y₀ ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
        2 ≤ q → (q : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ B → χ.IsPrimitive →
        ‖∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          M * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ A := by
  obtain ⟨M₀, hM₀, hsw⟩ :=
    OAI.LargePrimeGaps.primeCharacterError_log_bound (A + 2) (B + 1) (by linarith) (by linarith)
  have hevent : ∀ᶠ y : ℝ in Filter.atTop,
      16 ≤ y ∧ 2 ≤ Real.log y ∧ (Real.log y) ^ (2 * (A + 2) + 2) ≤ y ∧
      (2 : ℝ) ^ B ≤ Real.log y ∧
      2 * Real.sqrt y * Real.log y ≤ y * (Real.log y) ^ (-(A + 2)) := by
    have h1 : ∀ᶠ y : ℝ in Filter.atTop, (Real.log y) ^ (2 * (A + 2) + 2) ≤ y := by
      filter_upwards [eventually_log_rpow_le_rpow (2 * (A + 2) + 2) 1 (by linarith) (by norm_num)] with y hy
      simpa only [Real.rpow_one] using hy
    have h2 : ∀ᶠ y : ℝ in Filter.atTop, 2 * Real.sqrt y * Real.log y ≤ y * (Real.log y) ^ (-(A + 2)) := by
      have hp : ∀ᶠ y : ℝ in Filter.atTop, (Real.log y) ^ (A + 3) ≤ y ^ (1 / 4 : ℝ) :=
        eventually_log_rpow_le_rpow (A + 3) (1 / 4 : ℝ) (by linarith) (by norm_num)
      filter_upwards [hp, Filter.eventually_ge_atTop (16 : ℝ),
        Filter.eventually_ge_atTop (Real.exp 2)] with y hy h16 hexp
      have hy0 : 0 < y := by linarith
      have hlog1 : 1 ≤ Real.log y := by
        have := Real.log_le_log (Real.exp_pos 2) hexp
        rw [Real.log_exp] at this
        linarith
      have hlog0 : 0 < Real.log y := by linarith
      have h2le : (2 : ℝ) ≤ y ^ (1 / 4 : ℝ) := by
        have h16_4 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h16_4]
        exact Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
      have hmul : 2 * (Real.log y) ^ (A + 3) ≤ y ^ (1 / 2 : ℝ) := by
        have hy_half : y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hy0]; norm_num
        calc 2 * (Real.log y) ^ (A + 3)
            ≤ y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := mul_le_mul h2le hy (by positivity) (by positivity)
          _ = y ^ (1 / 2 : ℝ) := hy_half
      have hsqrt_eq : Real.sqrt y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
      rw [hsqrt_eq]
      have hpow_pos : 0 < (Real.log y) ^ (A + 2) := Real.rpow_pos_of_pos hlog0 _
      rw [Real.rpow_neg hlog0.le, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      have hlog_add : Real.log y * (Real.log y) ^ (A + 2) = (Real.log y) ^ (A + 3) := by
        symm
        rw [show A + 3 = 1 + (A + 2) by ring, Real.rpow_add hlog0, Real.rpow_one]
      have hsq_y : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
        rw [← Real.rpow_add hy0]; norm_num
      calc 2 * y ^ (1 / 2 : ℝ) * Real.log y * (Real.log y) ^ (A + 2)
          = y ^ (1 / 2 : ℝ) * (2 * (Real.log y) ^ (A + 3)) := by
            rw [← hlog_add]; ring
        _ ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = y := hsq_y
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      Filter.eventually_ge_atTop (Real.exp (max 2 ((2 : ℝ) ^ B))), h1, h2] with y h16 hexp hy1 hy2
    have hlog_ge : max 2 ((2 : ℝ) ^ B) ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    exact ⟨h16, (le_max_left _ _).trans hlog_ge, hy1, (le_max_right _ _).trans hlog_ge, hy2⟩
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hevent
  let Y₀ : ℕ := max 16 (⌈y₀⌉₊ + 1)
  let M : ℝ := 2 * (M₀ + 1) * (2 : ℝ) ^ (A + 2)
  refine ⟨M, Y₀, by positivity, le_max_left _ _, ?_⟩
  intro Y₁ Y₂ q _ χ hY₁ h12 h21 hq2 hq_le hprim
  by_cases heq : Y₁ = Y₂
  · subst heq
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, norm_zero]
    have hY2_pos : (16 : ℝ) ≤ (Y₁ : ℝ) := by exact_mod_cast (le_max_left 16 _).trans hY₁
    have hlog_pos : 0 < Real.log (Y₁ : ℝ) := Real.log_pos (by linarith)
    positivity
  have hlt : Y₁ < Y₂ := lt_of_le_of_ne h12 heq
  have hχne1 : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := by rw [h1, DirichletCharacter.conductor_one]
    have hp : χ.conductor = q := hprim
    omega
  
  let logPrime (n : ℕ) : ℂ :=
    if n.Prime then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0
  have hlog2 : (1 : ℝ) ≤ Real.log (Y₂ : ℝ) := by
    have hY2_ge : y₀ ≤ (Y₂ : ℝ) := (Nat.le_ceil y₀).trans (by exact_mod_cast (show ⌈y₀⌉₊ ≤ Y₂ by omega))
    have := (hy₀ (Y₂ : ℝ) hY2_ge).2.1
    linarith
  have hlog2_pos : 0 < Real.log (Y₂ : ℝ) := by linarith
  let Mpre : ℝ := (M₀ + 1) * (2 : ℝ) ^ (A + 2) * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ (A + 2)
  have hpre : ∀ j : ℕ, Y₁ ≤ j → j ≤ Y₂ → ‖∑ n ∈ Finset.Ioc 0 j, logPrime n‖ ≤ Mpre := by
    intro j hj1 hj2
    have hj_ge : y₀ ≤ (j : ℝ) := (Nat.le_ceil y₀).trans (by exact_mod_cast (show ⌈y₀⌉₊ ≤ j by omega))
    obtain ⟨hj16, hjlog2, hjpow, hj2B, hjpp⟩ := hy₀ (j : ℝ) hj_ge
    have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
    have hlogj_pos : 0 < Real.log (j : ℝ) := by linarith
    have hlog_cmp : Real.log (Y₂ : ℝ) ≤ 2 * Real.log (j : ℝ) := by
      have hY2_le : (Y₂ : ℝ) ≤ (j : ℝ) ^ 2 := by
        have h2j : (Y₂ : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (h21.trans (by omega))
        nlinarith
      calc Real.log (Y₂ : ℝ) ≤ Real.log ((j : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y₂)) hY2_le
        _ = 2 * Real.log (j : ℝ) := by rw [Real.log_pow]; push_cast; ring
    have hq_j : (q : ℝ) ≤ (Real.log (j : ℝ)) ^ (B + 1) := by
      calc (q : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ B := hq_le
        _ ≤ (2 * Real.log (j : ℝ)) ^ B := Real.rpow_le_rpow hlog2_pos.le hlog_cmp hB.le
        _ = (2 : ℝ) ^ B * (Real.log (j : ℝ)) ^ B := Real.mul_rpow (by norm_num) hlogj_pos.le
        _ ≤ Real.log (j : ℝ) * (Real.log (j : ℝ)) ^ B := by gcongr
        _ = (Real.log (j : ℝ)) ^ (B + 1) := by
            rw [show B + 1 = 1 + B by ring, Real.rpow_add hlogj_pos, Real.rpow_one]
    have hsw_j := hsw q χ hprim (j : ℝ) (by linarith) (by linarith) hjpow hq_j
    have herr_eq : OAI.LargePrimeGaps.primeCharacterError (j : ℝ) χ =
        ∑ n ∈ Finset.Ioc 0 j, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      unfold OAI.LargePrimeGaps.primeCharacterError OAI.LargePrimeGaps.primeCharacterPrefix
      simp [hχne1]
    rw [herr_eq] at hsw_j
    
    have hdiff_le : ‖(∑ n ∈ Finset.Ioc 0 j, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
        ∑ n ∈ Finset.Ioc 0 j, logPrime n‖ ≤ 2 * Real.sqrt (j : ℝ) * Real.log (j : ℝ) := by
      have hsub_eq : (∑ n ∈ Finset.Ioc 0 j, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          ∑ n ∈ Finset.Ioc 0 j, logPrime n =
          ∑ n ∈ (Finset.Ioc 0 j).filter (fun n => ¬ n.Prime),
            χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [logPrime]
        by_cases hp : n.Prime <;> simp [hp]
      rw [hsub_eq]
      calc ‖∑ n ∈ (Finset.Ioc 0 j).filter (fun n => ¬ n.Prime),
              χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
          ≤ ∑ n ∈ (Finset.Ioc 0 j).filter (fun n => ¬ n.Prime),
              ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ (Finset.Ioc 0 j).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
            apply Finset.sum_le_sum
            intro n _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
        _ = Chebyshev.psi (j : ℝ) - Chebyshev.theta (j : ℝ) := by
            simpa only [Nat.floor_natCast] using (Chebyshev.psi_sub_theta_eq_sum_not_prime (j : ℝ)).symm
        _ ≤ 2 * Real.sqrt (j : ℝ) * Real.log (j : ℝ) := Chebyshev.psi_sub_theta_le (by linarith)
    have htri : ‖∑ n ∈ Finset.Ioc 0 j, logPrime n‖ ≤ (M₀ + 1) * (j : ℝ) * (Real.log (j : ℝ)) ^ (-(A + 2)) := by
      rw [norm_sub_rev] at hdiff_le
      have h1 := norm_le_norm_add_norm_sub'
        (∑ n ∈ Finset.Ioc 0 j, logPrime n)
        (∑ n ∈ Finset.Ioc 0 j, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))
      linarith
    have hlog_inv : (Real.log (j : ℝ)) ^ (-(A + 2)) ≤
        (2 : ℝ) ^ (A + 2) / (Real.log (Y₂ : ℝ)) ^ (A + 2) := by
      rw [Real.rpow_neg hlogj_pos.le, ← one_div]
      have hpow_le : (Real.log (Y₂ : ℝ)) ^ (A + 2) ≤ (2 : ℝ) ^ (A + 2) * (Real.log (j : ℝ)) ^ (A + 2) := by
        rw [← Real.mul_rpow (by norm_num) hlogj_pos.le]
        exact Real.rpow_le_rpow hlog2_pos.le hlog_cmp (by linarith)
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogj_pos _) (Real.rpow_pos_of_pos hlog2_pos _)]
      linarith
    calc ‖∑ n ∈ Finset.Ioc 0 j, logPrime n‖
        ≤ (M₀ + 1) * (j : ℝ) * (Real.log (j : ℝ)) ^ (-(A + 2)) := htri
      _ ≤ (M₀ + 1) * (Y₂ : ℝ) * ((2 : ℝ) ^ (A + 2) / (Real.log (Y₂ : ℝ)) ^ (A + 2)) := by
          have hjY2 : (j : ℝ) ≤ (Y₂ : ℝ) := by exact_mod_cast hj2
          have h1 : (M₀ + 1) * (j : ℝ) ≤ (M₀ + 1) * (Y₂ : ℝ) := by nlinarith
          exact mul_le_mul h1 hlog_inv (by positivity) (by positivity)
      _ = Mpre := by dsimp [Mpre]; ring
  let w (n : ℕ) : ℝ := (Real.log (n : ℝ))⁻¹
  have hwpos : ∀ i, Y₁ < i → 0 < Real.log (i : ℝ) := fun i hi =>
    Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have habel := rChen_abel_Ioc_norm_le hlt logPrime w
    (fun i hi _ => (inv_pos.mpr (hwpos i hi)).le)
    (fun i hi _ => inv_anti₀ (hwpos i hi)
      (Real.log_le_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast Nat.le_succ i)))
    hpre
  have hsum_eq : ∑ i ∈ Finset.Ioc Y₁ Y₂, (w i : ℂ) * logPrime i =
      ∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [logPrime, w]
    by_cases hp : i.Prime
    · have hne : (Real.log (i : ℝ)) ≠ 0 := (hwpos i (Finset.mem_Ioc.mp hi).1).ne'
      simp only [hp, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.ofReal_inv]
      have hneC : (Real.log (i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      field_simp [hneC]
    · simp [hp]
  rw [hsum_eq] at habel
  have hw1 : w (Y₁ + 1) ≤ 1 := by
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((Y₁ + 1 : ℕ) : ℝ) := by
      have h3 : Real.exp 1 ≤ ((Y₁ + 1 : ℕ) : ℝ) := by
        have := Real.exp_one_lt_three.le
        have : (3 : ℝ) ≤ ((Y₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ Y₁ + 1 by omega)
        linarith
      simpa using Real.log_le_log (Real.exp_pos 1) h3
    dsimp only [w]
    exact inv_le_one_of_one_le₀ hlog_ge1
  have hlog_pow_le : (Real.log (Y₂ : ℝ)) ^ A ≤ (Real.log (Y₂ : ℝ)) ^ (A + 2) :=
    Real.rpow_le_rpow_of_exponent_le hlog2 (by linarith)
  calc ‖∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod q)‖
      ≤ 2 * w (Y₁ + 1) * Mpre := habel
    _ ≤ 2 * 1 * Mpre := by
        have hMpre0 : 0 ≤ Mpre := by dsimp [Mpre]; positivity
        nlinarith
    _ = M * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ (A + 2) := by dsimp [M, Mpre]; ring
    _ ≤ M * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ A := by
        apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog2_pos A) hlog_pow_le

 
lemma rChen_mult_large_sieve_Ioc (F a b : ℕ) (hab : a ≤ b) (c : ℕ → ℂ) :
    (∑ f ∈ Finset.Icc 1 F,
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod f)‖ ^ 2 else 0) ≤
      (Real.pi * ((b - a : ℕ) : ℝ) + (F : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc a b, ‖c k‖ ^ 2 := by
  have hls := Conjectures.Goldbach.MultiplicativeLargeSieve (a + 1) (b - a) F c
  have hinterval : Finset.Ico (a + 1) ((a + 1) + (b - a)) = Finset.Ioc a b := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [hinterval] at hls
  have hle : (∑ f ∈ Finset.Icc 1 F,
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod f)‖ ^ 2 else 0) ≤
      ∑ q ∈ Finset.range F,
        (((q : ℝ) + 1) / (Nat.totient (q + 1) : ℝ)) *
          ∑ χ : DirichletCharacter ℂ (q + 1),
            if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 := by
    have hbij : (∑ f ∈ Finset.Icc 1 F,
        ∑ χ : DirichletCharacter ℂ f,
          if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod f)‖ ^ 2 else 0) =
        ∑ q ∈ Finset.range F,
          ∑ χ : DirichletCharacter ℂ (q + 1),
            if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 := by
      refine Finset.sum_bij (fun f _ => f - 1) ?_ ?_ ?_ ?_
      · intro f hf
        have h1 := (Finset.mem_Icc.mp hf).1
        have h2 := (Finset.mem_Icc.mp hf).2
        exact Finset.mem_range.mpr (by omega)
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_Icc.mp hf₁).1
        have h2 := (Finset.mem_Icc.mp hf₂).1
        omega
      · intro q hq
        have hqF : q < F := Finset.mem_range.mp hq
        exact ⟨q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro f hf
        have h1 : f - 1 + 1 = f := by have := (Finset.mem_Icc.mp hf).1; omega
        rw [h1]
    rw [hbij]
    apply Finset.sum_le_sum
    intro q _
    have hge1 : (1 : ℝ) ≤ ((q : ℝ) + 1) / (Nat.totient (q + 1) : ℝ) := by
      have hphi_pos : (0 : ℝ) < (Nat.totient (q + 1) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos q)
      rw [one_le_div hphi_pos]
      exact_mod_cast Nat.totient_le (q + 1)
    have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ (q + 1),
        if χ.IsPrimitive then ‖∑ k ∈ Finset.Ioc a b, c k * χ (k : ZMod (q + 1))‖ ^ 2 else 0 :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    exact le_mul_of_one_le_left hnn hge1
  exact hle.trans hls

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

 
lemma rChen_sum_Ioc_le_dyadic (F₀ D₀ : ℕ) (hF₀ : 1 ≤ F₀) (_hFD : F₀ ≤ D₀) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ f ∈ Finset.Ioc F₀ D₀, g f ≤
      ∑ j ∈ Finset.range (Nat.log 2 D₀ + 1),
        ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)), g f := by
  have hcov : Finset.Ioc F₀ D₀ ⊆
      (Finset.range (Nat.log 2 D₀ + 1)).biUnion (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))) := by
    intro f hf
    have hf1 : F₀ < f := (Finset.mem_Ioc.mp hf).1
    have hf2 : f ≤ D₀ := (Finset.mem_Ioc.mp hf).2
    let j := Nat.log 2 ((f - 1) / F₀)
    have hq_pos : 1 ≤ (f - 1) / F₀ := Nat.div_pos (by omega) (by omega)
    have hq_ne : (f - 1) / F₀ ≠ 0 := by omega
    have hj_le : j ≤ Nat.log 2 D₀ := by
      apply Nat.log_mono_right
      exact (Nat.div_le_self (f - 1) F₀).trans (by omega)
    have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 hq_ne
    have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · have h1 : 2 ^ j * F₀ ≤ ((f - 1) / F₀) * F₀ := Nat.mul_le_mul_right F₀ hlo
      have h2 : ((f - 1) / F₀) * F₀ ≤ f - 1 := Nat.div_mul_le_self (f - 1) F₀
      omega
    · have h1 : (f - 1) / F₀ + 1 ≤ 2 ^ (j + 1) := by omega
      have h2 : f - 1 < ((f - 1) / F₀ + 1) * F₀ := by
        have := Nat.div_add_mod (f - 1) F₀
        have := Nat.mod_lt (f - 1) (by omega : 0 < F₀)
        rw [add_mul, one_mul, mul_comm F₀] at *
        omega
      have h3 : ((f - 1) / F₀ + 1) * F₀ ≤ 2 ^ (j + 1) * F₀ := Nat.mul_le_mul_right F₀ h1
      have h4 : 2 ^ (j + 1) * F₀ = 2 * (2 ^ j * F₀) := by ring
      omega
  calc ∑ f ∈ Finset.Ioc F₀ D₀, g f
      ≤ ∑ f ∈ (Finset.range (Nat.log 2 D₀ + 1)).biUnion
          (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))), g f :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun n _ _ => hg n)
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 D₀ + 1),
          ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)), g f :=
        sum_biUnion_le_sum _ _ g hg

end SwitchSqrt

end ReboundRange1

section ReboundTwoFactorCore

-- Adapted from Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorCore
open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

 
lemma rChen_div_totient_eq_sum_sqfree_inv_totient (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ e ∈ d.divisors.filter Squarefree, (1 : ℝ) / (Nat.totient e : ℝ) := by
  have hd0 : d ≠ 0 := by omega
  have hphi_eq := ExceptionalModuli.totient_cast_eq_mul_prod_primeFactors hd0
  set P := d.primeFactors
  have hprod_ne : (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    intro h0
    have : (1 : ℝ) = 1 / (p : ℝ) := by linarith
    rw [eq_div_iff hp_ne] at this
    linarith
  have hdiv_prod : (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ P, ((1 : ℝ) / ((p : ℝ) - 1) + 1) := by
    rw [hphi_eq]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have h1 : (d : ℝ) / ((d : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))) =
        (∏ p ∈ P, (1 - 1 / (p : ℝ)))⁻¹ := by
      field_simp [hd_ne, hprod_ne]
    rw [h1, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp_ne, hp1_ne]
    ring
  rw [hdiv_prod, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ S, p) ∣ d := by
      clear hS hphi_eq hprod_ne hdiv_prod
      induction S using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt]
        have hpP : p ∈ P := hsub (Finset.mem_insert_self p t)
        have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hpP).2.1
        have ht_dvd : (∏ q ∈ t, q) ∣ d :=
          ih (fun q hq => hsub (Finset.mem_insert_of_mem hq))
             (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes (hpr p (Finset.mem_insert_self p t))
              (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun h => hpt (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd ht_dvd
    have hsq : Squarefree (∏ p ∈ S, p) := by
      clear hS hsub hdvd hphi_eq hprod_ne hdiv_prod
      induction S using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Nat.squarefree_mul_iff]
        have hp_pr := hpr p (Finset.mem_insert_self p t)
        have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        refine ⟨Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp_pr (ht_pr q hq)).mpr (fun h => hpt (h ▸ hq)),
          hp_pr.squarefree, ih ht_pr⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd0⟩, hsq⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ : S₁ ⊆ P := Finset.mem_powerset.mp hS₁
    have hsub₂ : S₂ ⊆ P := Finset.mem_powerset.mp hS₂
    have hpf : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∏ p ∈ T, p).primeFactors = T := by
      intro T hT
      induction T using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt]
        have hp_pr := hT p (Finset.mem_insert_self p t)
        have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (ht_pr q hq)).mpr (fun h => hpt (h ▸ hq))
        rw [hcop.primeFactors_mul, hp_pr.primeFactors, ih ht_pr]
        ext q; simp
    have h1 := hpf S₁ (fun p hp => Nat.prime_of_mem_primeFactors (hsub₁ hp))
    have h2 := hpf S₂ (fun p hp => Nat.prime_of_mem_primeFactors (hsub₂ hp))
    rw [← h1, ← h2, heq]
  · intro e he
    have hdvd : e ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have hsq : Squarefree e := (Finset.mem_filter.mp he).2
    refine ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hd0),
      Nat.prod_primeFactors_of_squarefree hsq⟩
  · intro S hS
    have hsub : S ⊆ P := Finset.mem_powerset.mp hS
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have htot : ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      clear hS hsub hphi_eq hprod_ne hdiv_prod
      induction S using Finset.induction with
      | empty => simp
      | insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
        have hp_pr := hpr p (Finset.mem_insert_self p t)
        have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (ht_pr q hq)).mpr (fun h => hpt (h ▸ hq))
        rw [Nat.totient_mul hcop, Nat.totient_prime hp_pr, Nat.cast_mul, ih ht_pr]
        congr 1
        rw [Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one]
    rw [htot]
    simp only [one_div, Finset.prod_inv_distrib]

private lemma tsum_int_tail_pow_le (M : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (g : ℤ → ℝ) (hg_nn : ∀ h, 0 ≤ g h) (hg_sum : Summable g)
    (hg_bd : ∀ h : ℤ, h ≠ 0 → g h ≤ K * (1 / (h.natAbs : ℝ) ^ 2)) :
    (∑' h : {x : ℤ // x ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)}, g h) ≤
      2 * K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hiff : ∀ h : ℤ, h ∉ S ↔ M < h.natAbs := by
    intro h; simp only [S, Finset.mem_Icc]; omega
  have hsub_eq : (∑' h : {x : ℤ // x ∉ S}, g h) =
      ∑' h : ℤ, if M < h.natAbs then g h else 0 := by
    have h1 : (∑' h : ({x : ℤ | x ∉ S} : Set ℤ), g h) =
        ∑' h : ℤ, ({x : ℤ | x ∉ S} : Set ℤ).indicator g h :=
      tsum_subtype {x : ℤ | x ∉ S} g
    refine h1.trans ?_
    congr 1; ext h
    simp only [Set.indicator, Set.mem_ofPred_eq, hiff]
  rw [hsub_eq]
  let f : ℤ → ℝ := fun h => if M < h.natAbs then g h else 0
  have hsum_ind : Summable f :=
    Summable.of_nonneg_of_le
      (fun h => by dsimp only [f]; by_cases hlt : M < h.natAbs <;> simp [hlt, hg_nn h])
      (fun h => by dsimp only [f]; by_cases hlt : M < h.natAbs <;> simp [hlt, hg_nn h]) hg_sum
  have hpos_f : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum_ind).1
  have hneg_f0 : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum_ind).2
  have hneg_f : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr hneg_f0
  have hint_nat : (∑' h : ℤ, f h) =
      (∑' n : ℕ, if M < n then g (n : ℤ) else 0) +
      (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) := by
    rw [tsum_of_nat_of_neg_add_one (f := f) hpos_f hneg_f]
    have h1 : (fun n : ℕ => f (n : ℤ)) = (fun n : ℕ => if M < n then g (n : ℤ) else 0) := by
      ext n; simp only [f, Int.natAbs_natCast]
    have h2 : (fun n : ℕ => f (-((n : ℤ) + 1))) =
        (fun n : ℕ => if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) := by
      ext n
      have heq : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq]; simp only [f, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, h2]
  change (∑' h : ℤ, f h) ≤ _
  rw [hint_nat]
  have hpos_s : Summable (fun n : ℕ => if M < n then g (n : ℤ) else 0) := by
    simpa [f] using hpos_f
  have hneg_s0 : Summable (fun n : ℕ => if M < n then g (-(n : ℤ)) else 0) := by
    simpa [f] using hneg_f0
  have hζ : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsm_r : Summable (fun n : ℕ => K * ((1 : ℝ) / (n : ℝ) ^ 2)) := hζ.mul_left K
  have hpos_bd : (∑' n : ℕ, if M < n then g (n : ℤ) else 0) ≤
      K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
    have hle : ∀ n : ℕ, (if M < n then g (n : ℤ) else 0) ≤
        K * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      intro n
      by_cases hMn : M < n
      · simp only [hMn, ↓reduceIte]; simpa using hg_bd (n : ℤ) (by omega)
      · simp only [hMn, ↓reduceIte]; positivity
    calc (∑' n : ℕ, if M < n then g (n : ℤ) else 0)
        ≤ ∑' n : ℕ, K * ((1 : ℝ) / (n : ℝ) ^ 2) := Summable.tsum_le_tsum hle hpos_s hsm_r
      _ = K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := tsum_mul_left
  have hneg_bd : (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) ≤
      K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
    have h0 : (if M < 0 then g (-((0 : ℕ) : ℤ)) else 0) = 0 := by simp
    have hshift : (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) =
        ∑' k : ℕ, if M < k then g (-(k : ℤ)) else 0 := by
      rw [hneg_s0.tsum_eq_zero_add, h0, zero_add]
    rw [hshift]
    have hle : ∀ k : ℕ, (if M < k then g (-(k : ℤ)) else 0) ≤
        K * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      intro k
      by_cases hMk : M < k
      · simp only [hMk, ↓reduceIte]; simpa using hg_bd (-(k : ℤ)) (by omega)
      · simp only [hMk, ↓reduceIte]; positivity
    calc (∑' k : ℕ, if M < k then g (-(k : ℤ)) else 0)
        ≤ ∑' k : ℕ, K * ((1 : ℝ) / (k : ℝ) ^ 2) := Summable.tsum_le_tsum hle hneg_s0 hsm_r
      _ = K * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := tsum_mul_left
  linarith

 
theorem rChen_poisson_ap_bump_trunc_any (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ),
      ‖(∑' m : ℤ, SwitchSqrt.bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P := by
  obtain ⟨C_dec, hC_dec, hdec⟩ := SwitchSqrt.bumpHat_decay (P + 2)
  have hζ : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  set Z2 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2
  have hZ2_pos : 0 < Z2 := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 ≤ Z2 :=
      Summable.le_tsum hζ 1 (fun _ _ => by positivity)
    norm_num at h1; linarith
  refine ⟨2 * C_dec * Z2, by positivity, ?_⟩
  intro d hd a R₀ L hL M
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [SwitchSqrt.poisson_ap_bump d hd a R₀ L hL]
  let f (h : ℤ) : ℂ :=
    SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ)) *
      SwitchSqrt.eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))
  have hf_bd2 : ∀ h : ℤ, h ≠ 0 →
      ‖f h‖ ≤ C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (h.natAbs : ℝ) ^ (P + 2)) := by
    intro h hh
    dsimp only [f]
    rw [norm_mul, SwitchSqrt.norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * L / (d : ℝ))
    have habs : |(h : ℝ) * L / (d : ℝ)| = (h.natAbs : ℝ) * (L / (d : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hdpos, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
      ring
    have hpos_h : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hh
    have hden_le : ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (P + 2) ≤
        (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (P + 2) := by
      rw [habs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) (P + 2)
    calc ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖
        ≤ C_dec / (1 + |(h : ℝ) * L / (d : ℝ)|) ^ (P + 2) := h1
      _ ≤ C_dec / ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ (P + 2) :=
          div_le_div_of_nonneg_left hC_dec.le (by positivity) hden_le
      _ = C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (h.natAbs : ℝ) ^ (P + 2)) := by
          rw [mul_pow, div_pow, div_pow]
          field_simp [hpos_h.ne', hL.ne', hdpos.ne']
  have hf_sum : Summable (fun h : ℤ => ‖f h‖) := by
    have h1lt : 1 < P + 2 := by omega
    have hnat : Summable (fun n : ℕ => C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (n : ℝ) ^ (P + 2))) :=
      (Real.summable_one_div_nat_pow.mpr h1lt).mul_left _
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded_eventually_nat
        (g := fun n : ℕ => C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (n : ℝ) ^ (P + 2))) hnat ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd2 (n : ℤ) (by omega)
    · refine Summable.of_norm_bounded_eventually_nat
        (g := fun n : ℕ => C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (n : ℝ) ^ (P + 2))) hnat ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd2 (-(n : ℤ)) (by omega)
  have hf_summable : Summable f := hf_sum.of_norm
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit := hf_summable.sum_add_tsum_compl (s := S)
  have hsub : (∑' h : ℤ, f h) - ∑ h ∈ S, f h = ∑' h : {x : ℤ // x ∉ S}, f h := by
    linear_combination -hsplit
  rw [← mul_sub, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  let g_out (h : ℤ) : ℝ := if h ∈ S then 0 else ‖f h‖
  have hg_sum : Summable g_out :=
    hf_sum.of_nonneg_of_le (fun h => by dsimp [g_out]; split_ifs <;> positivity)
      (fun h => by dsimp [g_out]; split_ifs <;> simp [norm_nonneg])
  have hsub_g : (∑' h : {x : ℤ // x ∉ S}, ‖f h‖) = ∑' h : {x : ℤ // x ∉ S}, g_out h := by
    congr 1; ext ⟨h, hh⟩; simp [g_out, hh]
  set K_fac : ℝ := C_dec * ((d : ℝ) / L) ^ (P + 2) / ((M + 1 : ℕ) : ℝ) ^ P
  have hg_bd : ∀ h : ℤ, h ≠ 0 → g_out h ≤ K_fac * (1 / (h.natAbs : ℝ) ^ 2) := by
    intro h hh
    dsimp [g_out]
    by_cases hmem : h ∈ S
    · simp only [hmem, ↓reduceIte]; dsimp [K_fac]; positivity
    · simp only [hmem, ↓reduceIte]
      have hge_M1 : M + 1 ≤ h.natAbs := by simp only [S, Finset.mem_Icc] at hmem; omega
      have hge_M1_R : ((M + 1 : ℕ) : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast hge_M1
      calc ‖f h‖
          ≤ C_dec * ((d : ℝ) / L) ^ (P + 2) * (1 / (h.natAbs : ℝ) ^ (P + 2)) := hf_bd2 h hh
        _ = C_dec * ((d : ℝ) / L) ^ (P + 2) /
              ((h.natAbs : ℝ) ^ P * (h.natAbs : ℝ) ^ 2) := by
            rw [pow_add]; ring
        _ ≤ C_dec * ((d : ℝ) / L) ^ (P + 2) /
              (((M + 1 : ℕ) : ℝ) ^ P * (h.natAbs : ℝ) ^ 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hge_M1_R P) (by positivity)
        _ = K_fac * (1 / (h.natAbs : ℝ) ^ 2) := by dsimp [K_fac]; ring
  have htail_norm : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤ 2 * K_fac * Z2 :=
    (norm_tsum_le_tsum_norm (hf_sum.subtype (· ∉ S))).trans
      (hsub_g.le.trans (tsum_int_tail_pow_le M K_fac (by dsimp [K_fac]; positivity) g_out
        (fun h => by dsimp [g_out]; split_ifs <;> positivity) hg_sum hg_bd))
  calc (L / (d : ℝ)) * ‖∑' h : {x : ℤ // x ∉ S}, f h‖
      ≤ (L / (d : ℝ)) * (2 * K_fac * Z2) :=
        mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = 2 * C_dec * Z2 * ((d : ℝ) / L) * ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P := by
        dsimp [K_fac]
        have hpowP2 : ((d : ℝ) / L) ^ (P + 2) =
            ((d : ℝ) / L) * ((d : ℝ) / L) * ((d : ℝ) / L) ^ P := by
          rw [pow_add, pow_two]; ring
        have hdivP : ((d : ℝ) / (((M + 1 : ℕ) : ℝ) * L)) ^ P =
            ((d : ℝ) / L) ^ P / ((M + 1 : ℕ) : ℝ) ^ P := by
          rw [div_pow, div_pow, mul_pow]
          field_simp [hL.ne', hM1pos.ne']
        rw [hpowP2, hdivP]
        field_simp [hdpos.ne', hL.ne', hM1pos.ne']

end WeakChen17693

end ReboundTwoFactorCore

section ReboundTwoFactorSmoothDiag

-- Adapted from Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorSmoothDiag
open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

 
noncomputable def rChen_zmodInvNat (q a : ℕ) : ℕ :=
  if hq : q = 0 then 0 else
    let _ : NeZero q := ⟨hq⟩
    (((a : ZMod q)⁻¹).val)

lemma rChen_zmodInvNat_eq (q a : ℕ) [hq : NeZero q] :
    rChen_zmodInvNat q a = (((a : ZMod q)⁻¹).val) := by
  unfold rChen_zmodInvNat
  split_ifs with h0
  · exact False.elim ((NeZero.ne q) h0)
  · rfl

 
lemma rChen_sum_moebius_divisors_gcd_eq {d M : ℕ} (hM : 1 ≤ M) :
    (∑ e ∈ M.divisors, if e ∣ d then (ArithmeticFunction.moebius e : ℂ) else 0) =
      if Nat.Coprime d M then (1 : ℂ) else 0 := by
  set g := Nat.gcd d M
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right d hM
  have hdiv_eq : M.divisors.filter (fun e => e ∣ d) = g.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨heM, _⟩, hed⟩
      exact ⟨Nat.dvd_gcd hed heM, by omega⟩
    · rintro ⟨heg, _⟩
      exact ⟨⟨heg.trans (Nat.gcd_dvd_right d M), by omega⟩, heg.trans (Nat.gcd_dvd_left d M)⟩
  rw [← Finset.sum_filter, hdiv_eq]
  have hmz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g =
      (1 : ArithmeticFunction ℤ) g := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
  have hmz_sum : (∑ e ∈ g.divisors, ArithmeticFunction.moebius e) = if g = 1 then 1 else 0 := by
    have h1 : (∑ x ∈ g.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ e ∈ g.divisors, ArithmeticFunction.moebius e := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      apply Finset.sum_congr rfl
      intro e he
      have hq_ne : g / e ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp he).1)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hg_pos)).ne'
      simp [ArithmeticFunction.zeta_apply, hq_ne]
    rw [← h1, hmz]
  have hcast : (∑ e ∈ g.divisors, (ArithmeticFunction.moebius e : ℂ)) =
      (((∑ e ∈ g.divisors, ArithmeticFunction.moebius e : ℤ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, hmz_sum]
  dsimp [g]
  by_cases hc : Nat.Coprime d M
  · rw [if_pos hc, if_pos hc.gcd_eq_one]; simp
  · have hne : Nat.gcd d M ≠ 1 := hc
    rw [if_neg hc, if_neg hne]; simp

end WeakChen17693

end ReboundTwoFactorSmoothDiag

section ReboundTwoFactorBridge

-- Adapted from Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorBridge
open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

lemma rChen_card_Icc_mod_eq_le (N d r : ℕ) :
    ((Finset.Icc 1 N).filter (fun m => m % d = r)).card ≤ N / d + 1 := by
  by_cases hd0 : d = 0
  · subst hd0
    have hsub : (Finset.Icc 1 N).filter (fun m => m % 0 = r) ⊆ {r} := by
      intro m hm
      have hmr := (Finset.mem_filter.mp hm).2
      rw [Nat.mod_zero] at hmr
      exact Finset.mem_singleton.mpr hmr
    simpa using Finset.card_le_card hsub
  · refine (Finset.card_le_card_of_injOn (t := Finset.range (N / d + 1)) (fun m => m / d) ?_ ?_).trans
      (by simp)
    · intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm1))
    · intro m₁ hm₁ m₂ hm₂ hdiv
      dsimp at hdiv
      have hr₁ : m₁ % d = r := (Finset.mem_filter.mp hm₁).2
      have hr₂ : m₂ % d = r := (Finset.mem_filter.mp hm₂).2
      calc m₁ = d * (m₁ / d) + m₁ % d := (Nat.div_add_mod m₁ d).symm
        _ = d * (m₂ / d) + m₂ % d := by rw [hdiv, hr₁, hr₂]
        _ = m₂ := Nat.div_add_mod m₂ d

end WeakChen17693

end ReboundTwoFactorBridge

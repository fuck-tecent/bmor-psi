import Mathlib
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Range1
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped ComplexConjugate Classical

namespace SwitchSqrt

/-- Super-multiplicativity of Euler totient: phi(a) * phi(b) <= phi(a * b). -/
lemma totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  -- Use exact identity: totient(a * b) * totient(gcd a b) = totient(a) * totient(b) * gcd a b.
  have hid : (a * b).totient * (Nat.gcd a b).totient = a.totient * b.totient * Nat.gcd a b := by
    have hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        ((m * n).totient : ℚ) * ((Nat.gcd m n).totient : ℚ) =
          (m.totient : ℚ) * (n.totient : ℚ) * (Nat.gcd m n : ℚ) := by
      intro m n hm hn
      rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors,
        Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors]
      have hunion : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
        Nat.primeFactors_mul (by omega) (by omega)
      have hinter : (Nat.gcd m n).primeFactors = m.primeFactors ∩ n.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨hp, ⟨hpm, hpn⟩, _⟩
          exact ⟨⟨hp, hpm, by omega⟩, ⟨hp, hpn, by omega⟩⟩
        · rintro ⟨⟨hp, hpm, _⟩, ⟨_, hpn, _⟩⟩
          exact ⟨hp, ⟨hpm, hpn⟩, Nat.gcd_ne_zero_left (by omega)⟩
      rw [hunion, hinter]
      have hprod := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors)
        (f := fun p : ℕ => (1 - (p : ℚ)⁻¹))
      push_cast
      linear_combination (m : ℚ) * (n : ℚ) * (Nat.gcd m n : ℚ) * hprod
    have hq := hmul a b (by omega) (by omega)
    exact_mod_cast hq
  have hgpos : 0 < (Nat.gcd a b).totient :=
    Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))
  have hgle : (Nat.gcd a b).totient ≤ Nat.gcd a b := Nat.totient_le (Nat.gcd a b)
  nlinarith

/-- Sum of 1 / phi(m) over m in Icc 1 N is bounded by (2 log N + 1) * (log N + 1). -/
lemma sum_inv_totient_Icc_le (N : ℕ) (hN : 1 ≤ N) :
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

/-- Abel summation norm bound on Ioc a b with nonnegative nonincreasing real weights. -/
lemma abel_Ioc_norm_le {a b : ℕ} (hab : a < b) (f : ℕ → ℂ) (w : ℕ → ℝ)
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

/-- Unconditional Siegel-Walfisz bound for prime character sums on any subdyadic interval (Y1, Y2]
for primitive characters of conductor 2 <= q <= (log Y2)^B. -/
theorem prime_char_sum_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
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
  -- Bound the prime-only initial sum for every Y in [Y1, Y2].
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
    -- Prime-power difference:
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
  have habel := abel_Ioc_norm_le hlt logPrime w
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

/-- Wrapper for the multiplicative large sieve on Ioc a b and moduli f in Icc 1 F. -/
lemma mult_large_sieve_Ioc (F a b : ℕ) (hab : a ≤ b) (c : ℕ → ℂ) :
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

/-- Passing a prime character sum from χ (mod d) to its primitive character χ* (mod f)
when every prime in P is strictly larger than d: exact equality. -/
lemma prime_char_sum_eq_primitive_of_gt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ d < p) :
    ∑ p ∈ P, χ (p : ZMod d) =
      ∑ p ∈ P, χ.primitiveCharacter (p : ZMod χ.conductor) := by
  have heq := χ.changeLevel_primitiveCharacter
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpr, hgt⟩ := hP p hp
  have hcop : Nat.Coprime p d :=
    hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos d) hgt)
  conv_lhs => rw [← heq]
  simpa only [Int.cast_natCast] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter χ.conductor_dvd_level
      (Nat.isCoprime_iff_coprime.mpr hcop)

/-- Passing a prime character sum from changeLevel hfdvd ψ (mod d) to ψ (mod f)
when at most one prime in P divides d: error at most 1. -/
lemma prime_char_sum_changeLevel_le_add_one {f d : ℕ} [NeZero d] (hfdvd : f ∣ d)
    (ψ : DirichletCharacter ℂ f) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (huniq : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ∣ d → p₂ ∣ d → p₁ = p₂) :
    ‖∑ p ∈ P, (DirichletCharacter.changeLevel hfdvd ψ) (p : ZMod d)‖ ≤
      ‖∑ p ∈ P, ψ (p : ZMod f)‖ + 1 := by
  set χ := DirichletCharacter.changeLevel hfdvd ψ
  have hdiff : (∑ p ∈ P, χ (p : ZMod d)) - ∑ p ∈ P, ψ (p : ZMod f) =
      ∑ p ∈ P.filter (fun p => p ∣ d),
        (χ (p : ZMod d) - ψ (p : ZMod f)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hdvd : p ∣ d
    · simp [hdvd]
    · simp only [hdvd, ↓reduceIte]
      have hcop : Nat.Coprime p d := (hP p hp).coprime_iff_not_dvd.mpr hdvd
      have hch : χ (p : ZMod d) = ψ (p : ZMod f) := by
        simpa only [χ, Int.cast_natCast] using
          DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfdvd
            (Nat.isCoprime_iff_coprime.mpr hcop)
      rw [hch, sub_self]
  have hcard : (P.filter (fun p => p ∣ d)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    exact huniq p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  have hterm : ∀ p ∈ P.filter (fun p => p ∣ d),
      ‖χ (p : ZMod d) - ψ (p : ZMod f)‖ ≤ 1 := by
    intro p hp
    have hdvd : p ∣ d := (Finset.mem_filter.mp hp).2
    have hnotu : ¬ IsUnit (p : ZMod d) := by
      intro hu
      have hcop := (ZMod.isUnit_iff_coprime p d).mp hu
      have hp1 : p = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
      exact (hP p (Finset.mem_filter.mp hp).1).ne_one hp1
    have hz : χ (p : ZMod d) = 0 := MulChar.map_nonunit χ hnotu
    rw [hz, zero_sub, norm_neg]
    exact ψ.norm_le_one _
  have hdiff_norm : ‖(∑ p ∈ P, χ (p : ZMod d)) - ∑ p ∈ P, ψ (p : ZMod f)‖ ≤ 1 := by
    rw [hdiff]
    calc ‖∑ p ∈ P.filter (fun p => p ∣ d), (χ (p : ZMod d) - ψ (p : ZMod f))‖
        ≤ ∑ p ∈ P.filter (fun p => p ∣ d), ‖χ (p : ZMod d) - ψ (p : ZMod f)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P.filter (fun p => p ∣ d), (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((P.filter (fun p => p ∣ d)).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have htri := norm_le_norm_add_norm_sub' (∑ p ∈ P, χ (p : ZMod d)) (∑ p ∈ P, ψ (p : ZMod f))
  linarith

/-- Character expansion bound for |disc (primeRect I J) d| in terms of primitive characters
of conductors f | d, 2 <= f. -/
lemma abs_disc_primeRect_le_primitive {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (I J : Finset ℕ)
    (hJ_gt : ∀ q ∈ J.filter Nat.Prime, d < q)
    (hI_uniq : ∀ r₁ ∈ I.filter Nat.Prime, ∀ r₂ ∈ I.filter Nat.Prime, r₁ ∣ d → r₂ ∣ d → r₁ = r₂) :
    |disc (primeRect I J) d| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f),
          ∑ χ : DirichletCharacter ℂ f,
            if χ.IsPrimitive then
              (‖∑ r ∈ I.filter Nat.Prime, χ (r : ZMod f)‖ + 1) *
                ‖∑ q ∈ J.filter Nat.Prime, χ (q : ZMod f)‖
            else 0 := by
  have hd0 : d ≠ 0 := by omega
  let : NeZero d := ⟨hd0⟩
  have hcop2 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have hu2 : IsUnit (2 : ZMod d) := (ZMod.isUnit_iff_coprime 2 d).mpr hcop2
  let Ip := I.filter Nat.Prime
  let Jp := J.filter Nat.Prime
  -- Character orthogonality for every n : ℕ:
  -- (if n % d = 2 % d then 1 else 0) - (if Coprime n d then 1/phi(d) else 0)
  -- = (1/phi(d)) * sum_{χ != 1} χ(2)⁻¹ * χ(n).
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  have horth_n : ∀ n : ℕ,
      ((if n % d = 2 % d then (1 : ℂ) else 0) -
        (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (2 : ZMod d)⁻¹ * χ (n : ZMod d) := by
    intro n
    have hsum_all := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu2 (n : ZMod d)
    have hsplit : ∑ χ : DirichletCharacter ℂ d, χ (2 : ZMod d)⁻¹ * χ (n : ZMod d) =
        (1 : DirichletCharacter ℂ d) (2 : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            χ (2 : ZMod d)⁻¹ * χ (n : ZMod d) := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun χ : DirichletCharacter ℂ d => χ (2 : ZMod d)⁻¹ * χ (n : ZMod d))
        (Finset.mem_univ (1 : DirichletCharacter ℂ d))
      rw [← h1]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext χ; simp
    have h1_val : (1 : DirichletCharacter ℂ d) (2 : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) =
        if Nat.Coprime n d then (1 : ℂ) else 0 := by
      have h2inv : IsUnit ((2 : ZMod d)⁻¹) :=
        ⟨⟨(2 : ZMod d)⁻¹, (2 : ZMod d), ZMod.inv_mul_of_unit _ hu2, ZMod.mul_inv_of_unit _ hu2⟩, rfl⟩
      rw [MulChar.one_apply h2inv, one_mul]
      by_cases hcn : Nat.Coprime n d
      · simp [hcn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hcn)]
      · simp [hcn, MulChar.map_nonunit _ (fun h => hcn ((ZMod.isUnit_iff_coprime n d).mp h))]
    have hmod_iff : ((2 : ZMod d) = (n : ZMod d)) ↔ (n % d = 2 % d) := by
      change (((2 : ℕ) : ZMod d) = (n : ZMod d)) ↔ (n % d = 2 % d)
      rw [eq_comm, ZMod.natCast_eq_natCast_iff']
    simp only [hmod_iff] at hsum_all
    rw [h1_val] at hsplit
    have hsum_ne1 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (2 : ZMod d)⁻¹ * χ (n : ZMod d) =
        (if n % d = 2 % d then (Nat.totient d : ℂ) else 0) -
          (if Nat.Coprime n d then (1 : ℂ) else 0) := by
      linear_combination hsum_all - hsplit
    rw [hsum_ne1]
    split_ifs <;> field_simp [hphi_ne] <;> ring
  have hdiscC : (disc (primeRect I J) d : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ (2 : ZMod d)⁻¹ * (∑ r ∈ Ip, χ (r : ZMod d)) * (∑ q ∈ Jp, χ (q : ZMod d)) := by
    have h1 : (disc (primeRect I J) d : ℂ) =
        ∑ v ∈ primeRect I J,
          ((if (v.1 * v.2) % d = 2 % d then (1 : ℂ) else 0) -
            (if Nat.Coprime (v.1 * v.2) d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) := by
      unfold disc
      push_cast
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_div]
      ring
    rw [h1]
    simp_rw [horth_n]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    change ∑ v ∈ Ip ×ˢ Jp, χ (2 : ZMod d)⁻¹ * χ ((v.1 * v.2 : ℕ) : ZMod d) = _
    rw [Finset.sum_product]
    simp_rw [Nat.cast_mul, map_mul]
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hnorm_disc : |disc (primeRect I J) d| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖ := by
    have h0 : |disc (primeRect I J) d| = ‖(disc (primeRect I J) d : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h0, hdiscC, norm_mul]
    have hphi_norm : ‖(1 : ℂ) / (Nat.totient d : ℂ)‖ = 1 / (Nat.totient d : ℝ) := by
      rw [one_div, norm_inv, Complex.norm_natCast, one_div]
    rw [hphi_norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro χ _
    rw [norm_mul, norm_mul]
    have h2n : ‖χ (2 : ZMod d)⁻¹‖ ≤ 1 := χ.norm_le_one _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) h2n) (norm_nonneg _)
  -- Group nonprincipal χ (mod d) by conductor f | d, 2 <= f, and pass to primitiveCharacter.
  have hgroup : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ≤
      ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f),
        ∑ χ : DirichletCharacter ℂ f,
          if χ.IsPrimitive then
            (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
          else 0 := by
    -- Fiberwise by χ.conductor over d.divisors.filter (2 <= ·).
    have hmaps : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
        χ.conductor ∈ d.divisors.filter (fun f => 2 ≤ f) := by
      intro χ hχ
      have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
      have hdvd : χ.conductor ∣ d := χ.conductor_dvd_level
      have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hne1c : χ.conductor ≠ 1 := by
        intro hc1
        apply hne1
        have heq := χ.changeLevel_primitiveCharacter
        have hp1 : χ.primitiveCharacter = 1 := by
          have hsub : Subsingleton (DirichletCharacter ℂ χ.conductor) := by
            rw [hc1]; infer_instance
          exact Subsingleton.elim _ _
        rw [← heq, hp1, map_one]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd0⟩, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro f hf
    have hfdvd : f ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
    have hf0 : f ≠ 0 := by have := (Finset.mem_filter.mp hf).2; omega
    let : NeZero f := ⟨hf0⟩
    -- Map each χ in fiber to χ_f : DirichletCharacter ℂ f via cast along χ.conductor = f.
    -- In fact, changeLevel hfdvd is INJECTIVE from primitive characters mod f into characters mod d!
    let fib := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).filter
      (fun χ => χ.conductor = f)
    let primF := Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
    have hprim_eq : (∑ ψ : DirichletCharacter ℂ f,
        if ψ.IsPrimitive then
          (‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, ψ (q : ZMod f)‖
        else 0) =
        ∑ ψ ∈ primF, (‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, ψ (q : ZMod f)‖ := by
      rw [Finset.sum_filter]
    rw [hprim_eq]
    -- Every χ in fib is of the form changeLevel hfdvd ψ for a unique ψ in primF.
    have hinj : ∀ χ ∈ fib, ∃ ψ ∈ primF, DirichletCharacter.changeLevel hfdvd ψ = χ := by
      intro χ hχ
      have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
      let ψ : DirichletCharacter ℂ f := hcf ▸ χ.primitiveCharacter
      have hψp : ψ.IsPrimitive := by
        subst hcf
        exact χ.primitiveCharacter_isPrimitive
      have hψeq : DirichletCharacter.changeLevel hfdvd ψ = χ := by
        subst hcf
        exact χ.changeLevel_primitiveCharacter
      exact ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψp⟩, hψeq⟩
    -- Use Finset.sum_le_sum_of_ne_zero / injection via image of changeLevel!
    have hfib_sub : fib ⊆ primF.image (DirichletCharacter.changeLevel hfdvd) := by
      intro χ hχ
      obtain ⟨ψ, hψ, hψeq⟩ := hinj χ hχ
      exact Finset.mem_image.mpr ⟨ψ, hψ, hψeq⟩
    calc ∑ χ ∈ fib, ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖
        ≤ ∑ χ ∈ primF.image (DirichletCharacter.changeLevel hfdvd),
            ‖∑ r ∈ Ip, χ (r : ZMod d)‖ * ‖∑ q ∈ Jp, χ (q : ZMod d)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hfib_sub (fun _ _ _ => by positivity)
      _ = ∑ ψ ∈ primF,
            ‖∑ r ∈ Ip, (DirichletCharacter.changeLevel hfdvd ψ) (r : ZMod d)‖ *
              ‖∑ q ∈ Jp, (DirichletCharacter.changeLevel hfdvd ψ) (q : ZMod d)‖ := by
          rw [Finset.sum_image]
          intro ψ₁ _ ψ₂ _ heq
          exact DirichletCharacter.changeLevel_injective hfdvd heq
      _ ≤ ∑ ψ ∈ primF,
            (‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, ψ (q : ZMod f)‖ := by
          apply Finset.sum_le_sum
          intro ψ _
          have hq_eq : ∑ q ∈ Jp, (DirichletCharacter.changeLevel hfdvd ψ) (q : ZMod d) =
              ∑ q ∈ Jp, ψ (q : ZMod f) := by
            apply Finset.sum_congr rfl
            intro q hq
            have hqpr : q.Prime := (Finset.mem_filter.mp hq).2
            have hqgt : d < q := hJ_gt q hq
            have hcop : Nat.Coprime q d :=
              hqpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hqgt)
            simpa only [Int.cast_natCast] using
              DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfdvd
                (Nat.isCoprime_iff_coprime.mpr hcop)
          have hr_le : ‖∑ r ∈ Ip, (DirichletCharacter.changeLevel hfdvd ψ) (r : ZMod d)‖ ≤
              ‖∑ r ∈ Ip, ψ (r : ZMod f)‖ + 1 :=
            prime_char_sum_changeLevel_le_add_one hfdvd ψ Ip
              (fun r hr => (Finset.mem_filter.mp hr).2) hI_uniq
          rw [hq_eq]
          exact mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
  dsimp only [Ip, Jp] at hnorm_disc hgroup
  exact hnorm_disc.trans (mul_le_mul_of_nonneg_left hgroup (by positivity))

/-- Dyadic sum of primitive character sums via Cauchy-Schwarz and MultiplicativeLargeSieve:
sum_{f in (F, 2F]} (1/f) sum_{χ prim} (|S_I(χ)| + 1) * |S_J(χ)|. -/
lemma dyadic_large_sieve_bilinear_bound (F R₁ R₂ Q₁ Q₂ : ℕ)
    (hF : 1 ≤ F) (hR : R₁ ≤ R₂) (hQ : Q₁ ≤ Q₂) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    (∑ f ∈ Finset.Ioc F (2 * F),
      (1 / (f : ℝ)) *
        ∑ χ : DirichletCharacter ℂ f,
          if χ.IsPrimitive then
            (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
          else 0) ≤
      (1 / (F : ℝ)) *
        (Real.sqrt ((4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((R₂ - R₁ : ℕ) : ℝ)) +
          2 * (F : ℝ)) *
        Real.sqrt ((4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by
  set Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
  set Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  -- Pull out 1/F >= 1/f on f in (F, 2F].
  have hpull : (∑ f ∈ Finset.Ioc F (2 * F),
      (1 / (f : ℝ)) *
        ∑ χ : DirichletCharacter ℂ f,
          if χ.IsPrimitive then
            (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
          else 0) ≤
      (1 / (F : ℝ)) *
        ∑ f ∈ Finset.Icc 1 (2 * F),
          ∑ χ : DirichletCharacter ℂ f,
            if χ.IsPrimitive then
              (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
            else 0 := by
    have hsub : Finset.Ioc F (2 * F) ⊆ Finset.Icc 1 (2 * F) := by
      intro f hf
      have h1 := (Finset.mem_Ioc.mp hf).1
      have h2 := (Finset.mem_Ioc.mp hf).2
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    calc (∑ f ∈ Finset.Ioc F (2 * F),
            (1 / (f : ℝ)) *
              ∑ χ : DirichletCharacter ℂ f,
                if χ.IsPrimitive then
                  (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
                else 0)
        ≤ (∑ f ∈ Finset.Ioc F (2 * F),
            (1 / (F : ℝ)) *
              ∑ χ : DirichletCharacter ℂ f,
                if χ.IsPrimitive then
                  (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
                else 0) := by
          apply Finset.sum_le_sum
          intro f hf
          have hFf : (F : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hf).1.le
          have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ f,
              if χ.IsPrimitive then
                (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
              else 0 := Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
          exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hFpos hFf) hnn
      _ = (1 / (F : ℝ)) *
            ∑ f ∈ Finset.Ioc F (2 * F),
              ∑ χ : DirichletCharacter ℂ f,
                if χ.IsPrimitive then
                  (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
                else 0 := by rw [← Finset.mul_sum]
      _ ≤ (1 / (F : ℝ)) *
            ∑ f ∈ Finset.Icc 1 (2 * F),
              ∑ χ : DirichletCharacter ℂ f,
                if χ.IsPrimitive then
                  (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
                else 0 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
  -- Apply Cauchy-Schwarz over pairs (f, χ) with f in Icc 1 (2F) and χ primitive.
  let cI (k : ℕ) : ℂ := if k.Prime then 1 else 0
  have hSI : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ∑ r ∈ Ip, χ (r : ZMod f) = ∑ k ∈ Finset.Ioc R₁ R₂, cI k * χ (k : ZMod f) := by
    intro f χ
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro k _; dsimp [cI]; split_ifs <;> simp
  have hSJ : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ∑ q ∈ Jp, χ (q : ZMod f) = ∑ k ∈ Finset.Ioc Q₁ Q₂, cI k * χ (k : ZMod f) := by
    intro f χ
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro k _; dsimp [cI]; split_ifs <;> simp
  have hL2I : ∑ k ∈ Finset.Ioc R₁ R₂, ‖cI k‖ ^ 2 ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
    calc ∑ k ∈ Finset.Ioc R₁ R₂, ‖cI k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ioc R₁ R₂, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro k _; dsimp [cI]; split_ifs <;> simp
      _ = ((R₂ - R₁ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
  have hL2J : ∑ k ∈ Finset.Ioc Q₁ Q₂, ‖cI k‖ ^ 2 ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
    calc ∑ k ∈ Finset.Ioc Q₁ Q₂, ‖cI k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ioc Q₁ Q₂, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro k _; dsimp [cI]; split_ifs <;> simp
      _ = ((Q₂ - Q₁ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hlsI : (∑ f ∈ Finset.Icc 1 (2 * F),
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then ‖∑ r ∈ Ip, χ (r : ZMod f)‖ ^ 2 else 0) ≤
      (4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((R₂ - R₁ : ℕ) : ℝ) := by
    simp_rw [hSI]
    have h1 := mult_large_sieve_Ioc (2 * F) R₁ R₂ hR cI
    have h2 : Real.pi * ((R₂ - R₁ : ℕ) : ℝ) + ((2 * F : ℕ) : ℝ) ^ 2 ≤
        4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (R₂ - R₁)]
    exact h1.trans (mul_le_mul h2 hL2I (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
  have hlsJ : (∑ f ∈ Finset.Icc 1 (2 * F),
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then ‖∑ q ∈ Jp, χ (q : ZMod f)‖ ^ 2 else 0) ≤
      (4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
    simp_rw [hSJ]
    have h1 := mult_large_sieve_Ioc (2 * F) Q₁ Q₂ hQ cI
    have h2 : Real.pi * ((Q₂ - Q₁ : ℕ) : ℝ) + ((2 * F : ℕ) : ℝ) ^ 2 ≤
        4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Q₂ - Q₁)]
    exact h1.trans (mul_le_mul h2 hL2J (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
  have hcnt : (∑ f ∈ Finset.Icc 1 (2 * F),
      ∑ χ : DirichletCharacter ℂ f, if χ.IsPrimitive then (1 : ℝ) else 0) ≤ 4 * (F : ℝ) ^ 2 := by
    calc (∑ f ∈ Finset.Icc 1 (2 * F),
            ∑ χ : DirichletCharacter ℂ f, if χ.IsPrimitive then (1 : ℝ) else 0)
        ≤ ∑ f ∈ Finset.Icc 1 (2 * F), ∑ _χ : DirichletCharacter ℂ f, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro f _; apply Finset.sum_le_sum; intro χ _; split_ifs <;> norm_num
      _ = ∑ f ∈ Finset.Icc 1 (2 * F), (Nat.totient f : ℝ) := by
          apply Finset.sum_congr rfl; intro f hf
          have hf0 : f ≠ 0 := by have := (Finset.mem_Icc.mp hf).1; omega
          let : NeZero f := ⟨hf0⟩
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      _ ≤ ∑ _f ∈ Finset.Icc 1 (2 * F), (2 * (F : ℝ)) := by
          apply Finset.sum_le_sum; intro f hf
          have hle : f.totient ≤ 2 * F := (Nat.totient_le f).trans (Finset.mem_Icc.mp hf).2
          exact_mod_cast hle
      _ = ((2 * F : ℕ) : ℝ) * (2 * (F : ℝ)) := by simp [Nat.card_Icc]
      _ = 4 * (F : ℝ) ^ 2 := by push_cast; ring
  -- Split (|S_I| + 1) * |S_J| = |S_I| * |S_J| + 1 * |S_J| and apply CS to each.
  let idx : Finset (Σ f : ℕ, DirichletCharacter ℂ f) :=
    (Finset.Icc 1 (2 * F)).sigma (fun f => Finset.univ.filter (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive))
  have hcs_gen : ∀ (u v : (Σ f : ℕ, DirichletCharacter ℂ f) → ℝ),
      (∀ x ∈ idx, 0 ≤ u x) → (∀ x ∈ idx, 0 ≤ v x) →
      ∑ x ∈ idx, u x * v x ≤ Real.sqrt (∑ x ∈ idx, u x ^ 2) * Real.sqrt (∑ x ∈ idx, v x ^ 2) := by
    intro u v hu hv
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq idx u v
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_sigma : ∀ (g : ∀ f : ℕ, DirichletCharacter ℂ f → ℝ),
      (∑ f ∈ Finset.Icc 1 (2 * F), ∑ χ : DirichletCharacter ℂ f, if χ.IsPrimitive then g f χ else 0) =
      ∑ x ∈ idx, g x.1 x.2 := by
    intro g
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_filter]
  have h1 := hcs_gen (fun x => ‖∑ r ∈ Ip, x.2 (r : ZMod x.1)‖)
    (fun x => ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have h2 := hcs_gen (fun _ => (1 : ℝ))
    (fun x => ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖)
    (fun _ _ => zero_le_one) (fun _ _ => norm_nonneg _)
  have h1_eval : ∑ x ∈ idx, ‖∑ r ∈ Ip, x.2 (r : ZMod x.1)‖ ^ 2 ≤
      (4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((R₂ - R₁ : ℕ) : ℝ) := by
    rw [← hsum_sigma (fun f χ => ‖∑ r ∈ Ip, χ (r : ZMod f)‖ ^ 2)]; exact hlsI
  have hJ_eval : ∑ x ∈ idx, ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖ ^ 2 ≤
      (4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
    rw [← hsum_sigma (fun f χ => ‖∑ q ∈ Jp, χ (q : ZMod f)‖ ^ 2)]; exact hlsJ
  have h1_cnt : ∑ x ∈ idx, (1 : ℝ) ^ 2 ≤ 4 * (F : ℝ) ^ 2 := by
    simpa only [one_pow] using (by rw [← hsum_sigma (fun _ _ => (1 : ℝ))]; exact hcnt)
  have hsqrt_4F : Real.sqrt (4 * (F : ℝ) ^ 2) = 2 * (F : ℝ) := by
    rw [show 4 * (F : ℝ) ^ 2 = (2 * (F : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hcomb : (∑ f ∈ Finset.Icc 1 (2 * F),
      ∑ χ : DirichletCharacter ℂ f,
        if χ.IsPrimitive then
          (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
        else 0) ≤
      (Real.sqrt ((4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((R₂ - R₁ : ℕ) : ℝ)) +
        2 * (F : ℝ)) *
      Real.sqrt ((4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by
    rw [hsum_sigma (fun f χ => (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖)]
    have hsplit : ∑ x ∈ idx, (‖∑ r ∈ Ip, x.2 (r : ZMod x.1)‖ + 1) * ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖ =
        (∑ x ∈ idx, ‖∑ r ∈ Ip, x.2 (r : ZMod x.1)‖ * ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖) +
        (∑ x ∈ idx, (1 : ℝ) * ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hsplit]
    have hs1 : Real.sqrt (∑ x ∈ idx, ‖∑ r ∈ Ip, x.2 (r : ZMod x.1)‖ ^ 2) ≤
        Real.sqrt ((4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((R₂ - R₁ : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt h1_eval
    have hs2 : Real.sqrt (∑ x ∈ idx, (1 : ℝ) ^ 2) ≤ 2 * (F : ℝ) := by
      rw [← hsqrt_4F]; exact Real.sqrt_le_sqrt h1_cnt
    have hsJ : Real.sqrt (∑ x ∈ idx, ‖∑ q ∈ Jp, x.2 (q : ZMod x.1)‖ ^ 2) ≤
        Real.sqrt ((4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt hJ_eval
    have hpartA := h1.trans (mul_le_mul hs1 hsJ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hpartB := h2.trans (mul_le_mul hs2 hsJ (Real.sqrt_nonneg _) (by positivity))
    linarith
  calc _ ≤ (1 / (F : ℝ)) * _ := hpull
    _ ≤ (1 / (F : ℝ)) *
          ((Real.sqrt ((4 * ((R₂ - R₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((R₂ - R₁ : ℕ) : ℝ)) +
            2 * (F : ℝ)) *
          Real.sqrt ((4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = _ := by ring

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

/-- Dyadic covering lemma: Ioc F0 D0 is covered by at most log_2(D0) + 1 dyadic blocks (2^j * F0, 2^(j+1) * F0]. -/
lemma sum_Ioc_le_dyadic (F₀ D₀ : ℕ) (hF₀ : 1 ≤ F₀) (_hFD : F₀ ≤ D₀) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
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

/-- Range 1 rectangle discrepancy bound for odd moduli d <= D0:
combines character expansion, Siegel-Walfisz for f <= F0, and MultiplicativeLargeSieve for F0 < f <= D0. -/
theorem range1_rect_sum_bound (D₀ F₀ R₁ R₂ Q₁ Q₂ : ℕ) (Msw : ℝ)
    (hF₀ : 2 ≤ F₀) (hFD : F₀ ≤ D₀) (hR : R₁ < R₂) (hQ : Q₁ < Q₂)
    (hQ_gt : D₀ < Q₁) (hR_sq : D₀ < R₁ ^ 2) (hMsw0 : 0 ≤ Msw)
    (hsw : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw) :
    ∑ d ∈ (Finset.Icc 1 D₀).filter Odd, |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| ≤
      (2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1) *
        ((F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw +
          ((Nat.log 2 D₀ + 1 : ℕ) : ℝ) *
            ((2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2) *
              (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
                Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) +
            (4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
              4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
              4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
              4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              4 * ((Q₂ - Q₁ : ℕ) : ℝ)))) := by
  set Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
  set Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  have hD₀ : 1 ≤ D₀ := by omega
  let G (f : ℕ) : ℝ :=
    ∑ χ : DirichletCharacter ℂ f,
      if χ.IsPrimitive then
        (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
      else 0
  have hG_nn : ∀ f, 0 ≤ G f := fun f =>
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  -- Step 1: apply abs_disc_primeRect_le_primitive for each odd d <= D0 and swap d, f.
  have hstep1 : ∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
        |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| ≤
      ∑ f ∈ Finset.Icc 2 D₀,
        (∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)) * G f := by
    have hper : ∀ d ∈ (Finset.Icc 1 D₀).filter Odd,
        |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| ≤
          (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdD : d ≤ D₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hodd : Odd d := (Finset.mem_filter.mp hd).2
      dsimp only [G, Ip, Jp]
      exact abs_disc_primeRect_le_primitive hd1 hodd (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)
        (fun q hq => by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega)
        (fun r₁ hr₁ r₂ hr₂ h1 h2 => by
          by_contra hne
          have hp1 : r₁.Prime := (Finset.mem_filter.mp hr₁).2
          have hp2 : r₂.Prime := (Finset.mem_filter.mp hr₂).2
          have hcop : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hp1 hp2).mpr hne
          have hmul_dvd : r₁ * r₂ ∣ d := hcop.mul_dvd_of_dvd_of_dvd h1 h2
          have hle : r₁ * r₂ ≤ d := Nat.le_of_dvd (by omega) hmul_dvd
          have hgt1 : R₁ < r₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1
          have hgt2 : R₁ < r₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1
          have hsq : R₁ ^ 2 < r₁ * r₂ := by rw [sq]; exact Nat.mul_lt_mul'' hgt1 hgt2
          omega)
    calc ∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
            |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|
        ≤ ∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
            (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), G f :=
          Finset.sum_le_sum hper
      _ ≤ ∑ d ∈ Finset.Icc 1 D₀,
            ∑ f ∈ Finset.Icc 2 D₀,
              if f ∣ d then (1 / (Nat.totient d : ℝ)) * G f else 0 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg (fun f _ => hG_nn f)))).trans ?_
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdD : d ≤ D₀ := (Finset.mem_Icc.mp hd).2
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            have hdvd : f ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
            have hf2 : 2 ≤ f := (Finset.mem_filter.mp hf).2
            have hfD : f ≤ D₀ := (Nat.le_of_dvd (by omega) hdvd).trans hdD
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf2, hfD⟩, hdvd⟩
          · intro f _ _; exact mul_nonneg (by positivity) (hG_nn f)
      _ = ∑ f ∈ Finset.Icc 2 D₀,
            ∑ d ∈ Finset.Icc 1 D₀,
              if f ∣ d then (1 / (Nat.totient d : ℝ)) * G f else 0 := Finset.sum_comm
      _ = ∑ f ∈ Finset.Icc 2 D₀,
            (∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)) * G f := by
          apply Finset.sum_congr rfl
          intro f hf
          have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
          rw [← Finset.sum_filter, ← Finset.sum_mul, Finset.sum_mul]
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_bij (fun d _ => d / f) ?_ ?_ ?_ ?_
          · intro d hd
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            have hdD : d ≤ D₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
            have hfd : f ∣ d := (Finset.mem_filter.mp hd).2
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hfd) (by omega),
              Nat.div_le_div_right hdD⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, heq]
          · intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmD : m ≤ D₀ / f := (Finset.mem_Icc.mp hm).2
            refine ⟨f * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right f m⟩,
              Nat.mul_div_cancel_left m (by omega)⟩
            exact (Nat.mul_le_mul_left f hmD).trans (Nat.mul_div_le D₀ f)
          · intro d hd
            rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
  -- Step 2: bound sum_m 1/phi(f*m) <= (1/phi(f)) * (2 log D0 + 1)(log D0 + 1) <= (2 log D0 + 1)^2 (log D0 + 1) / f.
  have hlogD_nn : 0 ≤ Real.log (D₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hD₀)
  have hcoeff : ∀ f ∈ Finset.Icc 2 D₀,
      ∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ) ≤
        ((2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1)) * (1 / (f : ℝ)) := by
    intro f hf
    have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
    have hfD : f ≤ D₀ := (Finset.mem_Icc.mp hf).2
    have hqf_pos : 1 ≤ D₀ / f := Nat.div_pos hfD (by omega)
    have hqf_le : D₀ / f ≤ D₀ := Nat.div_le_self D₀ f
    have hphi_f_pos : (0 : ℝ) < (Nat.totient f : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hinv_f : (1 : ℝ) / (Nat.totient f : ℝ) ≤ (2 * Real.log (D₀ : ℝ) + 1) * (1 / (f : ℝ)) := by
      have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have h1 := div_totient_le_two_log_add_one f (by omega)
      have h2 : Real.log (f : ℝ) ≤ Real.log (D₀ : ℝ) := Real.log_le_log hfpos (by exact_mod_cast hfD)
      calc (1 : ℝ) / (Nat.totient f : ℝ)
          = ((f : ℝ) / (Nat.totient f : ℝ)) * (1 / (f : ℝ)) := by field_simp [hfpos.ne']
        _ ≤ (2 * Real.log (D₀ : ℝ) + 1) * (1 / (f : ℝ)) := by gcongr; linarith
    have hm_sum : ∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient m : ℝ) ≤
        (2 * Real.log (D₀ : ℝ) + 1) * (Real.log (D₀ : ℝ) + 1) := by
      calc ∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient m : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 D₀, (1 : ℝ) / (Nat.totient m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hqf_le) (fun _ _ _ => by positivity)
        _ ≤ (2 * Real.log (D₀ : ℝ) + 1) * (Real.log (D₀ : ℝ) + 1) := sum_inv_totient_Icc_le D₀ hD₀
    calc ∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 (D₀ / f), ((1 : ℝ) / (Nat.totient f : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hpm : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          have hge : (Nat.totient f : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (f * m) : ℝ) := by
            exact_mod_cast totient_mul_ge f m
          rw [one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos hphi_f_pos hpm) hge
      _ = ((1 : ℝ) / (Nat.totient f : ℝ)) * ∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 * Real.log (D₀ : ℝ) + 1) * (1 / (f : ℝ))) *
            ((2 * Real.log (D₀ : ℝ) + 1) * (Real.log (D₀ : ℝ) + 1)) :=
          mul_le_mul hinv_f hm_sum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = ((2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1)) * (1 / (f : ℝ)) := by ring
  -- Step 3: split Icc 2 D0 into Icc 2 F0 and Ioc F0 D0.
  have hsplit : ∑ f ∈ Finset.Icc 2 D₀, (1 / (f : ℝ)) * G f =
      (∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * G f) +
      (∑ f ∈ Finset.Ioc F₀ D₀, (1 / (f : ℝ)) * G f) := by
    have hu : Finset.Icc 2 D₀ = Finset.Icc 2 F₀ ∪ Finset.Ioc F₀ D₀ := by
      ext f; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 2 F₀) (Finset.Ioc F₀ D₀) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have := (Finset.mem_Icc.mp hf1).2
      have := (Finset.mem_Ioc.mp hf2).1
      omega
    rw [hu, Finset.sum_union hd]
  -- Small conductors 2 <= f <= F0:
  have hsmall : ∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * G f ≤
      (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by
    have hper_f : ∀ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * G f ≤ (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by
      intro f hf
      have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
      have hfF : f ≤ F₀ := (Finset.mem_Icc.mp hf).2
      have hf0 : f ≠ 0 := by omega
      let : NeZero f := ⟨hf0⟩
      have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hG_le : G f ≤ (f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
        dsimp only [G]
        calc (∑ χ : DirichletCharacter ℂ f,
                if χ.IsPrimitive then
                  (‖∑ r ∈ Ip, χ (r : ZMod f)‖ + 1) * ‖∑ q ∈ Jp, χ (q : ZMod f)‖
                else 0)
            ≤ ∑ _χ : DirichletCharacter ℂ f, ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
              apply Finset.sum_le_sum
              intro χ _
              split_ifs with hp
              · have hI : ‖∑ r ∈ Ip, χ (r : ZMod f)‖ ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
                  calc ‖∑ r ∈ Ip, χ (r : ZMod f)‖
                      ≤ ∑ r ∈ Ip, ‖χ (r : ZMod f)‖ := norm_sum_le _ _
                    _ ≤ ∑ _r ∈ Ip, (1 : ℝ) := Finset.sum_le_sum (fun r _ => χ.norm_le_one _)
                    _ = (Ip.card : ℝ) := by simp
                    _ ≤ ((Finset.Ioc R₁ R₂).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
                    _ = ((R₂ - R₁ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
                have hJ := hsw f χ hf2 hfF hp
                exact mul_le_mul (by linarith) hJ (norm_nonneg _) (by positivity)
              · positivity
          _ = (Nat.totient f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
          _ ≤ (f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le f) (by positivity)
      calc (1 / (f : ℝ)) * G f
          ≤ (1 / (f : ℝ)) * ((f : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw)) :=
            mul_le_mul_of_nonneg_left hG_le (by positivity)
        _ = (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by field_simp [hfpos.ne']
    calc ∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * G f
        ≤ ∑ _f ∈ Finset.Icc 2 F₀, ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := Finset.sum_le_sum hper_f
      _ = (((Finset.Icc 2 F₀).card : ℕ) : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (F₀ : ℝ) * ((((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.Icc 2 F₀).card ≤ F₀ := by simp only [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ = (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw := by ring
  -- Large conductors F0 < f <= D0 via dyadic decomposition + dyadic_large_sieve_bilinear_bound:
  have hlarge : ∑ f ∈ Finset.Ioc F₀ D₀, (1 / (f : ℝ)) * G f ≤
      ((Nat.log 2 D₀ + 1 : ℕ) : ℝ) *
        (4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
          4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ)) := by
    -- Only keep j with 2^j * F0 <= D0 (for larger j, Ioc F0 D0 is empty anyway; filter directly).
    have hcov : Finset.Ioc F₀ D₀ ⊆
        ((Finset.range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀)).biUnion
          (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))) := by
      intro f hf
      have hf1 : F₀ < f := (Finset.mem_Ioc.mp hf).1
      have hf2 : f ≤ D₀ := (Finset.mem_Ioc.mp hf).2
      let j := Nat.log 2 ((f - 1) / F₀)
      have hq_ne : (f - 1) / F₀ ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
      have hj_le : j ≤ Nat.log 2 D₀ := Nat.log_mono_right ((Nat.div_le_self (f - 1) F₀).trans (by omega))
      have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 hq_ne
      have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2jF : 2 ^ j * F₀ < f := by
        have h1 : 2 ^ j * F₀ ≤ ((f - 1) / F₀) * F₀ := Nat.mul_le_mul_right F₀ hlo
        have h2 : ((f - 1) / F₀) * F₀ ≤ f - 1 := Nat.div_mul_le_self (f - 1) F₀
        omega
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        Finset.mem_Ioc.mpr ⟨h2jF, ?_⟩⟩
      have h1 : (f - 1) / F₀ + 1 ≤ 2 ^ (j + 1) := by omega
      have h2 : f - 1 < ((f - 1) / F₀ + 1) * F₀ := by
        have := Nat.div_add_mod (f - 1) F₀
        have := Nat.mod_lt (f - 1) (by omega : 0 < F₀)
        rw [add_mul, one_mul, mul_comm F₀] at *
        omega
      have h3 : ((f - 1) / F₀ + 1) * F₀ ≤ 2 ^ (j + 1) * F₀ := Nat.mul_le_mul_right F₀ h1
      have h4 : 2 ^ (j + 1) * F₀ = 2 * (2 ^ j * F₀) := by ring
      omega
    have hdyad : ∀ j ∈ (Finset.range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀),
        ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)), (1 / (f : ℝ)) * G f ≤
          4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
          4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ) := by
      intro j hj
      set F := 2 ^ j * F₀
      have hF1 : 1 ≤ F := Nat.mul_pos (Nat.one_le_two_pow) (by omega)
      have hFF0 : (F₀ : ℝ) ≤ (F : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left F₀ (Nat.one_le_two_pow)
      have hFD0 : (F : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
      have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF1
      have hF0pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast (by omega : 0 < F₀)
      have hbd := dyadic_large_sieve_bilinear_bound F R₁ R₂ Q₁ Q₂ hF1 hR.le hQ.le
      set A := ((R₂ - R₁ : ℕ) : ℝ)
      set B := ((Q₂ - Q₁ : ℕ) : ℝ)
      have hA0 : 0 ≤ A := Nat.cast_nonneg _
      have hB0 : 0 ≤ B := Nat.cast_nonneg _
      -- Use sqrt(x + y) <= sqrt(x) + sqrt(y):
      have hsqA : Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) ≤ 2 * A + 2 * (F : ℝ) * Real.sqrt A := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        calc (4 * A + 4 * (F : ℝ) ^ 2) * A
            = 4 * A ^ 2 + 4 * (F : ℝ) ^ 2 * (Real.sqrt A) ^ 2 := by rw [Real.sq_sqrt hA0]; ring
          _ ≤ 4 * A ^ 2 + 8 * A * (F : ℝ) * Real.sqrt A + 4 * (F : ℝ) ^ 2 * (Real.sqrt A) ^ 2 := by
              have : 0 ≤ 8 * A * (F : ℝ) * Real.sqrt A := by positivity
              linarith
          _ = (2 * A + 2 * (F : ℝ) * Real.sqrt A) ^ 2 := by ring
      have hsqB : Real.sqrt ((4 * B + 4 * (F : ℝ) ^ 2) * B) ≤ 2 * B + 2 * (F : ℝ) * Real.sqrt B := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        calc (4 * B + 4 * (F : ℝ) ^ 2) * B
            = 4 * B ^ 2 + 4 * (F : ℝ) ^ 2 * (Real.sqrt B) ^ 2 := by rw [Real.sq_sqrt hB0]; ring
          _ ≤ 4 * B ^ 2 + 8 * B * (F : ℝ) * Real.sqrt B + 4 * (F : ℝ) ^ 2 * (Real.sqrt B) ^ 2 := by
              have : 0 ≤ 8 * B * (F : ℝ) * Real.sqrt B := by positivity
              linarith
          _ = (2 * B + 2 * (F : ℝ) * Real.sqrt B) ^ 2 := by ring
      have hprod : (1 / (F : ℝ)) * (Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) + 2 * (F : ℝ)) *
            Real.sqrt ((4 * B + 4 * (F : ℝ) ^ 2) * B) ≤
          (1 / (F : ℝ)) * (2 * A + 2 * (F : ℝ) * Real.sqrt A + 2 * (F : ℝ)) *
            (2 * B + 2 * (F : ℝ) * Real.sqrt B) := by
        have h1 : Real.sqrt ((4 * A + 4 * (F : ℝ) ^ 2) * A) + 2 * (F : ℝ) ≤
            2 * A + 2 * (F : ℝ) * Real.sqrt A + 2 * (F : ℝ) := by linarith
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hsqB (Real.sqrt_nonneg _) (by positivity)
      have hexp : (1 / (F : ℝ)) * (2 * A + 2 * (F : ℝ) * Real.sqrt A + 2 * (F : ℝ)) *
            (2 * B + 2 * (F : ℝ) * Real.sqrt B) =
          4 * A * B / (F : ℝ) + 4 * (F : ℝ) * (Real.sqrt A * Real.sqrt B) +
          4 * A * Real.sqrt B + 4 * B * Real.sqrt A +
          4 * (F : ℝ) * Real.sqrt B + 4 * B := by
        field_simp [hFpos.ne']
        ring
      have hAB_f : 4 * A * B / (F : ℝ) ≤ 4 * A * B / (F₀ : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hF0pos hFF0
      have hsqrtAB : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA0 B).symm
      have h1 : 4 * (F : ℝ) * Real.sqrt (A * B) ≤ 4 * (D₀ : ℝ) * Real.sqrt (A * B) := by gcongr
      have h2 : 4 * (F : ℝ) * Real.sqrt B ≤ 4 * (D₀ : ℝ) * Real.sqrt B := by gcongr
      exact hbd.trans (hprod.trans (by rw [hexp, hsqrtAB]; linarith))
    calc ∑ f ∈ Finset.Ioc F₀ D₀, (1 / (f : ℝ)) * G f
        ≤ ∑ f ∈ ((Finset.range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀)).biUnion
            (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))), (1 / (f : ℝ)) * G f :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun f _ _ => mul_nonneg (by positivity) (hG_nn f))
      _ ≤ ∑ j ∈ (Finset.range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀),
            ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)), (1 / (f : ℝ)) * G f :=
          sum_biUnion_le_sum _ _ (fun f : ℕ => (1 / (f : ℝ)) * G f)
            (fun f : ℕ => mul_nonneg (by positivity) (hG_nn f))
      _ ≤ ∑ _j ∈ (Finset.range (Nat.log 2 D₀ + 1)).filter (fun j => 2 ^ j * F₀ ≤ D₀),
            (4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
              4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
              4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
              4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
              4 * ((Q₂ - Q₁ : ℕ) : ℝ)) := Finset.sum_le_sum hdyad
      _ ≤ ((Nat.log 2 D₀ + 1 : ℕ) : ℝ) * _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hfinal_sum : ∑ f ∈ Finset.Icc 2 D₀,
        (∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)) * G f ≤
      (2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1) *
        ∑ f ∈ Finset.Icc 2 D₀, (1 / (f : ℝ)) * G f := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have h1 := mul_le_mul_of_nonneg_right (hcoeff f hf) (hG_nn f)
    linarith
  have hnonneg_extra : 0 ≤ (2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2) *
      (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
        Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) := by positivity
  calc ∑ d ∈ (Finset.Icc 1 D₀).filter Odd,
          |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d|
      ≤ ∑ f ∈ Finset.Icc 2 D₀,
          (∑ m ∈ Finset.Icc 1 (D₀ / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)) * G f := hstep1
    _ ≤ (2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1) *
          ((∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * G f) +
           (∑ f ∈ Finset.Ioc F₀ D₀, (1 / (f : ℝ)) * G f)) := by
        rw [← hsplit]; exact hfinal_sum
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hlog_nn : (0 : ℝ) ≤ ((Nat.log 2 D₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- Barban-Davenport-Halberstam prime variance bound on dyadic moduli d in [D, 2*D]
for primes q in (Q1, Q2] (with 2*D < Q1), used for Range 2's h = 0 dispersion main term. -/
theorem barban_davenport_halberstam_prime (D F₀ Q₁ Q₂ : ℕ) (Msw : ℝ)
    (hF₀ : 2 ≤ F₀) (hFD : F₀ ≤ 2 * D) (hD : 1 ≤ D) (hQ : Q₁ < Q₂) (hQ_gt : 2 * D < Q₁)
    (_hMsw0 : 0 ≤ Msw)
    (hsw : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw) :
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    (∑ d ∈ Finset.Icc D (2 * D),
      (1 / (d : ℝ)) *
        ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          (((Jp.filter (fun q => q % d = a)).card : ℝ) -
            (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2) ≤
      (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((2 * D : ℕ) : ℝ) + 1) *
        (((F₀ : ℝ) / (D : ℝ)) * Msw ^ 2 +
          ((Nat.log 2 (2 * D) + 1 : ℕ) : ℝ) *
            (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
              8 * ((Q₂ - Q₁ : ℕ) : ℝ))) := by
  set Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
  have h2D : 1 ≤ 2 * D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  -- Step 1: Parseval in Dirichlet characters mod d for each d in [D, 2D].
  have hparseval : ∀ d ∈ Finset.Icc D (2 * D),
      (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        (((Jp.filter (fun q => q % d = a)).card : ℝ) -
          (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2) =
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1.trans' hD
    have hd2D : d ≤ 2 * D := (Finset.mem_Icc.mp hd).2
    have hd0 : d ≠ 0 := by omega
    let : NeZero d := ⟨hd0⟩
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hJ_cop : ∀ q ∈ Jp, IsUnit (q : ZMod d) := by
      intro q hq
      have hpr : q.Prime := (Finset.mem_filter.mp hq).2
      have hgt : d < q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega
      exact (ZMod.isUnit_iff_coprime q d).mpr (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hgt))
    -- Prove phi(d) * LHS = RHS_sum in C, then divide by phi(d).
    symm
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hphi_pos.ne']
    apply Complex.ofReal_injective
    -- First compute sum_{χ all} |S(χ)|^2 = phi(d) * sum_{a cop d} cnt(a)^2.
    have hall : (∑ χ : DirichletCharacter ℂ d, ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 : ℝ) =
        (Nat.totient d : ℝ) * ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          ((Jp.filter (fun q => q % d = a)).card : ℝ) ^ 2 := by
      apply Complex.ofReal_injective
      calc ((∑ χ : DirichletCharacter ℂ d, ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 : ℝ) : ℂ)
          = ∑ χ : DirichletCharacter ℂ d,
              conj (∑ q ∈ Jp, χ (q : ZMod d)) * (∑ q ∈ Jp, χ (q : ZMod d)) := by
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl; intro χ _
            simpa only [Complex.ofReal_pow] using (Complex.conj_mul' _).symm
        _ = ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp, ∑ χ : DirichletCharacter ℂ d,
              χ (q₁ : ZMod d)⁻¹ * χ (q₂ : ZMod d) := by
            have hc : ∀ (χ : DirichletCharacter ℂ d) (q : ℕ), q ∈ Jp → conj (χ (q : ZMod d)) = χ (q : ZMod d)⁻¹ := by
              intro χ q hq
              have hx : IsUnit (q : ZMod d) := hJ_cop q hq
              have h1 : χ (q : ZMod d) * χ (q : ZMod d)⁻¹ = 1 := by
                rw [← map_mul, ZMod.mul_inv_of_unit _ hx, map_one]
              have hnorm1 : ‖χ (q : ZMod d)‖ = 1 := by
                have hle1 := χ.norm_le_one (q : ZMod d)
                have hle2 := χ.norm_le_one (q : ZMod d)⁻¹
                have hprod : ‖χ (q : ZMod d)‖ * ‖χ (q : ZMod d)⁻¹‖ = 1 := by
                  rw [← norm_mul, h1, norm_one]
                nlinarith [norm_nonneg (χ (q : ZMod d)), norm_nonneg (χ (q : ZMod d)⁻¹)]
              have hne : χ (q : ZMod d) ≠ 0 := by
                intro hz; rw [hz, norm_zero] at hnorm1; norm_num at hnorm1
              have hconj : conj (χ (q : ZMod d)) * χ (q : ZMod d) = 1 := by
                rw [Complex.conj_mul', hnorm1]; norm_num
              exact mul_right_cancel₀ hne (hconj.trans (by rw [mul_comm, h1]))
            have hstep : ∀ χ : DirichletCharacter ℂ d,
                conj (∑ q ∈ Jp, χ (q : ZMod d)) * (∑ q ∈ Jp, χ (q : ZMod d)) =
                ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp, χ (q₁ : ZMod d)⁻¹ * χ (q₂ : ZMod d) := by
              intro χ
              rw [map_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro q₁ hq₁
              rw [hc χ q₁ hq₁, Finset.mul_sum]
            simp_rw [hstep]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro q₁ _; exact Finset.sum_comm
        _ = ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp,
              if (q₁ : ZMod d) = (q₂ : ZMod d) then (Nat.totient d : ℂ) else 0 := by
            apply Finset.sum_congr rfl; intro q₁ hq₁
            apply Finset.sum_congr rfl; intro q₂ _
            exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hJ_cop q₁ hq₁) (q₂ : ZMod d)
        _ = (Nat.totient d : ℂ) *
              ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
                ((Jp.filter (fun q => q % d = a)).card : ℂ) ^ 2 := by
            have hfib : ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp,
                  (if (q₁ : ZMod d) = (q₂ : ZMod d) then (Nat.totient d : ℂ) else 0) =
                (Nat.totient d : ℂ) * ∑ q₁ ∈ Jp, ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℂ) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro q₁ _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              apply congrArg ((Nat.totient d : ℂ) * ·)
              apply congrArg ((↑) : ℕ → ℂ)
              apply congrArg Finset.card
              ext q₂
              simp only [Finset.mem_filter, ZMod.natCast_eq_natCast_iff', eq_comm]
            rw [hfib]
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => q % d)
              (t := (Finset.range d).filter (fun a => Nat.Coprime a d))]
            · apply Finset.sum_congr rfl
              intro a _
              have hcongr : ∑ q₁ ∈ Jp.filter (fun q => q % d = a),
                    ((Jp.filter (fun q₂ => q₂ % d = q₁ % d)).card : ℂ) =
                  ∑ _q₁ ∈ Jp.filter (fun q => q % d = a),
                    ((Jp.filter (fun q₂ => q₂ % d = a)).card : ℂ) := by
                apply Finset.sum_congr rfl; intro q₁ hq₁; rw [(Finset.mem_filter.mp hq₁).2]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, sq]
            · intro q hq
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt q (by omega)), ?_⟩
              have hcop : Nat.Coprime q d := (ZMod.isUnit_iff_coprime q d).mp (hJ_cop q hq)
              rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
              have hrec := Nat.gcd_rec d q
              rw [Nat.gcd_comm d q] at hrec
              omega
        _ = _ := by push_cast; rfl
    -- Subtract the principal character χ = 1 whose sum is Jp.card.
    have h1_val : ‖∑ q ∈ Jp, (1 : DirichletCharacter ℂ d) (q : ZMod d)‖ ^ 2 = (Jp.card : ℝ) ^ 2 := by
      have hs : ∑ q ∈ Jp, (1 : DirichletCharacter ℂ d) (q : ZMod d) = (Jp.card : ℂ) := by
        calc ∑ q ∈ Jp, (1 : DirichletCharacter ℂ d) (q : ZMod d)
            = ∑ _q ∈ Jp, (1 : ℂ) := Finset.sum_congr rfl (fun q hq => MulChar.one_apply (hJ_cop q hq))
          _ = (Jp.card : ℂ) := by simp
      rw [hs, Complex.norm_natCast]
    have hsplit : (∑ χ : DirichletCharacter ℂ d, ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 : ℝ) =
        (Jp.card : ℝ) ^ 2 +
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 := by
      have h0 := Finset.add_sum_erase Finset.univ
        (fun χ : DirichletCharacter ℂ d => ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2)
        (Finset.mem_univ (1 : DirichletCharacter ℂ d))
      rw [← h0, h1_val]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext χ; simp
    have hcard_a : ((Finset.range d).filter (fun a => Nat.Coprime a d)).card = Nat.totient d := by
      rw [Nat.totient_eq_card_coprime]
      apply congrArg Finset.card
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
    have hsum_cnt : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        ((Jp.filter (fun q => q % d = a)).card : ℝ) = (Jp.card : ℝ) := by
      have hnat : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          (Jp.filter (fun q => q % d = a)).card = Jp.card := by
        rw [← Finset.card_biUnion]
        · apply congrArg Finset.card
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨_, _, hq, _⟩; exact hq
          · intro hq
            have hcop : Nat.Coprime q d := (ZMod.isUnit_iff_coprime q d).mp (hJ_cop q hq)
            have hcop_mod : Nat.Coprime (q % d) d := by
              rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
              have hrec := Nat.gcd_rec d q
              rw [Nat.gcd_comm d q] at hrec
              omega
            exact ⟨q % d, ⟨Nat.mod_lt q (by omega), hcop_mod⟩, hq, rfl⟩
        · intro a₁ _ a₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro q h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact_mod_cast hnat
    have hexpand : (Nat.totient d : ℝ) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 =
        (Nat.totient d : ℝ) *
          (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            ((Jp.filter (fun q => q % d = a)).card : ℝ) ^ 2) - (Jp.card : ℝ) ^ 2 := by
      have hsq : ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 =
          (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            ((Jp.filter (fun q => q % d = a)).card : ℝ) ^ 2) -
          2 * ((Jp.card : ℝ) / (Nat.totient d : ℝ)) *
            (∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
              ((Jp.filter (fun q => q % d = a)).card : ℝ)) +
          ((Finset.range d).filter (fun a => Nat.Coprime a d)).card *
            ((Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 1
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hsq, hsum_cnt, hcard_a]
      field_simp [hphi_pos.ne']
      ring
    have hreal : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 =
        (Nat.totient d : ℝ) *
          ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
      linarith
    convert congrArg ((↑) : ℝ → ℂ) hreal
  -- Step 2: replace inner sum via hparseval, bound 1/d <= 1/D, pass to primitive f | d, 2 <= f <= 2D.
  let H (f : ℕ) : ℝ :=
    ∑ χ : DirichletCharacter ℂ f,
      if χ.IsPrimitive then ‖∑ q ∈ Jp, χ (q : ZMod f)‖ ^ 2 else 0
  have hH_nn : ∀ f, 0 ≤ H f := fun f =>
    Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  have hper_d : ∀ d ∈ Finset.Icc D (2 * D),
      (1 / (d : ℝ)) *
        ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
          (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 ≤
      (1 / (D : ℝ)) * (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f := by
    intro d hd
    rw [hparseval d hd]
    have hdD : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hd2D : d ≤ 2 * D := (Finset.mem_Icc.mp hd).2
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    let : NeZero d := ⟨hd0⟩
    have hgroup : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 ≤
        ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f := by
      have hmaps : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          χ.conductor ∈ d.divisors.filter (fun f => 2 ≤ f) := by
        intro χ hχ
        have hne1 : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
        have hdvd : χ.conductor ∣ d := χ.conductor_dvd_level
        have hpos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hne1c : χ.conductor ≠ 1 := by
          intro hc1; apply hne1
          have heq := χ.changeLevel_primitiveCharacter
          have hp1 : χ.primitiveCharacter = 1 := by
            have : Subsingleton (DirichletCharacter ℂ χ.conductor) := by rw [hc1]; infer_instance
            exact Subsingleton.elim _ _
          rw [← heq, hp1, map_one]
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hd0⟩, by omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum
      intro f hf
      have hfdvd : f ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
      have hf0 : f ≠ 0 := by have := (Finset.mem_filter.mp hf).2; omega
      let : NeZero f := ⟨hf0⟩
      let fib := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1)).filter
        (fun χ => χ.conductor = f)
      let primF := Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive)
      have hH_eq : H f = ∑ ψ ∈ primF, ‖∑ q ∈ Jp, ψ (q : ZMod f)‖ ^ 2 := by
        dsimp only [H, primF]; rw [Finset.sum_filter]
      rw [hH_eq]
      have hsub : fib ⊆ primF.image (DirichletCharacter.changeLevel hfdvd) := by
        intro χ hχ
        have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
        let ψ : DirichletCharacter ℂ f := hcf ▸ χ.primitiveCharacter
        have hψp : ψ.IsPrimitive := by subst hcf; exact χ.primitiveCharacter_isPrimitive
        have hψeq : DirichletCharacter.changeLevel hfdvd ψ = χ := by subst hcf; exact χ.changeLevel_primitiveCharacter
        exact Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψp⟩, hψeq⟩
      calc ∑ χ ∈ fib, ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2
          ≤ ∑ χ ∈ primF.image (DirichletCharacter.changeLevel hfdvd), ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ = ∑ ψ ∈ primF, ‖∑ q ∈ Jp, (DirichletCharacter.changeLevel hfdvd ψ) (q : ZMod d)‖ ^ 2 := by
            rw [Finset.sum_image]
            intro ψ₁ _ ψ₂ _ heq; exact DirichletCharacter.changeLevel_injective hfdvd heq
        _ = ∑ ψ ∈ primF, ‖∑ q ∈ Jp, ψ (q : ZMod f)‖ ^ 2 := by
            apply Finset.sum_congr rfl; intro ψ _
            congr 2
            apply Finset.sum_congr rfl; intro q hq
            have hpr : q.Prime := (Finset.mem_filter.mp hq).2
            have hgt : d < q := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1; omega
            have hcop : Nat.Coprime q d :=
              hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hgt)
            simpa only [Int.cast_natCast] using
              DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hfdvd
                (Nat.isCoprime_iff_coprime.mpr hcop)
    have hinv_le : 1 / (d : ℝ) ≤ 1 / (D : ℝ) := one_div_le_one_div_of_le hDpos hdD
    have hnn1 : 0 ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
          ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2 := by positivity
    have hstepA := mul_le_mul_of_nonneg_right hinv_le hnn1
    have hstepB : (1 / (D : ℝ)) * ((1 / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
            ‖∑ q ∈ Jp, χ (q : ZMod d)‖ ^ 2) ≤
        (1 / (D : ℝ)) * (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgroup (by positivity)) (by positivity)
    convert hstepA.trans hstepB
  -- Step 3: swap d in Icc 1 (2D) and f in Icc 2 (2D), bound sum_m 1/phi(f*m), split at F0.
  have hswap : ∑ d ∈ Finset.Icc D (2 * D),
        (1 / (D : ℝ)) * (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f ≤
      (1 / (D : ℝ)) * (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((2 * D : ℕ) : ℝ) + 1) *
        ∑ f ∈ Finset.Icc 2 (2 * D), (1 / (f : ℝ)) * H f := by
    have h1 : ∑ d ∈ Finset.Icc D (2 * D),
          (1 / (D : ℝ)) * (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f ≤
        (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * D),
          (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f := by
      rw [Finset.mul_sum]
      have hsub : Finset.Icc D (2 * D) ⊆ Finset.Icc 1 (2 * D) := Finset.Icc_subset_Icc_left hD
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ?_)).trans_eq ?_
      · exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Finset.sum_nonneg (fun f _ => hH_nn f))
      · apply Finset.sum_congr rfl; intro d _; ring
    have h2 : ∑ d ∈ Finset.Icc 1 (2 * D),
          (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f ≤
        (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((2 * D : ℕ) : ℝ) + 1) *
          ∑ f ∈ Finset.Icc 2 (2 * D), (1 / (f : ℝ)) * H f := by
      have hswp : ∑ d ∈ Finset.Icc 1 (2 * D),
            (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f ≤
          ∑ f ∈ Finset.Icc 2 (2 * D),
            (∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)) * H f := by
        calc ∑ d ∈ Finset.Icc 1 (2 * D),
                (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f
            ≤ ∑ d ∈ Finset.Icc 1 (2 * D),
                ∑ f ∈ Finset.Icc 2 (2 * D),
                  if f ∣ d then (1 / (Nat.totient d : ℝ)) * H f else 0 := by
              apply Finset.sum_le_sum; intro d hd
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd2 : d ≤ 2 * D := (Finset.mem_Icc.mp hd).2
              rw [Finset.mul_sum, ← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro f hf
                have hdvd : f ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hf).2,
                  (Nat.le_of_dvd (by omega) hdvd).trans hd2⟩, hdvd⟩
              · intro f _ _; exact mul_nonneg (by positivity) (hH_nn f)
          _ = ∑ f ∈ Finset.Icc 2 (2 * D),
                ∑ d ∈ Finset.Icc 1 (2 * D),
                  if f ∣ d then (1 / (Nat.totient d : ℝ)) * H f else 0 := Finset.sum_comm
          _ = ∑ f ∈ Finset.Icc 2 (2 * D),
                (∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)) * H f := by
              apply Finset.sum_congr rfl; intro f hf
              have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
              rw [← Finset.sum_filter, ← Finset.sum_mul]
              congr 1
              refine Finset.sum_bij (fun d _ => d / f) ?_ ?_ ?_ ?_
              · intro d hd
                have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
                have hd2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
                have hfd := (Finset.mem_filter.mp hd).2
                exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hfd) (by omega),
                  Nat.div_le_div_right hd2⟩
              · intro d₁ hd₁ d₂ hd₂ heq
                rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
                    ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, heq]
              · intro m hm
                refine ⟨f * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨by have := (Finset.mem_Icc.mp hm).1; nlinarith,
                   (Nat.mul_le_mul_left f (Finset.mem_Icc.mp hm).2).trans (Nat.mul_div_le (2 * D) f)⟩,
                  dvd_mul_right f m⟩, Nat.mul_div_cancel_left m (by omega)⟩
              · intro d hd; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2]
      refine hswp.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro f hf
      have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
      have hf2D : f ≤ 2 * D := (Finset.mem_Icc.mp hf).2
      have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hphi_f_pos : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log ((2 * D : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h2D)
      have hinv_f : (1 : ℝ) / (Nat.totient f : ℝ) ≤ (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) * (1 / (f : ℝ)) := by
        have h1 := div_totient_le_two_log_add_one f (by omega)
        have h2 : Real.log (f : ℝ) ≤ Real.log ((2 * D : ℕ) : ℝ) :=
          Real.log_le_log hfpos (by exact_mod_cast hf2D)
        calc (1 : ℝ) / (Nat.totient f : ℝ) = ((f : ℝ) / (Nat.totient f : ℝ)) * (1 / (f : ℝ)) := by field_simp [hfpos.ne']
          _ ≤ (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) * (1 / (f : ℝ)) := by gcongr; linarith
      have hm_sum : ∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient m : ℝ) ≤
          (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) * (Real.log ((2 * D : ℕ) : ℝ) + 1) := by
        calc ∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient m : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 (2 * D), (1 : ℝ) / (Nat.totient m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self _ _))
                (fun _ _ _ => by positivity)
          _ ≤ _ := sum_inv_totient_Icc_le (2 * D) h2D
      have hcm : ∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ) ≤
          (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((2 * D : ℕ) : ℝ) + 1) * (1 / (f : ℝ)) := by
        calc ∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient (f * m) : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 ((2 * D) / f), ((1 : ℝ) / (Nat.totient f : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
              apply Finset.sum_le_sum; intro m hm
              have hpm : (0 : ℝ) < (Nat.totient m : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
              have hge : (Nat.totient f : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (f * m) : ℝ) := by
                exact_mod_cast totient_mul_ge f m
              rw [one_div_mul_one_div]
              exact one_div_le_one_div_of_le (mul_pos hphi_f_pos hpm) hge
          _ = ((1 : ℝ) / (Nat.totient f : ℝ)) * ∑ m ∈ Finset.Icc 1 ((2 * D) / f), (1 : ℝ) / (Nat.totient m : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ ((2 * Real.log ((2 * D : ℕ) : ℝ) + 1) * (1 / (f : ℝ))) *
                ((2 * Real.log ((2 * D : ℕ) : ℝ) + 1) * (Real.log ((2 * D : ℕ) : ℝ) + 1)) :=
              mul_le_mul hinv_f hm_sum (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_right hcm (hH_nn f)
      linarith
    calc _ ≤ (1 / (D : ℝ)) * _ := h1
      _ ≤ (1 / (D : ℝ)) * ((2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 *
            (Real.log ((2 * D : ℕ) : ℝ) + 1) * ∑ f ∈ Finset.Icc 2 (2 * D), (1 / (f : ℝ)) * H f) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  -- Step 4: split f in Icc 2 (2D) into Icc 2 F0 and Ioc F0 (2D).
  have hsplit : ∑ f ∈ Finset.Icc 2 (2 * D), (1 / (f : ℝ)) * H f =
      (∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * H f) +
      (∑ f ∈ Finset.Ioc F₀ (2 * D), (1 / (f : ℝ)) * H f) := by
    have hu : Finset.Icc 2 (2 * D) = Finset.Icc 2 F₀ ∪ Finset.Ioc F₀ (2 * D) := by
      ext f; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 2 F₀) (Finset.Ioc F₀ (2 * D)) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hu, Finset.sum_union hd]
  have hsmall : ∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * H f ≤ (F₀ : ℝ) * Msw ^ 2 := by
    have hper_f : ∀ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * H f ≤ Msw ^ 2 := by
      intro f hf
      have hf2 : 2 ≤ f := (Finset.mem_Icc.mp hf).1
      have hfF : f ≤ F₀ := (Finset.mem_Icc.mp hf).2
      have hf0 : f ≠ 0 := by omega
      let : NeZero f := ⟨hf0⟩
      have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hHle : H f ≤ (f : ℝ) * Msw ^ 2 := by
        dsimp only [H]
        calc (∑ χ : DirichletCharacter ℂ f, if χ.IsPrimitive then ‖∑ q ∈ Jp, χ (q : ZMod f)‖ ^ 2 else 0)
            ≤ ∑ _χ : DirichletCharacter ℂ f, Msw ^ 2 := by
              apply Finset.sum_le_sum; intro χ _; split_ifs with hp
              · exact pow_le_pow_left₀ (norm_nonneg _) (hsw f χ hf2 hfF hp) 2
              · positivity
          _ = (Nat.totient f : ℝ) * Msw ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
          _ ≤ (f : ℝ) * Msw ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le f) (sq_nonneg _)
      calc (1 / (f : ℝ)) * H f ≤ (1 / (f : ℝ)) * ((f : ℝ) * Msw ^ 2) := mul_le_mul_of_nonneg_left hHle (by positivity)
        _ = Msw ^ 2 := by field_simp [hfpos.ne']
    calc ∑ f ∈ Finset.Icc 2 F₀, (1 / (f : ℝ)) * H f
        ≤ ∑ _f ∈ Finset.Icc 2 F₀, Msw ^ 2 := Finset.sum_le_sum hper_f
      _ ≤ (F₀ : ℝ) * Msw ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have : (Finset.Icc 2 F₀).card ≤ F₀ := by simp only [Nat.card_Icc]; omega
          exact_mod_cast this
  have hlarge : ∑ f ∈ Finset.Ioc F₀ (2 * D), (1 / (f : ℝ)) * H f ≤
      ((Nat.log 2 (2 * D) + 1 : ℕ) : ℝ) *
        (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (F₀ : ℝ) + 8 * (D : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by
    have hcov : Finset.Ioc F₀ (2 * D) ⊆
        ((Finset.range (Nat.log 2 (2 * D) + 1)).filter (fun j => 2 ^ j * F₀ ≤ 2 * D)).biUnion
          (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))) := by
      intro f hf
      have hf1 : F₀ < f := (Finset.mem_Ioc.mp hf).1
      have hf2 : f ≤ 2 * D := (Finset.mem_Ioc.mp hf).2
      let j := Nat.log 2 ((f - 1) / F₀)
      have hq_ne : (f - 1) / F₀ ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
      have hj_le : j ≤ Nat.log 2 (2 * D) := Nat.log_mono_right ((Nat.div_le_self (f - 1) F₀).trans (by omega))
      have hlo : 2 ^ j ≤ (f - 1) / F₀ := Nat.pow_log_le_self 2 hq_ne
      have hhi : (f - 1) / F₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h2jF : 2 ^ j * F₀ < f := by
        have h1 : 2 ^ j * F₀ ≤ ((f - 1) / F₀) * F₀ := Nat.mul_le_mul_right F₀ hlo
        have h2 : ((f - 1) / F₀) * F₀ ≤ f - 1 := Nat.div_mul_le_self (f - 1) F₀
        omega
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
        Finset.mem_Ioc.mpr ⟨h2jF, ?_⟩⟩
      have h1 : (f - 1) / F₀ + 1 ≤ 2 ^ (j + 1) := by omega
      have h2 : f - 1 < ((f - 1) / F₀ + 1) * F₀ := by
        have := Nat.div_add_mod (f - 1) F₀
        have := Nat.mod_lt (f - 1) (by omega : 0 < F₀)
        rw [add_mul, one_mul, mul_comm F₀] at *; omega
      have h3 : ((f - 1) / F₀ + 1) * F₀ ≤ 2 ^ (j + 1) * F₀ := Nat.mul_le_mul_right F₀ h1
      have h4 : 2 ^ (j + 1) * F₀ = 2 * (2 ^ j * F₀) := by ring
      omega
    let cJ (k : ℕ) : ℂ := if k.Prime then 1 else 0
    have hSJ : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
        ∑ q ∈ Jp, χ (q : ZMod f) = ∑ k ∈ Finset.Ioc Q₁ Q₂, cJ k * χ (k : ZMod f) := by
      intro f χ; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro k _; dsimp [cJ]; split_ifs <;> simp
    have hL2J : ∑ k ∈ Finset.Ioc Q₁ Q₂, ‖cJ k‖ ^ 2 ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.Ioc Q₁ Q₂, ‖cJ k‖ ^ 2
          ≤ ∑ _k ∈ Finset.Ioc Q₁ Q₂, (1 : ℝ) := Finset.sum_le_sum (fun k _ => by dsimp [cJ]; split_ifs <;> simp)
        _ = ((Q₂ - Q₁ : ℕ) : ℝ) := by simp [Nat.card_Ioc]
    have hdyad : ∀ j ∈ (Finset.range (Nat.log 2 (2 * D) + 1)).filter (fun j => 2 ^ j * F₀ ≤ 2 * D),
        ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)), (1 / (f : ℝ)) * H f ≤
          4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (F₀ : ℝ) + 8 * (D : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
      intro j hj
      set F := 2 ^ j * F₀
      have hF1 : 1 ≤ F := Nat.mul_pos Nat.one_le_two_pow (by omega)
      have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF1
      have hF0pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast (by omega : 0 < F₀)
      have hFF0 : (F₀ : ℝ) ≤ (F : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left F₀ Nat.one_le_two_pow
      have hF2D : (F : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
      have hls := mult_large_sieve_Ioc (2 * F) Q₁ Q₂ hQ.le cJ
      have hHsum : ∑ f ∈ Finset.Icc 1 (2 * F), H f ≤
          (4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
        dsimp only [H]
        simp_rw [hSJ]
        have hpi := Real.pi_le_four
        have h1 : Real.pi * ((Q₂ - Q₁ : ℕ) : ℝ) + ((2 * F : ℕ) : ℝ) ^ 2 ≤
            4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Q₂ - Q₁)]
        exact hls.trans (mul_le_mul h1 hL2J (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
      calc ∑ f ∈ Finset.Ioc F (2 * F), (1 / (f : ℝ)) * H f
          ≤ ∑ f ∈ Finset.Ioc F (2 * F), (1 / (F : ℝ)) * H f := by
            apply Finset.sum_le_sum; intro f hf
            exact mul_le_mul_of_nonneg_right
              (one_div_le_one_div_of_le hFpos (by exact_mod_cast (Finset.mem_Ioc.mp hf).1.le)) (hH_nn f)
        _ = (1 / (F : ℝ)) * ∑ f ∈ Finset.Ioc F (2 * F), H f := by rw [← Finset.mul_sum]
        _ ≤ (1 / (F : ℝ)) * ∑ f ∈ Finset.Icc 1 (2 * F), H f := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => Finset.mem_Icc.mpr
              ⟨by have := (Finset.mem_Ioc.mp hf).1; omega, (Finset.mem_Ioc.mp hf).2⟩) (fun f _ _ => hH_nn f)
        _ ≤ (1 / (F : ℝ)) * ((4 * ((Q₂ - Q₁ : ℕ) : ℝ) + 4 * (F : ℝ) ^ 2) * ((Q₂ - Q₁ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hHsum (by positivity)
        _ = 4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (F : ℝ) + 4 * (F : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
            field_simp [hFpos.ne']
        _ ≤ 4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (F₀ : ℝ) + 8 * (D : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
            have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2) hF0pos hFF0
            have h2 : 4 * (F : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 8 * (D : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (Q₂ - Q₁)]
            linarith
    calc ∑ f ∈ Finset.Ioc F₀ (2 * D), (1 / (f : ℝ)) * H f
        ≤ ∑ f ∈ ((Finset.range (Nat.log 2 (2 * D) + 1)).filter (fun j => 2 ^ j * F₀ ≤ 2 * D)).biUnion
            (fun j => Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀))), (1 / (f : ℝ)) * H f :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun f _ _ => mul_nonneg (by positivity) (hH_nn f))
      _ ≤ ∑ j ∈ (Finset.range (Nat.log 2 (2 * D) + 1)).filter (fun j => 2 ^ j * F₀ ≤ 2 * D),
            ∑ f ∈ Finset.Ioc (2 ^ j * F₀) (2 * (2 ^ j * F₀)), (1 / (f : ℝ)) * H f :=
          sum_biUnion_le_sum _ _ (fun f : ℕ => (1 / (f : ℝ)) * H f)
            (fun f : ℕ => mul_nonneg (by positivity) (hH_nn f))
      _ ≤ _ := by
          refine (Finset.sum_le_sum hdyad).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hcomb : ∑ f ∈ Finset.Icc 2 (2 * D), (1 / (f : ℝ)) * H f ≤
      (F₀ : ℝ) * Msw ^ 2 +
        ((Nat.log 2 (2 * D) + 1 : ℕ) : ℝ) *
          (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (F₀ : ℝ) + 8 * (D : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := by
    rw [hsplit]; exact add_le_add hsmall hlarge
  have hlog2D_nn : 0 ≤ Real.log ((2 * D : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h2D)
  calc ∑ d ∈ Finset.Icc D (2 * D),
          (1 / (d : ℝ)) *
            ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
              (((Jp.filter (fun q => q % d = a)).card : ℝ) - (Jp.card : ℝ) / (Nat.totient d : ℝ)) ^ 2
      ≤ ∑ d ∈ Finset.Icc D (2 * D),
          (1 / (D : ℝ)) * (1 / (Nat.totient d : ℝ)) * ∑ f ∈ d.divisors.filter (fun f => 2 ≤ f), H f :=
        Finset.sum_le_sum hper_d
    _ ≤ (1 / (D : ℝ)) * (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((2 * D : ℕ) : ℝ) + 1) * ∑ f ∈ Finset.Icc 2 (2 * D), (1 / (f : ℝ)) * H f := hswap
    _ ≤ (1 / (D : ℝ)) * (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 *
          (Real.log ((2 * D : ℕ) : ℝ) + 1) *
          ((F₀ : ℝ) * Msw ^ 2 +
            ((Nat.log 2 (2 * D) + 1 : ℕ) : ℝ) *
              (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / (F₀ : ℝ) + 8 * (D : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (2 * Real.log ((2 * D : ℕ) : ℝ) + 1) ^ 2 * (Real.log ((2 * D : ℕ) : ℝ) + 1) *
          (((F₀ : ℝ) / (D : ℝ)) * Msw ^ 2 +
            ((Nat.log 2 (2 * D) + 1 : ℕ) : ℝ) *
              (4 * ((Q₂ - Q₁ : ℕ) : ℝ) ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
                8 * ((Q₂ - Q₁ : ℕ) : ℝ))) := by
        field_simp [hDpos.ne']

end SwitchSqrt

import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHybridFourier
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieve

/-!
Module 1 of Type II and Harman Error Bounds for Maynard (2019) Base-10 Restricted Digits.

Contents:
1. Exact mod-10 Fourier split of `decimalHarmanWeight a₀ k m` (`k ≥ 1`, `m < 10^k`),
   isolating the 10-th root frequencies `a = j * 10^(k-1)` (`0 ≤ j < 10`) into the
   mean-zero mod-10 local weight `u10 a₀ m` and the remaining frequencies `nonTenFreqs k`.
2. Well-spaced `L²` bound on `F10 a₀ r` (`sum_F10_sq_well_spaced_sharp`,
   `sum_F10_sq_well_spaced_any_sep`) via discrete Fourier interpolation and `sum_F10_sq_grid`.
3. Maynard Lemma 10.6 general hybrid arc `L¹` bound (`hybrid_well_spaced_le`,
   `hybrid_single_q_le`).
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section Mod10FourierSplit

/-- Orthogonality of `e (((a : ℤ) * m : ℤ) / N)` over `a ∈ Finset.range N`. -/
private lemma sum_e_int_div_range' {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ a ∈ Finset.range N, e (((a : ℤ) * m : ℤ) / (N : ℝ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm : ∀ a : ℕ, e (((a : ℤ) * m : ℤ) / (N : ℝ)) = (e ((m : ℝ) / (N : ℝ))) ^ a := by
    intro a
    unfold e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  by_cases hdvd : (N : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨t, rfl⟩
    have h1 : ∀ x : ℕ, (e (((N : ℝ) * (t : ℝ)) / (N : ℝ))) ^ x = 1 := by
      intro x
      have hdiv : ((N : ℝ) * (t : ℝ)) / (N : ℝ) = ((t : ℤ) : ℝ) := by
        field_simp [hNpos.ne']
      rw [hdiv, e_int, one_pow]
    push_cast
    simp [h1]
  · simp only [hdvd, ↓reduceIte]
    have hne1 : e ((m : ℝ) / (N : ℝ)) ≠ 1 := by
      intro heq
      unfold e at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨t, ht⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdivC : (((m : ℝ) / (N : ℝ) : ℝ) : ℂ) = (t : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I : ℂ) * (((m : ℝ) / (N : ℝ) : ℝ) : ℂ)
            = 2 * Real.pi * Complex.I * ↑((m : ℝ) / (N : ℝ)) := by ring
          _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
          _ = (2 * Real.pi * Complex.I : ℂ) * (t : ℂ) := by ring
      have hdivR : (m : ℝ) / (N : ℝ) = (t : ℝ) := by exact_mod_cast hdivC
      have hmulR : (m : ℝ) = (N : ℝ) * (t : ℝ) := by
        rw [div_eq_iff hNpos.ne'] at hdivR
        linarith
      have hmulZ : m = (N : ℤ) * t := by exact_mod_cast hmulR
      exact hdvd ⟨t, hmulZ⟩
    rw [geom_sum_eq hne1]
    have hpow : (e ((m : ℝ) / (N : ℝ))) ^ N = 1 := by
      rw [← e_mul_nat]
      have harg : (N : ℝ) * ((m : ℝ) / (N : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hNpos.ne'
      rw [harg]
      exact e_int m
    simp [hpow]

/-- Full Fourier inversion for `1_{m ∈ digitSet10 a₀ k}` on `Finset.range (10 ^ k)`. -/
private lemma digitSet10_full_fourier {a₀ : ℕ} (_ha₀ : a₀ < 10) (k m : ℕ) (hm : m < 10 ^ k) :
    (if m ∈ digitSet10 a₀ k then (1 : ℂ) else 0) =
      (1 / ((10 ^ k : ℕ) : ℂ)) *
        ∑ a ∈ Finset.range (10 ^ k),
          digitSum10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
            e (-(((a * m : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
  set N : ℕ := 10 ^ k
  have hNpos : 0 < N := pow_pos (by norm_num) k
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hfull :
      ∑ a ∈ Finset.range N,
        digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))) =
      (N : ℂ) * (if m ∈ digitSet10 a₀ k then (1 : ℂ) else 0) := by
    simp_rw [digitSum10, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ digitSet10 a₀ k,
        ∑ a ∈ Finset.range N,
          e ((r : ℝ) * ((a : ℝ) / (N : ℝ))) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))) =
        if r = m then (N : ℂ) else 0 := by
      intro r hr
      have hr_lt : r < N := (mem_digitSet10_iff.mp hr).1
      have hcomb : ∀ a : ℕ,
          e ((r : ℝ) * ((a : ℝ) / (N : ℝ))) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))) =
          e (((a : ℤ) * ((r : ℤ) - (m : ℤ)) : ℤ) / (N : ℝ)) := by
        intro a
        rw [← e_add]
        congr 1
        push_cast
        ring
      simp_rw [hcomb]
      rw [sum_e_int_div_range' hNpos ((r : ℤ) - (m : ℤ))]
      by_cases heq : r = m
      · subst heq; simp
      · have hndvd : ¬ ((N : ℤ) ∣ (r : ℤ) - (m : ℤ)) := by
          rintro ⟨t, ht⟩
          have habs : |(r : ℤ) - (m : ℤ)| < (N : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          have ht0 : t = 0 := by
            by_contra hnz
            have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs hnz
            have h2 : (N : ℤ) ≤ |(N : ℤ) * t| := by
              rw [abs_mul, abs_of_pos (by exact_mod_cast hNpos)]
              nlinarith
            rw [← ht] at h2
            omega
          rw [ht0, mul_zero] at ht
          omega
        simp [heq, hndvd]
    rw [Finset.sum_congr rfl hinner]
    by_cases hmem : m ∈ digitSet10 a₀ k
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hne : r ≠ m := fun heq => hmem (heq ▸ hr)
      simp [hne]
  dsimp [N] at hfull ⊢
  rw [hfull]
  field_simp [hNC]

/-- Mean-zero mod-10 comparison weight `1_{m % 10 ≠ a₀} - #(coprimeAllowedDigits10 a₀) / 4`. -/
noncomputable def u10 (a₀ m : ℕ) : ℝ :=
  (if m % 10 ≠ a₀ then (1 : ℝ) else 0) - ((coprimeAllowedDigits10 a₀).card : ℝ) / 4

lemma u10_mod10 (a₀ m : ℕ) : u10 a₀ (m % 10) = u10 a₀ m := by
  unfold u10
  rw [Nat.mod_mod]

lemma u10_add_ten (a₀ m : ℕ) : u10 a₀ (m + 10) = u10 a₀ m := by
  unfold u10
  rw [Nat.add_mod_right]

lemma abs_u10_le_one {a₀ : ℕ} (ha₀ : a₀ < 10) (m : ℕ) : |u10 a₀ m| ≤ 1 := by
  rcases card_coprimeAllowedDigits10_bounds ha₀ with ⟨hlo, hhi⟩
  have hloR : (3 : ℝ) ≤ ((coprimeAllowedDigits10 a₀).card : ℝ) := by exact_mod_cast hlo
  have hhiR : ((coprimeAllowedDigits10 a₀).card : ℝ) ≤ 4 := by exact_mod_cast hhi
  unfold u10
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- When `¬ Nat.Coprime a₀ 10`, `u10 a₀ m = 0` identically on all `m` coprime to `10`. -/
lemma u10_eq_zero_of_not_coprime {a₀ m : ℕ} (ha₀ : a₀ < 10)
    (hnot : ¬ Nat.Coprime a₀ 10) (hm : Nat.Coprime m 10) : u10 a₀ m = 0 := by
  have hne : m % 10 ≠ a₀ := by
    intro heq
    have hm10 : Nat.Coprime (m % 10) 10 := by
      unfold Nat.Coprime at hm ⊢
      rw [← Nat.gcd_rec 10 m, Nat.gcd_comm]
      exact hm
    rw [heq] at hm10
    exact hnot hm10
  have hcard : (coprimeAllowedDigits10 a₀).card = 4 := by
    interval_cases a₀
    · decide
    · exfalso; exact hnot (by decide)
    · decide
    · exfalso; exact hnot (by decide)
    · decide
    · decide
    · decide
    · exfalso; exact hnot (by decide)
    · decide
    · exfalso; exact hnot (by decide)
  unfold u10
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, hcard]
  norm_num

/-- For every `a₀ < 10`, `u10 a₀` sums to `0` across the four reduced residues `{1, 3, 7, 9}` mod 10. -/
lemma sum_u10_coprime10 {a₀ : ℕ} (ha₀ : a₀ < 10) :
    u10 a₀ 1 + u10 a₀ 3 + u10 a₀ 7 + u10 a₀ 9 = 0 := by
  interval_cases a₀
  · have hc : (coprimeAllowedDigits10 0).card = 4 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 1).card = 3 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 2).card = 4 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 3).card = 3 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 4).card = 4 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 5).card = 4 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 6).card = 4 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 7).card = 3 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 8).card = 4 := by decide
    norm_num [u10, hc]
  · have hc : (coprimeAllowedDigits10 9).card = 3 := by decide
    norm_num [u10, hc]

/-- Non-zero digital frequencies mod `10^k` that are not multiples of `10^(k-1)`. -/
def nonTenFreqs (k : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (10 ^ k)).filter (fun a => ¬ (10 ^ (k - 1) ∣ a))

lemma nonTenFreqs_subset_Ico (k : ℕ) : nonTenFreqs k ⊆ Finset.Ico 1 (10 ^ k) :=
  Finset.filter_subset _ _

lemma nonTenFreqs_subset_range (k : ℕ) : nonTenFreqs k ⊆ Finset.range (10 ^ k) := by
  intro a ha
  exact Finset.mem_range.mpr (Finset.mem_Ico.mp (nonTenFreqs_subset_Ico k ha)).2

/-- Evaluation of `digitSum10 a₀ k (j / 10)` for `k ≥ 1` and `j : ℕ`. -/
lemma digitSum10_div_ten {a₀ k : ℕ} (ha₀ : a₀ < 10) (hk : 1 ≤ k) (j : ℕ) :
    digitSum10 a₀ k ((j : ℝ) / 10) = (9 : ℂ) ^ (k - 1) * digitFactor10 a₀ ((j : ℝ) / 10) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one, digitSum10_succ]
  have h10 : (10 : ℝ) * ((j : ℝ) / 10) = (j : ℝ) := by ring
  rw [h10]
  have hper : digitSum10 a₀ k' (j : ℝ) = (9 : ℂ) ^ k' := by
    unfold digitSum10
    have hterm : ∀ n ∈ digitSet10 a₀ k', e ((n : ℝ) * (j : ℝ)) = 1 := by
      intro n _
      have hint : (n : ℝ) * (j : ℝ) = (((n * j : ℕ) : ℤ) : ℝ) := by push_cast; ring
      rw [hint, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_digitSet10 ha₀ k', nsmul_eq_mul]
    push_cast; ring
  rw [hper]

/-- Orthogonality identity for the 10 multiples of `10^(k-1)` in `Finset.range (10^k)`. -/
lemma sum_ten_multiples_digitSum10 {a₀ k m : ℕ} (ha₀ : a₀ < 10) (hk : 1 ≤ k) :
    (1 / ((10 ^ k : ℕ) : ℂ)) *
      ∑ j ∈ Finset.range 10,
        digitSum10 a₀ k (((j * 10 ^ (k - 1) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
          e (-((((j * 10 ^ (k - 1)) * m : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) =
      (((9 : ℝ) / 10) ^ (k - 1) * (if m % 10 ≠ a₀ then (1 : ℝ) else 0) : ℝ) := by
  have hpow : 10 ^ k = 10 ^ (k - 1) * 10 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  have hMpos : (0 : ℝ) < ((10 ^ (k - 1) : ℕ) : ℝ) := by positivity
  have harg1 : ∀ j : ℕ, (((j * 10 ^ (k - 1) : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)) = (j : ℝ) / 10 := by
    intro j
    rw [hpow]; push_cast; field_simp [hMpos.ne']
  have harg2 : ∀ j : ℕ,
      -((((j * 10 ^ (k - 1)) * m : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)) = -(((j * m : ℕ) : ℝ) / 10) := by
    intro j
    rw [hpow]; push_cast; field_simp [hMpos.ne']
  simp_rw [harg1, harg2, digitSum10_div_ten ha₀ hk]
  unfold digitFactor10
  have hexp :
      ∑ j ∈ Finset.range 10,
          ((9 : ℂ) ^ (k - 1) * ∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * ((j : ℝ) / 10))) *
            e (-(((j * m : ℕ) : ℝ) / 10)) =
        (9 : ℂ) ^ (k - 1) *
          ∑ d ∈ allowedDigits10 a₀,
            ∑ j ∈ Finset.range 10, e (((j : ℤ) * ((d : ℤ) - (m : ℤ)) : ℤ) / (10 : ℝ)) := by
    have h1 : ∀ j ∈ Finset.range 10,
        ((9 : ℂ) ^ (k - 1) * ∑ d ∈ allowedDigits10 a₀, e ((d : ℝ) * ((j : ℝ) / 10))) *
          e (-(((j * m : ℕ) : ℝ) / 10)) =
        (9 : ℂ) ^ (k - 1) *
          ∑ d ∈ allowedDigits10 a₀,
            e (((j : ℤ) * ((d : ℤ) - (m : ℤ)) : ℤ) / (10 : ℝ)) := by
      intro j _
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← e_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  rw [hexp]
  have horth : ∀ d ∈ allowedDigits10 a₀,
      ∑ j ∈ Finset.range 10, e (((j : ℤ) * ((d : ℤ) - (m : ℤ)) : ℤ) / (10 : ℝ)) =
        if d = m % 10 then (10 : ℂ) else 0 := by
    intro d hd
    have hsum10 := sum_e_int_div_range' (N := 10) (by norm_num) ((d : ℤ) - (m : ℤ))
    simp only [Nat.cast_ofNat] at hsum10
    rw [hsum10]
    have hd_lt : d < 10 := (mem_allowedDigits10_iff.mp hd).2
    have hiff : ((10 : ℤ) ∣ (d : ℤ) - (m : ℤ)) ↔ d = m % 10 := by
      constructor
      · rintro ⟨t, ht⟩
        have hmod : ((d : ℤ) % 10) = ((m : ℤ) % 10) := by omega
        have hd_mod : (d : ℤ) % 10 = (d : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hd_lt)
        rw [hd_mod] at hmod
        exact_mod_cast hmod
      · intro heq
        subst heq
        refine ⟨-((m / 10 : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod m 10
        omega
    by_cases hdm : d = m % 10
    · have hdvd10 : (10 : ℤ) ∣ (d : ℤ) - (m : ℤ) := hiff.mpr hdm
      simp only [hdvd10, ↓reduceIte]
      simp only [hdm, ↓reduceIte]
    · have hnd : ¬ ((10 : ℤ) ∣ (d : ℤ) - (m : ℤ)) := fun h => hdm (hiff.mp h)
      simp only [hnd, ↓reduceIte]
      simp only [hdm, ↓reduceIte]
  rw [Finset.sum_congr rfl horth]
  have hmem_iff : m % 10 ∈ allowedDigits10 a₀ ↔ m % 10 ≠ a₀ := by
    rw [mem_allowedDigits10_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.mod_lt m (by norm_num)⟩⟩
  have hsum_d :
      (∑ d ∈ allowedDigits10 a₀, if d = m % 10 then (10 : ℂ) else 0) =
        if m % 10 ≠ a₀ then (10 : ℂ) else 0 := by
    by_cases hne : m % 10 ≠ a₀
    · have hmem : m % 10 ∈ allowedDigits10 a₀ := hmem_iff.mpr hne
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single (m % 10)]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd hmem hnot
    · simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero (fun d hd => ?_)
      have hd_ne : d ≠ m % 10 := fun heq => hne (hmem_iff.mp (heq ▸ hd))
      simp [hd_ne]
  rw [hsum_d, hpow]
  have hMneC : ((10 : ℂ) ^ (k - 1)) ≠ 0 := pow_ne_zero (k - 1) (by norm_num)
  split_ifs with hne
  · push_cast
    rw [div_pow]
    field_simp [hMneC]
  · simp

/-- Exact mod-10 Fourier split of `decimalHarmanWeight a₀ k m` for `k ≥ 1` and `m < 10^k`. -/
theorem decimalHarmanWeight_fourier_split {a₀ k m : ℕ} (ha₀ : a₀ < 10) (hk : 1 ≤ k)
    (hm : m < 10 ^ k) :
    ((decimalHarmanWeight a₀ k m : ℝ) : ℂ) =
      (((9 : ℝ) / 10) ^ (k - 1) * u10 a₀ m : ℝ) +
        (1 / ((10 ^ k : ℕ) : ℂ)) *
          ∑ a ∈ nonTenFreqs k,
            digitSum10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
              e (-(((a * m : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ))) := by
  set N : ℕ := 10 ^ k
  set M : ℕ := 10 ^ (k - 1)
  have hMpos : 0 < M := pow_pos (by norm_num) (k - 1)
  have hN_eq : N = M * 10 := by
    dsimp [N, M]; conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  -- Partition Finset.range N into multiples of M and nonTenFreqs k
  let tenSet : Finset ℕ := (Finset.range 10).image (fun j => j * M)
  have hten_sub : tenSet ⊆ Finset.range N := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rw [Finset.mem_range, hN_eq, mul_comm M 10]
    exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) hMpos
  have hdisj : Disjoint tenSet (nonTenFreqs k) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨j, _, rfl⟩
    exact (Finset.mem_filter.mp ha2).2 ⟨j, mul_comm j M⟩
  have hunion : tenSet ∪ nonTenFreqs k = Finset.range N := by
    ext a
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro (ha | ha)
      · exact Finset.mem_range.mp (hten_sub ha)
      · exact Finset.mem_range.mp (nonTenFreqs_subset_range k ha)
    · intro ha
      by_cases hdvd : M ∣ a
      · left
        rcases hdvd with ⟨j, rfl⟩
        rw [mul_comm]
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        rw [hN_eq] at ha
        exact Nat.lt_of_mul_lt_mul_left ha
      · right
        have ha_pos : 1 ≤ a := by
          by_contra h0
          have ha0 : a = 0 := by omega
          exact hdvd (ha0 ▸ dvd_zero M)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha_pos, ha⟩, hdvd⟩
  -- Full Fourier inversion on Finset.range N
  have hfull :
      (if m ∈ digitSet10 a₀ k then (1 : ℂ) else 0) =
        (1 / (N : ℂ)) *
          ∑ a ∈ Finset.range N,
            digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))) :=
    digitSet10_full_fourier ha₀ k m hm
  rw [← hunion, Finset.sum_union hdisj, mul_add] at hfull
  have hten_img :
      (1 / (N : ℂ)) *
        ∑ a ∈ tenSet,
          digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))) =
      (((9 : ℝ) / 10) ^ (k - 1) * (if m % 10 ≠ a₀ then (1 : ℝ) else 0) : ℝ) := by
    dsimp [tenSet]
    rw [Finset.sum_image (fun j₁ _ j₂ _ heq => Nat.eq_of_mul_eq_mul_right hMpos heq)]
    exact sum_ten_multiples_digitSum10 ha₀ hk
  rw [hten_img] at hfull
  unfold decimalHarmanWeight indSet oneWeight
  have hifC : ((if m ∈ digitSet10 a₀ k then (1 : ℝ) else 0 : ℝ) : ℂ) =
      if m ∈ digitSet10 a₀ k then (1 : ℂ) else 0 := by split_ifs <;> simp
  have hkap : kappa10 a₀ * ((9 : ℝ) / 10) ^ k =
      ((9 : ℝ) / 10) ^ (k - 1) * (((coprimeAllowedDigits10 a₀).card : ℝ) / 4) := by
    unfold kappa10
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    ring
  rw [Complex.ofReal_sub, hifC, hfull]
  simp only [mul_one, hkap, u10]
  push_cast
  ring

/-- Weighted mod-10 Fourier discrepancy inequality for `decimalHarmanWeight a₀ k`. -/
theorem decimalHarmanWeight_fourier_discrepancy_le {a₀ k : ℕ} (ha₀ : a₀ < 10) (hk : 1 ≤ k)
    (c : ℕ → ℝ) :
    |∑ m ∈ Finset.range (10 ^ k), c m * decimalHarmanWeight a₀ k m| ≤
      ((9 : ℝ) / 10) ^ (k - 1) * |∑ m ∈ Finset.range (10 ^ k), c m * u10 a₀ m| +
        ((9 : ℝ) / 10) ^ k *
          ∑ a ∈ nonTenFreqs k,
            F10 a₀ k ((a : ℝ) / ((10 ^ k : ℕ) : ℝ)) *
              ‖∑ m ∈ Finset.range (10 ^ k),
                (c m : ℂ) * e (-(((a * m : ℕ) : ℝ) / ((10 ^ k : ℕ) : ℝ)))‖ := by
  set N : ℕ := 10 ^ k
  have hC :
      ((∑ m ∈ Finset.range N, c m * decimalHarmanWeight a₀ k m : ℝ) : ℂ) =
        ((((9 : ℝ) / 10) ^ (k - 1) * ∑ m ∈ Finset.range N, c m * u10 a₀ m : ℝ) : ℂ) +
          (1 / (N : ℂ)) *
            ∑ a ∈ nonTenFreqs k,
              digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
                (∑ m ∈ Finset.range N, (c m : ℂ) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ)))) := by
    push_cast
    have hterm : ∀ m ∈ Finset.range N,
        (c m : ℂ) * ((decimalHarmanWeight a₀ k m : ℝ) : ℂ) =
          (c m : ℂ) * ((9 : ℂ) / 10) ^ (k - 1) * ((u10 a₀ m : ℝ) : ℂ) +
            (1 / (N : ℂ)) *
              ∑ a ∈ nonTenFreqs k,
                digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
                  ((c m : ℂ) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ)))) := by
      intro m hm
      have hsplit := decimalHarmanWeight_fourier_split ha₀ hk (Finset.mem_range.mp hm)
      rw [hsplit, mul_add]
      congr 1
      · push_cast; ring
      · rw [← mul_assoc, mul_comm (c m : ℂ) (1 / (N : ℂ)), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun a _ => by ring)
    have hsum := Finset.sum_congr rfl hterm
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    · rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by push_cast; rfl)
  have hnorm :
      |∑ m ∈ Finset.range N, c m * decimalHarmanWeight a₀ k m| =
        ‖((∑ m ∈ Finset.range N, c m * decimalHarmanWeight a₀ k m : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hC]
  refine (norm_add_le _ _).trans ?_
  have h1 :
      ‖((((9 : ℝ) / 10) ^ (k - 1) * ∑ m ∈ Finset.range N, c m * u10 a₀ m : ℝ) : ℂ)‖ =
        ((9 : ℝ) / 10) ^ (k - 1) * |∑ m ∈ Finset.range N, c m * u10 a₀ m| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  rw [h1]
  refine add_le_add le_rfl ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (N : ℝ)) *
        ‖∑ a ∈ nonTenFreqs k,
          digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
            (∑ m ∈ Finset.range N, (c m : ℂ) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))))‖
      ≤ (1 / (N : ℝ)) *
          ∑ a ∈ nonTenFreqs k,
            ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ)) *
              (∑ m ∈ Finset.range N, (c m : ℂ) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ))))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ((9 : ℝ) / 10) ^ k *
          ∑ a ∈ nonTenFreqs k,
            F10 a₀ k ((a : ℝ) / (N : ℝ)) *
              ‖∑ m ∈ Finset.range N, (c m : ℂ) * e (-(((a * m : ℕ) : ℝ) / (N : ℝ)))‖ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [norm_mul]
        have hF : ‖digitSum10 a₀ k ((a : ℝ) / (N : ℝ))‖ =
            (9 : ℝ) ^ k * F10 a₀ k ((a : ℝ) / (N : ℝ)) := by
          unfold F10
          field_simp [show (9 : ℝ) ^ k ≠ 0 by positivity]
        have h910 : ((9 : ℝ) / 10) ^ k = (9 : ℝ) ^ k / (N : ℝ) := by
          dsimp [N]; rw [div_pow]; push_cast; rfl
        rw [hF, h910]
        ring

end Mod10FourierSplit

section WellSpacedL2

private lemma le_distInt_of_mem_Icc' {x δ : ℝ} (hlo : δ ≤ x) (hhi : x ≤ 1 - δ) :
    δ ≤ distInt x := by
  let m : ℤ := round x
  change δ ≤ |x - (m : ℝ)|
  by_cases hm0 : m ≤ 0
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    exact (show δ ≤ x - (m : ℝ) by linarith).trans (le_abs_self _)
  · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    calc δ ≤ (m : ℝ) - x := by linarith
      _ ≤ |(m : ℝ) - x| := le_abs_self _
      _ = |x - (m : ℝ)| := abs_sub_comm _ _

/-- Dual grid geometric sum bound: summing `‖∑_{m < 10^r} e(m * (x - h / 10^r))‖` over
`h ∈ Finset.range (10^r)` gives at most `(4 + 3 * r) * 10^r`. -/
lemma sum_geomSum_e_grid_le (r : ℕ) (x : ℝ) :
    ∑ h ∈ Finset.range (10 ^ r),
        ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x - (h : ℝ) / (10 : ℝ) ^ r))‖ ≤
      (4 + 3 * (r : ℝ)) * (10 : ℝ) ^ r := by
  have hconj_eq : ∀ h : ℕ,
      ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x - (h : ℝ) / (10 : ℝ) ^ r))‖ =
        ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * ((h : ℝ) / (10 : ℝ) ^ r - x))‖ := by
    intro h
    have hmap :
        starRingEnd ℂ (∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x - (h : ℝ) / (10 : ℝ) ^ r))) =
          ∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * ((h : ℝ) / (10 : ℝ) ^ r - x)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      unfold e
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
    rw [← hmap, Complex.norm_conj]
  simp_rw [hconj_eq]
  refine sum_geomSum_e_well_spaced_le r (Finset.range (10 ^ r))
    (fun h => (h : ℝ) / (10 : ℝ) ^ r) x (fun h₁ hh₁ h₂ hh₂ hne => ?_)
  have hNpos : (0 : ℝ) < (10 : ℝ) ^ r := by positivity
  have h1 : h₁ < 10 ^ r := Finset.mem_range.mp hh₁
  have h2 : h₂ < 10 ^ r := Finset.mem_range.mp hh₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← distInt_neg]
    have hneg : -((h₁ : ℝ) / (10 : ℝ) ^ r - (h₂ : ℝ) / (10 : ℝ) ^ r) =
        ((h₂ : ℝ) - (h₁ : ℝ)) / (10 : ℝ) ^ r := by ring
    rw [hneg]
    refine le_distInt_of_mem_Icc' ?_ ?_
    · have : (1 : ℝ) ≤ (h₂ : ℝ) - (h₁ : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ (h₂ : ℤ) - (h₁ : ℤ) by omega)
      exact div_le_div_of_nonneg_right this hNpos.le
    · have : (h₂ : ℝ) - (h₁ : ℝ) ≤ (10 : ℝ) ^ r - 1 := by
        have hle : (h₂ : ℤ) - (h₁ : ℤ) ≤ ((10 ^ r : ℕ) : ℤ) - 1 := by omega
        have hR : (h₂ : ℝ) - (h₁ : ℝ) ≤ ((10 ^ r : ℕ) : ℝ) - 1 := by exact_mod_cast hle
        simpa using hR
      rw [show 1 - 1 / (10 : ℝ) ^ r = ((10 : ℝ) ^ r - 1) / (10 : ℝ) ^ r by field_simp [hNpos.ne']]
      exact div_le_div_of_nonneg_right this hNpos.le
  · have hsub : (h₁ : ℝ) / (10 : ℝ) ^ r - (h₂ : ℝ) / (10 : ℝ) ^ r =
        ((h₁ : ℝ) - (h₂ : ℝ)) / (10 : ℝ) ^ r := by ring
    rw [hsub]
    refine le_distInt_of_mem_Icc' ?_ ?_
    · have : (1 : ℝ) ≤ (h₁ : ℝ) - (h₂ : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ (h₁ : ℤ) - (h₂ : ℤ) by omega)
      exact div_le_div_of_nonneg_right this hNpos.le
    · have : (h₁ : ℝ) - (h₂ : ℝ) ≤ (10 : ℝ) ^ r - 1 := by
        have hle : (h₁ : ℤ) - (h₂ : ℤ) ≤ ((10 ^ r : ℕ) : ℤ) - 1 := by omega
        have hR : (h₁ : ℝ) - (h₂ : ℝ) ≤ ((10 ^ r : ℕ) : ℝ) - 1 := by exact_mod_cast hle
        simpa using hR
      rw [show 1 - 1 / (10 : ℝ) ^ r = ((10 : ℝ) ^ r - 1) / (10 : ℝ) ^ r by field_simp [hNpos.ne']]
      exact div_le_div_of_nonneg_right this hNpos.le

/-- Well-spaced `L²` bound on `F10 a₀ r`: for any `1 / 10^r`-separated set `(S, x)`,
`∑_{i ∈ S} F10 a₀ r (x i)^2 ≤ (4 + 3*r)^2 * (10 / 9)^r`. -/
theorem sum_F10_sq_well_spaced_sharp {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    (r : ℕ) (S : Finset ι) (x : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (10 : ℝ) ^ r ≤ distInt (x i - x j)) :
    ∑ i ∈ S, (F10 a₀ r (x i)) ^ 2 ≤ (4 + 3 * (r : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ r := by
  have hNpos : (0 : ℝ) < (10 : ℝ) ^ r := by positivity
  have h9pos : (0 : ℝ) < (9 : ℝ) ^ r := by positivity
  let w : ι → ℕ → ℝ := fun i h =>
    (1 / (10 : ℝ) ^ r) *
      ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖
  have hw_nn : ∀ i h, 0 ≤ w i h := fun _ _ => by dsimp [w]; positivity
  have hw_row : ∀ i, ∑ h ∈ Finset.range (10 ^ r), w i h ≤ 4 + 3 * (r : ℝ) := by
    intro i
    dsimp [w]
    rw [← Finset.mul_sum]
    calc (1 / (10 : ℝ) ^ r) *
          ∑ h ∈ Finset.range (10 ^ r),
            ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖
        ≤ (1 / (10 : ℝ) ^ r) * ((4 + 3 * (r : ℝ)) * (10 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left (sum_geomSum_e_grid_le r (x i)) (by positivity)
      _ = 4 + 3 * (r : ℝ) := by field_simp [hNpos.ne']
  have hw_col : ∀ h, ∑ i ∈ S, w i h ≤ 4 + 3 * (r : ℝ) := by
    intro h
    dsimp [w]
    rw [← Finset.mul_sum]
    calc (1 / (10 : ℝ) ^ r) *
          ∑ i ∈ S,
            ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖
        ≤ (1 / (10 : ℝ) ^ r) * ((4 + 3 * (r : ℝ)) * (10 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left
            (sum_geomSum_e_well_spaced_le r S x ((h : ℝ) / (10 : ℝ) ^ r) hsep) (by positivity)
      _ = 4 + 3 * (r : ℝ) := by field_simp [hNpos.ne']
  have hpt_sq : ∀ i ∈ S,
      (F10 a₀ r (x i)) ^ 2 ≤
        (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 := by
    intro i _
    have hpt : F10 a₀ r (x i) ≤
        ∑ h ∈ Finset.range (10 ^ r), w i h * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r) := by
      unfold F10
      rw [digitSum10_interp a₀ r (x i), norm_mul, one_div, norm_inv, Complex.norm_natCast,
        Nat.cast_pow, Nat.cast_ofNat]
      have hns :
          ‖∑ h ∈ Finset.range (10 ^ r),
              (∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))) *
                digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ ≤
            ∑ h ∈ Finset.range (10 ^ r),
              ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖ *
                ‖digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => by rw [norm_mul])
      calc ((10 : ℝ) ^ r)⁻¹ *
            ‖∑ h ∈ Finset.range (10 ^ r),
              (∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))) *
                digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ / (9 : ℝ) ^ r
          ≤ ((10 : ℝ) ^ r)⁻¹ *
              (∑ h ∈ Finset.range (10 ^ r),
                ‖∑ m ∈ Finset.range (10 ^ r), e ((m : ℝ) * (x i - (h : ℝ) / (10 : ℝ) ^ r))‖ *
                  ‖digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖) / (9 : ℝ) ^ r :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hns (by positivity)) h9pos.le
        _ = ∑ h ∈ Finset.range (10 ^ r), w i h *
              (‖digitSum10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)‖ / (9 : ℝ) ^ r) := by
            dsimp [w]
            rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun h _ => by ring)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (10 ^ r))
      (fun h => Real.sqrt (w i h))
      (fun h => Real.sqrt (w i h) * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r))
    have hlhs :
        (∑ h ∈ Finset.range (10 ^ r),
          Real.sqrt (w i h) * (Real.sqrt (w i h) * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r))) =
        ∑ h ∈ Finset.range (10 ^ r), w i h * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r) := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i h)]
    have hrhs1 :
        ∑ h ∈ Finset.range (10 ^ r), (Real.sqrt (w i h)) ^ 2 =
          ∑ h ∈ Finset.range (10 ^ r), w i h :=
      Finset.sum_congr rfl (fun h _ => Real.sq_sqrt (hw_nn i h))
    have hrhs2 :
        ∑ h ∈ Finset.range (10 ^ r),
          (Real.sqrt (w i h) * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 =
        ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [mul_pow, Real.sq_sqrt (hw_nn i h)]
    rw [hlhs, hrhs1, hrhs2] at hcs
    calc (F10 a₀ r (x i)) ^ 2
        ≤ (∑ h ∈ Finset.range (10 ^ r), w i h * F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 :=
          pow_le_pow_left₀ (F10_nonneg a₀ r _) hpt 2
      _ ≤ (∑ h ∈ Finset.range (10 ^ r), w i h) *
            ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 := hcs
      _ ≤ (4 + 3 * (r : ℝ)) *
            ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 :=
          mul_le_mul_of_nonneg_right (hw_row i)
            (Finset.sum_nonneg fun h _ => mul_nonneg (hw_nn i h) (sq_nonneg _))
  calc ∑ i ∈ S, (F10 a₀ r (x i)) ^ 2
      ≤ ∑ i ∈ S, (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r), w i h * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 :=
        Finset.sum_le_sum hpt_sq
    _ = (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r),
            (∑ i ∈ S, w i h) * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun h _ => by rw [Finset.sum_mul])
    _ ≤ (4 + 3 * (r : ℝ)) *
          ∑ h ∈ Finset.range (10 ^ r),
            (4 + 3 * (r : ℝ)) * (F10 a₀ r ((h : ℝ) / (10 : ℝ) ^ r)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (hw_col h) (sq_nonneg _)
    _ = (4 + 3 * (r : ℝ)) ^ 2 *
          ∑ h ∈ Finset.range (10 ^ r), (F10 a₀ r (0 + (h : ℝ) / (10 : ℝ) ^ r)) ^ 2 := by
        rw [← Finset.mul_sum]
        simp only [zero_add]
        ring
    _ = (4 + 3 * (r : ℝ)) ^ 2 * ((10 : ℝ) / 9) ^ r := by
        rw [sum_F10_sq_grid ha₀ r 0]

end WellSpacedL2

section HybridBounds10_6

/-- Grid numerators `b ∈ Finset.range Y` whose fraction `b / Y` lies within `E / Y` (mod 1) of `θ`. -/
noncomputable def arcGridPts (Y E : ℕ) (θ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range Y).filter (fun b => distInt ((b : ℝ) / (Y : ℝ) - θ) ≤ (E : ℝ) / (Y : ℝ))

/-- On a `10^k`-grid (`e₁ ≤ k`, `E < 10^e₁`), summing `F10 a₀ e₁ (b / 10^e₁)` over `b ∈ arcGridPts (10^k) E θ`
hits each residue class mod `10^e₁` at most `3` times, yielding `≤ 6 * (10^e₁)^(27/77)`. -/
lemma sum_arcGridPts_F10_mod_pow10_le {a₀ k e₁ E : ℕ} (ha₀ : a₀ < 10)
    (he_le : e₁ ≤ k) (hE_lt : E < 10 ^ e₁) (θ : ℝ) :
    ∑ b ∈ arcGridPts (10 ^ k) E θ, F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ)) ≤
      6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77) := by
  classical
  set Y : ℕ := 10 ^ k
  set R : ℕ := 10 ^ e₁
  have hYpos : (0 : ℝ) < (Y : ℝ) := by dsimp [Y]; positivity
  have hRpos : 0 < R := pow_pos (by norm_num) e₁
  have hR_dvd_Y : R ∣ Y := pow_dvd_pow 10 he_le
  -- Group b ∈ arcGridPts Y E θ by b % R ∈ Finset.range R
  have hfiber : ∀ h ∈ Finset.range R,
      (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) ≤ 3 := by
    intro h _
    set S_h := (arcGridPts Y E θ).filter (fun b => b % R = h)
    let kMap : ℕ → ℤ := fun b =>
      ((b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ)) / (R : ℤ)
    have hk_eq : ∀ b ∈ S_h,
        (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) = (R : ℤ) * kMap b + (h : ℤ) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hmod⟩
      rcases hR_dvd_Y with ⟨qY, hqY⟩
      have hdvd1 : (R : ℤ) ∣ (b : ℤ) - (h : ℤ) := by
        rw [← hmod]
        exact ⟨(b / R : ℕ), by have := Nat.div_add_mod b R; omega⟩
      have hdvd2 : (R : ℤ) ∣ (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) := by
        refine ⟨(qY : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ), ?_⟩
        push_cast [hqY]; ring
      have hdvd : (R : ℤ) ∣ (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ) := by
        have hrew : (b : ℤ) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) - (h : ℤ) =
            ((b : ℤ) - (h : ℤ)) - (Y : ℤ) * round ((b : ℝ) / (Y : ℝ) - θ) := by ring
        rw [hrew]
        exact dvd_sub hdvd1 hdvd2
      dsimp [kMap]
      have hmul := Int.mul_ediv_cancel' hdvd
      linarith
    have hk_close : ∀ b ∈ S_h,
        |((R : ℤ) * kMap b + (h : ℤ) : ℝ) - (Y : ℝ) * θ| ≤ (E : ℝ) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨harc, _⟩
      have hdist : |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| ≤
          (E : ℝ) / (Y : ℝ) := (Finset.mem_filter.mp harc).2
      have hmul := mul_le_mul_of_nonneg_left hdist hYpos.le
      have hrew1 : (Y : ℝ) * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| =
          |((b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)) - (Y : ℝ) * θ| := by
        calc (Y : ℝ) * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)|
            = |(Y : ℝ)| * |((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)| := by
              rw [abs_of_pos hYpos]
          _ = |(Y : ℝ) * (((b : ℝ) / (Y : ℝ) - θ) - (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ))| :=
              (abs_mul _ _).symm
          _ = |((b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ)) - (Y : ℝ) * θ| := by
              congr 1; field_simp [hYpos.ne']; ring
      have hrew2 : (Y : ℝ) * ((E : ℝ) / (Y : ℝ)) = (E : ℝ) := mul_div_cancel₀ _ hYpos.ne'
      rw [hrew1, hrew2] at hmul
      have heqR : (b : ℝ) - (Y : ℝ) * (round ((b : ℝ) / (Y : ℝ) - θ) : ℝ) =
          ((R : ℤ) * kMap b + (h : ℤ) : ℝ) := by
        have := hk_eq b hb
        exact_mod_cast this
      rwa [heqR] at hmul
    -- Any two b₁, b₂ ∈ S_h have |R * (kMap b₁ - kMap b₂)| ≤ 2 * E < 2 * R, so |kMap b₁ - kMap b₂| ≤ 1!
    -- Even better: kMap is injective on S_h!
    have hk_inj : Set.InjOn kMap S_h := by
      intro b₁ hb₁ b₂ hb₂ hkeq
      have h1 := hk_eq b₁ hb₁
      have h2 := hk_eq b₂ hb₂
      rw [hkeq] at h1
      have hdiff : (b₁ : ℤ) - (b₂ : ℤ) =
          (Y : ℤ) * (round ((b₁ : ℝ) / (Y : ℝ) - θ) - round ((b₂ : ℝ) / (Y : ℝ) - θ)) := by
        linarith
      have hb1_lt : b₁ < Y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
      have hb2_lt : b₂ < Y := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
      set m_diff : ℤ := round ((b₁ : ℝ) / (Y : ℝ) - θ) - round ((b₂ : ℝ) / (Y : ℝ) - θ)
      have hm0 : m_diff = 0 := by
        by_contra hnz
        have h1ge : (1 : ℤ) ≤ |m_diff| := Int.one_le_abs hnz
        have hYle : (Y : ℤ) ≤ |(Y : ℤ) * m_diff| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast (show 0 < Y by dsimp [Y]; positivity))]
          nlinarith
        rw [← hdiff] at hYle
        have hltY : |(b₁ : ℤ) - (b₂ : ℤ)| < (Y : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        omega
      change m_diff = 0 at hm0
      rw [hm0, mul_zero] at hdiff
      omega
    by_cases hemp : S_h = ∅
    · simp [hemp]
    · obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hsub_Icc : S_h.image kMap ⊆ Finset.Icc (kMap b₀ - 1) (kMap b₀ + 1) := by
        intro km hkm
        rcases Finset.mem_image.mp hkm with ⟨b, hb, rfl⟩
        have hc1 := hk_close b hb
        have hc0 := hk_close b₀ hb₀
        have htri :
            |((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ)| ≤ 2 * (E : ℝ) := by
          have heq : ((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ) =
              (((R : ℤ) * kMap b + (h : ℤ) : ℝ) - (Y : ℝ) * θ) -
                (((R : ℤ) * kMap b₀ + (h : ℤ) : ℝ) - (Y : ℝ) * θ) := by push_cast; ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith)
        have hlt2R : |((R : ℤ) : ℝ) * ((kMap b - kMap b₀ : ℤ) : ℝ)| < 2 * (R : ℝ) := by
          have hER : (E : ℝ) < (R : ℝ) := by exact_mod_cast hE_lt
          linarith
        rw [abs_mul, Int.cast_natCast, abs_of_pos (by exact_mod_cast hRpos)] at hlt2R
        have habs_lt2 : |((kMap b - kMap b₀ : ℤ) : ℝ)| < 2 := by
          nlinarith [show (0 : ℝ) < (R : ℝ) by exact_mod_cast hRpos]
        have habsZ : |kMap b - kMap b₀| < 2 := by exact_mod_cast habs_lt2
        rw [Finset.mem_Icc]
        rw [abs_lt] at habsZ
        omega
      have hcard_nat : S_h.card ≤ 3 := by
        calc S_h.card = (S_h.image kMap).card := (Finset.card_image_of_injOn hk_inj).symm
          _ ≤ (Finset.Icc (kMap b₀ - 1) (kMap b₀ + 1)).card := Finset.card_le_card hsub_Icc
          _ = 3 := by rw [Int.card_Icc]; omega
      exact_mod_cast hcard_nat
  -- Sum over residue classes h ∈ Finset.range R
  have hpart :
      ∑ b ∈ arcGridPts Y E θ, F10 a₀ e₁ ((b : ℝ) / (R : ℝ)) =
        ∑ h ∈ Finset.range R,
          (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) *
            F10 a₀ e₁ ((h : ℝ) / (R : ℝ)) := by
    have hpt_per : ∀ b : ℕ,
        F10 a₀ e₁ ((b : ℝ) / (R : ℝ)) = F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ)) := by
      intro b
      set q0 : ℕ := b / R
      set r0 : ℕ := b % R
      have hdiv : (b : ℝ) / (R : ℝ) = (r0 : ℝ) / (R : ℝ) + ((q0 : ℤ) : ℝ) := by
        have hd : b = R * q0 + r0 := (Nat.div_add_mod b R).symm
        have hdR : (b : ℝ) = (R : ℝ) * (q0 : ℝ) + (r0 : ℝ) := by exact_mod_cast hd
        have hRne : (R : ℝ) ≠ 0 := by exact_mod_cast hRpos.ne'
        rw [hdR, Int.cast_natCast]
        field_simp [hRne]
        ring
      rw [hdiv, F10_periodic]
    rw [Finset.sum_congr rfl (fun b _ => hpt_per b)]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun b => b % R) (t := Finset.range R)
      (fun b _ => Finset.mem_range.mpr (Nat.mod_lt b hRpos))]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hcongr :
        ∑ b ∈ (arcGridPts Y E θ).filter (fun b => b % R = h),
            F10 a₀ e₁ (((b % R : ℕ) : ℝ) / (R : ℝ)) =
          ∑ _b ∈ (arcGridPts Y E θ).filter (fun b => b % R = h),
            F10 a₀ e₁ ((h : ℝ) / (R : ℝ)) := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [(Finset.mem_filter.mp hb).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hpart]
  calc ∑ h ∈ Finset.range R,
        (((arcGridPts Y E θ).filter (fun b => b % R = h)).card : ℝ) *
          F10 a₀ e₁ ((h : ℝ) / (R : ℝ))
      ≤ ∑ h ∈ Finset.range R, 3 * F10 a₀ e₁ (0 + (h : ℝ) / (R : ℝ)) := by
        refine Finset.sum_le_sum (fun h hh => ?_)
        simp only [zero_add]
        exact mul_le_mul_of_nonneg_right (hfiber h hh) (F10_nonneg a₀ e₁ _)
    _ = 3 * ∑ h ∈ Finset.range R, F10 a₀ e₁ (0 + (h : ℝ) / (R : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 3 * (2 * (R : ℝ) ^ ((27 : ℝ) / 77)) :=
        mul_le_mul_of_nonneg_left (l1_bound_F10_grid a₀ ha₀ e₁ 0) (by norm_num)
    _ = 6 * (R : ℝ) ^ ((27 : ℝ) / 77) := by ring

/-- Helper: any `b / Y` belongs to `arcGridPts Y E (θ i)` for at most `8 * (2 * E / (δ * Y) + 1)`
indices `i ∈ S` when `(S, θ)` is `δ`-separated (`0 < δ ≤ 1`, `1 ≤ Y`). -/
lemma card_centers_near_point_le {ι : Type*} [DecidableEq ι]
    {Y E : ℕ} (hY : 1 ≤ Y) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset ι) (θ : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (θ i - θ j)) (x : ℝ) :
    (((S.filter (fun i => distInt (x - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) ≤
      4 * (4 * (E : ℝ) / (δ * (Y : ℝ)) + 2) := by
  classical
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  set T := S.filter (fun i => distInt (x - θ i) ≤ (E : ℝ) / (Y : ℝ))
  by_cases hbig : (1 : ℝ) / 4 ≤ (E : ℝ) / (Y : ℝ)
  · -- Global bound: T ⊆ S, partition [0, 1) into 4 quarters of length 1/4
    let qtr : ι → ℕ := fun i => min 3 (Nat.floor (4 * Int.fract (θ i)))
    have hqtr_mem : ∀ i ∈ T, qtr i ∈ Finset.range 4 := fun i _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left 3 _))
    have hpart : T.card = ∑ q ∈ Finset.range 4, (T.filter (fun i => qtr i = q)).card :=
      Finset.card_eq_sum_card_fiberwise hqtr_mem
    have hq_bound : ∀ q ∈ Finset.range 4,
        (((T.filter (fun i => qtr i = q)).card : ℝ)) ≤ 1 / δ + 1 := by
      intro q hq
      set Tq := T.filter (fun i => qtr i = q)
      let bin : ι → ℕ := fun i => Nat.floor (Int.fract (θ i) / δ)
      have hbin_lt : ∀ i ∈ Tq, bin i < Nat.floor (1 / δ) + 1 := by
        intro i _
        have hlt : Int.fract (θ i) / δ < 1 / δ :=
          div_lt_div_of_pos_right (Int.fract_lt_one _) hδ
        exact Nat.lt_succ_of_le (Nat.floor_mono hlt.le)
      have hbin_inj : Set.InjOn bin Tq := by
        intro i hi j hj hbeq
        by_contra hne
        have hiT := (Finset.mem_filter.mp hi).1
        have hjT := (Finset.mem_filter.mp hj).1
        have hiq := (Finset.mem_filter.mp hi).2
        have hjq := (Finset.mem_filter.mp hj).2
        have hq4 : q < 4 := Finset.mem_range.mp hq
        have hfr_quarter : ∀ u : ι, qtr u = q →
            (q : ℝ) / 4 ≤ Int.fract (θ u) ∧ Int.fract (θ u) < ((q : ℝ) + 1) / 4 := by
          intro u hu
          have hfl_nn : 0 ≤ 4 * Int.fract (θ u) := mul_nonneg (by norm_num) (Int.fract_nonneg _)
          have hfl_lt4 : Nat.floor (4 * Int.fract (θ u)) < 4 := by
            rw [Nat.floor_lt hfl_nn]
            push_cast
            linarith [Int.fract_lt_one (θ u)]
          have hmin : min 3 (Nat.floor (4 * Int.fract (θ u))) = Nat.floor (4 * Int.fract (θ u)) :=
            min_eq_right (by omega)
          dsimp only [qtr] at hu
          rw [hmin] at hu
          have h1 : (q : ℝ) ≤ 4 * Int.fract (θ u) := by
            rw [← hu]; exact Nat.floor_le hfl_nn
          have h2 : 4 * Int.fract (θ u) < (q : ℝ) + 1 := by
            rw [← hu]; exact Nat.lt_floor_add_one _
          constructor <;> linarith
        have hfi := hfr_quarter i hiq
        have hfj := hfr_quarter j hjq
        have habs_le_q : |Int.fract (θ i) - Int.fract (θ j)| ≤ 1 / 4 := by
          rw [abs_le]; constructor <;> linarith
        have hdist_eq : distInt (θ i - θ j) = |Int.fract (θ i) - Int.fract (θ j)| := by
          have h1 : θ i - θ j = (Int.fract (θ i) - Int.fract (θ j)) + ((⌊θ i⌋ - ⌊θ j⌋ : ℤ) : ℝ) := by
            simp only [Int.fract, Int.cast_sub]; ring
          rw [h1, distInt_add_int]
          set d := Int.fract (θ i) - Int.fract (θ j)
          have hd_half : |d| < 1 / 2 := by dsimp [d]; linarith
          set m : ℤ := round d
          change |d - (m : ℝ)| = |d|
          have hm_half : |d - (m : ℝ)| ≤ 1 / 2 := abs_sub_round d
          have hm0 : m = 0 := by
            by_contra hnz
            have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
            have htri : |(m : ℝ)| ≤ |d| + |d - (m : ℝ)| := by
              calc |(m : ℝ)| = |d - (d - (m : ℝ))| := by ring_nf
                _ ≤ |d| + |d - (m : ℝ)| := abs_sub _ _
            linarith
          simp [hm0]
        have hsep_ij : δ ≤ |Int.fract (θ i) - Int.fract (θ j)| := by
          rw [← hdist_eq]
          exact hsep i (Finset.mem_filter.mp hiT).1 j (Finset.mem_filter.mp hjT).1 hne
        have hbi1 : (bin i : ℝ) ≤ Int.fract (θ i) / δ :=
          Nat.floor_le (div_nonneg (Int.fract_nonneg _) hδ.le)
        have hbi2 : Int.fract (θ i) / δ < (bin i : ℝ) + 1 := Nat.lt_floor_add_one _
        have hbj1 : (bin j : ℝ) ≤ Int.fract (θ j) / δ :=
          Nat.floor_le (div_nonneg (Int.fract_nonneg _) hδ.le)
        have hbj2 : Int.fract (θ j) / δ < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [hbeq] at hbi1 hbi2
        have hlt1 : |(Int.fract (θ i) - Int.fract (θ j)) / δ| < 1 := by
          rw [sub_div, abs_lt]; constructor <;> linarith
        rw [abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt1
        linarith
      have hcard_le : Tq.card ≤ Nat.floor (1 / δ) + 1 := by
        have hmaps : ∀ i ∈ Tq, bin i ∈ Finset.range (Nat.floor (1 / δ) + 1) :=
          fun i hi => Finset.mem_range.mpr (hbin_lt i hi)
        simpa [Finset.card_range] using Finset.card_le_card_of_injOn bin hmaps hbin_inj
      calc (Tq.card : ℝ) ≤ ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = (Nat.floor (1 / δ) : ℝ) + 1 := by push_cast; rfl
        _ ≤ 1 / δ + 1 := add_le_add (Nat.floor_le (by positivity)) le_rfl
    have h1_le_4EY : 1 / δ ≤ 4 * (E : ℝ) / (δ * (Y : ℝ)) := by
      have h4 : (1 : ℝ) ≤ 4 * ((E : ℝ) / (Y : ℝ)) := by linarith
      calc 1 / δ = (1 : ℝ) * (1 / δ) := (one_mul _).symm
        _ ≤ (4 * ((E : ℝ) / (Y : ℝ))) * (1 / δ) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 4 * (E : ℝ) / (δ * (Y : ℝ)) := by ring
    have hsumR : (T.card : ℝ) = ∑ q ∈ Finset.range 4, ((T.filter (fun i => qtr i = q)).card : ℝ) := by
      exact_mod_cast hpart
    rw [hsumR]
    calc ∑ q ∈ Finset.range 4, ((T.filter (fun i => qtr i = q)).card : ℝ)
        ≤ ∑ _q ∈ Finset.range 4, (1 / δ + 1) := Finset.sum_le_sum hq_bound
      _ = 4 * (1 / δ + 1) := by simp; ring
      _ ≤ 4 * (4 * (E : ℝ) / (δ * (Y : ℝ)) + 2) := by linarith
  · -- Local interval bound when E / Y < 1 / 4: every i ∈ T has y(i) := θ i + round(x - θ i) ∈ [x - E/Y, x + E/Y]
    push Not at hbig
    let y : ι → ℝ := fun i => θ i + (round (x - θ i) : ℝ)
    have hy_mem : ∀ i ∈ T, x - (E : ℝ) / (Y : ℝ) ≤ y i ∧ y i ≤ x + (E : ℝ) / (Y : ℝ) := by
      intro i hi
      have hd : |(x - θ i) - (round (x - θ i) : ℝ)| ≤ (E : ℝ) / (Y : ℝ) :=
        (Finset.mem_filter.mp hi).2
      rw [abs_le] at hd
      dsimp [y]
      constructor <;> linarith
    have hy_sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ |y i - y j| := by
      intro i hi j hj hne
      have hmi := hy_mem i hi
      have hmj := hy_mem j hj
      have habs_lt : |y i - y j| < 1 / 2 := by
        rw [abs_lt]; constructor <;> linarith
      have hdist_y : distInt (y i - y j) = |y i - y j| := by
        set d := y i - y j
        set m : ℤ := round d
        change |d - (m : ℝ)| = |d|
        have hm_half : |d - (m : ℝ)| ≤ 1 / 2 := abs_sub_round d
        have hm0 : m = 0 := by
          by_contra hnz
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
          have htri : |(m : ℝ)| ≤ |d| + |d - (m : ℝ)| := by
            calc |(m : ℝ)| = |d - (d - (m : ℝ))| := by ring_nf
              _ ≤ |d| + |d - (m : ℝ)| := abs_sub _ _
          linarith
        simp [hm0]
      have hdist_eq : distInt (y i - y j) = distInt (θ i - θ j) := by
        have hrew : y i - y j = (θ i - θ j) + ((round (x - θ i) - round (x - θ j) : ℤ) : ℝ) := by
          dsimp [y]; push_cast; ring
        rw [hrew, distInt_add_int]
      rw [← hdist_y, hdist_eq]
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
    let bin : ι → ℕ := fun i => Nat.floor ((y i - (x - (E : ℝ) / (Y : ℝ))) / δ)
    have hbin_maps : ∀ i ∈ T, bin i ∈ Finset.range (Nat.floor (2 * (E : ℝ) / (δ * (Y : ℝ))) + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hm := hy_mem i hi
      have hle : (y i - (x - (E : ℝ) / (Y : ℝ))) / δ ≤ 2 * (E : ℝ) / (δ * (Y : ℝ)) := by
        have hnum : y i - (x - (E : ℝ) / (Y : ℝ)) ≤ 2 * (E : ℝ) / (Y : ℝ) := by
          have : 2 * (E : ℝ) / (Y : ℝ) = (E : ℝ) / (Y : ℝ) + (E : ℝ) / (Y : ℝ) := by ring
          linarith
        calc (y i - (x - (E : ℝ) / (Y : ℝ))) / δ
            ≤ (2 * (E : ℝ) / (Y : ℝ)) / δ := div_le_div_of_nonneg_right hnum hδ.le
          _ = 2 * (E : ℝ) / (δ * (Y : ℝ)) := by ring
      exact Nat.lt_succ_of_le (Nat.floor_mono hle)
    have hbin_inj : Set.InjOn bin T := by
      intro i hi j hj hbeq
      by_contra hne
      have hsi := hy_sep i hi j hj hne
      have hmi := hy_mem i hi
      have hmj := hy_mem j hj
      have hbi1 : (bin i : ℝ) ≤ (y i - (x - (E : ℝ) / (Y : ℝ))) / δ :=
        Nat.floor_le (div_nonneg (by linarith) hδ.le)
      have hbi2 : (y i - (x - (E : ℝ) / (Y : ℝ))) / δ < (bin i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hbj1 : (bin j : ℝ) ≤ (y j - (x - (E : ℝ) / (Y : ℝ))) / δ :=
        Nat.floor_le (div_nonneg (by linarith) hδ.le)
      have hbj2 : (y j - (x - (E : ℝ) / (Y : ℝ))) / δ < (bin j : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hbeq] at hbi1 hbi2
      have hlt1 : |(y i - y j) / δ| < 1 := by
        have hrew : (y i - y j) / δ =
            (y i - (x - (E : ℝ) / (Y : ℝ))) / δ - (y j - (x - (E : ℝ) / (Y : ℝ))) / δ := by ring
        rw [hrew, abs_lt]; constructor <;> linarith
      rw [abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt1
      linarith
    have hcard_le := Finset.card_le_card_of_injOn bin hbin_maps hbin_inj
    simp only [Finset.card_range] at hcard_le
    have hR : (T.card : ℝ) ≤ (Nat.floor (2 * (E : ℝ) / (δ * (Y : ℝ))) : ℝ) + 1 := by
      exact_mod_cast hcard_le
    have hfl : (Nat.floor (2 * (E : ℝ) / (δ * (Y : ℝ))) : ℝ) ≤ 2 * (E : ℝ) / (δ * (Y : ℝ)) :=
      Nat.floor_le (by positivity)
    have hnn : 0 ≤ (E : ℝ) / (δ * (Y : ℝ)) := by positivity
    have h2 : 2 * (E : ℝ) / (δ * (Y : ℝ)) = 2 * ((E : ℝ) / (δ * (Y : ℝ))) := by ring
    have h4 : 4 * (4 * (E : ℝ) / (δ * (Y : ℝ)) + 2) = 16 * ((E : ℝ) / (δ * (Y : ℝ))) + 8 := by ring
    linarith

/-- **Maynard Lemma 10.6 (Unified Hybrid Well-Spaced Bound)**:
For any `a₀ < 10`, `1 ≤ k`, `1 ≤ E`, `0 < δ ≤ 1`, and any `δ`-separated family `(S, θ)`,
the sum of `F10 a₀ k (b / 10^k)` over all `i ∈ S` and `b ∈ arcGridPts (10^k) E (θ i)` is at most
`80000 * (4 + 3*k) * ((E / δ)^(27/77) + (E / δ) / (10^k)^(50/77))`. -/
theorem hybrid_well_spaced_le {ι : Type*} [DecidableEq ι] {a₀ : ℕ} (ha₀ : a₀ < 10)
    {k E : ℕ} (hk : 1 ≤ k) (hE : 1 ≤ E) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (S : Finset ι) (θ : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ distInt (θ i - θ j)) :
    ∑ i ∈ S, ∑ b ∈ arcGridPts (10 ^ k) E (θ i),
        F10 a₀ k ((b : ℝ) / ((10 ^ k : ℕ) : ℝ)) ≤
      80000 * (4 + 3 * (k : ℝ)) *
        (((E : ℝ) / δ) ^ ((27 : ℝ) / 77) +
          ((E : ℝ) / δ) / ((10 ^ k : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) := by
  classical
  set Y : ℕ := 10 ^ k
  have hY1 : 1 ≤ Y := Nat.one_le_pow k 10 (by norm_num)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  by_cases hlarge : (Y : ℝ) / 10 ≤ (E : ℝ) / δ
  · -- Case 1: E / δ ≥ 10^k / 10 (swap sum over b ∈ range Y and use card_centers_near_point_le)
    have hswap :
        ∑ i ∈ S, ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ)) =
          ∑ b ∈ Finset.range Y,
            (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) *
              F10 a₀ k ((b : ℝ) / (Y : ℝ)) := by
      have h1 : ∀ i ∈ S,
          ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ)) =
            ∑ b ∈ Finset.range Y,
              if distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ) then
                F10 a₀ k ((b : ℝ) / (Y : ℝ))
              else 0 := by
        intro i _
        unfold arcGridPts
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hmult_le : ∀ b ∈ Finset.range Y,
        (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) ≤
          96 * ((E : ℝ) / (δ * (Y : ℝ))) := by
      intro b _
      have hc := card_centers_near_point_le (E := E) hY1 hδ S θ hsep ((b : ℝ) / (Y : ℝ))
      have h10 : (1 : ℝ) ≤ 10 * ((E : ℝ) / (δ * (Y : ℝ))) := by
        have hdiv : (1 : ℝ) / 10 ≤ ((E : ℝ) / δ) / (Y : ℝ) := by
          rw [le_div_iff₀ hYpos]
          linarith
        have heq : ((E : ℝ) / δ) / (Y : ℝ) = (E : ℝ) / (δ * (Y : ℝ)) := by ring
        rw [heq] at hdiv
        linarith
      have h4 : 4 * (4 * (E : ℝ) / (δ * (Y : ℝ)) + 2) = 16 * ((E : ℝ) / (δ * (Y : ℝ))) + 8 := by ring
      linarith
    have hexp_id :
        ((E : ℝ) / (δ * (Y : ℝ))) * (Y : ℝ) ^ ((27 : ℝ) / 77) =
          ((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77) := by
      have hpow_sum : (Y : ℝ) ^ ((27 : ℝ) / 77) * (Y : ℝ) ^ ((50 : ℝ) / 77) = (Y : ℝ) := by
        rw [← Real.rpow_add hYpos]
        norm_num
      have h50pos : (0 : ℝ) < (Y : ℝ) ^ ((50 : ℝ) / 77) := by positivity
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hδ.ne' hYpos.ne') h50pos.ne']
      calc (E : ℝ) * (Y : ℝ) ^ ((27 : ℝ) / 77) * (Y : ℝ) ^ ((50 : ℝ) / 77)
          = (E : ℝ) * ((Y : ℝ) ^ ((27 : ℝ) / 77) * (Y : ℝ) ^ ((50 : ℝ) / 77)) := by ring
        _ = (E : ℝ) * (Y : ℝ) := by rw [hpow_sum]
        _ = (E : ℝ) / δ * (δ * (Y : ℝ)) := by field_simp [hδ.ne']
    calc ∑ b ∈ Finset.range Y,
          (((S.filter (fun i => distInt ((b : ℝ) / (Y : ℝ) - θ i) ≤ (E : ℝ) / (Y : ℝ))).card : ℝ)) *
            F10 a₀ k ((b : ℝ) / (Y : ℝ))
        ≤ ∑ b ∈ Finset.range Y,
            (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * F10 a₀ k (0 + (b : ℝ) / (Y : ℝ)) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          simp only [zero_add]
          exact mul_le_mul_of_nonneg_right (hmult_le b hb) (F10_nonneg a₀ k _)
      _ = (96 * ((E : ℝ) / (δ * (Y : ℝ)))) *
            ∑ b ∈ Finset.range Y, F10 a₀ k (0 + (b : ℝ) / (Y : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (96 * ((E : ℝ) / (δ * (Y : ℝ)))) * (2 * (Y : ℝ) ^ ((27 : ℝ) / 77)) :=
          mul_le_mul_of_nonneg_left (l1_bound_F10_grid a₀ ha₀ k 0) (by positivity)
      _ = 192 * (((E : ℝ) / (δ * (Y : ℝ))) * (Y : ℝ) ^ ((27 : ℝ) / 77)) := by ring
      _ = 192 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77)) := by rw [hexp_id]
      _ ≤ 80000 * (4 + 3 * (k : ℝ)) *
            (((E : ℝ) / δ) ^ ((27 : ℝ) / 77) + ((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77)) := by
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : 0 ≤ ((E : ℝ) / δ) ^ ((27 : ℝ) / 77) := by positivity
          have h2 : 0 ≤ ((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77) := by positivity
          nlinarith
  · -- Case 2: E / δ < 10^k / 10 (split k = u₁ + e₁ with e₁ = Nat.log 10 E + 1 < k)
    push Not at hlarge
    have hE_lt_Y10 : (E : ℝ) < (Y : ℝ) / 10 := by
      have hE_le : (E : ℝ) ≤ (E : ℝ) / δ := by
        rw [le_div_iff₀ hδ]
        exact mul_le_of_le_one_right (Nat.cast_nonneg E) hδ1
      linarith
    have hE_lt_pow : E < 10 ^ (k - 1) := by
      have hY10 : (Y : ℝ) / 10 = ((10 ^ (k - 1) : ℕ) : ℝ) := by
        dsimp [Y]
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        push_cast
        ring
      rw [hY10] at hE_lt_Y10
      exact_mod_cast hE_lt_Y10
    set e₁ : ℕ := Nat.log 10 E + 1
    have he₁_lt_k : e₁ < k := by
      have hlog_lt : Nat.log 10 E < k - 1 := Nat.log_lt_of_lt_pow (by omega) hE_lt_pow
      dsimp [e₁]; omega
    set u₁ : ℕ := k - e₁
    have hu₁_ge1 : 1 ≤ u₁ := by dsimp [u₁]; omega
    have hu₁_add : u₁ + e₁ = k := Nat.sub_add_cancel he₁_lt_k.le
    have hE_lt_10e : E < 10 ^ e₁ := Nat.lt_pow_succ_log_self (by norm_num) E
    have h10e_le_10E : 10 ^ e₁ ≤ 10 * E := by
      dsimp [e₁]
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
    -- Filter to indices i ∈ S where arcGridPts Y E (θ i) is nonempty, and pick finite maximizer b_max i
    set S' := S.filter (fun i => (arcGridPts Y E (θ i)).Nonempty)
    have hsum_S' :
        ∑ i ∈ S, ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ)) =
          ∑ i ∈ S', ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with hne
      · rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    rw [hsum_S']
    -- For each i ∈ S', choose b_max i ∈ arcGridPts Y E (θ i) maximizing F10 a₀ u₁ (b / Y)
    let pickB : ∀ i ∈ S', { b : ℕ // b ∈ arcGridPts Y E (θ i) ∧
        ∀ b' ∈ arcGridPts Y E (θ i),
          F10 a₀ u₁ ((b' : ℝ) / (Y : ℝ)) ≤ F10 a₀ u₁ ((b : ℝ) / (Y : ℝ)) } := by
      intro i hi
      have hne : (arcGridPts Y E (θ i)).Nonempty := (Finset.mem_filter.mp hi).2
      have hex := Finset.exists_max_image (arcGridPts Y E (θ i))
        (fun b => F10 a₀ u₁ ((b : ℝ) / (Y : ℝ))) hne
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
    let y : ι → ℝ := fun i =>
      if hi : i ∈ S' then ((pickB i hi).1 : ℝ) / (Y : ℝ) else 0
    have hy_max : ∀ i (hi : i ∈ S'), ∀ b ∈ arcGridPts Y E (θ i),
        F10 a₀ u₁ ((b : ℝ) / (Y : ℝ)) ≤ F10 a₀ u₁ (y i) := by
      intro i hi b hb
      dsimp [y]
      simp only [hi, ↓reduceDIte]
      exact (pickB i hi).2.2 b hb
    have hy_arc : ∀ i (hi : i ∈ S'), distInt (y i - θ i) ≤ (E : ℝ) / (Y : ℝ) := by
      intro i hi
      dsimp [y]
      simp only [hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (pickB i hi).2.1).2
    -- Factor F10 a₀ k (b / Y) = F10 a₀ u₁ (b / Y) * F10 a₀ e₁ (b / 10^e₁)
    have hpt_fac : ∀ i (hi : i ∈ S'),
        ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ)) ≤
          F10 a₀ u₁ (y i) * (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) := by
      intro i hi
      have h1 : ∀ b ∈ arcGridPts Y E (θ i),
          F10 a₀ k ((b : ℝ) / (Y : ℝ)) ≤
            F10 a₀ u₁ (y i) * F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ)) := by
        intro b hb
        conv_lhs => rw [← hu₁_add, F10_add]
        have harg : (10 : ℝ) ^ u₁ * ((b : ℝ) / (Y : ℝ)) = (b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ) := by
          dsimp [Y]
          rw [← hu₁_add, pow_add]
          push_cast
          have h10u_ne : (10 : ℝ) ^ u₁ ≠ 0 := by positivity
          field_simp [h10u_ne]
        rw [harg]
        exact mul_le_mul_of_nonneg_right (hy_max i hi b hb) (F10_nonneg a₀ e₁ _)
      calc ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ))
          ≤ ∑ b ∈ arcGridPts Y E (θ i),
              F10 a₀ u₁ (y i) * F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ)) :=
            Finset.sum_le_sum h1
        _ = F10 a₀ u₁ (y i) *
              ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ e₁ ((b : ℝ) / ((10 ^ e₁ : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ F10 a₀ u₁ (y i) * (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) :=
            mul_le_mul_of_nonneg_left
              (sum_arcGridPts_F10_mod_pow10_le ha₀ he₁_lt_k.le hE_lt_10e (θ i))
              (F10_nonneg a₀ u₁ _)
    -- Separation of y i on S' is ≥ δ / 2 (since 2 * E / Y < δ / 5)
    have hy_sep : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → δ / 2 ≤ distInt (y i - y j) := by
      intro i hi j hj hne
      have hsep_ij := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne
      have hdi := hy_arc i hi
      have hdj := hy_arc j hj
      have htri : distInt (θ i - θ j) ≤
          distInt (y i - θ i) + distInt (y i - y j) + distInt (y j - θ j) := by
        have hrew : θ i - θ j = -(y i - θ i) + ((y i - y j) + (y j - θ j)) := by ring
        rw [hrew]
        have h1 := distInt_triangle (-(y i - θ i)) ((y i - y j) + (y j - θ j))
        rw [distInt_neg] at h1
        have h2 := distInt_triangle (y i - y j) (y j - θ j)
        linarith
      have h2EY : 2 * ((E : ℝ) / (Y : ℝ)) ≤ δ / 2 := by
        have h1 : (E : ℝ) / δ < (Y : ℝ) / 10 := hlarge
        have h2 : (E : ℝ) < δ * (Y : ℝ) / 10 := by
          have := (div_lt_iff₀ hδ).mp h1
          linarith
        have h3 : (E : ℝ) / (Y : ℝ) < δ / 10 := by
          rw [div_lt_iff₀ hYpos]
          linarith
        linarith
      linarith
    have hsum_u₁ := sum_F10_well_spaced_any_sep ha₀ hu₁_ge1 (δ := δ / 2)
      (by positivity) (by linarith) S' y hy_sep
    -- Bound (10^e₁)^(27/77) ≤ 10 * E^(27/77) and (1 / (10^u₁)^(50/77)) ≤ (10 * E)^(50/77) / Y^(50/77)
    have h10e_rpow : ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77) ≤ 10 * (E : ℝ) ^ ((27 : ℝ) / 77) := by
      have hle : ((10 ^ e₁ : ℕ) : ℝ) ≤ 10 * (E : ℝ) := by exact_mod_cast h10e_le_10E
      calc ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)
          ≤ (10 * (E : ℝ)) ^ ((27 : ℝ) / 77) :=
            Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (10 : ℝ) ^ ((27 : ℝ) / 77) * (E : ℝ) ^ ((27 : ℝ) / 77) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 10 * (E : ℝ) ^ ((27 : ℝ) / 77) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (10 : ℝ) ^ ((27 : ℝ) / 77) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 10 := Real.rpow_one 10
    have h2_27 : (1 / (δ / 2)) ^ ((27 : ℝ) / 77) ≤ 2 * (1 / δ) ^ ((27 : ℝ) / 77) := by
      have hrew : 1 / (δ / 2) = 2 * (1 / δ) := by ring
      rw [hrew, Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ ((27 : ℝ) / 77) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hprod1 :
        (E : ℝ) ^ ((27 : ℝ) / 77) * ((1 / (δ / 2)) ^ ((27 : ℝ) / 77)) ≤
          2 * ((E : ℝ) / δ) ^ ((27 : ℝ) / 77) := by
      calc (E : ℝ) ^ ((27 : ℝ) / 77) * ((1 / (δ / 2)) ^ ((27 : ℝ) / 77))
          ≤ (E : ℝ) ^ ((27 : ℝ) / 77) * (2 * (1 / δ) ^ ((27 : ℝ) / 77)) :=
            mul_le_mul_of_nonneg_left h2_27 (by positivity)
        _ = 2 * ((E : ℝ) ^ ((27 : ℝ) / 77) * (1 / δ) ^ ((27 : ℝ) / 77)) := by ring
        _ = 2 * ((E : ℝ) / δ) ^ ((27 : ℝ) / 77) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            ring_nf
    have hprod2 :
        (E : ℝ) ^ ((27 : ℝ) / 77) * ((1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77)) ≤
          20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77)) := by
      have hYu : (Y : ℝ) ≤ (10 * (E : ℝ)) * ((10 ^ u₁ : ℕ) : ℝ) := by
        have hnat : Y ≤ (10 * E) * 10 ^ u₁ := by
          dsimp [Y]
          rw [← hu₁_add, pow_add, mul_comm (10 ^ u₁) (10 ^ e₁)]
          exact Nat.mul_le_mul_right (10 ^ u₁) h10e_le_10E
        exact_mod_cast hnat
      have hYu_pow : (Y : ℝ) ^ ((50 : ℝ) / 77) ≤
          10 * (E : ℝ) ^ ((50 : ℝ) / 77) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by
        calc (Y : ℝ) ^ ((50 : ℝ) / 77)
            ≤ ((10 * (E : ℝ)) * ((10 ^ u₁ : ℕ) : ℝ)) ^ ((50 : ℝ) / 77) :=
              Real.rpow_le_rpow (by positivity) hYu (by norm_num)
          _ = (10 : ℝ) ^ ((50 : ℝ) / 77) * (E : ℝ) ^ ((50 : ℝ) / 77) *
                ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ 10 * (E : ℝ) ^ ((50 : ℝ) / 77) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
              calc (10 : ℝ) ^ ((50 : ℝ) / 77) ≤ (10 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 10 := Real.rpow_one 10
      have hEpos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE
      have hEsum : (E : ℝ) ^ ((27 : ℝ) / 77) * (E : ℝ) ^ ((50 : ℝ) / 77) = (E : ℝ) := by
        rw [← Real.rpow_add hEpos]; norm_num
      have h10u_pos : (0 : ℝ) < ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by positivity
      have hY50_pos : (0 : ℝ) < (Y : ℝ) ^ ((50 : ℝ) / 77) := by positivity
      have hrew : (1 / (δ / 2)) = 2 * ((1 : ℝ) / δ) := by ring
      rw [hrew]
      rw [mul_div_assoc', div_le_iff₀ h10u_pos]
      calc (E : ℝ) ^ ((27 : ℝ) / 77) * (2 * (1 / δ))
          = (2 / δ) * (E : ℝ) ^ ((27 : ℝ) / 77) := by ring
        _ = (2 / (δ * (Y : ℝ) ^ ((50 : ℝ) / 77))) *
              ((E : ℝ) ^ ((27 : ℝ) / 77) * (Y : ℝ) ^ ((50 : ℝ) / 77)) := by
            field_simp [hδ.ne', hY50_pos.ne']
        _ ≤ (2 / (δ * (Y : ℝ) ^ ((50 : ℝ) / 77))) *
              ((E : ℝ) ^ ((27 : ℝ) / 77) *
                (10 * (E : ℝ) ^ ((50 : ℝ) / 77) * ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hYu_pow (by positivity)) (by positivity)
        _ = (20 / (δ * (Y : ℝ) ^ ((50 : ℝ) / 77))) *
              ((E : ℝ) ^ ((27 : ℝ) / 77) * (E : ℝ) ^ ((50 : ℝ) / 77)) *
              ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by ring
        _ = 20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77)) *
              ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77) := by
            rw [hEsum]; ring
    have hu₁_le_k : (u₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show u₁ ≤ k by dsimp [u₁]; omega)
    calc ∑ i ∈ S', ∑ b ∈ arcGridPts Y E (θ i), F10 a₀ k ((b : ℝ) / (Y : ℝ))
        ≤ ∑ i ∈ S', F10 a₀ u₁ (y i) * (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) :=
          Finset.sum_le_sum (fun i hi => hpt_fac i hi)
      _ = (6 * ((10 ^ e₁ : ℕ) : ℝ) ^ ((27 : ℝ) / 77)) * ∑ i ∈ S', F10 a₀ u₁ (y i) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (6 * (10 * (E : ℝ) ^ ((27 : ℝ) / 77))) *
            (64 * (4 + 3 * (u₁ : ℝ)) *
              ((1 / (δ / 2)) ^ ((27 : ℝ) / 77) +
                (1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h10e_rpow (by norm_num)) hsum_u₁
            (Finset.sum_nonneg fun _ _ => F10_nonneg a₀ u₁ _) (by positivity)
      _ ≤ (60 * (E : ℝ) ^ ((27 : ℝ) / 77)) *
            (64 * (4 + 3 * (k : ℝ)) *
              ((1 / (δ / 2)) ^ ((27 : ℝ) / 77) +
                (1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 3840 * (4 + 3 * (k : ℝ)) *
            ((E : ℝ) ^ ((27 : ℝ) / 77) * (1 / (δ / 2)) ^ ((27 : ℝ) / 77) +
              (E : ℝ) ^ ((27 : ℝ) / 77) *
                ((1 / (δ / 2)) / ((10 ^ u₁ : ℕ) : ℝ) ^ ((50 : ℝ) / 77))) := by ring
      _ ≤ 3840 * (4 + 3 * (k : ℝ)) *
            (2 * ((E : ℝ) / δ) ^ ((27 : ℝ) / 77) +
              20 * (((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77))) :=
          mul_le_mul_of_nonneg_left (add_le_add hprod1 hprod2) (by positivity)
      _ ≤ 80000 * (4 + 3 * (k : ℝ)) *
            (((E : ℝ) / δ) ^ ((27 : ℝ) / 77) +
              ((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77)) := by
          have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : 0 ≤ ((E : ℝ) / δ) ^ ((27 : ℝ) / 77) := by positivity
          have h2 : 0 ≤ ((E : ℝ) / δ) / (Y : ℝ) ^ ((50 : ℝ) / 77) := by positivity
          nlinarith

end HybridBounds10_6

end Maynard2019PrimesMissingDecimalDigit

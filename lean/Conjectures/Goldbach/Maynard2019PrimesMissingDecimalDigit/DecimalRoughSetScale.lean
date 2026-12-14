import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalRoughSetAP

/-!
# Linear-in-`t` Scaling Asymptotics for Rough Integers

Proves `roughSet_card_scaled_asymp`: for fixed `0 < t ≤ 1` and `ε > 0`, eventually for all
`k ≥ K₀`, `z ≥ (10^k)^(6/100)`, and `z * k ≤ N ≤ 10^k`:
`|#(roughSet ⌊t * N⌋ z) - t * #(roughSet N z)| ≤ ε * N / k`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Filter

section RoughSetScaling

/-- Helper: count of `n ∈ roughSet N z` with `n ≥ 2` and `m * max z (maxPrimeFactor m) > N / k`
(the thin near-diagonal strip) is `O(N * (log k) / k^2)` whenever `z * k ≤ N ≤ 10^k`. -/
private lemma card_roughSet_strip_le {k z N Y_pi : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz_Y : Y_pi + 4 ≤ z) (hNz : z * k ≤ N) (hN : N ≤ 10 ^ k)
    (hpi : ∀ y : ℕ, Y_pi ≤ y → (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ) ≤ 2 * (y : ℝ) / Real.log (y : ℝ)) :
    ∑ m ∈ (roughSet (N / z) z).filter (fun m => N / k < m * max z (maxPrimeFactor m)),
        (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ) ≤
      10 ^ 16 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2 := by
  set S_strip := (roughSet (N / z) z).filter (fun m => N / k < m * max z (maxPrimeFactor m))
  have hz2 : 2 ≤ z := by omega
  have hlogz : (k : ℝ) / 5000 ≤ Real.log (z : ℝ) := by
    have hlog10 : (2 : ℝ) ≤ Real.log 10 := two_le_log_ten
    have h1 := Real.log_le_log (by positivity) hz
    rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    nlinarith only [h1, hlog10, Nat.cast_nonneg (α := ℝ) k]
  have hsub_erase : S_strip ⊆ (roughSet (N / z) z).erase 1 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmr, hgt⟩
    refine Finset.mem_erase.mpr ⟨?_, hmr⟩
    rintro rfl
    have hmp1 : maxPrimeFactor 1 = 0 := by simp [maxPrimeFactor]
    rw [hmp1, max_eq_left (by omega), one_mul] at hgt
    have : z ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr hNz
    omega
  have hpt_m : ∀ m ∈ S_strip,
      (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ) ≤
        if m * maxPrimeFactor m ≤ N then 10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ)) else 0 := by
    intro m hm
    have hm_ne1 : m ≠ 1 := (Finset.mem_erase.mp (hsub_erase hm)).1
    rcases mem_roughSet.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, _, hm_r⟩
    have hm2 : 2 ≤ m := by omega
    have hmp_ge_z : z ≤ maxPrimeFactor m := hm_r _ (maxPrimeFactor_prime hm2) (maxPrimeFactor_dvd hm2)
    rw [max_eq_right hmp_ge_z]
    split_ifs with hle
    · by_cases hR : N / m < maxPrimeFactor m
      · rw [Finset.Icc_eq_empty (by omega)]; simp; positivity
      · push Not at hR
        have hsub : (Finset.Icc (maxPrimeFactor m) (N / m)).filter Nat.Prime ⊆
            (Finset.Icc 1 (N / m)).filter Nat.Prime := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_le,
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩, (Finset.mem_filter.mp hp).2⟩
        have h1 : (((Finset.Icc (maxPrimeFactor m) (N / m)).filter Nat.Prime).card : ℝ) ≤
            2 * ((N / m : ℕ) : ℝ) / Real.log ((N / m : ℕ) : ℝ) :=
          (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (((Finset.Icc 1 (N / m)).filter Nat.Prime).card : ℝ)).trans
            (hpi (N / m) (by omega))
        have hlogR : (k : ℝ) / 5000 ≤ Real.log ((N / m : ℕ) : ℝ) :=
          hlogz.trans (Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast (show z ≤ N / m by omega)))
        have hNm_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega) : (0 : ℝ) < (m : ℝ))]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N m)
        calc (((Finset.Icc (maxPrimeFactor m) (N / m)).filter Nat.Prime).card : ℝ)
            ≤ 2 * ((N / m : ℕ) : ℝ) / Real.log ((N / m : ℕ) : ℝ) := h1
          _ ≤ 2 * ((N : ℝ) / (m : ℝ)) / ((k : ℝ) / 5000) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNm_le (by norm_num)) (by positivity) hlogR
          _ = 10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ)) := by ring
    · have hR : N / m < maxPrimeFactor m := by
        by_contra hge; push Not at hge
        have : m * maxPrimeFactor m ≤ m * (N / m) := Nat.mul_le_mul_left m hge
        have := this.trans (Nat.mul_div_le N m); omega
      rw [Finset.Icc_eq_empty (by omega)]; simp
  have hpush :
      ∑ m ∈ S_strip, (if m * maxPrimeFactor m ≤ N then 10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ)) else 0) ≤
      ∑ m' ∈ roughSet (N / z / z) z,
        ∑ q₂ ∈ (Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime,
          if N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N then
            10000 * (N : ℝ) / (((m' * q₂ : ℕ) : ℝ) * (k : ℝ))
          else 0 := by
    have h1 : ∑ m ∈ S_strip, (if m * maxPrimeFactor m ≤ N then 10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ)) else 0) ≤
        ∑ m ∈ (roughSet (N / z) z).erase 1,
          if N / k < m * maxPrimeFactor m ∧ m * maxPrimeFactor m ≤ N then
            10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ))
          else 0 := by
      have hconv : ∀ m ∈ S_strip,
          (if m * maxPrimeFactor m ≤ N then 10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ)) else 0) =
          (if N / k < m * maxPrimeFactor m ∧ m * maxPrimeFactor m ≤ N then
            10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ))
          else 0) := by
        intro m hm
        have hm2 : 2 ≤ m := by
          have := (Finset.mem_erase.mp (hsub_erase hm)).1
          have := (mem_roughSet.mp (Finset.mem_filter.mp hm).1).1; omega
        have hmp_ge_z : z ≤ maxPrimeFactor m :=
          (mem_roughSet.mp (Finset.mem_filter.mp hm).1).2.2 _ (maxPrimeFactor_prime hm2) (maxPrimeFactor_dvd hm2)
        have hgt : N / k < m * maxPrimeFactor m := by
          have := (Finset.mem_filter.mp hm).2; rwa [max_eq_right hmp_ge_z] at this
        simp [hgt]
      rw [Finset.sum_congr rfl hconv]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun m _ _ => by split_ifs <;> positivity
    refine h1.trans_eq ?_
    rw [sum_roughSet_erase_one hz2]
    refine Finset.sum_congr rfl fun m' hm' => Finset.sum_congr rfl fun q₂ hq₂ => ?_
    have hm'1 : 1 ≤ m' := (mem_roughSet.mp hm').1
    have hq₂p : q₂.Prime := (Finset.mem_filter.mp hq₂).2
    have hmp' : maxPrimeFactor m' ≤ q₂ := (le_max_right z _).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).1
    rw [maxPrimeFactor_mul_prime hm'1 hq₂p hmp']
  have hinner : ∀ m' ∈ roughSet (N / z / z) z,
      ∑ q₂ ∈ (Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime,
          (if N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N then
            10000 * (N : ℝ) / (((m' * q₂ : ℕ) : ℝ) * (k : ℝ))
          else 0) ≤
        10 ^ 10 * (N : ℝ) * Real.log (k : ℝ) / ((m' : ℝ) * (k : ℝ) ^ 2) := by
    intro m' hm'
    have hm'1 : 1 ≤ m' := (mem_roughSet.mp hm').1
    set A : ℕ := max z (Nat.sqrt (N / (k * m')))
    set B : ℕ := Nat.sqrt (N / m') + 1
    by_cases hAB : B ≤ A
    · have hzero : ∀ q₂ ∈ (Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime,
          (if N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N then
            10000 * (N : ℝ) / (((m' * q₂ : ℕ) : ℝ) * (k : ℝ))
          else 0) = 0 := by
        intro q₂ hq₂
        have hq₂z : z ≤ q₂ := (le_max_left z _).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₂).1).1
        split_ifs with hcond
        · exfalso
          have hq_le : q₂ ≤ Nat.sqrt (N / m') := by
            rw [Nat.le_sqrt]
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← mul_assoc]; exact hcond.2)
          have hq_ge : Nat.sqrt (N / (k * m')) ≤ q₂ := by
            by_contra hlt; push Not at hlt
            have hle : q₂ + 1 ≤ Nat.sqrt (N / (k * m')) := by omega
            have h1 := Nat.mul_le_mul hle hle
            have h2 := Nat.sqrt_le (N / (k * m'))
            have h3 : (q₂ * q₂ + 1) * (k * m') ≤ N :=
              (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mp (by nlinarith)
            have h4 : m' * q₂ * q₂ + 1 ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
            omega
          omega
        · rfl
      rw [Finset.sum_eq_zero hzero]; positivity
    · push Not at hAB
      have hsub : ((Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime).filter
          (fun q₂ => N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N) ⊆ primeIco A B := by
        intro q₂ hq₂
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂I, hcond⟩
        rcases Finset.mem_filter.mp hq₂I with ⟨hIcc, hpp⟩
        have hq₂z : z ≤ q₂ := (le_max_left z _).trans (Finset.mem_Icc.mp hIcc).1
        have hq_le : q₂ ≤ Nat.sqrt (N / m') := by
          rw [Nat.le_sqrt]
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← mul_assoc]; exact hcond.2)
        have hq_ge : Nat.sqrt (N / (k * m')) ≤ q₂ := by
          by_contra hlt; push Not at hlt
          have hle : q₂ + 1 ≤ Nat.sqrt (N / (k * m')) := by omega
          have h1 := Nat.mul_le_mul hle hle
          have h2 := Nat.sqrt_le (N / (k * m'))
          have h3 : (q₂ * q₂ + 1) * (k * m') ≤ N :=
            (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mp (by nlinarith)
          have h4 : m' * q₂ * q₂ + 1 ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨max_le hq₂z hq_ge, by omega⟩, hpp⟩
      have hrewrite :
          ∑ q₂ ∈ (Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime,
            (if N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N then
              10000 * (N : ℝ) / (((m' * q₂ : ℕ) : ℝ) * (k : ℝ))
            else 0) ≤
          (10000 * (N : ℝ) / ((m' : ℝ) * (k : ℝ))) * ∑ q₂ ∈ primeIco A B, (1 : ℝ) / (q₂ : ℝ) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        calc _ = ∑ q₂ ∈ ((Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime).filter
                (fun q₂ => N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N),
              (10000 * (N : ℝ) / ((m' : ℝ) * (k : ℝ))) * ((1 : ℝ) / (q₂ : ℝ)) :=
              Finset.sum_congr rfl fun q₂ _ => by push_cast; ring
          _ ≤ ∑ q₂ ∈ primeIco A B, (10000 * (N : ℝ) / ((m' : ℝ) * (k : ℝ))) * ((1 : ℝ) / (q₂ : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hA_ge_z : z ≤ A := le_max_left z _
      have hsum_inv : ∑ q₂ ∈ primeIco A B, (1 : ℝ) / (q₂ : ℝ) ≤ 1000000 * Real.log (k : ℝ) / (k : ℝ) := by
        have hpi_nat : ∀ n : ℕ, A ≤ n → n < B → (Nat.primeCounting n : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
          intro n hnA _
          rw [← card_Icc_prime_eq_primeCounting]; exact hpi n (by omega)
        have habel := sum_primeIco_inv_le (by omega : 3 ≤ A) hAB (by norm_num) hpi_nat
        refine habel.trans ?_
        have hB1_le : ((B - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) * (A : ℝ) := by
          have hB1 : B - 1 = Nat.sqrt (N / m') := Nat.add_sub_cancel _ 1
          rw [hB1]
          have h1 : (Nat.sqrt (N / m') : ℝ) ^ 2 ≤ (N : ℝ) / (m' : ℝ) := by
            have h2 : ((Nat.sqrt (N / m') : ℕ) : ℝ) ^ 2 ≤ ((N / m' : ℕ) : ℝ) := by
              rw [sq]; exact_mod_cast Nat.sqrt_le (N / m')
            refine h2.trans ?_
            rw [le_div_iff₀ (by exact_mod_cast (show 0 < m' by omega) : (0 : ℝ) < (m' : ℝ))]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N m')
          have h2 : (N : ℝ) / ((k : ℝ) * (m' : ℝ)) ≤ (2 * (A : ℝ)) ^ 2 := by
            have hlt := Nat.lt_succ_sqrt (N / (k * m'))
            have hleA : Nat.sqrt (N / (k * m')) ≤ A := le_max_right z _
            have h3 : N / (k * m') < (A + 1) * (A + 1) := lt_of_lt_of_le hlt (Nat.mul_le_mul (by omega) (by omega))
            have h4 : N < (A + 1) * (A + 1) * (k * m') :=
              (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mp h3
            have h5 : (N : ℝ) ≤ ((A + 1 : ℕ) : ℝ) ^ 2 * ((k : ℝ) * (m' : ℝ)) := by
              have h4R : (N : ℝ) ≤ (((A + 1) * (A + 1) * (k * m') : ℕ) : ℝ) := by exact_mod_cast h4.le
              push_cast at h4R ⊢; linarith
            have h6 : (N : ℝ) / ((k : ℝ) * (m' : ℝ)) ≤ ((A + 1 : ℕ) : ℝ) ^ 2 :=
              (div_le_iff₀ (by positivity)).mpr h5
            have h7 : ((A + 1 : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by
              push_cast
              have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
              linarith
            exact h6.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h7 2)
          have hsq : (Nat.sqrt (N / m') : ℝ) ^ 2 ≤ (2 * Real.sqrt (k : ℝ) * (A : ℝ)) ^ 2 := by
            have h3 : (2 * Real.sqrt (k : ℝ) * (A : ℝ)) ^ 2 = (k : ℝ) * (2 * (A : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
            rw [h3]
            have h4 : (N : ℝ) / (m' : ℝ) = (k : ℝ) * ((N : ℝ) / ((k : ℝ) * (m' : ℝ))) := by
              field_simp [(show (k : ℝ) ≠ 0 by positivity)]
            rw [h4] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k))
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (N / m')),
            mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (k : ℝ))) (Nat.cast_nonneg (α := ℝ) A)]
        have hlogA_ge : (k : ℝ) / 5000 ≤ Real.log (A : ℝ) :=
          hlogz.trans (Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast hA_ge_z))
        have hlogB1_ge : (k : ℝ) / 5000 ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
          hlogA_ge.trans (Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by exact_mod_cast (show A ≤ B - 1 by omega)))
        have hlogA_pos : 0 < Real.log (A : ℝ) := lt_of_lt_of_le (by positivity) hlogA_ge
        have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlogB1_ge
        have hlog_diff : Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 := Real.log_le_log (by exact_mod_cast (show 0 < B - 1 by omega)) hB1_le
          have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
          rw [Real.log_mul (by positivity) hAposR.ne',
            Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hkposR).ne',
            Real.log_sqrt hkposR.le] at h1
          have hlog2_le : Real.log 2 ≤ Real.log (k : ℝ) / 2 := by
            have h4k : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
            have h2 := Real.log_le_log (by norm_num) h4k
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h2
            push_cast at h2; linarith
          linarith only [h1, hlog2_le]
        have hloglog : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) ≤
            Real.log (k : ℝ) / Real.log (A : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hlogB1_pos hlogA_pos)
          rw [Real.log_div hlogB1_pos.ne' hlogA_pos.ne'] at h1
          have h2 : Real.log ((B - 1 : ℕ) : ℝ) / Real.log (A : ℝ) - 1 =
              (Real.log ((B - 1 : ℕ) : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
            field_simp [hlogA_pos.ne']
          rw [h2] at h1
          exact h1.trans (div_le_div_of_nonneg_right hlog_diff hlogA_pos.le)
        have hratio_le : Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hlogA_pos]
          have h1 : (A : ℝ) + 1 ≤ (A : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 2 ≤ A by omega)
            nlinarith
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2; push_cast at h2; linarith
        have hlogk_ge5 : (5 : ℝ) ≤ Real.log (k : ℝ) := by
          have h1 : Real.exp 5 ≤ 300 := by
            have he1 : Real.exp 1 ≤ (272 : ℝ) / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
            have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
            rw [he5]
            calc (Real.exp 1) ^ 5 ≤ ((272 : ℝ) / 100) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 5
              _ ≤ 300 := by norm_num
          have hk300R : (300 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 300 ≤ k by omega)
          have := Real.log_le_log (Real.exp_pos 5) (h1.trans hk300R)
          rwa [Real.log_exp] at this
        have hterm1 : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 1000 * Real.log (k : ℝ) / (k : ℝ) := by
          have h1 : 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 5000 / (k : ℝ) := by
            calc 1 / Real.log ((B - 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) / 5000) :=
                  one_div_le_one_div_of_le (by positivity) hlogB1_ge
              _ = 5000 / (k : ℝ) := by ring
          exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
        have hterm2 : (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
              (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) ≤
            10000 * Real.log (k : ℝ) / (k : ℝ) := by
          have hll_nn : 0 ≤ Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) := by
            have hle : Real.log (A : ℝ) ≤ Real.log ((B - 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < A by omega)) (by exact_mod_cast (show A ≤ B - 1 by omega))
            linarith [Real.log_le_log hlogA_pos hle]
          calc _ ≤ 2 * (Real.log (k : ℝ) / Real.log (A : ℝ)) :=
                mul_le_mul hratio_le hloglog hll_nn (by norm_num)
            _ ≤ 2 * (Real.log (k : ℝ) / ((k : ℝ) / 5000)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_ge) (by norm_num)
            _ = 10000 * Real.log (k : ℝ) / (k : ℝ) := by ring
        have hnn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := by positivity
        calc 2 * (1 / Real.log ((B - 1 : ℕ) : ℝ) +
              Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) *
                (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))))
            ≤ 2 * (1000 * Real.log (k : ℝ) / (k : ℝ) + 10000 * Real.log (k : ℝ) / (k : ℝ)) := by linarith only [hterm1, hterm2]
          _ = 22000 * (Real.log (k : ℝ) / (k : ℝ)) := by ring
          _ ≤ 1000000 * (Real.log (k : ℝ) / (k : ℝ)) := by linarith only [hnn]
          _ = 1000000 * Real.log (k : ℝ) / (k : ℝ) := by ring
      calc _ ≤ (10000 * (N : ℝ) / ((m' : ℝ) * (k : ℝ))) * (1000000 * Real.log (k : ℝ) / (k : ℝ)) :=
            hrewrite.trans (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
        _ = 10 ^ 10 * (N : ℝ) * Real.log (k : ℝ) / ((m' : ℝ) * (k : ℝ) ^ 2) := by ring
  calc ∑ m ∈ S_strip, (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ)
      ≤ ∑ m ∈ S_strip, (if m * maxPrimeFactor m ≤ N then 10000 * (N : ℝ) / ((m : ℝ) * (k : ℝ)) else 0) :=
        Finset.sum_le_sum hpt_m
    _ ≤ ∑ m' ∈ roughSet (N / z / z) z,
          ∑ q₂ ∈ (Finset.Icc (max z (maxPrimeFactor m')) (N / z / m')).filter Nat.Prime,
            if N / k < m' * q₂ * q₂ ∧ m' * q₂ * q₂ ≤ N then
              10000 * (N : ℝ) / (((m' * q₂ : ℕ) : ℝ) * (k : ℝ))
            else 0 := hpush
    _ ≤ ∑ m' ∈ roughSet (N / z / z) z, 10 ^ 10 * (N : ℝ) * Real.log (k : ℝ) / ((m' : ℝ) * (k : ℝ) ^ 2) :=
        Finset.sum_le_sum hinner
    _ = (10 ^ 10 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2) * ∑ m' ∈ roughSet (N / z / z) z, (1 : ℝ) / (m' : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
    _ ≤ (10 ^ 10 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2) * 1000000 :=
        mul_le_mul_of_nonneg_left (sum_inv_roughSet_le hk hz ((Nat.div_le_self _ z).trans ((Nat.div_le_self N z).trans hN)))
          (by positivity)
    _ = 10 ^ 16 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2 := by ring

/-- Helper: pointwise bound on a bulk `m`-term (`m * max z (maxPrimeFactor m) ≤ N / k`). -/
private lemma roughSet_bulk_pt_le {t ε' : ℝ} {k z N Y_sc Y_pi m : ℕ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hε'_pos : 0 < ε') (hk300 : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ))
    (hz_Ysc : Y_sc + 4 ≤ z) (hz_Ypi : Y_pi + 4 ≤ z)
    (hk_t : 4 / t ≤ (k : ℝ))
    (hY_sc : ∀ y : ℕ, Y_sc ≤ y →
      |(((Finset.Icc 1 ⌊t * (y : ℝ)⌋₊).filter Nat.Prime).card : ℝ) -
          t * (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ)| ≤
        ε' * (y : ℝ) / Real.log (y : ℝ))
    (hY_pi : ∀ y : ℕ, Y_pi ≤ y →
      (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ) ≤ 2 * (y : ℝ) / Real.log (y : ℝ))
    (hm1 : 1 ≤ m) (hmbulk : m * max z (maxPrimeFactor m) ≤ N / k) :
    |(((Finset.Icc (max z (maxPrimeFactor m)) (⌊t * (N : ℝ)⌋₊ / m)).filter Nat.Prime).card : ℝ) -
      t * (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ)| ≤
      2 + 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) + 20000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 := by
  set N' : ℕ := ⌊t * (N : ℝ)⌋₊
  have hN'_le_N : N' ≤ N := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hz2 : 2 ≤ z := by omega
  have hlogz : (k : ℝ) / 5000 ≤ Real.log (z : ℝ) := by
    have hlog10 : (2 : ℝ) ≤ Real.log 10 := two_le_log_ten
    have h1 := Real.log_le_log (by positivity) hz
    rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    nlinarith only [h1, hlog10, Nat.cast_nonneg (α := ℝ) k]
  set L : ℕ := max z (maxPrimeFactor m)
  set R : ℕ := N / m
  set R' : ℕ := N' / m
  have hLR : L * k ≤ R := by
    have h1 : m * (L * k) ≤ N := by
      have h2 : (m * L) * k ≤ (N / k) * k := Nat.mul_le_mul_right k hmbulk
      have h3 : (N / k) * k ≤ N := Nat.div_mul_le_self N k
      linarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
  have hL_le_R' : L ≤ R' := by
    have h1 : (m : ℝ) * (L : ℝ) * (k : ℝ) ≤ (N : ℝ) := by
      have hnat : m * L * k ≤ N := (Nat.mul_le_mul_right k hmbulk).trans (Nat.div_mul_le_self N k)
      exact_mod_cast hnat
    have h4 : 4 ≤ t * (k : ℝ) := by have := (div_le_iff₀ ht0).mp hk_t; linarith
    have hmL1 : (1 : ℝ) ≤ (m : ℝ) * (L : ℝ) := by
      have : 1 ≤ m * L := Nat.mul_pos hm1 (lt_of_lt_of_le (by omega : 0 < z) (le_max_left z _))
      exact_mod_cast this
    have h3 : m * L ≤ N' := Nat.le_floor (by push_cast; nlinarith)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h3)
  have hL_le_R : L ≤ R := hL_le_R'.trans (Nat.div_le_div_right hN'_le_N)
  have hL2 : 2 ≤ L := le_trans hz2 (le_max_left z _)
  have hsplit_Icc : ∀ U : ℕ, L ≤ U →
      (((Finset.Icc L U).filter Nat.Prime).card : ℝ) =
        (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) - (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := by
    intro U hLU
    have hsub : (Finset.Icc 1 (L - 1)).filter Nat.Prime ⊆ (Finset.Icc 1 U).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1, by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega⟩, (Finset.mem_filter.mp hp).2⟩
    have hsdiff : (Finset.Icc L U).filter Nat.Prime = ((Finset.Icc 1 U).filter Nat.Prime) \ ((Finset.Icc 1 (L - 1)).filter Nat.Prime) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hpL, hpU⟩, hpp⟩; exact ⟨⟨⟨by omega, hpU⟩, hpp⟩, fun h => by omega⟩
      · rintro ⟨⟨⟨hp1, hpU⟩, hpp⟩, hnot⟩
        have hpL : L ≤ p := by by_contra hlt; exact hnot ⟨⟨hp1, by omega⟩, hpp⟩
        exact ⟨⟨hpL, hpU⟩, hpp⟩
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hsplit_Icc R' hL_le_R', hsplit_Icc R hL_le_R]
  have hR'_diff : |(R' : ℝ) - (⌊t * (R : ℝ)⌋₊ : ℝ)| ≤ 2 := by
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h1 : (R' : ℝ) ≤ t * (N : ℝ) / (m : ℝ) := by
      have hfl : (N' : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
      have hdiv : (m : ℝ) * (R' : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.mul_div_le N' m
      exact (le_div_iff₀ hmpos).mpr (by linarith)
    have h2 : t * (N : ℝ) / (m : ℝ) - 2 ≤ (R' : ℝ) := by
      have hfl : t * (N : ℝ) - 1 < (N' : ℝ) := by linarith [Nat.lt_floor_add_one (t * (N : ℝ))]
      have hdiv : (N' : ℝ) < (m : ℝ) * ((R' : ℝ) + 1) := by
        have : N' < m * (R' + 1) := Nat.lt_mul_div_succ N' (by omega)
        exact_mod_cast this
      have h3 : (N' : ℝ) / (m : ℝ) - 1 < (R' : ℝ) := by
        rw [sub_lt_iff_lt_add]; exact (div_lt_iff₀ hmpos).mpr (by linarith)
      have h4 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm1) hmpos.le
      have h5 : (t * (N : ℝ) - 1) / (m : ℝ) = t * (N : ℝ) / (m : ℝ) - 1 / (m : ℝ) := sub_div _ _ _
      have h6 : (t * (N : ℝ) - 1) / (m : ℝ) < (N' : ℝ) / (m : ℝ) := div_lt_div_of_pos_right hfl hmpos
      linarith
    have h3 : (⌊t * (R : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) / (m : ℝ) := by
      have hRle : (R : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (le_div_iff₀ hmpos).mpr (by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N m))
      exact (Nat.floor_le (by positivity)).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hRle ht0.le)
    have h4 : t * (N : ℝ) / (m : ℝ) - 2 ≤ (⌊t * (R : ℝ)⌋₊ : ℝ) := by
      have hRge : (N : ℝ) / (m : ℝ) - 1 < (R : ℝ) := by
        have : N < m * (R + 1) := Nat.lt_mul_div_succ N (by omega)
        have h5 : (N : ℝ) < (m : ℝ) * ((R : ℝ) + 1) := by exact_mod_cast this
        rw [sub_lt_iff_lt_add]; exact (div_lt_iff₀ hmpos).mpr (by linarith)
      have hm_mul : t * ((N : ℝ) / (m : ℝ) - 1) ≤ t * (R : ℝ) := mul_le_mul_of_nonneg_left hRge.le ht0.le
      have hrew : t * ((N : ℝ) / (m : ℝ) - 1) = t * (N : ℝ) / (m : ℝ) - t := by ring
      have hfl : t * (R : ℝ) - 1 < (⌊t * (R : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (t * (R : ℝ))]
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcard_R'_diff : |(((Finset.Icc 1 R').filter Nat.Prime).card : ℝ) -
      (((Finset.Icc 1 ⌊t * (R : ℝ)⌋₊).filter Nat.Prime).card : ℝ)| ≤ 2 := by
    have hle_diff : ∀ A B : ℕ, |(((Finset.Icc 1 A).filter Nat.Prime).card : ℝ) -
        (((Finset.Icc 1 B).filter Nat.Prime).card : ℝ)| ≤ |(A : ℝ) - (B : ℝ)| := by
      intro A B
      wlog hAB : A ≤ B generalizing A B
      · rw [abs_sub_comm, abs_sub_comm (A : ℝ)]; exact this B A (by omega)
      have hsub : (Finset.Icc 1 A).filter Nat.Prime ⊆ (Finset.Icc 1 B).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hAB⟩, (Finset.mem_filter.mp hp).2⟩
      have hsdiff : ((Finset.Icc 1 B).filter Nat.Prime) \ ((Finset.Icc 1 A).filter Nat.Prime) ⊆ Finset.Icc (A + 1) B := fun p hp => by
        rcases Finset.mem_sdiff.mp hp with ⟨h1, h2⟩
        have h1I := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
        have hnot : ¬ p ≤ A := fun hle => h2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1I.1, hle⟩, (Finset.mem_filter.mp h1).2⟩)
        exact Finset.mem_Icc.mpr ⟨by omega, h1I.2⟩
      have hc : ((Finset.Icc 1 B).filter Nat.Prime).card - ((Finset.Icc 1 A).filter Nat.Prime).card ≤ B - A := by
        rw [← Finset.inter_eq_left.mpr hsub, ← Finset.card_sdiff]
        exact (Finset.card_le_card hsdiff).trans (by rw [Nat.card_Icc]; omega)
      rw [abs_sub_comm, abs_sub_comm (A : ℝ),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card hsub)),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB)),
        ← Nat.cast_sub (Finset.card_le_card hsub), ← Nat.cast_sub hAB]
      exact_mod_cast hc
    exact (hle_diff R' ⌊t * (R : ℝ)⌋₊).trans hR'_diff
  have hR_ge_Ysc : Y_sc ≤ R := by have : z ≤ L := le_max_left z _; omega
  have hsc := hY_sc R hR_ge_Ysc
  have hlogR_ge : (k : ℝ) / 5000 ≤ Real.log (R : ℝ) :=
    hlogz.trans (Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
      (by exact_mod_cast (show z ≤ R by have := le_max_left z (maxPrimeFactor m); omega)))
  have hR_le : (R : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ))).mpr
      (by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N m))
  have hsc_bd : ε' * (R : ℝ) / Real.log (R : ℝ) ≤ 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by
    calc ε' * (R : ℝ) / Real.log (R : ℝ) ≤ ε' * ((N : ℝ) / (m : ℝ)) / ((k : ℝ) / 5000) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR_le hε'_pos.le) (by positivity) hlogR_ge
      _ = 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by ring
  have hpiL_bd : (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) ≤ 10000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 := by
    have hL1_ge : Y_pi ≤ L - 1 := by have : z ≤ L := le_max_left z _; omega
    have h1 := hY_pi (L - 1) hL1_ge
    have hlogL1 : (k : ℝ) / 5000 ≤ Real.log ((L - 1 : ℕ) : ℝ) := log_sub_one_ge_div_ten hk300 hz (le_max_left z _)
    have hL_le : ((L - 1 : ℕ) : ℝ) ≤ ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by
      have h2 : (L : ℝ) * (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast hLR
      have h3 : ((L - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))).mpr h3
    calc (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)
        ≤ 2 * ((L - 1 : ℕ) : ℝ) / Real.log ((L - 1 : ℕ) : ℝ) := h1
      _ ≤ 2 * (((N : ℝ) / (m : ℝ)) / (k : ℝ)) / ((k : ℝ) / 5000) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL_le (by norm_num)) (by positivity) hlogL1
      _ = 10000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 := by ring
  have hsplit : (((Finset.Icc 1 R').filter Nat.Prime).card : ℝ) -
        (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) -
        t * ((((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) -
          (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)) =
      ((((Finset.Icc 1 R').filter Nat.Prime).card : ℝ) - (((Finset.Icc 1 ⌊t * (R : ℝ)⌋₊).filter Nat.Prime).card : ℝ)) +
      ((((Finset.Icc 1 ⌊t * (R : ℝ)⌋₊).filter Nat.Prime).card : ℝ) - t * (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ)) +
      (t - 1) * (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := by ring
  rw [hsplit]
  have h3 : |(t - 1) * (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)| ≤
      (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
    have ht_abs : |t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(t - 1) * (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)|
        = |t - 1| * |(((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)| := abs_mul _ _
      _ = |t - 1| * (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := by rw [abs_of_nonneg hnn]
      _ ≤ 1 * (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := mul_le_mul_of_nonneg_right ht_abs hnn
      _ = (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ) := one_mul _
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h3).trans ?_)
  have h20_40 : 10000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 ≤ 20000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 := by
    have hnn : 0 ≤ ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 := by positivity
    have hA : 10000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 = 10000 * (((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2) := by ring
    have hB : 20000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 = 20000 * (((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2) := by ring
    linarith only [hnn, hA, hB]
  linarith only [hcard_R'_diff, hsc, hsc_bd, hpiL_bd, h20_40]

/-- Linear-in-`t` cardinality asymptotic for `roughSet`:
for fixed `0 < t ≤ 1` and `ε > 0`, eventually for all `k ≥ K₀`, `z ≥ (10^k)^(1/2500)`, `z * k ≤ N ≤ 10^k`:
`|#(roughSet ⌊t * N⌋ z) - t * #(roughSet N z)| ≤ ε * N / k`. -/
theorem roughSet_card_scaled_asymp {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ z N : ℕ, ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → z * k ≤ N → N ≤ 10 ^ k →
        |((roughSet ⌊t * (N : ℝ)⌋₊ z).card : ℝ) - t * ((roughSet N z).card : ℝ)| ≤
          ε * (N : ℝ) / (k : ℝ) := by
  set ε' : ℝ := ε / (25 * (10 : ℝ) ^ 9)
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨Y_sc, hY_sc4, hY_sc⟩ := eventually_prime_Icc_scaled_approx ht0 hε'_pos
  obtain ⟨Y_pi, hY_pi4, hY_pi⟩ := eventually_prime_Icc_upper
  set M_req : ℕ := max (Y_sc + 4) (Y_pi + 4)
  obtain ⟨K_z, hK_z⟩ := eventually_poly_le_pow10_rpow (M_req : ℝ) 0 (show (0 : ℝ) < 1 / 2500 by norm_num)
  obtain ⟨K_log, hK_log⟩ : ∃ K_log : ℕ, ∀ k : ℕ, K_log ≤ k →
      (10 : ℝ) ^ 17 * Real.log (k : ℝ) / (k : ℝ) ≤ ε / 4 ∧ 4 / t ≤ (k : ℝ) := by
    have ht_zero : Tendsto (fun k : ℕ => (10 : ℝ) ^ 17 * Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 := (h1.const_mul ((10 : ℝ) ^ 17)).comp tendsto_natCast_atTop_atTop
      rw [mul_zero] at h2
      exact h2.congr fun k => by dsimp only [Function.comp_apply]; ring
    have hev1 := (tendsto_order.mp ht_zero).2 (ε / 4) (by positivity)
    have hev2 := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 / t))
    rcases eventually_atTop.mp (hev1.and hev2) with ⟨K, hK⟩
    exact ⟨K, fun k hk => ⟨(hK k hk).1.le, (hK k hk).2⟩⟩
  obtain ⟨K_k, hK_k⟩ := eventually_poly_le_pow10_rpow (10000 / ε) 2 (show (0 : ℝ) < 1 / 2500 by norm_num)
  refine ⟨max (max K_z K_log) (max K_k 500000), le_trans (le_max_right _ _) (le_max_right _ _), fun k hk z N hz hNz hN => ?_⟩
  have hk_z : K_z ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_log : K_log ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_k : K_k ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk300 : 500000 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hz_ge : M_req ≤ z := by
    have h1 : (M_req : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) := by simpa using hK_z k hk_z
    exact_mod_cast h1.trans hz
  have hz_Ysc : Y_sc + 4 ≤ z := le_trans (le_max_left _ _) hz_ge
  have hz_Ypi : Y_pi + 4 ≤ z := le_trans (le_max_right _ _) hz_ge
  have hz2 : 2 ≤ z := by omega
  have hlog_k_bd := (hK_log k hk_log).1
  have hk_t := (hK_log k hk_log).2
  set N' : ℕ := ⌊t * (N : ℝ)⌋₊
  have hN'_le_N : N' ≤ N := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have hN'_ge_z : z ≤ N' := by
    have h1 : (z : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNz
    have h4 : 4 ≤ t * (k : ℝ) := by
      have := (div_le_iff₀ ht0).mp hk_t; linarith
    exact Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) z])
  have hcard_eq : ∀ M : ℕ, 1 ≤ M →
      ((roughSet M z).card : ℝ) =
        1 + ∑ m ∈ roughSet (M / z) z, (((Finset.Icc (max z (maxPrimeFactor m)) (M / m)).filter Nat.Prime).card : ℝ) := by
    intro M hM
    have h1in : 1 ∈ roughSet M z := mem_roughSet.mpr ⟨le_refl 1, hM, fun p hp hpd => absurd (Nat.dvd_one.mp hpd) hp.ne_one⟩
    have hc : ((roughSet M z).card : ℝ) = 1 + (((roughSet M z).erase 1).card : ℝ) := by
      have hnat := Finset.card_erase_add_one h1in
      have hnat' : (roughSet M z).card = 1 + ((roughSet M z).erase 1).card := by omega
      exact_mod_cast hnat'
    rw [hc]; congr 1
    have hsum : (((roughSet M z).erase 1).card : ℝ) = ∑ _n ∈ (roughSet M z).erase 1, (1 : ℝ) := by simp
    rw [hsum, sum_roughSet_erase_one hz2]
    refine Finset.sum_congr rfl fun m _ => by simp
  rw [hcard_eq N' (by omega), hcard_eq N (by omega)]
  have hpad :
      ∑ m ∈ roughSet (N' / z) z, (((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) =
      ∑ m ∈ roughSet (N / z) z, (((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) := by
    have hsub : roughSet (N' / z) z ⊆ roughSet (N / z) z := fun m hm =>
      mem_roughSet.mpr ⟨(mem_roughSet.mp hm).1, (mem_roughSet.mp hm).2.1.trans (Nat.div_le_div_right hN'_le_N), (mem_roughSet.mp hm).2.2⟩
    refine Finset.sum_subset hsub fun m hm hnot => ?_
    have hm_gt : N' / z < m := by
      by_contra hle; push Not at hle
      exact hnot (mem_roughSet.mpr ⟨(mem_roughSet.mp hm).1, hle, (mem_roughSet.mp hm).2.2⟩)
    have hlt : N' / m < z := by
      by_contra hge; push Not at hge
      have h1 : m * z ≤ m * (N' / m) := Nat.mul_le_mul_left m hge
      have h2 : m * z ≤ N' := h1.trans (Nat.mul_div_le N' m)
      have h3 : m ≤ N' / z := (Nat.le_div_iff_mul_le (by omega)).mpr h2
      omega
    have : N' / m < max z (maxPrimeFactor m) := lt_of_lt_of_le hlt (le_max_left z _)
    rw [Finset.Icc_eq_empty (by omega)]; simp
  rw [hpad]
  set Bulk := (roughSet (N / z) z).filter (fun m => m * max z (maxPrimeFactor m) ≤ N / k)
  set Strip := (roughSet (N / z) z).filter (fun m => N / k < m * max z (maxPrimeFactor m))
  have hpart : ∀ g : ℕ → ℝ, ∑ m ∈ roughSet (N / z) z, g m = ∑ m ∈ Bulk, g m + ∑ m ∈ Strip, g m := fun g => by
    have h := (Finset.sum_filter_add_sum_filter_not (roughSet (N / z) z) (fun m => m * max z (maxPrimeFactor m) ≤ N / k) g).symm
    have heq : (roughSet (N / z) z).filter (fun m => ¬ m * max z (maxPrimeFactor m) ≤ N / k) = Strip := by
      ext m; simp [Strip, not_le]
    rw [heq] at h; exact h
  have hlogz : (k : ℝ) / 5000 ≤ Real.log (z : ℝ) := by
    have hlog10 : (2 : ℝ) ≤ Real.log 10 := two_le_log_ten
    have h1 := Real.log_le_log (by positivity) hz
    rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    nlinarith only [h1, hlog10, Nat.cast_nonneg (α := ℝ) k]
  have hbulk_pt : ∀ m ∈ Bulk,
      |(((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) -
        t * (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ)| ≤
        2 + 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) + 20000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2 :=
    fun m hm => roughSet_bulk_pt_le ht0 ht1 hε'_pos hk300 hz hz_Ysc hz_Ypi hk_t hY_sc hY_pi
      (mem_roughSet.mp (Finset.mem_filter.mp hm).1).1 (Finset.mem_filter.mp hm).2
  have hbulk_sum :
      |∑ m ∈ Bulk, ((((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) -
        t * (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ))| ≤
      2 * ((roughSet (N / z) z).card : ℝ) + (ε / 4) * (N : ℝ) / (k : ℝ) := by
    calc |∑ m ∈ Bulk, _| ≤ ∑ m ∈ Bulk, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Bulk, (2 + 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) + 20000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum hbulk_pt
      _ = 2 * (Bulk.card : ℝ) +
          (5000 * ε' * (N : ℝ) / (k : ℝ) + 20000 * (N : ℝ) / (k : ℝ) ^ 2) * ∑ m ∈ Bulk, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          have hpair : ∑ m ∈ Bulk, (5000 * ε' * (N : ℝ) / (k : ℝ) + 20000 * (N : ℝ) / (k : ℝ) ^ 2) * (1 / (m : ℝ)) =
              (∑ m ∈ Bulk, 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ)) +
              (∑ m ∈ Bulk, 20000 * ((N : ℝ) / (m : ℝ)) / (k : ℝ) ^ 2) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
          linarith
      _ ≤ 2 * ((roughSet (N / z) z).card : ℝ) +
          (5000 * ε' * (N : ℝ) / (k : ℝ) + 20000 * (N : ℝ) / (k : ℝ) ^ 2) * 1000000 := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by norm_num)
          · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
              (sum_inv_roughSet_le hk300 hz ((Nat.div_le_self N z).trans hN))
      _ ≤ 2 * ((roughSet (N / z) z).card : ℝ) + (ε / 4) * (N : ℝ) / (k : ℝ) := by
          have h40 : 20000 * (N : ℝ) / (k : ℝ) ^ 2 * 1000000 ≤ (ε / 20) * (N : ℝ) / (k : ℝ) := by
            have hlogk1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
              have hk300R : (300 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 300 ≤ k by omega)
              have hek : Real.exp 1 ≤ (k : ℝ) := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hk300R
              have := Real.log_le_log (Real.exp_pos 1) hek
              rwa [Real.log_exp] at this
            have h1 : (2 * (10 : ℝ) ^ 10) / (k : ℝ) ≤ ε / 20 := by
              have h2 : (2 * (10 : ℝ) ^ 10) / (k : ℝ) ≤ (10 : ℝ) ^ 17 * Real.log (k : ℝ) / (k : ℝ) / 5 := by
                have h3 : (2 * (10 : ℝ) ^ 10 : ℝ) ≤ (10 : ℝ) ^ 17 * Real.log (k : ℝ) / 5 := by linarith
                calc (2 * (10 : ℝ) ^ 10) / (k : ℝ) ≤ ((10 : ℝ) ^ 17 * Real.log (k : ℝ) / 5) / (k : ℝ) :=
                      div_le_div_of_nonneg_right h3 (by positivity)
                  _ = (10 : ℝ) ^ 17 * Real.log (k : ℝ) / (k : ℝ) / 5 := by ring
              linarith [hlog_k_bd]
            have hA : 20000 * (N : ℝ) / (k : ℝ) ^ 2 * 1000000 = ((2 * (10 : ℝ) ^ 10) / (k : ℝ)) * ((N : ℝ) / (k : ℝ)) := by ring
            have hB : (ε / 20) * (N : ℝ) / (k : ℝ) = (ε / 20) * ((N : ℝ) / (k : ℝ)) := by ring
            rw [hA, hB]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          have h10 : 5000 * ε' * (N : ℝ) / (k : ℝ) * 1000000 = (ε / 5) * (N : ℝ) / (k : ℝ) := by dsimp [ε']; ring
          have hadd : (5000 * ε' * (N : ℝ) / (k : ℝ) + 20000 * (N : ℝ) / (k : ℝ) ^ 2) * 1000000 =
              5000 * ε' * (N : ℝ) / (k : ℝ) * 1000000 + 20000 * (N : ℝ) / (k : ℝ) ^ 2 * 1000000 := by ring
          have hqtr : (ε / 5) * (N : ℝ) / (k : ℝ) + (ε / 20) * (N : ℝ) / (k : ℝ) = (ε / 4) * (N : ℝ) / (k : ℝ) := by ring
          linarith only [h40, h10, hadd, hqtr]
  have hstrip_sum :
      |∑ m ∈ Strip, ((((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) -
        t * (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ))| ≤
      2 * (10 ^ 16 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2) := by
    have hst := card_roughSet_strip_le hk300 hz hz_Ypi hNz hN hY_pi
    have hN'_le_strip : ∑ m ∈ Strip, (((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) ≤
        ∑ m ∈ Strip, (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ) := by
      refine Finset.sum_le_sum fun m _ => by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.Icc_subset_Icc_right (Nat.div_le_div_right hN'_le_N)))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ m ∈ Strip, (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hnn' : 0 ≤ ∑ m ∈ Strip, (((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [abs_le]; constructor <;> nlinarith
  have hsmall : 1 + 2 * ((roughSet (N / z) z).card : ℝ) ≤ (ε / 4) * (N : ℝ) / (k : ℝ) := by
    have hc := card_roughSet_le (N := N / z) hk300 hz
    have hNz_le : ((N / z : ℕ) : ℝ) ≤ (N : ℝ) / (z : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast (show 0 < z by omega) : (0 : ℝ) < (z : ℝ))).mpr
        (by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N z))
    have hz_big : (10000 / ε) * (k : ℝ) ^ 2 ≤ (z : ℝ) := (hK_k k hk_k).trans hz
    have hN_ge_z : (z : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNz
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk300R : (300 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 300 ≤ k by omega)
    have hk2 : (90000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk300R]
    have h1_le : (3 : ℝ) ≤ (ε / 8) * (N : ℝ) / (k : ℝ) := by
      have hz_le_Nk : (z : ℝ) ≤ (N : ℝ) / (k : ℝ) := (le_div_iff₀ hkpos).mpr hN_ge_z
      have h1 : (10000 / ε) * (k : ℝ) ^ 2 ≤ (N : ℝ) / (k : ℝ) := hz_big.trans hz_le_Nk
      have h2 : 900000000 / ε ≤ (N : ℝ) / (k : ℝ) := by
        have hmul : (10000 / ε) * 90000 ≤ (10000 / ε) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hk2 (div_nonneg (by norm_num) hε.le)
        have heq : (10000 / ε) * 90000 = 900000000 / ε := by ring
        linarith only [hmul, h1, heq]
      have h3 : 900000000 ≤ (N : ℝ) / (k : ℝ) * ε := (div_le_iff₀ hε).mp h2
      have h4 : (ε / 8) * (N : ℝ) / (k : ℝ) = (N : ℝ) / (k : ℝ) * ε / 8 := by ring
      linarith only [h3, h4]
    have h2_le : 200002 * ((N / z : ℕ) : ℝ) / (k : ℝ) ≤ (ε / 8) * (N : ℝ) / (k : ℝ) := by
      have h1 : 200002 / (z : ℝ) ≤ ε / 8 := by
        have hz2R : 900000000 / ε ≤ (z : ℝ) := by
          have hmul : (10000 / ε) * 90000 ≤ (10000 / ε) * (k : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hk2 (div_nonneg (by norm_num) hε.le)
          have heq : (10000 / ε) * 90000 = 900000000 / ε := by ring
          linarith only [hmul, hz_big, heq]
        rw [div_le_iff₀ (by exact_mod_cast (show 0 < z by omega) : (0 : ℝ) < (z : ℝ))]
        have hmul := (div_le_iff₀ hε).mp hz2R
        have hrew : (ε / 8) * (z : ℝ) = (z : ℝ) * ε / 8 := by ring
        linarith only [hmul, hrew]
      calc 200002 * ((N / z : ℕ) : ℝ) / (k : ℝ) ≤ 200002 * ((N : ℝ) / (z : ℝ)) / (k : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNz_le (by norm_num)) hkpos.le
        _ = (200002 / (z : ℝ)) * ((N : ℝ) / (k : ℝ)) := by ring
        _ ≤ (ε / 8) * ((N : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (ε / 8) * (N : ℝ) / (k : ℝ) := by ring
    have hadd_qtr : (ε / 8) * (N : ℝ) / (k : ℝ) + (ε / 8) * (N : ℝ) / (k : ℝ) = (ε / 4) * (N : ℝ) / (k : ℝ) := by ring
    have h2002 : 2 * (100001 * ((N / z : ℕ) : ℝ) / (k : ℝ)) = 200002 * ((N / z : ℕ) : ℝ) / (k : ℝ) := by ring
    linarith only [hc, h1_le, h2_le, hadd_qtr, h2002]
  have hrew : (1 + ∑ m ∈ roughSet (N / z) z, (((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ)) -
        t * (1 + ∑ m ∈ roughSet (N / z) z, (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ)) =
      (1 - t) +
      (∑ m ∈ Bulk, ((((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) -
        t * (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ))) +
      (∑ m ∈ Strip, ((((Finset.Icc (max z (maxPrimeFactor m)) (N' / m)).filter Nat.Prime).card : ℝ) -
        t * (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ))) := by
    rw [hpart, hpart, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hrew]
  have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hst_eps : 2 * (10 ^ 16 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2) ≤ (ε / 4) * (N : ℝ) / (k : ℝ) := by
    have h1 : 2 * (10 ^ 16 * (N : ℝ) * Real.log (k : ℝ) / (k : ℝ) ^ 2) =
        (2 * (10 : ℝ) ^ 16 * Real.log (k : ℝ) / (k : ℝ)) * ((N : ℝ) / (k : ℝ)) := by ring
    rw [h1]
    have h2 : 2 * (10 : ℝ) ^ 16 * Real.log (k : ℝ) / (k : ℝ) ≤ ε / 4 := by
      have hnn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := by positivity
      have hA : (10 : ℝ) ^ 17 * Real.log (k : ℝ) / (k : ℝ) = (10 : ℝ) ^ 17 * (Real.log (k : ℝ) / (k : ℝ)) := by ring
      have hB : 2 * (10 : ℝ) ^ 16 * Real.log (k : ℝ) / (k : ℝ) = 2 * (10 : ℝ) ^ 16 * (Real.log (k : ℝ) / (k : ℝ)) := by ring
      linarith only [hlog_k_bd, hnn, hA, hB]
    have h3 : (ε / 4) * (N : ℝ) / (k : ℝ) = (ε / 4) * ((N : ℝ) / (k : ℝ)) := by ring
    rw [h3]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hstrip_sum).trans ?_)
  have h4q : (ε / 4) * (N : ℝ) / (k : ℝ) + (ε / 4) * (N : ℝ) / (k : ℝ) + (ε / 4) * (N : ℝ) / (k : ℝ) ≤
      ε * (N : ℝ) / (k : ℝ) := by
    have hnn : 0 ≤ (ε / 4) * (N : ℝ) / (k : ℝ) := by positivity
    have heq : ε * (N : ℝ) / (k : ℝ) = 4 * ((ε / 4) * (N : ℝ) / (k : ℝ)) := by ring
    linarith only [hnn, heq]
  linarith only [h1t, hbulk_sum, hsmall, hst_eps, h4q]

end RoughSetScaling

end Maynard2019PrimesMissingDecimalDigit

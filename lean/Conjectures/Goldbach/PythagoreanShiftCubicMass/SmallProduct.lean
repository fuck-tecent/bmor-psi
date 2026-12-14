import Mathlib

noncomputable section

open Finset Filter
open scoped BigOperators

namespace ShiftCube

private theorem factorial_div_le_factorization (K p : ℕ) (hp : p.Prime) :
    K / p ≤ K.factorial.factorization p := by
  have hmul : p * (K / p) ≤ K := by
    have h := Nat.mod_add_div K p
    omega
  have hdvd : (p * (K / p)).factorial ∣ K.factorial := Nat.factorial_dvd_factorial hmul
  have hfac := ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr hdvd) p
  rw [Nat.factorization_factorial_mul hp] at hfac
  omega

private theorem weighted_prime_sum (K : ℕ) (hK : 0 < K) :
    ∑ p ∈ (Icc 6 K).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (K : ℝ) := by
  classical
  let s := (Icc 6 K).filter Nat.Prime
  let w (p : ℕ) := (K.factorial.factorization p : ℝ) * Real.log (p : ℝ)
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK
  have hfactor (p : ℕ) (hp : p ∈ s) :
      (K : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * w p := by
    obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
    have hpk := (mem_Icc.mp hpI).2
    have hquot : 1 ≤ K / p := (Nat.one_le_div_iff hpPrime.pos).mpr hpk
    have hmod : K % p ≤ p * (K / p) :=
      (Nat.mod_lt _ hpPrime.pos).le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left p hquot)
    have hcount : K ≤ 2 * p * K.factorial.factorization p := by
      calc
        K = K % p + p * (K / p) := (Nat.mod_add_div _ _).symm
        _ ≤ p * (K / p) + p * (K / p) := Nat.add_le_add_right hmod _
        _ = 2 * p * (K / p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (factorial_div_le_factorization K p hpPrime)
    have hcount' : (K : ℝ) ≤ 2 * (p : ℝ) * (K.factorial.factorization p : ℝ) := by
      exact_mod_cast hcount
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.pos
    have hdiv : (K : ℝ) / (p : ℝ) ≤ 2 * (K.factorial.factorization p : ℝ) :=
      (div_le_iff₀ hp0).mpr (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hcount')
    calc
      _ = (K : ℝ) / (p : ℝ) * Real.log (p : ℝ) := by ring
      _ ≤ (2 * (K.factorial.factorization p : ℝ)) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv (Real.log_nonneg hp1)
      _ = 2 * w p := by unfold w; ring
  have hsub : s ⊆ K.factorial.primeFactors := by
    intro p hp
    obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
    exact hpPrime.mem_primeFactors (hpPrime.dvd_factorial.mpr (mem_Icc.mp hpI).2)
      (Nat.factorial_ne_zero _)
  have hsum : ∑ p ∈ s, w p ≤ Real.log (K.factorial : ℝ) := by
    have heq : ∑ p ∈ K.factorial.primeFactors, w p = Real.log (K.factorial : ℝ) := by
      simpa only [w, Finsupp.sum, Nat.support_factorization] using
        (Real.log_nat_eq_sum_factorization K.factorial).symm
    rw [← heq]
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
  have hfac : Real.log (K.factorial : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) := by
    have hle : (K.factorial : ℝ) ≤ (K : ℝ) ^ K := by exact_mod_cast K.factorial_le_pow
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hle
  apply (mul_le_mul_iff_right₀ hK0).mp
  calc
    (K : ℝ) * (∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ s, (K : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by rw [mul_sum]
    _ ≤ ∑ p ∈ s, 2 * w p := sum_le_sum hfactor
    _ = 2 * (∑ p ∈ s, w p) := by rw [mul_sum]
    _ ≤ 2 * Real.log (K.factorial : ℝ) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ (K : ℝ) * (2 * Real.log (K : ℝ)) := by linarith only [hfac]

/-- A fixed initial product suffices after weighting the tail by logarithms. -/
theorem small_product (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      (∏ p ∈ (Icc 6 K).filter Nat.Prime, (1 + A / (p : ℝ))) ≤ C * (K : ℝ) := by
  classical
  let T := ⌈Real.exp (2 * A)⌉₊
  let M : ℝ := ∑ p ∈ range (T + 1), A / (p : ℝ)
  refine ⟨Real.exp M, Real.exp_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  let s := (Icc 6 K).filter Nat.Prime
  have hlo : ∑ p ∈ s.filter (fun p => p ≤ T), A / (p : ℝ) ≤ M := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    · exact fun _ _ _ => div_nonneg hA.le (Nat.cast_nonneg _)
  have hhi : ∑ p ∈ s.filter (fun p => ¬ p ≤ T), A / (p : ℝ) ≤
      (1 / 2 : ℝ) * (∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)) := by
    calc
      _ ≤ ∑ p ∈ s.filter (fun p => ¬ p ≤ T), (1 / 2 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hpt : T < p := Nat.lt_of_not_ge (mem_filter.mp hp).2
        have hexp : Real.exp (2 * A) ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hpt.le)
        have hlog : 2 * A ≤ Real.log (p : ℝ) := by
          rw [← Real.log_exp (2 * A)]
          exact Real.log_le_log (Real.exp_pos _) hexp
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [hlog]) (Nat.cast_nonneg p)
      _ = (1 / 2 : ℝ) * (∑ p ∈ s.filter (fun p => ¬ p ≤ T), Real.log (p : ℝ) / (p : ℝ)) := by
        rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.pos
        exact div_nonneg (Real.log_nonneg hp1) (Nat.cast_nonneg p)
  have hsum : ∑ p ∈ s, A / (p : ℝ) ≤ M + Real.log (K : ℝ) := by
    calc
      _ = (∑ p ∈ s.filter (fun p => p ≤ T), A / (p : ℝ)) +
          (∑ p ∈ s.filter (fun p => ¬ p ≤ T), A / (p : ℝ)) :=
        (sum_filter_add_sum_filter_not s (fun p => p ≤ T) _).symm
      _ ≤ M + (1 / 2 : ℝ) * (∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)) := add_le_add hlo hhi
      _ ≤ _ := by linarith only [weighted_prime_sum K hK]
  calc
    _ ≤ Real.exp (∑ p ∈ s, A / (p : ℝ)) :=
      Real.prod_one_add_le_exp_sum s (fun p => div_nonneg hA.le (Nat.cast_nonneg p))
    _ ≤ Real.exp (M + Real.log (K : ℝ)) := Real.exp_le_exp.mpr hsum
    _ = _ := by rw [Real.exp_add, Real.exp_log (by exact_mod_cast hK)]

end ShiftCube

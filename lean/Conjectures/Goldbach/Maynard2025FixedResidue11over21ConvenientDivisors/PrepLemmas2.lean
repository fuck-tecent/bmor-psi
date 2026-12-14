import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.CorollariesPart1













namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Classical

noncomputable section




lemma sum_divisors_pow_le_card_pow {m k : ℕ} (hm : 1 ≤ m) (s : Finset ℕ) :
    (∑ q ∈ s.filter (fun q : ℕ => q ∣ m), ((q.divisors.card : ℝ) ^ k)) ≤
      ((m.divisors.card : ℝ) ^ (k + 1)) := by
  have hm0 : m ≠ 0 := by omega
  have hSub : s.filter (fun q : ℕ => q ∣ m) ⊆ m.divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hm0⟩
  calc
    (∑ q ∈ s.filter (fun q : ℕ => q ∣ m), ((q.divisors.card : ℝ) ^ k))
        ≤ ∑ q ∈ s.filter (fun q : ℕ => q ∣ m), ((m.divisors.card : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hdvd : q ∣ m := (Finset.mem_filter.mp hq).2
          have hDivSub : q.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm0 hdvd
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hDivSub)) k
    _ = ((s.filter (fun q : ℕ => q ∣ m)).card : ℝ) * ((m.divisors.card : ℝ) ^ k) := by simp
    _ ≤ (m.divisors.card : ℝ) * ((m.divisors.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSub)) (by positivity)
    _ = (m.divisors.card : ℝ) ^ (k + 1) := by rw [pow_succ']


lemma sum_dyadicIoc_tau_pow_div_totient_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) ≤
        C * (Real.log (max Q 3)) ^ (2 ^ k + 1) := by
  obtain ⟨C_M, hCMpos, N₀, hN03, hMert⟩ := inv_totient_le_mertens_log
  let C_big : ℝ := 4 * C_M * (4 : ℝ) ^ (2 ^ k)
  let C_small : ℝ := (∑ q ∈ Finset.Icc 1 (2 * N₀), ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) + 1
  have hCsmallPos : 0 < C_small := by
    have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 (2 * N₀), ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hLog3Ge1 : (1 : ℝ) ≤ Real.log 3 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  refine ⟨max C_big C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Q hQ1
  have hLogGe1 : (1 : ℝ) ≤ Real.log (max Q 3) :=
    hLog3Ge1.trans (Real.log_le_log (by norm_num) (le_max_right Q 3))
  have hLogPos : 0 < Real.log (max Q 3) := by linarith
  by_cases hQbig : (N₀ : ℝ) ≤ Q
  · have hN0le : N₀ ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by linarith)
    have hFl2Q1 : 1 ≤ ⌊2 * Q⌋₊ := by omega
    have hLog2Q : Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log (max Q 3) := by
      have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ (max Q 3) ^ 2 := by
        have hfl : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
        have hQmax : Q ≤ max Q 3 := le_max_left Q 3
        have h3max : (3 : ℝ) ≤ max Q 3 := le_max_right Q 3
        nlinarith
      calc
        Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ Real.log ((max Q 3) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hFl2Q1) h1
        _ = 2 * Real.log (max Q 3) := by rw [Real.log_pow]; ring
    have hEach : ∀ q ∈ dyadicIoc Q,
        ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ) ≤
          (2 * C_M * Real.log (max Q 3) / Q) * ((q.divisors.card : ℝ) ^ k) := by
      intro q hq
      obtain ⟨hqLo, hqHi⟩ := Finset.mem_Ioc.mp hq
      have hqGtQ : Q < (q : ℝ) := by
        have h1 : (⌊Q⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hqLo
        linarith [Nat.lt_floor_add_one Q]
      have hq1 : 1 ≤ q := Nat.lt_of_le_of_lt (Nat.zero_le _) hqLo
      have h1 := hMert ⌊2 * Q⌋₊ q hN0le hq1 hqHi
      have hInv : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 2 * C_M * Real.log (max Q 3) / Q := by
        calc
          (1 : ℝ) / (Nat.totient q : ℝ)
              ≤ C_M * Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) / (q : ℝ) := h1
          _ ≤ C_M * (2 * Real.log (max Q 3)) / (q : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog2Q hCMpos.le) (by positivity)
          _ ≤ C_M * (2 * Real.log (max Q 3)) / Q :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hqGtQ.le
          _ = 2 * C_M * Real.log (max Q 3) / Q := by ring
      calc
        ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)
            = ((1 : ℝ) / (Nat.totient q : ℝ)) * ((q.divisors.card : ℝ) ^ k) := by ring
        _ ≤ (2 * C_M * Real.log (max Q 3) / Q) * ((q.divisors.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hInv (by positivity)
    have hSub : dyadicIoc Q ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
      intro q hq
      obtain ⟨hqLo, hqHi⟩ := Finset.mem_Ioc.mp hq
      exact Finset.mem_Icc.mpr ⟨by omega, hqHi⟩
    have hDivSum : (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k)) ≤
        (2 * Q) * (4 * Real.log (max Q 3)) ^ (2 ^ k) := by
      calc
        (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
            ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, ((q.divisors.card : ℝ) ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
        _ ≤ (⌊2 * Q⌋₊ : ℝ) * (Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) + 1) ^ (2 ^ k) :=
          sum_divisors_pow_le_log k hFl2Q1
        _ ≤ (2 * Q) * (4 * Real.log (max Q 3)) ^ (2 ^ k) := by
          refine mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by
              have hnn : 0 ≤ Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hFl2Q1)
              linarith) (by linarith) (2 ^ k))
            (by
              have hnn : 0 ≤ Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hFl2Q1)
              positivity) (by positivity)
    calc
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ dyadicIoc Q, (2 * C_M * Real.log (max Q 3) / Q) * ((q.divisors.card : ℝ) ^ k) :=
        Finset.sum_le_sum hEach
      _ = (2 * C_M * Real.log (max Q 3) / Q) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C_M * Real.log (max Q 3) / Q) * ((2 * Q) * (4 * Real.log (max Q 3)) ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_left hDivSum (by positivity)
      _ = C_big * (Real.log (max Q 3)) ^ (2 ^ k + 1) := by
        dsimp [C_big]
        rw [mul_pow, pow_succ]
        field_simp [(show (0 : ℝ) < Q by linarith).ne']
        ring
      _ ≤ max C_big C_small * (Real.log (max Q 3)) ^ (2 ^ k + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hQlt : Q < (N₀ : ℝ) := lt_of_not_ge hQbig
    have hSub : dyadicIoc Q ⊆ Finset.Icc 1 (2 * N₀) := by
      intro q hq
      obtain ⟨hqLo, hqHi⟩ := Finset.mem_Ioc.mp hq
      have h2Q : ⌊2 * Q⌋₊ ≤ 2 * N₀ := Nat.floor_le_of_le (by push_cast; linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, hqHi.trans h2Q⟩
    have hPow1 : (1 : ℝ) ≤ (Real.log (max Q 3)) ^ (2 ^ k + 1) := one_le_pow₀ hLogGe1
    calc
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 (2 * N₀), ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ C_small := by dsimp [C_small]; linarith
      _ ≤ C_small * (Real.log (max Q 3)) ^ (2 ^ k + 1) := by nlinarith [hCsmallPos, hPow1]
      _ ≤ max C_big C_small * (Real.log (max Q 3)) ^ (2 ^ k + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


lemma norm_apWeightC_le (a : ℤ) (q n : ℕ) :
    ‖apWeightC a q n‖ ≤
      (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) + (1 : ℝ) / (Nat.totient q : ℝ) := by
  dsimp [apWeightC, apWeightR]
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 ≤ (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h2 : 0 ≤ (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) := by
    split_ifs <;> positivity
  have h3 : (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0) ≤
      (1 : ℝ) / (Nat.totient q : ℝ) := by
    split_ifs
    · exact le_refl _
    · positivity
  rw [abs_le]
  constructor <;> linarith



lemma sum_tau_pow_apC_le (k : ℕ) (a : ℤ) (X : ℕ) (Q : ℝ) (f : ℕ → ℂ) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ k) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
    (∑ n ∈ Finset.Icc 1 X,
      if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
      else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) +
    (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) *
      (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
  have hEachQ : ∀ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ k) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
      (∑ n ∈ Finset.Icc 1 X,
        (if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0)) +
      (((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
    intro q _
    have htri : ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖ ≤
        (∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
        ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
      calc
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖
            ≤ ∑ n ∈ Finset.Icc 1 X, ‖f n * apWeightC a q n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 X,
              ((if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
               ((1 : ℝ) / (Nat.totient q : ℝ)) * ‖f n‖) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul]
          have hle := mul_le_mul_of_nonneg_left (norm_apWeightC_le a q n) (norm_nonneg (f n))
          split_ifs at hle ⊢ <;> linarith
        _ = (∑ n ∈ Finset.Icc 1 X, if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0) +
            ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (q.divisors.card : ℝ) ^ k)
    rw [mul_add, Finset.mul_sum] at hmul
    have h1 : (∑ n ∈ Finset.Icc 1 X,
        ((q.divisors.card : ℝ) ^ k) * (if ((q : ℤ) ∣ ((n : ℤ) - a)) then ‖f n‖ else 0)) =
        ∑ n ∈ Finset.Icc 1 X,
          if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have h2 : ((q.divisors.card : ℝ) ^ k) * (((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖)) =
        (((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) := by ring
    linarith [hmul, h1, h2]
  have hSum := (Finset.sum_le_sum hEachQ)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hSum
  have hPart1 :
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ∑ n ∈ Finset.Icc 1 X,
          if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0) ≤
      ∑ n ∈ Finset.Icc 1 X,
        if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
        else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hna : (n : ℤ) = a
    · simp only [hna, ite_true]
      calc
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            if ((q : ℤ) ∣ (a - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0)
            ≤ ∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) * ‖f n‖ := by
          refine (Finset.sum_le_sum fun q _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
          split_ifs
          · exact le_refl _
          · positivity
        _ = ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [hna, ite_false]
      let m : ℕ := ((n : ℤ) - a).natAbs
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hDvdIff : ∀ q : ℕ, ((q : ℤ) ∣ ((n : ℤ) - a)) ↔ q ∣ m := fun q => Int.natCast_dvd
      calc
        (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            if ((q : ℤ) ∣ ((n : ℤ) - a)) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0)
            = ∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                if (q ∣ m) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0 :=
          Finset.sum_congr rfl fun q _ => by simp only [hDvdIff]
        _ ≤ ∑ q ∈ dyadicIoc Q,
                if (q ∣ m) then ((q.divisors.card : ℝ) ^ k) * ‖f n‖ else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by split_ifs <;> positivity)
        _ = ‖f n‖ * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => q ∣ m), ((q.divisors.card : ℝ) ^ k)) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ ‖f n‖ * ((m.divisors.card : ℝ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (sum_divisors_pow_le_card_pow hm1 (dyadicIoc Q)) (norm_nonneg _)
  have hPart2 :
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) * (∑ n ∈ Finset.Icc 1 X, ‖f n‖) :=
    mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  linarith [hSum, hPart1, hPart2]



lemma q1q2_sum_le_two_dyadic_single_q (a : ℤ) {Q₁ Q₂ : ℝ} (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g (q₁ * q₂)) ≤
    (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * g q) +
    (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * g q) := by
  let S₁ := (dyadicIoc Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let S₂ := (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let D₁ := (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  let D₂ := (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs)
  have hMaps : ∀ p ∈ S₁ ×ˢ S₂, p.1 * p.2 ∈ D₁ ∪ D₂ := by
    rintro ⟨q₁, q₂⟩ hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1I, hc1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2I, hc2⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hq1Lo, hq1Hi⟩ := Finset.mem_Ioc.mp hq1I
    obtain ⟨hq2Lo, hq2Hi⟩ := Finset.mem_Ioc.mp hq2I
    have hq1Gt : Q₁ < (q₁ : ℝ) := by
      have : (⌊Q₁⌋₊ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hq1Lo
      linarith [Nat.lt_floor_add_one Q₁]
    have hq2Gt : Q₂ < (q₂ : ℝ) := by
      have : (⌊Q₂⌋₊ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hq2Lo
      linarith [Nat.lt_floor_add_one Q₂]
    have hq1Le : (q₁ : ℝ) ≤ 2 * Q₁ := (Nat.cast_le.mpr hq1Hi).trans (Nat.floor_le (by positivity))
    have hq2Le : (q₂ : ℝ) ≤ 2 * Q₂ := (Nat.cast_le.mpr hq2Hi).trans (Nat.floor_le (by positivity))
    have hProdGt : Q₁ * Q₂ < ((q₁ * q₂ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_lt_mul'' hq1Gt hq2Gt (by linarith) (by linarith)
    have hProdLe : ((q₁ * q₂ : ℕ) : ℝ) ≤ 4 * Q₁ * Q₂ := by
      rw [Nat.cast_mul]; nlinarith [hq1Le, hq2Le, hQ1, hQ2]
    have hFlGt : ⌊Q₁ * Q₂⌋₊ < q₁ * q₂ := Nat.floor_lt (by positivity) |>.mpr hProdGt
    have hFlHi : q₁ * q₂ ≤ ⌊2 * (2 * Q₁ * Q₂)⌋₊ := Nat.le_floor (by linarith)
    have hcop : Nat.Coprime (q₁ * q₂) a.natAbs := hc1.mul_left hc2
    rw [Finset.mem_union]
    by_cases hmid : q₁ * q₂ ≤ ⌊2 * (Q₁ * Q₂)⌋₊
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hFlGt, hmid⟩, hcop⟩
    · right
      have hgt2 : ⌊2 * Q₁ * Q₂⌋₊ < q₁ * q₂ := by
        have hEq : 2 * (Q₁ * Q₂) = 2 * Q₁ * Q₂ := by ring
        rw [hEq] at hmid; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt2, hFlHi⟩, hcop⟩
  have hFib : (∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂, g (q₁ * q₂)) =
      ∑ q ∈ D₁ ∪ D₂, (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card : ℝ) * g q := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to hMaps (f := fun p : ℕ × ℕ => g (p.1 * p.2))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hConst : ∀ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q), g (p.1 * p.2) = g q := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
  have hCardFib : ∀ q ∈ D₁ ∪ D₂,
      (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card : ℝ) ≤ (q.divisors.card : ℝ) := by
    intro q hq
    have hq0 : q ≠ 0 := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1; omega
      · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hInj : Set.InjOn (fun p : ℕ × ℕ => p.1) (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
      dsimp only at ha
      have he1 : a₁ * b₁ = q := (Finset.mem_filter.mp h1).2
      have he2 : a₂ * b₂ = q := (Finset.mem_filter.mp h2).2
      subst ha
      have ha0 : a₁ ≠ 0 := fun h => by rw [h, zero_mul] at he1; exact hq0 he1.symm
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) (he1.trans he2.symm))
    have hSub : ((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).image Prod.fst ⊆ q.divisors := by
      intro d hd
      obtain ⟨⟨a₁, b₁⟩, hp, rfl⟩ := Finset.mem_image.mp hd
      have he : a₁ * b₁ = q := (Finset.mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨b₁, he.symm⟩, hq0⟩
    have hc : ((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card ≤ q.divisors.card := by
      rw [← Finset.card_image_of_injOn hInj]
      exact Finset.card_le_card hSub
    exact_mod_cast hc
  have hDisj : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hi1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have lo2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    have hEq : 2 * (Q₁ * Q₂) = 2 * Q₁ * Q₂ := by ring
    rw [hEq] at hi1; omega
  rw [hFib]
  calc
    (∑ q ∈ D₁ ∪ D₂, (((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = q)).card : ℝ) * g q)
        ≤ ∑ q ∈ D₁ ∪ D₂, (q.divisors.card : ℝ) * g q :=
      Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hCardFib q hq) (hg0 q)
    _ = (∑ q ∈ D₁, (q.divisors.card : ℝ) * g q) + (∑ q ∈ D₂, (q.divisors.card : ℝ) * g q) :=
      Finset.sum_union hDisj


lemma sum_tau_mul_le_sqrt (S : Finset ℕ) (g : ℕ → ℝ) (hg0 : ∀ q ∈ S, 0 ≤ g q) :
    (∑ q ∈ S, (q.divisors.card : ℝ) * g q) ≤
      Real.sqrt (∑ q ∈ S, ((q.divisors.card : ℝ) ^ 2) * g q) * Real.sqrt (∑ q ∈ S, g q) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun q => (q.divisors.card : ℝ) * Real.sqrt (g q))
    (fun q => Real.sqrt (g q))
  have hL : (∑ q ∈ S, (q.divisors.card : ℝ) * Real.sqrt (g q) * Real.sqrt (g q)) =
      ∑ q ∈ S, (q.divisors.card : ℝ) * g q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hg0 q hq)]
  have hR1 : (∑ q ∈ S, ((q.divisors.card : ℝ) * Real.sqrt (g q)) ^ 2) =
      ∑ q ∈ S, ((q.divisors.card : ℝ) ^ 2) * g q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mul_pow, Real.sq_sqrt (hg0 q hq)]
  have hR2 : (∑ q ∈ S, (Real.sqrt (g q)) ^ 2) = ∑ q ∈ S, g q :=
    Finset.sum_congr rfl fun q hq => Real.sq_sqrt (hg0 q hq)
  rw [hL, hR1, hR2] at hCS
  have hSumNn : 0 ≤ ∑ q ∈ S, (q.divisors.card : ℝ) * g q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (hg0 q hq)
  have h1Nn : 0 ≤ ∑ q ∈ S, ((q.divisors.card : ℝ) ^ 2) * g q :=
    Finset.sum_nonneg fun q hq => mul_nonneg (by positivity) (hg0 q hq)
  rw [← Real.sqrt_mul h1Nn]
  exact Real.le_sqrt_of_sq_le hCS




lemma smallSets_tuple_apC_le {ι : Type*} (k B₀ r : ℕ) (a : ℤ) (X : ℕ) (_hX : 3 ≤ X)
    (Q : ℝ) (All Bad : Finset ι) (hBad : Bad ⊆ All)
    (prod : ι → ℕ) (hProd : ∀ t ∈ All, 1 ≤ prod t ∧ prod t ≤ X)
    (α : ι → ℂ) (hα : ∀ t ∈ All, ‖α t‖ ≤ ((prod t).divisors.card : ℝ) ^ B₀)
    (hFib : ∀ n ∈ Finset.Icc 1 X, (All.filter (fun t => prod t = n)).card ≤ n.divisors.card ^ r) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ((q.divisors.card : ℝ) ^ k) * ‖∑ t ∈ Bad, α t * apWeightC a q (prod t)‖) ≤
    (if 1 ≤ a ∧ a.natAbs ≤ X then
        ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
      else 0) +
    Real.sqrt (Bad.card : ℝ) *
      (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)))) *
       Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
         ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1))))) +
       (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ)) *
         Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r)))) := by

  let f : ℕ → ℂ := fun n => ∑ t ∈ Bad.filter (fun t => prod t = n), α t
  have hPush : ∀ q : ℕ, (∑ t ∈ Bad, α t * apWeightC a q (prod t)) =
      ∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n := by
    intro q
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := prod)
      (fun t ht => Finset.mem_Icc.mpr (hProd t (hBad ht)))]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [f]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  simp_rw [hPush]
  refine (sum_tau_pow_apC_le k a X Q f).trans ?_

  have hFnLe : ∀ n : ℕ, ‖f n‖ ≤ ∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖ :=
    fun n => norm_sum_le _ _

  have hFirstSplit :
      (∑ n ∈ Finset.Icc 1 X,
        if (n : ℤ) = a then ‖f n‖ * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
        else ‖f n‖ * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ≤
      (if 1 ≤ a ∧ a.natAbs ≤ X then
          ((a.natAbs.divisors.card : ℝ) ^ (B₀ + r)) * (∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k))
        else 0) +
      (∑ t ∈ Bad.filter (fun t => (prod t : ℤ) ≠ a),
        ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n : ℕ => (n : ℤ) = a)]
    refine add_le_add ?_ ?_
    · by_cases haIn : 1 ≤ a ∧ a.natAbs ≤ X
      · simp only [haIn, and_self, ite_true]
        have hFiltEq : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = {a.natAbs} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hFiltEq, Finset.sum_singleton]
        have haEq : (a.natAbs : ℤ) = a := by omega
        simp only [haEq, ite_true]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
        have haMem : a.natAbs ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by omega, haIn.2⟩
        calc
          ‖f a.natAbs‖ ≤ ∑ t ∈ Bad.filter (fun t => prod t = a.natAbs), ‖α t‖ := hFnLe a.natAbs
          _ ≤ ∑ _t ∈ Bad.filter (fun t => prod t = a.natAbs), ((a.natAbs.divisors.card : ℝ) ^ B₀) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have h1 := hα t (hBad (Finset.mem_filter.mp ht).1)
            rwa [(Finset.mem_filter.mp ht).2] at h1
          _ = ((Bad.filter (fun t => prod t = a.natAbs)).card : ℝ) * ((a.natAbs.divisors.card : ℝ) ^ B₀) := by simp
          _ ≤ ((All.filter (fun t => prod t = a.natAbs)).card : ℝ) * ((a.natAbs.divisors.card : ℝ) ^ B₀) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hBad))) (by positivity)
          _ ≤ ((a.natAbs.divisors.card : ℝ) ^ r) * ((a.natAbs.divisors.card : ℝ) ^ B₀) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hFib a.natAbs haMem) (by positivity)
          _ = (a.natAbs.divisors.card : ℝ) ^ (B₀ + r) := by rw [pow_add, mul_comm]
      · simp only [haIn, ite_false]
        have hEmpty : (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) = a) = ∅ := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hEmpty]; simp
    · have hPull : (∑ t ∈ Bad.filter (fun t => (prod t : ℤ) ≠ a),
          ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ (n : ℤ) = a),
          (∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖) *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 1 X).filter (fun n : ℕ => ¬ (n : ℤ) = a))
          (g := prod) (fun t ht => Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr (hProd t (hBad (Finset.mem_filter.mp ht).1)), (Finset.mem_filter.mp ht).2⟩)]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hna : ¬ (n : ℤ) = a := (Finset.mem_filter.mp hn).2
        have hFilt : (Bad.filter (fun t => (prod t : ℤ) ≠ a)).filter (fun t => prod t = n) =
            Bad.filter (fun t => prod t = n) := by
          ext t; simp only [Finset.mem_filter]; constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hna⟩, h2⟩
        rw [hFilt, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
      rw [hPull]
      refine Finset.sum_le_sum fun n hn => ?_
      have hna : ¬ (n : ℤ) = a := (Finset.mem_filter.mp hn).2
      simp only [hna, ite_false]
      exact mul_le_mul_of_nonneg_right (hFnLe n) (by positivity)

  have hCS1 : (∑ t ∈ Bad.filter (fun t => (prod t : ℤ) ≠ a),
        ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ≤
      Real.sqrt (Bad.card : ℝ) *
        (Real.sqrt (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)))) *
         Real.sqrt (Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
           ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1)))))) := by
    let BadNe := Bad.filter (fun t => (prod t : ℤ) ≠ a)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq BadNe (fun _ => (1 : ℝ))
      (fun t => ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1)))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hSumSq :
        (∑ t ∈ BadNe, (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2) ≤
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1))) := by
      have hFib2 :
          (∑ t ∈ BadNe, (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2) =
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
            ∑ t ∈ BadNe.filter (fun t => prod t = n),
              (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (t := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
          (g := prod) (fun t ht => Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr (hProd t (hBad (Finset.mem_filter.mp ht).1)), (Finset.mem_filter.mp ht).2⟩)
          (fun t => (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2)).symm
      rw [hFib2]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := (Finset.mem_filter.mp hn).1
      calc
        (∑ t ∈ BadNe.filter (fun t => prod t = n),
            (‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2)
            ≤ ∑ _t ∈ BadNe.filter (fun t => prod t = n),
                (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hpt : prod t = n := (Finset.mem_filter.mp ht).2
          have htAll : t ∈ All := hBad (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          rw [mul_pow, ← pow_mul, hpt]
          have hnorm : ‖α t‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ (2 * B₀) := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hpt ▸ hα t htAll) 2
            rwa [← pow_mul, mul_comm B₀ 2] at this
          rw [mul_comm (k + 1) 2]
          exact mul_le_mul_of_nonneg_right hnorm (by positivity)
        _ = ((BadNe.filter (fun t => prod t = n)).card : ℝ) *
              (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) := by simp
        _ ≤ ((All.filter (fun t => prod t = n)).card : ℝ) *
              (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
          intro t ht
          exact Finset.mem_filter.mpr ⟨hBad (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
        _ ≤ ((n.divisors.card : ℝ) ^ r) *
              (((n.divisors.card : ℝ) ^ (2 * B₀)) * ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hFib n hnI) (by positivity)
        _ = ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) *
              ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1))) := by
          rw [pow_add]; ring
    have hCS2 := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a))
      (fun n => (n.divisors.card : ℝ) ^ (2 * B₀ + r))
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))
    have hA1 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)) := by
      calc
        _ = ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
              ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)) := by
          refine Finset.sum_congr rfl fun n _ => by rw [← pow_mul]; congr 1; ring
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    have hA2 : (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1))) ^ 2) =
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1))) := by
      refine Finset.sum_congr rfl fun n _ => by rw [← pow_mul]; congr 1; ring
    have hSqrtMid :
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) *
            ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (2 * (k + 1)))) ≤
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r))) *
        Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
          ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1)))) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity)]
      refine Real.le_sqrt_of_sq_le (hCS2.trans ?_)
      rw [hA2]
      exact mul_le_mul_of_nonneg_right hA1 (Finset.sum_nonneg fun _ _ => by positivity)
    have hBadCard : (BadNe.card : ℝ) ≤ (Bad.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hComb : (∑ t ∈ BadNe, ‖α t‖ * ((((prod t : ℤ) - a).natAbs.divisors.card : ℝ) ^ (k + 1))) ^ 2 ≤
        (Bad.card : ℝ) *
          (Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (4 * B₀ + 2 * r))) *
           Real.sqrt (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℤ) ≠ a),
             ((((n : ℤ) - a).natAbs.divisors.card : ℝ) ^ (4 * (k + 1))))) :=
      h1.trans (mul_le_mul hBadCard (hSumSq.trans hSqrtMid)
        (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
    have hFin := Real.le_sqrt_of_sq_le hComb
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)] at hFin
    exact hFin

  have hCS3 : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤
      Real.sqrt (Bad.card : ℝ) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r))) := by
    have hL : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ ∑ t ∈ Bad, ‖α t‖ := by
      calc
        (∑ n ∈ Finset.Icc 1 X, ‖f n‖)
            ≤ ∑ n ∈ Finset.Icc 1 X, ∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖ :=
          Finset.sum_le_sum fun n _ => hFnLe n
        _ = ∑ t ∈ Bad, ‖α t‖ :=
          Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := prod)
            (fun t ht => Finset.mem_Icc.mpr (hProd t (hBad ht))) (fun t => ‖α t‖)
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Bad (fun _ => (1 : ℝ)) (fun t => ‖α t‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hSq : (∑ t ∈ Bad, ‖α t‖ ^ 2) ≤ ∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ (2 * B₀ + r)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 X) (g := prod)
        (fun t ht => Finset.mem_Icc.mpr (hProd t (hBad ht)))]
      refine Finset.sum_le_sum fun n hn => ?_
      calc
        (∑ t ∈ Bad.filter (fun t => prod t = n), ‖α t‖ ^ 2)
            ≤ ∑ _t ∈ Bad.filter (fun t => prod t = n), ((n.divisors.card : ℝ) ^ (2 * B₀)) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hpt : prod t = n := (Finset.mem_filter.mp ht).2
          have := pow_le_pow_left₀ (norm_nonneg _) (hpt ▸ hα t (hBad (Finset.mem_filter.mp ht).1)) 2
          rwa [← pow_mul, mul_comm B₀ 2] at this
        _ = ((Bad.filter (fun t => prod t = n)).card : ℝ) * ((n.divisors.card : ℝ) ^ (2 * B₀)) := by simp
        _ ≤ ((All.filter (fun t => prod t = n)).card : ℝ) * ((n.divisors.card : ℝ) ^ (2 * B₀)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hBad))) (by positivity)
        _ ≤ ((n.divisors.card : ℝ) ^ r) * ((n.divisors.card : ℝ) ^ (2 * B₀)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hFib n hn) (by positivity)
        _ = (n.divisors.card : ℝ) ^ (2 * B₀ + r) := by rw [pow_add, mul_comm]
    have hFin := Real.le_sqrt_of_sq_le (h1.trans (mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg _)))
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hFin
    exact hL.trans hFin
  have hPhiNn : 0 ≤ ∑ q ∈ dyadicIoc Q, ((q.divisors.card : ℝ) ^ k) / (Nat.totient q : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hTerm2 := mul_le_mul_of_nonneg_left hCS3 hPhiNn
  linarith [hFirstSplit, hCS1, hTerm2]




def buchstabAlpha (z₂ z₁ : ℝ) (d : ℕ) : ℝ :=
  if 1 ≤ d ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁ then
    (ArithmeticFunction.moebius d : ℝ)
  else 0

lemma abs_buchstabAlpha_le_one (z₂ z₁ : ℝ) (d : ℕ) : |buchstabAlpha z₂ z₁ d| ≤ 1 := by
  dsimp [buchstabAlpha]
  split_ifs
  · have h1 : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    exact_mod_cast h1
  · norm_num


private lemma buchstab_one_step_ge {z₂ w : ℝ} (hw : z₂ < w) {m : ℕ} (hm : 1 ≤ m) :
    (if IsRoughGe w m then (1 : ℝ) else 0) =
      (if IsRoughGt z₂ m then (1 : ℝ) else 0) -
        ∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < w),
          if IsRoughGe (p : ℝ) (m / p) then (1 : ℝ) else 0 := by
  have hm0 : m ≠ 0 := by omega
  by_cases hgt : IsRoughGt z₂ m
  · simp only [hgt, ite_true]
    let S := m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < w)
    by_cases hS : S.Nonempty
    · have hNotGe : ¬ IsRoughGe w m := by
        obtain ⟨p, hp⟩ := hS
        obtain ⟨hpf, _, hpw⟩ := Finset.mem_filter.mp hp
        intro hge
        exact not_lt.mpr (hge p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf)) hpw
      simp only [hNotGe, ite_false]
      let p₀ := S.min' hS
      have hp0Mem : p₀ ∈ S := Finset.min'_mem S hS
      have hp0Pr : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hp0Dvd : p₀ ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hSum1 : (∑ p ∈ S, if IsRoughGe (p : ℝ) (m / p) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single p₀]
        · have hge : IsRoughGe (p₀ : ℝ) (m / p₀) := by
            intro q hqPr hqDvd
            have hqDvdM : q ∣ m := hqDvd.trans (Nat.div_dvd_of_dvd hp0Dvd)
            have hqGtZ2 : z₂ < (q : ℝ) := hgt q hqPr hqDvdM
            by_cases hqw : (q : ℝ) < w
            · have hqS : q ∈ S := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdM, hm0⟩, hqGtZ2, hqw⟩
              exact_mod_cast Finset.min'_le S q hqS
            · have hp0w : (p₀ : ℝ) < w := (Finset.mem_filter.mp hp0Mem).2.2
              linarith
          simp [hge]
        · intro p hp hne
          have hlt : p₀ < p := lt_of_le_of_ne (Finset.min'_le S p hp) hne.symm
          have hpPr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hpDvd : p ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hNotGeP : ¬ IsRoughGe (p : ℝ) (m / p) := by
            intro hge
            have hcop : Nat.Coprime p₀ p := (Nat.coprime_primes hp0Pr hpPr).mpr hlt.ne
            have hp0DvdDiv : p₀ ∣ m / p := by
              have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpDvd
              exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hp0Dvd)
            have := hge p₀ hp0Pr hp0DvdDiv
            have : (p₀ : ℝ) < (p : ℝ) := by exact_mod_cast hlt
            linarith
          simp [hNotGeP]
        · intro hnot; exact absurd hp0Mem hnot
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hGe : IsRoughGe w m := by
        intro q hqPr hqDvd
        by_contra! hlt
        have hqS : q ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvd, hm0⟩, hgt q hqPr hqDvd, hlt⟩
        rw [hS] at hqS; exact Finset.notMem_empty _ hqS
      simp [S, hS, hGe]
  · have hNotGe : ¬ IsRoughGe w m := fun hge =>
      hgt fun q hqPr hqDvd => lt_of_lt_of_le hw (hge q hqPr hqDvd)
    simp only [hgt, hNotGe, ite_false]
    have hEx : ∃ q, q.Prime ∧ q ∣ m ∧ (q : ℝ) ≤ z₂ := by
      by_contra hno; push Not at hno; exact hgt hno
    obtain ⟨q, hqPr, hqDvd, hqLe⟩ := hEx
    have hZero : (∑ p ∈ m.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < w),
        if IsRoughGe (p : ℝ) (m / p) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hpf, hpGt, _⟩ := Finset.mem_filter.mp hp
      have hpPr := Nat.prime_of_mem_primeFactors hpf
      have hpDvd := Nat.dvd_of_mem_primeFactors hpf
      have hqNe : q ≠ p := fun h => by subst h; linarith
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hqPr hpPr).mpr hqNe
      have hqDiv : q ∣ m / p := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hpDvd).symm ▸ hqDvd)
      have hNot : ¬ IsRoughGe (p : ℝ) (m / p) := fun hge => by
        have := hge q hqPr hqDiv; linarith
      simp [hNot]
    linarith


private lemma buchstab_one_step_gt {z₂ z₁ : ℝ} (hz : z₂ ≤ z₁) {n : ℕ} (hn : 1 ≤ n) :
    (if IsRoughGt z₁ n then (1 : ℝ) else 0) =
      (if IsRoughGt z₂ n then (1 : ℝ) else 0) -
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  by_cases hgt : IsRoughGt z₂ n
  · simp only [hgt, ite_true]
    let S := n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
    by_cases hS : S.Nonempty
    · have hNotGt : ¬ IsRoughGt z₁ n := by
        obtain ⟨p, hp⟩ := hS
        obtain ⟨hpf, _, hpz⟩ := Finset.mem_filter.mp hp
        intro h1
        exact not_le.mpr (h1 p (Nat.prime_of_mem_primeFactors hpf) (Nat.dvd_of_mem_primeFactors hpf)) hpz
      simp only [hNotGt, ite_false]
      let p₀ := S.min' hS
      have hp0Mem : p₀ ∈ S := Finset.min'_mem S hS
      have hp0Pr : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hp0Dvd : p₀ ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp0Mem).1
      have hSum1 : (∑ p ∈ S, if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single p₀]
        · have hge : IsRoughGe (p₀ : ℝ) (n / p₀) := by
            intro q hqPr hqDvd
            have hqDvdN : q ∣ n := hqDvd.trans (Nat.div_dvd_of_dvd hp0Dvd)
            have hqGtZ2 : z₂ < (q : ℝ) := hgt q hqPr hqDvdN
            by_cases hqz : (q : ℝ) ≤ z₁
            · have hqS : q ∈ S := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvdN, hn0⟩, hqGtZ2, hqz⟩
              exact_mod_cast Finset.min'_le S q hqS
            · have hp0z : (p₀ : ℝ) ≤ z₁ := (Finset.mem_filter.mp hp0Mem).2.2
              linarith
          simp [hge]
        · intro p hp hne
          have hlt : p₀ < p := lt_of_le_of_ne (Finset.min'_le S p hp) hne.symm
          have hpPr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hpDvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hNotGeP : ¬ IsRoughGe (p : ℝ) (n / p) := by
            intro hge
            have hcop : Nat.Coprime p₀ p := (Nat.coprime_primes hp0Pr hpPr).mpr hlt.ne
            have hp0DvdDiv : p₀ ∣ n / p := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hpDvd).symm ▸ hp0Dvd)
            have := hge p₀ hp0Pr hp0DvdDiv
            have : (p₀ : ℝ) < (p : ℝ) := by exact_mod_cast hlt
            linarith
          simp [hNotGeP]
        · intro hnot; exact absurd hp0Mem hnot
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hGt1 : IsRoughGt z₁ n := by
        intro q hqPr hqDvd
        by_contra! hle
        have hqS : q ∈ S := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hqPr, hqDvd, hn0⟩, hgt q hqPr hqDvd, hle⟩
        rw [hS] at hqS; exact Finset.notMem_empty _ hqS
      simp [S, hS, hGt1]
  · have hNotGt : ¬ IsRoughGt z₁ n := fun h1 =>
      hgt fun q hqPr hqDvd => lt_of_le_of_lt hz (h1 q hqPr hqDvd)
    simp only [hgt, hNotGt, ite_false]
    have hEx : ∃ q, q.Prime ∧ q ∣ n ∧ (q : ℝ) ≤ z₂ := by
      by_contra hno; push Not at hno; exact hgt hno
    obtain ⟨q, hqPr, hqDvd, hqLe⟩ := hEx
    have hZero : (∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hpf, hpGt, _⟩ := Finset.mem_filter.mp hp
      have hpPr := Nat.prime_of_mem_primeFactors hpf
      have hpDvd := Nat.dvd_of_mem_primeFactors hpf
      have hqNe : q ≠ p := fun h => by subst h; linarith
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hqPr hpPr).mpr hqNe
      have hqDiv : q ∣ n / p := hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hpDvd).symm ▸ hqDvd)
      have hNot : ¬ IsRoughGe (p : ℝ) (n / p) := fun hge => by
        have := hge q hqPr hqDiv; linarith
      simp [hNot]
    linarith






theorem buchstab_truncation {z₂ z₁ y : ℝ} (hz : z₂ ≤ z₁) (hy : 1 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    (if IsRoughGt z₁ n then (1 : ℝ) else 0) =
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        buchstabAlpha z₂ z₁ d * (if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0)) -
      (∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ∑ d ∈ (n / p).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          buchstabAlpha z₂ z₁ d * (if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0)) := by
  have hn0 : n ≠ 0 := by omega
  let Dset : ℕ → Finset ℕ := fun r =>
    n.divisors.filter (fun d : ℕ =>
      Squarefree d ∧ d.primeFactors.card = r ∧ (d : ℝ) ≤ y ∧
      ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
  let T : ℕ → ℝ := fun r =>
    ∑ d ∈ Dset r, if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0
  let U : ℕ → ℝ := fun r =>
    if r = 0 then (if IsRoughGt z₁ n then (1 : ℝ) else 0)
    else ∑ d ∈ Dset r, if IsRoughGe (d.minFac : ℝ) (n / d) then (1 : ℝ) else 0
  let V : ℕ → ℝ := fun r =>
    ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
      ∑ d ∈ (n / p).divisors.filter (fun d : ℕ =>
        Squarefree d ∧ d.primeFactors.card = r ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧
        IsRoughGt (p : ℝ) d ∧ ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁),
        if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0

  have hStep0 : T 0 - U 0 = U 1 + V 0 := by
    have hD0 : Dset 0 = {1} := by
      ext d; simp only [Dset, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hsq, hcard, _, _⟩
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hn0 hdvd
        have hpfEmpty : d.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
        by_contra hne1
        have hp := Nat.minFac_prime hne1
        have hmem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd d, hd0⟩
        rw [hpfEmpty] at hmem; exact Finset.notMem_empty _ hmem
      · rintro rfl; exact ⟨⟨one_dvd n, hn0⟩, squarefree_one, by simp, by simpa using hy, by simp⟩
    have hD1 : Dset 1 = n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁ ∧ (p : ℝ) ≤ y) := by
      ext d; simp only [Dset, Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hsq, hcard, hdy, hall⟩
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hn0 hdvd
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
        have hpMem : p ∈ d.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpMem
        have hdEqP : d = p := by
          have hprod := Nat.prod_primeFactors_of_squarefree hsq
          rw [hp, Finset.prod_singleton] at hprod; exact hprod.symm
        subst hdEqP
        exact ⟨⟨hpPr, hdvd, hn0⟩, (hall d (Nat.mem_primeFactors.mp hpMem)).1, (hall d (Nat.mem_primeFactors.mp hpMem)).2, hdy⟩
      · rintro ⟨⟨hpr, hdvd, _⟩, hgt, hle, hdy⟩
        refine ⟨⟨hdvd, hn0⟩, hpr.squarefree, ?_, hdy, ?_⟩
        · rw [hpr.primeFactors]; simp
        · intro q hq
          have hqd : q = d := (Nat.prime_dvd_prime_iff_eq hq.1 hpr).mp hq.2.1
          subst hqd; exact ⟨hgt, hle⟩
    have hT0 : T 0 = if IsRoughGt z₂ n then (1 : ℝ) else 0 := by
      dsimp [T]; rw [hD0, Finset.sum_singleton, Nat.div_one]
    have hU0 : U 0 = if IsRoughGt z₁ n then (1 : ℝ) else 0 := by simp [U]
    have hU1 : U 1 = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        if (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0 := by
      dsimp [U]
      rw [hD1,
        ← Finset.sum_filter (f := fun p : ℕ => if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0)]
      refine Finset.sum_congr (by ext p; simp only [Finset.mem_filter]; tauto) fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [hpr.minFac_eq]
    have hV0 : V 0 = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        if ¬ (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0 := by
      dsimp [V]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpDvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hnp0 : n / p ≠ 0 := by
        have := Nat.mul_div_cancel' hpDvd; intro h; rw [h, mul_zero] at this; exact hn0 this.symm
      by_cases hpy : (p : ℝ) ≤ y
      · simp only [hpy, not_true_eq_false, ite_false]
        refine Finset.sum_eq_zero fun d hd => ?_
        obtain ⟨hdDiv, hsq, hcard, hdy, hlt, _, _⟩ := Finset.mem_filter.mp hd
        have hd0 : d ≠ 0 := fun hd0 => by
          have hdvd := (Nat.mem_divisors.mp hdDiv).1
          rw [hd0, zero_dvd_iff] at hdvd; exact hnp0 hdvd
        have hd1 : d = 1 := by
          by_contra hne1
          have hmem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd d, hd0⟩
          rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty _ hmem
        subst hd1; simp at hlt; linarith
      · simp only [hpy, not_false_eq_true, ite_true]
        have hFilt1 : (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ d.primeFactors.card = 0 ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧
            IsRoughGt (p : ℝ) d ∧ ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁) = {1} := by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, _, hcard, _, _, _, _⟩
            have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd; exact hnp0 hdvd
            by_contra hne1
            have hmem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd d, hd0⟩
            rw [Finset.card_eq_zero.mp hcard] at hmem; exact Finset.notMem_empty _ hmem
          · rintro rfl
            refine ⟨⟨one_dvd _, hnp0⟩, squarefree_one, by simp, hy, by simpa using lt_of_not_ge hpy, ?_, by simp⟩
            intro q hqPr hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hqPr.ne_one
        rw [hFilt1, Finset.sum_singleton, one_mul]
    rw [hT0, hU0, hU1, hV0, ← Finset.sum_add_distrib]
    have hComb : (∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
        ((if (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0) +
         (if ¬ (p : ℝ) ≤ y then (if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0) else 0))) =
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          if IsRoughGe (p : ℝ) (n / p) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => by by_cases h : (p : ℝ) ≤ y <;> simp [h]
    rw [hComb]
    linarith [buchstab_one_step_gt hz hn]

  have hStepR : ∀ r : ℕ, 1 ≤ r → T r - U r = U (r + 1) + V r := by
    intro r hr
    have hSub : T r - U r = ∑ d ∈ Dset r,
        ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0 := by
      dsimp [T, U]
      simp only [show r ≠ 0 by omega, ite_false, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hdDiv, _hsq, hcard, _hdy, hall⟩ := Finset.mem_filter.mp hd
      have hdDvd : d ∣ n := (Nat.mem_divisors.mp hdDiv).1
      have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvd; exact hn0 hdDvd
      have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
      have hminMem : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hdNe1, Nat.minFac_dvd d, hd0⟩
      have hminGt : z₂ < (d.minFac : ℝ) := (hall d.minFac hminMem).1
      have hnd1 : 1 ≤ n / d := Nat.pos_of_ne_zero fun h => by
        have := Nat.mul_div_cancel' hdDvd; rw [h, mul_zero] at this; exact hn0 this.symm
      have h1 := buchstab_one_step_ge hminGt hnd1
      have hDivEq : ∀ p : ℕ, (n / d) / p = n / (d * p) := fun p => Nat.div_div_eq_div_mul n d p
      simp_rw [hDivEq] at h1
      linarith

    have hSplitY :
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) =
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) +
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hU : (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ)) =
          (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y) ∪
          (n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2, h3⟩; rcases le_or_gt ((d : ℝ) * (p : ℝ)) y with hle | hgt
          · left; exact ⟨h1, h2, h3, hle⟩
          · right; exact ⟨h1, h2, h3, hgt⟩
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
      have hDisj : Disjoint
          ((n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y))
          ((n / d).primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ))) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1.2.2 h2.2.2
      rw [hU, Finset.sum_union hDisj]

    have hPartA :
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) = U (r + 1) := by
      dsimp [U]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_
      · rintro ⟨d, p⟩ hdp
        obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hdp
        obtain ⟨hdDiv, hsq, hcard, _hdy, hall⟩ := Finset.mem_filter.mp hd
        obtain ⟨hpf, hpGt, hpLtMin, hdpy⟩ := Finset.mem_filter.mp hp
        have hdDvd : d ∣ n := (Nat.mem_divisors.mp hdDiv).1
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvd; exact hn0 hdDvd
        have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpDvdNd : p ∣ n / d := Nat.dvd_of_mem_primeFactors hpf
        have hdpDvd : d * p ∣ n := by
          obtain ⟨k, hk⟩ := hpDvdNd
          exact ⟨k, by have := Nat.mul_div_cancel' hdDvd; rw [hk] at this; linarith⟩
        have hpLtN : p < d.minFac := by exact_mod_cast hpLtMin
        have hNotDvd : ¬ p ∣ d := fun h => not_lt.mpr (Nat.minFac_le_of_dvd hpPr.two_le h) hpLtN
        have hcop : Nat.Coprime d p := (hpPr.coprime_iff_not_dvd.mpr hNotDvd).symm
        have hsqDP : Squarefree (d * p) := (Nat.squarefree_mul hcop).mpr ⟨hsq, hpPr.squarefree⟩
        have hpfDP : (d * p).primeFactors = insert p d.primeFactors := by
          rw [Nat.primeFactors_mul hd0 hpPr.ne_zero, hpPr.primeFactors, Finset.union_comm, Finset.singleton_union]
        have hpNotIn : p ∉ d.primeFactors := fun h => hNotDvd (Nat.dvd_of_mem_primeFactors h)
        have hcardDP : (d * p).primeFactors.card = r + 1 := by
          rw [hpfDP, Finset.card_insert_of_notMem hpNotIn, hcard]
        have hminZ1 : (d.minFac : ℝ) ≤ z₁ :=
          (hall d.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hdNe1, Nat.minFac_dvd d, hd0⟩)).2
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdpDvd, hn0⟩, hsqDP, hcardDP,
          by simpa [Nat.cast_mul] using hdpy, ?_⟩
        intro q hq
        rw [hpfDP, Finset.mem_insert] at hq
        rcases hq with rfl | hqD
        · exact ⟨hpGt, le_of_lt (lt_of_lt_of_le hpLtMin hminZ1)⟩
        · exact hall q hqD
      · rintro ⟨d₁, p₁⟩ h1 ⟨d₂, p₂⟩ h2 heq
        dsimp only at heq
        have hMinEq : ∀ (d p : ℕ), ⟨d, p⟩ ∈ (Dset r).sigma (fun d => (n / d).primeFactors.filter
            (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y)) →
            (d * p).minFac = p := by
          intro d p hmem
          obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hmem
          obtain ⟨hdDiv, _, hcard, _, _⟩ := Finset.mem_filter.mp hd
          obtain ⟨hpf, _, hpLtMin, _⟩ := Finset.mem_filter.mp hp
          have hd0 : d ≠ 0 := fun h => by
            have hdvd := (Nat.mem_divisors.mp hdDiv).1
            dsimp only at hdvd; rw [h, zero_dvd_iff] at hdvd; exact hn0 hdvd
          have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
          have hpLtN : p < d.minFac := by exact_mod_cast hpLtMin
          have h1le : (d * p).minFac ≤ p := Nat.minFac_le_of_dvd hpPr.two_le (dvd_mul_left p d)
          have hdpNe1 : d * p ≠ 1 := fun h => hpPr.ne_one (Nat.eq_one_of_mul_eq_one_left h)
          have h2le : p ≤ (d * p).minFac := by
            have hprM := Nat.minFac_prime hdpNe1
            have hdvdM := Nat.minFac_dvd (d * p)
            rcases hprM.dvd_mul.mp hdvdM with hdd | hdp
            · exact le_of_lt (lt_of_lt_of_le hpLtN (Nat.minFac_le_of_dvd hprM.two_le hdd))
            · exact ((Nat.prime_dvd_prime_iff_eq hprM hpPr).mp hdp).symm.le
          omega
        have hpEq : p₁ = p₂ := by rw [← hMinEq d₁ p₁ h1, ← hMinEq d₂ p₂ h2, heq]
        subst hpEq
        have hp0 : 0 < p₁ := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).1).pos
        have hdEq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hp0 heq
        subst hdEq; rfl
      · intro d' hd'
        obtain ⟨hd'Div, hsq', hcard', hd'y, hall'⟩ := Finset.mem_filter.mp hd'
        have hd'Dvd : d' ∣ n := (Nat.mem_divisors.mp hd'Div).1
        have hd'0 : d' ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd'Dvd; exact hn0 hd'Dvd
        have hd'Ne1 : d' ≠ 1 := fun h => by subst h; simp at hcard'
        let p := d'.minFac
        let d := d' / p
        have hpPr : p.Prime := Nat.minFac_prime hd'Ne1
        have hpDvd : p ∣ d' := Nat.minFac_dvd d'
        have hmul : d * p = d' := Nat.div_mul_cancel hpDvd
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact hd'0 hmul.symm
        have hNotDvd : ¬ p ∣ d := by
          intro h
          have hpp : p * p ∣ d' := by rw [← hmul]; exact mul_dvd_mul_right h p
          exact hpPr.ne_one (Nat.isUnit_iff.mp (hsq' p hpp))
        have hcop : Nat.Coprime d p := (hpPr.coprime_iff_not_dvd.mpr hNotDvd).symm
        have hsqD : Squarefree d := (Nat.squarefree_mul hcop).mp (hmul.symm ▸ hsq') |>.1
        have hpfEq : d'.primeFactors = insert p d.primeFactors := by
          rw [← hmul, Nat.primeFactors_mul hd0 hpPr.ne_zero, hpPr.primeFactors, Finset.union_comm, Finset.singleton_union]
        have hpNotIn : p ∉ d.primeFactors := fun h => hNotDvd (Nat.dvd_of_mem_primeFactors h)
        have hcardD : d.primeFactors.card = r := by
          rw [hpfEq, Finset.card_insert_of_notMem hpNotIn] at hcard'; omega
        have hdNe1 : d ≠ 1 := fun h => by rw [h] at hcardD; simp at hcardD; omega
        have hpLtMin : p < d.minFac := by
          have hminPr := Nat.minFac_prime hdNe1
          have hminDvd : d.minFac ∣ d' := (Nat.minFac_dvd d).trans ⟨p, hmul.symm⟩
          have hle : p ≤ d.minFac := Nat.minFac_le_of_dvd hminPr.two_le hminDvd
          have hne : p ≠ d.minFac := fun h => hNotDvd (h ▸ Nat.minFac_dvd d)
          omega
        have hdd' : d ∣ d' := ⟨p, hmul.symm⟩
        have hdDvdN : d ∣ n := hdd'.trans hd'Dvd
        have hpDvdNd : p ∣ n / d := by
          obtain ⟨k, hk⟩ := hd'Dvd
          exact ⟨k, by
            have h1 : d * (n / d) = n := Nat.mul_div_cancel' hdDvdN
            have h2 : d * (p * k) = n := by rw [← mul_assoc, hmul]; exact hk.symm
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (h1.trans h2.symm)⟩
        have hnd0 : n / d ≠ 0 := fun h => by
          have := Nat.mul_div_cancel' hdDvdN; rw [h, mul_zero] at this; exact hn0 this.symm
        have hdMem : d ∈ Dset r := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdN, hn0⟩, hsqD, hcardD, ?_, ?_⟩
          · have hdLeD' : (d : ℝ) ≤ (d' : ℝ) := by
              have : d ≤ d' := Nat.div_le_self d' p; exact_mod_cast this
            exact hdLeD'.trans hd'y
          · intro q hq; exact hall' q (by rw [hpfEq]; exact Finset.mem_insert_of_mem hq)
        have hpMem : p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ (d : ℝ) * (p : ℝ) ≤ y) := by
          refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpDvdNd, hnd0⟩,
            (hall' p (by rw [hpfEq]; exact Finset.mem_insert_self _ _)).1,
            by exact_mod_cast hpLtMin, by rw [← Nat.cast_mul, hmul]; exact hd'y⟩
        exact ⟨⟨d, p⟩, Finset.mem_sigma.mpr ⟨hdMem, hpMem⟩, hmul⟩
      · rintro ⟨d, p⟩ hdp
        obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hdp
        obtain ⟨hdDiv, _, _, _, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨hpf, _, hpLtMin, _⟩ := Finset.mem_filter.mp hp
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpLtN : p < d.minFac := by exact_mod_cast hpLtMin
        have hdpNe1 : d * p ≠ 1 := fun h => hpPr.ne_one (Nat.eq_one_of_mul_eq_one_left h)
        have hmin : (d * p).minFac = p := by
          have h1le : (d * p).minFac ≤ p := Nat.minFac_le_of_dvd hpPr.two_le (dvd_mul_left p d)
          have h2le : p ≤ (d * p).minFac := by
            have hprM := Nat.minFac_prime hdpNe1
            rcases hprM.dvd_mul.mp (Nat.minFac_dvd (d * p)) with hdd | hdp'
            · exact le_of_lt (lt_of_lt_of_le hpLtN (Nat.minFac_le_of_dvd hprM.two_le hdd))
            · exact ((Nat.prime_dvd_prime_iff_eq hprM hpPr).mp hdp').symm.le
          omega
        rw [hmin]

    have hPartB :
        (∑ d ∈ Dset r, ∑ p ∈ (n / d).primeFactors.filter (fun p : ℕ =>
            z₂ < (p : ℝ) ∧ (p : ℝ) < (d.minFac : ℝ) ∧ y < (d : ℝ) * (p : ℝ)),
          if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) = V r := by
      dsimp [V]
      rw [Finset.sum_sigma' (s := Dset r)
            (f := fun (d p : ℕ) => if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0),
          Finset.sum_sigma' (s := n.primeFactors.filter (fun p : ℕ => z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁))
            (f := fun (p d : ℕ) => if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0)]
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨d, p⟩ hdp
        obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hdp
        obtain ⟨hdDiv, hsq, hcard, hdy, hall⟩ := Finset.mem_filter.mp hd
        obtain ⟨hpf, hpGt, hpLtMin, hdpy⟩ := Finset.mem_filter.mp hp
        have hdDvd : d ∣ n := (Nat.mem_divisors.mp hdDiv).1
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvd; exact hn0 hdDvd
        have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpDvdNd : p ∣ n / d := Nat.dvd_of_mem_primeFactors hpf
        have hdpDvd : d * p ∣ n := by
          obtain ⟨k, hk⟩ := hpDvdNd
          exact ⟨k, by have := Nat.mul_div_cancel' hdDvd; rw [hk] at this; linarith⟩
        have hpDvdN : p ∣ n := (dvd_mul_left p d).trans hdpDvd
        have hdDvdNp : d ∣ n / p := by
          obtain ⟨k, hk⟩ := hdpDvd
          exact ⟨k, by
            have h1 := Nat.mul_div_cancel' hpDvdN
            have h2 : p * (d * k) = n := by rw [← mul_assoc, mul_comm p d]; exact hk.symm
            exact Nat.eq_of_mul_eq_mul_left hpPr.pos (h1.trans h2.symm)⟩
        have hnp0 : n / p ≠ 0 := fun h => by
          have := Nat.mul_div_cancel' hpDvdN; rw [h, mul_zero] at this; exact hn0 this.symm
        have hminZ1 : (d.minFac : ℝ) ≤ z₁ :=
          (hall d.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hdNe1, Nat.minFac_dvd d, hd0⟩)).2
        have hRoughP : IsRoughGt (p : ℝ) d := by
          intro q hqPr hqDvd
          have hle : (d.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hqPr.two_le hqDvd
          linarith
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpDvdN, hn0⟩, hpGt, le_of_lt (lt_of_lt_of_le hpLtMin hminZ1)⟩,
           Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdNp, hnp0⟩, hsq, hcard, hdy, hdpy, hRoughP, hall⟩⟩
      · rintro ⟨d₁, p₁⟩ _ ⟨d₂, p₂⟩ _ h
        injection h with hp hd
        dsimp only at hp hd
        subst hp; subst hd; rfl
      · rintro ⟨p, d⟩ hpd
        obtain ⟨hp, hd⟩ := Finset.mem_sigma.mp hpd
        obtain ⟨hpf, hpGt, _hpZ1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hdDiv, hsq, hcard, hdy, hdpy, hRoughP, hall⟩ := Finset.mem_filter.mp hd
        have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hpDvdN : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
        have hdDvdNp : d ∣ n / p := (Nat.mem_divisors.mp hdDiv).1
        have hdpDvd : d * p ∣ n := by
          obtain ⟨k, hk⟩ := hdDvdNp
          exact ⟨k, by have := Nat.mul_div_cancel' hpDvdN; rw [hk] at this; linarith⟩
        have hdDvdN : d ∣ n := (dvd_mul_right d p).trans hdpDvd
        have hd0 : d ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdDvdN; exact hn0 hdDvdN
        have hdNe1 : d ≠ 1 := fun h => by subst h; simp at hcard; omega
        have hpDvdNd : p ∣ n / d := by
          obtain ⟨k, hk⟩ := hdpDvd
          exact ⟨k, by
            have h1 := Nat.mul_div_cancel' hdDvdN
            have h2 : d * (p * k) = n := by rw [← mul_assoc]; exact hk.symm
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) (h1.trans h2.symm)⟩
        have hnd0 : n / d ≠ 0 := fun h => by
          have := Nat.mul_div_cancel' hdDvdN; rw [h, mul_zero] at this; exact hn0 this.symm
        have hpLtMin : (p : ℝ) < (d.minFac : ℝ) := hRoughP d.minFac (Nat.minFac_prime hdNe1) (Nat.minFac_dvd d)
        exact ⟨⟨d, p⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdDvdN, hn0⟩, hsq, hcard, hdy, hall⟩,
           Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hpDvdNd, hnd0⟩, hpGt, hpLtMin, hdpy⟩⟩, rfl⟩
    linarith [hSub, hSplitY, hPartA, hPartB]

  let R : ℕ := n.primeFactors.card
  have hUvan : U (R + 1) = 0 := by
    dsimp [U]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hdDiv, _, hcard, _, _⟩ := Finset.mem_filter.mp hd
    have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono (Nat.mem_divisors.mp hdDiv).1 hn0
    have hle : d.primeFactors.card ≤ R := Finset.card_le_card hsub
    omega
  have hTele : ∀ m : ℕ,
      (∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ r * (T r - V r)) = U 0 + (-1 : ℝ) ^ m * U (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      linarith [hStep0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsr := hStepR (k + 1) (by omega)
      rw [pow_succ]
      have hmul : (-1 : ℝ) ^ k * (T (k + 1) - U (k + 1)) = (-1 : ℝ) ^ k * (U (k + 1 + 1) + V (k + 1)) :=
        congrArg _ hsr
      linarith
  have hMain := hTele R
  rw [hUvan, mul_zero, add_zero] at hMain
  have hU0eq : U 0 = if IsRoughGt z₁ n then (1 : ℝ) else 0 := by simp [U]
  rw [← hU0eq, ← hMain, Finset.sum_congr rfl (fun r _ => mul_sub ((-1 : ℝ) ^ r) (T r) (V r)),
    Finset.sum_sub_distrib]

  have hMobSign : ∀ (d : ℕ), Squarefree d → (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
    intro d hsq
    have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsq
    have hcard : d.primeFactorsList.length = d.primeFactors.card := by
      have hnd : d.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList (Squarefree.ne_zero hsq)).mp hsq
      rw [← List.toFinset_card_of_nodup hnd, Nat.toFinset_factors]
    rw [h1, ArithmeticFunction.cardFactors_apply, hcard]; push_cast; rfl
  congr 1
  ·
    have hRHS : (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
          buchstabAlpha z₂ z₁ d * (if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0)) =
        ∑ d ∈ n.divisors.filter (fun d : ℕ =>
          Squarefree d ∧ (d : ℝ) ≤ y ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁),
          (-1 : ℝ) ^ d.primeFactors.card * (if IsRoughGt z₂ (n / d) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_subset (s₁ := n.divisors.filter (fun d : ℕ =>
          Squarefree d ∧ (d : ℝ) ≤ y ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁))
          (s₂ := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y))]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdDiv, hsq, _, hall⟩ := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
        have hba : buchstabAlpha z₂ z₁ d = (-1 : ℝ) ^ d.primeFactors.card := by
          dsimp [buchstabAlpha]; split_ifs with h'
          · exact hMobSign d hsq
          · exact absurd ⟨hd1, hall⟩ h'
        rw [hba]
      · intro d hd; obtain ⟨h1, _, h2, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      · intro d hd hnot
        obtain ⟨hdDiv, hdy⟩ := Finset.mem_filter.mp hd
        have hba : buchstabAlpha z₂ z₁ d = 0 := by
          dsimp [buchstabAlpha]; split_ifs with h1
          · have hNotSq : ¬ Squarefree d := fun hsq => hnot (Finset.mem_filter.mpr ⟨hdDiv, hsq, hdy, h1.2⟩)
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hNotSq]; rfl
          · rfl
        rw [hba, zero_mul]
    rw [hRHS]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (R + 1)) (g := fun d : ℕ => d.primeFactors.card)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [T]; rw [Finset.mul_sum]
      have hFiltEq : (n.divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ ∀ p ∈ d.primeFactors, z₂ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)).filter
            (fun d : ℕ => d.primeFactors.card = r) = Dset r := by
        ext d; simp only [Dset, Finset.mem_filter]; tauto
      rw [hFiltEq]
      refine Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2.2.1]
    · intro d hd
      have hsub : d.primeFactors ⊆ n.primeFactors :=
        Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hn0
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hsub))
  ·
    dsimp [V]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpDvd : p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hRHS2 : (∑ d ∈ (n / p).divisors.filter (fun d : ℕ =>
            (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d),
          buchstabAlpha z₂ z₁ d * (if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0)) =
        ∑ d ∈ (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧
            ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁),
          (-1 : ℝ) ^ d.primeFactors.card * (if IsRoughGe (p : ℝ) (n / (d * p)) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_subset (s₁ := (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧
            ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁))
          (s₂ := (n / p).divisors.filter (fun d : ℕ =>
            (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d))]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨_, hsq, _, _, _, hall⟩ := Finset.mem_filter.mp hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
        have hba : buchstabAlpha z₂ z₁ d = (-1 : ℝ) ^ d.primeFactors.card := by
          dsimp [buchstabAlpha]; split_ifs with h'
          · exact hMobSign d hsq
          · exact absurd ⟨hd1, hall⟩ h'
        rw [hba]
      · intro d hd; obtain ⟨h1, _, h2, h3, h4, _⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩
      · intro d hd hnot
        obtain ⟨hdDiv, h2, h3, h4⟩ := Finset.mem_filter.mp hd
        have hba : buchstabAlpha z₂ z₁ d = 0 := by
          dsimp [buchstabAlpha]; split_ifs with h1
          · have hNotSq : ¬ Squarefree d := fun hsq => hnot (Finset.mem_filter.mpr ⟨hdDiv, hsq, h2, h3, h4, h1.2⟩)
            rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hNotSq]; rfl
          · rfl
        rw [hba, zero_mul]
    rw [hRHS2]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (R + 1)) (g := fun d : ℕ => d.primeFactors.card)]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hFiltEq : ((n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧
            ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁)).filter
            (fun d : ℕ => d.primeFactors.card = r) =
          (n / p).divisors.filter (fun d : ℕ =>
            Squarefree d ∧ d.primeFactors.card = r ∧ (d : ℝ) ≤ y ∧ y < (d : ℝ) * (p : ℝ) ∧
            IsRoughGt (p : ℝ) d ∧ ∀ q ∈ d.primeFactors, z₂ < (q : ℝ) ∧ (q : ℝ) ≤ z₁) := by
        ext d; simp only [Finset.mem_filter]; tauto
      rw [hFiltEq]
      refine Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2.2.1]
    · intro d hd
      have hdDvdN : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1.trans (Nat.div_dvd_of_dvd hpDvd)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Nat.primeFactors_mono hdDvdN hn0)))




private lemma pow_self_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hStep : ((m + 1 : ℕ) : ℝ) ^ m ≤ Real.exp 1 * (m : ℝ) ^ m := by
        have h1 : (1 + (1 : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
          have hbase : 1 + (1 : ℝ) / (m : ℝ) ≤ Real.exp ((1 : ℝ) / (m : ℝ)) := by
            linarith [Real.add_one_le_exp ((1 : ℝ) / (m : ℝ))]
          calc
            (1 + (1 : ℝ) / (m : ℝ)) ^ m ≤ (Real.exp ((1 : ℝ) / (m : ℝ))) ^ m :=
              pow_le_pow_left₀ (by positivity) hbase m
            _ = Real.exp ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
            _ = Real.exp 1 := by rw [mul_one_div_cancel hmPos.ne']
        have hEq : ((m + 1 : ℕ) : ℝ) ^ m = (1 + (1 : ℝ) / (m : ℝ)) ^ m * (m : ℝ) ^ m := by
          rw [← mul_pow]; congr 1; push_cast; field_simp [hmPos.ne']
        rw [hEq]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      calc
        ((m + 1 : ℕ) : ℝ) ^ (m + 1)
            = ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ m := pow_succ' _ m
        _ ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hStep (by positivity)
        _ ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (Real.exp (m : ℝ) * (m.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le) (by positivity)
        _ = Real.exp ((m + 1 : ℕ) : ℝ) * (((m + 1).factorial : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.exp_add]
          ring


private lemma sum_powersetCard_prod_le {P : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    (k.factorial : ℝ) * (∑ E ∈ P.powersetCard k, ∏ p ∈ E, f p) ≤ (∑ p ∈ P, f p) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hStep : ((m + 1 : ℕ) : ℝ) * (∑ E ∈ P.powersetCard (m + 1), ∏ p ∈ E, f p) ≤
        (∑ p ∈ P, f p) * (∑ F ∈ P.powersetCard m, ∏ q ∈ F, f q) := by
      have hLHS : ((m + 1 : ℕ) : ℝ) * (∑ E ∈ P.powersetCard (m + 1), ∏ p ∈ E, f p) =
          ∑ E ∈ P.powersetCard (m + 1), ∑ p ∈ E, f p * ∏ q ∈ E.erase p, f q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E hE => ?_
        have hcard := (Finset.mem_powersetCard.mp hE).2
        have hEach : ∀ p ∈ E, f p * ∏ q ∈ E.erase p, f q = ∏ q ∈ E, f q :=
          fun p hp => Finset.mul_prod_erase E f hp
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hLHS, Finset.sum_mul]

      rw [Finset.sum_sigma' (s := P.powersetCard (m + 1)) (t := fun E => E)
        (f := fun E p => f p * ∏ q ∈ E.erase p, f q)]
      have hRHS : (∑ p ∈ P, f p * ∑ F ∈ P.powersetCard m, ∏ q ∈ F, f q) =
          ∑ x ∈ P ×ˢ P.powersetCard m, f x.1 * ∏ q ∈ x.2, f q := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      rw [hRHS]
      let emb : (Σ E : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun x => (x.2, x.1.erase x.2)
      let dom := (P.powersetCard (m + 1)).sigma (fun E => E)
      have hInj : Set.InjOn emb (dom : Set (Σ E : Finset ℕ, ℕ)) := by
        rintro ⟨E₁, p₁⟩ h1 ⟨E₂, p₂⟩ h2 heq
        dsimp [emb] at heq
        obtain ⟨hp, her⟩ := Prod.mk.inj heq
        subst hp
        have hp1 : p₁ ∈ E₁ := (Finset.mem_sigma.mp h1).2
        have hp2 : p₁ ∈ E₂ := (Finset.mem_sigma.mp h2).2
        have hE : E₁ = E₂ := by rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, her]
        subst hE; rfl
      have hSub : dom.image emb ⊆ P ×ˢ P.powersetCard m := by
        intro y hy
        obtain ⟨⟨E, p⟩, hEp, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hE, hpE⟩ := Finset.mem_sigma.mp hEp
        obtain ⟨hEP, hcardE⟩ := Finset.mem_powersetCard.mp hE
        exact Finset.mem_product.mpr ⟨hEP hpE, Finset.mem_powersetCard.mpr
          ⟨(Finset.erase_subset p E).trans hEP, by rw [Finset.card_erase_of_mem hpE, hcardE]; omega⟩⟩
      calc
        (∑ x ∈ dom, f x.2 * ∏ q ∈ x.1.erase x.2, f q)
            = ∑ y ∈ dom.image emb, f y.1 * ∏ q ∈ y.2, f q := by
              rw [Finset.sum_image hInj]
        _ ≤ ∑ y ∈ P ×ˢ P.powersetCard m, f y.1 * ∏ q ∈ y.2, f q :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub (fun y hy _ =>
            mul_nonneg (hf y.1 (Finset.mem_product.mp hy).1)
              (Finset.prod_nonneg fun q hq => hf q ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hy).2).1 hq)))
    calc
      ((m + 1).factorial : ℝ) * (∑ E ∈ P.powersetCard (m + 1), ∏ p ∈ E, f p)
          = (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * (∑ E ∈ P.powersetCard (m + 1), ∏ p ∈ E, f p)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (m.factorial : ℝ) * ((∑ p ∈ P, f p) * (∑ F ∈ P.powersetCard m, ∏ q ∈ F, f q)) :=
        mul_le_mul_of_nonneg_left hStep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, f p) * ((m.factorial : ℝ) * (∑ F ∈ P.powersetCard m, ∏ q ∈ F, f q)) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ m :=
        mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ p ∈ P, f p) ^ (m + 1) := (pow_succ' _ m).symm


private lemma brun_tail_error_le {P : Finset ℕ} {ω : ℕ → ℝ} {κ M_mert C_mert x : ℝ} {r : ℕ}
    (hκ : 1 ≤ κ) (hCmertPos : 0 < C_mert) (hLogXpos : 0 < Real.log x)
    (hLL20 : 20 ≤ Real.log (Real.log x))
    (hBig : 100 * Real.exp 5 * κ * (|M_mert| + C_mert + 2) ≤ Real.log (Real.log x))
    (hrLo : (Real.log (Real.log x)) ^ 2 / 3 ≤ (r + 1 : ℝ))
    (hfNn : ∀ p ∈ P, 0 ≤ ω p / (p : ℝ))
    (hSωLe : (∑ p ∈ P, ω p / (p : ℝ)) ≤ κ * (Real.log (Real.log x) + |M_mert| + C_mert + 2)) :
    |∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))| ≤
      2 * (Real.log x) ^ (-Real.log (Real.log x)) := by
  have hLLpos : 0 < Real.log (Real.log x) := by linarith
  let S_ω : ℝ := ∑ p ∈ P, ω p / (p : ℝ)
  have hTailLe : |∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))| ≤
      ∑ k ∈ Finset.Icc (r + 1) P.card, (Real.exp 1 * S_ω / (k : ℝ)) ^ k := by
    calc
      _ ≤ ∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), |(-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), ∏ p ∈ E, (ω p / (p : ℝ)) := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Finset.prod_nonneg fun p hp => hfNn p (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 hp))]
      _ = ∑ k ∈ Finset.Icc (r + 1) P.card, ∑ E ∈ P.powersetCard k, ∏ p ∈ E, (ω p / (p : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (r + 1) P.card) (g := Finset.card)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkGt : ¬ k ≤ r := by have := (Finset.mem_Icc.mp hk).1; omega
          have hEq : (P.powerset.filter (fun E => ¬ E.card ≤ r)).filter (fun E => E.card = k) =
              P.powersetCard k := by
            ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hkGt⟩, h2⟩
          rw [hEq]
        · intro E hE
          obtain ⟨hEP, hnot⟩ := Finset.mem_filter.mp hE
          exact Finset.mem_Icc.mpr ⟨by omega, Finset.card_le_card (Finset.mem_powerset.mp hEP)⟩
      _ ≤ ∑ k ∈ Finset.Icc (r + 1) P.card, (Real.exp 1 * S_ω / (k : ℝ)) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hfacPos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have h1 := sum_powersetCard_prod_le hfNn k
        have h2 := pow_self_le_exp_mul_factorial k
        have h3 : (∑ E ∈ P.powersetCard k, ∏ p ∈ E, (ω p / (p : ℝ))) ≤ S_ω ^ k / (k.factorial : ℝ) :=
          (le_div_iff₀' hfacPos).mpr h1
        have h4 : S_ω ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * S_ω / (k : ℝ)) ^ k := by
          rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfacPos (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg (Finset.sum_nonneg hfNn) k)
          linarith [show S_ω ^ k * (Real.exp (k : ℝ) * (k.factorial : ℝ)) =
            Real.exp (k : ℝ) * S_ω ^ k * (k.factorial : ℝ) by ring]
        exact h3.trans h4
  have hRatio : ∀ k ∈ Finset.Icc (r + 1) P.card, Real.exp 1 * S_ω / (k : ℝ) ≤ Real.exp (-4) := by
    intro k hk
    have hkGe : (r + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkPos : (0 : ℝ) < (k : ℝ) := by linarith [hrLo, hLL20]
    rw [div_le_iff₀ hkPos]
    have hS2 : S_ω ≤ κ * (|M_mert| + C_mert + 2) * Real.log (Real.log x) := by
      have h1 : Real.log (Real.log x) + |M_mert| + C_mert + 2 ≤ (|M_mert| + C_mert + 2) * Real.log (Real.log x) := by
        have hMnn : 0 ≤ |M_mert| := abs_nonneg _
        nlinarith [hLL20, hCmertPos, hMnn]
      exact hSωLe.trans (by nlinarith [h1, hκ])
    have hStep : Real.exp 1 * S_ω ≤ Real.exp (-4) * ((Real.log (Real.log x)) ^ 2 / 3) := by
      have hExp5 : Real.exp (-4) * Real.exp 5 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 : Real.exp 1 * S_ω ≤ Real.exp 1 * (κ * (|M_mert| + C_mert + 2) * Real.log (Real.log x)) :=
        mul_le_mul_of_nonneg_left hS2 (Real.exp_pos 1).le
      have h2 : 3 * Real.exp 5 * κ * (|M_mert| + C_mert + 2) ≤ Real.log (Real.log x) := by
        have hMnn : 0 ≤ |M_mert| := abs_nonneg _
        have he5 : 0 < Real.exp 5 := Real.exp_pos 5
        nlinarith [hBig, hκ, hMnn, hCmertPos, he5]
      have h3 : Real.exp 5 * κ * (|M_mert| + C_mert + 2) * Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2 / 3 := by
        nlinarith [h2, hLLpos]
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-4)).le
      have hEq : Real.exp (-4) * (Real.exp 5 * κ * (|M_mert| + C_mert + 2) * Real.log (Real.log x)) =
          Real.exp 1 * (κ * (|M_mert| + C_mert + 2) * Real.log (Real.log x)) := by
        calc
          _ = (Real.exp (-4) * Real.exp 5) * (κ * (|M_mert| + C_mert + 2) * Real.log (Real.log x)) := by ring
          _ = _ := by rw [hExp5]
      linarith [h1, h4, hEq]
    have hGe2 : Real.exp (-4) * ((Real.log (Real.log x)) ^ 2 / 3) ≤ Real.exp (-4) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left (hrLo.trans hkGe) (Real.exp_pos (-4)).le
    exact hStep.trans hGe2
  have hGeom : (∑ k ∈ Finset.Icc (r + 1) P.card, (Real.exp (-4)) ^ k) ≤ 2 * (Real.exp (-4)) ^ (r + 1) := by
    have he4lt : Real.exp (-4) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h1 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h1
      simpa [one_div] using h2
    have hSub : ∀ N : ℕ, (∑ j ∈ Finset.range N, (Real.exp (-4)) ^ j) ≤ 2 := by
      intro N
      have hpos : 0 < 1 - Real.exp (-4) := by linarith
      have h1 := geom_sum_eq (ne_of_lt (by linarith : Real.exp (-4) < 1)) N
      have h2 : (Real.exp (-4) ^ N - 1) / (Real.exp (-4) - 1) = (1 - Real.exp (-4) ^ N) / (1 - Real.exp (-4)) := by
        have hne : Real.exp (-4) - 1 ≠ 0 := by linarith
        have hne' : 1 - Real.exp (-4) ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1, h2, div_le_iff₀ hpos]
      have hnn : 0 ≤ (Real.exp (-4)) ^ N := by positivity
      linarith
    by_cases hle : r + 1 ≤ P.card
    · have hShift : (∑ k ∈ Finset.Icc (r + 1) P.card, (Real.exp (-4)) ^ k) =
          (Real.exp (-4)) ^ (r + 1) * ∑ j ∈ Finset.range (P.card + 1 - (r + 1)), (Real.exp (-4)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (r + 1)) ?_ ?_ ?_ ?_
        · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ h1 k₂ h2 heq
          have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
        · intro j hj
          have hjLt := Finset.mem_range.mp hj
          exact ⟨j + (r + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have h1 := (Finset.mem_Icc.mp hk).1
          rw [← pow_add]; congr 1; omega
      rw [hShift]
      calc
        (Real.exp (-4)) ^ (r + 1) * ∑ j ∈ Finset.range (P.card + 1 - (r + 1)), (Real.exp (-4)) ^ j
            ≤ (Real.exp (-4)) ^ (r + 1) * 2 := mul_le_mul_of_nonneg_left (hSub _) (by positivity)
        _ = 2 * (Real.exp (-4)) ^ (r + 1) := by ring
    · have hEmpty : Finset.Icc (r + 1) P.card = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmpty]; simp; positivity
  have hExpFin : (Real.exp (-4)) ^ (r + 1) ≤ (Real.log x) ^ (-Real.log (Real.log x)) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hLogXpos]
    refine Real.exp_le_exp.mpr ?_
    have : ((r + 1 : ℕ) : ℝ) = (r + 1 : ℝ) := by push_cast; ring
    rw [this]
    nlinarith [hrLo, hLL20]
  calc
    |∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))|
        ≤ ∑ k ∈ Finset.Icc (r + 1) P.card, (Real.exp 1 * S_ω / (k : ℝ)) ^ k := hTailLe
    _ ≤ ∑ k ∈ Finset.Icc (r + 1) P.card, (Real.exp (-4)) ^ k := by
      refine Finset.sum_le_sum fun k hk =>
        pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos 1).le (Finset.sum_nonneg hfNn)) (Nat.cast_nonneg _))
          (hRatio k hk) k
    _ ≤ 2 * (Real.exp (-4)) ^ (r + 1) := hGeom
    _ ≤ 2 * (Real.log x) ^ (-Real.log (Real.log x)) := mul_le_mul_of_nonneg_left hExpFin (by norm_num)







theorem brun_fundamental_lemma_main_error (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x z : ℝ), x₀ ≤ x → 2 ≤ z → z ≤ z0Param x →
        let m : ℕ := ⌊(Real.log (Real.log x)) ^ 2 / 4⌋₊
        ∀ r : ℕ, r = 2 * m ∨ r = 2 * m + 1 →
          (∀ d : ℕ, brunWeight z r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) ∧
          ∀ (ω : ℕ → ℝ), (ω 1 = 1) →
            (∀ a b : ℕ, Nat.Coprime a b → ω (a * b) = ω a * ω b) →
            (∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p ≤ κ) →
            |(∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) -
              ∏ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime, (1 - ω p / (p : ℝ))| ≤
              C * (Real.log x) ^ (-Real.log (Real.log x)) := by
  obtain ⟨M_mert, _γ, C_mert, hCmertPos, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  have hLLTend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  let hBoundConst : ℝ := 100 * Real.exp 5 * κ * (|M_mert| + C_mert + 2)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    ((hLLTend.eventually_ge_atTop (max 20 hBoundConst)).and (eventually_ge_atTop (100 : ℝ)))
  refine ⟨max 100 x₀, by linarith [le_max_left (100 : ℝ) x₀], 2, by norm_num, ?_⟩
  intro x z hx hz2 hzz0 m r hr
  obtain ⟨hLLbig, hx100⟩ := hx₀ x ((le_max_right 100 x₀).trans hx)
  have hxPos : 0 < x := by linarith
  have hLL20 : 20 ≤ Real.log (Real.log x) := (le_max_left _ _).trans hLLbig
  have hLLpos : 0 < Real.log (Real.log x) := by linarith
  have hLogXpos : 0 < Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have h2 := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log (Real.log x))
      rwa [Real.exp_log (Real.log_pos (by linarith))] at h2
    linarith [Real.exp_pos 1]
  have hLogXge2 : 2 ≤ Real.log x := by
    have h1 : Real.exp 1 ≤ Real.log x := by
      have h2 := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log (Real.log x))
      rwa [Real.exp_log hLogXpos] at h2
    linarith [Real.add_one_le_exp (1 : ℝ)]

  have hrLe : (r : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by
    have hmLe : (m : ℝ) ≤ (Real.log (Real.log x)) ^ 2 / 4 := Nat.floor_le (by positivity)
    rcases hr with rfl | rfl <;> push_cast <;> nlinarith [hmLe, hLL20]
  have hSupp : ∀ d : ℕ, brunWeight z r d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x := by
    intro d hd
    dsimp [brunWeight] at hd
    have hcond : Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z) ∧ d.primeFactors.card ≤ r := by
      by_contra hno
      rw [ite_eq_right (fun h => absurd h hno)] at hd
      exact hd rfl
    obtain ⟨hsq, hall, hcard⟩ := hcond
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
    refine ⟨hd1, ?_⟩
    have hdProd : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have hdLeZr : (d : ℝ) ≤ z ^ r := by
      calc
        (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := hdProd
        _ ≤ ∏ _p ∈ d.primeFactors, z := by
          have hStep : ∀ s : Finset ℕ, (∀ p ∈ s, (p : ℝ) ≤ z) → (∏ p ∈ s, (p : ℝ)) ≤ ∏ _p ∈ s, z := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.prod_insert hat]
              exact mul_le_mul (hs a (Finset.mem_insert_self _ _))
                (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
          exact hStep d.primeFactors hall
        _ = z ^ d.primeFactors.card := by simp
        _ ≤ z ^ r := pow_le_pow_right₀ (by linarith) hcard
    calc
      (d : ℝ) ≤ z ^ r := hdLeZr
      _ ≤ (z0Param x) ^ r := pow_le_pow_left₀ (by linarith) hzz0 r
      _ = x ^ ((r : ℝ) / (Real.log (Real.log x)) ^ 3) := by
        dsimp [z0Param]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxPos.le]
        congr 1; ring
      _ ≤ y0Param x := by
        dsimp [y0Param]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        rw [div_le_div_iff₀ (by positivity) hLLpos]
        have hEq : (Real.log (Real.log x)) ^ 3 = (Real.log (Real.log x)) ^ 2 * Real.log (Real.log x) := by ring
        rw [hEq]; nlinarith [hrLe, hLLpos]
  refine ⟨hSupp, ?_⟩

  intro ω hω1 hωMul hωBd
  let P : Finset ℕ := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  have hProdExp : (∏ p ∈ P, (1 - ω p / (p : ℝ))) =
      ∑ E ∈ P.powerset, (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by
    have h1 : ∀ p ∈ P, (1 - ω p / (p : ℝ)) = 1 + (-(ω p / (p : ℝ))) := fun _ _ => by ring
    rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun E _ => ?_
    have hNegProd : (∏ p ∈ E, (-(ω p / (p : ℝ)))) = (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by
      calc
        (∏ p ∈ E, (-(ω p / (p : ℝ)))) = ∏ p ∈ E, ((-1 : ℝ) * (ω p / (p : ℝ))) :=
          Finset.prod_congr rfl fun _ _ => by ring
        _ = (∏ _p ∈ E, (-1 : ℝ)) * ∏ p ∈ E, (ω p / (p : ℝ)) := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by simp
    exact hNegProd

  have hωProd : ∀ E ⊆ P, ω (∏ p ∈ E, p) / ((∏ p ∈ E, p : ℕ) : ℝ) = ∏ p ∈ E, (ω p / (p : ℝ)) := by
    intro E hEP
    induction E using Finset.induction_on with
    | empty => simp [hω1]
    | insert q t hqt ih =>
      rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
      have hqPr := (Finset.mem_filter.mp (hEP (Finset.mem_insert_self _ _))).2
      have htSub : t ⊆ P := (Finset.subset_insert q t).trans hEP
      have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hqPr (Finset.mem_filter.mp (htSub hp)).2).mpr (fun h => hqt (h ▸ hp))
      rw [hωMul q _ hcop, Nat.cast_mul, mul_div_mul_comm, ih htSub]
  have hBrunEq : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) =
      ∑ E ∈ P.powerset.filter (fun E => E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)) := by
    let Dsupp := (Finset.Icc 1 ⌊y0Param x⌋₊).filter (fun d : ℕ =>
      Squarefree d ∧ d.primeFactors.card ≤ r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z)
    have hSubEq : (∑ d ∈ Finset.Icc 1 ⌊y0Param x⌋₊, brunWeight z r d * (ω d / (d : ℝ))) =
        ∑ d ∈ Dsupp, (-1 : ℝ) ^ d.primeFactors.card * (ω d / (d : ℝ)) := by
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun d : ℕ => Squarefree d ∧ d.primeFactors.card ≤ r ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ z)
        (Finset.Icc 1 ⌊y0Param x⌋₊))]
      · refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdI, hsq, hcard, hall⟩ := Finset.mem_filter.mp hd
        have hmob : (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
          have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsq
          have hnd := (Nat.squarefree_iff_nodup_primeFactorsList (Squarefree.ne_zero hsq)).mp hsq
          have hc : d.primeFactorsList.length = d.primeFactors.card := by
            rw [← List.toFinset_card_of_nodup hnd, Nat.toFinset_factors]
          rw [h1, ArithmeticFunction.cardFactors_apply, hc]; push_cast; rfl
        dsimp [brunWeight]; split_ifs with h'
        · rw [hmob]
        · exact absurd ⟨hsq, hall, hcard⟩ h'
      · intro d hd hnot
        dsimp [brunWeight]; split_ifs with h'
        · exact absurd (Finset.mem_filter.mpr ⟨hd, h'.1, h'.2.2, h'.2.1⟩) hnot
        · simp
    rw [hSubEq]
    symm
    have hProdSq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert q t hqt ih =>
        rw [Finset.prod_insert hqt]
        have hqPr := hs q (Finset.mem_insert_self _ _)
        have htPr : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime q (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqPr (htPr p hp)).mpr (fun h => hqt (h ▸ hp))
        exact (Nat.squarefree_mul hcop).mpr ⟨hqPr.squarefree, ih htPr⟩
    refine Finset.sum_bij (fun E _ => ∏ p ∈ E, p) ?_ ?_ ?_ ?_
    · intro E hE
      obtain ⟨hEP, hcard⟩ := Finset.mem_filter.mp hE
      have hSubP : E ⊆ P := Finset.mem_powerset.mp hEP
      have hPr : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (hSubP hp)).2
      have hpf : (∏ p ∈ E, p).primeFactors = E := Nat.primeFactors_prod hPr
      have hsq : Squarefree (∏ p ∈ E, p) := hProdSq E hPr
      have hAllZ : ∀ p ∈ (∏ p ∈ E, p).primeFactors, (p : ℝ) ≤ z := by
        intro p hp; rw [hpf] at hp
        exact (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSubP hp)).1).2).trans (Nat.floor_le (by linarith))
      have hd1 : 1 ≤ ∏ p ∈ E, p := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
      have hnz : brunWeight z r (∏ p ∈ E, p) ≠ 0 := by
        dsimp [brunWeight]; split_ifs with h'
        · have h1 := ArithmeticFunction.moebius_apply_of_squarefree hsq
          rw [h1]; push_cast; exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
        · exact absurd ⟨hsq, hAllZ, by rwa [hpf]⟩ h'
      have hLeY0 : ∏ p ∈ E, p ≤ ⌊y0Param x⌋₊ := Nat.le_floor (hSupp _ hnz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hLeY0⟩, hsq, by rwa [hpf], hAllZ⟩
    · intro E₁ h1 E₂ h2 heq
      have hPr1 : ∀ p ∈ E₁, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 hp)).2
      have hPr2 : ∀ p ∈ E₂, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1 hp)).2
      have hpf1 := Nat.primeFactors_prod hPr1
      have hpf2 := Nat.primeFactors_prod hPr2
      rw [← hpf1, ← hpf2, heq]
    · intro d hd
      obtain ⟨_, hsq, hcard, hall⟩ := Finset.mem_filter.mp hd
      refine ⟨d.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩,
        Nat.prod_primeFactors_of_squarefree hsq⟩
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor (hall p hp)⟩, hpr⟩
    · intro E hE
      have hSubP : E ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
      have hPr : ∀ p ∈ E, p.Prime := fun p hp => (Finset.mem_filter.mp (hSubP hp)).2
      rw [Nat.primeFactors_prod hPr, hωProd E hSubP]

  rw [hBrunEq, hProdExp]
  have hDiff : (∑ E ∈ P.powerset.filter (fun E => E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))) -
      (∑ E ∈ P.powerset, (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))) =
      -(∑ E ∈ P.powerset.filter (fun E => ¬ E.card ≤ r), (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ))) := by
    have hSplit := Finset.sum_filter_add_sum_filter_not P.powerset (fun E => E.card ≤ r)
      (fun E => (-1 : ℝ) ^ E.card * ∏ p ∈ E, (ω p / (p : ℝ)))
    linarith
  rw [hDiff, abs_neg]

  have hfNn : ∀ p ∈ P, 0 ≤ ω p / (p : ℝ) := fun p hp =>
    div_nonneg (hωBd p (Finset.mem_filter.mp hp).2).1 (Nat.cast_nonneg _)
  let S_ω : ℝ := ∑ p ∈ P, ω p / (p : ℝ)
  have hSωLe : S_ω ≤ κ * (Real.log (Real.log x) + |M_mert| + C_mert + 2) := by
    have h1 : S_ω ≤ κ * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      dsimp [S_ω]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hle := (hωBd p (Finset.mem_filter.mp hp).2).2
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    have hM2 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log x) + |M_mert| + C_mert + 2 := by
      by_cases hfl3 : 3 ≤ ⌊z⌋₊
      · have hm := (hMert ⌊z⌋₊ hfl3).2.1
        have hEqSum : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) =
            ∑ p ∈ (Finset.Icc 2 ⌊z⌋₊).filter (fun p => Nat.Prime p), (1 : ℝ) / (p : ℝ) := rfl
        have hSub : |(∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (Real.log (Real.log (⌊z⌋₊ : ℝ)) + M_mert)| ≤
            C_mert / Real.log (⌊z⌋₊ : ℝ) := by
          convert hm using 2
          congr 1; exact Finset.sum_congr (by ext p; simp [P]) (fun _ _ => rfl)
        have hUp := (abs_sub_le_iff.mp hSub).1
        have hLogZge1 : 1 ≤ Real.log (⌊z⌋₊ : ℝ) := by
          have h1' : Real.exp 1 ≤ (⌊z⌋₊ : ℝ) := by
            have : (3 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hfl3
            linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h1'
          rwa [Real.log_exp] at this
        have hDivC : C_mert / Real.log (⌊z⌋₊ : ℝ) ≤ C_mert := div_le_self hCmertPos.le hLogZge1
        have hZleX : (⌊z⌋₊ : ℝ) ≤ x := by
          have hzz : z0Param x ≤ x := by
            dsimp [z0Param]
            have h1' : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ 1 := by
              rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) h1'
          exact ((Nat.floor_le (by linarith)).trans hzz0).trans hzz
        have hLLle : Real.log (Real.log (⌊z⌋₊ : ℝ)) ≤ Real.log (Real.log x) :=
          Real.log_le_log (by linarith) (Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊z⌋₊)) hZleX)
        have hMabs : M_mert ≤ |M_mert| := le_abs_self M_mert
        linarith
      · have hfl2 : ⌊z⌋₊ = 2 := by have : 2 ≤ ⌊z⌋₊ := Nat.le_floor hz2; omega
        have hP2 : P = {2} := by
          dsimp [P]; rw [hfl2]; ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, _⟩; omega
          · rintro rfl; exact ⟨⟨le_refl 2, le_refl 2⟩, Nat.prime_two⟩
        rw [hP2, Finset.sum_singleton]
        have : 0 ≤ |M_mert| := abs_nonneg _
        linarith [hCmertPos, hLLpos]
    exact h1.trans (mul_le_mul_of_nonneg_left hM2 (by linarith))
  have hrLo : (Real.log (Real.log x)) ^ 2 / 3 ≤ (r + 1 : ℝ) := by
    have hmGt : (Real.log (Real.log x)) ^ 2 / 4 - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Real.log (Real.log x)) ^ 2 / 4)]
    rcases hr with rfl | rfl <;> push_cast <;> nlinarith [hmGt, hLL20]
  exact brun_tail_error_le hκ hCmertPos hLogXpos hLL20 ((le_max_right _ _).trans hLLbig) hrLo hfNn hSωLe

end

end Conjectures.Goldbach.Maynard11over21

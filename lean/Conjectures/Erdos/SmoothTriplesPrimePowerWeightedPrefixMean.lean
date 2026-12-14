import Mathlib

open Finset

private theorem powerMeanSwap (H : ℕ) (f w : ℕ → ℝ) :
    (∑ n ∈ Icc 1 H, f n * ∑ d ∈ n.divisors, w d) =
      ∑ m ∈ Icc 1 H, ∑ d ∈ Icc 1 (H / m), f (d * m) * w d := by
  simp_rw [mul_sum]
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ) (Icc 1 H) (fun n => n.divisors)
      (fun n d => f n * w d),
    sum_sigma' (σ := fun _ : ℕ => ℕ) (Icc 1 H) (fun m => Icc 1 (H / m))
      (fun m d => f (d * m) * w d)]
  refine sum_bij' (fun x _ => ⟨x.1 / x.2, x.2⟩) (fun y _ => ⟨y.2 * y.1, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hx
    obtain ⟨hn, hd⟩ := mem_sigma.mp hx
    have hnH : n ≤ H := (mem_Icc.mp hn).2
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hm : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) hd0
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm, (Nat.div_le_self n d).trans hnH⟩,
      mem_Icc.mpr ⟨hd0, (Nat.le_div_iff_mul_le hm).mpr ?_⟩⟩
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).le.trans hnH
  · rintro ⟨m, d⟩ hy
    obtain ⟨hm, hd⟩ := mem_sigma.mp hy
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdm : 0 < d * m := Nat.mul_pos hd0 hm0
    have hle : d * m ≤ H := (Nat.le_div_iff_mul_le hm0).mp (mem_Icc.mp hd).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdm, hle⟩, Nat.mem_divisors.mpr ⟨dvd_mul_right d m, hdm.ne'⟩⟩
  · rintro ⟨n, d⟩ hx
    have hd : d ∣ n := Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2
    change (⟨d * (n / d), d⟩ : Σ _ : ℕ, ℕ) = ⟨n, d⟩
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨m, d⟩ hy
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hy).2).1
    change (⟨d * m / d, d⟩ : Σ _ : ℕ, ℕ) = ⟨m, d⟩
    rw [Nat.mul_div_cancel_left m hd]
  · rintro ⟨n, d⟩ hx
    have hd : d ∣ n := Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2
    change f n * w d = f (d * (n / d)) * w d
    rw [Nat.mul_div_cancel' hd]

private theorem powerMeanInsert (s : Finset ℕ) (p : ℕ) (Z u : ℝ) (hu : 0 < u) (hu3 : u ≤ 3) :
    u ^ ((insert p s).filter (fun q : ℕ => (q : ℝ) ≤ Z)).card ≤
      3 * u ^ (s.filter (fun q : ℕ => (q : ℝ) ≤ Z)).card := by
  have hs : 0 ≤ u ^ (s.filter (fun q : ℕ => (q : ℝ) ≤ Z)).card := pow_nonneg hu.le _
  have hs3 := le_mul_of_one_le_left hs (show (1 : ℝ) ≤ 3 by norm_num)
  rw [filter_insert]
  split
  · by_cases hp : p ∈ s.filter (fun q : ℕ => (q : ℝ) ≤ Z)
    · rw [insert_eq_of_mem hp]
      exact hs3
    · rw [card_insert_of_notMem hp, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hu3 hs
  · exact hs3

set_option maxHeartbeats 800000 in
theorem Conjectures.Erdos.SmoothTriplesPrimePowerWeightedPrefixMean : (by
  classical
  exact ∀ (H : ℕ) (Z u K : ℝ), 1 ≤ H → 0 < u → u ≤ 3 → 0 ≤ K →
    let Λ := fun n : ℕ => ∑ p ∈ n.primeFactors,
      if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0
    let f := fun n : ℕ => u ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z)).card
    (∀ h : ℕ, h ≤ H → (∑ n ∈ Finset.Icc 1 h, Λ n) ≤ K * (h : ℝ)) →
    Real.log (H : ℝ) * (∑ n ∈ Finset.Icc 1 H, f n) ≤
      (3 * K + 1) * (H : ℝ) * ∑ n ∈ Finset.Icc 1 H, f n / (n : ℝ)) := by
  classical
  intro H Z u K hH hu hu3 hK Λ f hKsum
  have hΛ (n : ℕ) : Λ n = ArithmeticFunction.vonMangoldt n := by
    dsimp only [Λ]
    by_cases hn : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
      rw [Nat.primeFactors_prime_pow hk.ne' hp, sum_singleton,
        ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      exact ite_eq_left ⟨k, hk, rfl⟩
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
      refine sum_eq_zero fun p hp => ?_
      apply ite_eq_right
      rintro ⟨k, hk, he⟩
      exact hn ((isPrimePow_nat_iff n).mpr ⟨p, k, Nat.prime_of_mem_primeFactors hp, hk, he⟩)
  have hf (n : ℕ) : 0 ≤ f n := pow_nonneg hu.le _
  have hlog (n : ℕ) : (∑ d ∈ n.divisors, Λ d) = Real.log n := by
    simp_rw [hΛ]
    exact ArithmeticFunction.vonMangoldt_sum
  have hmul (m d : ℕ) (hm : 0 < m) : f (d * m) * Λ d ≤ 3 * f m * Λ d := by
    rw [hΛ]
    by_cases hd : IsPrimePow d
    · refine mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hd
      dsimp only [f]
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
        Nat.primeFactors_prime_pow hk.ne' hp, singleton_union]
      exact powerMeanInsert _ _ _ _ hu hu3
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd, mul_zero, mul_zero]
  have hmain : (∑ n ∈ Icc 1 H, f n * Real.log n) ≤
      3 * K * (H : ℝ) * ∑ n ∈ Icc 1 H, f n / (n : ℝ) := by
    simp_rw [← hlog]
    rw [powerMeanSwap, mul_sum]
    refine sum_le_sum fun m hm => ?_
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hm3 : 0 ≤ 3 * f m := mul_nonneg (by norm_num) (hf m)
    calc
      _ ≤ ∑ d ∈ Icc 1 (H / m), 3 * f m * Λ d :=
        sum_le_sum fun d _ => hmul m d hm0
      _ = 3 * f m * ∑ d ∈ Icc 1 (H / m), Λ d := (mul_sum _ _ _).symm
      _ ≤ 3 * f m * (K * ((H / m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hKsum _ (Nat.div_le_self H m)) hm3
      _ ≤ 3 * f m * (K * ((H : ℝ) / m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Nat.cast_div_le hK) hm3
      _ = 3 * K * (H : ℝ) * (f m / (m : ℝ)) := by ring
  calc
    _ ≤ ∑ n ∈ Icc 1 H, (f n * Real.log n + (H : ℝ) * (f n / (n : ℝ))) := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn0 : 0 < n := (mem_Icc.mp hn).1
      have hH0 : 0 < H := hH
      have he := Real.log_le_self (show 0 ≤ (H : ℝ) / n by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at he
      calc
        _ = f n * Real.log n + ((Real.log H - Real.log n) * f n) := by ring
        _ ≤ f n * Real.log n + (((H : ℝ) / n) * f n) :=
          by exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (hf n))
        _ = _ := by ring
    _ = (∑ n ∈ Icc 1 H, f n * Real.log n) +
          (H : ℝ) * ∑ n ∈ Icc 1 H, f n / (n : ℝ) := by rw [sum_add_distrib, mul_sum]
    _ ≤ 3 * K * (H : ℝ) * (∑ n ∈ Icc 1 H, f n / (n : ℝ)) +
          (H : ℝ) * ∑ n ∈ Icc 1 H, f n / (n : ℝ) := add_le_add hmain le_rfl
    _ = _ := by ring

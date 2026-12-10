import Mathlib

/-!
# Brun's truncation (Step 2 of Proposition I.8.3, used in (7.2) of the fixed-shift paper)

For a squarefree `g` with `m` prime factors, the truncated Moebius sum
`Σ_(e ∣ g, ω(e) ≤ R) μ(e)` equals `Σ_(k ≤ R) (-1)^k C(m, k)`, which is `1` for `g = 1` and
`(-1)^R C(m - 1, R)` otherwise.  Hence it differs from the indicator of `g = 1` by at most
`C(m, R + 1) = #{e ∣ g : ω(e) = R + 1}` (Bonferroni).
-/

namespace KcShiftP71.TypeI

open Finset

/-- Sums over the divisors of a squarefree number as sums over the subsets of its prime
factors. -/
theorem sum_divisors_eq_sum_powerset {β : Type*} [AddCommMonoid β] {g : ℕ} (hg : Squarefree g)
    (F : ℕ → β) :
    ∑ e ∈ g.divisors, F e = ∑ s ∈ g.primeFactors.powerset, F (∏ p ∈ s, p) := by
  symm
  refine Finset.sum_nbij' (fun s => ∏ p ∈ s, p) (fun e => e.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hs' : s ⊆ g.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, hg.ne_zero⟩)
    calc ∏ p ∈ s, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs'
      _ = g := Nat.prod_primeFactors_of_squarefree hg
  · intro e he
    have he' := Nat.mem_divisors.mp (Finset.mem_coe.mp he)
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Nat.primeFactors_mono he'.1 he'.2))
  · intro s hs
    have hs' : s ⊆ g.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
  · intro e he
    have he' := Nat.mem_divisors.mp (Finset.mem_coe.mp he)
    exact Nat.prod_primeFactors_of_squarefree (hg.squarefree_of_dvd he'.1)
  · intro s hs
    rfl

theorem moebius_prod_of_subset {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) = (-1) ^ s.card := by
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_subset_primeFactors
    ArithmeticFunction.isMultiplicative_moebius g s hs]
  rw [Finset.prod_congr rfl (fun p hp => ArithmeticFunction.moebius_apply_prime
    (Nat.prime_of_mem_primeFactors (hs hp)))]
  simp

theorem card_primeFactors_prod_of_subset {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (∏ p ∈ s, p).primeFactors.card = s.card := by
  rw [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs hp)]

/-- The truncated Moebius sum over the divisors of a squarefree `g`. -/
theorem truncated_moebius_sum {g : ℕ} (hg : Squarefree g) (R : ℕ) :
    ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℤ) =
      ∑ k ∈ range (g.primeFactors.card + 1),
        ((g.primeFactors.card).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0) := by
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card ≤ R then
        (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) else 0) =
        (fun k : ℕ => if k ≤ R then ((-1 : ℤ)) ^ k else 0) s.card := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    simp only [card_primeFactors_prod_of_subset hs', moebius_prod_of_subset hs']
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_powerset_apply_card (fun k : ℕ => if k ≤ R then ((-1 : ℤ)) ^ k else 0)).trans ?_
  simp

/-- The number of divisors `e` of a squarefree `g` with `ω(e) = j` is `C(ω(g), j)`. -/
theorem card_divisors_omega_eq {g : ℕ} (hg : Squarefree g) (j : ℕ) :
    ((g.divisors.filter (fun e => e.primeFactors.card = j)).card : ℤ) =
      ((g.primeFactors.card).choose j : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card = j then ((1 : ℕ) : ℤ) else 0) =
        (fun k : ℕ => if k = j then (1 : ℤ) else 0) s.card := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    simp only [card_primeFactors_prod_of_subset hs', Nat.cast_one]
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_powerset_apply_card (fun k : ℕ => if k = j then (1 : ℤ) else 0)).trans ?_
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Partial alternating sums of binomial coefficients. -/
theorem partial_alt_choose (m R : ℕ) :
    ∑ k ∈ range (m + 2), (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
      (-1) ^ R * (m.choose R : ℤ) := by
  have hsplit : ∑ k ∈ range (m + 2), (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
      ∑ k ∈ range (R + 1), ((-1) ^ k * ((m + 1).choose k : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (m + 2)) (fun k => k ≤ R)]
    have h2 : ∑ k ∈ (range (m + 2)).filter (fun k => ¬ k ≤ R),
        (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      simp [hk.2]
    rw [h2, add_zero]
    have h1 : ∑ k ∈ (range (m + 2)).filter (fun k => k ≤ R),
        (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
        ∑ k ∈ (range (m + 2)).filter (fun k => k ≤ R), ((-1) ^ k * ((m + 1).choose k : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      simp [hk.2, mul_comm]
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not (range (R + 1)) (fun k => k < m + 2)]
    have h3 : ∑ k ∈ (range (R + 1)).filter (fun k => ¬ k < m + 2),
        ((-1) ^ k * ((m + 1).choose k : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [h3, add_zero]
    apply Finset.sum_congr
    · ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k _
      rfl
  rw [hsplit, Int.alternating_sum_range_choose_eq_choose]

/-- Brun's truncation (Bonferroni): for squarefree `g`,
`|Σ_(e ∣ g, ω(e) ≤ R) μ(e) - 1_(g = 1)| ≤ #{e ∣ g : ω(e) = R + 1}`. -/
theorem brun_truncation {g : ℕ} (hg : Squarefree g) (R : ℕ) :
    |(∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ)) - (if g = 1 then 1 else 0)| ≤
      ((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℝ) := by
  have hcast : (∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
      (ArithmeticFunction.moebius e : ℝ)) =
      ((∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have hcard : ((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℝ) =
      (((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hcard, truncated_moebius_sum hg R, card_divisors_omega_eq hg (R + 1)]
  rcases Nat.eq_zero_or_pos g.primeFactors.card with h0 | hpos
  · have hg1 : g = 1 := by
      have := Finset.card_eq_zero.mp h0
      rcases Nat.primeFactors_eq_empty.mp this with h | h
      · exact absurd h hg.ne_zero
      · exact h
    subst hg1
    simp
  · obtain ⟨m, hm⟩ : ∃ m, g.primeFactors.card = m + 1 := ⟨g.primeFactors.card - 1, by omega⟩
    have hg1 : g ≠ 1 := by
      intro h
      subst h
      simp at hm
    rw [hm, partial_alt_choose m R, ite_eq_right_iff.mpr (fun h => absurd h hg1)]
    have hle : (m.choose R : ℤ) ≤ ((m + 1).choose (R + 1) : ℤ) := by
      rw [Nat.choose_succ_succ]
      push_cast
      have : (0 : ℤ) ≤ (m.choose (R + 1) : ℤ) := by positivity
      linarith
    push_cast
    rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hle

end KcShiftP71.TypeI

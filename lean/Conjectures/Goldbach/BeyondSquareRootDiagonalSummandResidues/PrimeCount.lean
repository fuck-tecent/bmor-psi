import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- Lower bound on the number of primes in `(R m, 2 * R m]` via Erdos's factorization bound
on the central binomial coefficient (following Mathlib's Bertrand.lean by Patrick Stevens
and Bolton Bailey). -/
namespace GBDiag

open Finset Filter

private lemma centralBinom_le_mul_prime_interval {n : ℕ} (hn : 2 < n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have hn2_pos : 0 < 2 * n := by omega
  let S₁ : Finset ℕ := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let S₂ : Finset ℕ := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom n).factorization p
  have hprod : Nat.centralBinom n = ∏ p ∈ S₁ ∪ S₂, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom n]
    refine (Finset.prod_subset ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · simp only [S₁, Finset.mem_filter, Finset.mem_range] at hp
        exact Finset.mem_range.mpr (by omega)
      · simp only [S₂, Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Finset.mem_range.mpr (by omega)
    · intro p hp hnot
      have hp_le : p ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      by_cases hprime : p.Prime
      · have hp_le_n : p ≤ n := by
          by_contra hgt
          exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hgt, hp_le⟩, hprime⟩))
        have h3p : 2 * n < 3 * p := by
          have hnotS₁ : p ∉ S₁ := fun h => hnot (Finset.mem_union_left _ h)
          simp only [S₁, Finset.mem_filter, Finset.mem_range, not_and] at hnotS₁
          have : ¬ p < 2 * n / 3 + 1 := fun h => hnotS₁ h hprime
          omega
        simp only [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp_le_n h3p,
          Nat.pow_zero]
      · simp only [Nat.factorization_eq_zero_of_not_prime _ hprime, Nat.pow_zero]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, Finset.mem_filter, Finset.mem_range] at hp1
    simp only [S₂, Finset.mem_filter, Finset.mem_Ioc] at hp2
    omega
  rw [hprod, Finset.prod_union hdisj,
    ← Finset.prod_filter_mul_prod_filter_not S₁ (· ≤ Nat.sqrt (2 * n))]
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
  · calc
      ∏ p ∈ S₁.filter (· ≤ Nat.sqrt (2 * n)), f p
          ≤ ∏ _p ∈ S₁.filter (· ≤ Nat.sqrt (2 * n)), (2 * n) :=
            Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hn2_pos
      _ = (2 * n) ^ (S₁.filter (· ≤ Nat.sqrt (2 * n))).card := Finset.prod_const _
      _ ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
            refine Nat.pow_le_pow_right hn2_pos ?_
            calc
              (S₁.filter (· ≤ Nat.sqrt (2 * n))).card
                  ≤ (Finset.Icc 1 (Nat.sqrt (2 * n))).card := by
                    refine Finset.card_le_card fun p hp => ?_
                    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
                    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp1).2.one_le, hp2⟩
              _ = Nat.sqrt (2 * n) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  · calc
      ∏ p ∈ S₁.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), f p
          ≤ ∏ p ∈ S₁.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)), p := by
            refine Finset.prod_le_prod fun p hp => ?_
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
            have hprime : p.Prime := (Finset.mem_filter.mp hp1).2
            have hle1 : (Nat.centralBinom n).factorization p ≤ 1 :=
              Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (Nat.lt_of_not_ge hp2))
            exact (Nat.pow_le_pow_right hprime.pos hle1).trans (pow_one p).le
      _ ≤ ∏ p ∈ S₁, p :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
              (Finset.mem_filter.mp hp).2.one_le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  · calc
      ∏ p ∈ S₂, f p ≤ ∏ _p ∈ S₂, (2 * n) :=
        Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hn2_pos
      _ = (2 * n) ^ S₂.card := Finset.prod_const _

theorem primeMods_count : ∀ᶠ m : ℕ in Filter.atTop,
    (R m : ℝ) ≤ 100 * Real.log (m : ℝ) * ((primeMods m).card : ℝ) := by
  rw [Filter.eventually_atTop]
  refine ⟨120, fun m hm => ?_⟩
  set n := R m
  have hn_eq : n = m ^ 3 := rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact Nat.cast_pos.mpr this
  have hn4 : 4 ≤ n := by
    rw [hn_eq]
    exact le_trans (by norm_num) (Nat.pow_le_pow_left hm 3)
  have hn2 : 2 < n := by omega
  have hcb : Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (primeMods m).card :=
    centralBinom_le_mul_prime_interval hn2
  have h4 : 4 ^ n ≤ n * Nat.centralBinom n :=
    (Nat.four_pow_lt_mul_centralBinom n hn4).le
  have hpow_nat : 4 ^ (n - 2 * n / 3) ≤
      n * (2 * n) ^ (Nat.sqrt (2 * n) + (primeMods m).card) := by
    refine Nat.le_of_mul_le_mul_right (c := 4 ^ (2 * n / 3)) ?_ (by positivity)
    calc
      4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3)
          = 4 ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ n * Nat.centralBinom n := h4
      _ ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
            (2 * n) ^ (primeMods m).card) := Nat.mul_le_mul_left n hcb
      _ = n * (2 * n) ^ (Nat.sqrt (2 * n) + (primeMods m).card) * 4 ^ (2 * n / 3) := by
          rw [pow_add]; ring
  have hpow_real : (4 : ℝ) ^ (n - 2 * n / 3) ≤
      (n : ℝ) * (2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) + (primeMods m).card) := by
    exact_mod_cast hpow_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact Nat.cast_pos.mpr this
  have hlog : ((n - 2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤
      Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) +
        ((primeMods m).card : ℝ) * Real.log (2 * (n : ℝ)) := by
    have h := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Nat.cast_add, add_mul, ← add_assoc] at h
    exact h
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hthird : (n : ℝ) / 3 ≤ ((n - 2 * n / 3 : ℕ) : ℝ) := by
    have h3 : n ≤ 3 * (n - 2 * n / 3) := by omega
    have h3r : (n : ℝ) ≤ 3 * ((n - 2 * n / 3 : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have hlhs : (n : ℝ) / 3 ≤ ((n - 2 * n / 3 : ℕ) : ℝ) * Real.log 4 := by
    nlinarith
  have hm_real : (120 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_real : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast hn_eq
  have hlog_2n : Real.log (2 * (n : ℝ)) ≤ 4 * Real.log (m : ℝ) := by
    have hle : 2 * (n : ℝ) ≤ (m : ℝ) ^ 4 := by
      rw [hn_real]
      nlinarith [sq_nonneg (m : ℝ)]
    calc
      Real.log (2 * (n : ℝ)) ≤ Real.log ((m : ℝ) ^ 4) := Real.log_le_log (by positivity) hle
      _ = 4 * Real.log (m : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hlog_n : Real.log (n : ℝ) ≤ 4 * Real.log (m : ℝ) :=
    le_trans (Real.log_le_log hn_pos (by linarith)) hlog_2n
  have hlog_m_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hsq : Real.log (Real.sqrt (m : ℝ)) = Real.log (m : ℝ) / 2 :=
      Real.log_sqrt (by positivity)
    have hsub : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
    linarith
  have hsqrt_2n : (Nat.sqrt (2 * n) : ℝ) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
    have hnat : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      have h := Nat.sqrt_le (2 * n)
      rw [sq]
      exact_mod_cast h
    have hrhs_sq : (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = 4 * (n : ℝ) := by
      rw [hn_real]
      have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      calc
        (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2
            = 4 * (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) ^ 2 := by ring
        _ = 4 * (m : ℝ) ^ 2 * (m : ℝ) := by rw [hmsq]
        _ = 4 * (m : ℝ) ^ 3 := by ring
    have hsq_le : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      linarith
    have hrhs_nonneg : (0 : ℝ) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
    nlinarith [hsq_le, hrhs_nonneg, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (2 * n))]
  have hsqrt_le_m2 : Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hlog_2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by rw [hn_real]; nlinarith)
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by linarith)
  have herr1 : Real.log (n : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by linarith
  have herr2 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ 16 * (m : ℝ) ^ 2 := by
    have hlog_2n_sqrt : Real.log (2 * (n : ℝ)) ≤ 8 * Real.sqrt (m : ℝ) := by linarith
    have hmul : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        (2 * (m : ℝ) * Real.sqrt (m : ℝ)) * (8 * Real.sqrt (m : ℝ)) :=
      mul_le_mul hsqrt_2n hlog_2n_sqrt hlog_2n_nonneg (by positivity)
    have hsimp : (2 * (m : ℝ) * Real.sqrt (m : ℝ)) * (8 * Real.sqrt (m : ℝ)) =
        16 * (m : ℝ) ^ 2 := by
      have hmsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc
        (2 * (m : ℝ) * Real.sqrt (m : ℝ)) * (8 * Real.sqrt (m : ℝ))
            = 16 * (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 16 * (m : ℝ) * (m : ℝ) := by rw [hmsq]
        _ = 16 * (m : ℝ) ^ 2 := by ring
    linarith
  have hmain : ((primeMods m).card : ℝ) * Real.log (2 * (n : ℝ)) ≤
      4 * Real.log (m : ℝ) * ((primeMods m).card : ℝ) := by
    have hcard_nonneg : (0 : ℝ) ≤ ((primeMods m).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have herr_tot : 24 * (m : ℝ) ^ 2 ≤ (n : ℝ) / 5 := by
    rw [hn_real]
    nlinarith [sq_nonneg (m : ℝ)]
  have hprod_nonneg : 0 ≤ Real.log (m : ℝ) * ((primeMods m).card : ℝ) :=
    mul_nonneg hlog_m_nonneg (Nat.cast_nonneg _)
  linarith

end GBDiag

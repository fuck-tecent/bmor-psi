import Mathlib

theorem Conjectures.Legendre.RichertLargeFactorRebate : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n → ∀ m ∈ Finset.Ioc (n^2) (n^2+2*n),
      let y := Real.sqrt (n^2+2*(n:ℝ))
      let k := m.primeFactorsList.length
      let w := 1 - ∑ q ∈ m.primeFactors,
        (m.factorization q : ℝ) * max 0 (1 - Real.log q / Real.log y)
      3 ≤ k → ∀ p ∈ m.primeFactors,
        w ≤ 3-(k:ℝ)-max 0 (Real.log p / Real.log y - 1)) := by
  classical
  intro n hn m hm y k w _hk p hp
  simp only [Finset.mem_Ioc] at hm
  have hm0 : 0 < m := by
    have : 0 ≤ n ^ 2 := Nat.zero_le _
    omega
  -- basic facts about y
  have hY : (n:ℝ) ^ 2 + 2 * (n:ℝ) = y ^ 2 := by
    have h0 : (0:ℝ) ≤ (n:ℝ) ^ 2 + 2 * (n:ℝ) := by positivity
    simp only [y]
    rw [Real.sq_sqrt h0]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 1 < y := by
    have h3 : (1:ℝ) < (n:ℝ) ^ 2 + 2 * (n:ℝ) := by nlinarith
    have : (1:ℝ) < y ^ 2 := by rw [← hY]; exact h3
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    nlinarith
  have hL : 0 < Real.log y := Real.log_pos hy1
  set L := Real.log y with hLdef
  -- k as a sum of multiplicities
  have hk_sum : (k:ℝ) = ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) := by
    have h1 : k = ArithmeticFunction.cardFactors m := ArithmeticFunction.cardFactors_apply.symm
    have h2 := (ArithmeticFunction.cardFactors_eq_sum_factorization (n := m))
    rw [h1, h2, Finsupp.sum, Nat.support_factorization]
    push_cast
    rfl
  -- log m as a sum
  have hlog : Real.log m = ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log q := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hlogm : Real.log m ≤ 2 * L := by
    have hmle : (m:ℝ) ≤ y ^ 2 := by
      rw [← hY]
      exact_mod_cast hm.2
    have hmpos : (0:ℝ) < m := by exact_mod_cast hm0
    calc Real.log m ≤ Real.log (y ^ 2) := Real.log_le_log hmpos hmle
      _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
  have hsumA : ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * (Real.log q / L) ≤ 2 := by
    have : ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * (Real.log q / L)
        = Real.log m / L := by
      rw [hlog, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [this, div_le_iff₀ hL]
    linarith
  -- termwise lower bound
  have hterm : ∀ q ∈ m.primeFactors,
      (m.factorization q : ℝ) - (m.factorization q : ℝ) * (Real.log q / L)
        + (if q = p then max 0 (Real.log p / L - 1) else 0)
        ≤ (m.factorization q : ℝ) * max 0 (1 - Real.log q / L) := by
    intro q hq
    have hv0 : (0:ℝ) ≤ (m.factorization q : ℝ) := Nat.cast_nonneg _
    have hmax : max 0 (1 - Real.log q / L) = (1 - Real.log q / L) + max 0 (Real.log q / L - 1) := by
      rcases le_total (Real.log q / L) 1 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    rw [hmax]
    have hM0 : 0 ≤ max 0 (Real.log q / L - 1) := le_max_left _ _
    split_ifs with hqp
    · subst hqp
      have hv1 : (1:ℝ) ≤ (m.factorization q : ℝ) := by
        have : 1 ≤ m.factorization q := by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rw [Nat.support_factorization]; exact hq))
          omega
        exact_mod_cast this
      nlinarith
    · nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' m.primeFactors p,
    if_pos hp, ← hk_sum] at hsum
  show 1 - ∑ q ∈ m.primeFactors,
        (m.factorization q : ℝ) * max 0 (1 - Real.log q / L)
      ≤ 3 - (k:ℝ) - max 0 (Real.log p / L - 1)
  linarith

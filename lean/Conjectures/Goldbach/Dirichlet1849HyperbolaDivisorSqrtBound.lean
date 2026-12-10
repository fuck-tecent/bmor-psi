import Mathlib
import Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound

/-- Dirichlet's hyperbola bound (1849): the divisor summatory function satisfies
`Σ_{n≤N} d(n) = N log N + (2γ-1) N + O(√N)`, with `γ` the Euler–Mascheroni constant.
This follows from the verified Voronoi one-third bound. -/
theorem Conjectures.Goldbach.Dirichlet1849HyperbolaDivisorSqrtBound : (by
  classical
  exact
    ∃ γ C : ℝ, 0 < C ∧
      Filter.Tendsto
        (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
        Filter.atTop (nhds γ) ∧
      ∀ N : ℕ, 1 ≤ N →
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * Real.sqrt (N : ℝ)) := by
  classical
  obtain ⟨γ, C, hC, hlim, hbound⟩ := Conjectures.Goldbach.Voronoi1904DirichletDivisorOneThirdBound
  refine ⟨γ, max (6 * C) (|2 - 2 * γ| + 1), ?_, hlim, ?_⟩
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · intro N hN
    rcases Nat.lt_or_ge N 2 with h1 | h2
    · -- `N = 1`
      have hN1 : N = 1 := by omega
      subst hN1
      rw [show (Finset.sum (Finset.Icc 1 1) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) = 1 by
        simp [Nat.divisors_one]]
      simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Real.sqrt_one, mul_one]
      have hle : (1 : ℝ) - (2 * γ - 1) = 2 - 2 * γ := by ring
      rw [hle, abs_le]
      constructor
      · have h := le_max_right (6 * C) (|2 - 2 * γ| + 1)
        have h2' : (0:ℝ) ≤ |2 - 2 * γ| := abs_nonneg _
        linarith [neg_abs_le (2 - 2 * γ)]
      · have h := le_max_right (6 * C) (|2 - 2 * γ| + 1)
        have h2' : (0:ℝ) ≤ |2 - 2 * γ| := abs_nonneg _
        linarith [le_abs_self (2 - 2 * γ)]
    · -- `N ≥ 2`: the one-third bound is stronger
      have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlog : Real.log (N:ℝ) ≤ 6 * (N:ℝ)^(1/6 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos (1/6 : ℝ))
        rw [Real.log_rpow hNpos (1/6 : ℝ)] at h
        nlinarith [Real.rpow_pos_of_pos hNpos (1/6 : ℝ)]
      have hstep : C * (N:ℝ)^(1/3 : ℝ) * Real.log (N:ℝ) ≤ 6 * C * Real.sqrt (N:ℝ) := by
        have hCpos : (0:ℝ) < C := hC
        have hcube : (0:ℝ) < (N:ℝ)^(1/3 : ℝ) := Real.rpow_pos_of_pos hNpos _
        have hprod : (N:ℝ)^(1/3 : ℝ) * (N:ℝ)^(1/6 : ℝ) = Real.sqrt (N:ℝ) := by
          rw [← Real.rpow_add hNpos]
          have : (1:ℝ)/3 + 1/6 = 1/2 := by norm_num
          rw [this, Real.sqrt_eq_rpow]
        calc C * (N:ℝ)^(1/3 : ℝ) * Real.log (N:ℝ)
            ≤ C * (N:ℝ)^(1/3 : ℝ) * (6 * (N:ℝ)^(1/6 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 6 * C * ((N:ℝ)^(1/3 : ℝ) * (N:ℝ)^(1/6 : ℝ)) := by ring
          _ = 6 * C * Real.sqrt (N:ℝ) := by rw [hprod]
      calc |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
            ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))|
          ≤ C * (N:ℝ)^(1/3 : ℝ) * Real.log (N:ℝ) := hbound N h2
        _ ≤ 6 * C * Real.sqrt (N:ℝ) := hstep
        _ ≤ max (6 * C) (|2 - 2 * γ| + 1) * Real.sqrt (N:ℝ) := by
            refine mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

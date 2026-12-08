import Mathlib

theorem Conjectures.Goldbach.RedAFifthRootTwoWeightLayerExpansion : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    let T := fun (N j : ℕ) => (((C N).filter (fun p => ArithmeticFunction.cardFactors (N-p) = j)).card : ℝ)
    let F := fun (N : ℕ) (t : ℝ) => ∑ p ∈ C N, t ^ ArithmeticFunction.cardFactors (N-p)
    ∀ N : ℕ, 4 ≤ N → 4*F N (1/4) - F N (1/2) =
      T N 1 / 2 - T N 3 / 16 - 3*T N 4 / 64) := by
  classical
  intro C T F N _
  simp only [T, F, Finset.natCast_card_filter, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [C, Finset.mem_filter] at hp
  obtain ⟨_, _, _, _, h1, h5⟩ := hp
  set m := N - p with hm
  have hk1 : 1 ≤ ArithmeticFunction.cardFactors m := by
    rw [ArithmeticFunction.cardFactors_apply]
    have : m.primeFactorsList ≠ [] := by
      intro h; rw [Nat.primeFactorsList_eq_nil] at h; omega
    exact List.length_pos_iff.mpr this
  have hk4 : ArithmeticFunction.cardFactors m ≤ 4 := by
    by_contra hc
    have hle : m.minFac ^ ArithmeticFunction.cardFactors m ≤ m := by
      rw [ArithmeticFunction.cardFactors_apply]
      calc m.minFac ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
            List.pow_length_le_prod _ _ (fun x hx => Nat.minFac_le_of_dvd
              (Nat.prime_of_mem_primeFactorsList hx).two_le (Nat.dvd_of_mem_primeFactorsList hx))
        _ = m := Nat.prod_primeFactorsList (by omega)
    have hmf : 1 ≤ m.minFac := Nat.minFac_pos m
    have : m.minFac ^ 5 ≤ m.minFac ^ ArithmeticFunction.cardFactors m :=
      Nat.pow_le_pow_right hmf (by omega)
    omega
  interval_cases (ArithmeticFunction.cardFactors m) <;> norm_num

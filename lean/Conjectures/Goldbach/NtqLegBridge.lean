import Mathlib

theorem Conjectures.Goldbach.NtqLegBridge : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    let R := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^6
    let F := fun N : ℕ => (Finset.Ioo (N^2) ((N+1)^2)).filter (fun n => R (n))
    let S := fun (N : ℕ) (Q : ℝ → ℝ → ℝ) => ∑ n ∈ F N, W (d (n) + 0) (Q (d (n)) (0))
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → ∃ Q : ℝ → ℝ → ℝ, Q 0 0 = 1 ∧ 0 < S N Q) → ∀ N : ℕ, K ≤ N → ∃ p : ℕ, N^2 < p ∧ p < (N+1)^2 ∧ p.Prime) := by
  classical
  intro d W R F S K h N hN
  obtain ⟨Q, _, hQ⟩ := h N hN
  by_contra hn
  apply (not_lt_of_ge _ hQ)
  apply Finset.sum_nonpos
  intro n hnF
  obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hnF
  obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hi
  have h1 : 1 < n := hr.1
  have h2 : 2 ≤ n.primeFactorsList.length := by
    have hp := Nat.prod_primeFactorsList (n := n) (by omega)
    match he : n.primeFactorsList with
    | [] => simp [he] at hp; omega
    | [p] =>
      have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he])
      simp [he] at hp
      exact (hn ⟨n, hl, hu, hp ▸ hprime⟩).elim
    | a :: b :: l => simp
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  exact_mod_cast (show 1 ≤ d n + 0 by unfold d; omega)

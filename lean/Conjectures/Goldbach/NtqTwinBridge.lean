import Mathlib

theorem Conjectures.Goldbach.NtqTwinBridge : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    let R := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^6
    let F := fun N : ℕ => (Finset.Ioc N (2*N)).filter (fun n => R (n) ∧ R (n+2))
    let S := fun (N : ℕ) (Q : ℝ → ℝ → ℝ) => ∑ n ∈ F N, W (d (n) + d (n+2)) (Q (d (n)) (d (n+2)))
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → ∃ Q : ℝ → ℝ → ℝ, Q 0 0 = 1 ∧ 0 < S N Q) → ∀ N : ℕ, K ≤ N → ∃ p : ℕ, N < p ∧ p ≤ 2*N ∧ p.Prime ∧ (p+2).Prime) := by
  classical
  intro d W R F S K h N hN
  obtain ⟨Q, _, hs⟩ := h N hN
  have aux (m : ℕ) (hm : 1 < m) (hd : d m = 0) : m.Prime := by
    dsimp [d] at hd
    have hp := Nat.prod_primeFactorsList (n := m) (by omega)
    have hl := List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil m).mpr hm)
    obtain ⟨p, he⟩ := List.length_eq_one_iff.mp (show m.primeFactorsList.length = 1 by omega)
    simp [he] at hp
    exact Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he, hp])
  by_contra hn
  apply (not_lt_of_ge _ hs)
  unfold S
  apply Finset.sum_nonpos
  intro n hn'
  obtain ⟨hi, hr, ht⟩ := Finset.mem_filter.mp hn'
  obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hi
  have ht' : 1 ≤ d n + d (n+2) := by
    by_contra hh
    exact hn ⟨n,ha,hb,aux n hr.1 (by omega),aux _ ht.1 (by omega)⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast ht')) (sq_nonneg _)

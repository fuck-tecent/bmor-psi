import Mathlib

theorem Conjectures.Goldbach.NtqQuadBridge : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    let R := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^6
    let F := fun N : ℕ => ((Finset.Ioc N (2*N)).filter (fun n => Even n)).filter (fun n => R (n^2+1))
    let S := fun (N : ℕ) (Q : ℝ → ℝ → ℝ) => ∑ n ∈ F N, W (d (n^2+1) + 0) (Q (d (n^2+1)) (0))
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → ∃ Q : ℝ → ℝ → ℝ, Q 0 0 = 1 ∧ 0 < S N Q) → ∀ N : ℕ, K ≤ N → ∃ n : ℕ, N < n ∧ n ≤ 2*N ∧ Even n ∧ (n^2+1).Prime) := by
  classical
  dsimp only
  intro K h N hN
  obtain ⟨Q, _, hs⟩ := h N hN
  by_contra hn
  apply (not_le.mpr hs)
  apply Finset.sum_nonpos
  intro n hn'
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hn'
  obtain ⟨⟨⟨a,b⟩,e⟩,hm,_⟩ := hn'
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  norm_cast
  by_contra! hl
  apply hn
  refine ⟨n,a,b,e,?_⟩
  have hp := Nat.prod_primeFactorsList (n := n^2+1) (by omega)
  have hne := (Nat.primeFactorsList_ne_nil _).mpr hm
  have len : (n^2+1).primeFactorsList.length = 1 := by
    have := List.length_pos_of_ne_nil hne
    omega
  obtain ⟨p,he⟩ := List.length_eq_one_iff.mp len
  have pp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n^2+1) (by simp [he])
  rw [he, List.prod_singleton] at hp
  exact hp ▸ pp

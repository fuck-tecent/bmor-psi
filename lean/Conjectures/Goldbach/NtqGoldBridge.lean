import Mathlib

theorem Conjectures.Goldbach.NtqGoldBridge : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    let R := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^6
    let F := fun N : ℕ => ((Finset.Icc 1 N).filter (fun n => N ≤ 3*n ∧ 3*n ≤ 2*N)).filter (fun n => R (n) ∧ R (N-n))
    let S := fun (N : ℕ) (Q : ℝ → ℝ → ℝ) => ∑ n ∈ F N, W (d (n) + d (N-n)) (Q (d (n)) (d (N-n)))
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → Even N → ∃ Q : ℝ → ℝ → ℝ, Q 0 0 = 1 ∧ 0 < S N Q) → ∀ N : ℕ, K ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) := by
  classical
  intro d W R F S K H N hK he
  obtain ⟨Q, _, hs⟩ := H N hK he
  have hp : ∀ m, 1 < m → d m = 0 → Nat.Prime m := by
    intro m hm hd
    change m.primeFactorsList.length - 1 = 0 at hd
    have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
    match h : m.primeFactorsList with
    | [] => simp [h] at hprod; omega
    | [p] =>
      have ht : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
      simp [h] at hprod
      exact hprod ▸ ht
    | a :: b :: t => simp [h] at hd
  by_contra hn
  apply (not_le_of_gt hs)
  apply Finset.sum_nonpos
  intro n hnF
  obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hnF
  have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have ht : 1 ≤ d n + d (N-n) := by
    by_contra! hz
    exact hn ⟨n, N-n, hp n hr.1.1 (by omega), hp _ hr.2.1 (by omega), by omega⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast ht)) (sq_nonneg _)

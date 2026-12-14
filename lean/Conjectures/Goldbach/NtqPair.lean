import Mathlib

theorem Conjectures.Goldbach.NtqPair : (by
  classical
  exact
    let d := fun m : ℕ => m.primeFactorsList.length - 1
    let W := fun (t : ℕ) (u : ℝ) => (1-(t:ℝ))*u^2
    ∀ (s : Finset ℕ) (a b : ℕ → ℕ) (Q : ℕ → ℕ → ℝ), Q 0 0 = 1 → (∀ i ∈ s, 1 < a i ∧ 1 < b i) →
    (∑ i ∈ s, W (d (a i) + d (b i)) (Q (d (a i)) (d (b i)))) ≤ ((s.filter (fun i => (a i).Prime ∧ (b i).Prime)).card : ℝ)) := by
  classical
  intro d W s a b Q hQ h
  have prime : ∀ n : ℕ, 1 < n → n.primeFactorsList.length - 1 = 0 → n.Prime := by
    intro n hn hz
    have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
    obtain ⟨p, he⟩ := List.length_eq_one_iff.mp (show n.primeFactorsList.length = 1 by omega)
    have eq := Nat.prod_primeFactorsList (n := n) (by omega)
    simp [he] at eq
    exact eq ▸ Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by rw [he]; simp)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with hh
  · simp [W, d, Nat.primeFactorsList_prime hh.1, Nat.primeFactorsList_prime hh.2, hQ]
  · unfold W d
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply sub_nonpos.mpr
    norm_cast
    by_contra! ht
    exact hh ⟨prime _ (h i hi).1 (by omega), prime _ (h i hi).2 (by omega)⟩

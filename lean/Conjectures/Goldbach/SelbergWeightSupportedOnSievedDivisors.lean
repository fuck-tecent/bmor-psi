import Mathlib

theorem Conjectures.Goldbach.SelbergWeightSupportedOnSievedDivisors : (by
  classical
  exact
    ∀ (N z : ℕ), 1 ≤ N → 2 ≤ z → ∀ lam : ℕ → ℝ, lam 1 = 1 →
        let P := ∏ p ∈ (Finset.range z).filter Nat.Prime, p
        (∀ d : ℕ, (z < d ∨ ¬ d ∣ P) → lam d = 0) →
        ((((Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → p < z → ¬p ∣ n)).card : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, lam d)^2)) := by
  classical
  intro N z _ _ lam h1 P hs
  let good (n : ℕ) := ∀ p : ℕ, p.Prime → p < z → ¬p ∣ n
  have hdiv (n : ℕ) (hn : n ∈ Finset.Icc 1 N) (hg : good n) :
      ∑ d ∈ n.divisors, lam d = 1 := by
    rw [← h1]
    apply Finset.sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (by
      have := (Finset.mem_Icc.mp hn).1
      omega))
    intro d hd hd1
    apply hs d
    right
    intro hdP
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hpP : p ∣ P := hpd.trans hdP
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hpP
    obtain ⟨hqz,hqp⟩ := Finset.mem_filter.mp hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    exact hg p hp (heq ▸ Finset.mem_range.mp hqz) (hpd.trans (Nat.mem_divisors.mp hd).1)
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, (if good n then (1:ℝ) else 0) := by
      simp [good]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      split_ifs with hg
      · rw [hdiv n hn hg]
        norm_num
      · exact sq_nonneg _

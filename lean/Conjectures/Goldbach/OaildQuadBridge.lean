import Mathlib

theorem Conjectures.Goldbach.OaildQuadBridge : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => ((Finset.Ioc N (2*N)).filter (fun n => Even n)).filter (fun n => rough (n^2+1))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n^2+1)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n^2+1) = 3)
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → 0 < (F N).card ∧ (F N).card ≤ 3 * (H N).card ∧ 4 * (T N).card ≤ (F N).card) →
    ∀ N : ℕ, K ≤ N → ∃ n : ℕ, N < n ∧ n ≤ 2*N ∧ Even n ∧ (n^2+1).Prime) := by
  classical
  intro rough Ω F H T K hyp N hN
  obtain ⟨hpos, hshare, hloss⟩ := hyp N hN
  have hlt : (T N).card < (H N).card := by omega
  obtain ⟨n, hn, hnt⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne : Ω (n^2+1) ≠ 3 := fun he => hnt (Finset.mem_filter.mpr ⟨hn, he⟩)
  obtain ⟨hf, hodd⟩ := Finset.mem_filter.mp hn
  obtain ⟨he, hr⟩ := Finset.mem_filter.mp hf
  obtain ⟨hi, even⟩ := Finset.mem_filter.mp he
  obtain ⟨lo, hi'⟩ := Finset.mem_Ioc.mp hi
  refine ⟨n, lo, hi', even, ?_⟩
  let m := n^2+1
  have hm : 1 < m := hr.1
  have hp := Nat.minFac_prime hm.ne'
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  have hlen : m.primeFactorsList.length < 4 := by
    by_contra! h
    apply (hr.2 m.minFac hp (Nat.minFac_dvd m)).not_ge
    calc
      m.minFac ^ 4 ≤ m.minFac ^ m.primeFactorsList.length :=
        Nat.pow_le_pow_right hp.pos h
      _ ≤ m.primeFactorsList.prod := List.pow_length_le_prod _ _ fun p hmem =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hmem).two_le
          (Nat.dvd_of_mem_primeFactorsList hmem)
      _ = m := hprod
  change m.primeFactorsList.length ≠ 3 at hne
  change Odd m.primeFactorsList.length at hodd
  obtain ⟨k, hk⟩ := hodd
  have hone : m.primeFactorsList.length = 1 := by omega
  obtain ⟨p, heq⟩ := List.length_eq_one_iff.mp hone
  have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [heq])
  rw [heq, List.prod_singleton] at hprod
  change m.Prime
  rw [← hprod]
  exact hprime

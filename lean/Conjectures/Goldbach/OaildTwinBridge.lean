import Mathlib

theorem Conjectures.Goldbach.OaildTwinBridge : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => (Finset.Ioc N (2*N)).filter (fun n => rough (n) ∧ rough (n+2))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n)) ∧ Odd (Ω (n+2)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n) = 3 ∨ Ω (n+2) = 3)
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → 0 < (F N).card ∧ (F N).card ≤ 6 * (H N).card ∧ 7 * (T N).card ≤ (F N).card) →
    ∀ N : ℕ, K ≤ N → ∃ p : ℕ, N < p ∧ p ≤ 2*N ∧ p.Prime ∧ (p+2).Prime) := by
  classical
  intro rough Ω F H T K hyp N hN
  obtain ⟨a,b,c⟩ := hyp N hN
  obtain ⟨n,hn,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (T N).card < (H N).card by omega)
  have bad : ¬ (Ω n = 3 ∨ Ω (n+2) = 3) := fun h => ht (Finset.mem_filter.mpr ⟨hn,h⟩)
  obtain ⟨hf,o,u⟩ := Finset.mem_filter.mp hn
  obtain ⟨hi,r,s⟩ := Finset.mem_filter.mp hf
  have key : ∀ m, rough m → Odd (Ω m) → Ω m ≠ 3 → Nat.Prime m := by
    intro m hm ho he
    obtain ⟨hm,hr⟩ := hm
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    have bound := List.pow_length_le_prod m.primeFactorsList m.minFac (fun p h =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
        (by rw [← prod]; exact List.dvd_prod h))
    rw [prod] at bound
    have small : Ω m < 4 := by
      by_contra! h
      exact (hr _ hp (Nat.minFac_dvd m)).not_ge
        ((Nat.pow_le_pow_right hp.pos h).trans bound)
    obtain ⟨k,hk⟩ := ho
    obtain ⟨p,hp'⟩ := List.length_eq_one_iff.mp (show m.primeFactorsList.length = 1 from
      (show Ω m = 1 by omega))
    have pp := Nat.prime_of_mem_primeFactorsList (show p ∈ m.primeFactorsList by simp [hp'])
    rw [hp', List.prod_singleton] at prod
    exact prod ▸ pp
  exact ⟨n,(Finset.mem_Ioc.mp hi).1,(Finset.mem_Ioc.mp hi).2,
    key _ r o (fun h => bad (.inl h)),key _ s u (fun h => bad (.inr h))⟩

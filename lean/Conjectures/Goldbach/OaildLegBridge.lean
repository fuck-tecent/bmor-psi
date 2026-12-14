import Mathlib

theorem Conjectures.Goldbach.OaildLegBridge : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => (Finset.Ioo (N^2) ((N+1)^2)).filter (fun n => rough (n))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n) = 3)
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → 0 < (F N).card ∧ (F N).card ≤ 3 * (H N).card ∧ 4 * (T N).card ≤ (F N).card) →
    ∀ N : ℕ, K ≤ N → ∃ p : ℕ, N^2 < p ∧ p < (N+1)^2 ∧ p.Prime) := by
  classical
  intro rough Ω F H T K h N hn
  obtain ⟨a,b,c⟩ := h N hn
  obtain ⟨m,hm,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (T N).card < (H N).card by omega)
  have ne : Ω m ≠ 3 := fun e => ht (Finset.mem_filter.mpr ⟨hm,e⟩)
  obtain ⟨hf,k,hk⟩ := Finset.mem_filter.mp hm
  obtain ⟨hi,hu,hr⟩ := Finset.mem_filter.mp hf
  obtain ⟨hl,hh⟩ := Finset.mem_Ioo.mp hi
  refine ⟨m,hl,hh,?_⟩
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have bound := hr _ hp (Nat.minFac_dvd m)
  have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have aux (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) : m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl x (by simp)) (ih fun p h => hl p (by simp [h]))
  have le := aux m.primeFactorsList fun p h =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le (Nat.dvd_of_mem_primeFactorsList h)
  rw [prod] at le
  have small : Ω m < 4 := by
    by_contra! he
    exact (Nat.not_le_of_lt bound) ((Nat.pow_le_pow_right hp.pos he).trans le)
  obtain ⟨p,ep⟩ := List.length_eq_one_iff.mp (show m.primeFactorsList.length = 1 by change Ω m = 1; omega)
  have pp := Nat.prime_of_mem_primeFactorsList (show p ∈ m.primeFactorsList by simp [ep])
  simp [ep] at prod
  rw [← prod]
  exact pp

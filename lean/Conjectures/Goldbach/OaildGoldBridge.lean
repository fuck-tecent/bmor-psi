import Mathlib

theorem Conjectures.Goldbach.OaildGoldBridge : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => ((Finset.Icc 1 N).filter (fun n => N ≤ 3*n ∧ 3*n ≤ 2*N)).filter (fun n => rough (n) ∧ rough (N-n))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n)) ∧ Odd (Ω (N-n)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n) = 3 ∨ Ω (N-n) = 3)
    ∀ K : ℕ, (∀ N : ℕ, K ≤ N → Even N → 0 < (F N).card ∧ (F N).card ≤ 6 * (H N).card ∧ 7 * (T N).card ≤ (F N).card) →
    ∀ N : ℕ, K ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) := by
  classical
  intro rough Ω F H T K h N hK he
  obtain ⟨a,b,c⟩ := h N hK he
  have hs : ¬ H N ⊆ T N := fun s => by
    have := Finset.card_le_card s
    omega
  obtain ⟨n, hn, ht⟩ := Set.not_subset.mp (show ¬ (↑(H N) : Set ℕ) ⊆ ↑(T N) from hs)
  change n ∈ H N at hn
  change n ∉ T N at ht
  have nt : ¬ (Ω n = 3 ∨ Ω (N-n) = 3) := fun e => ht (Finset.mem_filter.mpr ⟨hn,e⟩)
  obtain ⟨hf,o,r⟩ := Finset.mem_filter.mp hn
  obtain ⟨hi,u,v⟩ := Finset.mem_filter.mp hf
  have le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have key (m : ℕ) (hm : rough m) (ho : Odd (Ω m)) (ne : Ω m ≠ 3) : m.Prime := by
    obtain ⟨hm,hp⟩ := hm
    have hz : m ≠ 0 := by omega
    have bound (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) :
        m.minFac ^ l.length ≤ l.prod := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hl x (by simp)) (ih fun p h => hl p (by simp [h]))
    have hlt := hp m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
    have hb := bound m.primeFactorsList fun p h =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le (Nat.dvd_of_mem_primeFactorsList h)
    have prod := Nat.prod_primeFactorsList hz
    rw [prod] at hb
    have small : Ω m < 4 := by
      by_contra! h4
      exact (not_le.mpr hlt) ((Nat.pow_le_pow_right (Nat.minFac_pos m) h4).trans hb)
    obtain ⟨k,hk⟩ := ho
    have one : m.primeFactorsList.length = 1 := show Ω m = 1 by omega
    obtain ⟨p,eq⟩ := List.length_eq_one_iff.mp one
    have pp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by rw [eq]; simp)
    rw [eq, List.prod_singleton] at prod
    exact prod ▸ pp
  exact ⟨n,N-n,key n u o (fun e => nt (.inl e)),key _ v r (fun e => nt (.inr e)),by omega⟩

import Mathlib

theorem Conjectures.Goldbach.OaildLegExtract : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => (Finset.Ioo (N^2) ((N+1)^2)).filter (fun n => rough (n))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n) = 3)
    ∀ N : ℕ, (H N).card = ((F N).filter (fun n => Nat.Prime (n))).card + (T N).card) := by
  classical
  intro rough Ω F H T N
  have one (n : ℕ) (hp : n.Prime) : Ω n = 1 := by
    simp [Ω, Nat.primeFactorsList_prime hp]
  have a : ((H N).filter Nat.Prime) = ((F N).filter Nat.Prime) := by
    ext n
    simp only [H, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, by rw [one n h.2]; exact odd_one⟩,h.2⟩⟩
  have b : ((H N).filter fun n => ¬ n.Prime) = T N := by
    ext n
    simp only [T, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun hp => by have := one n hp; omega⟩⟩
    obtain ⟨hf, k, hk⟩ := Finset.mem_filter.mp h.1
    have hr : rough n := (Finset.mem_filter.mp hf).2
    have hn := hr.1
    have prod := Nat.prod_primeFactorsList (n := n) (by omega)
    have bound : ∀ l : List ℕ, (∀ p ∈ l, n.minFac ≤ p) → n.minFac ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        intro hl
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hl p (by simp)) (ih fun q hq => hl q (by simp [hq]))
    have low := bound n.primeFactorsList fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
    rw [prod] at low
    have mp := Nat.minFac_prime (n := n) (by omega)
    have small : Ω n < 4 := by
      by_contra! he
      exact (hr.2 _ mp (Nat.minFac_dvd n)).not_ge
        ((Nat.pow_le_pow_right mp.pos he).trans low)
    have ne : Ω n ≠ 1 := by
      intro he
      obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp he
      have pp := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by rw [hp]; simp)
      rw [hp, List.prod_singleton] at prod
      exact h.2 (prod ▸ pp)
    omega
  rw [← a, ← b]
  exact (Finset.card_filter_add_card_filter_not (s := H N) Nat.Prime).symm

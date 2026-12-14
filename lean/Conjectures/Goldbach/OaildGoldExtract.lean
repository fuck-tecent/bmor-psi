import Mathlib

theorem Conjectures.Goldbach.OaildGoldExtract : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => ((Finset.Icc 1 N).filter (fun n => N ≤ 3*n ∧ 3*n ≤ 2*N)).filter (fun n => rough (n) ∧ rough (N-n))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n)) ∧ Odd (Ω (N-n)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n) = 3 ∨ Ω (N-n) = 3)
    ∀ N : ℕ, (H N).card = ((F N).filter (fun n => Nat.Prime (n) ∧ Nat.Prime (N-n))).card + (T N).card) := by
  classical
  intro rough Ω F H T N
  have key (m : ℕ) (h : rough m) : m.Prime ↔ Odd (Ω m) ∧ Ω m ≠ 3 := by
    constructor
    · intro hp
      simp [Ω, Nat.primeFactorsList_prime hp, odd_one]
    rintro ⟨⟨k, hk⟩, hn⟩
    have hm := h.1
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    have bound (l : List ℕ) (hl : ∀ p ∈ l, m.minFac ≤ p) :
        m.minFac ^ l.length ≤ l.prod := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun p hpl => hl p (by simp [hpl]))
    have b := bound m.primeFactorsList fun p hpm =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hpm).two_le
        (Nat.dvd_of_mem_primeFactorsList hpm)
    rw [prod] at b
    have lt : Ω m < 4 := by
      by_contra! he
      exact (h.2 _ hp (Nat.minFac_dvd m)).not_ge
        ((Nat.pow_le_pow_right hp.pos he).trans b)
    have one : m.primeFactorsList.length = 1 := show Ω m = 1 by omega
    obtain ⟨p, e⟩ := List.length_eq_one_iff.mp one
    have pp := Nat.prime_of_mem_primeFactorsList (show p ∈ m.primeFactorsList by simp [e])
    simp [e] at prod
    exact prod ▸ pp
  let P := fun n : ℕ => Ω n = 3 ∨ Ω (N-n) = 3
  have eq : (F N).filter (fun n => n.Prime ∧ (N-n).Prime) =
      (H N).filter (fun n => ¬ P n) := by
    ext n
    simp only [H, Finset.mem_filter, P]
    by_cases hn : n ∈ F N
    · have hh := (Finset.mem_filter.mp hn).2
      rw [key n hh.1, key (N-n) hh.2]
      tauto
    · simp [hn]
  rw [eq, Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := H N) P).symm


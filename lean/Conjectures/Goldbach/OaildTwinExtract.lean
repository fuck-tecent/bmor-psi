import Mathlib

theorem Conjectures.Goldbach.OaildTwinExtract : (by
  classical
  exact
    let rough := fun m : ℕ => 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → m < p^4
    let Ω := fun m : ℕ => m.primeFactorsList.length
    let F := fun N : ℕ => (Finset.Ioc N (2*N)).filter (fun n => rough (n) ∧ rough (n+2))
    let H := fun N : ℕ => (F N).filter (fun n => Odd (Ω (n)) ∧ Odd (Ω (n+2)))
    let T := fun N : ℕ => (H N).filter (fun n => Ω (n) = 3 ∨ Ω (n+2) = 3)
    ∀ N : ℕ, (H N).card = ((F N).filter (fun n => Nat.Prime (n) ∧ Nat.Prime (n+2))).card + (T N).card) := by
  classical
  intro rough Ω F H T N
  have classify (m : ℕ) (hm : rough m) (ho : Odd (Ω m)) (hn : Ω m ≠ 3) : m.Prime := by
    have h1 := hm.1
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hlt := hm.2 _ hp (Nat.minFac_dvd m)
    have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    have bound (l : List ℕ) (hl : ∀ q ∈ l, m.minFac ≤ q) : m.minFac ^ l.length ≤ l.prod := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun q h => hl q (by simp [h]))
    have hb := bound m.primeFactorsList fun q h =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList h).two_le
        (Nat.dvd_of_mem_primeFactorsList h)
    rw [prod] at hb
    have small : Ω m < 4 := by
      by_contra! h
      exact hlt.not_ge ((Nat.pow_le_pow_right hp.pos h).trans hb)
    obtain ⟨k,hk⟩ := ho
    have one : m.primeFactorsList.length = 1 := show Ω m = 1 by omega
    have single (l : List ℕ) (h : l.length = 1) : ∃ p, l = [p] := by
      cases l with
      | nil => simp at h
      | cons p t =>
        simp at h
        exact ⟨p, by rw [h]⟩
    obtain ⟨p,he⟩ := single _ one
    have pp := Nat.prime_of_mem_primeFactorsList (show p ∈ m.primeFactorsList by simp [he])
    simp [he] at prod
    rw [← prod]
    exact pp
  have eq : (H N).filter (fun n => ¬ (Ω n = 3 ∨ Ω (n+2) = 3)) =
      (F N).filter (fun n => n.Prime ∧ (n+2).Prime) := by
    ext n
    simp only [H, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hf,a,b⟩,c⟩
      have hr := (Finset.mem_filter.mp hf).2
      exact ⟨hf, classify _ hr.1 a (fun h => c (.inl h)), classify _ hr.2 b (fun h => c (.inr h))⟩
    · rintro ⟨hf,a,b⟩
      simp [hf, Ω, Nat.primeFactorsList_prime a, Nat.primeFactorsList_prime b]
  rw [← eq, add_comm]
  exact (Finset.card_filter_add_card_filter_not (fun n => Ω n = 3 ∨ Ω (n+2) = 3)).symm

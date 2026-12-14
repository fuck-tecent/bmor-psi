import Mathlib

theorem Conjectures.Goldbach.AgocGringTwinAndCousinPrimeLocalLocks : (by
  classical
  exact
    let isOddTwinLow : ℕ → Prop := fun p => Odd p ∧ p.Prime ∧ (p + 2).Prime
    let isOddCousinLow : ℕ → Prop := fun p => Odd p ∧ p.Prime ∧ (p + 4).Prime
    (∀ p : ℕ, isOddTwinLow p → 5 ≤ p → p % 3 = 2) ∧
    (∀ p : ℕ, isOddCousinLow p → 5 ≤ p → p % 3 = 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      (¬ ∃ p q : ℕ, isOddTwinLow p ∧ isOddTwinLow q ∧ p + q = 30 * m + 8) ∧
      (¬ ∃ p q : ℕ, isOddCousinLow p ∧ isOddCousinLow q ∧ p + q = 30 * m + 4))) := by
  dsimp only
  have avoid (n : ℕ) (hn : n.Prime) (d : ℕ) (hd : 1 < d) (hlt : d < n) : n % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have residue (n : ℕ) (hn : n.Prime) : n = 3 ∨ n % 3 ≠ 0 := by
    have := hn.two_le
    by_cases h : 3 < n
    · exact Or.inr (avoid n hn 3 (by decide) h)
    · omega
  have twin (p : ℕ) (hp : Odd p ∧ p.Prime ∧ (p+2).Prime) : p = 3 ∨ p % 3 = 2 := by
    have := residue p hp.2.1
    have h := residue (p+2) hp.2.2
    have h2 := hp.2.1.two_le
    omega
  have cousin (p : ℕ) (hp : Odd p ∧ p.Prime ∧ (p+4).Prime) : p = 3 ∨ p % 3 = 1 := by
    have := residue p hp.2.1
    have h := residue (p+4) hp.2.2
    omega
  refine ⟨fun p hp h => by have := twin p hp; omega, fun p hp h => by have := cousin p hp; omega, ?_⟩
  intro m hm
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    have a := twin p hp
    have b := twin q hq
    have c := avoid p hp.2.1 5 (by decide)
    have d := avoid q hq.2.1 5 (by decide)
    by_cases h : p = 3
    · exact d (by omega) (by omega)
    · exact c (by omega) (by omega)
  · rintro ⟨p,q,hp,hq,he⟩
    have a := cousin p hp
    have b := cousin q hq
    have c := avoid (p+4) hp.2.2 5 (by decide)
    have d := avoid (q+4) hq.2.2 5 (by decide)
    by_cases h : p = 3
    · exact d (by omega) (by omega)
    · exact c (by omega) (by omega)

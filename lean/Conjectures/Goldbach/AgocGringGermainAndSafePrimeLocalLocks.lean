import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AgocGringGermainAndSafePrimeLocalLocks : (by
  classical
  exact
    let isOddGermain : ℕ → Prop := fun p => Odd p ∧ p.Prime ∧ (2 * p + 1).Prime
    let isOddSafe : ℕ → Prop := fun p => Odd p ∧ p.Prime ∧ ((p - 1) / 2).Prime
    (∀ p : ℕ, isOddGermain p → 5 ≤ p → p % 3 = 2) ∧
    (∀ m : ℕ, 1 ≤ m →
      (¬ ∃ p q : ℕ, isOddGermain p ∧ isOddGermain q ∧ p + q = 30 * m + 8) ∧
      (¬ ∃ p q : ℕ, isOddGermain p ∧ isOddGermain q ∧ p + q = 30 * m + 18)) ∧
    (∀ p : ℕ, isOddSafe p → 11 ≤ p → p % 12 = 11) ∧
    (∀ r s : ℕ, Odd r → Odd s →
      ((isOddSafe (2 * r + 1) ∧ isOddSafe (2 * s + 1)) ↔ (isOddGermain r ∧ isOddGermain s)))) := by
  intro G S
  have mod3 (p : ℕ) (hp : G p) (h : 5 ≤ p) : p % 3 = 2 := by
    have a := (Nat.dvd_prime hp.2.1 (m := 3)).mp
    have b := (Nat.dvd_prime hp.2.2 (m := 3)).mp
    by_contra hn
    by_cases hd : p % 3 = 0
    · have := a (Nat.dvd_of_mod_eq_zero hd)
      omega
    have := b (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have dual (r : ℕ) (hr : Odd r) : S (2 * r + 1) ↔ G r := by
    have he : (2 * r + 1 - 1) / 2 = r := by omega
    unfold S G
    rw [he]
    exact ⟨fun h => ⟨hr, h.2.2, h.2.1⟩, fun h => ⟨⟨r, rfl⟩, h.2.2, h.2.1⟩⟩
  refine ⟨mod3, ?_, ?_, fun r s hr hs => and_congr (dual r hr) (dual s hs)⟩
  · intro m hm
    have classify (p : ℕ) (hp : G p) : p = 3 ∨ p % 3 = 2 := by
      by_cases h : 5 ≤ p
      · exact Or.inr (mod3 p hp h)
      obtain ⟨k,hk⟩ := hp.1
      have := hp.2.1.two_le
      omega
    have block (p q : ℕ) (hp : G p) (hq : G q)
        (e : p + q = 30 * m + 8 ∨ p + q = 30 * m + 18) : False := by
      have a := classify p hp
      have b := classify q hq
      by_cases h : p = 3
      · have := (Nat.dvd_prime hq.2.1 (m := 5)).mp (Nat.dvd_of_mod_eq_zero (by omega))
        omega
      have := (Nat.dvd_prime hp.2.1 (m := 5)).mp (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    constructor
    · rintro ⟨p,q,hp,hq,e⟩
      exact block p q hp hq (.inl e)
    · rintro ⟨p,q,hp,hq,e⟩
      exact block p q hp hq (.inr e)
  · intro p hp h
    let r := (p - 1) / 2
    have hr : 5 ≤ r := by unfold r; omega
    have ho : Odd r := hp.2.2.odd_of_ne_two (show r ≠ 2 by omega)
    obtain ⟨k,hk⟩ := hp.1
    have e : 2 * r + 1 = p := by unfold r; omega
    have hg := (dual r ho).mp (e.symm ▸ hp : S (2 * r + 1))
    have := mod3 r hg hr
    obtain ⟨l,hl⟩ := ho
    omega

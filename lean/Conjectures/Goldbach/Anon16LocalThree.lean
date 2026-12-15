import Mathlib
import Conjectures.Goldbach.BealFourBox

/- SPDX-License-Identifier: Apache-2.0
   From the unrestricted theorem of OpenAI/math at d8a83e95f2784780115951f4e26343f0de305676,
   OAI.NumberTheory.Beal.Main, adapted to the project in BealFourBox.B015. -/

/- For the primitive equation of OurGoldbachProofs, manuscript 16, §10,
   a common divisor of the absolute values contradicts primitivity.
   It suffices that the third exponent is at least three. -/

/- The three possible orders of absolute values on the line allow
   a natural-number obstruction to be applied without fixing any signs. -/
private theorem onLine114 (a b c : ℤ) (e : a+b = c) :
    a.natAbs + b.natAbs = c.natAbs ∨
    a.natAbs + c.natAbs = b.natAbs ∨
    b.natAbs + c.natAbs = a.natAbs := by
  omega

private theorem excludeSigned114
    (hB : ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z → a^x + b^y = c^z →
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ a ∧ q ∣ b ∧ q ∣ c)
    (p : ℕ) (h3 : 3 ≤ p) (x y z : ℤ)
    (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (e : x^3 + y^4 = z^p) : False := by
  have hx : 0 < x.natAbs := Int.natAbs_pos.mpr fun h => hn (by simp [h])
  have hy : 0 < y.natAbs := Int.natAbs_pos.mpr fun h => hn (by simp [h])
  have hz : 0 < z.natAbs := Int.natAbs_pos.mpr fun h => hn (by simp [h])
  have no (q : ℕ) (hq : Nat.Prime q) (h1 : q ∣ x.natAbs)
      (h2 : q ∣ y.natAbs) (h4 : q ∣ z.natAbs) : False := by
    have h := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h4
    rw [hg] at h
    exact hq.ne_one (Nat.eq_one_of_dvd_one h)
  have pos := onLine114 _ _ _ e
  simp only [Int.natAbs_pow] at pos
  rcases pos with h | h | h
  · obtain ⟨q,hq,hu,hv,hw⟩ := hB _ _ _ 3 4 p hx hy hz le_rfl (by decide) h3 h
    exact no q hq hu hv hw
  · obtain ⟨q,hq,hu,hw,hv⟩ := hB _ _ _ 3 p 4 hx hz hy le_rfl h3 (by decide) h
    exact no q hq hu hv hw
  · obtain ⟨q,hq,hv,hw,hu⟩ := hB _ _ _ 4 p 3 hy hz hx (by decide) h3 le_rfl h
    exact no q hq hu hv hw

theorem Conjectures.Goldbach.Anon16LocalThree : (by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → 3 ∣ x) := by
  intro p _ hp x y z hg hn he
  exact (excludeSigned114 OAI.NumberTheory.Beal.conjecture p (by omega) x y z hg hn he).elim

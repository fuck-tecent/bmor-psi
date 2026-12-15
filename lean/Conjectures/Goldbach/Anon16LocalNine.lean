import Mathlib
import Conjectures.Goldbach.BealFourBox

/- Consequence of Conjectures.Goldbach.BealFourBox (verified by cyanseek): its folder proves the statement without the box
(OAI.NumberTheory.Beal.conjecture, adapted there from OpenAI/math, Apache-2.0). Only that theorem is used. -/
theorem ZzPair.Anon16LocalNine_of_BealFull (h1 : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z))) :
    (by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → y^2 % 9 = 1 ∨ y^2 % 9 = 7) := by
  have hfull := h1
  have key : ∀ (x y z : ℤ) (a b c : ℕ), 3 ≤ a → 3 ≤ b → 3 ≤ c →
      Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^a + y^b ≠ z^c := by
    intro x y z a b c ha hb hc hg hne heq
    have hx : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hy : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hz : z ≠ 0 := right_ne_zero_of_mul hne
    have hX : 0 < x.natAbs := Int.natAbs_pos.mpr hx
    have hY : 0 < y.natAbs := Int.natAbs_pos.mpr hy
    have hZ : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    have fin : (∃ p : ℕ, Nat.Prime p ∧ p ∣ x.natAbs ∧ p ∣ y.natAbs ∧ p ∣ z.natAbs) → False := by
      rintro ⟨p, hp, h1, h2, h3⟩
      have hd := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
      rw [hg] at hd
      exact hp.one_lt.ne' (Nat.dvd_one.mp hd)
    have ex : x^a = ((x.natAbs^a : ℕ) : ℤ) ∨ x^a = -((x.natAbs^a : ℕ) : ℤ) := by
      have h := Int.natAbs_eq (x^a)
      rwa [Int.natAbs_pow] at h
    have ey : y^b = ((y.natAbs^b : ℕ) : ℤ) ∨ y^b = -((y.natAbs^b : ℕ) : ℤ) := by
      have h := Int.natAbs_eq (y^b)
      rwa [Int.natAbs_pow] at h
    have ez : z^c = ((z.natAbs^c : ℕ) : ℤ) ∨ z^c = -((z.natAbs^c : ℕ) : ℤ) := by
      have h := Int.natAbs_eq (z^c)
      rwa [Int.natAbs_pow] at h
    have hA : 0 < x.natAbs^a := Nat.pow_pos hX
    have hB : 0 < y.natAbs^b := Nat.pow_pos hY
    have hC : 0 < z.natAbs^c := Nat.pow_pos hZ
    generalize hu : x^a = u at ex heq
    generalize hv : y^b = v at ey heq
    generalize hw : z^c = w at ez heq
    generalize hAe : x.natAbs^a = A at ex hA
    generalize hBe : y.natAbs^b = B at ey hB
    generalize hCe : z.natAbs^c = C at ez hC
    have hcases : A + B = C ∨ A + C = B ∨ B + C = A := by omega
    rcases hcases with h | h | h
    · rw [← hAe, ← hBe, ← hCe] at h
      exact fin (hfull _ _ _ a b c hX hY hZ ha hb hc h)
    · rw [← hAe, ← hBe, ← hCe] at h
      obtain ⟨p, hp, h1, h2, h3⟩ := hfull _ _ _ a c b hX hZ hY ha hc hb h
      exact fin ⟨p, hp, h1, h3, h2⟩
    · rw [← hAe, ← hBe, ← hCe] at h
      obtain ⟨p, hp, h1, h2, h3⟩ := hfull _ _ _ b c a hY hZ hX hb hc ha h
      exact fin ⟨p, hp, h3, h1, h2⟩
  intro p hp hp24 x y z hg hne heq
  exact absurd heq (key x y z 3 4 p le_rfl (by norm_num) (by omega) hg hne)

theorem Conjectures.Goldbach.Anon16LocalNine : (by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → y^2 % 9 = 1 ∨ y^2 % 9 = 7) := by
  exact ZzPair.Anon16LocalNine_of_BealFull (fun x y z a b c => OAI.NumberTheory.Beal.conjecture x y z a b c)

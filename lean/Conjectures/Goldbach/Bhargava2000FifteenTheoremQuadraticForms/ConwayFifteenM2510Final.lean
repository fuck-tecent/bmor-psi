import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenM2510Core

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510

theorem represents_1510_twice (u : ℕ) (huodd : (Nat.mod u 2) = 1)
    (hu5 : (Nat.mod u 5) = 2 ∨ (Nat.mod u 5) = 3) :
    ∃ x y z : ℤ, x ^ 2 + 5 * y ^ 2 + 10 * z ^ 2 = 2 * (u : ℤ) := by
  simp only [natRemainder_eq, intRemainder_eq] at *
  obtain ⟨u₀, k, hku, hsf⟩ := Nat.sq_mul_squarefree u
  have hu0 : 0 < u := by omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [show (0 : ℕ) ^ 2 * u₀ = 0 by ring] at hku
    omega
  have hu₀0 : 0 < u₀ := by
    rcases Nat.eq_zero_or_pos u₀ with h | h
    · subst u₀
      simp at hku
      omega
    · exact h
  have hkodd : (HMod.hMod k 2) = 1 := by
    by_contra hk
    have hk2 : 2 ∣ k := by omega
    obtain ⟨j, rfl⟩ := hk2
    have hu2 : 2 ∣ u := ⟨2 * j ^ 2 * u₀, by rw [← hku]; ring⟩
    omega
  have hu₀odd : (HMod.hMod u₀ 2) = 1 := by
    by_contra hu₀2
    have hd : 2 ∣ u₀ := by omega
    exact (by omega : ¬ 2 ∣ u) (hku ▸ hd.mul_left (k ^ 2))
  have hu5n : ¬ 5 ∣ u := by omega
  have hk5n : ¬ 5 ∣ k := by
    intro hk5
    obtain ⟨j, rfl⟩ := hk5
    apply hu5n
    exact ⟨5 * j ^ 2 * u₀, by rw [← hku]; ring⟩
  have hkmod : (HMod.hMod k 5) = 1 ∨ (HMod.hMod k 5) = 2 ∨ (HMod.hMod k 5) = 3 ∨ (HMod.hMod k 5) = 4 := by omega
  have hk25 : (HMod.hMod (k ^ 2) 5) = 1 ∨ (HMod.hMod (k ^ 2) 5) = 4 := by
    have hsquare : (HMod.hMod (k ^ 2) 5) = (HMod.hMod ((HMod.hMod k 5) * (HMod.hMod k 5)) 5) := by
      rw [pow_two, Nat.mul_mod]
    rcases hkmod with h | h | h | h <;> rw [hsquare, h] <;> norm_num
  have hmul5 : (HMod.hMod u 5) = (HMod.hMod ((HMod.hMod (k ^ 2) 5) * (HMod.hMod u₀ 5)) 5) := by
    conv_lhs => rw [← hku]
    rw [Nat.mul_mod]
  have hu₀5 : (HMod.hMod u₀ 5) = 2 ∨ (HMod.hMod u₀ 5) = 3 := by
    rcases hu5 with hu5 | hu5 <;> rcases hk25 with hk25 | hk25
    all_goals rw [hu5, hk25] at hmul5
    all_goals omega
  obtain ⟨x, y, z, hxyz⟩ := represents_1510_twice_core u₀ hu₀odd hu₀5 hsf
  refine ⟨(k : ℤ) * x, (k : ℤ) * y, (k : ℤ) * z, ?_⟩
  have hcast : (k : ℤ) ^ 2 * (u₀ : ℤ) = (u : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hku
  linear_combination ((k : ℤ) ^ 2) * hxyz + 2 * hcast

/-- The good-residue `10u` representation used when clearing a coefficient
divisible by `5`. -/
theorem represents_125_ten_good (u : ℕ) (huodd : (Nat.mod u 2) = 1)
    (hu5 : (Nat.mod u 5) = 2 ∨ (Nat.mod u 5) = 3) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 10 * (u : ℤ) := by
  simp only [natRemainder_eq, intRemainder_eq] at *
  obtain ⟨a, b, c, habc⟩ := represents_1510_twice u huodd hu5
  refine ⟨5 * b, 5 * c, a, ?_⟩
  linear_combination 5 * habc

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510

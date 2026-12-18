import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/bala_fractional_factorials.md#2-primes-not-dividing-d
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBalaFractionalCosetShift : (∀ (D n q : ℕ), 0 < D → Nat.Coprime q D →
      ∃ μ : ℕ, μ < D ∧ Nat.ModEq D (q * μ) n ∧
        ∀ c : ℚ, (∃ a : ℤ, (D : ℚ) * c = a) →
          ∃ t : ℤ, Int.fract (c * n) = c * ((q * μ : ℕ) : ℚ) + t) := by
  intro D n q hD hcop
  letI : NeZero D := ⟨hD.ne'⟩
  let u := ZMod.unitOfCoprime q hcop
  let m : ZMod D := (↑u⁻¹ : ZMod D) * (n : ZMod D)
  have hmod : Nat.ModEq D (q * m.val) n := by
    apply (ZMod.natCast_eq_natCast_iff (q * m.val) n D).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    change (u : ZMod D) * ((↑u⁻¹ : ZMod D) * (n : ZMod D)) = _
    simp [← mul_assoc]
  refine ⟨m.val, ZMod.val_lt m, hmod, ?_⟩
  intro c hc
  obtain ⟨a, ha⟩ := hc
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp hmod
  have hkQ : (n : ℚ) - ((q * m.val : ℕ) : ℚ) = (D : ℚ) * (k : ℚ) := by
    exact_mod_cast hk
  have hmul : c * ((n : ℚ) - ((q * m.val : ℕ) : ℚ)) = (a : ℚ) * (k : ℚ) := by
    rw [hkQ, mul_left_comm c, ← mul_assoc, ha]
  refine ⟨a * k - ⌊c * (n : ℚ)⌋, ?_⟩
  simp only [Int.fract, Int.cast_sub, Int.cast_mul]
  rw [← hmul]
  ring

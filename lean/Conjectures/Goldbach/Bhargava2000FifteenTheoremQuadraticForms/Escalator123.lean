import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary123
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Escalator113

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Ported to the Goldbach toolchain. -/

/-! Universal quaternary extensions of the ternary form x² + 2y² + 3z².
A vector of norm ten supplies the next escalation. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Node123

private theorem avoids_obstruction (v : ℕ) (h16 : HMod.hMod v 16 ≠ 10)
    (h4 : HMod.hMod v 4 ≠ 0) : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) :=
  Ternary.avoids123_of_mod v h16 h4

theorem univ_diag1 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 1 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 1 < n := by omega
        set v : ℕ := n - 1 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 1 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag2 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
        rcases h64 with h64 | h64 | h64 | h64
        ·
          have hpos : 2 < n := by omega
          set v : ℕ := n - 2 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 2 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
        ·
          have hpos : 2 < n := by omega
          set v : ℕ := n - 2 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 2 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
        ·
          have hpos : 8 < n := by omega
          set v : ℕ := n - 8 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 8 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c, (2 : ℤ), by linear_combination h⟩
        ·
          have hpos : 2 < n := by omega
          set v : ℕ := n - 2 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 2 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag3 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 3 < n := by omega
        set v : ℕ := n - 3 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 3 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag4 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 4 < n := by omega
        set v : ℕ := n - 4 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 4 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag5 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 5 < n := by omega
        set v : ℕ := n - 5 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 5 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 6 < n := by omega
        set v : ℕ := n - 6 with hv
        obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
        have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
          rw [hv']
          exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
        have hcast : (v : ℤ) = (n : ℤ) - 6 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 7 < n := by omega
        set v : ℕ := n - 7 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 7 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag8 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 8 < n := by omega
        set v : ℕ := n - 8 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 8 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag9 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 9 < n := by omega
        set v : ℕ := n - 9 with hv
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
          (avoids_obstruction v (by omega) (by omega))
        have hcast : (v : ℤ) = (n : ℤ) - 9 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_diag10 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10
      · rcases hsm with rfl
        · exact ⟨0, 0, 0, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 40 < n := by omega
            set v : ℕ := n - 40 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 40 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c, (2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 10 < n := by omega
            set v : ℕ := n - 10 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 10 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 40 < n := by omega
            set v : ℕ := n - 40 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 40 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c, (2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 10 < n := by omega
            set v : ℕ := n - 10 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 10 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c, (1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc1 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 1 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 6 < n := by omega
        set v : ℕ := n - 6 with hv
        obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
        have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
          rw [hv']
          exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
        have hcast : (v : ℤ) = (n : ℤ) - 6 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc2 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10
      · rcases hsm with rfl
        · exact ⟨0, -1, 0, -2, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 15 < n := by omega
          set v : ℕ := n - 15 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 15 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc3 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10
      · rcases hsm with rfl
        · exact ⟨0, -1, -1, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 24 < n := by omega
          set v : ℕ := n - 24 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 24 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc4 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26
      · rcases hsm with rfl | rfl
        · exact ⟨1, 0, -1, -1, by norm_num⟩
        · exact ⟨1, -1, -1, -2, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 33 < n := by omega
          set v : ℕ := n - 33 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 33 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc5 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 74 ∨ n = 106 ∨ n = 138
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 0, -1, -1, by norm_num⟩
        · exact ⟨0, 0, 3, -1, by norm_num⟩
        · exact ⟨0, 0, 1, -3, by norm_num⟩
        · exact ⟨0, -4, 1, -3, by norm_num⟩
        · exact ⟨0, -1, 6, -2, by norm_num⟩
        · exact ⟨0, 0, -1, -5, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 168 < n := by omega
            set v : ℕ := n - 168 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 168 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c - 2, (3 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 42 < n := by omega
            set v : ℕ := n - 42 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 42 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 168 < n := by omega
            set v : ℕ := n - 168 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 168 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c - 2, (3 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 42 < n := by omega
            set v : ℕ := n - 42 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 42 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42
      · rcases hsm with rfl | rfl | rfl
        · exact ⟨2, 0, 0, -1, by norm_num⟩
        · exact ⟨0, -1, 0, -2, by norm_num⟩
        · exact ⟨0, -3, 0, -2, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 51 < n := by omega
          set v : ℕ := n - 51 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 51 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58
      · rcases hsm with rfl | rfl | rfl | rfl
        · exact ⟨1, -1, 0, -1, by norm_num⟩
        · exact ⟨1, -3, 0, -1, by norm_num⟩
        · exact ⟨0, -1, -3, -1, by norm_num⟩
        · exact ⟨1, -5, 0, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 60 < n := by omega
          set v : ℕ := n - 60 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 60 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc8 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58
      · rcases hsm with rfl | rfl | rfl | rfl
        · exact ⟨0, -1, 0, -1, by norm_num⟩
        · exact ⟨0, -3, 0, -1, by norm_num⟩
        · exact ⟨1, -1, -1, -2, by norm_num⟩
        · exact ⟨0, -5, 0, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 69 < n := by omega
          set v : ℕ := n - 69 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 69 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc9 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74
      · rcases hsm with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, -1, by norm_num⟩
        · exact ⟨1, 0, -2, -1, by norm_num⟩
        · exact ⟨0, 0, -3, -1, by norm_num⟩
        · exact ⟨0, -1, -2, -2, by norm_num⟩
        · exact ⟨0, 0, 5, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 78 < n := by omega
          set v : ℕ := n - 78 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 78 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_zc10 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 2 * z * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74
      · rcases hsm with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 0, 0, -1, by norm_num⟩
        · exact ⟨0, 0, -2, -1, by norm_num⟩
        · exact ⟨0, -1, 0, -2, by norm_num⟩
        · exact ⟨0, -3, 0, -2, by norm_num⟩
        · exact ⟨0, -1, 4, -2, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 87 < n := by omega
          set v : ℕ := n - 87 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 87 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b, c - 1, (3 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc1 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 1 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
        rcases h64 with h64 | h64 | h64 | h64
        ·
          have hpos : 2 < n := by omega
          set v : ℕ := n - 2 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 2 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
        ·
          have hpos : 2 < n := by omega
          set v : ℕ := n - 2 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 2 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
        ·
          have hpos : 8 < n := by omega
          set v : ℕ := n - 8 with hv
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
            (avoids_obstruction v (by omega) (by omega))
          have hcast : (v : ℤ) = (n : ℤ) - 8 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
        ·
          have hpos : 2 < n := by omega
          set v : ℕ := n - 2 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 2 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc2 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 6 < n := by omega
        set v : ℕ := n - 6 with hv
        obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
        have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
          rw [hv']
          exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
        have hcast : (v : ℤ) = (n : ℤ) - 6 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc3 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10
      · rcases hsm with rfl
        · exact ⟨0, 1, 0, -2, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 40 < n := by omega
            set v : ℕ := n - 40 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 40 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 10 < n := by omega
            set v : ℕ := n - 10 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 10 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 40 < n := by omega
            set v : ℕ := n - 40 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 40 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 10 < n := by omega
            set v : ℕ := n - 10 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 10 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc5 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 58
      · rcases hsm with rfl | rfl
        · exact ⟨1, -1, 0, -1, by norm_num⟩
        · exact ⟨1, 0, -2, -3, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 18 < n := by omega
            set v : ℕ := n - 18 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 18 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 18 < n := by omega
            set v : ℕ := n - 18 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 18 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 18 < n := by omega
            set v : ℕ := n - 18 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 18 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 72 < n := by omega
            set v : ℕ := n - 72 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 72 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10
      · rcases hsm with rfl
        · exact ⟨0, -1, 0, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 22 < n := by omega
          set v : ℕ := n - 22 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 22 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 58 ∨ n = 90
      · rcases hsm with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, -1, -1, by norm_num⟩
        · exact ⟨0, 1, 0, -2, by norm_num⟩
        · exact ⟨0, -3, 0, -2, by norm_num⟩
        · exact ⟨0, 0, -3, -3, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 26 < n := by omega
            set v : ℕ := n - 26 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 26 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 104 < n := by omega
            set v : ℕ := n - 104 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 104 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 26 < n := by omega
            set v : ℕ := n - 26 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 26 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 104 < n := by omega
            set v : ℕ := n - 104 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 104 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc9 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 74
      · rcases hsm with rfl | rfl | rfl
        · exact ⟨1, 0, 0, -1, by norm_num⟩
        · exact ⟨1, -1, -2, -1, by norm_num⟩
        · exact ⟨5, -4, 0, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 136 < n := by omega
            set v : ℕ := n - 136 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 136 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 2, c, (2 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 34 < n := by omega
            set v : ℕ := n - 34 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 34 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 34 < n := by omega
            set v : ℕ := n - 34 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 34 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 34 < n := by omega
            set v : ℕ := n - 34 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 34 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_yc10 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26
      · rcases hsm with rfl | rfl
        · exact ⟨0, 0, 0, -1, by norm_num⟩
        · exact ⟨0, -1, -2, -1, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 38 < n := by omega
          set v : ℕ := n - 38 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 38 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 1, c, (2 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc1 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 1 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h10 : (HMod.hMod n 16) = 10
      ·
        have hpos : 6 < n := by omega
        set v : ℕ := n - 6 with hv
        obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
        have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
          rw [hv']
          exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
        have hcast : (v : ℤ) = (n : ℤ) - 6 := by push_cast; omega
        rw [hcast] at h
        exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
      ·
        obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
          (avoids_obstruction n h10 (by omega))
        exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc2 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 74 ∨ n = 106 ∨ n = 138
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 0, 2, -1, by norm_num⟩
        · exact ⟨0, -1, 0, -3, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨0, -3, 0, -4, by norm_num⟩
        · exact ⟨0, 1, -4, -4, by norm_num⟩
        · exact ⟨0, 0, -2, -7, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 168 < n := by omega
            set v : ℕ := n - 168 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 168 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 42 < n := by omega
            set v : ℕ := n - 42 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 42 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 168 < n := by omega
            set v : ℕ := n - 168 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 168 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 42 < n := by omega
            set v : ℕ := n - 42 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 42 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc3 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74
      · rcases hsm with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 1, 0, -2, by norm_num⟩
        · exact ⟨1, -1, -1, -2, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨0, 1, -4, -2, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 78 < n := by omega
          set v : ℕ := n - 78 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 78 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc4 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74 ∨ n = 90 ∨ n = 106 ∨ n = 154 ∨ n = 218 ∨ n = 282 ∨ n = 346 ∨ n = 410
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, 0, -1, -1, by norm_num⟩
        · exact ⟨2, -1, 0, -2, by norm_num⟩
        · exact ⟨0, -1, -2, -2, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨1, 0, -5, -1, by norm_num⟩
        · exact ⟨0, -3, 0, -4, by norm_num⟩
        · exact ⟨0, -5, 0, -4, by norm_num⟩
        · exact ⟨0, -7, 0, -4, by norm_num⟩
        · exact ⟨1, -1, -3, -7, by norm_num⟩
        · exact ⟨1, 0, -1, -9, by norm_num⟩
        · exact ⟨0, 3, -2, -10, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 114 < n := by omega
            set v : ℕ := n - 114 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 114 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 456 < n := by omega
            set v : ℕ := n - 456 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 456 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 114 < n := by omega
            set v : ℕ := n - 114 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 114 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 114 < n := by omega
            set v : ℕ := n - 114 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 114 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc5 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74 ∨ n = 90 ∨ n = 106 ∨ n = 122 ∨ n = 138
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 0, -1, -1, by norm_num⟩
        · exact ⟨0, -1, 0, -2, by norm_num⟩
        · exact ⟨0, 0, 1, -3, by norm_num⟩
        · exact ⟨2, 0, -1, -3, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨0, 2, 1, -5, by norm_num⟩
        · exact ⟨0, -3, 0, -4, by norm_num⟩
        · exact ⟨0, 0, -1, -5, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 150 < n := by omega
          set v : ℕ := n - 150 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 150 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74 ∨ n = 90 ∨ n = 106 ∨ n = 122 ∨ n = 138 ∨ n = 154 ∨ n = 170 ∨ n = 186 ∨ n = 218 ∨ n = 250 ∨ n = 282 ∨ n = 314 ∨ n = 346 ∨ n = 378 ∨ n = 410 ∨ n = 442 ∨ n = 474 ∨ n = 506 ∨ n = 538 ∨ n = 570 ∨ n = 602 ∨ n = 634 ∨ n = 666 ∨ n = 698 ∨ n = 730
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, -1, 0, -1, by norm_num⟩
        · exact ⟨0, -1, -2, -1, by norm_num⟩
        · exact ⟨0, 1, -2, -2, by norm_num⟩
        · exact ⟨2, 0, 0, -3, by norm_num⟩
        · exact ⟨0, -2, 0, -3, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨0, 1, -4, -3, by norm_num⟩
        · exact ⟨0, 2, 0, -5, by norm_num⟩
        · exact ⟨2, 0, 0, -5, by norm_num⟩
        · exact ⟨0, -2, 2, -5, by norm_num⟩
        · exact ⟨2, 0, -2, -5, by norm_num⟩
        · exact ⟨0, -1, 2, -6, by norm_num⟩
        · exact ⟨0, -5, 0, -5, by norm_num⟩
        · exact ⟨0, 1, 0, -7, by norm_num⟩
        · exact ⟨2, -1, 0, -7, by norm_num⟩
        · exact ⟨4, -2, 0, -7, by norm_num⟩
        · exact ⟨0, 2, -4, -7, by norm_num⟩
        · exact ⟨0, -1, -6, -6, by norm_num⟩
        · exact ⟨0, -6, 4, -7, by norm_num⟩
        · exact ⟨2, 1, 0, -9, by norm_num⟩
        · exact ⟨0, -1, 0, -9, by norm_num⟩
        · exact ⟨2, 0, -2, -9, by norm_num⟩
        · exact ⟨4, -1, -2, -9, by norm_num⟩
        · exact ⟨0, -5, 2, -9, by norm_num⟩
        · exact ⟨0, 1, -2, -10, by norm_num⟩
        · exact ⟨0, -6, 0, -9, by norm_num⟩
        · exact ⟨2, 0, 2, -11, by norm_num⟩
        · exact ⟨2, 0, 0, -11, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 186 < n := by omega
            set v : ℕ := n - 186 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 186 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 744 < n := by omega
            set v : ℕ := n - 744 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 744 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 186 < n := by omega
            set v : ℕ := n - 186 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 186 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 744 < n := by omega
            set v : ℕ := n - 744 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 744 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc8 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74 ∨ n = 90 ∨ n = 106 ∨ n = 122 ∨ n = 138 ∨ n = 154 ∨ n = 170 ∨ n = 186 ∨ n = 202 ∨ n = 218 ∨ n = 234 ∨ n = 250 ∨ n = 298 ∨ n = 362 ∨ n = 426 ∨ n = 490 ∨ n = 554 ∨ n = 618 ∨ n = 682 ∨ n = 746 ∨ n = 810 ∨ n = 874 ∨ n = 938 ∨ n = 1002
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 1, -1, by norm_num⟩
        · exact ⟨1, -2, -1, -1, by norm_num⟩
        · exact ⟨2, -1, 0, -2, by norm_num⟩
        · exact ⟨0, -1, -2, -2, by norm_num⟩
        · exact ⟨1, 0, 5, -1, by norm_num⟩
        · exact ⟨1, -1, -1, -3, by norm_num⟩
        · exact ⟨1, -3, 1, -3, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨4, -1, 0, -4, by norm_num⟩
        · exact ⟨0, -3, 0, -4, by norm_num⟩
        · exact ⟨1, 1, 1, -5, by norm_num⟩
        · exact ⟨3, 0, 1, -5, by norm_num⟩
        · exact ⟨0, -5, 0, -4, by norm_num⟩
        · exact ⟨3, -1, -1, -5, by norm_num⟩
        · exact ⟨1, 1, -3, -5, by norm_num⟩
        · exact ⟨0, -5, -4, -4, by norm_num⟩
        · exact ⟨1, 2, 1, -7, by norm_num⟩
        · exact ⟨1, -1, -1, -7, by norm_num⟩
        · exact ⟨1, 0, 13, -1, by norm_num⟩
        · exact ⟨1, -1, -5, -7, by norm_num⟩
        · exact ⟨1, 1, 1, -9, by norm_num⟩
        · exact ⟨7, 0, 1, -9, by norm_num⟩
        · exact ⟨3, -4, 1, -9, by norm_num⟩
        · exact ⟨0, 3, -2, -10, by norm_num⟩
        · exact ⟨0, -1, -2, -10, by norm_num⟩
        · exact ⟨3, 1, 1, -11, by norm_num⟩
        · exact ⟨1, -2, 1, -11, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 258 < n := by omega
            set v : ℕ := n - 258 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 258 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 258 < n := by omega
            set v : ℕ := n - 258 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 258 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 1032 < n := by omega
            set v : ℕ := n - 1032 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 1032 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 258 < n := by omega
            set v : ℕ := n - 258 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 258 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc9 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74 ∨ n = 90 ∨ n = 106 ∨ n = 122 ∨ n = 138 ∨ n = 154 ∨ n = 170 ∨ n = 186 ∨ n = 202 ∨ n = 218 ∨ n = 234 ∨ n = 250 ∨ n = 266 ∨ n = 282
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, -1, by norm_num⟩
        · exact ⟨0, -2, -1, -1, by norm_num⟩
        · exact ⟨0, -1, 0, -2, by norm_num⟩
        · exact ⟨3, -1, -1, -2, by norm_num⟩
        · exact ⟨0, 1, 1, -3, by norm_num⟩
        · exact ⟨0, 0, -1, -3, by norm_num⟩
        · exact ⟨1, 0, -2, -3, by norm_num⟩
        · exact ⟨0, 1, -3, -3, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨0, 0, -7, -1, by norm_num⟩
        · exact ⟨0, -3, 0, -4, by norm_num⟩
        · exact ⟨4, -3, 0, -4, by norm_num⟩
        · exact ⟨0, 0, 1, -5, by norm_num⟩
        · exact ⟨3, 0, 0, -5, by norm_num⟩
        · exact ⟨0, -1, -1, -5, by norm_num⟩
        · exact ⟨0, -2, -1, -5, by norm_num⟩
        · exact ⟨0, 0, -3, -5, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        ·
          have hpos : 294 < n := by omega
          set v : ℕ := n - 294 with hv
          obtain ⟨v', hv'⟩ : ∃ t, v = 4 * t := ⟨v / 4, by omega⟩
          have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
            rw [hv']
            exact Ternary.avoids123_four_mul _ (avoids_obstruction v' (by omega) (by omega))
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
          have hcast : (v : ℤ) = (n : ℤ) - 294 := by push_cast; omega
          rw [hcast] at h
          exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

theorem univ_dc10 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * w + 3 * z ^ 2 + 2 * z * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases hsm : n = 10 ∨ n = 26 ∨ n = 42 ∨ n = 58 ∨ n = 74 ∨ n = 90 ∨ n = 106 ∨ n = 122 ∨ n = 138 ∨ n = 154 ∨ n = 170 ∨ n = 186 ∨ n = 202 ∨ n = 218 ∨ n = 234 ∨ n = 250 ∨ n = 266 ∨ n = 282 ∨ n = 298 ∨ n = 314 ∨ n = 330 ∨ n = 362 ∨ n = 394 ∨ n = 426 ∨ n = 458 ∨ n = 490 ∨ n = 522 ∨ n = 554 ∨ n = 586 ∨ n = 618 ∨ n = 650 ∨ n = 682 ∨ n = 714 ∨ n = 746 ∨ n = 778 ∨ n = 810 ∨ n = 842 ∨ n = 874 ∨ n = 906 ∨ n = 938 ∨ n = 970 ∨ n = 1002 ∨ n = 1034 ∨ n = 1066 ∨ n = 1098 ∨ n = 1130 ∨ n = 1162 ∨ n = 1194 ∨ n = 1226 ∨ n = 1258 ∨ n = 1290
      · rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, 0, 0, -1, by norm_num⟩
        · exact ⟨0, 0, -2, -1, by norm_num⟩
        · exact ⟨2, 1, 0, -2, by norm_num⟩
        · exact ⟨0, 1, -2, -2, by norm_num⟩
        · exact ⟨2, -3, 0, -2, by norm_num⟩
        · exact ⟨0, 0, 0, -3, by norm_num⟩
        · exact ⟨4, 0, 0, -3, by norm_num⟩
        · exact ⟨0, -1, -2, -3, by norm_num⟩
        · exact ⟨2, -2, -2, -3, by norm_num⟩
        · exact ⟨0, 1, 0, -4, by norm_num⟩
        · exact ⟨0, -1, 0, -4, by norm_num⟩
        · exact ⟨4, -1, 0, -4, by norm_num⟩
        · exact ⟨0, -3, 0, -4, by norm_num⟩
        · exact ⟨0, 0, -8, -1, by norm_num⟩
        · exact ⟨0, 1, 2, -5, by norm_num⟩
        · exact ⟨0, 0, 0, -5, by norm_num⟩
        · exact ⟨2, -1, 0, -5, by norm_num⟩
        · exact ⟨0, 0, -2, -5, by norm_num⟩
        · exact ⟨0, -3, 0, -5, by norm_num⟩
        · exact ⟨0, -4, 2, -5, by norm_num⟩
        · exact ⟨0, -3, -2, -5, by norm_num⟩
        · exact ⟨0, -1, 2, -6, by norm_num⟩
        · exact ⟨0, -9, 0, -4, by norm_num⟩
        · exact ⟨4, -1, -2, -6, by norm_num⟩
        · exact ⟨2, 2, 2, -7, by norm_num⟩
        · exact ⟨0, 0, 0, -7, by norm_num⟩
        · exact ⟨4, -1, 0, -7, by norm_num⟩
        · exact ⟨2, -3, 0, -7, by norm_num⟩
        · exact ⟨2, 1, -4, -7, by norm_num⟩
        · exact ⟨0, -4, -2, -7, by norm_num⟩
        · exact ⟨0, -5, -2, -7, by norm_num⟩
        · exact ⟨0, 0, -6, -7, by norm_num⟩
        · exact ⟨0, -5, -4, -7, by norm_num⟩
        · exact ⟨0, 4, 2, -9, by norm_num⟩
        · exact ⟨2, 3, 0, -9, by norm_num⟩
        · exact ⟨0, 0, 0, -9, by norm_num⟩
        · exact ⟨0, 1, -2, -9, by norm_num⟩
        · exact ⟨4, 0, -2, -9, by norm_num⟩
        · exact ⟨2, -2, -2, -9, by norm_num⟩
        · exact ⟨6, -2, -2, -9, by norm_num⟩
        · exact ⟨4, 1, 2, -10, by norm_num⟩
        · exact ⟨0, -3, -4, -9, by norm_num⟩
        · exact ⟨0, 1, -2, -10, by norm_num⟩
        · exact ⟨4, -3, 2, -10, by norm_num⟩
        · exact ⟨0, -3, -6, -9, by norm_num⟩
        · exact ⟨0, -3, -2, -10, by norm_num⟩
        · exact ⟨0, 3, 0, -11, by norm_num⟩
        · exact ⟨2, 1, 0, -11, by norm_num⟩
        · exact ⟨4, 0, 0, -11, by norm_num⟩
        · exact ⟨2, -3, 4, -11, by norm_num⟩
        · exact ⟨0, -1, -2, -11, by norm_num⟩
      · by_cases h10 : (HMod.hMod n 16) = 10
        · have h64 : (HMod.hMod n 64) = 10 ∨ (HMod.hMod n 64) = 26 ∨ (HMod.hMod n 64) = 42 ∨ (HMod.hMod n 64) = 58 := by omega
          rcases h64 with h64 | h64 | h64 | h64
          ·
            have hpos : 1320 < n := by omega
            set v : ℕ := n - 1320 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 1320 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 330 < n := by omega
            set v : ℕ := n - 330 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 330 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
          ·
            have hpos : 1320 < n := by omega
            set v : ℕ := n - 1320 with hv
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega)
              (avoids_obstruction v (by omega) (by omega))
            have hcast : (v : ℤ) = (n : ℤ) - 1320 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 2, c - 2 * 2, (6 * 2 : ℤ), by linear_combination h⟩
          ·
            have hpos : 330 < n := by omega
            set v : ℕ := n - 330 with hv
            obtain ⟨v', hv'⟩ : ∃ t, v = 16 * t := ⟨v / 16, by omega⟩
            have havoid : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
              rw [hv']
              have h16 : (16 : ℕ) * v' = 4 * (4 * v') := by ring
              rw [h16]
              exact Ternary.avoids123_four_mul _ (Ternary.avoids123_four_mul _
                (avoids_obstruction v' (by omega) (by omega)))
            obtain ⟨a, b, c, h⟩ := Ternary.represents_123 v (by omega) havoid
            have hcast : (v : ℤ) = (n : ℤ) - 330 := by push_cast; omega
            rw [hcast] at h
            exact ⟨a, b - 3 * 1, c - 2 * 1, (6 * 1 : ℤ), by linear_combination h⟩
        ·
          obtain ⟨a, b, c, h⟩ := Ternary.represents_123 n hn
            (avoids_obstruction n h10 (by omega))
          exact ⟨a, b, c, 0, by linear_combination h⟩

lemma evalQ_diag123 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,0;0,0,3,0;0,0,0,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma evalQ_zc123 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,0;0,0,3,1;0,0,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2 + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma evalQ_yc123 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 3 + 3 * x 2 ^ 2 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma evalQ_dc123 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,3,1;0,1,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 1 * x 3 + 3 * x 2 ^ 2
        + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_of_poly4 {M : Matrix (Fin 4) (Fin 4) ℤ}
    (f : ℤ → ℤ → ℤ → ℤ → ℤ)
    (hev : ∀ x : Fin 4 → ℤ, evalQ M x = f (x 0) (x 1) (x 2) (x 3))
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ, f x y z w = (n : ℤ)) :
    IsUniversal M := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [hev]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  exact h

lemma phantom_yc4 : ¬ Represents !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,4] (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_yc123] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  rcases Int.even_or_odd w with ⟨W, hW⟩ | ⟨W, hW⟩
  ·
    rw [hW] at hv
    have h14 : 14 * W ^ 2 ≤ 10 := by
      nlinarith [sq_nonneg x, sq_nonneg (y + W), sq_nonneg z]
    have hWsq : W ^ 2 = 0 := by
      have := sq_nonneg W
      omega
    have hW0 : W = 0 := sq_eq_zero_iff.mp hWsq
    have h10 : x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = 10 := by
      rw [hW0] at hv
      linear_combination hv
    exact Ternary.not_represents_123_of_mod16 (by norm_num) ⟨x, y, z, h10⟩
  ·
    have hdec : ∀ a b c d : ZMod 8,
        a ^ 2 + 2 * b ^ 2 + 2 * b * (2 * d + 1) + 3 * c ^ 2
          + 4 * (2 * d + 1) ^ 2 ≠ 2 := by decide
    rw [hW] at hv
    have hcast := congrArg (fun t : ℤ => (t : ZMod 8)) hv
    push_cast at hcast
    have h8 : (10 : ZMod 8) = 2 := by decide
    rw [h8] at hcast
    exact hdec _ _ _ _ hcast

lemma phantom_yc8 : ¬ Represents !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,8] (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_yc123] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  rcases Int.even_or_odd w with ⟨W, hW⟩ | ⟨W, hW⟩
  · rw [hW] at hv
    have h30 : 30 * W ^ 2 ≤ 10 := by
      nlinarith [sq_nonneg x, sq_nonneg (y + W), sq_nonneg z]
    have hWsq : W ^ 2 = 0 := by
      have := sq_nonneg W
      omega
    have hW0 : W = 0 := sq_eq_zero_iff.mp hWsq
    have h10 : x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = 10 := by
      rw [hW0] at hv
      linear_combination hv
    exact Ternary.not_represents_123_of_mod16 (by norm_num) ⟨x, y, z, h10⟩
  · have hdec : ∀ a b c d : ZMod 8,
        a ^ 2 + 2 * b ^ 2 + 2 * b * (2 * d + 1) + 3 * c ^ 2
          + 8 * (2 * d + 1) ^ 2 ≠ 2 := by decide
    rw [hW] at hv
    have hcast := congrArg (fun t : ℤ => (t : ZMod 8)) hv
    push_cast at hcast
    have h8 : (10 : ZMod 8) = 2 := by decide
    rw [h8] at hcast
    exact hdec _ _ _ _ hcast

lemma phantom_dc7 : ¬ Represents !![1,0,0,0;0,2,0,1;0,0,3,1;0,1,1,7] (10 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_dc123] at hv
  set x := v 0; set y := v 1; set z := v 2; set w := v 3
  rcases Int.even_or_odd w with ⟨W, hW⟩ | ⟨W, hW⟩
  ·
    rw [hW] at hv
    have h3 : 3 * x ^ 2 + 6 * (y + W) ^ 2 + (3 * z + 2 * W) ^ 2 + 74 * W ^ 2 = 30 := by
      linear_combination 3 * hv
    have h74 : 74 * W ^ 2 ≤ 30 := by
      nlinarith [sq_nonneg x, sq_nonneg (y + W), sq_nonneg (3 * z + 2 * W)]
    have hWsq : W ^ 2 = 0 := by
      have := sq_nonneg W
      omega
    have hW0 : W = 0 := sq_eq_zero_iff.mp hWsq
    have h10 : x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = 10 := by
      rw [hW0] at hv
      linear_combination hv
    exact Ternary.not_represents_123_of_mod16 (by norm_num) ⟨x, y, z, h10⟩
  · have hdec : ∀ a b c d : ZMod 8,
        a ^ 2 + 2 * b ^ 2 + 2 * b * (2 * d + 1) + 3 * c ^ 2
          + 2 * c * (2 * d + 1) + 7 * (2 * d + 1) ^ 2 ≠ 2 := by decide
    rw [hW] at hv
    have hcast := congrArg (fun t : ℤ => (t : ZMod 8)) hv
    push_cast at hcast
    have h8 : (10 : ZMod 8) = 2 := by decide
    rw [h8] at hcast
    exact hdec _ _ _ _ hcast

set_option maxHeartbeats 3200000 in

theorem embeds_quaternary_of_123 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,0;0,0,3] Q) (h10 : Represents Q 10) :
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 10 ∧
      EmbedsGram !![1,0,0,0;0,2,0,0;0,0,3,0;0,0,0,k] Q) ∨
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 10 ∧
      EmbedsGram !![1,0,0,0;0,2,0,0;0,0,3,1;0,0,1,k] Q) ∨
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 10 ∧
      EmbedsGram !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,k] Q ∧
      Represents !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,k] (10 : ℤ)) ∨
    (∃ k : ℤ, 1 ≤ k ∧ k ≤ 10 ∧
      EmbedsGram !![1,0,0,0;0,2,0,1;0,0,3,1;0,1,1,k] Q ∧
      Represents !![1,0,0,0;0,2,0,1;0,0,3,1;0,1,1,k] (10 : ℤ)) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 10) h10
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 2 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 0 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 3 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 10 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,2,0,b; 0,0,3,c; a,b,c,10] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h02
    · simp [hadef]
    · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 1]
      simpa using h01
    · simpa using h11
    · simpa using h12
    · simp [hbdef]
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 2]
      simpa using h02
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 2]
      simpa using h12
    · simpa using h22
    · simp [hcdef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨0, by norm_num⟩ : Fin 4)) = (0 : Fin 4) from rfl, hsym 0 3]
      simp [hadef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨1, by norm_num⟩ : Fin 4)) = (1 : Fin 4) from rfl, hsym 1 3]
      simp [hbdef]
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = (3 : Fin 4) from rfl,
        show ((⟨2, by norm_num⟩ : Fin 4)) = (2 : Fin 4) from rfl, hsym 2 3]
      simp [hcdef]
    · simpa using h33
  have hembed₀ : EmbedsGram !![1,0,0,a; 0,2,0,b; 0,0,3,c; a,b,c,10] Q :=
    ⟨V', by rw [← hPmat]⟩
  clear hPmat h00 h01 h02 h11 h12 h22 h33 hsym
  obtain ⟨a, b, c, hembed⟩ : ∃ x y z : ℤ,
      EmbedsGram !![1,0,0,x; 0,2,0,y; 0,0,3,z; x,y,z,10] Q := ⟨a, b, c, hembed₀⟩
  obtain ⟨qb, rb, hqb, hrb⟩ : ∃ q r : ℤ, b = 2 * q + r ∧ (r = 0 ∨ r = 1) :=
    ⟨b / 2, (HMod.hMod b 2), by omega, by omega⟩
  obtain ⟨qc, rc, hqc, hrc⟩ : ∃ q r : ℤ, c = 3 * q + r ∧ (r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨c / 3, (HMod.hMod c 3), by omega, by omega⟩
  rw [hqb, hqc] at hembed
  rcases hrb with rfl | rfl <;> rcases hrc with rfl | rfl | rfl
  ·
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
        * !![1,0,0,a; 0,2,0,(2*qb+0); 0,0,3,(3*qc+0); a,(2*qb+0),(3*qc+0),10]
        * (!![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1])ᵀ
        = !![1,0,0,0; 0,2,0,0; 0,0,3,0; 0,0,0, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (!![1,0,0,0; 0,2,0,0; 0,0,3,0; 0,0,0, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*0]) v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk0 : 0 ≤ 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*0 := by
      have hval := hpsd'' ![0, 0, 0, 1]
      simp [evalQ, Fin.sum_univ_four] at hval
      nlinarith [hval]
    have hkne : (10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*0) ≠ 0 := by
      intro h0
      refine Ternary.not_represents_123_of_mod16 (n := 10) (by norm_num) ?_
      exact ⟨a, qb, qc, by nlinarith [h0]⟩
    refine Or.inl ⟨10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*0, ?_, ?_, hconj⟩
    · rcases lt_or_eq_of_le hk0 with h' | h'
      · nlinarith [Int.add_one_le_iff.mpr h']
      · exact absurd h'.symm hkne
    · nlinarith [sq_nonneg a, sq_nonneg qb, sq_nonneg qc]
  ·
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
        * !![1,0,0,a; 0,2,0,(2*qb+0); 0,0,3,(3*qc+1); a,(2*qb+0),(3*qc+1),10]
        * (!![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1])ᵀ
        = !![1,0,0,0; 0,2,0,0; 0,0,3,1; 0,0,1, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (!![1,0,0,0; 0,2,0,0; 0,0,3,1; 0,0,1, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*1]) v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 9 * (10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*1) - 3 := by
      have hval := hpsd'' ![0, 0, 1, -3]
      simp [evalQ, Fin.sum_univ_four] at hval
      nlinarith [hval]
    have hrep10 : Represents (!![1,0,0,0; 0,2,0,0; 0,0,3,1; 0,0,1, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*1]) (10 : ℤ) := by
      refine ⟨![a, qb, qc, 1], ?_⟩
      simp [evalQ, Fin.sum_univ_four]
      ring
    refine Or.inr (Or.inl ⟨10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 2*qc*1, by omega, ?_, hconj⟩)
    have hq1 : 0 ≤ qc * (3 * qc + 2) := by
      rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
    have hb1 : 0 ≤ qb * qb := by
      rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
    nlinarith [sq_nonneg a, hq1, hb1]
  ·
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-qb,-(qc+1),1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-qb,-(qc+1),1]
        * !![1,0,0,a; 0,2,0,(2*qb+0); 0,0,3,(3*qc+2); a,(2*qb+0),(3*qc+2),10]
        * (!![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-qb,-(qc+1),1])ᵀ
        = !![1,0,0,0; 0,2,0,0; 0,0,3,1; 0,0,1, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 4*qc - 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (!![1,0,0,0; 0,2,0,0; 0,0,3,1; 0,0,1, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 4*qc - 1]) v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 9 * (10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 4*qc - 1) - 3 := by
      have hval := hpsd'' ![0, 0, 1, -3]
      simp [evalQ, Fin.sum_univ_four] at hval
      nlinarith [hval]
    have hrep10 : Represents (!![1,0,0,0; 0,2,0,0; 0,0,3,1; 0,0,1, 10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 4*qc - 1]) (10 : ℤ) := by
      refine ⟨![a, qb, -(qc+1), 1], ?_⟩
      simp [evalQ, Fin.sum_univ_four]
      ring
    refine Or.inr (Or.inl ⟨10 - a^2 - 2*qb^2 - 2*qb*0 - 3*qc^2 - 4*qc - 1, by omega, ?_, hconj⟩)
    have hq1 : 0 ≤ (qc + 1) * (3 * qc + 1) := by
      rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
    have hb1 : 0 ≤ qb * qb := by
      rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
    nlinarith [sq_nonneg a, hq1, hb1]
  ·
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
        * !![1,0,0,a; 0,2,0,(2*qb+1); 0,0,3,(3*qc+0); a,(2*qb+1),(3*qc+0),10]
        * (!![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1])ᵀ
        = !![1,0,0,0; 0,2,0,1; 0,0,3,0; 0,1,0, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (!![1,0,0,0; 0,2,0,1; 0,0,3,0; 0,1,0, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*0]) v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 4 * (10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*0) - 2 := by
      have hval := hpsd'' ![0, 1, 0, -2]
      simp [evalQ, Fin.sum_univ_four] at hval
      nlinarith [hval]
    have hrep10 : Represents (!![1,0,0,0; 0,2,0,1; 0,0,3,0; 0,1,0, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*0]) (10 : ℤ) := by
      refine ⟨![a, qb, qc, 1], ?_⟩
      simp [evalQ, Fin.sum_univ_four]
      ring
    refine Or.inr (Or.inr (Or.inl ⟨10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*0, by omega, ?_, hconj, hrep10⟩))
    have hq1 : 0 ≤ qc * qc := by
      rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
    have hb1 : 0 ≤ qb * (qb + 1) := by
      rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
    nlinarith [sq_nonneg a, hq1, hb1]
  ·
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
        * !![1,0,0,a; 0,2,0,(2*qb+1); 0,0,3,(3*qc+1); a,(2*qb+1),(3*qc+1),10]
        * (!![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1])ᵀ
        = !![1,0,0,0; 0,2,0,1; 0,0,3,1; 0,1,1, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (!![1,0,0,0; 0,2,0,1; 0,0,3,1; 0,1,1, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*1]) v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 4 * (10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*1) - 3 := by
      have hval := hpsd'' ![0, 1, 1, -2]
      simp [evalQ, Fin.sum_univ_four] at hval
      nlinarith [hval]
    have hrep10 : Represents (!![1,0,0,0; 0,2,0,1; 0,0,3,1; 0,1,1, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*1]) (10 : ℤ) := by
      refine ⟨![a, qb, qc, 1], ?_⟩
      simp [evalQ, Fin.sum_univ_four]
      ring
    refine Or.inr (Or.inr (Or.inr ⟨10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 2*qc*1, by omega, ?_, hconj, hrep10⟩))
    have hq1 : 0 ≤ qc * (3 * qc + 2) := by
      rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
    have hb1 : 0 ≤ qb * (qb + 1) := by
      rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
    nlinarith [sq_nonneg a, hq1, hb1]
  ·
    have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-qb,-(qc+1),1]
    have hUP : !![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-qb,-(qc+1),1]
        * !![1,0,0,a; 0,2,0,(2*qb+1); 0,0,3,(3*qc+2); a,(2*qb+1),(3*qc+2),10]
        * (!![1,0,0,0; 0,1,0,0; 0,0,-1,0; -a,-qb,-(qc+1),1])ᵀ
        = !![1,0,0,0; 0,2,0,1; 0,0,3,1; 0,1,1, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 4*qc - 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
        ring
    rw [hUP] at hconj
    have hpsd'' : ∀ v : Fin 4 → ℤ, 0 ≤ evalQ (!![1,0,0,0; 0,2,0,1; 0,0,3,1; 0,1,1, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 4*qc - 1]) v := by
      obtain ⟨W, hW⟩ := hconj
      intro v
      rw [← hW, Fifteen.evalQ_pullback]
      exact Fifteen.IsPositiveQ.psd hpos _
    have hk1 : 0 ≤ 4 * (10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 4*qc - 1) - 3 := by
      have hval := hpsd'' ![0, 1, 1, -2]
      simp [evalQ, Fin.sum_univ_four] at hval
      nlinarith [hval]
    have hrep10 : Represents (!![1,0,0,0; 0,2,0,1; 0,0,3,1; 0,1,1, 10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 4*qc - 1]) (10 : ℤ) := by
      refine ⟨![a, qb, -(qc+1), 1], ?_⟩
      simp [evalQ, Fin.sum_univ_four]
      ring
    refine Or.inr (Or.inr (Or.inr ⟨10 - a^2 - 2*qb^2 - 2*qb*1 - 3*qc^2 - 4*qc - 1, by omega, ?_, hconj, hrep10⟩))
    have hq1 : 0 ≤ (qc + 1) * (3 * qc + 1) := by
      rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
    have hb1 : 0 ≤ qb * (qb + 1) := by
      rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
    nlinarith [sq_nonneg a, hq1, hb1]

theorem universal_diag123_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,3,0;0,0,0,k] Q) :
    IsUniversal Q := by
  interval_cases k
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 1) univ_diag1)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 2) univ_diag2)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 3) univ_diag3)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 4) univ_diag4)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 5) univ_diag5)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 6) univ_diag6)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 7) univ_diag7)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 8) univ_diag8)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 9) univ_diag9)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_diag123 10) univ_diag10)

theorem universal_zc123_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (h : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,3,1;0,0,1,k] Q) :
    IsUniversal Q := by
  interval_cases k
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 1) univ_zc1)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 2) univ_zc2)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 3) univ_zc3)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 4) univ_zc4)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 5) univ_zc5)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 6) univ_zc6)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 7) univ_zc7)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 8) univ_zc8)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 9) univ_zc9)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_zc123 10) univ_zc10)

theorem universal_yc123_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (h : EmbedsGram !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,k] Q)
    (hrep : Represents !![1,0,0,0;0,2,0,1;0,0,3,0;0,1,0,k] (10 : ℤ)) :
    IsUniversal Q := by
  interval_cases k
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 1) univ_yc1)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 2) univ_yc2)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 3) univ_yc3)
  · exact absurd hrep phantom_yc4
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 5) univ_yc5)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 6) univ_yc6)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 7) univ_yc7)
  · exact absurd hrep phantom_yc8
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 9) univ_yc9)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_yc123 10) univ_yc10)

theorem universal_dc123_child {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    {k : ℤ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (h : EmbedsGram !![1,0,0,0;0,2,0,1;0,0,3,1;0,1,1,k] Q)
    (hrep : Represents !![1,0,0,0;0,2,0,1;0,0,3,1;0,1,1,k] (10 : ℤ)) :
    IsUniversal Q := by
  interval_cases k
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 1) univ_dc1)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 2) univ_dc2)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 3) univ_dc3)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 4) univ_dc4)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 5) univ_dc5)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 6) univ_dc6)
  · exact absurd hrep phantom_dc7
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 8) univ_dc8)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 9) univ_dc9)
  · exact h.isUniversal (isUniversal_of_poly4 _ (evalQ_dc123 10) univ_dc10)

theorem universal_of_embeds_123 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,0;0,0,3] Q) (h10 : Represents Q 10) :
    IsUniversal Q := by
  rcases embeds_quaternary_of_123 hs hpos h h10 with
    ⟨k, hk1, hk10, hemb⟩ | ⟨k, hk1, hk10, hemb⟩ |
    ⟨k, hk1, hk10, hemb, hrep⟩ | ⟨k, hk1, hk10, hemb, hrep⟩
  · exact universal_diag123_child hk1 hk10 hemb
  · exact universal_zc123_child hk1 hk10 hemb
  · exact universal_yc123_child hk1 hk10 hemb hrep
  · exact universal_dc123_child hk1 hk10 hemb hrep

end Node123

theorem nodeClosed_123 : NodeClosed !![1,0,0;0,2,0;0,0,3] 10 :=
  fun hs hpos h h10 => Node123.universal_of_embeds_123 hs hpos h h10

theorem conway_fifteen_of_two_nodes
    (H125 : NodeClosed₂ !![1,0,0;0,2,0;0,0,5] 10 15)
    (HN1 : NodeClosed₂ !![1,0,0;0,2,1;0,1,4] 7 10)
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : Q.IsSymm) (hpos : IsPositiveQ Q) :
    IsUniversal Q ↔ ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k :=
  conway_fifteen_of_nodes nodeClosed_113 nodeClosed_123 H125 HN1 Q hsymm hpos

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

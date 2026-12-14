import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.CoreBase

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Ported to the Goldbach toolchain. -/

/-! The form x² + 2y² + 3z² represents precisely the positive integers outside
the families 4ᵃ(16b + 10). Its construction uses a three-square representation
of 6n with sign and parity conditions giving integral coordinates. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Ternary

theorem repr123_of_pattern {m A B C : ℤ} (h : A ^ 2 + B ^ 2 + C ^ 2 = 6 * m)
    (h1 : (6 : ℤ) ∣ B - A) (h2 : (6 : ℤ) ∣ A + B - C) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = m := by
  obtain ⟨z, hz⟩ := h1
  obtain ⟨w, hw⟩ := h2
  have hB : B = A + 6 * z := by linarith
  subst hB
  have hC : C = 2 * A + 6 * z - 6 * w := by linarith
  subst hC
  refine ⟨A + 3 * z - 2 * w, w, z, ?_⟩
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h6 ?_
  linear_combination h

lemma sign_to_one {v : ℤ} (h3 : ¬ (3 : ℤ) ∣ v) :
    ∃ w : ℤ, (w = v ∨ w = -v) ∧ (Int.emod w 3) = 1 := by
  simp only [intRemainder_eq] at *
  have hv3 : (HMod.hMod v 3) = 1 ∨ (HMod.hMod v 3) = 2 := by omega
  rcases hv3 with h | h
  · exact ⟨v, Or.inl rfl, h⟩
  · exact ⟨-v, Or.inr rfl, by omega⟩

lemma sign_to_two {v : ℤ} (h3 : ¬ (3 : ℤ) ∣ v) :
    ∃ w : ℤ, (w = v ∨ w = -v) ∧ (Int.emod w 3) = 2 := by
  simp only [intRemainder_eq] at *
  have hv3 : (HMod.hMod v 3) = 1 ∨ (HMod.hMod v 3) = 2 := by omega
  rcases hv3 with h | h
  · exact ⟨-v, Or.inr rfl, by omega⟩
  · exact ⟨v, Or.inl rfl, h⟩

lemma coprime_three_of_sum {m a b c : ℤ} (hm3 : ¬ (3 : ℤ) ∣ m)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 6 * m) :
    ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b ∧ ¬ (3 : ℤ) ∣ c := by
  have hsum : (HMod.hMod (a ^ 2 + b ^ 2 + c ^ 2) 3) = 0 := by omega
  rcases sq_mod_three a with ⟨ha2, ha⟩ | ⟨ha2, ha⟩ <;>
    rcases sq_mod_three b with ⟨hb2, hb⟩ | ⟨hb2, hb⟩ <;>
      rcases sq_mod_three c with ⟨hc2, hc⟩ | ⟨hc2, hc⟩
  ·
    exfalso
    obtain ⟨a', rfl⟩ : ∃ t, a = 3 * t := ⟨a / 3, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ t, b = 3 * t := ⟨b / 3, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ t, c = 3 * t := ⟨c / 3, by omega⟩
    have h9 : 3 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 2 * m := by linarith
    have h3m : (3 : ℤ) ∣ 2 * m := ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, h9.symm⟩
    omega
  all_goals first
    | (exact ⟨by omega, by omega, by omega⟩)
    | (exfalso; omega)

lemma pattern_of_slots {m p q r : ℤ} (h : p ^ 2 + q ^ 2 + r ^ 2 = 6 * m)
    (hpq : (Int.emod p 2) = (Int.emod q 2)) (hr2 : (Int.emod r 2) = 0)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q) (h3r : ¬ (3 : ℤ) ∣ r) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 6 * m ∧
      (6 : ℤ) ∣ B - A ∧ (6 : ℤ) ∣ A + B - C := by
  simp only [intRemainder_eq] at *
  obtain ⟨A, hAe, hA3⟩ := sign_to_one h3p
  obtain ⟨B, hBe, hB3⟩ := sign_to_one h3q
  obtain ⟨C, hCe, hC3⟩ := sign_to_two h3r
  simp only [intRemainder_eq] at hA3 hB3 hC3
  have hA2 : A ^ 2 = p ^ 2 := by rcases hAe with rfl | rfl <;> ring
  have hB2 : B ^ 2 = q ^ 2 := by rcases hBe with rfl | rfl <;> ring
  have hC2 : C ^ 2 = r ^ 2 := by rcases hCe with rfl | rfl <;> ring
  have hApar : (HMod.hMod A 2) = (HMod.hMod p 2) := by rcases hAe with rfl | rfl <;> omega
  have hBpar : (HMod.hMod B 2) = (HMod.hMod q 2) := by rcases hBe with rfl | rfl <;> omega
  have hCpar : (HMod.hMod C 2) = 0 := by rcases hCe with rfl | rfl <;> omega
  refine ⟨A, B, C, by linear_combination h + hA2 + hB2 + hC2, by omega, by omega⟩

theorem exists_pattern {m : ℤ} (hm3 : ¬ (3 : ℤ) ∣ m) {a b c : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 6 * m) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 6 * m ∧
      (6 : ℤ) ∣ B - A ∧ (6 : ℤ) ∣ A + B - C := by
  obtain ⟨h3a, h3b, h3c⟩ := coprime_three_of_sum hm3 h
  rcases Int.even_or_odd a with ⟨s, hs⟩ | ⟨s, hs⟩ <;>
    rcases Int.even_or_odd b with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
      rcases Int.even_or_odd c with ⟨u, hu⟩ | ⟨u, hu⟩
  ·
    exact pattern_of_slots h (by simp only [intRemainder_eq]; omega) (by simp only [intRemainder_eq]; omega) h3a h3b h3c
  ·
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * t ^ 2 + 2 * u ^ 2 + 2 * u) + 1 := by
      rw [hs, ht, hu]; ring
    omega
  ·
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * t ^ 2 + 2 * t + 2 * u ^ 2) + 1 := by
      rw [hs, ht, hu]; ring
    omega
  ·
    exact pattern_of_slots (m := m) (p := b) (q := c) (r := a)
      (by linear_combination h) (by simp only [intRemainder_eq]; omega) (by simp only [intRemainder_eq]; omega) h3b h3c h3a
  ·
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * s + 2 * t ^ 2 + 2 * u ^ 2) + 1 := by
      rw [hs, ht, hu]; ring
    omega
  ·
    exact pattern_of_slots (m := m) (p := a) (q := c) (r := b)
      (by linear_combination h) (by simp only [intRemainder_eq]; omega) (by simp only [intRemainder_eq]; omega) h3a h3c h3b
  ·
    exact pattern_of_slots h (by simp only [intRemainder_eq]; omega) (by simp only [intRemainder_eq]; omega) h3a h3b h3c
  ·
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * s + 2 * t ^ 2 + 2 * t + 2 * u ^ 2 + 2 * u) + 3 := by
      rw [hs, ht, hu]; ring
    omega

theorem repr123_core (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hm4 : ¬ 4 ∣ m)
    (h16 : (Nat.mod m 16) ≠ 10) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by
  simp only [natRemainder_eq] at *
  have havoid : ∀ a b : ℕ, 6 * m ≠ 4 ^ a * (8 * b + 7) := by
    intro a b hab
    match a with
    | 0 =>
      rw [pow_zero, one_mul] at hab
      omega
    | 1 =>
      rw [pow_one] at hab
      omega
    | (a' + 2) =>
      have hexp : 6 * m = 16 * (4 ^ a' * (8 * b + 7)) := by
        rw [hab]; ring
      have h8 : (8 : ℕ) ∣ 3 * m := ⟨4 ^ a' * (8 * b + 7), by omega⟩
      omega
  obtain ⟨x, y, z, hxyz⟩ := Ankeny.sum_three_squares (6 * m) (by omega) havoid
  have hxyz' : x ^ 2 + y ^ 2 + z ^ 2 = 6 * (m : ℤ) := by
    push_cast at hxyz
    linarith
  have hm3Z : ¬ (3 : ℤ) ∣ (m : ℤ) := by
    intro hd
    exact hm3 (by exact_mod_cast hd)
  obtain ⟨A, B, C, hp, h1, h2⟩ := exists_pattern hm3Z hxyz'
  exact repr123_of_pattern hp h1 h2

theorem repr123_three_mul (u : ℕ) (hu : 0 < u)
    (h112 : ∀ a b : ℕ, 2 * u ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = ((3 * u : ℕ) : ℤ) := by
  obtain ⟨x, y, z, h⟩ := represents_112 u hu h112
  refine ⟨y + 2 * z, y - z, x, ?_⟩
  push_cast
  linear_combination (3 : ℤ) * h

theorem represents_123 (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (16 * b + 10)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  revert hn hform
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, hxyz⟩ := IH n' (by omega) (by omega)
        (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h3 : 3 ∣ n
      · obtain ⟨u, rfl⟩ := h3
        have hu : 0 < u := by omega
        have h112 : ∀ a b : ℕ, 2 * u ≠ 4 ^ a * (8 * b + 7) := by
          intro a b hab
          match a with
          | 0 =>
            rw [pow_zero, one_mul] at hab
            omega
          | (a' + 1) =>
            have hu2 : u = 2 * (4 ^ a' * (8 * b + 7)) := by
              have hexp : 2 * u = 4 * (4 ^ a' * (8 * b + 7)) := by
                rw [hab]; ring
              omega
            refine hform a' (3 * b + 2) ?_
            rw [hu2]; ring
        exact repr123_three_mul u hu h112
      · have h16 : (HMod.hMod n 16) ≠ 10 := by
          intro h10
          exact hform 0 (n / 16) (by rw [pow_zero, one_mul]; omega)
        exact repr123_core n hn h3 h4 h16

theorem not_represents_123_of_mod16 {n : ℤ} (hn : (Int.emod n 16) = 10) :
    ¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = n := by
  simp only [intRemainder_eq] at *
  rintro ⟨x, y, z, h⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 16 * k + 10 := ⟨n / 16, by omega⟩
  subst hk
  have hdec : ∀ a b c : ZMod 16, a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 ≠ 10 := by decide
  have hmod : ((x : ZMod 16)) ^ 2 + 2 * ((y : ZMod 16)) ^ 2 + 3 * ((z : ZMod 16)) ^ 2
      = 16 * (k : ZMod 16) + 10 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 16)) h
    push_cast at hcast
    exact hcast
  have h16 : (16 : ZMod 16) = 0 := by decide
  rw [h16, zero_mul, zero_add] at hmod
  exact hdec _ _ _ hmod

theorem repr123_of_four_mul {n : ℤ} (hne : (Int.emod n 2) = 0)
    (h : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = 4 * n) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = n := by
  simp only [intRemainder_eq] at *
  obtain ⟨x, y, z, hxyz⟩ := h
  rcases Int.even_or_odd x with ⟨X, hX⟩ | ⟨X, hX⟩ <;>
    rcases Int.even_or_odd z with ⟨Z, hZ⟩ | ⟨Z, hZ⟩ <;>
      rcases Int.even_or_odd y with ⟨Y, hY⟩ | ⟨Y, hY⟩
  ·
    refine ⟨X, Y, Z, ?_⟩
    have h4 : (4 : ℤ) ≠ 0 := by norm_num
    refine mul_left_cancel₀ h4 ?_
    rw [hX, hZ, hY] at hxyz
    linear_combination hxyz
  · exfalso
    rw [hX, hZ, hY] at hxyz
    have hexp : (X + X) ^ 2 + 2 * (2 * Y + 1) ^ 2 + 3 * (Z + Z) ^ 2
        = 4 * (X ^ 2 + 2 * Y ^ 2 + 2 * Y + 3 * Z ^ 2) + 2 := by ring
    omega
  · exfalso
    rw [hX, hZ, hY] at hxyz
    have hexp : (X + X) ^ 2 + 2 * (Y + Y) ^ 2 + 3 * (2 * Z + 1) ^ 2
        = 4 * (X ^ 2 + 2 * Y ^ 2 + 3 * Z ^ 2 + 3 * Z) + 3 := by ring
    omega
  · exfalso
    rw [hX, hZ, hY] at hxyz
    have hexp : (X + X) ^ 2 + 2 * (2 * Y + 1) ^ 2 + 3 * (2 * Z + 1) ^ 2
        = 4 * (X ^ 2 + 2 * Y ^ 2 + 2 * Y + 3 * Z ^ 2 + 3 * Z + 1) + 1 := by ring
    omega
  · exfalso
    rw [hX, hZ, hY] at hxyz
    have hexp : (2 * X + 1) ^ 2 + 2 * (Y + Y) ^ 2 + 3 * (Z + Z) ^ 2
        = 4 * (X ^ 2 + X + 2 * Y ^ 2 + 3 * Z ^ 2) + 1 := by ring
    omega
  · exfalso
    rw [hX, hZ, hY] at hxyz
    have hexp : (2 * X + 1) ^ 2 + 2 * (2 * Y + 1) ^ 2 + 3 * (Z + Z) ^ 2
        = 4 * (X ^ 2 + X + 2 * Y ^ 2 + 2 * Y + 3 * Z ^ 2) + 3 := by ring
    omega
  ·
    exfalso
    rw [hX, hZ, hY] at hxyz
    obtain ⟨e, he⟩ := Int.even_mul_succ_self X
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self Z
    have hexp : (2 * X + 1) ^ 2 + 2 * (Y + Y) ^ 2 + 3 * (2 * Z + 1) ^ 2
        = 4 * (X * (X + 1) + 2 * Y ^ 2 + 3 * (Z * (Z + 1))) + 4 := by ring
    omega
  · exfalso
    rw [hX, hZ, hY] at hxyz
    have hexp : (2 * X + 1) ^ 2 + 2 * (2 * Y + 1) ^ 2 + 3 * (2 * Z + 1) ^ 2
        = 4 * (X ^ 2 + X + 2 * Y ^ 2 + 2 * Y + 3 * Z ^ 2 + 3 * Z + 1) + 2 := by ring
    omega

theorem not_represents_123_form (a b : ℕ) :
    ¬ ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2
      = (4 : ℤ) ^ a * (16 * (b : ℤ) + 10) := by
  induction a with
  | zero =>
    intro h
    refine not_represents_123_of_mod16
      (n := (4 : ℤ) ^ 0 * (16 * (b : ℤ) + 10)) ?_ h
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    rw [pow_zero, one_mul, intRemainder_eq]
    omega
  | succ k IHa =>
    intro h
    apply IHa
    have hrw : (4 : ℤ) ^ (k + 1) * (16 * (b : ℤ) + 10)
        = 4 * ((4 : ℤ) ^ k * (16 * (b : ℤ) + 10)) := by ring
    rw [hrw] at h
    refine repr123_of_four_mul ?_ h
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    have heven : (4 : ℤ) ^ k * (16 * (b : ℤ) + 10)
        = 2 * ((4 : ℤ) ^ k * (8 * (b : ℤ) + 5)) := by ring
    rw [intRemainder_eq]
    omega

theorem represents_123_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (n : ℤ))
      ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (16 * b + 10) := by
  constructor
  · intro h a b hab
    refine not_represents_123_form a b ?_
    rwa [show ((4 : ℤ) ^ a * (16 * (b : ℤ) + 10)) = ((n : ℕ) : ℤ) by
      rw [hab]; push_cast; ring]
  · exact represents_123 n hn

theorem avoids123_of_mod (v : ℕ) (h16 : (Nat.mod v 16) ≠ 10) (h4 : (Nat.mod v 4) ≠ 0) :
    ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10) := by
  simp only [natRemainder_eq] at *
  intro a b hab
  cases a with
  | zero => rw [pow_zero, one_mul] at hab; omega
  | succ a' =>
    have h : v = 4 * (4 ^ a' * (16 * b + 10)) := by rw [hab]; ring
    omega

end Ternary

namespace Node123

theorem avoids123_four_mul' (v : ℕ) (h : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10)) :
    ∀ a b : ℕ, 4 * v ≠ 4 ^ a * (16 * b + 10) := by
  intro a b hab
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at hab
    omega
  | succ a' =>
    refine h a' b ?_
    have h4 : (4 : ℕ) ≠ 0 := by norm_num
    have hexp : 4 * v = 4 * (4 ^ a' * (16 * b + 10)) := by rw [hab]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hexp

end Node123

namespace Ternary

theorem avoids123_four_mul (v : ℕ) (h : ∀ a b : ℕ, v ≠ 4 ^ a * (16 * b + 10)) :
    ∀ a b : ℕ, 4 * v ≠ 4 ^ a * (16 * b + 10) :=
  Node123.avoids123_four_mul' v h
end Ternary

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

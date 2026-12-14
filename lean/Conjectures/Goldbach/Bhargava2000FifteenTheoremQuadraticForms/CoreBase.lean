import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core03

/- Adapted for the Goldbach task from Kenta Kitamura, Conway-Schneeberger Fifteen Theorem, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Apache License 2.0. -/
namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

lemma univ_124_02_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 8) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 8 : ℕ) : ℤ) = (n : ℤ) - 8 := by omega
        rw [hc] at hM
        exact ⟨X, Y, Z - 1, 2, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 3) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 1, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_5 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 5 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, U, cv, hM, hU⟩ := repr_118_double ((n - 4) / 2) (by omega) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, U = 2 * t + 1 := ⟨(U - 1) / 2, by omega⟩
        have hc : (2 : ℤ) * (((n - 4) / 2 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
        rw [hc] at hM
        exact ⟨X, cv + cv, zv, 1, by linear_combination hM - (U + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 5) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 1, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_8 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 7) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 7 : ℕ) : ℤ) = (n : ℤ) - 7 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 1, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_10 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 9) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 9 : ℕ) : ℤ) = (n : ℤ) - 9 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 1, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_11 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 11 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 40 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 40) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 40 : ℕ) : ℤ) = (n : ℤ) - 40 := by omega
          rw [hc] at hM
          exact ⟨X, Y, Z - 1, 2, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨1, -1, -1, 1, by norm_num⟩
          · exact ⟨3, -1, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_12 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 12 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 11) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 11 : ℕ) : ℤ) = (n : ℤ) - 11 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 1, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_13 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 13 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, U, cv, hM, hU⟩ := repr_118_double ((n - 12) / 2) (by omega) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, U = 2 * t + 1 := ⟨(U - 1) / 2, by omega⟩
        have hc : (2 : ℤ) * (((n - 12) / 2 : ℕ) : ℤ) = (n : ℤ) - 12 := by omega
        rw [hc] at hM
        exact ⟨X, cv + cv, zv, 1, by linear_combination hM - (U + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_02_14 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + 14 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 13) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 13 : ℕ) : ℤ) = (n : ℤ) - 13 := by omega
        rw [hc] at hM
        exact ⟨e, yv, zv, 1, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_2 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 2 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 5) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
        rw [hc] at hM
        exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 13) (by omega)
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
        have hc : ((n - 13 : ℕ) : ℤ) = (n : ℤ) - 13 := by omega
        rw [hc] at hM
        exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 21 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 21) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 21 : ℕ) : ℤ) = (n : ℤ) - 21 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨2, -2, 0, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_7 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 7 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 25 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 25) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 25 : ℕ) : ℤ) = (n : ℤ) - 25 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨1, -2, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_8 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 8 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 29 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 29) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 29 : ℕ) : ℤ) = (n : ℤ) - 29 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨0, -2, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_9 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 33 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 33) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 33 : ℕ) : ℤ) = (n : ℤ) - 33 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨1, -2, 0, 1, by norm_num⟩
          · exact ⟨3, -1, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_10 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 37 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 37) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 37 : ℕ) : ℤ) = (n : ℤ) - 37 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨0, -2, 0, 1, by norm_num⟩
          · exact ⟨2, -2, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_11 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 11 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 41 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 41) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 41 : ℕ) : ℤ) = (n : ℤ) - 41 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨1, -1, -1, 1, by norm_num⟩
          · exact ⟨1, -3, 1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_12 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 12 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 45 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 45) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 45 : ℕ) : ℤ) = (n : ℤ) - 45 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨0, -1, -1, 1, by norm_num⟩
          · exact ⟨2, -3, -1, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_13 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 13 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 49 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 49) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 49 : ℕ) : ℤ) = (n : ℤ) - 49 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨1, -1, 0, 1, by norm_num⟩
          · exact ⟨1, -2, -2, 1, by norm_num⟩
          · exact ⟨3, -3, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_11_14 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + 14 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 53 + 1 ≤ n
        · obtain ⟨e, o, yv, hM, ho⟩ := odd112_extract (n - 53) (by omega)
          obtain ⟨zv, hz⟩ : ∃ t : ℤ, o = 2 * t + 1 := ⟨(o - 1) / 2, by omega⟩
          have hc : ((n - 53 : ℕ) : ℤ) = (n : ℤ) - 53 := by omega
          rw [hc] at hM
          exact ⟨e, yv - 1, zv, 2, by linear_combination hM - (o + 2 * zv + 1) * hz⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨0, -1, 0, 1, by norm_num⟩
          · exact ⟨0, -2, -2, 1, by norm_num⟩
          · exact ⟨4, -2, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_3 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 3 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 24 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 24) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 24 : ℕ) : ℤ) = (n : ℤ) - 24 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 2, Z - 2, 4, by linear_combination hM⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨2, -1, -2, 2, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_4 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 4 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 10) (by omega)
          (avoids124_of_mod _ (by omega) (by omega))
        have hc : ((n - 10 : ℕ) : ℤ) = (n : ℤ) - 10 := by omega
        rw [hc] at hM
        exact ⟨X, Y - 1, Z - 1, 2, by linear_combination hM⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_6 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 18 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 18) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 18 : ℕ) : ℤ) = (n : ℤ) - 18 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 1, Z - 1, 2, by linear_combination hM⟩
        · have hsp : n = 14 := by omega
          rcases hsp with rfl
          exact ⟨0, -1, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_9 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 9 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨A, s, B, hM, hA, hB⟩ := odd122_extract (2 * n - 15) (by omega)
        obtain ⟨yv, hy⟩ : ∃ t : ℤ, A = 2 * t + 1 := ⟨(A - 1) / 2, by omega⟩
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, B = 2 * t + 1 := ⟨(B - 1) / 2, by omega⟩
        have hc : ((2 * n - 15 : ℕ) : ℤ) = 2 * (n : ℤ) - 15 := by omega
        rw [hc] at hM
        have h2 : (2:ℤ) * (s ^ 2 + 2 * yv ^ 2 + 4 * zv ^ 2 + 2 * yv * 1
            + 4 * zv * 1 + 9 * 1 ^ 2) = 2 * (n : ℤ) := by
          linear_combination hM - (A + 2 * yv + 1) * hy - 2 * (B + 2 * zv + 1) * hz
        have h3 := mul_left_cancel₀ (two_ne_zero) h2
        exact ⟨s, yv, zv, 1, by linear_combination h3⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_10 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 10 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 34 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 34) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 34 : ℕ) : ℤ) = (n : ℤ) - 34 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 1, Z - 1, 2, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 := by omega
          rcases hsp with rfl | rfl
          · exact ⟨0, -2, -1, 1, by norm_num⟩
          · exact ⟨0, -3, -2, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_13 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 13 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · obtain ⟨A, s, B, hM, hA, hB⟩ := odd122_extract (2 * n - 23) (by omega)
        obtain ⟨yv, hy⟩ : ∃ t : ℤ, A = 2 * t + 1 := ⟨(A - 1) / 2, by omega⟩
        obtain ⟨zv, hz⟩ : ∃ t : ℤ, B = 2 * t + 1 := ⟨(B - 1) / 2, by omega⟩
        have hc : ((2 * n - 23 : ℕ) : ℤ) = 2 * (n : ℤ) - 23 := by omega
        rw [hc] at hM
        have h2 : (2:ℤ) * (s ^ 2 + 2 * yv ^ 2 + 4 * zv ^ 2 + 2 * yv * 1
            + 4 * zv * 1 + 13 * 1 ^ 2) = 2 * (n : ℤ) := by
          linear_combination hM - (A + 2 * yv + 1) * hy - 2 * (B + 2 * zv + 1) * hz
        have h3 := mul_left_cancel₀ (two_ne_zero) h2
        exact ⟨s, yv, zv, 1, by linear_combination h3⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma univ_124_12_14 : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
    x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + 14 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn
    by_cases h4 : (HMod.hMod n 4) = 0
    · obtain ⟨n', rfl⟩ : ∃ n', n = 4 * n' := ⟨n / 4, by omega⟩
      obtain ⟨x, y, z, w, h⟩ := IH n' (by omega) (by omega)
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
        push_cast; linear_combination (4 : ℤ) * h⟩
    · by_cases h14 : (HMod.hMod n 16) = 14
      · by_cases hA : 50 + 1 ≤ n
        · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 (n - 50) (by omega)
            (avoids124_of_mod _ (by omega) (by omega))
          have hc : ((n - 50 : ℕ) : ℤ) = (n : ℤ) - 50 := by omega
          rw [hc] at hM
          exact ⟨X, Y - 1, Z - 1, 2, by linear_combination hM⟩
        · have hsp : n = 14 ∨ n = 30 ∨ n = 46 := by omega
          rcases hsp with rfl | rfl | rfl
          · exact ⟨0, -1, -1, 1, by norm_num⟩
          · exact ⟨2, -2, -2, 1, by norm_num⟩
          · exact ⟨2, -2, -3, 1, by norm_num⟩
      · obtain ⟨X, Y, Z, hM⟩ := Ternary.represents_124 n hn
          (avoids124_of_mod n (by omega) (by omega))
        exact ⟨X, Y, Z, 0, by linear_combination hM⟩

lemma evalQ_124_00 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_124_00 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_124_00]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma evalQ_124_10 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 2 * x 1 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_124_10 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_124_10]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma evalQ_124_01 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_124_01 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * z * w + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_124_01]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma evalQ_124_02 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_124_02 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 4 * z * w + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_124_02]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma evalQ_124_11 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 2 * x 1 * x 3 + 2 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_124_11 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 2 * z * w + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_124_11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma evalQ_124_12 (k : ℤ) (x : Fin 4 → ℤ) :
    evalQ !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,k] x
      = x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 2 * x 1 * x 3 + 4 * x 2 * x 3 + k * x 3 ^ 2 := by
  simp [evalQ, Fin.sum_univ_four]
  ring

lemma isUniversal_124_12 (k : ℤ)
    (huniv : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 + 2 * y * w + 4 * z * w + k * w ^ 2 = (n : ℤ)) :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,k] := by
  intro m hm
  obtain ⟨x, y, z, w, h⟩ := huniv m hm
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_124_12]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination h

lemma isUniversal_124_00_1 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,4]
      !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,1] :=
    ⟨!![-1,0,0,0; 0,0,0,-1; 0,-1,0,0; 0,0,-1,0], by decide⟩
  exact hemb.isUniversal (isUniversal_diag112c 4 Ternary.univ_1124)

lemma isUniversal_124_00_2 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,2] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,4]
      !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,2] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,0,0,-1; 0,0,-1,0], by decide⟩
  exact hemb.isUniversal (isUniversal_diag122c 4 Ternary.univ_1224)

lemma isUniversal_124_10_1 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,4]
      !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,1] :=
    ⟨!![-1,0,0,0; 0,-1,0,1; 0,0,0,-1; 0,0,-1,0], by decide⟩
  exact hemb.isUniversal (isUniversal_diag111c 4 Ternary.univ_1114)

lemma isUniversal_124_10_5 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,5] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,1,0;0,1,5,0;0,0,0,4]
      !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,5] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,-1,0,1; 0,0,-1,0], by decide⟩
  exact hemb.isUniversal (isUniversal_diagN2 4 univ_N2_4)

lemma isUniversal_124_01_1 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,2,0;0,0,0,3]
      !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,1] :=
    ⟨!![-1,0,0,0; 0,0,0,-1; 0,-1,0,0; 0,0,-1,1], by decide⟩
  have h112 := Ternary.univ_112_odd 3 (by norm_num) (by norm_num) (by norm_num)
  exact hemb.isUniversal (isUniversal_diag112c 3 (by simpa using h112))

lemma isUniversal_124_02_2 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,2] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,2]
      !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,2] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,0,-1,1; 0,0,0,-1], by decide⟩
  exact hemb.isUniversal (isUniversal_diag122c 2 Ternary.univ_1222)

lemma isUniversal_124_11_1 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,1] := by
  have hemb : EmbedsGram !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,2]
      !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,1] :=
    ⟨!![-1,0,0,0; 0,-1,0,1; 0,0,0,-1; 0,-1,-1,2], by decide⟩
  exact hemb.isUniversal (isUniversal_diag111c 2 Ternary.univ_1112)

lemma isUniversal_124_11_3 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,3] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,1,1;0,1,5,2;0,1,2,3]
      !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,3] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,-1,-1,1; 0,-1,0,1], by decide⟩
  exact hemb.isUniversal (isUniversal_CN4 3 univ_CN4_3)

lemma isUniversal_124_11_5 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,5] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,1,0;0,1,5,1;0,0,1,4]
      !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,5] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,-1,0,1; 0,0,1,0], by decide⟩
  exact hemb.isUniversal (isUniversal_CN1 4 univ_CN1_4)

lemma isUniversal_124_12_2 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,2] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,0,0;0,0,2,0;0,0,0,4]
      !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,2] :=
    ⟨!![-1,0,0,0; 0,-1,-1,1; 0,-1,0,1; 0,0,-1,2], by decide⟩
  exact hemb.isUniversal (isUniversal_diag122c 4 Ternary.univ_1224)

lemma isUniversal_124_12_5 :
    IsUniversal !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,5] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,1,0;0,1,5,2;0,0,2,4]
      !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,5] :=
    ⟨!![-1,0,0,0; 0,-1,0,0; 0,-1,-1,1; 0,0,-1,0], by decide⟩
  exact hemb.isUniversal (isUniversal_CN2 4 univ_CN2_4)

lemma isUniversal_124_01_2 :
    IsUniversal !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,2] := by
  have hemb : EmbedsGram !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,4]
      !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,2] :=
    ⟨!![-1,0,0,0; 0,0,0,-1; 0,-1,0,0; 0,0,-1,0], by decide⟩
  have hA : IsUniversal !![1,0,0,0;0,2,0,1;0,0,2,0;0,1,0,4] := by
    have h := isUniversal_crossA122 4 (by norm_num) (by norm_num)
    simpa using h
  exact hemb.isUniversal hA

lemma dec124ne14 : ∀ a b c : ZMod 16, ¬ (a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2 = 14) := by
  decide

lemma poly124_ne_14 (x y z : ℤ)
    (h : x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = 14) : False := by
  apply dec124ne14 (x : ZMod 16) (y : ZMod 16) (z : ZMod 16)
  have hmod := congrArg (fun t : ℤ => (t : ZMod 16)) h
  push_cast at hmod
  exact hmod

lemma zmodA_kill (c d e : ℤ) (x z y : ℤ)
    (hdec : ∀ a b g : ZMod 16, ¬ (2 * a ^ 2 + 8 * b ^ 2
      + (2 * g + (c : ZMod 16)) ^ 2 = (e : ZMod 16)))
    (h : 2 * x ^ 2 + 8 * z ^ 2 + (2 * y + c) ^ 2 + d = 28)
    (hde : e = 28 - d) : False := by
  apply hdec (x : ZMod 16) (z : ZMod 16) (y : ZMod 16)
  have h' := congrArg (fun t : ℤ => (t : ZMod 16)) h
  push_cast at h'
  have he : (e : ZMod 16) = (28 : ZMod 16) - (d : ZMod 16) := by
    rw [hde]; push_cast; ring
  rw [he]
  linear_combination h'

lemma zmodB_kill (c d e : ℤ) (x y z : ℤ)
    (hdec : ∀ a b g : ZMod 16, ¬ (2 * a ^ 2 + (2 * b + (c : ZMod 16)) ^ 2
      + 2 * (2 * g + (c : ZMod 16)) ^ 2 = (e : ZMod 16)))
    (h : 2 * x ^ 2 + (2 * y + c) ^ 2 + 2 * (2 * z + c) ^ 2 + d = 28)
    (hde : e = 28 - d) : False := by
  apply hdec (x : ZMod 16) (y : ZMod 16) (z : ZMod 16)
  have h' := congrArg (fun t : ℤ => (t : ZMod 16)) h
  push_cast at h'
  have he : (e : ZMod 16) = (28 : ZMod 16) - (d : ZMod 16) := by
    rw [hde]; push_cast; ring
  rw [he]
  linear_combination h'

lemma zmodC_kill (c d e : ℤ) (x y z : ℤ)
    (hdec : ∀ a b g : ZMod 16, ¬ (2 * a ^ 2 + 4 * b ^ 2
      + 2 * (2 * g + (c : ZMod 16)) ^ 2 = (e : ZMod 16)))
    (h : 2 * x ^ 2 + 4 * y ^ 2 + 2 * (2 * z + c) ^ 2 + d = 28)
    (hde : e = 28 - d) : False := by
  apply hdec (x : ZMod 16) (y : ZMod 16) (z : ZMod 16)
  have h' := congrArg (fun t : ℤ => (t : ZMod 16)) h
  push_cast at h'
  have he : (e : ZMod 16) = (28 : ZMod 16) - (d : ZMod 16) := by
    rw [hde]; push_cast; ring
  rw [he]
  linear_combination h'

lemma ph124_10_7 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,7] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_10] at hv
  have hdbl : 2 * v 0 ^ 2 + 8 * v 2 ^ 2 + (2 * v 1 + v 3) ^ 2
      + 13 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (2 * v 1 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodA_kill (-1) 13 15 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodA_kill 1 13 15 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_10_8 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,8] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_10] at hv
  have hdbl : 2 * v 0 ^ 2 + 8 * v 2 ^ 2 + (2 * v 1 + v 3) ^ 2
      + 15 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (2 * v 1 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodA_kill (-1) 15 13 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodA_kill 1 15 13 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_10_11 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,11] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_10] at hv
  have hdbl : 2 * v 0 ^ 2 + 8 * v 2 ^ 2 + (2 * v 1 + v 3) ^ 2
      + 21 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (2 * v 1 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodA_kill (-1) 21 7 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodA_kill 1 21 7 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_10_12 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,12] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_10] at hv
  have hdbl : 2 * v 0 ^ 2 + 8 * v 2 ^ 2 + (2 * v 1 + v 3) ^ 2
      + 23 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (2 * v 1 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodA_kill (-1) 23 5 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodA_kill 1 23 5 (v 0) (v 2) (v 1) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_02_1 :
    ¬ Represents !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,1] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_02] at hv
  have h2 : (2:ℤ) * (v 0 ^ 2 + (2 * v 2 + v 3) ^ 2 + 2 * v 1 ^ 2) = 2 * 14 := by
    linear_combination 2 * hv
  exact Q112_not_represents_14
    (rep112 (v 0) (2 * v 2 + v 3) (v 1) 14 (mul_left_cancel₀ (two_ne_zero) h2))

lemma ph124_02_7 :
    ¬ Represents !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,7] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_02] at hv
  have hdbl : 2 * v 0 ^ 2 + 4 * v 1 ^ 2 + 2 * (2 * v 2 + v 3) ^ 2
      + 12 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (2 * v 2 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodC_kill (-1) 12 16 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodC_kill 1 12 16 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_02_9 :
    ¬ Represents !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,9] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_02] at hv
  have hdbl : 2 * v 0 ^ 2 + 4 * v 1 ^ 2 + 2 * (2 * v 2 + v 3) ^ 2
      + 16 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (2 * v 2 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodC_kill (-1) 16 12 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodC_kill 1 16 12 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_12_7 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,7] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_12] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 3) ^ 2 + 2 * (2 * v 2 + v 3) ^ 2
      + 11 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 3), sq_nonneg (2 * v 2 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodB_kill (-1) 11 17 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodB_kill 1 11 17 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_12_8 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,8] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_12] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 3) ^ 2 + 2 * (2 * v 2 + v 3) ^ 2
      + 13 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 3), sq_nonneg (2 * v 2 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodB_kill (-1) 13 15 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodB_kill 1 13 15 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_12_11 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,11] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_12] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 3) ^ 2 + 2 * (2 * v 2 + v 3) ^ 2
      + 19 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 3), sq_nonneg (2 * v 2 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodB_kill (-1) 19 9 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodB_kill 1 19 9 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma ph124_12_12 :
    ¬ Represents !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,12] (14 : ℤ) := by
  rintro ⟨v, hv⟩
  rw [evalQ_124_12] at hv
  have hdbl : 2 * v 0 ^ 2 + (2 * v 1 + v 3) ^ 2 + 2 * (2 * v 2 + v 3) ^ 2
      + 21 * v 3 ^ 2 = 28 := by linear_combination 2 * hv
  have hw2 : v 3 ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 1 + v 3), sq_nonneg (2 * v 2 + v 3)]
  have hwa : v 3 < 2 := by nlinarith
  have hwb : -2 < v 3 := by nlinarith
  have hwc : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
  rcases hwc with hw | hw | hw <;> rw [hw] at hdbl
  · exact zmodB_kill (-1) 21 7 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)
  · have h2 : (2:ℤ) * (v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) = 2 * 14 := by
      linear_combination hdbl
    exact poly124_ne_14 _ _ _ (mul_left_cancel₀ (two_ne_zero) h2)
  · exact zmodB_kill 1 21 7 (v 0) (v 1) (v 2) (by decide)
      (by linear_combination hdbl) (by norm_num)

lemma clear124 (a b c qb qc : ℤ) :
    !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
      * !![1,0,0,a; 0,2,0,b; 0,0,4,c; a,b,c,14]
      * !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]ᵀ
      = !![1,0,0,0; 0,2,0,(b-2*qb); 0,0,4,(c-4*qc);
          0,(b-2*qb),(c-4*qc),
          14 - a^2 + 2*qb^2 + 4*qc^2 - 2*qb*b - 2*qc*c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

lemma flip124_0 (k : ℤ) :
    !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]
      * !![1,0,0,0; 0,2,0,0; 0,0,4,-1; 0,0,-1,k]
      * !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]ᵀ
      = !![1,0,0,0; 0,2,0,0; 0,0,4,1; 0,0,1,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

lemma flip124_1 (k : ℤ) :
    !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]
      * !![1,0,0,0; 0,2,0,1; 0,0,4,-1; 0,1,-1,k]
      * !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]ᵀ
      = !![1,0,0,0; 0,2,0,1; 0,0,4,1; 0,1,1,k] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
    ring

theorem universal_or_cross_of_124 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (h : EmbedsGram !![1,0,0;0,2,0;0,0,4] Q) (h14 : Represents Q 14) :
    IsUniversal Q
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧
          EmbedsGram !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,k] Q ∧
          Represents !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,k] (14 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧
          EmbedsGram !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,k] Q ∧
          Represents !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,k] (14 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧
          EmbedsGram !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,k] Q ∧
          Represents !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,k] (14 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧
          EmbedsGram !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,k] Q ∧
          Represents !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,k] (14 : ℤ))
      ∨ (∃ k : ℤ, 1 ≤ k ∧ k ≤ 14 ∧
          EmbedsGram !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,k] Q ∧
          Represents !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,k] (14 : ℤ)) := by
  obtain ⟨V, hV⟩ := h
  obtain ⟨V', hblock, hlast, hbound⟩ :=
    Fifteen.escalation_step hs hpos V (t := 14) h14
  set P' := V' * Q * V'ᵀ with hP'
  have hsymm : P'.IsSymm := Fifteen.isSymm_gram hs V'
  have h00 : P' 0 0 = 1 := by have h := hblock 0 0; rw [hV] at h; simpa using h
  have h01 : P' 0 1 = 0 := by have h := hblock 0 1; rw [hV] at h; simpa using h
  have h02 : P' 0 2 = 0 := by have h := hblock 0 2; rw [hV] at h; simpa using h
  have h11 : P' 1 1 = 2 := by have h := hblock 1 1; rw [hV] at h; simpa using h
  have h12 : P' 1 2 = 0 := by have h := hblock 1 2; rw [hV] at h; simpa using h
  have h22 : P' 2 2 = 4 := by have h := hblock 2 2; rw [hV] at h; simpa using h
  have h33 : P' 3 3 = 14 := by simpa using hlast
  have hsym : ∀ i j : Fin 4, P' j i = P' i j := by
    intro i j
    have := congrArg (fun M => M i j) hsymm.eq
    simpa [Matrix.transpose_apply] using this
  set a := P' 0 3 with hadef
  set b := P' 1 3 with hbdef
  set c := P' 2 3 with hcdef
  have hPmat : P' = !![1,0,0,a; 0,2,0,b; 0,0,4,c; a,b,c,14] := by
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
  have hembed : EmbedsGram !![1,0,0,a; 0,2,0,b; 0,0,4,c; a,b,c,14] Q :=
    ⟨V', by rw [← hPmat]⟩
  clear hPmat hsym h00 h01 h02 h11 h12 h22 h33 hbound hlast hblock
  obtain ⟨a, b, c, hembed⟩ : ∃ x y z : ℤ,
      EmbedsGram !![1,0,0,x; 0,2,0,y; 0,0,4,z; x,y,z,14] Q :=
    ⟨a, b, c, hembed⟩
  obtain ⟨qb, rb, hqb, hrb⟩ : ∃ q r : ℤ, b = 2 * q + r ∧ (r = 0 ∨ r = 1) :=
    ⟨b / 2, (HMod.hMod b 2), by omega, by omega⟩
  obtain ⟨qc, rc, hqc, hrc⟩ : ∃ q r : ℤ, c = 4 * q + r ∧
      (r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2) :=
    ⟨(c + 1) / 4, c - 4 * ((c + 1) / 4), by omega, by omega⟩
  have hconj := hembed.conj !![1,0,0,0; 0,1,0,0; 0,0,1,0; -a,-qb,-qc,1]
  rw [clear124] at hconj
  have hb0 : b - 2 * qb = rb := by omega
  have hc0 : c - 4 * qc = rc := by omega
  rw [hb0, hc0] at hconj
  set K := 14 - a^2 + 2*qb^2 + 4*qc^2 - 2*qb*b - 2*qc*c with hKdef
  have hKalt : K = 14 - a^2 - (2*qb^2 + 2*qb*rb) - (4*qc^2 + 2*qc*rc) := by
    rw [hKdef]
    linear_combination (-2*qb) * hb0 + (-2*qc) * hc0
  have hqbf : 0 ≤ 2*qb^2 + 2*qb*rb := by
    rcases hrb with rfl | rfl
    · nlinarith [sq_nonneg qb]
    · rcases lt_trichotomy qb 0 with h' | h' | h' <;> nlinarith
  have hqcf : 0 ≤ 4*qc^2 + 2*qc*rc := by
    rcases hrc with rfl | rfl | rfl | rfl <;>
      rcases lt_trichotomy qc 0 with h' | h' | h' <;> nlinarith
  have hK14 : K ≤ 14 := by
    rw [hKalt]
    nlinarith [sq_nonneg a]
  have hrep14C : Represents !![1,0,0,0; 0,2,0,rb; 0,0,4,rc;
      0,rb,rc,K] (14 : ℤ) := by
    refine ⟨![a, qb, qc, 1], ?_⟩
    rw [hKalt]
    simp [evalQ, Fin.sum_univ_four]
    rcases hrb with rfl | rfl <;> rcases hrc with rfl | rfl | rfl | rfl <;> ring
  rcases hrb with rfl | rfl <;> rcases hrc with rfl | rfl | rfl | rfl
  ·
    right; right; left
    have hconj2 := hconj.conj !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]
    rw [flip124_0] at hconj2
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,0;0,0,4,-1;0,0,-1,K]
          ![0, 0, 1, 4] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    refine ⟨K, hK1, hK14, hconj2, ⟨![a, qb, -qc, 1], ?_⟩⟩
    obtain ⟨v, hv⟩ := hrep14C
    rw [hKalt]
    simp [evalQ, Fin.sum_univ_four]
    ring
  ·
    left
    have hK0 : 0 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,0;0,0,4,0;0,0,0,K]
          ![0, 0, 0, 1] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    have hKne : K ≠ 0 := by
      intro h0
      rw [h0] at hrep14C
      obtain ⟨v, hv⟩ := hrep14C
      rw [evalQ_124_00] at hv
      exact poly124_ne_14 (v 0) (v 1) (v 2) (by linear_combination hv)
    have hK1 : 1 ≤ K := by omega
    interval_cases K
    · exact hconj.isUniversal isUniversal_124_00_1
    · exact hconj.isUniversal isUniversal_124_00_2
    · exact hconj.isUniversal (isUniversal_124_00 3 univ_124_00_3)
    · exact hconj.isUniversal (isUniversal_124_00 4 univ_124_00_4)
    · exact hconj.isUniversal (isUniversal_124_00 5 univ_124_00_5)
    · exact hconj.isUniversal (isUniversal_124_00 6 univ_124_00_6)
    · exact hconj.isUniversal (isUniversal_124_00 7 univ_124_00_7)
    · exact hconj.isUniversal (isUniversal_124_00 8 univ_124_00_8)
    · exact hconj.isUniversal (isUniversal_124_00 9 univ_124_00_9)
    · exact hconj.isUniversal (isUniversal_124_00 10 univ_124_00_10)
    · exact hconj.isUniversal (isUniversal_124_00 11 univ_124_00_11)
    · exact hconj.isUniversal (isUniversal_124_00 12 univ_124_00_12)
    · exact hconj.isUniversal (isUniversal_124_00 13 univ_124_00_13)
    · exact hconj.isUniversal (isUniversal_124_00 14 univ_124_00_14)
  ·
    right; right; left
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,0;0,0,4,1;0,0,1,K]
          ![0, 0, -1, 4] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    exact ⟨K, hK1, hK14, hconj, hrep14C⟩
  ·
    right; right; right; left
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,0;0,0,4,2;0,0,2,K]
          ![0, 0, -1, 2] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    exact ⟨K, hK1, hK14, hconj, hrep14C⟩
  ·
    right; right; right; right; left
    have hconj2 := hconj.conj !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1]
    rw [flip124_1] at hconj2
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,1;0,0,4,-1;0,1,-1,K]
          ![0, -1, 0, 2] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    refine ⟨K, hK1, hK14, hconj2, ⟨![a, qb, -qc, 1], ?_⟩⟩
    rw [hKalt]
    simp [evalQ, Fin.sum_univ_four]
    ring
  ·
    right; left
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,1;0,0,4,0;0,1,0,K]
          ![0, -1, 0, 2] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    exact ⟨K, hK1, hK14, hconj, hrep14C⟩
  ·
    right; right; right; right; left
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,1;0,0,4,1;0,1,1,K]
          ![0, -1, 0, 2] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    exact ⟨K, hK1, hK14, hconj, hrep14C⟩
  ·
    right; right; right; right; right
    have hK1 : 1 ≤ K := by
      obtain ⟨W, hW⟩ := hconj
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,K]
          ![0, -1, 0, 2] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
      omega
    exact ⟨K, hK1, hK14, hconj, hrep14C⟩

namespace Ternary

lemma Q2_of_triple (m a b c : ℤ) (hab : (3:ℤ) ∣ (a - b))
    (hbc : (3:ℤ) ∣ (b - c)) (h : a ^ 2 + b ^ 2 + c ^ 2 = 3 * m) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 = m := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨b + u - v, u, v, ?_⟩
  have h3 : (3:ℤ) * ((b + u - v) ^ 2 + 2 * u ^ 2 + 2 * u * v + 2 * v ^ 2)
      = 3 * m := by
    linear_combination h - (a + b + 3 * u) * hu + (b + c - 3 * v) * hv
  exact mul_left_cancel₀ (by norm_num : (3:ℤ) ≠ 0) h3

lemma sq_mod_three (t : ℤ) :
    ((HMod.hMod (t ^ 2) 3) = 0 ∧ (HMod.hMod t 3) = 0) ∨ ((HMod.hMod (t ^ 2) 3) = 1 ∧ (HMod.hMod t 3) ≠ 0) := by
  rcases (by omega : (HMod.hMod t 3) = 0 ∨ (HMod.hMod t 3) = 1 ∨ (HMod.hMod t 3) = 2) with h | h | h
  · obtain ⟨s, hs⟩ : ∃ s, t = 3 * s := ⟨t / 3, by omega⟩
    have h2 : t ^ 2 = 3 * (3 * s ^ 2) := by
      rw [hs]; ring
    omega
  · obtain ⟨s, hs⟩ : ∃ s, t = 3 * s + 1 := ⟨t / 3, by omega⟩
    have h2 : t ^ 2 = 3 * (3 * s ^ 2 + 2 * s) + 1 := by
      rw [hs]; ring
    omega
  · obtain ⟨s, hs⟩ : ∃ s, t = 3 * s + 2 := ⟨t / 3, by omega⟩
    have h2 : t ^ 2 = 3 * (3 * s ^ 2 + 4 * s + 1) + 1 := by
      rw [hs]; ring
    omega

theorem Q2_of_s3s (m : ℤ)
    (h : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 3 * m) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 = m := by
  obtain ⟨a, b, c, h⟩ := h
  rcases sq_mod_three a with ⟨ha2, ha⟩ | ⟨ha2, ha⟩ <;>
    rcases sq_mod_three b with ⟨hb2, hb⟩ | ⟨hb2, hb⟩ <;>
      rcases sq_mod_three c with ⟨hc2, hc⟩ | ⟨hc2, hc⟩
  · exact Q2_of_triple m a b c (by omega) (by omega) h
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  ·
    rcases (by omega : (HMod.hMod a 3) = 1 ∨ (HMod.hMod a 3) = 2) with ha' | ha' <;>
      rcases (by omega : (HMod.hMod b 3) = 1 ∨ (HMod.hMod b 3) = 2) with hb' | hb' <;>
        rcases (by omega : (HMod.hMod c 3) = 1 ∨ (HMod.hMod c 3) = 2) with hc' | hc'
    · exact Q2_of_triple m a b c (by omega) (by omega) h
    · exact Q2_of_triple m a b (-c) (by omega) (by omega)
        (by linear_combination h)
    · exact Q2_of_triple m a (-b) c (by omega) (by omega)
        (by linear_combination h)
    · exact Q2_of_triple m a (-b) (-c) (by omega) (by omega)
        (by linear_combination h)
    · exact Q2_of_triple m (-a) b c (by omega) (by omega)
        (by linear_combination h)
    · exact Q2_of_triple m (-a) b (-c) (by omega) (by omega)
        (by linear_combination h)
    · exact Q2_of_triple m (-a) (-b) c (by omega) (by omega)
        (by linear_combination h)
    · exact Q2_of_triple m (-a) (-b) (-c) (by omega) (by omega)
        (by linear_combination h)

theorem represents_Q2 (m : ℕ) (hm : 0 < m)
    (h : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 5)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 = (m : ℤ) := by
  have havoid : ∀ c d : ℕ, 3 * m ≠ 4 ^ c * (8 * d + 7) := by
    intro c d hcd
    have h4 : (HMod.hMod ((4:ℕ) ^ c) 3) = 1 := by
      rw [Nat.pow_mod]
      simp
    obtain ⟨t, ht⟩ : ∃ t, (4:ℕ) ^ c = 3 * t + 1 := ⟨4 ^ c / 3, by omega⟩
    rw [ht] at hcd
    have hexp2 : 3 * m = 3 * (t * (8 * d + 7)) + (8 * d + 7) := by
      linear_combination hcd
    have h3d : (HMod.hMod d 3) = 1 := by omega
    obtain ⟨d', hd'⟩ : ∃ d', d = 3 * d' + 1 := ⟨d / 3, by omega⟩
    refine h c d' ?_
    have hexp : (3 * t + 1) * (8 * d + 7) = 3 * ((3 * t + 1) * (8 * d' + 5)) := by
      rw [hd']; ring
    have hgoal : m = (3 * t + 1) * (8 * d' + 5) := by omega
    rw [hgoal, ht]
  have h3 := Ankeny.sum_three_squares (3 * m) (by omega) havoid
  refine Q2_of_s3s (m : ℤ) ?_
  obtain ⟨x, y, z, hxyz⟩ := h3
  exact ⟨x, y, z, by push_cast at hxyz ⊢; linarith⟩

theorem s3s_of_Q2 {m : ℤ}
    (h : ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 = m) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 3 * m := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨x + 2 * y + z, x - y + z, x - y - 2 * z, by linear_combination 3 * hxyz⟩

end Ternary

namespace Ternary

lemma comp13 (x y u v : ℤ) :
    (x ^ 2 + 3 * y ^ 2) * (u ^ 2 + 3 * v ^ 2)
      = (x * u + 3 * y * v) ^ 2 + 3 * (x * v - y * u) ^ 2 := by
  ring

lemma balanced (x : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ t s : ℤ, x - t = (k : ℤ) * s ∧ 4 * t ^ 2 ≤ ((k : ℕ) : ℤ) ^ 2 := by
  have hkz : (0:ℤ) < (k:ℤ) := by exact_mod_cast hk
  have h0 : 0 ≤ (HMod.hMod x (k:ℤ)) := Int.emod_nonneg x (by omega)
  have h1 : (HMod.hMod x (k:ℤ)) < (k:ℤ) := Int.emod_lt_of_pos x hkz
  by_cases hb : 2 * ((HMod.hMod x (k:ℤ))) ≤ (k:ℤ)
  · refine ⟨(HMod.hMod x (k:ℤ)), x / (k:ℤ), ?_, by nlinarith⟩
    rw [Int.emod_def]
    ring
  · refine ⟨(HMod.hMod x (k:ℤ)) - (k:ℤ), x / (k:ℤ) + 1, ?_, by nlinarith⟩
    rw [Int.emod_def]
    ring

lemma descent13 : ∀ k : ℕ, 0 < k → ∀ p : ℕ, p.Prime → k < p →
    (∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (k : ℤ) * p) →
    ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (p : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk p hp hkp hex
    obtain ⟨x, y, hxy⟩ := hex
    by_cases h1 : k = 1
    · subst h1
      exact ⟨x, y, by simpa using hxy⟩
    · have hkz : ((k:ℕ):ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      obtain ⟨x', sx, hsx, hxb⟩ := balanced x k (by omega)
      obtain ⟨y', sy, hsy, hyb⟩ := balanced y k (by omega)
      have hx' : x' = x - (k:ℤ) * sx := by omega
      have hy' : y' = y - (k:ℤ) * sy := by omega
      rw [hx'] at hxb
      rw [hy'] at hyb
      set K : ℤ := (p:ℤ) + (k:ℤ)*sx^2 - 2*sx*x + 3*(k:ℤ)*sy^2 - 6*sy*y with hKdef
      have hE1 : (x - (k:ℤ)*sx)^2 + 3*(y - (k:ℤ)*sy)^2 = (k:ℤ) * K := by
        rw [hKdef]
        linear_combination hxy
      have hK0 : 0 ≤ K := by
        nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
      have hKk : K ≤ (k:ℤ) := by nlinarith [hE1, hxb, hyb]
      rcases (by omega : K = 0 ∨ K = (k:ℤ) ∨ (1 ≤ K ∧ K < (k:ℤ))) with
        h0 | hkK | ⟨hK1, hKlt⟩
      ·
        exfalso
        have hx0 : (x - (k:ℤ)*sx)^2 = 0 := by
          nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
        have hy0 : (y - (k:ℤ)*sy)^2 = 0 := by
          nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
        have hxe : x = (k:ℤ)*sx := by nlinarith [sq_nonneg (x - (k:ℤ)*sx)]
        have hye : y = (k:ℤ)*sy := by nlinarith [sq_nonneg (y - (k:ℤ)*sy)]
        have hdp : ((k:ℕ):ℤ) * (p:ℤ) = (k:ℤ) * ((k:ℤ) * (sx^2 + 3*sy^2)) := by
          linear_combination -hxy + (x + (k:ℤ)*sx) * hxe + 3 * (y + (k:ℤ)*sy) * hye
        have hpk : (p:ℤ) = (k:ℤ) * (sx^2 + 3*sy^2) :=
          mul_left_cancel₀ hkz hdp
        have hdvd : (k:ℕ) ∣ p := by
          have : ((k:ℕ):ℤ) ∣ (p:ℤ) := Dvd.intro _ hpk.symm
          exact_mod_cast this
        rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hdvd) with h | h <;> omega
      ·
        exfalso
        rw [hkK] at hE1
        have hE1' : (x - (k:ℤ)*sx)^2 + 3*(y - (k:ℤ)*sy)^2 = ((k:ℕ):ℤ)^2 := by
          linear_combination hE1
        have hA1 : 4 * (x - (k:ℤ)*sx)^2 = ((k:ℕ):ℤ)^2 := by
          linarith [hE1', hxb, hyb]
        have hA2 : 4 * (y - (k:ℤ)*sy)^2 = ((k:ℕ):ℤ)^2 := by
          linarith [hE1', hxb, hyb]
        have hxsq : (2*(x - (k:ℤ)*sx) - (k:ℤ)) * (2*(x - (k:ℤ)*sx) + (k:ℤ)) = 0 := by
          linear_combination hA1
        have hysq : (2*(y - (k:ℤ)*sy) - (k:ℤ)) * (2*(y - (k:ℤ)*sy) + (k:ℤ)) = 0 := by
          linear_combination hA2
        have hxc : 2*x = (k:ℤ)*(2*sx+1) ∨ 2*x = (k:ℤ)*(2*sx-1) := by
          rcases mul_eq_zero.mp hxsq with h | h
          · left; linarith
          · right; linarith
        have hyc : 2*y = (k:ℤ)*(2*sy+1) ∨ 2*y = (k:ℤ)*(2*sy-1) := by
          rcases mul_eq_zero.mp hysq with h | h
          · left; linarith
          · right; linarith
        have hmain : ∀ εx εy : ℤ, (εx = 1 ∨ εx = -1) → (εy = 1 ∨ εy = -1) →
            2*x = (k:ℤ)*(2*sx+εx) → 2*y = (k:ℤ)*(2*sy+εy) → False := by
          intro εx εy hεx hεy h2x h2y
          have hoxe : ∃ e : ℤ, (2*sx+εx)^2 = 8 * e + 1 := by
            rcases hεx with rfl | rfl
            · obtain ⟨e, he⟩ := Int.even_mul_succ_self sx
              exact ⟨e, by linear_combination 4 * he⟩
            · obtain ⟨e, he⟩ := Int.even_mul_succ_self (sx - 1)
              exact ⟨e, by linear_combination 4 * he⟩
          have hoye : ∃ f : ℤ, (2*sy+εy)^2 = 8 * f + 1 := by
            rcases hεy with rfl | rfl
            · obtain ⟨f, hf⟩ := Int.even_mul_succ_self sy
              exact ⟨f, by linear_combination 4 * hf⟩
            · obtain ⟨f, hf⟩ := Int.even_mul_succ_self (sy - 1)
              exact ⟨f, by linear_combination 4 * hf⟩
          obtain ⟨e, hox⟩ := hoxe
          obtain ⟨f, hoy⟩ := hoye
          have hbig : 4 * ((k:ℕ):ℤ) * (p:ℤ)
              = (k:ℤ)^2 * (8*e + 1 + 3*(8*f + 1)) := by
            linear_combination -4*hxy + (2*x + (k:ℤ)*(2*sx+εx)) * h2x
              + 3 * (2*y + (k:ℤ)*(2*sy+εy)) * h2y + (k:ℤ)^2 * hox
              + 3*(k:ℤ)^2 * hoy
          have hfin4 : (4:ℤ) * (((k:ℕ):ℤ) * (p:ℤ))
              = 4 * ((k:ℤ) * ((k:ℤ) * (2*e + 6*f + 1))) := by
            linear_combination hbig
          have hfin : ((k:ℕ):ℤ) * (p:ℤ) = (k:ℤ) * ((k:ℤ) * (2*e + 6*f + 1)) :=
            mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0) hfin4
          have hpk : (p:ℤ) = (k:ℤ) * (2*e + 6*f + 1) :=
            mul_left_cancel₀ hkz hfin
          have hdvd : (k:ℕ) ∣ p := by
            have : ((k:ℕ):ℤ) ∣ (p:ℤ) := Dvd.intro _ hpk.symm
            exact_mod_cast this
          rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hdvd) with h | h <;> omega
        rcases hxc with h2x | h2x <;> rcases hyc with h2y | h2y
        · exact hmain 1 1 (Or.inl rfl) (Or.inl rfl) (by linarith) (by linarith)
        · exact hmain 1 (-1) (Or.inl rfl) (Or.inr rfl) (by linarith) (by linarith)
        · exact hmain (-1) 1 (Or.inr rfl) (Or.inl rfl) (by linarith) (by linarith)
        · exact hmain (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by linarith) (by linarith)
      ·
        have hbig : ((k:ℕ):ℤ)^2 * (((p:ℤ) - sx*x - 3*sy*y)^2 + 3*(y*sx - x*sy)^2)
            = ((k:ℕ):ℤ)^2 * (K * p) := by
          rw [hKdef]
          linear_combination ((k:ℤ)^2*sx^2 + 3*(k:ℤ)^2*sy^2) * hxy
        have hcomp : (((p:ℤ) - sx*x - 3*sy*y)^2 + 3*(y*sx - x*sy)^2)
            = K * p := by
          have hk2 : ((k:ℕ):ℤ)^2 ≠ 0 := pow_ne_zero 2 hkz
          exact mul_left_cancel₀ hk2 hbig
        have hKt : K.toNat < k := by omega
        have hKt0 : 0 < K.toNat := by omega
        have hKtp : K.toNat < p := by omega
        refine IH K.toNat hKt hKt0 p hp hKtp ⟨(p:ℤ) - sx*x - 3*sy*y, y*sx - x*sy, ?_⟩
        have hc : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg hK0
        rw [hc]
        exact hcomp

theorem prime_sq_add_three_sq (p : ℕ) (hp : p.Prime) (h3 : (HMod.hMod p 3) = 1) :
    ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hlt' : p < 7 := by omega
    have h2 := hp.two_le
    interval_cases p
    · omega
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)

  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    have h := ZMod.card_units_eq_totient p
    rw [Nat.totient_prime hp] at h
    simpa [Nat.card_eq_fintype_card] using h
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  set ωu := g ^ ((p - 1) / 3) with hωu
  have hω3 : ωu ^ 3 = 1 := by
    rw [hωu, ← pow_mul]
    have : (p - 1) / 3 * 3 = p - 1 := by omega
    rw [this, ← hord]
    exact pow_orderOf_eq_one g
  have hωne : ωu ≠ 1 := by
    intro hone
    have hdvd := orderOf_dvd_of_pow_eq_one (n := (p - 1) / 3) (by rw [← hωu]; exact hone)
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set w : ZMod p := (ωu : ZMod p) with hw
  have hw3 : w ^ 3 = 1 := by
    rw [hw, ← Units.val_pow_eq_pow_val, hω3, Units.val_one]
  have hwne : w ≠ 1 := by
    intro h
    apply hωne
    ext
    rw [← hw, h, Units.val_one]
  have hquad : w ^ 2 + w + 1 = 0 := by
    have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      linear_combination hw3
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (by linear_combination h) hwne
    · exact h
  have hsq : (2 * w + 1) ^ 2 = -3 := by
    linear_combination 4 * hquad

  set s : ℤ := ((2 * w + 1).val : ℤ) with hs
  have hcast : ((s : ℤ) : ZMod p) = 2 * w + 1 := by
    rw [hs]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  have hdvd : (p : ℤ) ∣ s ^ 2 + 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcast]
    linear_combination hsq
  obtain ⟨kz, hkz⟩ := hdvd
  have hkpos : 0 < kz := by nlinarith [sq_nonneg s, hp7]
  have hsbound : s < p := by
    rw [hs]
    exact_mod_cast ZMod.val_lt (2 * w + 1)
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hkbound : kz < p := by nlinarith [hkz, hp7]
  refine descent13 kz.toNat (by omega) p hp (by omega) ⟨s, 1, ?_⟩
  have hc : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
  rw [hc]
  linear_combination hkz

end Ternary

namespace Ternary

lemma sq3_mul {a b : ℤ} (ha : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = a)
    (hb : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = b) :
    ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = a * b := by
  obtain ⟨x, y, hx⟩ := ha
  obtain ⟨u, v, hu⟩ := hb
  refine ⟨x * u + 3 * y * v, x * v - y * u, ?_⟩
  rw [← hx, ← hu]
  exact (comp13 x y u v).symm

lemma sq3_squarefree : ∀ c : ℕ, Squarefree c →
    (∀ p : ℕ, p.Prime → p ∣ c → (HMod.hMod p 3) ≠ 2) →
    ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (c : ℤ) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c IH =>
    intro hsf hcond
    by_cases hc1 : c = 1
    · exact ⟨1, 0, by rw [hc1]; norm_num⟩
    · have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hsf
        exact not_squarefree_zero hsf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc1
      obtain ⟨c', rfl⟩ := hpd
      have hc'0 : c' ≠ 0 := by
        intro h0
        exact hc0 (by rw [h0, Nat.mul_zero])
      have hp3 : (HMod.hMod p 3) ≠ 2 := hcond p hp (dvd_mul_right p c')
      have hsf' : Squarefree c' := Squarefree.squarefree_of_dvd (dvd_mul_left c' p) hsf
      have hlt : c' < p * c' := by
        have h2 := hp.two_le
        have h1 : 1 ≤ c' := by omega
        nlinarith
      have hrepc' := IH c' hlt hsf'
        (fun q hq hqd => hcond q hq (hqd.mul_left p))
      have hrepp : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (p : ℤ) := by
        rcases (by omega : (HMod.hMod p 3) = 0 ∨ (HMod.hMod p 3) = 1) with h | h
        · have h3 : p = 3 := by
            have hd : (3 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero h
            rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd) with h' | h'
            · omega
            · omega
          exact ⟨0, 1, by rw [h3]; norm_num⟩
        · exact prime_sq_add_three_sq p hp h
      obtain ⟨X, Y, hXY⟩ := sq3_mul hrepp hrepc'
      exact ⟨X, Y, by rw [hXY]; push_cast; ring⟩

theorem sq_add_three_sq_of_squarefree_part (v c d : ℕ) (hv : v = c * d ^ 2)
    (hc : Squarefree c) (hcond : ∀ p : ℕ, p.Prime → p ∣ c → (Nat.mod p 3) ≠ 2) :
    ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (v : ℤ) := by
  obtain ⟨x, y, hxy⟩ := sq3_squarefree c hc hcond
  refine ⟨x * d, y * d, ?_⟩
  rw [hv]
  push_cast
  linear_combination ((d : ℕ) : ℤ) ^ 2 * hxy

end Ternary

namespace Ternary

theorem mod_three_of_isSquare_neg_three (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h : IsSquare (-3 : ZMod p)) :
    (HMod.hMod p 3) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := h
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := by
      have h2' : ((2 : ℤ) : ZMod p) = 0 := by exact_mod_cast h2
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2'
      exact_mod_cast this
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  set ω : ZMod p := (u - 1) * (2 : ZMod p)⁻¹ with hωdef
  have hω2 : (2 : ZMod p) * ω = u - 1 := by
    have h22 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    rw [hωdef]
    linear_combination (u - 1) * h22
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    have h4 : (4 : ZMod p) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination (2 * ω + u + 1) * hω2 - hu
    have h4ne : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2ne h2ne
    exact (mul_eq_zero.mp h4).resolve_left h4ne
  have hωne : ω ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hω2
    have h12 : (12 : ZMod p) = 0 := by
      linear_combination -hu + (u + 3) * hω2
    have hd : p ∣ 12 := by
      have h12' : ((12 : ℤ) : ZMod p) = 0 := by exact_mod_cast h12
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd 12 p).mp h12'
      exact_mod_cast this
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 4 * 3 from by norm_num at hd ⊢; exact hd) with h4 | h3'
    · have hd2 : p ∣ 2 := Nat.Prime.dvd_of_dvd_pow (n := 2) hp (by simpa [pow_two] using h4)
      have := Nat.le_of_dvd (by norm_num) hd2
      have := hp.two_le
      omega
    · have := Nat.le_of_dvd (by norm_num) h3'
      have := hp.two_le
      omega
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hquad
    simp at hquad
  have hω3 : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hquad
  set ωu : (ZMod p)ˣ := Units.mk0 ω hω0 with hωu
  have hωu3 : ωu ^ 3 = 1 := by
    ext
    rw [hωu, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    exact hω3
  have hord : orderOf ωu = 3 := by
    have hdvd : orderOf ωu ∣ 3 := orderOf_dvd_of_pow_eq_one hωu3
    have hne1 : orderOf ωu ≠ 1 := by
      intro h1
      have hu1 : ωu = 1 := orderOf_eq_one_iff.mp h1
      apply hωne
      have hval : (ωu : ZMod p) = 1 := by rw [hu1, Units.val_one]
      rwa [hωu, Units.val_mk0] at hval
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd) with h | h
    · omega
    · omega
  have hcard : 3 ∣ p - 1 := by
    have hdvd := orderOf_dvd_card (x := ωu)
    rw [hord] at hdvd
    have hc : Fintype.card (ZMod p)ˣ = p - 1 := by
      have h := ZMod.card_units_eq_totient p
      rw [Nat.totient_prime hp] at h
      simpa [Nat.card_eq_fintype_card] using h
    rwa [hc] at hdvd
  have := hp.two_le
  omega

end Ternary

def NodeClosed (T : Matrix (Fin 3) (Fin 3) ℤ) (t : ℤ) : Prop :=
  ∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}, Q.IsSymm → IsPositiveQ Q →
    EmbedsGram T Q → Represents Q t → IsUniversal Q

def NodeClosed₂ (T : Matrix (Fin 3) (Fin 3) ℤ) (t₁ t₂ : ℤ) : Prop :=
  ∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}, Q.IsSymm → IsPositiveQ Q →
    EmbedsGram T Q → Represents Q t₁ → Represents Q t₂ → IsUniversal Q

theorem nodeClosed_111 : NodeClosed !![1,0,0;0,1,0;0,0,1] 7 :=
  fun hs hpos h h7 => universal_of_embeds_111 hs hpos h h7

theorem nodeClosed_112 : NodeClosed !![1,0,0;0,1,0;0,0,2] 14 :=
  fun hs hpos h h14 => universal_of_embeds_112 hs hpos h h14

theorem nodeClosed_122 : NodeClosed !![1,0,0;0,2,0;0,0,2] 7 := by
  intro n Q hs hpos h h7
  rcases universal_or_cross_of_122 hs hpos h h7 with
    huniv | ⟨k, hk1, hk7, hemb, -⟩ | ⟨k, hk1, hk7, hemb, hrep⟩
  · exact huniv
  · exact universal_of_crossA122_child hk1 hk7 hemb
  · interval_cases k
    · exact absurd hrep crossB1_not_represents_7
    · exact hemb.isUniversal isUniversal_crossB122_2
    · exact hemb.isUniversal isUniversal_crossB122_3
    · exact absurd hrep crossB4_not_represents_7
    · exact absurd hrep crossB5_not_represents_7
    · exact hemb.isUniversal isUniversal_crossB122_6
    · exact hemb.isUniversal isUniversal_crossB122_7

theorem nodeClosed₂_N2 : NodeClosed₂ !![1,0,0;0,2,1;0,1,5] 7 15 := by
  intro n Q hs hpos h h7 h15
  rcases universal_or_cross_of_N2 hs hpos h h7 with
    huniv | ⟨k, hk1, hk7, hemb, hrep⟩ | ⟨k, hk1, hk7, hemb, hrep⟩ |
    ⟨k, hk1, hk7, hemb, hrep⟩ | ⟨k, hk1, hk8, hemb, hrep⟩
  · exact huniv
  · interval_cases k
    · exact hemb.isUniversal isUniversal_CN1_1
    · exact absurd hrep CN1_2_not_represents_7
    · exact hemb.isUniversal (isUniversal_CN1 3 univ_CN1_3)
    · exact hemb.isUniversal (isUniversal_CN1 4 univ_CN1_4)
    · intro m hm
      by_cases hm15 : m = 15
      · subst hm15
        have hc : ((15 : ℕ) : ℤ) = (15 : ℤ) := by norm_num
        rw [hc]
        exact h15
      · exact hemb.represents (represents_CN1_5 m hm hm15)
    · exact hemb.isUniversal (isUniversal_CN1 6 univ_CN1_6)
    · exact hemb.isUniversal (isUniversal_CN1 7 univ_CN1_7)
  · interval_cases k
    · exact hemb.isUniversal isUniversal_CN2_1
    · exact hemb.isUniversal isUniversal_CN2_2
    · exact hemb.isUniversal (isUniversal_CN2 3 univ_CN2_3)
    · exact hemb.isUniversal (isUniversal_CN2 4 univ_CN2_4)
    · exact hemb.isUniversal (isUniversal_CN2 5 univ_CN2_5)
    · exact hemb.isUniversal (isUniversal_CN2 6 univ_CN2_6)
    · exact hemb.isUniversal (isUniversal_CN2 7 univ_CN2_7)
  · interval_cases k
    · exact hemb.isUniversal isUniversal_CN3_1
    · exact hemb.isUniversal (isUniversal_CN3 2 univ_CN3_2)
    · exact hemb.isUniversal (isUniversal_CN3 3 univ_CN3_3)
    · exact hemb.isUniversal (isUniversal_CN3 4 univ_CN3_4)
    · exact absurd hrep CN3_5_not_represents_7
    · exact hemb.isUniversal (isUniversal_CN3 6 univ_CN3_6)
    · exact hemb.isUniversal (isUniversal_CN3 7 univ_CN3_7)
  · interval_cases k
    · exact absurd hrep CN4_1_not_represents_7
    · exact hemb.isUniversal (isUniversal_CN4 2 univ_CN4_2)
    · exact hemb.isUniversal (isUniversal_CN4 3 univ_CN4_3)
    · exact hemb.isUniversal (isUniversal_CN4 4 univ_CN4_4)
    · exact hemb.isUniversal (isUniversal_CN4 5 univ_CN4_5)
    · exact hemb.isUniversal (isUniversal_CN4 6 univ_CN4_6)
    · exact hemb.isUniversal (isUniversal_CN4 7 univ_CN4_7)
    · exact absurd hrep CN4_8_not_represents_7

theorem nodeClosed_124 : NodeClosed !![1,0,0;0,2,0;0,0,4] 14 := by
  intro n Q hs hpos h h14
  rcases universal_or_cross_of_124 hs hpos h h14 with
    huniv | ⟨k, hk1, hk14, hemb, hrep⟩ | ⟨k, hk1, hk14, hemb, hrep⟩ |
    ⟨k, hk1, hk14, hemb, hrep⟩ | ⟨k, hk1, hk14, hemb, hrep⟩ |
    ⟨k, hk1, hk14, hemb, hrep⟩
  · exact huniv
  · interval_cases k
    · exact hemb.isUniversal isUniversal_124_10_1
    · exact hemb.isUniversal (isUniversal_124_10 2 univ_124_10_2)
    · exact hemb.isUniversal (isUniversal_124_10 3 univ_124_10_3)
    · exact hemb.isUniversal (isUniversal_124_10 4 univ_124_10_4)
    · exact hemb.isUniversal isUniversal_124_10_5
    · exact hemb.isUniversal (isUniversal_124_10 6 univ_124_10_6)
    · exact absurd hrep ph124_10_7
    · exact absurd hrep ph124_10_8
    · exact hemb.isUniversal (isUniversal_124_10 9 univ_124_10_9)
    · exact hemb.isUniversal (isUniversal_124_10 10 univ_124_10_10)
    · exact absurd hrep ph124_10_11
    · exact absurd hrep ph124_10_12
    · exact hemb.isUniversal (isUniversal_124_10 13 univ_124_10_13)
    · exact hemb.isUniversal (isUniversal_124_10 14 univ_124_10_14)
  · interval_cases k
    · exact hemb.isUniversal isUniversal_124_01_1
    · exact hemb.isUniversal isUniversal_124_01_2
    · exact hemb.isUniversal (isUniversal_124_01 3 univ_124_01_3)
    · exact hemb.isUniversal (isUniversal_124_01 4 univ_124_01_4)
    · exact hemb.isUniversal (isUniversal_124_01 5 univ_124_01_5)
    · exact hemb.isUniversal (isUniversal_124_01 6 univ_124_01_6)
    · exact hemb.isUniversal (isUniversal_124_01 7 univ_124_01_7)
    · exact hemb.isUniversal (isUniversal_124_01 8 univ_124_01_8)
    · exact hemb.isUniversal (isUniversal_124_01 9 univ_124_01_9)
    · exact hemb.isUniversal (isUniversal_124_01 10 univ_124_01_10)
    · exact hemb.isUniversal (isUniversal_124_01 11 univ_124_01_11)
    · exact hemb.isUniversal (isUniversal_124_01 12 univ_124_01_12)
    · exact hemb.isUniversal (isUniversal_124_01 13 univ_124_01_13)
    · exact hemb.isUniversal (isUniversal_124_01 14 univ_124_01_14)
  · interval_cases k
    · exact absurd hrep ph124_02_1
    · exact hemb.isUniversal isUniversal_124_02_2
    · exact hemb.isUniversal (isUniversal_124_02 3 univ_124_02_3)
    · exact hemb.isUniversal (isUniversal_124_02 4 univ_124_02_4)
    · exact hemb.isUniversal (isUniversal_124_02 5 univ_124_02_5)
    · exact hemb.isUniversal (isUniversal_124_02 6 univ_124_02_6)
    · exact absurd hrep ph124_02_7
    · exact hemb.isUniversal (isUniversal_124_02 8 univ_124_02_8)
    · exact absurd hrep ph124_02_9
    · exact hemb.isUniversal (isUniversal_124_02 10 univ_124_02_10)
    · exact hemb.isUniversal (isUniversal_124_02 11 univ_124_02_11)
    · exact hemb.isUniversal (isUniversal_124_02 12 univ_124_02_12)
    · exact hemb.isUniversal (isUniversal_124_02 13 univ_124_02_13)
    · exact hemb.isUniversal (isUniversal_124_02 14 univ_124_02_14)
  · interval_cases k
    · exact hemb.isUniversal isUniversal_124_11_1
    · exact hemb.isUniversal (isUniversal_124_11 2 univ_124_11_2)
    · exact hemb.isUniversal isUniversal_124_11_3
    · exact hemb.isUniversal (isUniversal_124_11 4 univ_124_11_4)
    · exact hemb.isUniversal isUniversal_124_11_5
    · exact hemb.isUniversal (isUniversal_124_11 6 univ_124_11_6)
    · exact hemb.isUniversal (isUniversal_124_11 7 univ_124_11_7)
    · exact hemb.isUniversal (isUniversal_124_11 8 univ_124_11_8)
    · exact hemb.isUniversal (isUniversal_124_11 9 univ_124_11_9)
    · exact hemb.isUniversal (isUniversal_124_11 10 univ_124_11_10)
    · exact hemb.isUniversal (isUniversal_124_11 11 univ_124_11_11)
    · exact hemb.isUniversal (isUniversal_124_11 12 univ_124_11_12)
    · exact hemb.isUniversal (isUniversal_124_11 13 univ_124_11_13)
    · exact hemb.isUniversal (isUniversal_124_11 14 univ_124_11_14)
  · interval_cases k
    ·
      exfalso
      obtain ⟨W, hW⟩ := hemb
      have hval : (0:ℤ) ≤ evalQ !![1,0,0,0;0,2,0,1;0,0,4,2;0,1,2,1]
          ![0, 1, 1, -2] := by
        rw [← hW, Fifteen.evalQ_pullback]
        exact Fifteen.IsPositiveQ.psd hpos _
      simp [evalQ, Fin.sum_univ_four] at hval
    · exact hemb.isUniversal isUniversal_124_12_2
    · exact hemb.isUniversal (isUniversal_124_12 3 univ_124_12_3)
    · exact hemb.isUniversal (isUniversal_124_12 4 univ_124_12_4)
    · exact hemb.isUniversal isUniversal_124_12_5
    · exact hemb.isUniversal (isUniversal_124_12 6 univ_124_12_6)
    · exact absurd hrep ph124_12_7
    · exact absurd hrep ph124_12_8
    · exact hemb.isUniversal (isUniversal_124_12 9 univ_124_12_9)
    · exact hemb.isUniversal (isUniversal_124_12 10 univ_124_12_10)
    · exact absurd hrep ph124_12_11
    · exact absurd hrep ph124_12_12
    · exact hemb.isUniversal (isUniversal_124_12 13 univ_124_12_13)
    · exact hemb.isUniversal (isUniversal_124_12 14 univ_124_12_14)

theorem fifteen_reverse_of_nodes
    (H113 : NodeClosed !![1,0,0;0,1,0;0,0,3] 6)
    (H123 : NodeClosed !![1,0,0;0,2,0;0,0,3] 10)
    (H125 : NodeClosed₂ !![1,0,0;0,2,0;0,0,5] 10 15)
    (HN1 : NodeClosed₂ !![1,0,0;0,2,1;0,1,4] 7 10)
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (hrep : ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k) :
    IsUniversal Q := by
  have h1 := hrep 1 (Finset.mem_Icc.mpr (by norm_num))
  have h2 := hrep 2 (Finset.mem_Icc.mpr (by norm_num))
  have h3 := hrep 3 (Finset.mem_Icc.mpr (by norm_num))
  have h5 := hrep 5 (Finset.mem_Icc.mpr (by norm_num))
  have h6 := hrep 6 (Finset.mem_Icc.mpr (by norm_num))
  have h7 := hrep 7 (Finset.mem_Icc.mpr (by norm_num))
  have h10 := hrep 10 (Finset.mem_Icc.mpr (by norm_num))
  have h14 := hrep 14 (Finset.mem_Icc.mpr (by norm_num))
  have h15 := hrep 15 (Finset.mem_Icc.mpr (by norm_num))
  rcases embeds_ternary hs hpos h1 h2 h3 h5 with
    h' | h' | h' | h' | h' | h' | h' | h' | h'
  · exact nodeClosed_111 hs hpos h' h7
  · exact nodeClosed_112 hs hpos h' h14
  · exact H113 hs hpos h' h6
  · exact nodeClosed_122 hs hpos h' h7
  · exact H123 hs hpos h' h10
  · exact nodeClosed_124 hs hpos h' h14
  · exact H125 hs hpos h' h10 h15
  · exact HN1 hs hpos h' h7 h10
  · exact nodeClosed₂_N2 hs hpos h' h7 h15

theorem fifteen_reverse_of_nine
    (H113 : NodeClosed !![1,0,0;0,1,0;0,0,3] 6)
    (H123 : NodeClosed !![1,0,0;0,2,0;0,0,3] 10)
    (H125 : NodeClosed₂ !![1,0,0;0,2,0;0,0,5] 10 15)
    (HN1 : NodeClosed₂ !![1,0,0;0,2,1;0,1,4] 7 10)
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (hs : Q.IsSymm) (hpos : IsPositiveQ Q)
    (hrep : ∀ k ∈ ({1, 2, 3, 5, 6, 7, 10, 14, 15} : Finset ℕ), Represents Q k) :
    IsUniversal Q := by
  have h1 := hrep 1 (by decide)
  have h2 := hrep 2 (by decide)
  have h3 := hrep 3 (by decide)
  have h5 := hrep 5 (by decide)
  have h6 := hrep 6 (by decide)
  have h7 := hrep 7 (by decide)
  have h10 := hrep 10 (by decide)
  have h14 := hrep 14 (by decide)
  have h15 := hrep 15 (by decide)
  rcases embeds_ternary hs hpos h1 h2 h3 h5 with
    h' | h' | h' | h' | h' | h' | h' | h' | h'
  · exact nodeClosed_111 hs hpos h' h7
  · exact nodeClosed_112 hs hpos h' h14
  · exact H113 hs hpos h' h6
  · exact nodeClosed_122 hs hpos h' h7
  · exact H123 hs hpos h' h10
  · exact nodeClosed_124 hs hpos h' h14
  · exact H125 hs hpos h' h10 h15
  · exact HN1 hs hpos h' h7 h10
  · exact nodeClosed₂_N2 hs hpos h' h7 h15

theorem conway_fifteen_of_nodes
    (H113 : NodeClosed !![1,0,0;0,1,0;0,0,3] 6)
    (H123 : NodeClosed !![1,0,0;0,2,0;0,0,3] 10)
    (H125 : NodeClosed₂ !![1,0,0;0,2,0;0,0,5] 10 15)
    (HN1 : NodeClosed₂ !![1,0,0;0,2,1;0,1,4] 7 10)
    {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ)
    (hsymm : Q.IsSymm) (hpos : IsPositiveQ Q) :
    IsUniversal Q ↔ ∀ k ∈ Finset.Icc (1 : ℤ) 15, Represents Q k := by
  constructor
  · exact Fifteen.forward Q
  · exact fifteen_reverse_of_nodes H113 H123 H125 HN1 Q
      hsymm hpos

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

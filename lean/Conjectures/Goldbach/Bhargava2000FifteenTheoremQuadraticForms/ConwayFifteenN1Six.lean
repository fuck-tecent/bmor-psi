import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen126

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl

private theorem avoids_double (m : ℕ) (h4 : Nat.mod m 4 ≠ 0) (h5 : Nat.mod m 8 ≠ 5) :
    ∀ a b : ℕ, 2 * m ≠ 4 ^ a * (16 * b + 10) := by
  by_cases he : Nat.mod m 2 = 0
  · obtain ⟨v, rfl⟩ : ∃ v, m = 2 * v := ⟨m / 2, by (simp only [natRem] at *; omega)⟩
    have hv4 : Nat.mod v 4 ≠ 0 := by (simp only [natRem] at *; omega)
    have hv16 : Nat.mod v 16 ≠ 10 := by (simp only [natRem] at *; omega)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Ternary.avoids123_four_mul v (Ternary.avoids123_of_mod v hv16 hv4)
  · exact Ternary.avoids123_of_mod (2 * m) (by (simp only [natRem] at *; omega)) (by (simp only [natRem] at *; omega))

theorem represents126_of_residue (m : ℕ) (hm : 0 < m)
    (h4 : Nat.mod m 4 ≠ 0) (h5 : Nat.mod m 8 ≠ 5) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 6 * z ^ 2 = (m : ℤ) :=
  Ternary126.represents_126 m hm (avoids_double m h4 h5)

theorem represents_F0_6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4
        obtain ⟨x, y, z, w, h⟩ := ih m (by omega) (by omega)
        exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
          push_cast at h ⊢
          linear_combination 4 * h⟩
      · by_cases h5 : Nat.mod n 8 = 5
        · by_cases hs : n ≤ 14
          · have hnsmall : n = 5 ∨ n = 13 := by (simp only [natRem] at *; omega)
            rcases hnsmall with rfl | rfl
            · exact ⟨-1, -1, 1, 0, by norm_num⟩
            · exact ⟨-3, -1, 1, 0, by norm_num⟩
          · let m := n - 14
            have hm : 0 < m := by (simp only [natRem] at *; omega)
            obtain ⟨x, y, w, hxyw⟩ :=
              represents126_of_residue m hm (by (simp only [natRem] at *; omega)) (by (simp only [natRem] at *; omega))
            have hmcast : (m : ℤ) = (n : ℤ) - 14 := by
              dsimp [m]
              (simp only [natRem] at *; omega)
            rw [hmcast] at hxyw
            exact ⟨x, y - 1, 2, w, by linear_combination hxyw⟩
        · obtain ⟨x, y, w, hxyw⟩ :=
            represents126_of_residue n hn (by (simp only [natRem] at *; omega)) h5
          exact ⟨x, y, 0, w, by linear_combination hxyw⟩

theorem represents_F3_6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 4 * z * w +
        6 * w ^ 2 = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4
        obtain ⟨x, y, z, w, h⟩ := ih m (by omega) (by omega)
        exact ⟨2 * x, 2 * y, 2 * z, 2 * w, by
          push_cast at h ⊢
          linear_combination 4 * h⟩
      · by_cases h5 : Nat.mod n 8 = 5
        · by_cases hs : n ≤ 102
          · have hnsmall : n = 5 ∨ n = 13 ∨ n = 21 ∨ n = 29 ∨ n = 37 ∨
                n = 45 ∨ n = 53 ∨ n = 61 ∨ n = 69 ∨ n = 77 ∨ n = 85 ∨
                n = 93 ∨ n = 101 := by (simp only [natRem] at *; omega)
            rcases hnsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨-1, -1, 1, 0, by norm_num⟩
            · exact ⟨-3, -1, 1, 0, by norm_num⟩
            · exact ⟨-3, -1, 2, -1, by norm_num⟩
            · exact ⟨-5, -1, 1, 0, by norm_num⟩
            · exact ⟨-5, -1, 2, -1, by norm_num⟩
            · exact ⟨-5, -3, 2, -1, by norm_num⟩
            · exact ⟨-7, -1, 1, 0, by norm_num⟩
            · exact ⟨-7, -1, 2, -1, by norm_num⟩
            · exact ⟨-7, -3, 2, -1, by norm_num⟩
            · exact ⟨-7, -4, 1, 0, by norm_num⟩
            · exact ⟨-9, -1, 1, 0, by norm_num⟩
            · exact ⟨-9, -1, 2, -1, by norm_num⟩
            · exact ⟨-9, -3, 2, -1, by norm_num⟩
          · let m := n - 102
            have hm : 0 < m := by (simp only [natRem] at *; omega)
            obtain ⟨x, y, w, hxyw⟩ :=
              represents126_of_residue m hm (by (simp only [natRem] at *; omega)) (by (simp only [natRem] at *; omega))
            have hmcast : (m : ℤ) = (n : ℤ) - 102 := by
              dsimp [m]
              (simp only [natRem] at *; omega)
            rw [hmcast] at hxyw
            exact ⟨x, y - 3, 6, w - 2, by linear_combination hxyw⟩
        · obtain ⟨x, y, w, hxyw⟩ :=
            represents126_of_residue n hn (by (simp only [natRem] at *; omega)) h5
          exact ⟨x, y, 0, w, by linear_combination hxyw⟩

theorem isUniversal_of_poly {b c k : ℤ}
    (h : ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 +
        2 * b * y * w + 2 * c * z * w + k * w ^ 2 = (n : ℤ)) :
    IsUniversal (childMatrix b c k) := by
  intro n hn
  obtain ⟨x, y, z, w, hxyzw⟩ := h n hn
  refine ⟨![x, y, z, w], ?_⟩
  rw [evalQ_childMatrix]
  simpa using hxyzw

theorem universal_F0_6 : IsUniversal (childMatrix 0 0 6) :=
  isUniversal_of_poly (by simpa using represents_F0_6)

theorem universal_F3_6 : IsUniversal (childMatrix 0 2 6) :=
  isUniversal_of_poly (by simpa using represents_F3_6)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

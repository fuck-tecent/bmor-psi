import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Six

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl

/-! Two further `N₁` children.  The first is the index-two neighbour of
`⟨1,2,6⟩`; its nontrivial coset is controlled by an all-odd
`⟨1,2,3⟩` representation. -/

set_option maxHeartbeats 1000000 in
private theorem represents123_all_odd_of_mod16_six (N : ℕ) (hN : 0 < N)
    (h16 : Nat.mod N 16 = 6) :
    ∃ a b c : ℤ, Odd a ∧ Odd b ∧ Odd c ∧
      a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = (N : ℤ) := by
  have havoid : ∀ r s : ℕ, N ≠ 4 ^ r * (16 * s + 10) := by
    exact Ternary.avoids123_of_mod N (by (simp only [natRem] at *; omega)) (by (simp only [natRem] at *; omega))
  have hNshape : (N : ℤ) = 16 * (N / 16 : ℕ) + 6 := by (simp only [natRem] at *; omega)
  obtain ⟨a, b, c, habc⟩ := Ternary.represents_123 N hN havoid
  rcases Int.even_or_odd a with ⟨A, hA⟩ | ⟨A, hA⟩ <;>
    rcases Int.even_or_odd b with ⟨B, hB⟩ | ⟨B, hB⟩ <;>
      rcases Int.even_or_odd c with ⟨C, hC⟩ | ⟨C, hC⟩
  · exfalso
    rw [hA, hB, hC] at habc
    have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
    rw [hNshape] at hz
    push_cast at hz
    ring_nf at hz
    simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
    have hbad : ∀ A B C : ZMod 16,
        (2 * A) ^ 2 + 2 * (2 * B) ^ 2 + 3 * (2 * C) ^ 2 ≠ 6 := by decide
    exact hbad A B C (by
      ring_nf
      simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
        zero_add, add_zero] using hz)
  · exfalso
    rw [hA, hB, hC] at habc
    have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
    rw [hNshape] at hz
    push_cast at hz
    ring_nf at hz
    simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
    have hbad : ∀ A B C : ZMod 16,
        (2 * A) ^ 2 + 2 * (2 * B) ^ 2 + 3 * (2 * C + 1) ^ 2 ≠ 6 := by decide
    exact hbad A B C (by
      ring_nf
      simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
        zero_add, add_zero] using hz)
  · -- even, odd, even: reflect in the vector `(1,0,1)`
    rw [hA, hB, hC] at habc
    rcases Int.even_or_odd A with ⟨r, hr⟩ | ⟨r, hr⟩ <;>
      rcases Int.even_or_odd C with ⟨s, hs⟩ | ⟨s, hs⟩
    · exfalso
      rw [hr, hs] at habc
      have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
      rw [hNshape] at hz
      push_cast at hz
      ring_nf at hz
      simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
      have hbad : ∀ r B s : ZMod 16,
          (2 * (2 * r)) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (2 * (2 * s)) ^ 2 ≠ 6 := by
        decide
      exact hbad r B s (by
        ring_nf
        simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
          zero_add, add_zero] using hz)
    · exfalso
      rw [hr, hs] at habc
      have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
      rw [hNshape] at hz
      push_cast at hz
      ring_nf at hz
      simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
      have hbad : ∀ r B s : ZMod 16,
          (2 * (2 * r)) ^ 2 + 2 * (2 * B + 1) ^ 2 +
            3 * (2 * (2 * s + 1)) ^ 2 ≠ 6 := by decide
      exact hbad r B s (by
        ring_nf
        simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
          zero_add, add_zero] using hz)
    · refine ⟨A - 3 * C, b, -A - C, ?_, ?_, ?_, ?_⟩
      · rw [hr, hs]
        exact ⟨r - 3 * s, by ring⟩
      · exact ⟨B, hB⟩
      · rw [hr, hs]
        exact ⟨-r - s - 1, by ring⟩
      · rw [hB]
        have hreflect :
            (A - 3 * C) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (-A - C) ^ 2 =
              (2 * A) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (2 * C) ^ 2 := by ring
        calc
          (A - 3 * C) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (-A - C) ^ 2 =
              (2 * A) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (2 * C) ^ 2 := hreflect
          _ = (N : ℤ) := by
            convert habc using 1
            all_goals ring
    · exfalso
      rw [hr, hs] at habc
      have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
      rw [hNshape] at hz
      push_cast at hz
      ring_nf at hz
      simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
      have hbad : ∀ r B s : ZMod 16,
          (2 * (2 * r + 1)) ^ 2 + 2 * (2 * B + 1) ^ 2 +
            3 * (2 * (2 * s + 1)) ^ 2 ≠ 6 := by decide
      exact hbad r B s (by
        ring_nf
        simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
          zero_add, add_zero] using hz)
  · exfalso
    rw [hA, hB, hC] at habc
    have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
    rw [hNshape] at hz
    push_cast at hz
    ring_nf at hz
    simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
    have hbad : ∀ A B C : ZMod 16,
        (2 * A) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (2 * C + 1) ^ 2 ≠ 6 := by decide
    exact hbad A B C (by
      ring_nf
      simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
        zero_add, add_zero] using hz)
  · exfalso
    rw [hA, hB, hC] at habc
    have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
    rw [hNshape] at hz
    push_cast at hz
    ring_nf at hz
    simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
    have hbad : ∀ A B C : ZMod 16,
        (2 * A + 1) ^ 2 + 2 * (2 * B) ^ 2 + 3 * (2 * C) ^ 2 ≠ 6 := by decide
    exact hbad A B C (by
      ring_nf
      simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
        zero_add, add_zero] using hz)
  · exfalso
    rw [hA, hB, hC] at habc
    have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
    rw [hNshape] at hz
    push_cast at hz
    ring_nf at hz
    simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
    have hbad : ∀ A B C : ZMod 16,
        (2 * A + 1) ^ 2 + 2 * (2 * B) ^ 2 + 3 * (2 * C + 1) ^ 2 ≠ 6 := by decide
    exact hbad A B C (by
      ring_nf
      simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
        zero_add, add_zero] using hz)
  · exfalso
    rw [hA, hB, hC] at habc
    have hz := congrArg (fun z : ℤ => (z : ZMod 16)) habc
    rw [hNshape] at hz
    push_cast at hz
    ring_nf at hz
    simp only [show (16 : ZMod 16) = 0 by decide, mul_zero, add_zero] at hz
    have hbad : ∀ A B C : ZMod 16,
        (2 * A + 1) ^ 2 + 2 * (2 * B + 1) ^ 2 + 3 * (2 * C) ^ 2 ≠ 6 := by decide
    exact hbad A B C (by
      ring_nf
      simpa only [show (16 : ZMod 16) = 0 by decide, zero_mul, mul_zero,
        zero_add, add_zero] using hz)
  · exact ⟨a, b, c, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, habc⟩

theorem represents_F1_4 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * y * w +
        4 * w ^ 2 = (n : ℤ) := by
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
        · let N := 2 * n - 4
          have hN : 0 < N := by dsimp [N]; (simp only [natRem] at *; omega)
          have hN16 : Nat.mod N 16 = 6 := by dsimp [N]; (simp only [natRem] at *; omega)
          obtain ⟨a, b, c, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, habc⟩ :=
            represents123_all_odd_of_mod16_six N hN hN16
          have hNcast : (N : ℤ) = 2 * (n : ℤ) - 4 := by dsimp [N]; (simp only [natRem] at *; omega)
          rw [hNcast, hA, hB, hC] at habc
          refine ⟨-(2 * B + 1), -(A + 1) - C, C, C + 1, ?_⟩
          ring_nf at habc ⊢
          nlinarith only [habc]
        · obtain ⟨X, Y, W, hXYW⟩ :=
            represents126_of_residue n hn (by (simp only [natRem] at *; omega)) h5
          refine ⟨-X, -Y - W, W, W, ?_⟩
          linear_combination hXYW

theorem universal_F1_4 : IsUniversal (childMatrix 1 0 4) :=
  isUniversal_of_poly (by simpa using represents_F1_4)

/-! The determinant-40 child is the 2-neighbour of the already proved
`⟨1,2,4⟩` child `P02k6`.  Three rational changes of variables cover every
parity class except `(Y,Z,W) = (1,1,0) mod 2`; that last class has value
`2` or `3 mod 4`, so it cannot occur when the target is `1 mod 4`. -/

private theorem represents_F2_6_of_mod4_one (n : ℕ) (hn : 0 < n)
    (hn4 : Nat.mod n 4 = 1) :
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * z * w +
        6 * w ^ 2 = (n : ℤ) := by
  obtain ⟨v, hv⟩ := n1Target_P02k6 n hn
  let X := v 0
  let Y := v 1
  let Z := v 2
  let W := v 3
  have hP : X ^ 2 + 2 * Y ^ 2 + 4 * Z ^ 2 + 4 * Z * W +
      6 * W ^ 2 = (n : ℤ) := by
    have hP' := hv
    simp [evalQ, Fin.sum_univ_four] at hP'
    dsimp [X, Y, Z, W]
    ring_nf at hP' ⊢
    exact hP'
  rcases Int.even_or_odd Z with ⟨C, hC⟩ | ⟨C, hC⟩
  · -- The second neighbour map; it only requires `Z` even.
    refine ⟨-X, -Y - C, Z, -W - C, ?_⟩
    rw [hC] at hP ⊢
    linear_combination hP
  · rcases Int.even_or_odd W with ⟨D, hD⟩ | ⟨D, hD⟩
    · rcases Int.even_or_odd Y with ⟨B, hB⟩ | ⟨B, hB⟩
      · -- The third neighbour map: `Y` and `W` have the same parity.
        refine ⟨-X, -B - 2 * C - 1 - 3 * D, Z, -B + D, ?_⟩
        rw [hB, hC, hD] at hP
        rw [hC]
        linear_combination hP
      · -- The unique uncovered parity class has the wrong value mod `4`.
        exfalso
        rw [hB, hC, hD] at hP
        have hnshape : (n : ℤ) = 4 * (n / 4 : ℕ) + 1 := by (simp only [natRem] at *; omega)
        have hz := congrArg (fun t : ℤ => (t : ZMod 4)) hP
        rw [hnshape] at hz
        push_cast at hz
        ring_nf at hz
        simp only [show (4 : ZMod 4) = 0 by decide, mul_zero, add_zero] at hz
        have hbad : ∀ X B C D : ZMod 4,
            X ^ 2 + 2 * (2 * B + 1) ^ 2 + 4 * (2 * C + 1) ^ 2 +
              4 * (2 * C + 1) * (2 * D) + 6 * (2 * D) ^ 2 ≠ 1 := by
          decide
        exact hbad X B C D (by
          ring_nf
          simpa only [show (4 : ZMod 4) = 0 by decide, zero_mul, mul_zero,
            zero_add, add_zero] using hz)
    · -- The first neighbour map; it requires `Z` and `W` to have one parity.
      refine ⟨-X, -Y - C - D - 1, Z + W, D - C, ?_⟩
      rw [hC, hD] at hP ⊢
      linear_combination hP

theorem represents_F2_6 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * z * w +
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
        · exact represents_F2_6_of_mod4_one n hn (by (simp only [natRem] at *; omega))
        · obtain ⟨x, y, w, hxyw⟩ :=
            represents126_of_residue n hn (by (simp only [natRem] at *; omega)) h5
          exact ⟨x, y, 0, w, by linear_combination hxyw⟩

theorem universal_F2_6 : IsUniversal (childMatrix 0 1 6) :=
  isUniversal_of_poly (by simpa using represents_F2_6)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

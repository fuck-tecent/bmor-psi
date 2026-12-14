import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Ternary113

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl

/-! The denominator-three `⟨1,1,3⟩` neighbour of `F2_7`.

This file deliberately isolates the part of the classical neighbour descent
which has no 3-adic exceptional branch.  The complementary branch has
3-adic valuation exactly one and needs a different neighbour; keeping the
statement below separate prevents accidentally treating the zero fibre as
covered. -/

private def q27 {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * z * w + 7 * w ^ 2

private theorem descend3_27 (N l₀ l₁ l₂ l₃ : ℤ)
    (hfac : q27 l₀ l₁ l₂ l₃ = 9 * N)
    (h₀ : 3 ∣ l₀) (h₁ : 3 ∣ l₁) (h₂ : 3 ∣ l₂) (h₃ : 3 ∣ l₃) :
    ∃ x y z w : ℤ, q27 x y z w = N := by
  obtain ⟨x, rfl⟩ := h₀
  obtain ⟨y, rfl⟩ := h₁
  obtain ⟨z, rfl⟩ := h₂
  obtain ⟨w, rfl⟩ := h₃
  refine ⟨x, y, z, w, ?_⟩
  dsimp [q27] at hfac ⊢
  ring_nf at hfac ⊢
  linarith

private theorem cover113_27 : ∀ A B C : ZMod 3,
    A ^ 2 + B ^ 2 + 3 * C ^ 2 ≠ 0 →
      ((-3*A = 0 ∧ -B-2*C-20 = 0 ∧ B+2*C-7 = 0 ∧ -B+C+1 = 0) ∨
       (-3*A = 0 ∧ (27 : ZMod 3) = 0 ∧ -B-2*C-7 = 0 ∧ B-C+1 = 0) ∨
       (-3*A = 0 ∧ -B+2*C-20 = 0 ∧ B-2*C-7 = 0 ∧ -B-C+1 = 0) ∨
       (-3*A = 0 ∧ (27 : ZMod 3) = 0 ∧ -B+2*C-7 = 0 ∧ B+C+1 = 0) ∨
       (-3*B = 0 ∧ -A-2*C-20 = 0 ∧ A+2*C-7 = 0 ∧ -A+C+1 = 0) ∨
       (-3*B = 0 ∧ (27 : ZMod 3) = 0 ∧ -A-2*C-7 = 0 ∧ A-C+1 = 0)) := by
  decide +kernel

private theorem dvd3_of_zmod27 (r : ℤ) (hr : (r : ZMod 3) = 0) : 3 ∣ r :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hr

private theorem from113_shift_27 {N : ℤ}
    (hN3 : (N : ZMod 3) ≠ 0)
    (h : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = N - 141) :
    ∃ x y z w : ℤ, q27 x y z w = N := by
  obtain ⟨a, b, c, habc⟩ := h
  have hmod : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 +
      3 * (c : ZMod 3) ^ 2 ≠ 0 := by
    intro hz
    apply hN3
    have hc := congrArg (fun t : ℤ => (t : ZMod 3)) habc
    push_cast at hc
    have h141 : (141 : ZMod 3) = 0 := by decide
    rw [h141, sub_zero] at hc
    exact hc.symm.trans hz
  rcases cover113_27 (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) hmod with
      h | h | h | h | h | h
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_27 N (-3*a) (-b-2*c-20) (b+2*c-7) (-b+c+1)
    · dsimp [q27]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod27 <;> push_cast <;> assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_27 N (-3*a) 27 (-b-2*c-7) (b-c+1)
    · dsimp [q27]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod27 <;> push_cast <;> assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_27 N (-3*a) (-b+2*c-20) (b-2*c-7) (-b-c+1)
    · dsimp [q27]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod27 <;> push_cast <;> assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_27 N (-3*a) 27 (-b+2*c-7) (b+c+1)
    · dsimp [q27]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod27 <;> push_cast <;> assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_27 N (-3*b) (-a-2*c-20) (a+2*c-7) (-a+c+1)
    · dsimp [q27]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod27 <;> push_cast <;> assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_27 N (-3*b) 27 (-a-2*c-7) (a-c+1)
    · dsimp [q27]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod27 <;> push_cast <;> assumption

private def smallWitness27 (n : ℕ) : Option (ℤ × ℤ × ℤ × ℤ) :=
  match n with
  | 1 => some (-1, 0, 0, 0)
  | 2 => some (0, -1, 0, 0)
  | 4 => some (-2, 0, 0, 0)
  | 5 => some (-1, -1, 1, 0)
  | 7 => some (0, 0, 0, -1)
  | 8 => some (-2, -1, 1, 0)
  | 10 => some (-1, -1, 0, -1)
  | 11 => some (-3, -1, 0, 0)
  | 13 => some (-3, -1, 1, 0)
  | 14 => some (-1, -2, 1, -1)
  | 16 => some (-4, 0, 0, 0)
  | 17 => some (-3, -2, 0, 0)
  | 19 => some (-2, -2, 0, -1)
  | 20 => some (-4, -1, 1, 0)
  | 22 => some (-3, -2, 1, -1)
  | 23 => some (-4, 0, 0, -1)
  | 25 => some (-5, 0, 0, 0)
  | 26 => some (-3, -2, 1, 1)
  | 28 => some (-3, -2, 2, -1)
  | 29 => some (-5, -1, 1, 0)
  | 31 => some (-4, -2, 0, -1)
  | 32 => some (-5, 0, 0, -1)
  | 34 => some (-5, -1, 0, -1)
  | 35 => some (-4, -2, 2, -1)
  | 37 => some (-4, -3, 1, -1)
  | 38 => some (-6, -1, 0, 0)
  | 40 => some (-6, -1, 1, 0)
  | 41 => some (-5, -3, 1, 0)
  | 43 => some (-6, 0, 0, -1)
  | 44 => some (-6, -2, 0, 0)
  | 46 => some (-5, -3, 1, -1)
  | 47 => some (-5, -3, 2, 0)
  | 49 => some (-7, 0, 0, 0)
  | 50 => some (-6, -1, 2, 0)
  | 52 => some (-6, -3, 1, 0)
  | 53 => some (-7, -1, 1, 0)
  | 55 => some (-6, -2, 2, -1)
  | 56 => some (-7, 0, 0, -1)
  | 58 => some (-7, -1, 0, -1)
  | 59 => some (-5, -1, 2, -2)
  | 61 => some (-6, -3, 0, -1)
  | 62 => some (-7, -2, 1, -1)
  | 64 => some (-8, 0, 0, 0)
  | 65 => some (-7, -3, 1, 0)
  | 67 => some (-7, -3, 0, 0)
  | 68 => some (-8, -1, 1, 0)
  | 70 => some (-7, -3, 1, -1)
  | 71 => some (-8, 0, 0, -1)
  | 73 => some (-8, -1, 0, -1)
  | 74 => some (-7, -3, 0, -1)
  | 76 => some (-7, -2, 2, 1)
  | 77 => some (-8, -2, 1, -1)
  | 79 => some (-8, -2, 0, -1)
  | 80 => some (-8, -3, 1, 0)
  | 82 => some (-8, -3, 0, 0)
  | 83 => some (-9, -1, 0, 0)
  | 85 => some (-9, -1, 1, 0)
  | 86 => some (-8, -3, 2, 0)
  | 88 => some (-9, 0, 0, -1)
  | 89 => some (-9, -2, 0, 0)
  | 91 => some (-8, -2, 2, 1)
  | 92 => some (-8, -4, 1, 0)
  | 94 => some (-9, -2, 1, -1)
  | 95 => some (-9, -1, 2, 0)
  | 97 => some (-9, -3, 1, 0)
  | 98 => some (-9, -2, 1, 1)
  | 100 => some (-10, 0, 0, 0)
  | 101 => some (-8, -4, 1, 1)
  | 103 => some (-9, -3, 2, 0)
  | 104 => some (-10, -1, 1, 0)
  | 106 => some (-9, -3, 0, -1)
  | 107 => some (-10, 0, 0, -1)
  | 109 => some (-10, -1, 0, -1)
  | 110 => some (-8, -5, 2, 0)
  | 112 => some (-8, -3, 1, 2)
  | 113 => some (-10, -2, 1, -1)
  | 115 => some (-10, -2, 0, -1)
  | 116 => some (-10, -3, 1, 0)
  | 118 => some (-10, -3, 0, 0)
  | 119 => some (-10, -2, 2, -1)
  | 121 => some (-11, 0, 0, 0)
  | 122 => some (-10, -3, 2, 0)
  | 124 => some (-9, -4, 2, 1)
  | 125 => some (-11, -1, 1, 0)
  | 127 => some (-10, -2, 2, 1)
  | 128 => some (-11, 0, 0, -1)
  | 130 => some (-11, -1, 0, -1)
  | 131 => some (-9, -5, 0, 0)
  | 133 => some (-10, -4, 1, -1)
  | 134 => some (-11, -2, 1, -1)
  | 136 => some (-11, -2, 0, -1)
  | 137 => some (-11, -3, 1, 0)
  | 139 => some (-11, -3, 0, 0)
  | 140 => some (-11, -2, 2, -1)
  | _ => none

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem smallWitness27_sound (n : ℕ) (hn : n ≤ 141) :
    match smallWitness27 n with
    | some (x, y, z, w) => q27 x y z w = (n : ℤ)
    | none => 3 ∣ n := by
  have check : ∀ i : Fin 142,
      (match smallWitness27 i.val with
      | some (x, y, z, w) => decide (q27 x y z w = (i.val : ℤ))
      | none => decide (3 ∣ i.val)) = true := by decide +kernel
  have h := check ⟨n, by omega⟩
  cases hv : smallWitness27 n with
  | none => simpa [hv] using h
  | some v =>
    obtain ⟨x, y, z, w⟩ := v
    simpa [hv] using h

set_option maxRecDepth 10000 in
private theorem represents_F2_7_small_unit (n : ℕ) (hn : n ≤ 141)
    (h3 : ¬ 3 ∣ n) :
    ∃ x y z w : ℤ, q27 x y z w = (n : ℤ) := by
  have hs := smallWitness27_sound n hn
  cases hw : smallWitness27 n with
  | none =>
      rw [hw] at hs
      exact absurd hs h3
  | some v =>
      rcases v with ⟨x, y, z, w⟩
      rw [hw] at hs
      exact ⟨x, y, z, w, hs⟩

/-- The verified denominator-three branch: every positive target prime to
three is represented by `F2_7`. -/
theorem represents_F2_7_of_not_dvd_three (n : ℕ) (hn : 0 < n)
    (h3 : ¬ 3 ∣ n) :
    ∃ x y z w : ℤ, q27 x y z w = (n : ℤ) := by
  by_cases hn141 : n ≤ 141
  · exact represents_F2_7_small_unit n hn141 h3
  · have hsrc : 0 < n - 141 := by omega
    have hsrc6 : Nat.mod (n - 141) 9 ≠ 6 := by simp only [natRem]; omega
    have hsrc0 : Nat.mod (n - 141) 9 ≠ 0 := by simp only [natRem]; omega
    obtain ⟨a, b, c, habc⟩ := Ankeny113.represents_113 (n - 141) hsrc
      (Ankeny113.avoids113_of_mod (n - 141) hsrc6 hsrc0)
    apply from113_shift_27 (N := (n : ℤ))
    · intro hz
      have hd : (3 : ℤ) ∣ (n : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 3).mp hz
      exact h3 (by exact_mod_cast hd)
    · have hcast : ((n - 141 : ℕ) : ℤ) = (n : ℤ) - 141 := by omega
      rw [hcast] at habc
      exact ⟨a, b, c, habc⟩

/-- Public polynomial form of the denominator-three branch. -/
theorem represents_F2_7_of_not_dvd_three_poly (n : ℕ) (hn : 0 < n)
    (h3 : ¬ 3 ∣ n) :
    ∃ x y z w : ℤ,
      x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * z * w + 7 * w ^ 2 =
        (n : ℤ) := by
  simpa [q27] using represents_F2_7_of_not_dvd_three n hn h3

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

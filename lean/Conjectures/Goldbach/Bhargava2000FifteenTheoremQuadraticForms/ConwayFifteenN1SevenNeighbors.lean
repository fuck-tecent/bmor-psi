import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1SevenFinal

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

private theorem natRem (n k : ℕ) : Nat.mod n k = HMod.hMod n k := rfl

/-! Rational ternary neighbours of the remaining child `F1_7`.

Six denominator-three copies of `⟨1,1,3⟩` cover every residue triple
whose value is not divisible by three.  Two copies of `⟨1,1,2⟩` cover
every residue triple whose value is divisible by three.  Consequently the
only targets not supplied by the two already proved ternary theorems are
the simultaneous local obstruction `n ≡ 30 (mod 48)`.
-/

private def q17 {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 2 * y * w + 7 * w ^ 2

private theorem descend3_17 (N l₀ l₁ l₂ l₃ : ℤ)
    (hfac : q17 l₀ l₁ l₂ l₃ = 9 * N)
    (h₀ : 3 ∣ l₀) (h₁ : 3 ∣ l₁) (h₂ : 3 ∣ l₂) (h₃ : 3 ∣ l₃) :
    ∃ x y z w : ℤ, q17 x y z w = N := by
  obtain ⟨x, rfl⟩ := h₀
  obtain ⟨y, rfl⟩ := h₁
  obtain ⟨z, rfl⟩ := h₂
  obtain ⟨w, rfl⟩ := h₃
  refine ⟨x, y, z, w, ?_⟩
  dsimp [q17] at hfac ⊢
  ring_nf at hfac ⊢
  linarith

private theorem cover113_17 : ∀ A B C : ZMod 3,
    A ^ 2 + B ^ 2 + 3 * C ^ 2 = 0 ∨
      ((-3*A = 0 ∧ -B-2*C = 0 ∧ B+2*C = 0 ∧ B-C = 0) ∨
       (-3*A = 0 ∧ -B-C = 0 ∧ B-2*C = 0 ∧ B+C = 0) ∨
       (-3*B = 0 ∧ -A-2*C = 0 ∧ A+2*C = 0 ∧ A-C = 0) ∨
       (-A-B-4*C = 0 ∧ -2*A+B = 0 ∧ A+B-C = 0 ∧ C = 0) ∨
       (-A+B-4*C = 0 ∧ -2*A-B = 0 ∧ A-B-C = 0 ∧ C = 0) ∨
       (-3*B = 0 ∧ -A-C = 0 ∧ A-2*C = 0 ∧ A+C = 0)) := by
  decide +kernel

private theorem cover112_17 : ∀ A B C : ZMod 3,
    A ^ 2 + B ^ 2 + 2 * C ^ 2 = 0 →
      ((-3*A = 0 ∧ -B-3*C = 0 ∧ B = 0 ∧ B = 0) ∨
       (-3*B = 0 ∧ -A-3*C = 0 ∧ A = 0 ∧ A = 0)) := by
  decide +kernel

private theorem dvd3_of_zmod (r : ℤ) (hr : (r : ZMod 3) = 0) : 3 ∣ r :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hr

private theorem from113_17 {N : ℤ} (hN3 : (N : ZMod 3) ≠ 0)
    (h : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = N) :
    ∃ x y z w : ℤ, q17 x y z w = N := by
  obtain ⟨a, b, c, habc⟩ := h
  have hmod : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 +
      3 * (c : ZMod 3) ^ 2 ≠ 0 := by
    intro hz
    apply hN3
    have hc := congrArg (fun t : ℤ => (t : ZMod 3)) habc
    push_cast at hc
    exact hc.symm.trans hz
  rcases cover113_17 (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) with
      hz | h | h | h | h | h | h
  · exact absurd hz hmod
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*a) (-b-2*c) (b+2*c) (b-c)
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*a) (-b-c) (b-2*c) (b+c)
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*b) (-a-2*c) (a+2*c) (a-c)
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-a-b-4*c) (-2*a+b) (a+b-c) c
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-a+b-4*c) (-2*a-b) (a-b-c) c
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*b) (-a-c) (a-2*c) (a+c)
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption

private theorem from112_17 {N : ℤ} (hN3 : (N : ZMod 3) = 0)
    (h : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 2 * c ^ 2 = N) :
    ∃ x y z w : ℤ, q17 x y z w = N := by
  obtain ⟨a, b, c, habc⟩ := h
  have hmod : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 +
      2 * (c : ZMod 3) ^ 2 = 0 := by
    have hc := congrArg (fun t : ℤ => (t : ZMod 3)) habc
    push_cast at hc
    exact hc.trans hN3
  rcases cover112_17 (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) hmod with h | h
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*a) (-b-3*c) b b
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*b) (-a-3*c) a a
    · dsimp [q17]; linear_combination 9 * habc
    all_goals apply dvd3_of_zmod; push_cast; assumption

/-- Away from the unique simultaneous ternary obstruction, `F1_7` is
represented by one of its denominator-three neighbours. -/
theorem represents_F1_7_not_four_not_special (n : ℕ) (hn : 0 < n)
    (h4 : Nat.mod n 4 ≠ 0) (hspecial : Nat.mod n 48 ≠ 30) :
    ∃ x y z w : ℤ, q17 x y z w = (n : ℤ) := by
  by_cases h3 : 3 ∣ n
  · have h16 : Nat.mod n 16 ≠ 14 := by
      intro h14
      have hn48 : Nat.mod n 48 = 30 := by (simp only [natRem] at *; omega)
      exact hspecial hn48
    have havoid : ∀ a b : ℕ, 2 * n ≠ 4 ^ a * (8 * b + 7) := by
      intro a b hab
      cases a with
      | zero =>
          rw [pow_zero, one_mul] at hab
          (simp only [natRem] at *; omega)
      | succ a' =>
          cases a' with
          | zero =>
              rw [pow_one] at hab
              have : Nat.mod n 16 = 14 := by (simp only [natRem] at *; omega)
              exact h16 this
          | succ a'' =>
              have : 4 ∣ n := by
                refine ⟨2 * 4 ^ a'' * (8 * b + 7), ?_⟩
                have hpow : 4 ^ (a'' + 1 + 1) = 16 * 4 ^ a'' := by ring
                have htarget : 2 * n =
                    2 * (4 * (2 * 4 ^ a'' * (8 * b + 7))) := by
                  rw [hab, hpow]
                  ring
                (simp only [natRem] at *; omega)
              exact h4 (by (simp only [natRem] at *; omega))
    obtain ⟨a, b, c, habc⟩ := Ternary.represents_112 n hn havoid
    apply from112_17 (N := (n : ℤ))
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 3).mpr (by exact_mod_cast h3)
    · exact ⟨a, b, c, habc⟩
  · have hn9 : Nat.mod n 9 ≠ 0 := by (simp only [natRem] at *; omega)
    have hn6 : Nat.mod n 9 ≠ 6 := by (simp only [natRem] at *; omega)
    obtain ⟨a, b, c, habc⟩ := Ankeny113.represents_113 n hn
      (Ankeny113.avoids113_of_mod n hn6 hn9)
    apply from113_17 (N := (n : ℤ))
    · intro hz
      have hd : (3 : ℤ) ∣ (n : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 3).mp hz
      exact h3 (by exact_mod_cast hd)
    · exact ⟨a, b, c, habc⟩

/-- Once the last progression is supplied, four-adic induction closes the
whole child.  This isolates the remaining arithmetic obligation exactly. -/
theorem represents_F1_7_of_special
    (hs : ∀ n : ℕ, 0 < n → Nat.mod n 48 = 30 →
      ∃ x y z w : ℤ, q17 x y z w = (n : ℤ)) :
    ∀ n : ℕ, 0 < n → ∃ x y z w : ℤ, q17 x y z w = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4
        obtain ⟨x, y, z, w, h⟩ := ih m (by (simp only [natRem] at *; omega)) (by (simp only [natRem] at *; omega))
        refine ⟨2*x, 2*y, 2*z, 2*w, ?_⟩
        push_cast at h ⊢
        dsimp [q17] at h ⊢
        linear_combination 4 * h
      · by_cases hsp : Nat.mod n 48 = 30
        · exact hs n hn hsp
        · exact represents_F1_7_not_four_not_special n hn (by (simp only [natRem] at *; omega)) hsp

/-! The last progression is transferred from the already universal diagonal
child `⟨1,1,2,10⟩`.  Two denominator-three changes of variables cover all
of its value-zero residue classes when the last coordinate is divisible by
three.  On `n ≡ 30 (mod 48)` we take that coordinate to be `3`; after
subtracting `90`, the remaining target is four times a positive odd number.
-/

private theorem from_D112c10_17 {N : ℤ}
    (hN3 : (N : ZMod 3) = 0)
    (h : ∃ a b c w : ℤ,
      a ^ 2 + b ^ 2 + 2 * c ^ 2 + 10 * w ^ 2 = N ∧ 3 ∣ w) :
    ∃ x y z w : ℤ, q17 x y z w = N := by
  obtain ⟨a, b, c, w, habcw, hw⟩ := h
  obtain ⟨d, rfl⟩ := hw
  have hthree : (3 : ZMod 3) = 0 := by decide
  have hmod : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 +
      2 * (c : ZMod 3) ^ 2 = 0 := by
    have hc := congrArg (fun t : ℤ => (t : ZMod 3)) habcw
    push_cast at hc
    simpa [hthree] using hc.trans hN3
  rcases cover112_17 (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) hmod with h | h
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*a) (-b-3*c-3*d) (b+4*(3*d)) (b-2*(3*d))
    · dsimp [q17]; linear_combination 9 * habcw
    all_goals apply dvd3_of_zmod <;> push_cast <;> simp [hthree] <;> assumption
  · rcases h with ⟨h₀, h₁, h₂, h₃⟩
    apply descend3_17 N (-3*b) (-a-3*c-3*d) (a+4*(3*d)) (a-2*(3*d))
    · dsimp [q17]; linear_combination 9 * habcw
    all_goals apply dvd3_of_zmod <;> push_cast <;> simp [hthree] <;> assumption

theorem represents_F1_7_special (n : ℕ) (hn : 0 < n)
    (hsp : Nat.mod n 48 = 30) :
    ∃ x y z w : ℤ, q17 x y z w = (n : ℤ) := by
  by_cases h30 : n = 30
  · subst h30
    exact ⟨1, 3, -1, 1, by norm_num [q17]⟩
  by_cases h78 : n = 78
  · subst h78
    exact ⟨7, 3, -1, 1, by norm_num [q17]⟩
  have hn90 : 90 < n := by (simp only [natRem] at *; omega)
  let u := (n - 90) / 4
  have hu : 0 < u := by dsimp [u]; (simp only [natRem] at *; omega)
  have huodd : Nat.mod u 2 = 1 := by dsimp [u]; (simp only [natRem] at *; omega)
  obtain ⟨a, b, c, habc⟩ := Ternary.repr112_odd u huodd
  apply from_D112c10_17 (N := (n : ℤ))
  · have hd : (3 : ℤ) ∣ (n : ℤ) := by
      refine ⟨(n / 3 : ℕ), ?_⟩
      exact_mod_cast (show n = 3 * (n / 3) by (simp only [natRem] at *; omega))
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 3).mpr hd
  · refine ⟨2*a, 2*b, 2*c, 3, ?_, by norm_num⟩
    have hsub : n - 90 = 4 * u := by dsimp [u]; (simp only [natRem] at *; omega)
    have hcast : ((n - 90 : ℕ) : ℤ) = (n : ℤ) - 90 := by (simp only [natRem] at *; omega)
    push_cast at habc
    rw [hsub] at hcast
    push_cast at hcast
    nlinarith only [habc, hcast]

theorem represents_F1_7 : ∀ n : ℕ, 0 < n →
    ∃ x y z w : ℤ, q17 x y z w = (n : ℤ) :=
  represents_F1_7_of_special represents_F1_7_special

theorem universal_F1_7 : IsUniversal (childMatrix 1 0 7) :=
  isUniversal_of_poly (by simpa [q17] using represents_F1_7)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

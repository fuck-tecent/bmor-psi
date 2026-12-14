import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenMinkowski4
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Matrix.Permutation

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

/-! Arithmetic for the determinant-49 child.  Its polynomial is the norm
form of the integral quaternion order used below.  The first lemma records
the previously missing `3p` descent.  The congruence statement is deliberately
made modulo `6`: unlike a modulo-9 test on chosen representatives, its two
hypotheses are invariant and follow exactly from being odd and divisible by 3. -/

def q07 {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 7 * w ^ 2

open MvPolynomial in
private theorem exists_isotropic_pair (p : ℕ) (hp : p.Prime) :
    ∃ A B : ZMod p, A ^ 2 + 2 * B ^ 2 + 7 = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let f : MvPolynomial (Fin 3) (ZMod p) :=
    X 0 ^ 2 + C 2 * X 1 ^ 2 + C 7 * X 2 ^ 2
  have h0 : (X (R := ZMod p) (0 : Fin 3) ^ 2).totalDegree ≤ 2 := by simp
  have h1 : (C (2 : ZMod p) * X (1 : Fin 3) ^ 2).totalDegree ≤ 2 := by
    calc
      _ ≤ (C (2 : ZMod p)).totalDegree + (X (1 : Fin 3) ^ 2).totalDegree :=
        totalDegree_mul _ _
      _ = 2 := by simp
  have h2 : (C (7 : ZMod p) * X (2 : Fin 3) ^ 2).totalDegree ≤ 2 := by
    calc
      _ ≤ (C (7 : ZMod p)).totalDegree + (X (2 : Fin 3) ^ 2).totalDegree :=
        totalDegree_mul _ _
      _ = 2 := by simp
  have hdeg : f.totalDegree < 3 := by
    apply lt_of_le_of_lt _ (by norm_num : 2 < 3)
    dsimp [f]
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le h0 h1)) h2)
  have hdiv : p ∣ Fintype.card {r : Fin 3 → ZMod p // eval r f = 0} :=
    char_dvd_card_solutions p hdeg
  let zsol : {r : Fin 3 → ZMod p // eval r f = 0} := ⟨0, by simp [f]⟩
  have hpos : 0 < Fintype.card {r : Fin 3 → ZMod p // eval r f = 0} :=
    Fintype.card_pos_iff.mpr ⟨zsol⟩
  have hp_le : p ≤ Fintype.card {r : Fin 3 → ZMod p // eval r f = 0} :=
    Nat.le_of_dvd hpos hdiv
  have hone : 1 < Fintype.card {r : Fin 3 → ZMod p // eval r f = 0} :=
    hp.one_lt.trans_le hp_le
  obtain ⟨r, s, hrs⟩ := Fintype.one_lt_card_iff.mp hone
  obtain ⟨u, hu⟩ : ∃ u : {r : Fin 3 → ZMod p // eval r f = 0}, u ≠ zsol := by
    by_cases hr : r = zsol
    · exact ⟨s, by aesop⟩
    · exact ⟨r, hr⟩
  have hu0 : u.1 ≠ 0 := by
    intro he
    apply hu
    apply Subtype.ext
    exact he
  have hq : u.1 0 ^ 2 + 2 * u.1 1 ^ 2 + 7 * u.1 2 ^ 2 = 0 := by
    have := u.2
    simpa [f] using this
  by_cases hw : u.1 2 = 0
  · have hb : u.1 1 ≠ 0 := by
      intro hb
      have ha : u.1 0 = 0 := by
        rw [hw, hb] at hq
        have hqa : u.1 0 ^ 2 = 0 := by simpa using hq
        exact sq_eq_zero_iff.mp hqa
      apply hu0
      funext i
      fin_cases i <;> assumption
    let S := u.1 0 / u.1 1
    have hS : S ^ 2 + 2 = 0 := by
      rw [hw] at hq
      simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hq
      have heq : u.1 0 ^ 2 / u.1 1 ^ 2 = -2 := by
        rw [div_eq_iff (pow_ne_zero 2 hb)]
        linear_combination hq
      dsimp [S]
      rw [div_pow]
      linear_combination heq
    refine ⟨-3, 2 * S, ?_⟩
    linear_combination 8 * hS
  · refine ⟨u.1 0 / u.1 2, u.1 1 / u.1 2, ?_⟩
    field_simp [hw]
    linear_combination hq

private theorem exists_isotropic_pair_int (p : ℕ) (hp : p.Prime) :
    ∃ A B : ℤ, (p : ℤ) ∣ A ^ 2 + 2 * B ^ 2 + 7 := by
  obtain ⟨a, b, hab⟩ := exists_isotropic_pair p hp
  refine ⟨a.cast, b.cast, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  simpa only [ZMod.intCast_zmod_cast] using hab

private theorem factor2_cover : ∀ X Y Z W : ZMod 4,
    q07 X Y Z W = 2 → 2 * Z = 0 ∧ 2 * (X + W) = 0 := by
  decide +kernel

private theorem q07_descend_two (x y z w : ℤ)
    (hmod : ∃ t : ℤ, q07 x y z w = 4 * t + 2) :
    ∃ a b c d : ℤ, 2 * q07 a b c d = q07 x y z w := by
  obtain ⟨t, ht⟩ := hmod
  have hqz : q07 (x : ZMod 4) (y : ZMod 4) (z : ZMod 4) (w : ZMod 4) = 2 := by
    calc
      q07 (x : ZMod 4) (y : ZMod 4) (z : ZMod 4) (w : ZMod 4) =
          ((q07 x y z w : ℤ) : ZMod 4) := by simp [q07]
      _ = 2 := by
        rw [ht]
        push_cast
        simp only [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
  obtain ⟨hz, hxw⟩ := factor2_cover _ _ _ _ hqz
  have hz4 : 4 ∣ 2 * z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * z) 4).mp (by push_cast; exact hz)
  have hxw4 : 4 ∣ 2 * (x + w) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (x + w)) 4).mp
      (by push_cast; exact hxw)
  obtain ⟨C, hC⟩ : ∃ C : ℤ, z = 2 * C := by
    rcases hz4 with ⟨C, hC⟩
    exact ⟨C, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : ℤ, x + w = 2 * D := by
    rcases hxw4 with ⟨D, hD⟩
    exact ⟨D, by omega⟩
  refine ⟨-y - C, -D, w, -C, ?_⟩
  have hx : x = 2 * D - w := by omega
  rw [hx, hC]
  dsimp [q07]
  ring

private theorem factor4_cover : ∀ X Y Z W : ZMod 8,
    q07 X Y Z W = 4 →
      ((2*(-2*X) = 0 ∧ 2*(-2*Y-2*Z) = 0 ∧ 2*(2*Z) = 0 ∧ 2*(-2*W) = 0) ∨
       (2*(-Y-4*Z) = 0 ∧ 2*(-X-3*W) = 0 ∧ 2*(X-W) = 0 ∧ 2*(-Y) = 0) ∨
       (2*(-Y+3*Z) = 0 ∧ 2*(-X-3*W) = 0 ∧ 2*(X-W) = 0 ∧
          2*(-Y-Z) = 0) ∨
       (2*(-2*X) = 0 ∧ 2*(-2*Y-2*Z) = 0 ∧ 2*(Y-Z) = 0 ∧ 2*(-2*W) = 0) ∨
       (2*(-2*X) = 0 ∧ 2*(-2*Y) = 0 ∧ 2*(Y+2*Z) = 0 ∧ 2*(-2*W) = 0) ∨
       (2*(-Y-4*Z) = 0 ∧ 2*(-X+3*W) = 0 ∧ 2*(X+W) = 0 ∧ 2*(-Y) = 0) ∨
       (2*(-Y+3*Z) = 0 ∧ 2*(-X+3*W) = 0 ∧ 2*(X+W) = 0 ∧
          2*(-Y-Z) = 0)) := by
  decide +kernel

private theorem descend4 (x y z w l₁ l₂ l₃ l₄ : ℤ)
    (hfac : q07 l₁ l₂ l₃ l₄ = 4 * q07 x y z w)
    (h₁ : 4 ∣ l₁) (h₂ : 4 ∣ l₂) (h₃ : 4 ∣ l₃) (h₄ : 4 ∣ l₄) :
    ∃ a b c d : ℤ, 4 * q07 a b c d = q07 x y z w := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  obtain ⟨d, hd⟩ := h₄
  refine ⟨a, b, c, d, ?_⟩
  rw [ha, hb, hc, hd] at hfac
  dsimp [q07] at hfac ⊢
  ring_nf at hfac ⊢
  linarith

private theorem q07_descend_four (x y z w : ℤ)
    (hmod : ∃ t : ℤ, q07 x y z w = 8 * t + 4) :
    ∃ a b c d : ℤ, 4 * q07 a b c d = q07 x y z w := by
  obtain ⟨t, ht⟩ := hmod
  have hqz : q07 (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) (w : ZMod 8) = 4 := by
    calc
      q07 (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) (w : ZMod 8) =
          ((q07 x y z w : ℤ) : ZMod 8) := by simp [q07]
      _ = 4 := by
        rw [ht]
        push_cast
        simp only [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add]
  have hdvd (r : ℤ) (hr : 2 * (r : ZMod 8) = 0) : 4 ∣ r := by
    have h8 : 8 ∣ 2 * r :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * r) 8).mp (by push_cast; exact hr)
    rcases h8 with ⟨s, hs⟩
    exact ⟨s, by omega⟩
  rcases factor4_cover (x : ZMod 8) (y : ZMod 8) (z : ZMod 8) (w : ZMod 8) hqz with
      h | h | h | h | h | h | h
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-2*x) (-2*y-2*z) (2*z) (-2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-y-4*z) (-x-3*w) (x-w) (-y)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-y+3*z) (-x-3*w) (x-w) (-y-z)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-2*x) (-2*y-2*z) (y-z) (-2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-2*x) (-2*y) (y+2*z) (-2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-y-4*z) (-x+3*w) (x+w) (-y)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend4 x y z w (-y+3*z) (-x+3*w) (x+w) (-y-z)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄

private theorem factor12_cover : ∀ X Y Z W : ZMod 6,
    q07 X Y Z W = 3 →
      ((-2*X-4*Y-2*Z = 0 ∧ -2*X+2*Y-2*W = 0 ∧
          2*Z+4*W = 0 ∧ -2*Z+2*W = 0) ∨
       (-2*X+4*Y+2*Z = 0 ∧ -2*X-2*Y-2*Z+2*W = 0 ∧
          2*Z-4*W = 0 ∧ -2*Z-2*W = 0) ∨
       (-2*X-4*Y-2*Z = 0 ∧ -2*X+2*Y+2*W = 0 ∧
          2*Z-4*W = 0 ∧ -2*Z-2*W = 0) ∨
       (-2*X+4*Y+2*Z = 0 ∧ -2*X-2*Y-2*Z-2*W = 0 ∧
          2*Z+4*W = 0 ∧ -2*Z+2*W = 0) ∨
       (-2*X-3*Y-5*Z = 0 ∧ -2*X+Y+3*Z-2*W = 0 ∧
          Y-Z+4*W = 0 ∧ -Y+Z+2*W = 0) ∨
       (-2*X-3*Y+2*Z = 0 ∧ -2*X+Y-2*Z+2*W = 0 ∧
          Y+2*Z-4*W = 0 ∧ -Y-2*Z-2*W = 0) ∨
       (-X-Y-4*Z+7*W = 0 ∧ -X-3*Y-2*Z-3*W = 0 ∧
          X+Y-2*Z-W = 0 ∧ -X+Y-W = 0) ∨
       (-X-Y+3*Z-7*W = 0 ∧ -X-3*Y-Z+3*W = 0 ∧
          X+Y+3*Z+W = 0 ∧ -X+Y+Z+W = 0)) := by
  decide +kernel

private theorem descend12 (x y z w l₁ l₂ l₃ l₄ : ℤ)
    (hfac : q07 l₁ l₂ l₃ l₄ = 12 * q07 x y z w)
    (h₁ : 6 ∣ l₁) (h₂ : 6 ∣ l₂) (h₃ : 6 ∣ l₃) (h₄ : 6 ∣ l₄) :
    ∃ a b c d : ℤ, 3 * q07 a b c d = q07 x y z w := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  obtain ⟨d, hd⟩ := h₄
  refine ⟨a, b, c, d, ?_⟩
  rw [ha, hb, hc, hd] at hfac
  dsimp [q07] at hfac ⊢
  ring_nf at hfac ⊢
  linarith

private theorem q07_descend_three (x y z w : ℤ)
    (hmod : ∃ t : ℤ, q07 x y z w = 6 * t + 3) :
    ∃ a b c d : ℤ, 3 * q07 a b c d = q07 x y z w := by
  obtain ⟨t, ht⟩ := hmod
  have hqz : q07 (x : ZMod 6) (y : ZMod 6) (z : ZMod 6) (w : ZMod 6) = 3 := by
    calc
      q07 (x : ZMod 6) (y : ZMod 6) (z : ZMod 6) (w : ZMod 6) =
          ((q07 x y z w : ℤ) : ZMod 6) := by simp [q07]
      _ = 3 := by
        rw [ht]
        push_cast
        simp only [show (6 : ZMod 6) = 0 by decide, zero_mul, zero_add]
  have hdvd (r : ℤ) (hr : (r : ZMod 6) = 0) : 6 ∣ r :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd r 6).mp hr
  rcases factor12_cover (x : ZMod 6) (y : ZMod 6) (z : ZMod 6) (w : ZMod 6) hqz with
      h | h | h | h | h | h | h | h
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-2*x-4*y-2*z) (-2*x+2*y-2*w)
      (2*z+4*w) (-2*z+2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-2*x+4*y+2*z) (-2*x-2*y-2*z+2*w)
      (2*z-4*w) (-2*z-2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-2*x-4*y-2*z) (-2*x+2*y+2*w)
      (2*z-4*w) (-2*z-2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-2*x+4*y+2*z) (-2*x-2*y-2*z-2*w)
      (2*z+4*w) (-2*z+2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-2*x-3*y-5*z) (-2*x+y+3*z-2*w)
      (y-z+4*w) (-y+z+2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-2*x-3*y+2*z) (-2*x+y-2*z+2*w)
      (y+2*z-4*w) (-y-2*z-2*w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-x-y-4*z+7*w) (-x-3*y-2*z-3*w)
      (x+y-2*z-w) (-x+y-w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄
  · rcases h with ⟨h₁, h₂, h₃, h₄⟩
    apply descend12 x y z w (-x-y+3*z-7*w) (-x-3*y-z+3*w)
      (x+y+3*z+w) (-x+y+z+w)
    · dsimp [q07]; ring
    · apply hdvd; push_cast; exact h₁
    · apply hdvd; push_cast; exact h₂
    · apply hdvd; push_cast; exact h₃
    · apply hdvd; push_cast; exact h₄

/-! The index-`p²` lattice.  The lower-triangular factor is a shear, the
diagonal factor contributes `p²`, and the permutation places the two
isotropic-plane coordinates last.  Keeping this factorisation avoids a
large symbolic four-by-four determinant expansion. -/

private def perm07 : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def matU07 (A B h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     A, 2*h*B, 1, 0;
     B, -h*(A+1), 0, 1]

private def matD07 (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, p, p]

private def matT07 (p A B h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  perm07.permMatrix ℝ * matU07 A B h * matD07 p

private lemma matT07_abs_det (p A B h : ℝ) :
    |(matT07 p A B h).det| = p ^ 2 := by
  have hU : (matU07 A B h).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp [matU07] at hij ⊢
  rw [matT07, Matrix.det_mul, Matrix.det_mul, Matrix.det_permutation,
    Matrix.det_of_lowerTriangular _ hU]
  simp [matU07, matD07, Matrix.det_diagonal, Fin.prod_univ_four, abs_mul]
  rw [abs_unit_intCast, one_mul]
  ring

private noncomputable def matC07 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, Real.sqrt 2, Real.sqrt 2 / 2, 0;
     0, 0, Real.sqrt (7 / 2), 0;
     0, 0, 0, Real.sqrt 7]

private lemma matC07_det : matC07.det = 7 := by
  rw [Matrix.det_of_upperTriangular]
  · rw [Fin.prod_univ_four]
    simp [matC07]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hprod : Real.sqrt 2 * (Real.sqrt 7 / Real.sqrt 2) = Real.sqrt 7 := by
      field_simp
    rw [hprod, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [matC07] at hij ⊢

private noncomputable def matQ07 (p A B h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  matC07 * matT07 p A B h

private lemma matQ07_abs_det (p A B h : ℝ) :
    |(matQ07 p A B h).det| = 7 * p ^ 2 := by
  rw [matQ07, Matrix.det_mul, matC07_det, abs_mul, abs_of_nonneg (by norm_num),
    matT07_abs_det]

private lemma matT07_entries (p A B h : ℝ) (n : Fin 4 → ℝ) :
    (matT07 p A B h).mulVec n 0 = A*n 0 + 2*h*B*n 1 + p*n 2 ∧
    (matT07 p A B h).mulVec n 1 = B*n 0 - h*(A+1)*n 1 + p*n 3 ∧
    (matT07 p A B h).mulVec n 2 = n 1 ∧
    (matT07 p A B h).mulVec n 3 = n 0 := by
  rw [matT07, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [perm07, matU07, matD07,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma matC07_entries (r : Fin 4 → ℝ) :
    matC07.mulVec r 0 = r 0 ∧
    matC07.mulVec r 1 = Real.sqrt 2 * r 1 + Real.sqrt 2 / 2 * r 2 ∧
    matC07.mulVec r 2 = Real.sqrt (7 / 2) * r 2 ∧
    matC07.mulVec r 3 = Real.sqrt 7 * r 3 := by
  simp [matC07, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma matQ07_normsq (p A B h : ℝ) (n : Fin 4 → ℝ) :
    let X := A*n 0 + 2*h*B*n 1 + p*n 2
    let Y := B*n 0 - h*(A+1)*n 1 + p*n 3
    let Z := n 1
    let W := n 0
    (matQ07 p A B h).mulVec n 0 ^ 2 +
      (matQ07 p A B h).mulVec n 1 ^ 2 +
      (matQ07 p A B h).mulVec n 2 ^ 2 +
      (matQ07 p A B h).mulVec n 3 ^ 2 = q07 X Y Z W := by
  dsimp only
  rw [matQ07, ← Matrix.mulVec_mulVec]
  obtain ⟨t0, t1, t2, t3⟩ := matT07_entries p A B h n
  let r := (matT07 p A B h).mulVec n
  obtain ⟨c0, c1, c2, c3⟩ := matC07_entries r
  dsimp [r] at c0 c1 c2 c3
  rw [c0, c1, c2, c3, t0, t1, t2, t3]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs72 : Real.sqrt (7 / 2) ^ 2 = 7 / 2 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  dsimp [q07]
  ring_nf
  rw [hs2, hs72, hs7]
  ring

private lemma lattice07_value_dvd (p : ℕ) (hp : p.Prime) (A B h u v s t : ℤ)
    (hAB : (p : ℤ) ∣ A ^ 2 + 2 * B ^ 2 + 7)
    (hh : 2 * h = (p : ℤ) + 1) :
    (p : ℤ) ∣ q07 (A*u + 2*h*B*v + p*s)
      (B*u - h*(A+1)*v + p*t) v u := by
  letI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have hge := hp.two_le
    omega
  have hhz : (2 : ZMod p) * (h : ZMod p) = 1 := by
    have hz := congrArg (fun a : ℤ => (a : ZMod p)) hh
    push_cast at hz
    simpa using hz
  have hh' : (h : ZMod p) = 1 / 2 := by
    field_simp
    simpa [mul_comm] using hhz
  have hABz : (A : ZMod p) ^ 2 + 2 * (B : ZMod p) ^ 2 + 7 = 0 := by
    have hz : ((A ^ 2 + 2 * B ^ 2 + 7 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hAB
    push_cast at hz
    exact hz
  simp only [q07]
  push_cast
  simp only [show (p : ZMod p) = 0 by exact ZMod.natCast_self p,
    zero_mul, add_zero]
  rw [hh']
  field_simp
  linear_combination (2 * (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2) * hABz

private lemma volume_const_07 (p : ℝ) (hp : 0 < p) :
    16 * (7 * p ^ 2) < Real.sqrt (5 * p) ^ 4 *
      (Real.sqrt Real.pi ^ 4 / Real.Gamma ((4 : ℝ) / 2 + 1)) := by
  have hsp : Real.sqrt (5 * p) ^ 2 = 5 * p := Real.sq_sqrt (by positivity)
  have hsπ : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hp4 : Real.sqrt (5 * p) ^ 4 = (5 * p) ^ 2 := by
    calc
      _ = (Real.sqrt (5 * p) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsp]
  have hπ4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc
      _ = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = _ := by rw [hsπ]
  have hgam : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  rw [hp4, hπ4, hgam]
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have hcoef : (112 : ℝ) < 25 * Real.pi ^ 2 / 2 := by
    nlinarith [Real.pi_gt_three]
  calc
    16 * (7 * p ^ 2) = 112 * p ^ 2 := by ring
    _ < (25 * Real.pi ^ 2 / 2) * p ^ 2 := mul_lt_mul_of_pos_right hcoef hp2
    _ = (5 * p) ^ 2 * (Real.pi ^ 2 / 2) := by ring

set_option maxHeartbeats 1000000 in
private theorem exists_short07 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ X Y Z W : ℤ,
      ¬(X = 0 ∧ Y = 0 ∧ Z = 0 ∧ W = 0) ∧
      (p : ℤ) ∣ q07 X Y Z W ∧ 0 < q07 X Y Z W ∧
      q07 X Y Z W < 5 * (p : ℤ) := by
  obtain ⟨A, B, hAB⟩ := exists_isotropic_pair_int p hp
  let h : ℤ := ((p + 1) / 2 : ℕ)
  have hhN : 2 * ((p + 1) / 2) = p + 1 := by
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
    omega
  have hh : 2 * h = (p : ℤ) + 1 := by
    dsimp [h]
    exact_mod_cast hhN
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let M := matQ07 (p : ℝ) (A : ℝ) (B : ℝ) (h : ℝ)
  have habs : |M.det| = 7 * (p : ℝ) ^ 2 := by
    dsimp [M]
    exact matQ07_abs_det _ _ _ _
  have hdetabs : |LinearMap.det (Matrix.toLin' M)| = 7 * (p : ℝ) ^ 2 := by
    rw [LinearMap.det_toLin']
    exact habs
  have hdetne : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hdetabs
    have : (0 : ℝ) < 7 * (p : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point4_of_det (M := M)
    (lam := 5 * (p : ℝ)) (by positivity) hdetne (by
      rw [hdetabs]
      exact volume_const_07 (p : ℝ) hpR)
  let u : ℤ := n 0
  let v : ℤ := n 1
  let s : ℤ := n 2
  let t : ℤ := n 3
  let X : ℤ := A*u + 2*h*B*v + p*s
  let Y : ℤ := B*u - h*(A+1)*v + p*t
  let Z : ℤ := v
  let W : ℤ := u
  have hnonzero : ¬(X = 0 ∧ Y = 0 ∧ Z = 0 ∧ W = 0) := by
    rintro ⟨hX, hY, hZ, hW⟩
    apply hn0
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hu : u = 0 := hW
    have hv : v = 0 := hZ
    have hs : s = 0 := by
      dsimp [X] at hX
      rw [hu, hv] at hX
      have hps : (p : ℤ) * s = 0 := by simpa using hX
      exact (mul_eq_zero.mp hps).resolve_left hpZ.ne'
    have ht : t = 0 := by
      dsimp [Y] at hY
      rw [hu, hv] at hY
      have hpt : (p : ℤ) * t = 0 := by simpa using hY
      exact (mul_eq_zero.mp hpt).resolve_left hpZ.ne'
    exact ⟨by simpa [u] using hu, by simpa [v] using hv,
      by simpa [s] using hs, by simpa [t] using ht⟩
  have hdvd : (p : ℤ) ∣ q07 X Y Z W := by
    dsimp [X, Y, Z, W]
    exact lattice07_value_dvd p hp A B h u v s t hAB hh
  have hltR : ((q07 X Y Z W : ℤ) : ℝ) < 5 * (p : ℝ) := by
    have hnorm := matQ07_normsq (p : ℝ) (A : ℝ) (B : ℝ) (h : ℝ)
      (fun i => (n i : ℝ))
    have hnlt' := hnlt
    dsimp [M] at hnlt'
    rw [hnorm] at hnlt'
    simpa [X, Y, Z, W, u, v, s, t, q07] using hnlt'
  have hlt : q07 X Y Z W < 5 * (p : ℤ) := by exact_mod_cast hltR
  have hpos : 0 < q07 X Y Z W := by
    have hid : q07 X Y Z W =
        X ^ 2 + Y ^ 2 + (Y + Z) ^ 2 + 3 * Z ^ 2 + 7 * W ^ 2 := by
      dsimp [q07]
      ring
    rw [hid]
    by_contra hnpos
    have hx : X ^ 2 = 0 := by
      linarith only [hnpos, sq_nonneg X, sq_nonneg Y, sq_nonneg (Y + Z),
        sq_nonneg Z, sq_nonneg W]
    have hy : Y ^ 2 = 0 := by
      linarith only [hnpos, sq_nonneg X, sq_nonneg Y, sq_nonneg (Y + Z),
        sq_nonneg Z, sq_nonneg W]
    have hz : Z ^ 2 = 0 := by
      linarith only [hnpos, sq_nonneg X, sq_nonneg Y, sq_nonneg (Y + Z),
        sq_nonneg Z, sq_nonneg W]
    have hw : W ^ 2 = 0 := by
      linarith only [hnpos, sq_nonneg X, sq_nonneg Y, sq_nonneg (Y + Z),
        sq_nonneg Z, sq_nonneg W]
    exact hnonzero ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy,
      sq_eq_zero_iff.mp hz, sq_eq_zero_iff.mp hw⟩
  exact ⟨X, Y, Z, W, hnonzero, hdvd, hpos, hlt⟩

theorem represents_prime07 (p : ℕ) (hp : p.Prime) :
    ∃ x y z w : ℤ, q07 x y z w = (p : ℤ) := by
  by_cases hp2 : p = 2
  · exact ⟨0, 1, 0, 0, by simp [hp2, q07]⟩
  by_cases hp3 : p = 3
  · exact ⟨1, 1, 0, 0, by simp [hp3, q07]⟩
  by_cases hp7 : p = 7
  · exact ⟨0, 0, 0, 1, by simp [hp7, q07]⟩
  obtain ⟨X, Y, Z, W, hnonzero, hdvd, hpos, hlt⟩ := exists_short07 p hp hp2
  obtain ⟨k, hk⟩ := hdvd
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hkpos : 0 < k := by
    rw [hk] at hpos
    rcases (mul_pos_iff.mp hpos) with h | h
    · exact h.2
    · omega
  have hklt : k < 5 := by
    have hpk : (p : ℤ) * k < (p : ℤ) * 5 := by
      simpa [mul_comm, hk] using hlt
    exact (mul_lt_mul_iff_of_pos_left hpZ).mp hpk
  have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
  have hrZ : (p : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hr
  rcases hkcases with rfl | rfl | rfl | rfl
  · exact ⟨X, Y, Z, W, by simpa using hk⟩
  · obtain ⟨a, b, c, d, habcd⟩ := q07_descend_two X Y Z W ⟨r, by
      rw [hk, hrZ]
      ring⟩
    exact ⟨a, b, c, d, by
      rw [hk] at habcd
      linarith⟩
  · obtain ⟨a, b, c, d, habcd⟩ := q07_descend_three X Y Z W ⟨r, by
      rw [hk, hrZ]
      ring⟩
    exact ⟨a, b, c, d, by
      rw [hk] at habcd
      linarith⟩
  · obtain ⟨a, b, c, d, habcd⟩ := q07_descend_four X Y Z W ⟨r, by
      rw [hk, hrZ]
      ring⟩
    exact ⟨a, b, c, d, by
      rw [hk] at habcd
      linarith⟩

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

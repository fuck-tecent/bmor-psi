import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace AntZsqrt3EightAux

private lemma dvd_pos_iff (z : Zsqrtd 3) :
    (⟨4, 1⟩ : Zsqrtd 3) ∣ z ↔ (13 : ℤ) ∣ (z.re - 4 * z.im) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨-w.im, ?_⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im + 4 * k, -k⟩, ?_⟩
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith

private lemma dvd_neg_iff (z : Zsqrtd 3) :
    (⟨4, -1⟩ : Zsqrtd 3) ∣ z ↔ (13 : ℤ) ∣ (z.re + 4 * z.im) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.im, ?_⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨-z.im + 4 * k, k⟩, ?_⟩
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> linarith

private lemma prime_pos : Prime (⟨4, 1⟩ : Zsqrtd 3) := by
  have h13 : Nat.Prime 13 := by decide
  refine ⟨by intro h; injection h; omega, ?_, ?_⟩
  · intro hu
    have hd : (13 : ℤ) ∣ ((1 : Zsqrtd 3).re - 4 * (1 : Zsqrtd 3).im) :=
      (dvd_pos_iff 1).mp hu.dvd
    have h1 : ((1 : Zsqrtd 3).re - 4 * (1 : Zsqrtd 3).im : ℤ) = 1 := by decide
    rw [h1] at hd
    omega
  · intro a b hab
    have hd : (13 : ℤ) ∣ ((a * b).re - 4 * (a * b).im) := (dvd_pos_iff (a * b)).mp hab
    have hmul : (13 : ℤ) ∣ (a.re - 4 * a.im) * (b.re - 4 * b.im) := by
      rcases hd with ⟨k, hk⟩
      refine ⟨k + a.im * b.im, ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hk
      linarith
    have hnat : (13 : ℕ) ∣ ((a.re - 4 * a.im) * (b.re - 4 * b.im)).natAbs :=
      Int.natCast_dvd.mp hmul
    rw [Int.natAbs_mul, h13.dvd_mul] at hnat
    rcases hnat with ha | hb
    · exact Or.inl ((dvd_pos_iff a).mpr (Int.natCast_dvd.mpr ha))
    · exact Or.inr ((dvd_pos_iff b).mpr (Int.natCast_dvd.mpr hb))

private lemma prime_neg : Prime (⟨4, -1⟩ : Zsqrtd 3) := by
  have h13 : Nat.Prime 13 := by decide
  refine ⟨by intro h; injection h; omega, ?_, ?_⟩
  · intro hu
    have hd : (13 : ℤ) ∣ ((1 : Zsqrtd 3).re + 4 * (1 : Zsqrtd 3).im) :=
      (dvd_neg_iff 1).mp hu.dvd
    have h1 : ((1 : Zsqrtd 3).re + 4 * (1 : Zsqrtd 3).im : ℤ) = 1 := by decide
    rw [h1] at hd
    omega
  · intro a b hab
    have hd : (13 : ℤ) ∣ ((a * b).re + 4 * (a * b).im) := (dvd_neg_iff (a * b)).mp hab
    have hmul : (13 : ℤ) ∣ (a.re + 4 * a.im) * (b.re + 4 * b.im) := by
      rcases hd with ⟨k, hk⟩
      refine ⟨k + a.im * b.im, ?_⟩
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hk
      linarith
    have hnat : (13 : ℕ) ∣ ((a.re + 4 * a.im) * (b.re + 4 * b.im)).natAbs :=
      Int.natCast_dvd.mp hmul
    rw [Int.natAbs_mul, h13.dvd_mul] at hnat
    rcases hnat with ha | hb
    · exact Or.inl ((dvd_neg_iff a).mpr (Int.natCast_dvd.mpr ha))
    · exact Or.inr ((dvd_neg_iff b).mpr (Int.natCast_dvd.mpr hb))

end AntZsqrt3EightAux

theorem Conjectures.Goldbach.AntZsqrt3TotallyPositiveEightWitness : (by
  classical
  exact ∃ p q : Zsqrtd 3,
    Prime p ∧ Prime q ∧
    0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧
    p + q = ⟨8, 0⟩) := by
  refine ⟨⟨4, 1⟩, ⟨4, -1⟩, AntZsqrt3EightAux.prime_pos, AntZsqrt3EightAux.prime_neg, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · change 0 < (4 * 4 - 3 * (1 * 1) : ℤ); omega
  · decide
  · change 0 < (4 * 4 - 3 * ((-1) * (-1)) : ℤ); omega
  · ext <;> decide

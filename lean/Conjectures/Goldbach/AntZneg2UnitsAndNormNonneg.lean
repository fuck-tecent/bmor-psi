import Mathlib

namespace Conjectures.Goldbach.AntZneg2UnitsAndNormNonnegAux

theorem sq_ge (b : ℤ) (hb : b ≠ 0) : 1 ≤ b * b := by
  rcases lt_or_gt_of_ne hb with h' | h'
  · have h1 : b ≤ -1 := by omega
    nlinarith
  · have h1 : 1 ≤ b := by omega
    nlinarith

theorem units_aux (k : ℤ) (hk : 2 ≤ k) (a b : ℤ) (h : a * a + k * (b * b) = 1) :
    b = 0 ∧ (a = 1 ∨ a = -1) := by
  have hb : b = 0 := by
    by_contra hb
    have h1 := sq_ge b hb
    nlinarith [mul_self_nonneg a, mul_le_mul hk h1 (by norm_num) (by linarith)]
  refine ⟨hb, ?_⟩
  rw [hb] at h
  have ha : a * a = 1 := by linarith
  have h2 : (a - 1) * (a + 1) = 0 := by
    have e : (a - 1) * (a + 1) = a * a - 1 := by ring
    rw [e]
    omega
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    omega
  · right
    omega

end Conjectures.Goldbach.AntZneg2UnitsAndNormNonnegAux

theorem Conjectures.Goldbach.AntZneg2UnitsAndNormNonneg : (by
  classical
  exact (∀ z : Zsqrtd (-2), 0 ≤ z.norm) ∧
    (∀ z : Zsqrtd (-2), IsUnit z ↔ (z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩))) := by
  refine ⟨fun z => Zsqrtd.norm_nonneg (by norm_num) z, fun z => ?_⟩
  rw [← Zsqrtd.norm_eq_one_iff' (by norm_num) z]
  constructor
  · intro h
    rw [Zsqrtd.norm_def] at h
    obtain ⟨hb, ha⟩ := Conjectures.Goldbach.AntZneg2UnitsAndNormNonnegAux.units_aux 2 (by norm_num) z.re z.im (by linarith)
    rcases ha with ha | ha
    · left
      exact Zsqrtd.ext ha hb
    · right
      exact Zsqrtd.ext ha hb
  · rintro (rfl | rfl)
    · decide
    · decide

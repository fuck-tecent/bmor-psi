import Mathlib

namespace Conjectures.Goldbach.AntZneg5NoNormTwoOrThreeAndUnitsAux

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

theorem no23 (a b : ℤ) : a * a + 5 * (b * b) ≠ 2 ∧ a * a + 5 * (b * b) ≠ 3 := by
  have key : ∀ t : ℤ, t = 2 ∨ t = 3 → a * a + 5 * (b * b) ≠ t := by
    intro t ht h
    have ht3 : t ≤ 3 := by
      rcases ht with h' | h' <;> omega
    have hb : b = 0 := by
      by_contra hb
      have h1 := sq_ge b hb
      nlinarith [mul_self_nonneg a]
    rw [hb] at h
    have ha : a * a = t := by linarith
    have hu : a ≤ 1 := by
      by_contra hc
      have h2 : 2 ≤ a := by omega
      nlinarith
    have hl : -1 ≤ a := by
      by_contra hc
      have h2 : a ≤ -2 := by omega
      nlinarith
    have h3 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> rw [h3] at ha <;> rcases ht with ht | ht <;>
      rw [ht] at ha <;> norm_num at ha
  exact ⟨key 2 (Or.inl rfl), key 3 (Or.inr rfl)⟩

end Conjectures.Goldbach.AntZneg5NoNormTwoOrThreeAndUnitsAux

theorem Conjectures.Goldbach.AntZneg5NoNormTwoOrThreeAndUnits : (by
  classical
  exact (∀ z : Zsqrtd (-5), z.norm ≠ 2 ∧ z.norm ≠ 3) ∧
    (∀ z : Zsqrtd (-5), IsUnit z ↔ (z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩))) := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have h := Conjectures.Goldbach.AntZneg5NoNormTwoOrThreeAndUnitsAux.no23 z.re z.im
    rw [Zsqrtd.norm_def]
    exact ⟨fun hh => h.1 (by linarith), fun hh => h.2 (by linarith)⟩
  · rw [← Zsqrtd.norm_eq_one_iff' (by norm_num) z]
    constructor
    · intro h
      rw [Zsqrtd.norm_def] at h
      obtain ⟨hb, ha⟩ := Conjectures.Goldbach.AntZneg5NoNormTwoOrThreeAndUnitsAux.units_aux 5 (by norm_num) z.re z.im (by linarith)
      rcases ha with ha | ha
      · left
        exact Zsqrtd.ext ha hb
      · right
        exact Zsqrtd.ext ha hb
    · rintro (rfl | rfl)
      · decide
      · decide

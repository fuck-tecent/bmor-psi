import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.TwinPrimes.Edge168Cross : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)],
    let u := fun a : ZMod p => (1 - (p : ℝ) * (if a = 0 then 1 else 0)) / ((p : ℝ)-1)
    ∀ h k : ZMod p, h ≠ k → (∑ a : ZMod p, u (a+h)*u (a+k)) / (p : ℝ) = -1 / ((p : ℝ)-1)^2) := by
  classical
  intro p inst u
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr inst.out.ne_zero
  have h1 : (p : ℝ) ≠ 1 := by exact_mod_cast inst.out.ne_one
  have hd : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hs (x : ZMod p) : (∑ a : ZMod p, if a+x = 0 then (1 : ℝ) else 0) = 1 := by
    simp [← eq_neg_iff_add_eq_zero]
  intro h k hne
  have hpt (a : ZMod p) : u (a+h) * u (a+k) =
      (1 - p * (if a+h = 0 then (1 : ℝ) else 0) - p * (if a+k = 0 then (1 : ℝ) else 0)) *
        (((p : ℝ) - 1)^2)⁻¹ := by
    have hnk : a+h = 0 → a+k ≠ 0 := fun hh hk => hne (add_left_cancel (hh.trans hk.symm))
    dsimp only [u]
    rw [← inv_pow]
    by_cases h : a+h = 0
    · rw [ite_eq_left h, ite_eq_right (hnk h)]
      ring
    · rw [ite_eq_right h]
      ring
  simp only [hpt, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  <;> ring

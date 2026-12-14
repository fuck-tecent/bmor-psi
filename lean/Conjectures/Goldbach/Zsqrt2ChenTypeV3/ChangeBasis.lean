import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Ring

/-!
The quadratic algebra uses the integral basis 1, ε with ε = 1 + √2.
In the basis 1, √2 the trace is twice the real coordinate and the
element ε - 1 is the factor required in the parity hypothesis.
-/

namespace RootTwoDot

/-- Change coordinates from the generator ε to the generator √2. -/
def sqrtTwoEquiv : QuadraticAlgebra ℤ 1 2 ≃+* Zsqrtd 2 where
  toFun z := ⟨z.re + z.im, z.im⟩
  invFun z := ⟨z.re - z.im, z.im⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by
    ext <;> simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    ring
  map_mul' z w := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem sqrtTwoEquiv_norm (z : Zsqrtd 2) :
    QuadraticAlgebra.norm (sqrtTwoEquiv.symm z) = z.norm := by
  rw [QuadraticAlgebra.norm_def, Zsqrtd.norm_def]
  change (z.re - z.im) * (z.re - z.im) + 2 * (z.re - z.im) * z.im - 1 * z.im * z.im =
    z.re * z.re - 2 * z.im * z.im
  ring

theorem sqrtTwoEquiv_trace (z : Zsqrtd 2) :
    2 * (sqrtTwoEquiv.symm z).re + 2 * (sqrtTwoEquiv.symm z).im = 2 * z.re := by
  change 2 * (z.re - z.im) + 2 * z.im = 2 * z.re
  ring

theorem sqrtTwoEquiv_factor (z : Zsqrtd 2) (he : ∃ w : Zsqrtd 2, z = ⟨0, 1⟩ * w) :
    (⟨-1, 1⟩ : QuadraticAlgebra ℤ 1 2) ∣ sqrtTwoEquiv.symm z := by
  obtain ⟨w, rfl⟩ := he
  rw [map_mul]
  exact dvd_mul_right _ _

/-- Transfer the stronger totally positive two-term representation. -/
theorem chen_of_quadratic
    (h : ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 2,
      0 < 2 * z.re + 2 * z.im → 0 < QuadraticAlgebra.norm z →
      (N : ℤ) ≤ QuadraticAlgebra.norm z → (⟨-1, 1⟩ : QuadraticAlgebra ℤ 1 2) ∣ z →
      ∃ p q : QuadraticAlgebra ℤ 1 2,
        Prime p ∧ 0 < 2 * p.re + 2 * p.im ∧ 0 < QuadraticAlgebra.norm p ∧
        0 < 2 * q.re + 2 * q.im ∧ 0 < QuadraticAlgebra.norm q ∧
        (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 2,
          Prime a ∧ Prime b ∧
          0 < 2 * a.re + 2 * a.im ∧ 0 < QuadraticAlgebra.norm a ∧
          0 < 2 * b.re + 2 * b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧ p + q = z) :
    ∃ N : ℕ, ∀ z : Zsqrtd 2, (0 < z.re ∧ 0 < z.norm) → N ≤ z.norm →
      (∃ w : Zsqrtd 2, z = ⟨0, 1⟩ * w) →
      ∃ p q : Zsqrtd 2, Prime p ∧
        (IsUnit q ∨ Prime q ∨ ∃ a b : Zsqrtd 2, Prime a ∧ Prime b ∧ q = a * b) ∧
        z = p + q := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro z hz hsize he
  obtain ⟨p, q, hp, _, _, _, _, hq, hsum⟩ := hN (sqrtTwoEquiv.symm z)
    (by rw [sqrtTwoEquiv_trace]; exact mul_pos (by decide) hz.1)
    (by rw [sqrtTwoEquiv_norm]; exact hz.2) (by rw [sqrtTwoEquiv_norm]; exact hsize)
    (sqrtTwoEquiv_factor z he)
  refine ⟨sqrtTwoEquiv p, sqrtTwoEquiv q, (MulEquiv.prime_iff sqrtTwoEquiv).mpr hp, ?_, ?_⟩
  · right
    rcases hq with hq | ⟨a, b, ha, hb, _, _, _, _, hab⟩
    · exact Or.inl ((MulEquiv.prime_iff sqrtTwoEquiv).mpr hq)
    · exact Or.inr ⟨sqrtTwoEquiv a, sqrtTwoEquiv b, (MulEquiv.prime_iff sqrtTwoEquiv).mpr ha,
        (MulEquiv.prime_iff sqrtTwoEquiv).mpr hb, by rw [hab, map_mul]⟩
  · rw [← map_add, hsum, RingEquiv.apply_symm_apply]

end RootTwoDot

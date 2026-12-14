import Mathlib

namespace q11pAux

def f (p : ℕ) (r : ZMod p) (z : QuadraticAlgebra ℤ (-3) 1) : ZMod p :=
  (z.re : ZMod p) + (z.im : ZMod p) * r

theorem f_mul (p : ℕ) (r : ZMod p) (hr : r * r = r - 3) (z w : QuadraticAlgebra ℤ (-3) 1) :
    f p r (z * w) = f p r z * f p r w := by
  simp only [f, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  push_cast
  linear_combination (-((z.im : ZMod p) * (w.im : ZMod p))) * hr

theorem dvd_of (p : ℕ) [Fact p.Prime] (x0 y0 : ℤ) (r : ZMod p)
    (hn : x0 * x0 + x0 * y0 + 3 * y0 * y0 = (p : ℤ)) (hr : r * r = r - 3)
    (hπ : (x0 : ZMod p) + (y0 : ZMod p) * r = 0) (z : QuadraticAlgebra ℤ (-3) 1)
    (hz : f p r z = 0) :
    (⟨x0, y0⟩ : QuadraticAlgebra ℤ (-3) 1) ∣ z := by
  obtain ⟨x, y⟩ := z
  simp only [f] at hz
  have hA : (p : ℤ) ∣ x * x0 + x * y0 + 3 * y * y0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination (x : ZMod p) * hπ + ((y0 : ZMod p) * (1 - r)) * hz +
      ((y : ZMod p) * (y0 : ZMod p)) * hr
  have hB : (p : ℤ) ∣ y * x0 - x * y0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination (y : ZMod p) * hπ - (y0 : ZMod p) * hz
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨⟨u, v⟩, ?_⟩
  ext
  · simp only [QuadraticAlgebra.re_mul]
    apply mul_left_cancel₀ hp0
    linear_combination x0 * hu + (-3 * y0) * hv + (-x) * hn
  · simp only [QuadraticAlgebra.im_mul]
    apply mul_left_cancel₀ hp0
    linear_combination y0 * hu + (x0 + y0) * hv + (-y) * hn

theorem prime_of (p : ℕ) [Fact p.Prime] (x0 y0 : ℤ) (r : ZMod p)
    (hn : x0 * x0 + x0 * y0 + 3 * y0 * y0 = (p : ℤ)) (hr : r * r = r - 3)
    (hπ : (x0 : ZMod p) + (y0 : ZMod p) * r = 0) :
    Prime (⟨x0, y0⟩ : QuadraticAlgebra ℤ (-3) 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnorm : QuadraticAlgebra.norm (⟨x0, y0⟩ : QuadraticAlgebra ℤ (-3) 1) = p := by
    rw [QuadraticAlgebra.norm_def]
    linear_combination hn
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, QuadraticAlgebra.norm_zero] at hnorm
    omega
  · intro h
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, hnorm, Int.isUnit_iff] at h
    omega
  · intro a b hab
    obtain ⟨c, hc⟩ := hab
    have hfπ : f p r (⟨x0, y0⟩ : QuadraticAlgebra ℤ (-3) 1) = 0 := by
      simp only [f]
      exact hπ
    have h0 : f p r a * f p r b = 0 := by
      rw [← f_mul p r hr, hc, f_mul p r hr, hfπ, zero_mul]
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (dvd_of p x0 y0 r hn hr hπ a h)
    · exact Or.inr (dvd_of p x0 y0 r hn hr hπ b h)

theorem prime_14 : Prime (⟨1, 4⟩ : QuadraticAlgebra ℤ (-3) 1) := by
  exact @prime_of 53 ⟨by norm_num⟩ 1 4 13 (by norm_num) (by decide) (by decide)

theorem prime_23 : Prime (⟨2, 3⟩ : QuadraticAlgebra ℤ (-3) 1) := by
  exact @prime_of 37 ⟨by norm_num⟩ 2 3 24 (by norm_num) (by decide) (by decide)

theorem prime_11 : Prime (⟨1, 1⟩ : QuadraticAlgebra ℤ (-3) 1) := by
  exact @prime_of 5 ⟨by norm_num⟩ 1 1 4 (by norm_num) (by decide) (by decide)

end q11pAux

open q11pAux in
theorem Conjectures.Goldbach.AntQneg11PrimesInAllNonzeroParities : (by
  classical
  exact Prime (⟨1, 4⟩ : QuadraticAlgebra ℤ (-3) 1) ∧
    Prime (⟨2, 3⟩ : QuadraticAlgebra ℤ (-3) 1) ∧
    Prime (⟨1, 1⟩ : QuadraticAlgebra ℤ (-3) 1)) := by
  exact ⟨prime_14, prime_23, prime_11⟩

import Conjectures.Goldbach.Anon16Fermat5p7.Part001
import Conjectures.Goldbach.Anon16Fermat5p7.Part002

namespace Fermat57

theorem H5_cast (x y : ℤ) :
    H5 (x : ℚ) (y : ℚ) = (F57Arithmetic.H x y : ℚ) := by
  simp [H5, F57Arithmetic.H]



theorem from_curve_classification (hC : C7Affine) (hD : D7AffineEmpty) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
          x*y*z ≠ 0 → x^5 + y^5 ≠ z^7) := by
  apply from_explicit_inputs hC hD
  intro x y z hg he
  rcases F57Arithmetic.split hg he with ⟨_, a, b, ha, hb⟩ | ⟨_, a, b, ha, hb⟩
  · exact Or.inl ⟨a, b, ha, by rw [H5_cast]; exact_mod_cast hb⟩
  · exact Or.inr ⟨a, b, ha, by rw [H5_cast]; exact_mod_cast hb⟩

end Fermat57

import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenOuterIntegralMass
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenPrimeDiagonal

open Finset Filter Topology ChenP3
namespace ChenP3Mass

theorem normalized_full_mass {A : ℕ → ℕ}
    (split : ∀ X:ℕ, A X ≤ (∑ q ∈ primeBlock X (1/10) (1/3),
      (strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card) + (diagonalTriples X).card)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X:ℕ in atTop, (Real.log X / X) * (A X : ℝ) ≤ I3 + η := by
  have he : 0 < η/2 := half_pos hη
  filter_upwards [normalized_outer_eventually he, diagonal_vanish.eventually_le_const he] with X hX hdiag
  have hs : (A X : ℝ) ≤ rawOuter X (1/10) (1/3) + ((diagonalTriples X).card : ℝ) := by
    unfold rawOuter
    exact_mod_cast split X
  have hnon := div_nonneg (Real.log_natCast_nonneg X) (Nat.cast_nonneg (α:=ℝ) X)
  have h := mul_le_mul_of_nonneg_left hs hnon
  rw [mul_add] at h
  linarith

theorem full_mass {A : ℕ → ℕ}
    (split : ∀ X:ℕ, A X ≤ (∑ q ∈ primeBlock X (1/10) (1/3),
      (strictPairs (X/q) ((X:ℝ)^(1/3:ℝ))).card) + (diagonalTriples X).card)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X:ℕ in atTop, (A X : ℝ) ≤ (I3+η)*(X:ℝ)/Real.log X := by
  filter_upwards [normalized_full_mass split hη,eventually_ge_atTop (2:ℕ)] with X h hX
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hx' : (0:ℝ)<X := by linarith
  have hlog := Real.log_pos hx
  apply (le_div_iff₀ hlog).mpr
  calc _ = ((Real.log X/X) * (A X:ℝ)) * X := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right h hx'.le

end ChenP3Mass

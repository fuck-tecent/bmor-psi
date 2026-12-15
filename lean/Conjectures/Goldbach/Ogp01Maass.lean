import Mathlib
import Conjectures.Goldbach.Ogp01Maass.PhaseSieve
import Conjectures.Goldbach.Ogp01Maass.EdgeAssembly
import Conjectures.Goldbach.Ogp01Maass.GridFourier
import Conjectures.Goldbach.Ogp01Maass.GridScalar

namespace MaassReduction
open Harcos

theorem shifted_input : Harcos.Positive := by
  apply positive_of_grid (packet_of_kernel construct_kernel)
  intro N χ f a H
  exact cusp_of_grid H (cusp_lipschitz H (interior_estimate H)) (grid_fourier_of_scalar grid_scalar)

end MaassReduction

theorem Conjectures.Goldbach.Ogp01Maass : (by
  classical
  exact
    ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℂ → ℂ) (a : ℕ → ℂ), 0 < N →
    (∃ z, 0 < z.im ∧ f z ≠ 0) →
    ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im} →
    (∃ t : ℝ, ∀ z : ℂ, 0 < z.im →
     -(z.im^2 : ℂ) * (iteratedDeriv 2 (fun x : ℝ => f (z+x)) 0 + iteratedDeriv 2 (fun y : ℝ => f (z+Complex.I*y)) 0) = t*f z) →
    (∀ u v w d : ℤ, u*d-v*w=1 →
      ((N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im → f ((u*z+v)/(w*z+d)) = χ (d : ZMod N)*f z) ∧
      ∀ s : ℕ, ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im → z.im^s * ‖f ((u*z+v)/(w*z+d))‖ ≤ C) →
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, 0 < z.im →
      Real.sqrt n * a n * f z = ∑ d ∈ n.divisors, χ (n/d : ℕ) * ∑ j ∈ Finset.range d, f (((n/d : ℕ) : ℂ)*z/d+(j : ℂ)/d)) →
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      a n * g ((n : ℤ)+h).toNat‖ ≤ K*X*Real.log X ^ (-1+ε)) := by
  apply MaassReduction.via_smooth MaassReduction.shifted_input
  intro N χ f a H ε he
  exact MaassReduction.new_sieve H.level
    (MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen)
    (MaassReduction.Harcos.ap_form H) he

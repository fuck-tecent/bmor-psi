import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.JensenKronecker
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.SmythMain
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiMain

theorem Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure : ((let mahler : Polynomial ℤ → ℝ := fun P => ‖(P.leadingCoeff : ℂ)‖ * ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod; (∀ P : Polynomial ℤ, P ≠ 0 → Real.log (mahler P) = ∫ θ in (0 : ℝ)..1, Real.log ‖(P.map (Int.castRingHom ℂ)).eval (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)))‖) ∧ (∀ P : Polynomial ℤ, P ≠ 0 → P.eval 0 ≠ 0 → (mahler P = 1 ↔ (|P.leadingCoeff| = 1 ∧ ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ m : ℕ, 0 < m ∧ z ^ m = 1))) ∧ (∃ θ₀ : ℝ, 1 < θ₀ ∧ θ₀ ^ 3 - θ₀ - 1 = 0 ∧ ∀ P : Polynomial ℤ, P ≠ 0 → P.eval 0 ≠ 0 → (¬ ∀ k ≤ P.natDegree, P.coeff k = P.coeff (P.natDegree - k)) → (¬ ∀ k ≤ P.natDegree, P.coeff k = -P.coeff (P.natDegree - k)) → θ₀ ≤ mahler P) ∧ (∃ c : ℝ, 0 < c ∧ ∀ P : Polynomial ℤ, 3 ≤ P.natDegree → 1 < mahler P → 1 + c * (Real.log (Real.log (P.natDegree : ℝ)) / Real.log (P.natDegree : ℝ)) ^ 3 ≤ mahler P))) := by
  exact ⟨LehmerDobrowolski.jensen_mahler, LehmerDobrowolski.kronecker_mahler,
    LehmerDobrowolski.smyth_mahler, LehmerDobrowolski.dobrowolski_mahler⟩

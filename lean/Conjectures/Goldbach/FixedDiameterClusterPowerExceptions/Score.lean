import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Poly
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-! A nonnegative sieve weight together with the less constrained
polynomials used to evaluate its prime scores. -/
namespace FixedCluster
open Finset

structure Score {K : ℕ} (X D R Y : ℕ) (h : Fin K → ℤ) (C ε L : ℝ) where
  f : ℤ → ℝ
  fj : Fin K → ℤ → ℝ
  T : Fin K → ℤ → ℝ
  ratio : Fin K → ℝ
  fnonneg : ∀ t, 0 ≤ f t
  base : Poly D (R^2) (univ.image h) C ε f
  aux : ∀ j, Poly D (R^2) (univ.image h) C ε (fj j)
  main : ∀ j, Poly D (R^2*Y) (univ.image h) C ε (T j)
  rpos : ∀ j, 0 ≤ ratio j
  gain : ∀ j, L * Real.log X ≤ (K:ℝ) * ratio j * ((primorial D:ℝ)/(primorial D).totient)
  hit : ∀ j t (a : ℕ), R < a → t-h j = (a:ℤ) →
    f t * PrimeMid.w a = ratio j * (fj j t * PrimeMid.w a)
  model : ∀ j t (a : ℕ), t-h j = (a:ℤ) → a.Coprime (primorial D) →
    fj j t * PrimeMid.model Y a = ((primorial D:ℝ)/(primorial D).totient) * T j t

end FixedCluster

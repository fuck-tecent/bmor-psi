import Mathlib

theorem Conjectures.Goldbach.AcantDensityS03 :
by
  classical
  exact ∀ A : Set ℕ, A.Finite → schnirelmannDensity A = 0
:= by
  classical
  exact fun A a => schnirelmannDensity_finite a

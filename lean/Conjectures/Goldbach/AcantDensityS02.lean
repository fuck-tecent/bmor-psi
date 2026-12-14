import Mathlib

theorem Conjectures.Goldbach.AcantDensityS02 :
by
  classical
  exact schnirelmannDensity (Set.univ : Set ℕ) = 1
:= by
  classical
  first
   | rfl | trivial | decide | norm_num | omega | linarith
   | nlinarith | positivity | ring | simp_all | aesop

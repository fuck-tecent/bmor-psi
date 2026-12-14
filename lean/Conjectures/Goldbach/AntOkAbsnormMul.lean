import Mathlib

theorem Conjectures.Goldbach.AntOkAbsnormMul : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I J : Ideal (NumberField.RingOfIntegers K)),
    (I * J).absNorm = I.absNorm * J.absNorm) := by
  repeat intro _
  first
    | (ring <;> done)
    | (ring_nf <;> done)
    | (norm_num1 <;> done)
    | (norm_num <;> done)

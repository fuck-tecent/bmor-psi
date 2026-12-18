import Mathlib
import Conjectures.Goldbach.GmxRoughFifthMass.ModerateMass
import Conjectures.Goldbach.GmxRoughFifthMass.TailMass
import Conjectures.Goldbach.GmxRoughFifthMass.MassTransfer

theorem Conjectures.Goldbach.GmxRoughFifthMass : (by
  classical
  exact
    ∀ n : ℕ, 10000 ≤ n → Even n →
      let S := (Finset.Icc 2 (n - 2)).filter (fun p => Nat.Prime p ∧ n < (Nat.minFac (n - p)) ^ 5)
      2 * n ≤ S.card * (Nat.log 2 n) ^ 2) := by
  exact Conjectures.Goldbach.GmxRoughFifthMass.reduction
    Conjectures.Goldbach.GmxRoughFifthMass.moderate
    Conjectures.Goldbach.GmxRoughFifthMass.TailMass.asymptotic

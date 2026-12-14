import Mathlib

theorem Conjectures.TwinPrimes.Edge168Size : (by
  classical
  exact
    let H : Finset ℕ := {0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168}
    H.card = 37 ∧ 0 ∈ H ∧ 168 ∈ H ∧ ∀ h ∈ H, h ≤ 168) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

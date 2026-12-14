import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.RateProof104

open Finset
open SieveCertificate (everyBelow_spec)
namespace FineCert

theorem rate_ineq (j : ℕ) (hj : j ∈ Ico 250 1325) :
    1000 < feeNat j ∧ 1000000000000000000000000000000000000 ≤
      (feeNat j - 1000) * grantSum (slot j) j := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  have h := everyBelow_spec (all_segments ((j-250)/25) (by omega))
    ((j-250) % 25) (by omega)
  rw [show 250 + 25*((j-250)/25) + (j-250) % 25 = j by omega] at h
  simpa only [consistent,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] using h

end FineCert

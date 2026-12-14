import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPrimeAux
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
Apply the dyadic reciprocal sum estimate to the prime pools of
ChowlaTypicalLiouvilleCancellation (Goldbach-Proofs contributors, Apache-2.0).
-/

open Filter ChowlaPoolTypeI

theorem CU.MA.prime_small {ε A0 D : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hA : 1 ≤ A0) (hD : 1 ≤ D) :
    ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H : ℝ);
      ∀ (q j P : ℕ) [NeZero (q*H)], (q : ℝ) ≤ L^A0 →
        Real.exp (L^(ε/8)) ≤ 2 * (P : ℝ) → P ≤ H →
        ∀ (χ : DirichletCharacter ℂ (q*H)) (u : ℝ), |u| ≤ (H : ℝ)^3 →
          (χ ≠ 1 ∨ L^(D+2) ≤ |u|) →
          ‖GoldbachQuasiRh.q2l ((ChowlaPoolTypeI.poolH ε H j).filter
            (fun p => P ≤ p ∧ p < 2*P)) (fun _ => (1 : ℂ)) (q*H) χ u‖ ≤ L^(-D) := by
  filter_upwards [CU.MA.prime_interval_small hε hε' hA hD] with H hH
  intro _ q j P hne
  exact hH q ⌊Real.exp (poolBound ε H j)⌋₊ ⌊Real.exp (2 * poolBound ε H j)⌋₊ P

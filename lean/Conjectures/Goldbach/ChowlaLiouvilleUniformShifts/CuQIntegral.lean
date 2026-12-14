import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuQIntegralCore
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPrime

open MeasureTheory Filter
open scoped Classical

theorem CU.MA.prime_integral {ε A0 D : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hA : 1 ≤ A0) (hD : 1 ≤ D) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H : ℝ);
      ∀ (q j P : ℕ) [NeZero (q*H)], (q : ℝ) ≤ L^A0 →
        Real.exp (L^(ε/8)) ≤ 2 * (P : ℝ) → P ≤ H →
        ∀ (χ : DirichletCharacter ℂ (q*H)) (t ω : ℝ), |ω| ≤ 2 * L^A0 →
          |t| ≤ (H : ℝ)^2 → (χ ≠ 1 ∨ L^E ≤ |t|) →
          (∫ ξ : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ‖ *
            ‖GoldbachQuasiRh.q2l ((ChowlaPoolTypeI.poolH ε H j).filter
              (fun p => P ≤ p ∧ p < 2*P)) (fun _ => (1 : ℂ)) (q*H) χ (t+ξ)‖^2) ≤ L^(-D) := by
  exact CU.MA.prime_integral_of_small (ε := ε) (ChowlaPoolTypeI.poolH ε) hA hD
    (CU.MA.prime_small hε hε' hA (D := D + 2*A0 + 1) (by linarith))

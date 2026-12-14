import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.PrimeRoughReflectedChowla
import Conjectures.Goldbach.ChowlaMinorArcDeterminantForm
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaEndToEndGrh.TypicalSplit
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaEndToEndGrh.MajorArcBilinearForm

/-
End-to-end 1A and 1B bounds for the reflected Goldbach-Chowla sums under an explicit
Dirichlet GRH hypothesis, adapted from the sieve parity toolkit.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/EndToEndGRH.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaEndToEndGrh :
    ∀ (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0),
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let z := Real.exp (L ^ ((3 : ℝ) / 4))
          let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
          ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
          ∀ isLiouville : Bool,
            |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
              ∑ p ∈ ((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime).filter (fun p => m * p < H),
                (ArithmeticFunction.moebius m : ℝ) *
                  (if isLiouville then (ArithmeticFunction.liouville (H - m * p) : ℝ)
                   else (ArithmeticFunction.moebius (H - m * p) : ℝ))| ≤
              C * (H : ℝ) / L ^ (9 / 4 - ε)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
          let L := Real.log (H : ℝ)
          let z := Real.exp (L ^ ((3 : ℝ) / 4))
          let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
          ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
          ∀ isLiouville : Bool,
            |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)),
              ∑ r ∈ ((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).filter (fun r => m * r < H),
                (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius r : ℝ) *
                  (if isLiouville then (ArithmeticFunction.liouville (H - m * r) : ℝ)
                   else (ArithmeticFunction.moebius (H - m * r) : ℝ))| ≤
              C * (H : ℝ) / L ^ (2 - ε)) := by
  intro hGRH
  have hTypeII : ZArith.ReflectedTypeIIBilinear :=
    GoldbachChowlaTypicalSplit.typeII_bilinear_of_major_minor
      (Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaEndToEndGrh.ChowlaMajorArcBilinearForm hGRH)
      Conjectures.Goldbach.ChowlaMinorArcDeterminantForm
  exact ⟨ZArith.prime_rough_reflected_chowla_of_type_ii hTypeII,
    ZArith.rough_rough_reflected_chowla_of_type_ii hTypeII⟩

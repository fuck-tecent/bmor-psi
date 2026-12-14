import Mathlib
import Conjectures.Goldbach.BwFourShiftFixedBox.Reduction
import Conjectures.Goldbach.BwShortPrimeGrhApprox

theorem Conjectures.Goldbach.BwFourShiftFixedBox : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    ∀ b : ℕ, 2 ≤ b → ∀ C : ℝ, (b : ℝ) ^ 2 ≤ C → ∃ C₁ c X₀ : ℝ, 0 < C₁ ∧ 0 < c ∧ 16 ≤ X₀ ∧
      ∀ (X H : ℝ) (n t : ℕ) (m₀ : ℤ) (u : ℕ → ℤ) (i₁ i₂ j₁ j₂ : ℕ),
        X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
        H / C ≤ (b : ℝ) ^ n → (b : ℝ) ^ n ≤ C * H →
        t ≤ n → 4 ≤ min t (n - t) →
        (∀ j ∈ Finset.Icc 1 n, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
        2 ≤ i₁ → i₁ ≤ i₂ → i₂ ≤ Nat.floor (C * X) →
        2 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ Nat.floor (C * X) →
        ((i₂ - i₁ + 1 : ℕ) : ℝ) ≤ C * H → ((j₂ - j₁ + 1 : ℕ) : ℝ) ≤ C * H →
        let I := Finset.Icc i₁ i₂
        let J := Finset.Icc j₁ j₂
        let Q : ℕ := Nat.floor (H ^ ((1 : ℝ) / 4))
        let P_sum : Finset ℕ → ℝ → ℂ := fun S α =>
          ∑ p ∈ S.filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * e ((p : ℝ) * α)
        let V_sum : Finset ℕ → ℝ → ℂ := fun S α => ∑ m ∈ S, e ((m : ℝ) * α)
        let B₀ : ℝ → ℂ := fun α => ((H : ℂ)⁻¹) * (P_sum I α * P_sum J α -
          ∑ q ∈ Finset.Icc 1 Q, (((ArithmeticFunction.moebius q : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) ^ 2)) : ℂ) *
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              V_sum I (α - (a : ℝ) / (q : ℝ)) * V_sum J (α - (a : ℝ) / (q : ℝ)))
        let Δ : ℝ := Real.log (H / Real.sqrt X) / Real.log X
        let ω : ℝ := if Δ = 0 then 0 else Δ / Real.log (2 / Δ)
        (((Nat.choose n t : ℝ)⁻¹) * ∑ A ∈ (Finset.Icc 1 n).powersetCard t,
          ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
            (fun α => B₀ α * e (-(((m₀ + ∑ j ∈ A, u j * (b : ℤ) ^ j : ℤ) : ℝ) * α)))‖ ^ 2) ≤
          C₁ * Real.exp (-c * (min t (n - t) : ℝ) * ω)) :=
  FourBox.reduction Conjectures.Goldbach.BwShortPrimeGrhApprox

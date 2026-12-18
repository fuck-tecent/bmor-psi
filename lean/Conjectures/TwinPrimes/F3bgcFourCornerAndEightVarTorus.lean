import Mathlib
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.Part1SixCycle
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.Bridge

theorem Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus : (by
  classical
  exact (
  (∃ (Dpoly : MvPolynomial (Fin 6) (ZMod 3)), Dpoly ≠ 0 ∧
    ∀ (u₀ u₁ u₂ v₀ v₁ v₂ : AlgebraicClosure (ZMod 3)),
      let evalD := MvPolynomial.eval₂ (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) (fun idx : Fin 6 => ![u₀, u₁, u₂, v₀, v₁, v₂] idx) Dpoly;
      evalD ≠ 0 →
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      let edges : Fin 6 → AlgebraicClosure (ZMod 3) × AlgebraicClosure (ZMod 3) :=
        ![(u₀, v₀), (u₁, v₀), (u₁, v₁), (u₂, v₁), (u₂, v₂), (u₀, v₂)];
      (∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ → (edges e₁).1 / (edges e₁).2 ≠ (edges e₂).1 / (edges e₂).2) ∧
      (¬∃ (x y : AlgebraicClosure (ZMod 3)) (z : Fin 6 → AlgebraicClosure (ZMod 3)),
        (x ≠ 0 ∨ y ≠ 0) ∧ (∀ e, z e ≠ 0 ∧ z e ^ 2 = x * (edges e).1 + y * (edges e).2) ∧
        (∑ e : Fin 6, (edges e).1 / z e = 0) ∧ (∑ e : Fin 6, (edges e).2 / z e = 0))) ∧
  (∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (tr : F →+ ZMod 3),
      ringChar F = 3 → (∃ x : F, tr x ≠ 0) →
      let Q : ℕ := Fintype.card F;
      let Ksum : F → F → ℝ := fun c k =>
        ((Q : ℝ) ^ (-(1 : ℝ) / 2)) * (∑ w ∈ (@Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr (c / w + k * w)).val : ℕ) : ℂ) / 3)).re;
      ∀ (c₁₁ c₁₂ c₂₁ c₂₂ α : F),
        c₁₁ ≠ 0 → c₁₂ ≠ 0 → c₂₁ ≠ 0 → c₂₂ ≠ 0 →
        c₁₁ ≠ c₁₂ → c₁₁ ≠ c₂₁ → c₁₁ ≠ c₂₂ → c₁₂ ≠ c₂₁ → c₁₂ ≠ c₂₂ → c₂₁ ≠ c₂₂ →
        c₁₁ + c₂₂ = c₁₂ + c₂₁ →
        |∑ k : F, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr (α * k)).val : ℕ) : ℂ) / 3)).re *
          (Ksum c₁₁ k * Ksum c₁₂ k * Ksum c₂₁ k * Ksum c₂₂ k)| ≤ C₁ * Real.sqrt (Q : ℝ))
)) := ⟨F3bgcFourCorner.part1_six_cycle, F3bgcFourCorner.part2_four_corner⟩

import Mathlib
import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Part5

theorem Conjectures.LonelyRunner.ShortRelationsLowerDensity : (by
  classical
  exact
    ∀ v : Fin 19 → ℝ, (∀ i, v i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let rank : ℕ → ℕ := fun H =>
      Module.finrank ℚ (Submodule.span ℚ
        ((fun h : Fin 19 → ℤ => fun i => (h i : ℚ)) ''
          {h : Fin 19 → ℤ | (∀ i, (h i).natAbs ≤ H) ∧ (∑ i, (h i : ℝ) * v i) = 0}))
    let dense : (Fin 19 → ℝ) → ℝ → Prop := fun a c =>
      ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        (c + ε) * T ≤ (MeasureTheory.volume
          {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ ρ (t * v i + a i)}).toReal
    (rank 838 ≤ 8 → ∀ a, dense a (93927 / 100000000)) ∧
      (rank 6798 ≤ 9 → dense (fun _ => 0) (33460 / 100000000))) := by
  exact Conjectures.LonelyRunner.ShortRelationsLowerDensityProof.main_theorem_proof

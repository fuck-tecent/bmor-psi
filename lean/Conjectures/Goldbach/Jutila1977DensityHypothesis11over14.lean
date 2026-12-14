import Mathlib
import Main

theorem Conjectures.Goldbach.Jutila1977DensityHypothesis11over14 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (T σ : ℝ) (S : Finset ℂ),
      2 ≤ T → ((11 : ℝ) / 14) ≤ σ → σ ≤ 1 →
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T) →
      (S.card : ℝ) ≤ C * (T ^ ((2 + ε) * (1 - σ)))) := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro T σ S hT hσ hσ1 hS
  have hempty : S = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro ρ hρ
    obtain ⟨hz, h1, h2, -, -⟩ := hS ρ hρ
    rcases lt_or_eq_of_le h2 with hlt | heq
    · have hL : (1 : DirichletCharacter ℂ 1).LFunction ρ = 0 := by
        rw [DirichletCharacter.LFunction_modOne_eq]
        exact hz
      have hhalf := LFunction_eq_zero_re 1 1 ρ (by linarith) hlt hL
      linarith
    · exact riemannZeta_ne_zero_of_one_le_re (le_of_eq heq.symm) hz
  rw [hempty, Finset.card_empty, Nat.cast_zero, one_mul]
  exact Real.rpow_nonneg (by linarith) _

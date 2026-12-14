import Mathlib
import Main

theorem Conjectures.Goldbach.Jutila1977DirichletLDensity21over26 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (q : ℕ) (hq : 1 ≤ q) (T σ : ℝ),
      haveI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩;
      2 ≤ T → ((21 : ℝ) / 26) ≤ σ → σ ≤ 1 →
      ∀ (S : DirichletCharacter ℂ q → Finset ℂ),
        (∀ (χ : DirichletCharacter ℂ q), ∀ ρ ∈ S χ,
          DirichletCharacter.LFunction χ ρ = 0 ∧
          σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ((S χ).card : ℝ)) ≤
          C * (((q : ℝ) * T) ^ ((2 + ε) * (1 - σ)))) := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro q hq T σ
  haveI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  intro hT hσ hσ1 S hS
  have hkey : ∀ (χ : DirichletCharacter ℂ q), ∀ ρ ∈ S χ, χ = 1 ∧ ρ = 1 := by
    intro χ ρ hρ
    obtain ⟨hz, h1, h2, -⟩ := hS χ ρ hρ
    rcases lt_or_eq_of_le h2 with hlt | heq
    · have hhalf := LFunction_eq_zero_re q χ ρ (by linarith) hlt hz
      linarith
    · by_contra hne
      have hor : χ ≠ 1 ∨ ρ ≠ 1 := by
        by_contra hcon
        push_neg at hcon
        exact hne hcon
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hor (le_of_eq heq.symm) hz
  have hsum : (∑ χ : DirichletCharacter ℂ q, ((S χ).card : ℝ)) = ((S 1).card : ℝ) := by
    apply Finset.sum_eq_single (1 : DirichletCharacter ℂ q)
    · intro χ _ hχ
      have hemp : S χ = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro ρ hρ
        exact hχ (hkey χ ρ hρ).1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hcard : ((S 1).card : ℝ) ≤ 1 := by
    have h1 : (S 1).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      rw [(hkey 1 a ha).2, (hkey 1 b hb).2]
    exact_mod_cast h1
  have hqT : (1 : ℝ) ≤ (q : ℝ) * T := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hexp : 0 ≤ (2 + ε) * (1 - σ) := mul_nonneg (by linarith) (by linarith)
  have hpow : (1 : ℝ) ≤ ((q : ℝ) * T) ^ ((2 + ε) * (1 - σ)) := Real.one_le_rpow hqT hexp
  rw [hsum, one_mul]
  exact hcard.trans hpow

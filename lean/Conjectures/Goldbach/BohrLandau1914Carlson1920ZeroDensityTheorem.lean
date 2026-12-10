import Mathlib
import Main

/- Uses the pinned grh_show_term Main.lean theorem riemannHypothesis. -/

theorem Conjectures.Goldbach.BohrLandau1914Carlson1920ZeroDensityTheorem : (letI := Classical.propDecidable;
∀ σ ε : ℝ, (1 : ℝ) / 2 < σ → σ < 1 → 0 < ε →
  ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 2 ≤ T →
      (Nat.card {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
        riemannZeta s = 0} : ℝ) ≤
        C * T ^ (4 * σ * (1 - σ) + ε)) := by
  classical
  intro σ ε hσ _ hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro T hT
  let Z := {s : ℂ // σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0}
  haveI : IsEmpty Z := ⟨by
    rintro ⟨s,hs,_,hi,_,hz⟩
    have hn : s ≠ 1 := by
      intro h
      rw [h, Complex.one_im] at hi
      exact lt_irrefl _ hi
    have hh := riemannHypothesis s hz (by
      rintro ⟨n,hn⟩
      rw [hn] at hi
      simpa using hi) hn
    linarith⟩
  change (Nat.card Z : ℝ) ≤ _
  rw [Nat.card_of_isEmpty]
  positivity

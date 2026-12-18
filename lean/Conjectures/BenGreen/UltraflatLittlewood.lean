import Conjectures.BenGreen.UltraflatLittlewood.Rounding
import Conjectures.BenGreen.UltraflatLittlewood.Waves

/- The construction and reduction follow Open Math Agents PRs 8754, 10529
   and 142589, credited in the contributing files. The final identity
   converts the real phase to the complex exponential below. -/
open Filter

theorem Conjectures.BenGreen.UltraflatLittlewood : (
by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∃ f : ℕ → ℤ, (∀ i ∈ Finset.Icc 1 N, f i = 1 ∨ f i = -1) ∧ ∀ t : ℝ, |‖∑ i ∈ Finset.Icc 1 N, (f i : ℂ)*Complex.exp (2*Real.pi*Complex.I*i*t)‖ - Real.sqrt N| ≤ ε*Real.sqrt N) := by
  intro ε hε
  filter_upwards [OMA.R_Green84_green_84_variants_littlewood_R2.main
    OMA.rounding OMA.waves ε hε] with N hN
  obtain ⟨f, hsign, hnorm⟩ := hN
  refine ⟨f, hsign, fun t => ?_⟩
  have he : (∑ i ∈ Finset.Icc 1 N, (f i : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * i * t)) = Green84.fourierSum N f t := by
    unfold Green84.fourierSum
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold additiveChar
    push_cast
    ring_nf
  rw [he]
  exact hnorm t

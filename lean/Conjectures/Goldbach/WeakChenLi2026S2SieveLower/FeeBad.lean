import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMoment
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutGuard

/-! Normalized cost on the first rejected even set. -/
open Finset
noncomputable section
namespace Wang2.Tail

def Bad (P : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ) (s : Finset ℕ) : Prop :=
  s ⊆ P ∧ Even s.card ∧
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q → x q ≤ x p → x p + 3 * x q ≤ 0.58002) ∧
    ∃ p ∈ s, (∀ q ∈ s, x p ≤ x q) ∧
      let t := x p
      let Δ := 0.58002 - ∑ q ∈ s, x q - 2*t
      0.01 ≤ t ∧ 0 ≤ Δ ∧ 2*Δ ≤ t - 0.0172 ∧
      (∃ A : ℝ, 0.02397 ≤ A ∧ A ≤ 0.41747 ∧
        ¬Sort.fits (t ::ₘ s.val.map x) A (0.58002-A) 0.1602 0.17745) ∧
      F s ≤ (∏ q ∈ s, w q) * fee t Δ

def Estimate (j : ℕ) (C : ℝ) : Prop :=
  ∀ {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ},
    Measure P x w 0.16182 →
    (∀ s ∈ Fs, s.card = j ∧ Bad P x w F s) → (∑ s ∈ Fs, F s) ≤ C

end Wang2.Tail
end

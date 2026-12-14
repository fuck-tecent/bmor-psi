import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMoment

/- BrickAuxStar -/
section

/-! A test for a pair of successive factors. The free coordinate stands
for the next factor, and is zero if the list has ended. -/
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.Star

structure State (ν q w d : ℝ) : Prop where
  small : q ≤ ν - 0.00002
  width : w ≤ 0.40492 - ν
  span : w + d ≤ 0.59492 - ν
  pay : d ≤ 0.1969 ∨ d + (ν - q)/2 ≤ 0.24692 ∨
    (d + (ν+w+d-0.495)/2 ≤ 0.24692 ∧
      (d + (0.5949-q-w-d)/6 ≤ 0.24691 ∨ d + (0.59492-ν-w-d)/2 ≤ 0.24691))

def Fits (s : Multiset ℝ) (t : ℝ) : Prop :=
  ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.39802 → ∀ y : ℝ, 0 ≤ y → y ≤ t →
    ∃ l w d : Multiset ℝ, y ::ₘ s = l + w + d ∧ State ν l.sum w.sum d.sum

def pass (s : Multiset ℝ) : Prop :=
  ∀ t ∈ s, (∀ a ∈ s, t ≤ a) → 0.5949 - s.sum - 2*t < 1.5*t - 0.05691 → Fits s t

def Bad (P : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ) (s : Finset ℕ) : Prop :=
  s ⊆ P ∧ Odd s.card ∧
    ∃ p ∈ s, (∀ q ∈ s, x p ≤ x q) ∧
      let t := x p
      let Δ := 0.5949 - ∑ q ∈ s, x q - 2*t
      0 ≤ Δ ∧ Δ < 1.5*t - 0.05691 ∧ ¬ Fits (s.val.map x) t ∧
      F s ≤ (∏ q ∈ s, w q) * Wang2.Tail.fee t Δ

def Estimate (j : ℕ) (C : ℝ) : Prop :=
  ∀ {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ},
    Wang2.Tail.Measure P x w 0.19829 →
    (∀ s ∈ Fs, s.card = j ∧ Bad P x w F s) → (∑ s ∈ Fs, F s) ≤ C

end EXBrick.Star
end

end

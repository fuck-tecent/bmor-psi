import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Strengthened form of `Prop1017Stmt` (owner KT): the existential `A₀` comes with the
paper's lower bound.  `prop1017_of_A` recovers the original statement. -/

namespace KcThm114

open Finset Complex
open Classical

/-- `Prop1017Stmt` with the lower bound `F + d₁ + 3 ≤ A₀` of the paper (`A₀ = t + d₁ + 3`, `t > F`),
so that `γ₀` up to `3(F+d₁+3)-1` is admissible (needed by Lemma 10.19 with `γ₀ = 4γ+3`).
Original doc: Block (b2): Proposition 10.17 (the square with the cells inside).  With `T a = [0,N]`,
`h = 1`, `υ₁ = 1`, `d₁ = 0` it contains Proposition 10.1 and 10.3(i) (square of both signs).
`ζβ` is encoded by `roughβ : Bool` (`true` means `ζβ = ζ`). -/
def Prop1017AStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E d₁ : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 0 ≤ d₁ →
  ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ k : ℕ, 2 * F + ϱ < ι * k → F + d₁ + ϱ < ι * k →
  ∃ A₀ A₁ B₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₁ ∧ F + d₁ + 3 ≤ A₀ ∧
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * A₀ - 1 → ∀ B : ℝ, B₁ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β →
    (roughβ = true → ∀ n, ¬ Rough N ζ n → β n = 0) →
    MPlusTw N A₀ A₁ M₁ α → KcThm26.HypP N A₀ A₁ (lam 1) →
  ∀ (l : ℝ) (T : ℕ → ℝ × ℝ), IsCells N l T →
  ∀ (Y : ℕ), 1 ≤ Y → ∀ υ₁ : ℝ, 0 < υ₁ → υ₁ ≤ 1 →
    Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
    (∀ a ∈ KcThm26.AY N k lam Y, υ₁ < nuY N k lam T Y a → h a = 0) →
    ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) α β h T Y q‖ ^ 2 ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) *
        Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))))

theorem prop1017_of_A (h : Prop1017AStmt) : Prop1017Stmt := by
  intro θ₂ ζ ι ϱ h1 h2 h3 h4 h5 h6 h7 δ C E d₁ h8 h9 h10 h11 h12 roughβ F hF k hk1 hk2
  obtain ⟨A₀, A₁, B₁, hA₀, hA₁, hB₁, -, hrest⟩ :=
    h θ₂ ζ ι ϱ h1 h2 h3 h4 h5 h6 h7 δ C E d₁ h8 h9 h10 h11 h12 roughβ hF k hk1 hk2
  exact ⟨A₀, A₁, B₁, hA₀, hA₁, hB₁, hrest⟩

end KcThm114

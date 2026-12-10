import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! (10.16): the two-sign major arcs with two complex weights on the multipliers.
Owner KTM (block MajW of Section 10).  Namespace `KcSec10.MajW`.

`QmajY2` is the sum (3.8) (kernel `KcThm26.Hmaj`) with the extra factor `h₁(a) h₂(b)` and the
coefficients `α_m conj(α'_r) β_n conj(β'_s)`.  `MajWStmt` is (10.16) with
`A₁ = E + 17A₀ + 4C + 5`, `B₀ ≥ A₁ + 2`; the constant does not depend on `h₁, h₂, α', β'`.
Ranges as in Proposition 10.3(i): no condition (c) and no lower bound for `M₁ M₂` (the proof
uses none), so `0 < mn ≤ 4N` on the supports; the kernel keeps the cutoff `ψ`. -/

namespace KcSec10.MajW

open Finset

/-- (3.8) with the factor `h₁(a) h₂(b)` and two pairs of coefficient sequences. -/
noncomputable def QmajY2 (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (h₁ h₂ : ℕ → ℂ) (α β α' β' : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ KcThm26.AY N k lam Y, ∑ b ∈ KcThm26.AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂,
    ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h₁ a * h₂ b *
      α m * star (α' r) * β n * star (β' s) *
      KcThm26.Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

/-- (10.16). -/
def MajWStmt : Prop :=
  ∀ (θ₂ ζ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
  ∀ (C E A₀ : ℝ), 0 < C → 0 < E → 0 < A₀ →
  ∀ (η ψ : ℝ → ℝ), KcThm26.IsBump η → KcThm26.IsCutoff ψ →
  ∀ k : ℕ, 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ → (E + 17 * A₀ + 4 * C + 5) + 2 ≤ B₀ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
  KcThm26.HypP N A₀ (E + 17 * A₀ + 4 * C + 5) (lam 1) →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ α β α' β' : ℕ → ℂ, KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β →
    KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α' β' →
    KcThm114.MPlus N A₀ (E + 17 * A₀ + 4 * C + 5) M₁ α →
    KcThm114.MPlus N A₀ (E + 17 * A₀ + 4 * C + 5) M₁ α' →
  ∀ h₁ h₂ : ℕ → ℂ, (∀ x, ‖h₁ x‖ ≤ 1) → (∀ x, ‖h₂ x‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (KcThm26.AY N k lam Y).Nonempty →
    ‖QmajY2 N k lam η ψ A₀ (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) h₁ h₂ α β α' β' Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

end KcSec10.MajW

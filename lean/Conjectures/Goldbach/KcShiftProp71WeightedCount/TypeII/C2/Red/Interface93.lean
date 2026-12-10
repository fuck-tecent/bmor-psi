import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface

/-! Block 2 of the minor-arc reduction, split in two (KSH, 2026-12-09):

* `Lem93ShiftAbsStmt` (owner KSC2B): Lemma 9.3 at the shift with the weight `h`, in the form of
  `lemma93_dyadic_sum_bound` of KcTargetThm26BilinearV2/Minor/Red/Lemma93.lean: the error of the
  dyadic decomposition is `30 k (J² + J (8L + 6)) e^(-λ₁)` times the absolute primitive sum.
* `SabsPrimStmt` (owner H1): the absolute primitive sum is `O(V² M₁ M₂ Y L^(4C + 3A₀ + 8))`.

Together they give `Lem93ShiftStmt` of Interface.lean, since `e^(-λ₁) ≤ L^(-B0par)`. -/

namespace KcShiftTII
namespace C2Red

open Classical

/-- The absolute primitive sum (the terms of `SminPrim` with absolute values). -/
noncomputable def SabsPrim (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℝ :=
  ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0

/-- Block 2a: Lemma 9.3 at the shift with the weight `h`, error in terms of `SabsPrim`. -/
def Lem93ShiftAbsStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β

/-- Block 2b: the absolute primitive sum. -/
def SabsPrimStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)

end C2Red
end KcShiftTII

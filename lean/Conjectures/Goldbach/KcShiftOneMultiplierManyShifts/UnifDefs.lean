import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Stmts
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface93
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs

/-!
# Uniform-in-shift (`0 < |N| ≤ (log x)^β`) sharp definitions and block statements

Extends `KcShiftSharp` to statements uniform in nonzero shifts `N : ℤ` satisfying
`(N.natAbs : ℝ) ≤ (Real.log x) ^ β` for fixed `0 < β < 1`.
-/

namespace KcShiftUnif

open Finset Complex Filter KcShiftTII KcShiftP71 KcShiftSharp

section Defs

open Classical

/-- Sharp parameter conditions with shift-growth exponent `β ∈ (0, min 1 ζ)` and `3/2 ≤ F`
(so `2 * A₀ + 2 ≥ 7 > 5` absorbs `|N|^5 ≤ L^5` in the major-arc estimate). -/
def ParamHypU (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ) : Prop :=
  ParamHypS θ₂ ζ ι ϱ δ C E ζβ k ∧ 0 < β ∧ β < 1 ∧ β < ζ ∧ 3 / 2 ≤ Fpar C E ζ ζβ

/-- Uniform Proposition 7.1 sharp parameter hypotheses (non-trivial regime `3/2 - C - E/2 < 1`). -/
def Hyp71U (β θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : Prop :=
  Hyp71S θ₂ ζ ι ϱ C E k ∧ 0 < β ∧ β < 1 ∧ β < ζ ∧ 1 / 2 < ζ ∧
    3 / 2 ≤ E + 4 * C - 2 * ζ ∧ 3 / 2 - C - E / 2 < 1

/-- Uniform-in-`N` Section 3.1 Cauchy-Schwarz with density `ς`. -/
def SquareSigmaUStmt : Prop :=
  ∀ (β θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < β → β < 1 →
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * βc n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς

/-- Uniform-in-`N` Proposition 3.3 (major arcs). -/
def Prop33hUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
    CondMStar x N (A0parS C E ζ ζβ ι ϱ k) (A1parS C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖QmajY x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Uniform-in-`N` excision of non-coprime terms. -/
def ExciseShiftUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
        C2Red.SminPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Uniform-in-`N` dyadic decomposition of `SminPrim`. -/
def Lem93ShiftUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖C2Red.SminPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ C2Red.DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            C2Red.pairTD x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Uniform-in-`N` bad-state removal `(G1#)`. -/
def MinBadShiftUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  let A₀ := A0parS C E ζ ζβ ι ϱ k
  ∀ lam : ℕ → ℝ, Family x k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ α βc : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖βc n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let pairT : ℂ := ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
      ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ α βc u) * KT x N k lam η ψ A₀ h J D Y u u' *
          fD x ζ a b c₂ d₂ α βc u'
    let pairA : ℂ := ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
      ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ α βc u) * KAS x N k lam η ψ A₀ h J D Y g u u' *
          fD x ζ a b c₂ d₂ α βc u'
    ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

/-- Uniform-in-`N` base-point transfer `(G1#)`. -/
def MinTransferShiftUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  let A₀ := A0parS C E ζ ζβ ι ϱ k
  let Eacc := Fpar C E ζ ζβ
  ∀ lam : ℕ → ℝ, Family x k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖MRS x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ r‖ ≤ Msup) →
      ‖TRS x N k lam η ψ A₀ h J R D Y M₁ M₂ / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        C' * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc))

/-- Uniform-in-`N` sharp model contraction (valid for all `N ≠ 0` without even a size cap on `N`). -/
def MinContrShiftUStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 1 ≤ k →
    2 * t < ι * (k : ℝ) → t + ϱ < ι * (k : ℝ) →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  let c := 1 + 3 * A₀ + 2 * (k : ℝ)
  ∀ lam : ℕ → ℝ, Family x k lam (200 * (2 * t + 2 * c + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ Wpar (Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖MRS x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀)

/-- Uniform-in-`N` Proposition 3.4 (minor arcs). -/
def Prop34hUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Uniform-in-`N` Theorem 2.3 with weights `h` and density `ς`. -/
def Thm23hSigmaUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
    CondMStar x N (A0parS C E ζ ζβ ι ϱ k) (A1parS C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * βc n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

/-- Uniform-in-`N` Corollary 6.2 with density `ς`. -/
def Cor62SigmaUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ lam : ℕ → ℝ, Family x k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ βc : ℕ → ℂ, (∀ n, ‖βc n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → βc n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          βc n * (1 / (Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
                u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

/-- Uniform-in-`N` Type II part of Proposition 7.1. -/
def TypeIIPartUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ), Hyp71U β θ₂ ζ ι ϱ C E k →
    max (1 / 2) (max θ₂ ζ) < ζ' → ζ' < 1 → 3 / 2 ≤ E + 4 * C - 2 * ζ' →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B071S θ₂ ζ ι ϱ C E k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (F71 x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

/-- Uniform-in-`N` Type I main-term block `B5`. -/
def B5UStmt : Prop :=
  ∀ β ζ' : ℝ, 0 < β → β < 1 → 0 < ζ' → ζ' < 1 → ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ a : ℕ, 1 ≤ a → Nat.Coprime a N.natAbs →
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ ζ')) →
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
    |KcShiftP71.TypeI.VaZ (Real.exp (Real.log x ^ ζ')) N a *
        KcShiftP71.TypeI.Bp (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) n - Sa N a| ≤
      C * Real.log x ^ (-A)

/-- Uniform-in-`N` Type I part of Proposition 7.1. -/
def TypeIPartUStmt : Prop :=
  ∀ (β θ₂ ζ' : ℝ) (k : ℕ), 0 < β → β < 1 → β < ζ' →
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (F71 x N k lam W u v) -
        T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (F71 x N k lam W u v) -
        (1 / Vmass71 k lam) * main71 x N k lam W u v| ≤ C₀ * x * Real.log x ^ (-A)

/-- Uniform-in-`N` LHS prime-power trimming. -/
def LhsUStmt : Prop :=
  ∀ (β θ₂ ζ' : ℝ) (k : ℕ), 0 < β → β < 1 →
    0 < θ₂ → θ₂ < ζ' → ζ' < 1 → 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |Vmass71 k lam * (∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt n * Rz (Real.exp (Real.log x ^ ζ')) n *
          F71 x N k lam W u v n) - lhs71 x N k lam W u v| ≤ x ^ (2 / 3 : ℝ)

/-- Uniform-in-`N` sharp Proposition 7.1 (non-trivial regime). -/
def Prop71UStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ C E : ℝ) (k : ℕ), Hyp71U β θ₂ ζ ι ϱ C E k →
  let B₀ := B071S θ₂ ζ ι ϱ C E k
  ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ L ^ β →
  ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ →
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
  ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
  ∀ u v : ℕ → ℝ, (∀ a ∈ Aset71 k lam, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
    |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤
      C₀ * (Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))

/-- Uniform-in-`N` sharp Corollary 7.3 (sum over multipliers). -/
def Cor73UStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ C E : ℝ) (k : ℕ), Hyp71U β θ₂ ζ ι ϱ C E k →
  let B₀ := B071S θ₂ ζ ι ϱ C E k
  ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x
  let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) =>
    ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧
            (p : ℤ) - N = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ L ^ β →
  ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ →
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
  ∀ u v : ℕ → ℝ, (∀ a ∈ Aset71 k lam, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
    ∑ a ∈ Aset71 k lam, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤
      C₀ * (Scl71 k lam * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))

end Defs

/-! ## Elementary asymptotic helpers for `|N| ≤ L^β` -/

lemma ev_mul_rpow_beta_add_one_le {β α c : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, c * (L ^ β + 1) ≤ L ^ α := by
  have hdiff : 0 < α - β := sub_pos.mpr hβα
  have h1 := (tendsto_rpow_atTop hdiff).eventually_ge_atTop (2 * c)
  filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  have hLb1 : 1 ≤ L ^ β := Real.one_le_rpow hL1 hβ0.le
  have hLba : L ^ (α - β) * L ^ β = L ^ α := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have h2 : 2 * c * L ^ β ≤ L ^ α := by
    rw [← hLba]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  nlinarith

/-- Uniform-in-`N` version of `KcShiftTII.HA.x_large` for `(N.natAbs : ℝ) ≤ (Real.log x)^β`. -/
lemma x_large_unif {β θ₂ ζ : ℝ} {k : ℕ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hθ : 0 < θ₂) (hθ1 : θ₂ < 1) (hθζ : θ₂ < ζ) (hk : 1 ≤ k) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      0 < x ∧ Real.exp 20 ≤ Real.log x ∧ 2 * (Real.log x ^ β + 1) ≤ Real.log x ∧
      4 * Real.log x ^ θ₂ ≤ Real.log x ^ ζ ∧ 32 * (k : ℝ) * Real.log x ^ θ₂ ≤ Real.log x ∧
      ∀ N : ℤ, (N.natAbs : ℝ) ≤ Real.log x ^ β →
        2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := by
  obtain ⟨x₁, hx₁3, hx₁⟩ := KcShiftTII.HA.x_large (ζ := ζ) (k := k) (1 : ℤ) hθ hθ1 hθζ hk
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.mp
    (ev_mul_rpow_beta_add_one_le (α := 1) (c := 2) hβ0 hβ1 (by norm_num))
  refine ⟨max x₁ (Real.exp L₂), le_trans hx₁3 (le_max_left _ _), fun x hx => ?_⟩
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp L₂ ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx0, hL20, -, h4θ, h32k⟩ := hx₁ x hxx₁
  have hLL₂ : L₂ ≤ Real.log x := by
    rw [← Real.log_exp L₂]; exact Real.log_le_log (Real.exp_pos _) hxe
  have h2b : 2 * (Real.log x ^ β + 1) ≤ Real.log x := by
    simpa [Real.rpow_one] using hL₂ (Real.log x) hLL₂
  exact ⟨hx0, hL20, h2b, h4θ, h32k, fun N hN => by linarith⟩

/-- Uniform upper bound on `Ser N` in terms of `|N|`: `|Ser N| ≤ 4 * (N.natAbs : ℝ) + 4`
(and tighter `2 * (2 * N.natAbs.primeFactors.card + 2) ≤ 4 * (N.natAbs : ℝ) + 4`). -/
lemma ser_nonneg (N : ℤ) : 0 ≤ Ser N := by
  unfold Ser
  have hC2 : 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    apply tprod_nonneg
    intro p
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    · exact zero_le_one
  have hprod : 0 ≤ ∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  positivity

private lemma prod_ratio_finset_le : ∀ (n : ℕ) (S : Finset ℕ) (m : ℕ),
    1 ≤ m → S.card = n → (∀ p ∈ S, m + 2 ≤ p) →
    (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ ((n : ℝ) + (m : ℝ)) / (m : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro S m hm hcard _
    rw [Finset.card_eq_zero.mp hcard, Finset.prod_empty]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Nat.cast_zero, zero_add, div_self hmpos.ne']
  | succ k ih =>
    intro S m hm hcard hall
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S id hne
    have hp₀_ge : m + 2 ≤ p₀ := hall p₀ hp₀
    have hrest_card : (S.erase p₀).card = k := by
      rw [Finset.card_erase_of_mem hp₀, hcard]; omega
    have hrest_ge : ∀ p ∈ S.erase p₀, (m + 1) + 2 ≤ p := by
      intro p hp
      have hpS := Finset.mem_of_mem_erase hp
      have hne' := Finset.ne_of_mem_erase hp
      have hle : p₀ ≤ p := hmin p hpS
      omega
    have hih := ih (S.erase p₀) (m + 1) (by omega) hrest_card hrest_ge
    rw [← Finset.mul_prod_erase S _ hp₀]
    have hp₀R : ((m : ℝ) + 2) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_ge
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hfirst : ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - 2) ≤ ((m : ℝ) + 1) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hmpos]
      nlinarith
    have hrest_nn : 0 ≤ ∏ p ∈ S.erase p₀, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hrest_ge p hp; omega)
      exact div_nonneg (by linarith) (by linarith)
    calc ((p₀ : ℝ) - 1) / ((p₀ : ℝ) - 2) * ∏ p ∈ S.erase p₀, ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ (((m : ℝ) + 1) / (m : ℝ)) * (((k : ℝ) + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul hfirst hih hrest_nn (by positivity)
      _ = (((k + 1 : ℕ) : ℝ) + (m : ℝ)) / (m : ℝ) := by
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hmpos.ne', hm1]
          ring

/-- Uniform upper bound `Ser N ≤ 2 * (N.natAbs : ℝ) + 2` (in fact `2 * (ω(N) + 1)`). -/
lemma ser_le_linear (N : ℤ) : Ser N ≤ 2 * (N.natAbs : ℝ) + 2 := by
  unfold Ser
  have hC2_le : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
    have hprod_le : ∀ s : Finset ℕ,
        (∏ p ∈ s, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) ≤ 1 := fun s =>
      Finset.prod_le_one₀ (fun p _ => by
        split_ifs with h
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
          have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
          have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
          linarith
        · exact zero_le_one)
        (fun p _ => by
        split_ifs with h
        · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith
        · exact le_rfl)
    by_cases hm : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1)
    · exact le_of_tendsto hm.hasProd (Filter.Eventually.of_forall hprod_le)
    · rw [tprod_eq_one_of_not_multipliable hm]
  set S_odd := N.natAbs.primeFactors.filter (fun p => 2 < p)
  have hprod_eq : (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
      ∏ p ∈ S_odd, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [Finset.prod_filter]
  have hSodd_le : (∏ p ∈ S_odd, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (S_odd.card : ℝ) + 1 := by
    have h := prod_ratio_finset_le S_odd.card S_odd 1 le_rfl rfl (fun p hp => by
      have := (Finset.mem_filter.mp hp).2; omega)
    simpa only [Nat.cast_one, div_one] using h
  have hcard_le : S_odd.card ≤ N.natAbs := by
    by_cases h0 : N.natAbs = 0
    · simp [S_odd, h0]
    · have hsub : S_odd ⊆ Finset.Icc 1 N.natAbs := by
        intro p hp
        have hp1 := (Finset.mem_filter.mp hp).1
        have hpr := Nat.prime_of_mem_primeFactors hp1
        have hdvd := Nat.dvd_of_mem_primeFactors hp1
        exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hprod_nn : 0 ≤ ∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    refine Finset.prod_nonneg fun p _ => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  have hprod_bd : (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
      (N.natAbs : ℝ) + 1 := by
    rw [hprod_eq]
    have hcr : (S_odd.card : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hcard_le
    linarith
  calc 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
      ≤ 2 * 1 * ((N.natAbs : ℝ) + 1) :=
        mul_le_mul (by linarith) hprod_bd hprod_nn (by norm_num)
    _ = 2 * (N.natAbs : ℝ) + 2 := by ring

end KcShiftUnif

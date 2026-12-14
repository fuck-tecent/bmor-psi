import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Definitions and parameter facts for Corollary 12.7

Generalizes the regular-shift parameter package of `KcShiftReg` from `|N| ≤ x^θ` (`θ < 1/2`)
and fixed `ζβ = ζ` to the full Corollary 12.7 regime:
- `0 < δ ≤ 1/2`, `0 < ε₁ ≤ δ`, `ζβ ∈ {0, ζ}`,
- `|N| ≤ x^(3/5)`, `M₁ ≥ x^δ`, `M₂ ≥ max (x^δ) (|N| * x^ε₁)`,
- `F = E + 4 * C - ζ - ζβ > 0`, `ι * k > 2 * F + ϱ`,
- `cs = ε₁^3 / 4800`, `B₀ = max (max (12 * (2kι + E + 4C + 3A₀ + 3)) (10 * (c₀ + t + 2))) ((6D₁ + 3k + 4) / cs)`.
-/

namespace KcShiftCor127

open Finset Complex Filter KcShiftTII KcShiftP71 KcShiftSharp KcShiftReg

section Defs

open Classical

noncomputable def Fpar127 (C E ζ ζβ : ℝ) : ℝ := E + 4 * C - ζ - ζβ

noncomputable def tpar127 (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  Fpar127 C E ζ ζβ + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar127 C E ζ ζβ))

noncomputable def A0127 (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  A0R (tpar127 C E ζ ζβ ι ϱ k)

noncomputable def c0127 (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  c0R (tpar127 C E ζ ζβ ι ϱ k) k

noncomputable def Es127 (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  EsR E (tpar127 C E ζ ζβ ι ϱ k)

noncomputable def D1127 (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  D1R C E (tpar127 C E ζ ζβ ι ϱ k)

noncomputable def cs127 (ε₁ : ℝ) : ℝ := ε₁ ^ 3 / 4800

noncomputable def B0127 (C E ζ ζβ ι ϱ ε₁ : ℝ) (k : ℕ) : ℝ :=
  max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0127 C E ζ ζβ ι ϱ k + 3))
    (10 * (c0127 C E ζ ζβ ι ϱ k + tpar127 C E ζ ζβ ι ϱ k + 2)))
    ((6 * D1127 C E ζ ζβ ι ϱ k + 3 * (k : ℝ) + 4) / cs127 ε₁)

/-- Parameter hypothesis of Corollary 12.7. -/
def ParamHyp127 (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 5 / 6 ≤ ζ ∧
  0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
  0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ 0 < E ∧
  0 < ε₁ ∧ ε₁ ≤ δ ∧
  (ζβ = 0 ∨ ζβ = ζ) ∧
  0 < Fpar127 C E ζ ζβ ∧ 1 ≤ k ∧
  2 * Fpar127 C E ζ ζβ + ϱ < ι * (k : ℝ)

/-- Admissible Type II data for Corollary 12.7 (`|N| ≤ x^(3/5)`, `M₁ ≥ x^δ`,
`M₂ ≥ max (x^δ) (|N| * x^ε₁)`, optional roughness `ζβ ∈ {0, ζ}` on `β`). -/
def TIIData127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ δ ε₁ θ₂ C ζ ζβ : ℝ)
    (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  Family x k lam B₀ θ₂ ∧
  x ^ δ ≤ (M₁ : ℝ) ∧ max (x ^ δ) ((N.natAbs : ℝ) * x ^ ε₁) ≤ (M₂ : ℝ) ∧
  x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
  M₁ ≤ a ∧ a ≤ b ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 2 * M₂ ∧
  (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
  (∀ m, ¬ (M₁ < m ∧ m ≤ 2 * M₁ ∧ (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N.natAbs) → α m = 0) ∧
  (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
    (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0)

/-! ## Block statements for Corollary 12.7 -/

def Square127Stmt : Prop :=
  ∀ (θ₂ ζ δ ε₁ C ζβ B₀ : ℝ) (k : ℕ),
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < ε₁ → ε₁ ≤ δ →
    0 < C → (ζβ = 0 ∨ ζβ = ζ) → 2 ≤ B₀ → 1 ≤ k →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData127 x N k lam B₀ δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AYR x N k lam (2 ^ j)).Nonempty →
      QYR x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς

def Prop33_127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStarR x N (A0127 C E ζ ζβ ι ϱ k)
      (Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖QmajYR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def Excise127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrimR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def L93Sabs127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖SminPrimR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ C2Red.DyadicR x ι lam Y,
        ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def SDSum127Stmt : Prop :=
  ∀ (θ₂ ι ϱ B₀ : ℝ) (k : ℕ),
    0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ → 36 ≤ B₀ → 1 ≤ k →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ C2Red.DyadicR x ι lam Y,
      (kappaJR x N k lam (Jpar x ι) * ((CsetDR x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
        (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C'

def MinBad127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ‖pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β D -
        pairADSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
      C₀ * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

def MinTransfer127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Msup : ℝ, 0 ≤ Msup →
    (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖MRSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
          (Wpar (Rpar x ϱ) D Y) s t₀ r‖ ≤ Msup) →
    ‖TRSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ /
        (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
      C₀ * (Msup + Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ))

def MinContr127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖MRSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
        (Wpar (Rpar x ϱ) D Y) s t₀ r‖ ≤
      C₀ * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ)

def Prop34_127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
    ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C₀ * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def Thm23_127Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStarR x N (A0127 C E ζ ζβ ι ϱ k)
      (Es127 C E ζ ζβ ι ϱ k + 10 * A0127 C E ζ ζβ ι ϱ k + 4 * C + 10) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GhR x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

def Cor127SigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ) (k : ℕ), ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
    ¬ badShift x ζ (A0127 C E ζ ζβ ι ϱ k) N.natAbs →
  ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
  ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → max (x ^ δ) ((N.natAbs : ℝ) * x ^ ε₁) ≤ (M₂ : ℝ) →
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
  ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
  ∀ ua va : ℕ → ℝ, (∀ a' ∈ Aset71R N k lam, 0 < ua a' ∧ ua a' ≤ va a' ∧ va a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc u v,
      (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        β n * (1 / (Vmass71R N k lam : ℂ)) *
        ∑ a' ∈ (Aset71R N k lam).filter (fun a' =>
          0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
          ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'),
          c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

end Defs

section Lemmas

open Classical

lemma paramHyp127_facts {θ₂ ζ ι ϱ δ C E ε₁ ζβ : ℝ} {k : ℕ}
    (h : ParamHyp127 θ₂ ζ ι ϱ δ C E ε₁ ζβ k) :
    let F := Fpar127 C E ζ ζβ
    let t := tpar127 C E ζ ζβ ι ϱ k
    let A₀ := A0127 C E ζ ζβ ι ϱ k
    let c₀ := c0127 C E ζ ζβ ι ϱ k
    let Es := Es127 C E ζ ζβ ι ϱ k
    let D₁ := D1127 C E ζ ζβ ι ϱ k
    let cs := cs127 ε₁
    let B₀ := B0127 C E ζ ζβ ι ϱ ε₁ k
    F < t ∧ 2 * t < ι * (k : ℝ) ∧ t + ϱ < ι * (k : ℝ) ∧
    0 < cs ∧ cs ≤ 1 / 38400 ∧
    1 < A₀ ∧ 0 < Es ∧ 0 < D₁ ∧
    36 ≤ B₀ ∧
    50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3) ≤ B₀ ∧
    200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20) ≤ B₀ ∧
    12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ ∧
    10 * (c₀ + t + 2) ≤ B₀ ∧
    (6 * D₁ + 3 * (k : ℝ) + 4) / cs ≤ B₀ := by
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, hζ1, hζ56, hι0, hθιϱ, hϱ1, hδ0, hδ1, hC, hE,
    hε10, hε1δ, _hζβ, hF, hk, hιk⟩ := h
  intro F t A₀ c₀ Es D₁ cs B₀
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε1h : ε₁ ≤ 1 / 2 := hε1δ.trans hδ1
  have hcs_pos : 0 < cs := by dsimp only [cs, cs127]; positivity
  have hcs_le : cs ≤ 1 / 38400 := by
    dsimp only [cs, cs127]
    have hpow : ε₁ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hε10.le hε1h 3
    linarith only [hpow]
  have hgap : 0 < (1 / 2) * (ι * (k : ℝ) - ϱ) - F := by linarith only [hιk]
  have hmin_pos : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) :=
    lt_min zero_lt_one (by linarith only [hgap])
  have hmin_le : min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) ≤
      (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F) := min_le_right _ _
  have hFt : F < t := by dsimp only [t, tpar127, F]; linarith only [hmin_pos]
  have hϱ0 : 0 < ϱ := by linarith only [hθ₂0, hι0, hθιϱ]
  have ht_lt_half : t < (1 / 2) * (ι * (k : ℝ) - ϱ) := by
    dsimp only [t, tpar127, F]; linarith only [hmin_le, hgap]
  have h2t : 2 * t < ι * (k : ℝ) := by linarith only [ht_lt_half, hϱ0]
  have htϱ : t + ϱ < ι * (k : ℝ) := by linarith only [ht_lt_half, hιk, hF]
  have ht_pos : 0 < t := lt_trans hF hFt
  have hA0_gt1 : 1 < A₀ := by dsimp only [A₀, A0127, A0R, t]; linarith only [ht_pos]
  have hEs_pos : 0 < Es := by
    have hA0' : 1 < A0R (tpar127 C E ζ ζβ ι ϱ k) := hA0_gt1
    dsimp only [Es, Es127, EsR]; linarith only [hE, hA0']
  have hD1_pos : 0 < D₁ := by
    have hA0' : 1 < A0R (tpar127 C E ζ ζβ ι ϱ k) := hA0_gt1
    have hEs' : 0 < EsR E (tpar127 C E ζ ζβ ι ϱ k) := hEs_pos
    dsimp only [D₁, D1127, D1R]; linarith only [hEs', hA0', hC]
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀ :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 10 * (c₀ + t + 2) ≤ B₀ :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : (6 * D₁ + 3 * (k : ℝ) + 4) / cs ≤ B₀ := le_max_right _ _
  have hι1 : ι < 1 := by linarith only [hθ₂0, hθιϱ, hϱ1]
  have hϱ1' : ϱ < 1 := by linarith only [hθ₂0, hϱ1]
  have h2kι : 2 * (k : ℝ) * ι ≤ 2 * (k : ℝ) := by nlinarith only [hk1, hι1]
  have hkϱι : (k : ℝ) * (ϱ + ι) ≤ 2 * (k : ℝ) := by nlinarith only [hk1, hι1, hϱ1']
  have h6D1 : 6 * D₁ = 3 * E + 33 * A₀ + 12 * C + 12 := by
    dsimp only [D₁, D1127, D1R, EsR, A₀, A0127]; ring
  have hnum_ge : 2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3 ≤ 6 * D₁ + 3 * (k : ℝ) + 4 := by
    linarith only [h6D1, h2kι, hE, hC, hA0_gt1, hk1]
  have hnum_pos : 0 < 2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3 := by
    have hki0 : 0 < 2 * (k : ℝ) * ι := by positivity
    linarith only [hki0, hE, hC, hA0_gt1]
  have hB50 : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3) ≤ B₀ := by
    have h1 : 50 * cs ≤ 1 := by linarith only [hcs_le]
    have h2 : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3) ≤
        (6 * D₁ + 3 * (k : ℝ) + 4) / cs := by
      rw [le_div_iff₀ hcs_pos]
      nlinarith only [h1, hnum_ge, hnum_pos, hcs_pos]
    exact h2.trans hB3
  have hB200 : 200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) +
      20 * A₀ + 20) ≤ B₀ := by
    have htA : t < A₀ := by dsimp only [A₀, A0127, A0R, t]; linarith
    have hlin : 2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20 ≤
        2 * (6 * D₁ + 3 * (k : ℝ) + 4) := by
      linarith only [h6D1, htA, hkϱι, hE, hC, hA0_gt1, hk1]
    have hlin0 : 0 < 2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) +
        20 * A₀ + 20 := by
      have : 0 ≤ (k : ℝ) * (ϱ + ι) := by positivity
      linarith only [ht_pos, hA0_gt1, hk1, this]
    have h1 : 400 * cs ≤ 1 := by linarith only [hcs_le]
    have h2 : 200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) +
        20 * A₀ + 20) ≤ (6 * D₁ + 3 * (k : ℝ) + 4) / cs := by
      rw [le_div_iff₀ hcs_pos]
      nlinarith only [h1, hlin, hlin0, hcs_pos]
    exact h2.trans hB3
  have hB36 : 36 ≤ B₀ := by
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith only [hB1, hE, hC, hA0_gt1, this]
  exact ⟨hFt, h2t, htϱ, hcs_pos, hcs_le, hA0_gt1, hEs_pos, hD1_pos, hB36, hB50, hB200,
    hB1, hB2, hB3⟩

lemma x_large_127 {δ ε₁ θ₂ ζ : ℝ} {k : ℕ} (hδ0 : 0 < δ) (hε10 : 0 < ε₁)
    (_hθ₂0 : 0 < θ₂) (hθ₂1 : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (_hk : 1 ≤ k) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let L := Real.log x
      Real.exp 20 ≤ L ∧ 30 ≤ L ∧ 2 * ((k : ℝ) + 1) * L ^ θ₂ ≤ L ^ ζ ∧
      2 * (k : ℝ) * L ^ θ₂ ≤ L / 10 ∧
      Real.exp (3 * (k : ℝ) * L ^ θ₂) ≤ x ^ (δ / 4) ∧
      x ^ (3 / 5 : ℝ) ≤ x / 100 ∧
      250 ≤ x ^ ε₁ := by
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, Real.exp 20 ≤ L ∧ 30 ≤ L :=
    (Filter.eventually_ge_atTop (Real.exp 20)).and (Filter.eventually_ge_atTop 30)
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 2 * ((k : ℝ) + 1) * L ^ θ₂ ≤ L ^ ζ := by
    have h := (tendsto_rpow_atTop (sub_pos.mpr hθ₂ζ)).eventually
      (Filter.eventually_ge_atTop (2 * ((k : ℝ) + 1)))
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hsplit : L ^ ζ = L ^ θ₂ * L ^ (ζ - θ₂) := by rw [← Real.rpow_add hL0]; congr 1; ring
    rw [hsplit, mul_comm (L ^ θ₂)]
    exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 2 * (k : ℝ) * L ^ θ₂ ≤ L / 10 := by
    have hsub : 0 < 1 - θ₂ := by linarith
    have h := (tendsto_rpow_atTop hsub).eventually (Filter.eventually_ge_atTop (20 * (k : ℝ)))
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hsplit : L = L ^ θ₂ * L ^ (1 - θ₂) := by
      conv_lhs => rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le θ₂)
    rw [mul_comm (L ^ (1 - θ₂)) (L ^ θ₂), ← hsplit] at hmul
    linarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, 3 * (k : ℝ) * L ^ θ₂ ≤ (δ / 4) * L := by
    have hsub : 0 < 1 - θ₂ := by linarith
    have hd0 : 0 < δ / 4 := by positivity
    have h := (tendsto_rpow_atTop hsub).eventually
      (Filter.eventually_ge_atTop (3 * (k : ℝ) / (δ / 4)))
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith
    have hsplit : L = L ^ θ₂ * L ^ (1 - θ₂) := by
      conv_lhs => rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]; congr 1; ring
    have hL' : 3 * (k : ℝ) ≤ (δ / 4) * L ^ (1 - θ₂) := by
      have := (div_le_iff₀ hd0).mp hL; linarith
    have hmul := mul_le_mul_of_nonneg_right hL' (Real.rpow_nonneg hL0.le θ₂)
    calc 3 * (k : ℝ) * L ^ θ₂ ≤ (δ / 4) * L ^ (1 - θ₂) * L ^ θ₂ := hmul
      _ = (δ / 4) * (L ^ θ₂ * L ^ (1 - θ₂)) := by ring
      _ = (δ / 4) * L := by rw [← hsplit]
  have h5 : ∀ᶠ L : ℝ in Filter.atTop, Real.log 100 ≤ (2 / 5 : ℝ) * L := by
    filter_upwards [Filter.eventually_ge_atTop (Real.log 100 / (2 / 5 : ℝ))] with L hL
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 / 5)).mp hL; linarith
  have h6 : ∀ᶠ L : ℝ in Filter.atTop, Real.log 250 ≤ ε₁ * L := by
    filter_upwards [Filter.eventually_ge_atTop (Real.log 250 / ε₁)] with L hL
    have := (div_le_iff₀ hε10).mp hL; linarith
  have hev := Real.tendsto_log_atTop.eventually
    (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨max 3 x₁, le_max_left _ _, ?_⟩
  intro x hx
  have hx1 : x₁ ≤ x := (le_max_right _ _).trans hx
  obtain ⟨⟨⟨he20, h30⟩, hζ, h10, hdel, h100, h250⟩, hx3⟩ := hx₁ x hx1
  have hxpos : 0 < x := by linarith
  refine ⟨he20, h30, hζ, h10, ?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100), mul_comm]
    calc 100 * x ^ (3 / 5 : ℝ) = Real.exp (Real.log 100 + Real.log x * (3 / 5 : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hxpos]
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x := Real.exp_log hxpos
  · calc (250 : ℝ) = Real.exp (Real.log 250) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log x * ε₁) := Real.exp_le_exp.mpr (by linarith)
      _ = x ^ ε₁ := (Real.rpow_def_of_pos hxpos _).symm

end Lemmas

end KcShiftCor127

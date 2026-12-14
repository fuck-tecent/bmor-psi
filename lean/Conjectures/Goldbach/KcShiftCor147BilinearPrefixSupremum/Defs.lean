import Mathlib
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.Defs

/-!
# Generalized-δ definitions for `KcShiftCor147BilinearPrefixSupremum`

Extends `KcShift148.{RangesX, TIIDataX, MinorRangesX}` and the bilinear/minor-arc
statements from fixed `δ = 1 / 20` to arbitrary `0 < δ ≤ 39 / 100`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShiftCor147

open KcShiftTII KcShiftTII.C2Red KcShiftP71 KcShift148 KcShift148.Minor

open Classical

/-- Size-x ranges with arbitrary lower exponent `0 < δ ≤ 39 / 100` on `M₁`. -/
def RangesXd (δ x : ℝ) (N : ℤ) (M₁ M₂ a b c₂ d₂ : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250 ∧
    M₁ ≤ a ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ d₂ ≤ 2 * M₂

/-- Combined data of Theorem 14.4 with lower exponent `δ` on `M₁`. -/
def TIIDataXd (δ x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ C ζ ζβ : ℝ)
    (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  Family x k lam B₀ θ₂ ∧ RangesXd δ x N M₁ M₂ a b c₂ d₂ ∧ CoeffsX x N C ζ ζβ a b c₂ d₂ α β

/-- Scale hypotheses `MinorRangesXd` with lower exponent `δ` on `M₁`. -/
def MinorRangesXd (δ x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J M₁ M₂ Y D : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250 ∧
    1 ≤ Y ∧ (AYX x N k lam Y).Nonempty ∧
    1 ≤ D ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) ∧ D ≤ (4 * Y) ^ (2 * J)

/-- Major-arc bound `Prop33XdStmt` for arbitrary `0 < δ ≤ 39 / 100`. -/
def Prop33XdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMSharpX x N (A0par C E ζ ζβ ι ϱ k)
      ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁ α →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
      ‖QmajYX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
        C₃ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Minor-arc bound `Prop34XdStmt` for arbitrary `0 < δ ≤ 39 / 100`. -/
def Prop34XdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C₄ : ℝ, 0 < C₄ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
      ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
        C₄ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def ExciseXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
    ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrimRoughX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def Lem93AbsXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
    ‖SminPrimRoughX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrimX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β

def SabsPrimXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
    SabsPrimX x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β ≤
      C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)

def MinBadXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  let A₀ := A0par C E ζ ζβ ι ϱ k
  ∀ (lam : ℕ → ℝ), Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
  ∀ (M₁ M₂ a b c₂ d₂ Y D : ℕ), MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ (α β : ℕ → ℂ), (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let pairT := ∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam J : ℂ) *
      ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
        ∑ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          star (fD x ζ a b c₂ d₂ α β u) * KTX x N k lam η ψ A₀ h J D Y u u' *
            fD x ζ a b c₂ d₂ α β u'
    let pairA := ∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam J : ℂ) *
      ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
        ∑ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          star (fD x ζ a b c₂ d₂ α β u) * KAX x N k lam η ψ A₀ h J D Y g u u' *
            fD x ζ a b c₂ d₂ α β u'
    ‖pairT - pairA‖ ≤
      C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

def MinTransferXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ B₀ E : ℝ) (k : ℕ),
    0 < δ → δ ≤ 39 / 100 → MinorParamHyp θ₂ ζ ι ϱ → 2 ≤ B₀ → 1 ≤ k → 0 < E →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (A₀ : ℝ) (lam : ℕ → ℝ), 0 < A₀ → Family x k lam B₀ θ₂ →
  ∀ (M₁ M₂ Y D : ℕ), MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    let Wbox : ℤ := KcShiftTII.Wpar R D Y
    ∀ Mbound : ℝ, 0 ≤ Mbound →
      (∀ s t₀ r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ r → r < 1 →
        ‖MRX x N k lam η ψ A₀ h J R D Y M₁ M₂ Wbox s t₀ r‖ ≤ Mbound) →
      ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂ /
          (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        15 * Mbound + C' * Real.log x ^ (-(2 * (R : ℝ)) * E)

def MinContrXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ t E₀ : ℝ) (k : ℕ),
    0 < δ → δ ≤ 39 / 100 → MinorParamHyp θ₂ ζ ι ϱ → 0 < E₀ → E₀ < t →
    ι * (k : ℝ) > 2 * t + ϱ → 1 ≤ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (A₀ : ℝ) (lam : ℕ → ℝ), 0 < A₀ → t + 1 ≤ A₀ →
    Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ →
  ∀ (M₁ M₂ Y D : ℕ), MinorRangesXd δ x N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ s t₀ r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ r → r < 1 →
    let J := Jpar x ι
    let R := Rpar x ϱ
    let Wbox : ℤ := KcShiftTII.Wpar R D Y
    ‖MRX x N k lam η ψ A₀ h J R D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (R : ℝ)) * E₀)

/-- Safe bilinear estimate `Thm144SigmaXdStmt` for arbitrary `0 < δ ≤ 39 / 100`. -/
def Thm144SigmaXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataXd δ x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMSharpX x N (A0par C E ζ ζβ ι ϱ k)
      ((EsParX E (A0par C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁ α →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
    ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
        Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ ς) →
      ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          α m * β n * GhX x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

/-- Safe Perron-transferred bilinear estimate `Cor147SigmaXdStmt` for arbitrary `0 < δ ≤ 39 / 100`. -/
def Cor147SigmaXdStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), 0 < δ → δ ≤ 39 / 100 → ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x → ¬ badShift x ζ (A0par C E ζ ζβ ι ϱ k) N.natAbs →
  ∀ (lam : ℕ → ℝ), Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
  ∀ (M₁ M₂ : ℕ),
    x ^ δ ≤ (M₁ : ℝ) → x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ) →
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
    (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250 →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ ua va : ℕ → ℝ, (∀ a' ∈ AsetX x N k lam, 0 < ua a' ∧ ua a' ≤ va a' ∧ va a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς →
    (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ ς) →
    ‖∑ m ∈ Finset.Ioc a b,
      (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        β n * (1 / (VmassX x N k lam : ℂ)) *
          ∑ a' ∈ (AsetX x N k lam).filter (fun a' =>
            0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
            ua a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ va a'),
            c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

end KcShiftCor147

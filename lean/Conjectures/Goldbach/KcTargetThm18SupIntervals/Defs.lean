import Conjectures.Goldbach.KcTargetThm16Interval.Defs

/-!
Shared definitions and locked module interfaces for
`Conjectures.Goldbach.KcTargetThm18SupIntervals`.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace KcThm18

/-- Zero-free half-plane hypothesis of the frozen statement. -/
def ZeroFree : Prop :=
  ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- Weighted divisor sum matching `KcThm16.Gext` with multiplier weight `w : ℕ → ℂ`. -/
def GextW (N k : ℕ) (lam : ℕ → ℝ) (w : ℕ → ℂ) (c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (KcThm16.Vmass N k lam : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ u.toNat),
        w a * c (u.toNat / a)
  else 0

/-- Multiplier-dependent interval version of `GextW` at `p = m * n`, `x = N - m * n`. -/
def GextWInt (N k : ℕ) (lam : ℕ → ℝ) (u v : ℕ → ℕ) (ε : ℕ → ℝ)
    (c : ℕ → ℂ) (x : ℤ) (p : ℕ) : ℂ :=
  if 0 < x then
    (1 / (KcThm16.Vmass N k lam : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => KcThm16.InA N k lam a ∧ a ∣ x.toNat),
        if u a ≤ p ∧ p ≤ v a then (ε a : ℂ) * c (x.toNat / a) else 0
  else 0

/-- All-character rough-Moebius cancellation (discharged by `KcTargetLem109AllCharactersV2`),
uniform over all characters `χ mod (N * κ)` with `1 ≤ κ ≤ L ^ A₀`. -/
def CondMAll (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ →
    ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
      ∀ t : ℝ, |t| ≤ (Real.log (N : ℝ)) ^ A₁ →
        ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
          ‖∑ m ∈ Finset.Ioc u v, α m * χ (m : ZMod (N * κ)) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
            (M₁ : ℝ) * (Real.log (N : ℝ)) ^ (-A₁)

/-- Exact statement of `Conjectures.Goldbach.KcTargetLem109AllCharactersV2`. -/
def Lem109Stmt : Prop :=
  ∀ β₀ : ℝ, β₀ < 1 →
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (δ C₀ A₀ A₁ ζ : ℝ), 0 < δ → 0 < C₀ → 0 < A₀ → 0 < A₁ → 0 < ζ → ζ < 1 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
        ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
          ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ C₀ → 0 ≤ σ → σ ≤ 1 →
            ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)),
              ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
                ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                    ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                  ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (χ (m : ZMod (N * κ))) *
                    ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁)

/-- Weighted Proposition 10.3(i) interface exported by `WeightedBilinear.lean`. -/
def Prop103iWeightedStmt : Prop :=
  KcThm16.GRHHyp →
  ∀ (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ),
    0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    0 < δ → δ ≤ 1 / 2 →
    0 < C → 0 < E → 0 < E + 4 * C - 2 * ζ → 1 ≤ γ₀ →
    1 ≤ k → 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ) →
    (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ) →
    ∃ A₀ A₁ B₀ K : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₀ ∧ γ₀ + 1 ≤ 3 * A₀ ∧ 0 < K ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
          ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
            ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
              CondMAll N A₀ A₁ M₁ α →
              ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ ≤ 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * GextW N k lam w c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * KcThm16.varsigma N c

end KcThm18

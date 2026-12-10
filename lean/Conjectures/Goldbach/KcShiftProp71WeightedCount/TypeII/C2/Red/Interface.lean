import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-!
# Interface of the minor-arc reduction (prop34h_of_blocks), blocks 2 and 3

Block 2 (`Lem93ShiftStmt`): the dyadic decomposition of Lemma 9.3 / (5.2) at the shift with the
weight `h`: the primitive minor-arc sum `SminPrim` equals `Σ_D (V²/D) pairTD D` up to
`O(V² X Y L^(-E))`.  The endpoint vector is `fD` with `star ∘ α`, so that
`star (fD u) * KT u u' * fD u'` carries `α m * star (α r) * β n * star (β s)`.

Block 3 (`SDSumStmt`): the second half of (I.10.5): with
`s_D = κ_J #C_D / (D Y)`, `C_D` the products `c ≤ 8 D Y` of `J + 1` marks with `D Y M₁ ≤ c b`,
one has `Σ_D s_D^(1 - 1/(2R)) ≤ C` over the dyadic scales.
-/

namespace KcShiftTII
namespace C2Red

open Classical

/-- The dyadic scales `D = 2^r`, `exp(J λ₁)/2 ≤ D ≤ (4Y)^(2J)`. -/
noncomputable def DyadicR (x ι : ℝ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 2 ((4 * Y) ^ (2 * Jpar x ι)) + 1)).filter
    (fun r => Real.exp ((Jpar x ι : ℝ) * lam 1) / 2 ≤ ((2 ^ r : ℕ) : ℝ))

/-- `pairT` at the scale `D`, as in `MinBadShiftStmt`, with the endpoint vector of `star ∘ α`. -/
noncomputable def pairTD (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KT x N k lam η ψ A₀ h (Jpar x ι) D Y u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

/-- The primitive part of `Q^min_Y` (3.6), with rough `m, r` and the weight `h(a) conj(h(b))`. -/
noncomputable def SminPrim (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
      else 0

/-- Block 2: Lemma 9.3 at the shift with the weight `h`, summed over the dyadic scales. -/
def Lem93ShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Block 1 (owner KSC2R): (3.3) to (3.6) at the shift with the weight `h`: `Q_Y - Q^maj_Y` is
the primitive minor-arc sum up to `O(V² X Y L^(-E))`; to be proved from Lem32, Lem35, Lem36. -/
def ExciseShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- The products of `J + 1` marks counted in `s_D`. -/
noncomputable def CsetD (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCard x N k lam (J + 1) c ∧ D * Y * M₁ ≤ c * b)

/-- Block 3: the second half of (I.10.5) with Hölder's inequality over the scales. -/
def SDSumStmt : Prop :=
  ∀ (θ₂ ι ϱ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ DyadicR x ι lam Y,
      (kappaJ x N k lam (Jpar x ι) *
          ((CsetD x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C'

end C2Red
end KcShiftTII

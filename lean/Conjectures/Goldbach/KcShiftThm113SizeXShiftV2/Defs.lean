import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs

/-!
# Core definitions for `KcShiftProp148WeightedCountSizeX` (Proposition 14.8, size-x shifts)

Defines the size-x shift parameters (`B0parX`, `ParamHypX`, `RangesX`, `CoeffsX`),
the bad-shift predicate (`badShift`), the N-coprime mark sets (`markSetX`, `InAX`,
`AsetX`, `AYX`, `VmassX`), and the bilinear / major-arc / minor-arc objects (`GhX`,
`QYX`, `QmajYX`, `SminPrimX`) uniformly in `|N| <= X / 250`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShift148

open KcShiftTII KcShiftP71

open Classical

/-- The zero-defined exceptional shift predicate of Definition 12.1 / Lemma 14.6. -/
def badShift (x ζ A₀ : ℝ) (H : ℕ) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧
    (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧
      1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧
    ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ

/-- Mark set `P i` with exclusion of prime divisors of `|N|`, matching Proposition 14.8. -/
def markSetX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ =>
    Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs))

/-- Membership in `A` for the N-coprime mark sets `markSetX`. -/
def InAX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSetX x N k lam i)).card = 1)

/-- The multiplier set `Aset` of Proposition 14.8. -/
def AsetX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter (InAX x N k lam)

/-- The dyadic slice `A_Y = A ∩ [Y, 4Y]`. -/
def AYX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (InAX x N k lam)

/-- The total reciprocal weight `V = ∏_i ∑_{ℓ ∈ P_i} 1 / ℓ`. -/
def VmassX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSetX x N k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- Weighted cofactor sum `G^h_c(u)` over `AsetX`. -/
def GhX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (VmassX x N k lam : ℂ)) *
      ∑ a ∈ (AsetX x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a)
  else 0

/-- Smoothly weighted quadratic form `Q_Y` over `AYX`. -/
def QYX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (4 * (I₁.sup id) * (I₂.sup id) + N.natAbs),
    ‖∑ a ∈ AYX x N k lam Y, ∑ m ∈ I₁, ∑ n ∈ I₂,
      if ((m : ℤ) * (n : ℤ) - N = (a : ℤ) * (q : ℤ)) then
        ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n
      else 0‖ ^ 2

/-- Major-arc contribution `Q^maj_Y` over `AYX`. -/
def QmajYX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AYX x N k lam Y, ∑ b ∈ AYX x N k lam Y,
    ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        h a * star (h b) * α m * star (α r) * β n * star (β s) *
        Hmaj x N ψ A₀ Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b

/-- Minor-arc primitive sum `SminPrim` over `AYX`. -/
def SminPrimX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AYX x N k lam Y, ∑ b ∈ AYX x N k lam Y,
    if Nat.Coprime a b then
      ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Nat.Coprime a n ∧ Nat.Coprime b s ∧ Nat.Coprime m s ∧ Nat.Coprime r n then
          ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            h a * star (h b) * α m * star (α r) * β n * star (β s) *
            Hmin x N ψ A₀ Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b
        else 0
    else 0

/-- Sharp parameter `t` under `2 * F < ι * k ∧ F + ϱ < ι * k`. -/
def tparX (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  Fpar C E ζ ζβ + min 1 ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
    (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ))

/-- Sharp level exponent `A₀ = t + 1`. -/
def A0parX (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ := tparX C E ζ ζβ ι ϱ k + 1

/-- Parameters of Proposition 14.8 / Theorem 14.4 (sharp `(G1#)` regime). -/
def c0parX (k : ℕ) (A₀ : ℝ) : ℝ := 2 * (k : ℝ) + 3 * A₀ + 1

def EsParX (E A₀ : ℝ) : ℝ := E + 9 * A₀ + 1

def D1ParX (C E A₀ : ℝ) : ℝ := (EsParX E A₀ + 2 * A₀ + 4 * C + 3) / 2

def B0parX (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  let t := tparX C E ζ ζβ ι ϱ k
  let A₀ := A0parX C E ζ ζβ ι ϱ k
  let c₀ := c0parX k A₀
  let D₁ := D1ParX C E A₀
  max (max (50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3))
      (200 * (2 * t + 2 * c₀ + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)))
    (1000 * (8 * D₁ + 4 * (k : ℝ) + 5))

/-- Sharp parameter hypotheses for size-x bilinear estimate (`5/6 <= ζ < 1`, `δ = 1/20`,
`2 * F < ι * k ∧ F + ϱ < ι * k`). -/
def ParamHypX (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 5 / 6 ≤ ζ ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
    0 < C ∧ 0 < E ∧ (ζβ = 0 ∨ ζβ = ζ) ∧ 0 < Fpar C E ζ ζβ ∧ 1 ≤ k ∧
    (2 * Fpar C E ζ ζβ < ι * (k : ℝ) ∧ Fpar C E ζ ζβ + ϱ < ι * (k : ℝ))

/-- Size-x ranges: `M₁ >= x^(1/20)`, `M₂ >= x^(39/100)`, `x^(3/4) <= M₁ M₂ <= x`,
`|N| <= M₁ M₂ / 250`, `(a, b] ⊆ (M₁, 2 M₁]`, `(c₂, d₂] ⊆ (M₂, 2 M₂]`. -/
def RangesX (x : ℝ) (N : ℤ) (M₁ M₂ a b c₂ d₂ : ℕ) : Prop :=
  x ^ (1 / 20 : ℝ) ≤ (M₁ : ℝ) ∧ x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250 ∧
    M₁ ≤ a ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ d₂ ≤ 2 * M₂

/-- Coefficients for size-x shift: both `α` and `β` supported on integers coprime to `|N|`. -/
def CoeffsX (x : ℝ) (N : ℤ) (C ζ ζβ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N.natAbs) → α m = 0) ∧
    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0)

/-- Combined data of Theorem 14.4. -/
def TIIDataX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ C ζ ζβ : ℝ)
    (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  Family x k lam B₀ θ₂ ∧ RangesX x N M₁ M₂ a b c₂ d₂ ∧ CoeffsX x N C ζ ζβ a b c₂ d₂ α β

/-- Condition `M^#(α; N; A₀, A₁)` on moduli `Q = |N| * κ` (`1 <= κ <= L^A₀`) and `|t| <= x^3`. -/
def CondMSharpX (x : ℝ) (N : ℤ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (ξ : DirichletCharacter ℂ Q),
    (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ Real.log x ^ A₀ ∧ Q = N.natAbs * κ) →
    ∀ t : ℝ, |t| ≤ x ^ 3 → ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
      ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod Q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
        (M₁ : ℝ) * Real.log x ^ (-A₁)

/-- `Prop33XStmt`: major-arc bound uniformly for `|N| <= X / 250`. -/
def Prop33XStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C₃ : ℝ, 0 < C₃ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMSharpX x N (A0parX C E ζ ζβ ι ϱ k)
      ((EsParX E (A0parX C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁ α →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
      ‖QmajYX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
        C₃ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- `Prop34XStmt`: minor-arc bound uniformly for `|N| <= X / 250`. -/
def Prop34XStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C₄ : ℝ, 0 < C₄ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
      ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
        C₄ * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Safe bilinear estimate `Thm144SigmaXStmt` with `ς(c)` uniformly in `|N| <= X / 250`. -/
def Thm144SigmaXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMSharpX x N (A0parX C E ζ ζβ ι ϱ k)
      ((EsParX E (A0parX C E ζ ζβ ι ϱ k) + 2 * C + 2) / 2) M₁ α →
    ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
    ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
        Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2) ≤ ς) →
      ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * GhX x N k lam h c ((m : ℤ) * (n : ℤ) - N)‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

/-- Safe Perron-transferred bilinear estimate `Cor147SigmaXStmt` for regular size-x shifts. -/
def Cor147SigmaXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x → ¬ badShift x ζ (A0parX C E ζ ζβ ι ϱ k) N.natAbs →
  ∀ (lam : ℕ → ℝ), Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
  ∀ (M₁ M₂ : ℕ),
    x ^ (1 / 20 : ℝ) ≤ (M₁ : ℝ) → x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ) →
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

/-- Product of `m` distinct marks from each `markSetX i`. -/
def isProdCardX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (m c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSetX x N k lam i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

/-- Product of one mark from each `i ∈ U`. -/
def isProdOnX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (U : Finset (Fin k)) (n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ markSetX x N k lam i) ∧ n = ∏ i ∈ U, f i

/-- `κ_J` for `VmassX`. -/
def kappaJX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J : ℕ) : ℝ :=
  ((Nat.factorial (J + 1) : ℝ) ^ k) / (VmassX x N k lam ^ (J + 1))

end KcShift148

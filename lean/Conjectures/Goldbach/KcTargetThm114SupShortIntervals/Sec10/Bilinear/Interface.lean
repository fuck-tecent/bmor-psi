import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Interface

/-! Block (b) of the Section 10 cluster (owner KTb, frozen by KT): the bilinear sums of
Corollary 10.2, Proposition 10.3(ii), Lemma 10.9, Corollary 10.11(ii), Lemma 10.13 and
Lemma 10.19 of Karalis-Cleveland.

Conventions.
* `nuc N ζ m = ν(m) 1_{(m,N)=1}`: the Möbius function on the `ζ`-rough integers prime to `N`.
* `BilSum`: the sum of Corollary 10.11(ii), with one closed interval `I a` per multiplier
  (empty when `(I a).2 < (I a).1`); only the pairs with `m n < N` contribute (`G_c(u) = 0`
  for `u ≤ 0`).  A single interval `I` is the constant function.  `G_c` is that of the
  frozen statement of Theorem 2.6 (`a` runs over `Aset`, i.e. `InA` on `[1, N]`).
* `ς(c) ≤ sc` is `SigmaBd`, `ς*(c) ≤ sc` is `SigmaStarBd` (only `q ≤ N` is used).
* `S` (number of scales) is `nScales`: the dyadic `Y = 2^j`, `j ≤ log₂ N + 1`, with
  `A ∩ [Y, 4Y]` nonempty.
* Single-`N` versions (for KUN): `SqTwAt` is the square bound at one `N` for the twisted
  sequences `α^(t)`, `β^(t)` of the proofs (Perron on `Re s = 0`); the `...AtStmt` give the
  bilinear bound at that `N` with constants depending only on the fixed quantities. -/

namespace KcSec10

open Finset Complex
open Classical

/-- `ν(m) 1_{(m,N)=1}`. -/
noncomputable def nuc (N : ℕ) (ζ : ℝ) (m : ℕ) : ℂ :=
  if KcThm114.Rough N ζ m ∧ Nat.Coprime m N then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0

/-- The bilinear sum of Corollary 10.11(ii) / Lemma 10.13 / Lemma 10.19. -/
noncomputable def BilSum (N k : ℕ) (lam : ℕ → ℝ) (ζ : ℝ) (x₁ x₂ y₁ y₂ : ℕ) (β c : ℕ → ℂ)
    (I : ℕ → ℝ × ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc x₁ x₂, ∑ n ∈ Finset.Ioc y₁ y₂,
    ∑ a ∈ (KcThm114.Aset N k lam).filter (fun a => m * n < N ∧ a ∣ N - m * n ∧
        (I a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (I a).2),
      nuc N ζ m * β n * c ((N - m * n) / a) / (KcThm26.Vmass N k lam : ℂ)

/-- `ς(c) ≤ sc`, (10.2). -/
def SigmaBd (N : ℕ) (c : ℕ → ℂ) (sc : ℝ) : Prop :=
  0 ≤ sc ∧ ∀ Q : ℝ, Real.sqrt (N : ℝ) ≤ Q → Q ≤ (N : ℝ) →
    ∑ q ∈ Finset.Icc 1 (⌊Q⌋₊ : ℕ), ‖c q‖ ^ 2 ≤ sc ^ 2 * Q

/-- `ς*(c) ≤ sc`, (10.14). -/
def SigmaStarBd (N : ℕ) (c : ℕ → ℂ) (sc : ℝ) : Prop :=
  0 ≤ sc ∧ ∀ x y : ℝ, Real.sqrt (N : ℝ) ≤ y - x →
    ∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => x ≤ (q : ℝ) ∧ (q : ℝ) ≤ y), ‖c q‖ ^ 2 ≤
      sc ^ 2 * (y - x)

/-- The number `S` of scales. -/
noncomputable def nScales (N k : ℕ) (lam : ℕ → ℝ) : ℕ :=
  ((Finset.range (Nat.log 2 N + 2)).filter
    (fun j => (KcThm26.AY N k lam (2 ^ j)).Nonempty)).card

/-- The twisted first sequence `α^(t)_m = ν(m) 1_{(m,N)=1} 1_{(x₁,x₂]}(m) (m/M₁)^(it)`. -/
noncomputable def twA (N : ℕ) (ζ : ℝ) (x₁ x₂ M₁ : ℕ) (t : ℝ) (m : ℕ) : ℂ :=
  if x₁ < m ∧ m ≤ x₂ then nuc N ζ m * ((m : ℂ) / (M₁ : ℂ)) ^ (Complex.I * (t : ℂ)) else 0

/-- The twisted second sequence `β^(t)_n = β_n (n/M₂)^(it)`. -/
noncomputable def twB (β : ℕ → ℂ) (M₂ : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  β n * ((n : ℂ) / (M₂ : ℂ)) ^ (Complex.I * (t : ℂ))

/-- The whole range as the cell of every multiplier. -/
noncomputable def wholeCells (N : ℕ) : ℕ → ℝ × ℝ := fun _ => ((0 : ℝ), 4 * (N : ℝ))

/-- Single `N`: the square bound (Prop 10.1/10.3(i)/10.10(i) for the twisted sequences, with
cells `T`), for all heights `|t| ≤ Tp`, all weights `h` and all scales. -/
def SqTwAt (N k : ℕ) (lam : ℕ → ℝ) (ζ : ℝ) (x₁ x₂ y₁ y₂ M₁ M₂ : ℕ) (β : ℕ → ℂ)
    (T : ℕ → ℝ × ℝ) (Tp Bsq : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ Tp → ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y →
    ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
          (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h T Y q‖ ^ 2 ≤ Bsq * (Y : ℝ)

/-! ## Lemma 10.9 in the form (10.15) -/

/-- Lemma 10.9 with (10.15): the sequences `ν(m) 1_{(m,N)=1} 1_{I₁}(m) (m/M₁)^(-s₀)` satisfy
`M+_tw`. -/
def Lem109Stmt : Prop :=
  KcThm114.Hyp11w → ∀ (δ ζ A₀ A₁ : ℝ), 0 < δ → 0 < ζ → ζ < 1 → 0 < A₀ → 0 < A₁ →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ M₁ x₁ x₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ (N : ℝ) → M₁ ≤ x₁ → x₂ ≤ 2 * M₁ →
  ∀ s₀ : ℂ, 0 ≤ s₀.re → s₀.re ≤ 1 / Real.log (N : ℝ) → |s₀.im| ≤ (N : ℝ) →
    KcThm114.MPlusTw N A₀ A₁ M₁ (fun m => if x₁ < m ∧ m ≤ x₂ then
      nuc N ζ m * ((m : ℂ) / (M₁ : ℂ)) ^ (-s₀) else 0)

/-! ## Single-`N` versions (KUN) -/

/-- Lemma 10.13 at one `N` (contains Corollary 10.11(ii) with `H = N`). -/
def Lem1013AtStmt : Prop :=
  ∀ (θ₂ C E δ Z : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < C → 0 < E → 0 < δ → 0 < Z →
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 2 ≤ B → ∀ Csq : ℝ, 0 < Csq →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
    (∀ i : Fin k, (1 : ℝ) / 2 ≤ ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) →
  ∀ (ζ : ℝ) (M₁ M₂ x₁ x₂ y₁ y₂ : ℕ), (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) → M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    SqTwAt N k lam ζ x₁ x₂ y₁ y₂ M₁ M₂ β (wholeCells N) (Real.log (N : ℝ) ^ (Z + 4 * (k : ℝ) + 40))
      (Csq * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log (N : ℝ) ^ (-E)) →
  ∀ H : ℝ, (N : ℝ) ^ ((3 : ℝ) / 4) ≤ H → H ≤ (N : ℝ) →
  ∀ I : ℕ → ℝ × ℝ,
    ((M₁ : ℝ) * (M₂ : ℝ) ≤ H ∨ ∀ a ∈ KcThm114.Aset N k lam, (N : ℝ) - H ≤ (I a).1) →
  ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c I‖ ≤
      C' * ((nScales N k lam : ℝ) * Real.sqrt ((N : ℝ) * H) * Real.log (N : ℝ) ^ (-E / 2) * sc *
          Real.log (Real.log (N : ℝ)) +
        (N : ℝ) * Real.log (N : ℝ) ^ (C + 9 / 2 - Z / 4))

/-- Lemma 10.19 at one `N`: the cells `T a ⊂ [Pm, Pp]` of length `l`, the square bound
(Proposition 10.17) at this `N` for every `υ₁ = 2^(-j)` admissible there. -/
def Lem1019AtStmt : Prop :=
  ∀ (θ₂ C E δ Z d₁ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < C → 0 < E → 0 < δ → 0 < Z → 0 ≤ d₁ →
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 2 ≤ B → ∀ Csq : ℝ, 0 < Csq →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
    (∀ i : Fin k, (1 : ℝ) / 2 ≤ ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) →
  ∀ (ζ : ℝ) (M₁ M₂ x₁ x₂ y₁ y₂ : ℕ), (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) → M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
  ∀ (Pm Pp l : ℝ) (T : ℕ → ℝ × ℝ), 0 ≤ Pm → Pm ≤ Pp → Pp ≤ (N : ℝ) →
    (N : ℝ) ^ ((3 : ℝ) / 4) ≤ l → l ≤ Pp - Pm →
    Real.log (N : ℝ) ^ (-(2 * d₁)) * ((N : ℝ) - Pm) ≤ min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) * l →
    (∀ a ∈ KcThm114.Aset N k lam, Pm ≤ (T a).1 ∧ (T a).2 ≤ Pp ∧ (T a).2 - (T a).1 = l) →
    (∀ υ₁ : ℝ, 0 < υ₁ → υ₁ ≤ 1 →
      Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
      ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ (Z + 4 * (k : ℝ) + 40) →
      ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y →
      (∀ a ∈ KcThm26.AY N k lam Y, υ₁ < KcThm114.nuY N k lam T Y a → h a = 0) →
      ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
          ‖KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂)
            (twA N ζ x₁ x₂ M₁ t) (twB β M₂ t) h T Y q‖ ^ 2 ≤
        Csq * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) *
          Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))))) →
  ∀ I : ℕ → ℝ × ℝ, (∀ a ∈ KcThm114.Aset N k lam, (T a).1 ≤ (I a).1 ∧ (I a).2 ≤ (T a).2) →
  ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaStarBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c I‖ ≤
      C' * ((nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) * (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
          Real.log (N : ℝ) ^ (-E / 2) * sc * Real.log (Real.log (N : ℝ)) +
        (N : ℝ) * Real.log (N : ℝ) ^ (C + 9 / 2 - Z / 4))

/-! ## The statements of the paper (all large `N`) -/

/-- Lemma 10.13, from the square bound `Prop101SqA10` (Proposition 10.10(i)). -/
def Lem1013Stmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  KcThm114.Hyp11w →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t → 1 ≤ k →
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * (t + 1) - 1 →
  ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ Z : ℝ, 0 < Z →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    (∀ n, ¬ (y₁ < n ∧ n ≤ y₂ ∧ Nat.Coprime n N) → β n = 0) →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ H : ℝ, (N : ℝ) ^ ((3 : ℝ) / 4) ≤ H → H ≤ (N : ℝ) →
  ∀ I : ℕ → ℝ × ℝ,
    ((M₁ : ℝ) * (M₂ : ℝ) ≤ H ∨ ∀ a ∈ KcThm114.Aset N k lam, (N : ℝ) - H ≤ (I a).1) →
  ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c I‖ ≤
      C' * ((nScales N k lam : ℝ) * Real.sqrt ((N : ℝ) * H) * Real.log (N : ℝ) ^ (-E / 2) * sc *
          Real.log (Real.log (N : ℝ)) +
        (N : ℝ) * Real.log (N : ℝ) ^ (C + 9 / 2 - Z / 4))

/-- The Section 10 instance. -/
def Lem1013A10 : Prop := Lem1013Stmt (1 / 5) (7 / 10) kcondA10 BfunA10

/-- Corollary 10.11(ii): one interval per multiplier, products anywhere below `N`. -/
def Cor1011iiStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  KcThm114.Hyp11w →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t → 1 ≤ k →
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * (t + 1) - 1 →
  ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    (∀ n, ¬ (y₁ < n ∧ n ≤ y₂ ∧ Nat.Coprime n N) → β n = 0) →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ I : ℕ → ℝ × ℝ, ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c I‖ ≤
      C' * (nScales N k lam : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-E / 2) *
        (sc + Real.log (N : ℝ) ^ (-(1 : ℝ))) * Real.log (Real.log (N : ℝ))

/-- The Section 10 instance. -/
def Cor1011iiA10 : Prop := Cor1011iiStmt (1 / 5) (7 / 10) kcondA10 BfunA10

/-- Proposition 10.3(ii): one interval `I ⊂ (0, N)` (closed, real endpoints). -/
def Prop103iiStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  KcThm114.Hyp11w →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t → 1 ≤ k →
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * (t + 1) - 1 →
  ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    (∀ n, ¬ (y₁ < n ∧ n ≤ y₂ ∧ Nat.Coprime n N) → β n = 0) →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ x y : ℝ, ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c (fun _ => (x, y))‖ ≤
      C' * (nScales N k lam : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-E / 2) *
        (sc + Real.log (N : ℝ) ^ (-(1 : ℝ))) * Real.log (Real.log (N : ℝ))

/-- The Section 10 instance. -/
def Prop103iiA10 : Prop := Prop103iiStmt (1 / 5) (7 / 10) kcondA10 BfunA10

/-- Corollary 10.2, parameterised like `Prop101cExStmt` by `(g₁, g₂, kcond, Bfun)` (the A.10
instance for Section 10, the C.7 instance of K17 for Section 17): products in `[ηN, (1-η)N]`,
no lower bound on `M₁ M₂`.  The mark exponent `B₁` depends only on `θ₂ ζ ι ϱ C E k t` (and
`β₀` of the hypothesis), not on `δ` and `η`. -/
def Cor102Stmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  KcThm114.Hyp11w →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t → 1 ≤ k →
  ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
  ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    (∀ n, ¬ (y₁ < n ∧ n ≤ y₂ ∧ Nat.Coprime n N) → β n = 0) →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ x y : ℝ, η * (N : ℝ) ≤ x → y ≤ (1 - η) * (N : ℝ) →
  ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c (fun _ => (x, y))‖ ≤
      C' * (nScales N k lam : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-E / 2) *
        (sc + Real.log (N : ℝ) ^ (-(1 : ℝ))) * Real.log (Real.log (N : ℝ))

/-- Corollary 10.2 with the mark exponent explicit (for `k = 7`, `B = 2800` in Section 17):
every `B ≥ B0of ...` with `B ≥ (A₁ + 4)/(1 - β₁)`, `A₁ = A1of E C (t+1)`,
`β₁ = max ((1+β₀)/2) (5/6)`, works.  No hidden existential depending on `δ`, `η`. -/
def Cor102xStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ β₀ : ℝ, β₀ < 1 → KcThm114.Hyp11wAt β₀ →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t → 1 ≤ k →
  ∀ B : ℝ, B0of ι E C k t (t + 1) Bfun ≤ B →
    (A1of E C (t + 1) + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) ≤ B →
  ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    (∀ n, ¬ (y₁ < n ∧ n ≤ y₂ ∧ Nat.Coprime n N) → β n = 0) →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ x y : ℝ, η * (N : ℝ) ≤ x → y ≤ (1 - η) * (N : ℝ) →
  ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c (fun _ => (x, y))‖ ≤
      C' * (nScales N k lam : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ (-E / 2) *
        (sc + Real.log (N : ℝ) ^ (-(1 : ℝ))) * Real.log (Real.log (N : ℝ))

/-- The Section 10 instance. -/
def Cor102A10 : Prop := Cor102Stmt (1 / 5) (7 / 10) kcondA10 BfunA10

/-- Lemma 10.19, from Proposition 10.17 (`KcThm114.Prop1017AStmt`, with `F + d₁ + 3 ≤ A₀`). -/
def Lem1019Stmt : Prop :=
  KcThm114.Hyp11w →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E d₁ : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 0 ≤ d₁ →
  ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ k : ℕ, 2 * F + ϱ < ι * k → F + d₁ + ϱ < ι * k →
  ∃ A₀ B₁ : ℝ, 0 < A₀ ∧ F + d₁ + 3 ≤ A₀ ∧ 2 ≤ B₁ ∧
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * A₀ - 1 → ∀ B : ℝ, B₁ ≤ B → ∀ Z : ℝ, 0 < Z →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) →
    (∀ n, ¬ (y₁ < n ∧ n ≤ y₂ ∧ Nat.Coprime n N) → β n = 0) →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ (Pm Pp l : ℝ) (T : ℕ → ℝ × ℝ), 0 ≤ Pm → Pm ≤ Pp → Pp ≤ (N : ℝ) →
    (N : ℝ) ^ ((3 : ℝ) / 4) ≤ l → l ≤ Pp - Pm →
    Real.log (N : ℝ) ^ (-(2 * d₁)) * ((N : ℝ) - Pm) ≤ min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) * l →
    (∀ a ∈ KcThm114.Aset N k lam, Pm ≤ (T a).1 ∧ (T a).2 ≤ Pp ∧ (T a).2 - (T a).1 = l) →
  ∀ I : ℕ → ℝ × ℝ, (∀ a ∈ KcThm114.Aset N k lam, (T a).1 ≤ (I a).1 ∧ (I a).2 ≤ (T a).2) →
  ∀ (c : ℕ → ℂ) (sc : ℝ), (∀ q, ‖c q‖ ≤ 1) → SigmaStarBd N c sc →
    ‖BilSum N k lam ζ x₁ x₂ y₁ y₂ β c I‖ ≤
      C' * ((nScales N k lam : ℝ) * (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) *
          Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) * (min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ)))) ^ ((1 : ℝ) / 4) *
          Real.log (N : ℝ) ^ (-E / 2) * sc * Real.log (Real.log (N : ℝ)) +
        (N : ℝ) * Real.log (N : ℝ) ^ (C + 9 / 2 - Z / 4))

end KcSec10

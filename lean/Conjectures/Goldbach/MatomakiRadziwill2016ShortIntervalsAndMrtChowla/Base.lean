import Statements
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.Goldbach.MontgomeryVaughan1974HilbertInequalityDirichletPolynomials
import Conjectures.Goldbach.SieveSelbergLambda2AndBuchstab
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

/-! # Matomaki--Radziwill (2016) and Matomaki--Radziwill--Tao (2015) under GRH: shared definitions

Every block of `dev/P1_iface.lean` and the assembly `dev/P2_main.lean` use only the definitions
below (namespace `Mr2016`).  Do not change this file; ask the lead for any new definition. -/

namespace Mr2016

open Real Finset

noncomputable section

/-- The GRH hypothesis, definitionally `DirichletLZerosOnLine` (the form taken by
`ExpsumUniformGrhClosure`, `ApAllModuliGrhClosure`, `GrhProgressionError`). -/
abbrev GRH : Prop := DirichletLZerosOnLine

/-- Moebius and Liouville as real sequences. -/
def muR (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)

def lamR (n : ℕ) : ℝ := (ArithmeticFunction.liouville n : ℝ)

/-- `arith false = mu`, `arith true = lambda`. -/
def arith (σ : Bool) (n : ℕ) : ℝ := if σ then lamR n else muR n

/-- The additive character `e(θ) = exp(2 π i θ)`. -/
def ee (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ)

/-- The decay rate `log log H / log H` of the frozen Part 2 bound. -/
def dlt (H : ℝ) : ℝ := Real.log (Real.log H) / Real.log H

/-! ## Matomaki--Radziwill scales (MR 2016, eq. (4)) -/

/-- `P_j = exp(j^(4j) (log Q₁)^(j-1) log P₁)`; `mrP P₁ Q₁ 1 = P₁` when `P₁ > 0`. -/
def mrP (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)

/-- `Q_j = exp(j^(4j+2) (log Q₁)^j)`; `mrQ P₁ Q₁ 1 = Q₁` when `Q₁ > 0`. -/
def mrQ (_P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)

open Classical in
/-- Top index `J`: the least `j ≥ 1` with `P_j ≥ (log Y)^20` (and `1` if there is none). -/
def mrJ (P₁ Q₁ Y : ℝ) : ℕ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ Real.log Y ^ 20 ≤ mrP P₁ Q₁ j then Nat.find h else 1

/-- The MR set: `n` has a prime factor in `[P_j, Q_j]` for every `1 ≤ j ≤ J`. -/
def mrSet (P₁ Q₁ Y : ℝ) (n : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y),
    ∃ p : ℕ, p.Prime ∧ mrP P₁ Q₁ j ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrQ P₁ Q₁ j ∧ p ∣ n

open Classical in
/-- Indicator of `mrSet`. -/
def mrInd (P₁ Q₁ Y : ℝ) (n : ℕ) : ℝ := if mrSet P₁ Q₁ Y n then 1 else 0

/-- `T₀ = Q_J`: the split frequency between the long-average part and the MR engine. -/
def mrT0 (P₁ Q₁ Y : ℝ) : ℝ := mrQ P₁ Q₁ (mrJ P₁ Q₁ Y)

open Classical in
/-- `1` if `n` has no prime factor in `[P, Q]`, else `0`. -/
def roughInd (P Q : ℝ) (n : ℕ) : ℝ :=
  if ∀ p : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → ¬ p ∣ n then 1 else 0

/-! ## Parameters -/

/-- Part 1: `P₁ = (log h)^8000`, `Q₁ = min(h^(1/2), X^(1/100))`. -/
def s1P (h : ℝ) : ℝ := Real.log h ^ 8000

def s1Q (h X : ℝ) : ℝ := min (Real.sqrt h) (X ^ (1 / 100 : ℝ))

/-- Part 2 (MRT): `W = (log H)^20`, `P₁ = W^300`, `Q₁ = min(H / W^3, X^(1/100))`. -/
def wPar (H : ℝ) : ℝ := Real.log H ^ 20

def s2P (H : ℝ) : ℝ := Real.log H ^ 6000

def s2Q (H X : ℝ) : ℝ := min (H / wPar H ^ 3) (X ^ (1 / 100 : ℝ))

/-! ## Short sums, Dirichlet polynomials, exponential sums -/

/-- Window sum over `(x, x + h]`. -/
def winSum (a : ℕ → ℂ) (x h : ℕ) : ℂ := ∑ n ∈ Finset.Ioc x (x + h), a n

/-- Short average minus long average (MR Lemma 14). -/
def shortLong (a : ℕ → ℂ) (x h₁ h₂ : ℕ) : ℂ :=
  winSum a x h₁ / (h₁ : ℂ) - winSum a x h₂ / (h₂ : ℂ)

/-- Real version of `shortLong`. -/
def shortLongR (a : ℕ → ℝ) (x h₁ h₂ : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc x (x + h₁), a n) / (h₁ : ℝ) - (∑ n ∈ Finset.Ioc x (x + h₂), a n) / (h₂ : ℝ)

/-- Dirichlet polynomial over `(Z, 3Z]` at `1 + it`. -/
def dpoly (a : ℕ → ℂ) (Z : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc Z (3 * Z), a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))

/-- Mean square of `dpoly` over `T₀ ≤ |t| ≤ T`. -/
def mellinSq (a : ℕ → ℂ) (Z : ℕ) (T₀ T : ℝ) : ℝ :=
  (∫ t in T₀..T, ‖dpoly a Z t‖ ^ 2) + ∫ t in (-T)..(-T₀), ‖dpoly a Z t‖ ^ 2

/-- Prime polynomial over the primes in `(y, y']`. -/
def primePoly (f : ℕ → ℂ) (y y' t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))

/-- Top-scale hypothesis of the MR engine: on `[P_J, 2 Q_J]` the prime polynomials of `f` are
pointwise small for `sqrt y ≤ |t| ≤ 10 Y` (supplied by GRH, block `blk4`). -/
def G3Hyp (f : ℕ → ℂ) (P₁ Q₁ Y : ℝ) : Prop :=
  ∀ y y' t : ℝ, mrP P₁ Q₁ (mrJ P₁ Q₁ Y) ≤ y → y ≤ 2 * mrT0 P₁ Q₁ Y → y ≤ y' → y' ≤ 2 * y →
    Real.sqrt y ≤ |t| → |t| ≤ 10 * Y → ‖primePoly f y y' t‖ ≤ y ^ (-(1 / 4 : ℝ)) / 2

/-- Discrete `L²` short exponential sum over windows `(x, x + 2M]`, `0 ≤ x ≤ N`. -/
def expL2 (a : ℕ → ℂ) (N M : ℕ) (α : ℝ) : ℝ :=
  ∑ x ∈ Finset.range (N + 1), ‖∑ m ∈ Finset.Ioc x (x + 2 * M), a m * ee (m * α)‖ ^ 2

/-- The Part 2 coefficient sequence `lambda * 1_S` with `S = S2(H, X)`. -/
def lamS (H X : ℝ) (n : ℕ) : ℂ := ((mrInd (s2P H) (s2Q H X) X n * lamR n : ℝ) : ℂ)

/-- The Part 1 expression of the frozen statement, with `mu` replaced by a sequence `f`. -/
def p1Sum (f : ℕ → ℝ) (X h : ℝ) : ℝ :=
  (1 / X) * ∑ x ∈ Finset.Icc ⌊X⌋₊ (2 * ⌊X⌋₊ - 1),
    ((1 / h) * |∑ n ∈ Finset.Icc (x + 1) (x + ⌊h⌋₊), f n|) ^ 2

end

end Mr2016

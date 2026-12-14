import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def ScaledSieveProfileDerivative : Prop :=
  by
    classical
    exact
      ∀ (F G : ℝ → ℝ) (R u : ℝ), R ≠ 0 → u ≠ 0 →
        HasDerivAt (fun s => s * F s) (G (R / u - 1)) (R / u) →
        HasDerivAt (fun v => F (R / v) / v) (-G (R / u - 1) / u ^ 2) u

def LocalSieveDensityReplacementError : Prop :=
  by
    classical
    exact
      let localDensity : ℕ → ℕ → ℝ := fun N p =>
          if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℝ) - 1) else 0
      show Prop from
        ∀ (S : ℕ → Finset ℕ) (t : ℝ), 0 < t →
        (∀ N p, p ∈ S N → p.Prime) →
        (∀ N p, p ∈ S N → (N : ℝ) ^ t ≤ p) →
        Filter.Tendsto (fun N => ∑ p ∈ S N, |localDensity N p - 1 / (p : ℝ)|)
          Filter.atTop (nhds (0 : ℝ))

def LinnikWeightedGoldbachExtraction : Prop :=
  by
    classical
    exact
      let goldbach : ℕ → Prop := fun N =>
          Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
      let indicator : ℕ → ℝ := fun N =>
        @ite ℝ (goldbach N) (Classical.propDecidable (goldbach N)) 1 0
      show Prop from
        ∀ (X H : ℝ), 4 ≤ X → 0 ≤ H →
        ∀ W : ℕ → ℝ, (∀ N, 0 ≤ W N) →
          0 < ∑ N ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + H)), W N * indicator N →
          ∃ N : ℕ, X ≤ (N : ℝ) ∧ (N : ℝ) ≤ X + H ∧ goldbach N

def CorradiReflectedLiouvilleGcdSplit : Prop :=
  by
    classical
    exact
      ∀ (H : ℕ), 1 ≤ H → ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ g, g ∣ H → ∀ v, P (g * v) ↔ P v) →
        (∀ g, g ∣ H → ∀ v, Q (g * v) ↔ Q v) →
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ Q n),
          (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (H - n) : ℝ)) =
        ∑ g ∈ H.divisors,
          ∑ n' ∈ (Finset.Ioo 0 (H / g)).filter
              (fun n' => n'.Coprime (H / g) ∧ P (H / g - n') ∧ Q n'),
            (ArithmeticFunction.liouville n' : ℝ) * (ArithmeticFunction.liouville (H / g - n') : ℝ)

def CorradiAllDivisorsReciprocalBound : Prop :=
  by
    classical
    exact
      ∀ H : ℕ, 16 ≤ H →
        (∑ g ∈ H.divisors, (1 : ℝ) / (g : ℝ)) ≤ 64 * Real.log (H : ℝ)

def CorradiRoughSquarefreeLiouvilleExcision : Prop :=
  by
    classical
    exact
      ∀ (h z : ℕ), 4 ≤ z →
        ∀ (S : Finset ℕ), S ⊆ Finset.Ioo 0 h → ∀ (F : ℕ → ℝ), (∀ v, |F v| ≤ 1) →
        let smoothPart := fun n : ℕ =>
          ∏ p ∈ n.primeFactors.filter (fun p => p ≤ z), p ^ (n.factorization p)
        let roughPart := fun n : ℕ =>
          ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ z), p ^ (n.factorization p)
        |(∑ n' ∈ S, (ArithmeticFunction.liouville n' : ℝ) * F (h - n')) -
         (∑ n' ∈ S, (ArithmeticFunction.liouville (smoothPart n') : ℝ) *
           (ArithmeticFunction.moebius (roughPart n') : ℝ) * F (h - n'))| ≤
          2 * (h : ℝ) / (z : ℝ)

def ExplicitDivisorPowerGrowth : Prop :=
  by
    classical
    exact
      ∀ {c e : ℝ}, 0 < c → 0 < e → ∀ {n : ℕ}, n ≠ 0 →
        let D := (1 - (2 : ℝ) ^ (-e / c)) ^ (-(c * (⌊(2 : ℝ) ^ (c / e)⌋₊ : ℝ)))
        (n.divisors.card : ℝ) ^ c ≤ D * (n : ℝ) ^ e

def BjsPiecewiseWeightAntitone : Prop :=
  by
    classical
    exact
      Antitone (fun s : ℝ =>
        if s ≤ 2 then Real.exp (-2)
        else if s ≤ 3 then Real.exp (-s)
        else (3 / s) * Real.exp (-s))

def FiniteTwinPrimeEulerProductHalf : Prop :=
  by
    classical
    exact
      ∀ s : Finset {p : ℕ // p.Prime ∧ 2 < p},
        (1 / 2 : ℝ) ≤ ∏ p ∈ s, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)

def ShortDivisorMomentDomination : Prop :=
  by
    classical
    exact
      let tau := fun n : ℕ => (n.divisors.card : ℝ)
      ∀ (h : ℝ), 1 ≤ h → ∀ (n : ℕ), 1 ≤ n → (n : ℝ) ≤ h ^ 8 →
        ∀ C : ℕ, tau n ^ C ≤ (2 : ℝ) ^ (16 * C) *
          ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ h), tau d ^ (17 * C)

def SignedProgressionsDivisorMoment : Prop :=
  by
    classical
    exact
      let tau := fun n : ℕ => (n.divisors.card : ℝ)
      ∀ (h L : ℝ), 1 ≤ h → 0 < L → ∀ (A B r : ℤ) (q : ℕ),
        0 < q → Int.gcd r q = 1 → (B : ℝ) - (A : ℝ) ≤ L → (q : ℝ) * h ≤ L →
        (∀ v ∈ Finset.Icc A B, (v.natAbs : ℝ) ≤ h ^ 8) →
        ∀ C : ℕ,
          ∑ v ∈ (Finset.Icc A B).filter (fun v : ℤ => v ≠ 0 ∧ v ≡ r [ZMOD (q : ℤ)]),
            tau v.natAbs ^ C ≤
          (2 * L / (q : ℝ)) * (2 : ℝ) ^ (16 * C) * (1 + Real.log h) ^ (2 ^ (17 * C))

end
end GoldbachPaperPorts

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def LargePrimeDivisorCutoffCount : Prop :=
  by
    classical
    exact
      ∀ (N : ℕ) (t : ℝ) (S : Finset ℕ), 2 ≤ N → 0 < t →
        S ⊆ N.primeFactors →
        (∀ p ∈ S, (N : ℝ) ^ t ≤ p) →
        (S.card : ℝ) ≤ 1 / t

def HeathBrownOrderThreeConvolution : Prop :=
  by
    classical
    exact
      let mobiusCut : ℕ → ArithmeticFunction ℝ := fun Y =>
        ⟨fun n => if n ≤ Y then (ArithmeticFunction.moebius : ArithmeticFunction ℤ) n else 0,
          by simp⟩
      show Prop from
        ∀ (Y n : ℕ), n < (Y + 1) ^ 3 →
          ArithmeticFunction.vonMangoldt n =
            3 * (mobiusCut Y * ArithmeticFunction.log) n -
            3 * (mobiusCut Y ^ 2 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
              ArithmeticFunction.log) n +
            (mobiusCut Y ^ 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 2 *
              ArithmeticFunction.log) n

def CorradiReflectedCrtResidueCount : Prop :=
  by
    classical
    exact
      ∀ (H : ℕ) (D : Finset ℕ), (∀ p ∈ D, Nat.Prime p ∧ ¬ p ∣ H) →
        let d := ∏ p ∈ D, p
        ((Finset.range d).filter (fun a => ∀ p ∈ D, a % p = 0 ∨ a % p = H % p)).card =
          2 ^ D.card

def CorradiOpenIntervalResidueCount : Prop :=
  by
    classical
    exact
      ∀ (H d r : ℕ), 0 < d → r < d →
        |(((Finset.Ioo 0 H).filter (fun n => n % d = r)).card : ℝ) -
          (H : ℝ) / (d : ℝ)| ≤ 2

def CorradiReflectedMoebiusGcdSplit : Prop :=
  by
    classical
    exact
      ∀ (H : ℕ), 1 ≤ H → ∀ (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ g, g ∣ H → ∀ v, P (g * v) ↔ P v) →
        (∀ g, g ∣ H → ∀ v, Q (g * v) ↔ Q v) →
        ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n) ∧ Q n),
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (H - n) : ℝ) =
          ∑ g ∈ H.divisors.filter Squarefree,
            ∑ n' ∈ (Finset.Ioo 0 (H / g)).filter (fun n' =>
                n'.Coprime H ∧ (H / g - n').Coprime g ∧ P (H / g - n') ∧ Q n'),
              (ArithmeticFunction.moebius n' : ℝ) * (ArithmeticFunction.moebius (H / g - n') : ℝ)

def OrdinarySieveDivisibilityScore : Prop :=
  by
    classical
    exact
      ∀ (complements : Finset ℕ) (weight : ℕ → ℝ) (M : ℕ) (z y : ℝ),
        (∀ m ∈ complements, 0 < m) → (∀ m ∈ complements, m ≤ M) →
        (∀ m ∈ complements, ∀ q ∈ m.primeFactors, z < (q : ℝ)) →
        let sievePrimes : (ℕ → Prop) → Finset ℕ := fun P =>
          (Finset.range (M + 1)).filter (fun q : ℕ => q.Prime ∧ z < (q : ℝ) ∧ P q)
        let divWeight : ℕ → ℝ := fun d => ∑ m ∈ complements, if d ∣ m then weight m else 0
        let coeff : ℕ → ℝ := fun m =>
          let medium := m.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y)
          let large := m.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ y)
          1 - ((medium.card : ℝ) + (((medium.filter (fun q : ℕ => q*q ∣ m)).card : ℕ) : ℝ)) / 2 -
            (((large.filter (fun q : ℕ => q*q ∣ m)).card : ℕ) : ℝ)
        (∑ m ∈ complements, weight m * coeff m) =
          divWeight 1 -
          (∑ q ∈ sievePrimes (fun q => (q : ℝ) ≤ y), (divWeight q + divWeight (q*q))) / 2 -
          ∑ q ∈ sievePrimes (fun q => ¬ (q : ℝ) ≤ y), divWeight (q*q)

def QuadraticSmallPrimeEndpoint : Prop :=
  by
    classical
    exact
      ∀ (primes : Finset ℕ) (N : ℕ) (z : ℝ), 0 < N → 0 ≤ z →
        (∀ p ∈ primes, p.Prime ∧ p < N ∧ (p : ℝ) ≤ z) →
        (∑ p ∈ primes, Real.log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)) ≤
          Real.log (N : ℝ) * z ^ 2 / (N : ℝ)

def Section4SieveIntegralNormalization : Prop :=
  by
    classical
    exact
      ∀ (quadratic : Bool) (N : ℕ) (z : ℝ),
        let primes := (Finset.range (⌊z⌋₊ + 1)).filter (fun q : ℕ =>
          q.Prime ∧ 3 ≤ q ∧ (q : ℝ) ≤ z)
        let euler : ℝ :=
          ∏ q ∈ primes.filter (fun q : ℕ => ¬ q ∣ N), (1 - 1 / ((q : ℝ) - 1))
        let weight : ℝ → ℝ := fun x => if quadratic then x * (1 - x) else 1 - x
        (if quadratic then ((N : ℝ) / 6) * euler else ((N : ℝ) / 2) * euler) =
          ((N : ℝ) * ∫ x : ℝ in (0 : ℝ)..1, weight x) * euler

def DyadicEqualProductSplit : Prop :=
  by
    classical
    exact
      let dyadic := fun Y : ℝ => Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊
      let main := fun (v d : ℕ) => (if v.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)
      ∀ (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
        (∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
          ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m *
            ((if n * m ≡ N [MOD q * s * r] then 1 else 0) - main (n * m) (q * s * r))) =
        (∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
          ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)) +
        (∑ qm ∈ dyadic Q ×ˢ dyadic V, (γ₁ qm.1 * β qm.2) *
          ∑ sr ∈ dyadic S ×ˢ dyadic R, γ₂ sr.1 * γ₃ sr.2 *
            ∑ n ∈ dyadic U, α n *
              ((if n * qm.2 ≠ N ∧ n * qm.2 ≡ N [MOD qm.1 * sr.1 * sr.2] then 1 else 0) -
                main (n * qm.2) (qm.1 * sr.1 * sr.2)))

def DyadicEqualProductBound : Prop :=
  by
    classical
    exact
      let dyadic := fun Y : ℝ => Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊
      let tau := fun m : ℕ => (m.divisors.card : ℝ)
      ∀ (B : ℝ), 0 ≤ B → ∀ (N : ℕ), 0 < N →
        ∀ (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
          (∀ n, |α n| ≤ 1) → (∀ m, |β m| ≤ tau m ^ B) →
          (∀ n, |γ₁ n| ≤ 1) → (∀ n, |γ₂ n| ≤ 1) → (∀ n, |γ₃ n| ≤ 1) →
          |∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
            ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)| ≤
            ((dyadic Q).card : ℝ) * ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ) * tau N ^ (B + 1)

end
end GoldbachPaperPorts

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.CharP.Basic

/-! Statements for upstream Lean ports. A proof accepted in the task module makes
the corresponding result reusable from the project's verified imports. -/
namespace Goldbach.PaperPorts
noncomputable section
open scoped BigOperators

/-- L-goldbach-port-packed-convolution -/
def PackedConvolution : Prop :=
  by
    classical
    exact
      ∀ (n m base : ℕ), 0 < n → 0 < m →
        ∀ (a : Fin n → ℕ) (b : Fin m → ℕ),
          (∑ k : Fin n, a k) * (∑ k : Fin m, b k) < base →
          ∀ i : ℕ, i < n+m →
            (Nat.ofDigits base (List.ofFn a) * Nat.ofDigits base (List.ofFn b)) / base^i % base =
              (Polynomial.ofFn n a * Polynomial.ofFn m b).coeff i


/-- L-goldbach-port-linnik-positive-dyadic-padding -/
def LinnikPositiveDyadicPadding : Prop :=
  by
    classical
    exact
      ∀ (m k : ℕ) (rest : List ℕ), m+1 ≤ k → (∀ x ∈ rest, 1 ≤ x) →
        ∃ out : List ℕ, out.length = (k :: rest).length + m ∧
          (∀ x ∈ out, 1 ≤ x) ∧
          (out.map (fun x => (2 : ℕ)^x)).sum = ((k :: rest).map (fun x => (2 : ℕ)^x)).sum


/-- L-goldbach-port-sieve-interval-table-soundness -/
def SieveIntervalTableSoundness : Prop :=
  by
    classical
    exact
      let rowValid : ℕ → (ℕ × ℕ × ℕ × ℕ) → Prop := fun margin r =>
          r.1 < r.2.1 ∧ r.2.2.2 + margin ≤ r.2.2.1
        let checks := fun (last margin : ℕ) =>
          List.rec (motive := fun _ : List (ℕ × ℕ × ℕ × ℕ) => ℕ → Prop) (fun first : ℕ => first = last)
            (fun r _ ih first => first = r.1 ∧ rowValid margin r ∧ ih r.2.1)
        ∀ rows : List (ℕ × ℕ × ℕ × ℕ), ∀ first last margin x : ℕ,
          checks last margin rows first → first < last → first ≤ x → x ≤ last →
          ∃ r ∈ rows, r.1 ≤ x ∧ x ≤ r.2.1 ∧ r.2.2.2 + margin ≤ r.2.2.1


/-- L-goldbach-port-quadratic-fiber-layer-cake -/
def QuadraticFiberLayerCake : Prop :=
  by
    classical
    exact
      ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 →
        let M : ℝ := if x₁ ≤ 1/2 then x₁*(1-x₁)
          else if 1/2 ≤ x₀ then x₀*(1-x₀) else 1/4
        (∫ y in (0 : ℝ)..M,
            min x₁ (1/2 + Real.sqrt (1/4-y)) - max x₀ (1/2 - Real.sqrt (1/4-y))) =
          (x₁^2/2-x₁^3/3)-(x₀^2/2-x₀^3/3)


/-- L-goldbach-port-ordinary-sieve-positive-support -/
def OrdinarySievePositiveSupport : Prop :=
  by
    classical
    exact
      ∀ (z y b : ℝ) (m : ℕ), 2 ≤ m → 1 ≤ z → z < y →
        (∀ q ∈ m.primeFactors, z < (q : ℝ)) →
        (m : ℝ) ≤ Real.exp b → Real.exp b < z*y^3 →
        let mid := m.primeFactors.filter (fun (q : ℕ) => z < (q : ℝ) ∧ (q : ℝ) ≤ y)
        let repeated := m.primeFactors.filter (fun (q : ℕ) => z < (q : ℝ) ∧ q^2 ∣ m)
        0 < (1 : ℝ) - (mid.card : ℝ)/2 - (repeated.card : ℝ) →
        Squarefree m ∧ m.primeFactors.card ≤ 3


/-- L-goldbach-port-corradi-reflected-three-way -/
def CorradiReflectedThreeWay : Prop :=
  by
    classical
    exact
      ∀ (H : ℕ) (f : ℕ → ℝ), (∀ n, |f n| ≤ 1) →
        ∀ (P : ℕ → Prop) (_ : DecidablePred P) (B₁ B₂ B₃ : ℝ),
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H-n)), f n * f (H-n)| ≤ B₁ →
          |∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H-n) ∧ ¬ P n), f n * f (H-n)| ≤ B₂ →
          (((Finset.Ioo 0 H).filter (fun n => ¬ P n ∧ ¬ P (H-n))).card : ℝ) ≤ B₃ →
          |∑ n ∈ Finset.Ioo 0 H, f n * f (H-n)| ≤ B₁+B₂+B₃


/-- L-goldbach-port-char-two-frobenius-cubic-trace -/
def CharTwoFrobeniusCubicTrace : Prop :=
  by
    classical
    exact
      ∀ (E F : Type) [Field E] [CharP E 2] [AddCommGroup F]
          (σ b D u : E), u ≠ 0 → D ≠ 0 → ∀ Tr : E →+ F, (∀ z : E, Tr (z^2) = Tr z) →
          Tr (b^3/(D^2*u)+σ^2*b/u+(σ^2*b^4+σ^6*D^4)/(D^2*u^2)) =
            Tr ((b+σ*D)^3/(D^2*u))

end
end Goldbach.PaperPorts

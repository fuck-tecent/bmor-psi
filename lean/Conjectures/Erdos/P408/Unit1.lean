import Main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Bound
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

section
open Filter
open scoped Topology
namespace Erdos408
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}
def HasDensity (S: Set ℕ) (α: ℝ): Prop :=
  Tendsto (fun b : ℕ => ((S ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard) atTop (𝓝 α)
noncomputable def dyadicPrimes (x : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime
noncomputable def slotTuples (x : ℝ) {k : ℕ} (u v : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i =>
    (Finset.Iic ⌊x ^ v i⌋₊).filter fun q : ℕ => q.Prime ∧ x ^ u i < q).filter
    Function.Injective
def RectangleInput: Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ k ≤ 2, ∀ u v : Fin (k + 1) → ℝ,
    (∀ i, c / Real.log (Real.log x) ^ 20 ≤ u i) →
    ∑ i, v i ≤ 1 - c / Real.log (Real.log x) ^ 20 →
    ∀ B : (Fin k → ℕ) → ℝ, (∀ Q, |B Q| ≤ 1) →
      |(∑ p ∈ dyadicPrimes x, ∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ p - 1,
            B (Fin.init Q)) / (dyadicPrimes x).card -
          ∑ Q ∈ slotTuples x u v, B (Fin.init Q) / ∏ i, (Q i : ℝ)| ≤
        C / Real.log (Real.log x) ^ 300
end Erdos408
end

section
open Filter
namespace Erdos408
noncomputable def roughLevel (x : ℝ) : ℝ :=
  Real.exp (Real.log x ^ (0.24 : ℝ))
def IsRough (x: ℝ) (n: ℕ): Prop :=
  ∀ p ∈ n.primeFactors, roughLevel x < p
noncomputable def band (x a : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈Real.exp (Real.log x ^ a)⌉₊ ⌊Real.exp (2 * Real.log x ^ a)⌋₊).filter Nat.Prime
def primeCount (S: Finset ℕ) (n: ℕ): ℕ :=
  (S.filter (· ∣ n)).card
noncomputable def harmonicMass (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, (1 : ℝ) / p
noncomputable def markedWeight {ι : Type*} (s : Finset ι) (q : ℝ) (G : ι → Finset ℕ)
    (n : ℕ) : ℝ :=
  q ^ ((∑ i ∈ s, primeCount (G i) n : ℕ) - s.card : ℤ) *
    ∏ i ∈ s, (primeCount (G i) n : ℝ) / harmonicMass (G i)
noncomputable def stripPrimes (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p ∉ P, p ^ n.factorization p
noncomputable def primesIcc (a b : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime
def PrimeTwistBound (x A E Cm κ: ℝ): Prop :=
  ∀ H lo hi : ℝ, Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ H → H ≤ x →
    H ≤ lo → hi ≤ 2 * H →
    ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm → ∀ (χ : DirichletCharacter ℂ k) (u : ℝ),
      Real.log x ^ E ≤ |u| → |u| ≤ x ^ 3 →
      ‖∑ p ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime,
          χ p * (p : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        κ * Real.log x ^ (-A)
def IntegerKernelBound (x Cm κ: ℝ): Prop :=
  ∀ H lo hi : ℝ, Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ H → H ≤ x →
    H ≤ lo → hi ≤ 2 * H →
    ∀ (k a : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm → ∀ u : ℝ, 1 ≤ |u| → |u| ≤ x ^ 3 →
      H⁻¹ * ‖∑ n ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (· ≡ a [MOD k]),
          (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤
        κ * ((1 + |u|)⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ)))
def TwoSidedCorrelation: Prop :=
  ∀ (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ)
    (M : ℕ → ℝ) (A : ℝ),
    0 < q → q < 1 → 0 < q₀ → q₀ < 1 → 0 < c₀ → 0 < vlo → 1 / 10 < alo → alo ≤ ahi →
    ahi < 1 / 5 → 0 < c → d ≤ 2 → 1 < κ →
    ∃ A' Cm : ℝ, ∀ E κ' : ℝ, ∃ Cstar : ℝ, ∀ᶠ x : ℝ in atTop,
      PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
      ∀ (Sg Bg : Finset (Finset ℕ)) (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
        (Bc : (Fin d → ℕ) → ℝ) (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
        Disjoint Sg Bg → (Sg ∪ Bg : Set (Finset ℕ)).PairwiseDisjoint id →
        c₀ * Real.log (Real.log x) ≤ Sg.card → (Sg.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
        c₀ * Real.log (Real.log x) ≤ Bg.card → (Bg.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
        (∀ P ∈ Sg ∪ Bg, vlo ≤ harmonicMass P ∧ harmonicMass P ≤ vhi) →
        (∀ P ∈ Sg, P ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
          (Real.exp (Real.log x ^ (0.36 : ℝ)))) →
        (∀ P ∈ Bg, P ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
          (Real.exp (Real.log x ^ (0.46 : ℝ)))) →
        (∀ P ∈ Bg, ∃ y z : ℝ, P = primesIcc y z) →
        (r : ℝ) ≤ K₀ + CN * Real.log (Real.log (Real.log x)) →
        (∀ i, alo ≤ a i ∧ a i ≤ ahi) →
        (∀ i j, i ≠ j → Disjoint (band x (a i)) (band x (a j))) →
        (∀ i, c / Real.log (Real.log x) ^ 20 ≤ u i) →
        ∑ i, v i ≤ 1 - c / Real.log (Real.log x) ^ 20 →
        (∀ Q, |Bc Q| ≤ 1) →
        (∀ n, G n = G (stripPrimes ((Sg ∪ Bg).biUnion id) n)) →
        (∀ n, 0 ≤ G n ∧ G n ≤ Real.log x ^ B₀) →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ → (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) →
        (∀ (k : ℕ) (y : ℝ), |iteratedDeriv k Ψ y| ≤ M k * Real.log (Real.log x) ^ (CΨ * k)) →
        |∑ w ∈ Finset.Icc 1 ⌊κ * x⌋₊,
            Ψ (w / x) / w *
              (markedWeight Finset.univ q (fun i => band x (a i)) w *
                ((∑ Q ∈ slotTuples x u v with ∏ i, Q i ∣ w, Bc (Fin.init Q)) -
                  ∑ Q ∈ slotTuples x u v, Bc (Fin.init Q) / ∏ i, (Q i : ℝ))) *
              G (w + 1) * markedWeight (Sg ∪ Bg) q₀ id w *
              markedWeight (Sg ∪ Bg) q₀ id (w + 1)| ≤
          Cstar * Real.log x ^ (-A)
def OneSidedTypeII: Prop :=
  ∀ (q C Dstar CX alo ahi : ℝ), 0 < q → q < 1 → 0 < C → 0 < Dstar → 1 ≤ CX →
    1 / 10 < alo → alo ≤ ahi → ahi < 1 / 5 →
    ∃ (K₀ : ℕ) (A₀ B A : ℝ), ∀ K : ℕ, K₀ ≤ K → ∀ g c₄ cG : ℝ, 0 < g → ∃ C₁ : ℝ,
      ∀ᶠ x : ℝ in atTop,
        ∀ (a : Fin K → ℝ) (γ Hm Hn : ℝ) (F : ℕ → ℂ) (α β : ℕ → ℂ),
          (∀ i, alo ≤ a i ∧ a i ≤ ahi) → (∀ i j : Fin K, i < j → a i + g ≤ a j) →
          Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → x ^ γ ≤ Hm → x ^ γ ≤ Hn →
          x / CX ≤ Hm * Hn → Hm * Hn ≤ CX * x →
          (∀ h, ‖F h‖ ≤ 1) → (∀ i h, ∀ p ∈ band x (a i), F (p * h) = F h) →
          (∀ m, α m ≠ 0 →
            Hm ≤ m ∧ (m : ℝ) ≤ 2 * Hm ∧ IsRough x m ∧ ‖α m‖ ≤ Real.log x ^ C) →
          (∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ A₀ → ∀ (χ : DirichletCharacter ℂ k)
            (t : ℝ), |t| ≤ 2 * (Hm * Hn) * Real.log x ^ B →
            ‖(Hm : ℂ)⁻¹ * ∑ m ∈ Finset.Icc ⌈Hm⌉₊ ⌊2 * Hm⌋₊,
                α m * χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ c₄ * Real.log x ^ (-A)) →
          (∀ n, β n ≠ 0 →
            Hn ≤ n ∧ (n : ℝ) ≤ 2 * Hn ∧ IsRough x n ∧ ‖β n‖ ≤ Real.log x ^ C) →
          (∀ Δ : ℝ, 1 ≤ |Δ| → |Δ| ≤ 4 * (Hm * Hn) * Real.log x ^ B + 2 →
            Hn⁻¹ * ‖∑ n ∈ Finset.Icc ⌈Hn⌉₊ ⌊2 * Hn⌋₊, (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤
              cG * (|Δ|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ)))) →
          ‖∑ m ∈ Finset.Icc ⌈Hm⌉₊ ⌊2 * Hm⌋₊, ∑ n ∈ Finset.Icc ⌈Hn⌉₊ ⌊2 * Hn⌋₊,
              α m * β n * F (m * n - 1) *
                markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1)‖ ≤
            C₁ * (Hm * Hn) * Real.log x ^ (-Dstar)
def groupPrimeCount {ι: Type*} [Fintype ι] (P: ι → Finset ℕ) (n: ℕ): ℕ :=
  ∑ g, primeCount (P g) n
noncomputable def physicalLists {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (M n : ℕ) : Finset (ι → Fin M → ℕ) :=
  (Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g).filter fun p =>
    ∀ g, Function.Injective (p g) ∧ ∀ i, p g i ∣ n
noncomputable def physicalNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (M : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ n ∈ S, ‖f n‖ ^ 2 * (physicalLists P M n).card * ∏ g, (harmonicMass (P g))⁻¹ ^ M
noncomputable def auxLabels {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) {J : ℕ}
    (C : ι → Finset (Fin J)) : Finset (ι → Fin J → ℕ) :=
  Fintype.piFinset fun g => Fintype.piFinset fun i => if i ∈ C g then P g else {1}
def edgeProduct {ι: Type*} [Fintype ι] {J: ℕ} (C: ι → Finset (Fin J))
    (p : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) : ℕ :=
  ∏ g, ∏ i, if i ∈ C g then a g i else p g i.castSucc
def slotProduct {ι: Type*} [Fintype ι] {J: ℕ} (A: ι → Finset (Fin J))
    (a : ι → Fin J → ℕ) : ℕ :=
  ∏ g, ∏ i ∈ A g, a g i
noncomputable def patternPairing {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ S, ∑ p ∈ physicalLists P (J + 1) n, ∑ a ∈ auxLabels P C,
    ∑ p' ∈ (physicalLists P (J + 1) (n + edgeProduct C p a)).filter (fun p' =>
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j),
      ((∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
          (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
          (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) *
        starRingEnd ℂ (f n) * K p p' a *
        ((edgeProduct C p a : ℂ) ^ ((ζ : ℂ) * Complex.I)) *
        ((Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
          Real.sqrt q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) -
            (J + 1) * Fintype.card ι) : ℝ) : ℂ) *
        g (n + edgeProduct C p a)
def GraphTransference: Prop :=
  ∀ (q₀ c₀ C₀ vlo vhi : ℝ), 0 < q₀ → q₀ < 1 → 0 < c₀ → 0 < vlo →
    ∀ E C₃ C₄ : ℝ, ∃ (m₀ J : ℕ) (C₁ C : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        (∀ g h, g ≠ h → Disjoint (P g) (P h)) →
        c₀ * Real.log (Real.log x) ≤ (Finset.univ \ big).card →
        ((Finset.univ \ big).card : ℝ) ≤ C₀ * Real.log (Real.log x) →
        c₀ * Real.log (Real.log x) ≤ big.card → (big.card : ℝ) ≤ C₀ * Real.log (Real.log x) →
        (∀ g, vlo ≤ harmonicMass (P g) ∧ harmonicMass (P g) ≤ vhi) →
        (∀ g ∉ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ (0.27 : ℝ)))
          (Real.exp (Real.log x ^ (0.36 : ℝ)))) →
        (∀ g ∈ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ (0.39 : ℝ)))
          (Real.exp (Real.log x ^ (0.46 : ℝ)))) →
        (∀ g ∈ big, ∃ y z : ℝ, P g = primesIcc y z) →
        ∃ (N : ℕ) (A B : Fin N → ι → Finset (Fin J)) (β : Fin N → ℂ)
          (φ φ' ψ ψ' : Fin N → ℕ → ℂ) (U U' : Fin N → ℝ),
          (∀ ν g, Disjoint (A ν g) (B ν g) ∧ (A ν g ∪ B ν g).card ≤ m₀) ∧
          (∀ ν, ∀ g ∉ big, A ν g = ∅ ∧ B ν g = ∅) ∧
          (∀ ν, (∃ g, (A ν g).Nonempty) ∧ ∃ g, (B ν g).Nonempty) ∧
          (∀ ν n, ‖φ ν n‖ ≤ 1 ∧ ‖φ' ν n‖ ≤ 1 ∧ ‖ψ ν n‖ ≤ 1 ∧ ‖ψ' ν n‖ ≤ 1) ∧
          (∀ ν n, φ ν n ≠ 0 → U ν ≤ n ∧ n ≤ Real.exp 1 * U ν) ∧
          (∀ ν n, φ' ν n ≠ 0 → U' ν ≤ n ∧ n ≤ Real.exp 1 * U' ν) ∧
          ∑ ν, ‖β ν‖ ≤ Real.log x ^ C₁ ∧
          ∀ ζ : ℝ, |ζ| ≤ Real.log x ^ C₄ → ∀ X : ℝ, √x ≤ X → X ≤ x ^ 2 →
            ∀ (S S' : Finset ℕ) (f g : ℕ → ℂ), (∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) →
              (∀ n, ‖f n‖ ≤ 1) → (∀ n ∉ S', g n = 0) →
              physicalNormSq P (J + 1) S f ≤ X * Real.log x ^ (2 * C₃) →
              physicalNormSq P (J + 1) S' g ≤ X * Real.log x ^ (2 * C₃) →
              ‖patternPairing P q₀ (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) ζ S f g +
                  ∑ ν, patternPairing P q₀ (fun h => A ν h ∪ B ν h)
                    (fun p p' a => β ν * φ ν (slotProduct (A ν) a) * φ' ν (slotProduct (B ν) a) *
                      ψ ν (slotProduct (A ν) fun h i => p' h i.castSucc) *
                      ψ' ν (slotProduct (B ν) fun h i => p h i.castSucc)) ζ S f g‖ ≤
                C * X * Real.log x ^ (-E + 2 * C₃)
def BlockSieve: Prop :=
  ∀ η₀ C₀ : ℝ, 0 < η₀ → ∃ (h₀ : ℕ) (K : ℝ),
    ∀ {ι : Type} (objs : Finset ι) (wt : ι → ℝ) (P : Finset ℕ) (z X : ℝ)
      (bad : ℕ → ι → Prop) [∀ p i, Decidable (bad p i)] (g : ℕ → ℝ),
      (∀ i ∈ objs, 0 ≤ wt i) → 1 ≤ z → (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) → 0 ≤ X →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 - η₀) →
      (∀ w : ℝ, 1 < w → ∑ p ∈ P.filter (fun p : ℕ => w < p ∧ (p : ℝ) ≤ w ^ 2), g p ≤ C₀) →
      let S : Finset ℕ → ℝ := fun D => ∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i
      let rem : Finset ℕ → ℝ := fun D => S D - X * ∏ p ∈ D, g p
      let sifted : ℝ := ∑ i ∈ objs with ∀ p ∈ P, ¬ bad p i, wt i
      let main : ℝ := X * ∏ p ∈ P, (1 - g p)
      (∀ h : ℕ, Even h → h₀ ≤ h →
        |sifted - main| ≤
          K * Real.exp (-(h : ℝ)) * main +
            K * ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2), |rem D|) ∧
      sifted ≤ K * main + K * ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ 10, |rem D|
end Erdos408
end

section
open Finset Real
namespace Erdos408
namespace BlockSieve
noncomputable def trunc (h : ℕ) (E : Finset ℕ) : ℝ :=
  if E.card ≤ h then (-1) ^ E.card else 0
noncomputable def layer (h : ℕ) (E : Finset ℕ) : ℝ :=
  if E.card = h + 1 then 1 else 0
theorem abs_trunc_le (h: ℕ) (E: Finset ℕ): |trunc h E| ≤ 1 := by
  unfold trunc; split_ifs <;> simp
theorem abs_layer_le (h: ℕ) (E: Finset ℕ): |layer h E| ≤ 1 := by
  unfold layer; split_ifs <;> simp
theorem sum_range_choose_trunc (t h: ℕ) :
    ∑ m ∈ range (t + 1), (if m ≤ h then (t.choose m : ℝ) * (-1) ^ m else 0) =
      ∑ m ∈ range (h + 1), (-1) ^ m * (t.choose m : ℝ) := by
  have hN : ∀ N, t + 1 ≤ N → h + 1 ≤ N →
      ∑ m ∈ range N, (if m ≤ h then (t.choose m : ℝ) * (-1) ^ m else 0) =
        ∑ m ∈ range (h + 1), (-1) ^ m * (t.choose m : ℝ) := by
    intro N htN hhN
    rw [← sum_subset (range_subset_range.2 hhN)]
    · exact sum_congr rfl fun m hm => by
        rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hm), mul_comm]
    · intro m _ hm
      rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hm)]
  rw [← hN (t + h + 2) (by omega) (by omega)]
  refine (sum_subset (range_subset_range.2 (by omega)) fun m _ hm => ?_)
  rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hm)]
  simp
theorem bonferroni {h: ℕ} (hh: Even h) (T: Finset ℕ) :
    (if T = ∅ then (1 : ℝ) else 0) ≤ ∑ E ∈ T.powerset, trunc h E ∧
      ∑ E ∈ T.powerset, trunc h E ≤
        (if T = ∅ then (1 : ℝ) else 0) + ∑ E ∈ T.powerset, layer h E := by
  have hU := sum_powerset_apply_card (fun a => if a ≤ h then (-1 : ℝ) ^ a else 0) (x := T)
  have hE := sum_powerset_apply_card (fun a => if a = h + 1 then (1 : ℝ) else 0) (x := T)
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range] at hU hE
  simp only [trunc, layer, hU, hE, sum_range_choose_trunc]
  rcases Nat.eq_zero_or_pos T.card with h0 | h0
  · rw [card_eq_zero.mp h0, sum_range_succ']
    simp
  · obtain ⟨n, hn⟩ : ∃ n, T.card = n + 1 := ⟨T.card - 1, by omega⟩
    have hT : T ≠ ∅ := fun hT => by simp [hT] at h0
    have halt := Int.alternating_sum_range_choose_eq_choose (n := n) (m := h)
    have halt' : ∑ m ∈ range (h + 1), (-1 : ℝ) ^ m * ((n + 1).choose m : ℝ) =
        (n.choose h : ℝ) := by
      rw [hh.neg_one_pow, one_mul] at halt
      exact_mod_cast halt
    have hlayer : (if h + 1 < n + 1 + 1 then (((n + 1).choose (h + 1) : ℕ) : ℝ) else 0) =
        ((n + 1).choose (h + 1) : ℝ) := by
      split_ifs with hm
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    rw [ite_eq_right hT, hn, halt', hlayer, Nat.choose_succ_succ, Nat.cast_add]
    have : (0 : ℝ) ≤ n.choose (h + 1) := by positivity
    exact ⟨by positivity, by linarith⟩
theorem sum_powerset_mul_prod_boole (B: Finset ℕ) (q: ℕ → Prop) [DecidablePred q]
    (f : Finset ℕ → ℝ) :
    ∑ E ∈ B.powerset, f E * ∏ p ∈ E, (if q p then (1 : ℝ) else 0) =
      ∑ E ∈ (B.filter q).powerset, f E := by
  simp only [prod_boole, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext E
  simp only [mem_filter, mem_powerset, subset_iff]
  exact ⟨fun h p hp => ⟨h.1 hp, h.2 p hp⟩, fun h => ⟨fun p hp => (h hp).1, fun p hp => (h hp).2⟩⟩
theorem bonferroni_boole {h: ℕ} (hh: Even h) (B: Finset ℕ) (q: ℕ → Prop) [DecidablePred q] :
    (if ∀ p ∈ B, ¬ q p then (1 : ℝ) else 0) ≤
        ∑ E ∈ B.powerset, trunc h E * ∏ p ∈ E, (if q p then (1 : ℝ) else 0) ∧
      ∑ E ∈ B.powerset, trunc h E * ∏ p ∈ E, (if q p then (1 : ℝ) else 0) ≤
        (if ∀ p ∈ B, ¬ q p then (1 : ℝ) else 0) +
          ∑ E ∈ B.powerset, layer h E * ∏ p ∈ E, (if q p then (1 : ℝ) else 0) := by
  simp only [sum_powerset_mul_prod_boole, ← filter_eq_empty_iff]
  exact bonferroni hh _
theorem sum_prod_measure {B E: Finset ℕ} (hE: E ⊆ B) (g: ℕ → ℝ) :
    ∑ T ∈ B.powerset with E ⊆ T, (∏ p ∈ T, g p) * ∏ p ∈ B \ T, (1 - g p) = ∏ p ∈ E, g p := by
  have key := prod_add g (fun p => if p ∈ E then 0 else 1 - g p) B
  rw [prod_congr rfl fun p _ => show (g p + if p ∈ E then 0 else 1 - g p) =
      if p ∈ E then g p else 1 by split_ifs <;> ring, prod_ite_mem, inter_eq_right.2 hE] at key
  rw [key, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with hET
  · congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [ite_eq_right fun hpE => (mem_sdiff.1 hp).2 (hET hpE)]
  · obtain ⟨p, hpE, hpT⟩ := not_subset.1 hET
    rw [prod_eq_zero (i := p) (mem_sdiff.2 ⟨hE hpE, hpT⟩) (by simp [hpE]), mul_zero]
theorem bonferroni_model {h: ℕ} (hh: Even h) (B: Finset ℕ) (g: ℕ → ℝ)
    (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p ≤ 1) :
    ∏ p ∈ B, (1 - g p) ≤ ∑ E ∈ B.powerset, trunc h E * ∏ p ∈ E, g p ∧
      ∑ E ∈ B.powerset, trunc h E * ∏ p ∈ E, g p ≤
        ∏ p ∈ B, (1 - g p) + ∑ E ∈ B.powerset, layer h E * ∏ p ∈ E, g p := by
  set μ : Finset ℕ → ℝ := fun T => (∏ p ∈ T, g p) * ∏ p ∈ B \ T, (1 - g p)
  have hμ : ∀ T ∈ B.powerset, 0 ≤ μ T := fun T hT => mul_nonneg
    (prod_nonneg fun p hp => (hg p (mem_powerset.1 hT hp)).1)
    (prod_nonneg fun p hp => sub_nonneg.2 (hg p (mem_sdiff.1 hp).1).2)
  have hint : ∀ f : Finset ℕ → ℝ, ∑ E ∈ B.powerset, f E * ∏ p ∈ E, g p =
      ∑ T ∈ B.powerset, μ T * ∑ E ∈ T.powerset, f E := by
    intro f
    simp only [mul_sum]
    rw [sum_comm' (t' := B.powerset) (s' := fun E => B.powerset.filter (E ⊆ ·))]
    · refine sum_congr rfl fun E hE => ?_
      rw [← sum_prod_measure (mem_powerset.1 hE) g, mul_sum]
      exact sum_congr rfl fun T _ => mul_comm _ _
    · intro T E
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩
  have hempty : ∏ p ∈ B, (1 - g p) = ∑ T ∈ B.powerset, μ T * if T = ∅ then 1 else 0 := by
    simp [μ, mul_ite, sum_ite_eq']
  rw [hint, hint, hempty, ← sum_add_distrib]
  constructor
  · exact sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (bonferroni hh T).1 (hμ T hT)
  · exact sum_le_sum fun T hT => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (bonferroni hh T).2 (hμ T hT)
theorem sum_layer_le (B: Finset ℕ) (g: ℕ → ℝ) (hg: ∀ p ∈ B, 0 ≤ g p) (h: ℕ) :
    ∑ E ∈ B.powerset, layer h E * ∏ p ∈ E, g p ≤
      exp (exp 1 * ∑ p ∈ B, g p) * exp (-((h + 1 : ℕ) : ℝ)) := by
  have hexp : exp ((h + 1 : ℕ) : ℝ) * ∑ E ∈ B.powerset, layer h E * ∏ p ∈ E, g p ≤
      exp (exp 1 * ∑ p ∈ B, g p) :=
    calc exp ((h + 1 : ℕ) : ℝ) * ∑ E ∈ B.powerset, layer h E * ∏ p ∈ E, g p
        = ∑ E ∈ B.powerset, layer h E * ∏ p ∈ E, exp 1 * g p := by
          rw [mul_sum]
          refine sum_congr rfl fun E _ => ?_
          rw [prod_mul_distrib, prod_const]
          unfold layer
          split_ifs with hE
          · rw [hE, ← exp_nat_mul, mul_one]; ring
          · ring
      _ ≤ ∑ E ∈ B.powerset, ∏ p ∈ E, exp 1 * g p := sum_le_sum fun E hE => by
          have : 0 ≤ ∏ p ∈ E, exp 1 * g p :=
            prod_nonneg fun p hp => mul_nonneg (exp_pos 1).le (hg p (mem_powerset.1 hE hp))
          unfold layer
          split_ifs <;> linarith
      _ = ∏ p ∈ B, (1 + exp 1 * g p) := (prod_one_add B).symm
      _ ≤ ∏ p ∈ B, exp (exp 1 * g p) :=
          prod_le_prod₀ (fun p hp => by have := hg p hp; positivity)
            fun p _ => by linarith [add_one_le_exp (exp 1 * g p)]
      _ = exp (exp 1 * ∑ p ∈ B, g p) := by rw [mul_sum, exp_sum]
  rwa [← le_div_iff₀' (exp_pos _), div_eq_mul_inv, ← exp_neg] at hexp
theorem exp_le_prod_one_sub (B: Finset ℕ) (g: ℕ → ℝ) {η₀: ℝ} (hη: 0 < η₀)
    (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p ≤ 1 - η₀) :
    exp (-(∑ p ∈ B, g p) / η₀) ≤ ∏ p ∈ B, (1 - g p) := by
  rw [neg_div, div_eq_mul_inv, sum_mul, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun p _ => (exp_pos _).le) fun p hp => ?_
  obtain ⟨h0, h1⟩ := hg p hp
  have hpos : 0 < 1 - g p := by linarith
  have hlog := one_sub_inv_le_log_of_pos hpos
  have hdiv : g p / (1 - g p) ≤ g p / η₀ := div_le_div_of_nonneg_left h0 hη (by linarith)
  have hinv : 1 - (1 - g p)⁻¹ = -(g p / (1 - g p)) := by field_simp; ring
  calc exp (-(g p * η₀⁻¹)) ≤ exp (log (1 - g p)) :=
      exp_le_exp.2 (by rw [← div_eq_mul_inv]; linarith)
    _ = 1 - g p := exp_log hpos
theorem prod_sub_prod_le (J: Finset ℕ) {a b e: ℕ → ℝ} (ha: ∀ j ∈ J, 0 ≤ a j)
    (hab : ∀ j ∈ J, a j ≤ b j) (he : ∀ j ∈ J, b j - a j ≤ e j) :
    ∏ j ∈ J, b j - ∏ j ∈ J, a j ≤ ∑ k ∈ J, e k * ∏ j ∈ J.erase k, b j := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    have ih := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hab j (mem_insert_of_mem hj)) (fun j hj => he j (mem_insert_of_mem hj))
    have hsum : ∑ k ∈ J, e k * ∏ j ∈ (insert i J).erase k, b j =
        b i * ∑ k ∈ J, e k * ∏ j ∈ J.erase k, b j := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [erase_insert_of_ne fun h => hi (by rw [h]; exact hk),
        prod_insert fun h => hi (mem_of_mem_erase h)]
      ring
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi, hsum]
    have hai := ha i (mem_insert_self i J)
    have hbi := hab i (mem_insert_self i J)
    have hei := he i (mem_insert_self i J)
    have hb : ∀ j ∈ J, 0 ≤ b j := fun j hj =>
      (ha j (mem_insert_of_mem hj)).trans (hab j (mem_insert_of_mem hj))
    have hbJ : 0 ≤ ∏ j ∈ J, b j := prod_nonneg hb
    have hS : 0 ≤ ∑ k ∈ J, e k * ∏ j ∈ J.erase k, b j := sum_nonneg fun k hk =>
      mul_nonneg (by linarith [he k (mem_insert_of_mem hk), hab k (mem_insert_of_mem hk)])
        (prod_nonneg fun j hj => hb j (mem_of_mem_erase hj))
    nlinarith [mul_le_mul_of_nonneg_right hei hbJ, mul_le_mul_of_nonneg_left ih hai,
      mul_le_mul_of_nonneg_right hbi hS]
theorem prod_add_ite {J: Finset ℕ} {k: ℕ} (hk: k ∈ J) (A B: ℕ → ℝ) :
    ∏ j ∈ J, (A j + if j = k then B j else 0) =
      ∏ j ∈ J, A j + ∏ j ∈ J, (if j = k then B j else A j) := by
  have h₁ : ∏ j ∈ J.erase k, (A j + if j = k then B j else 0) = ∏ j ∈ J.erase k, A j :=
    prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  have h₂ : ∏ j ∈ J.erase k, (if j = k then B j else A j) = ∏ j ∈ J.erase k, A j :=
    prod_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  rw [← mul_prod_erase J (fun j => A j + if j = k then B j else 0) hk,
    ← mul_prod_erase J A hk, ← mul_prod_erase J (fun j => if j = k then B j else A j) hk, h₁, h₂]
  simp only [ite_true]
  ring
theorem sum_powerset_prod_blocks (β: ℕ → ℕ) (J P: Finset ℕ) (hP: ∀ p ∈ P, β p ∈ J)
    (F : ℕ → Finset ℕ → ℝ) :
    ∑ D ∈ P.powerset, ∏ j ∈ J, F j (D.filter (β · = j)) =
      ∏ j ∈ J, ∑ E ∈ (P.filter (β · = j)).powerset, F j E := by
  induction P using Finset.induction_on generalizing F with
  | empty => simp
  | insert a P ha ih =>
    have hP' : ∀ p ∈ P, β p ∈ J := fun p hp => hP p (mem_insert_of_mem hp)
    have hj : β a ∈ J := hP a (mem_insert_self a P)
    have hD : ∀ D ∈ P.powerset, ∏ j ∈ J, F j ((insert a D).filter (β · = j)) =
        ∏ j ∈ J, (if j = β a then fun E => F j (insert a E) else F j) (D.filter (β · = j)) :=
      fun D _ => prod_congr rfl fun j _ => by
        rw [filter_insert]
        by_cases h : j = β a
        · rw [ite_eq_left h.symm, ite_eq_left h]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    have hE : ∀ j ∈ J, ∑ E ∈ ((insert a P).filter (β · = j)).powerset, F j E =
        ∑ E ∈ (P.filter (β · = j)).powerset, F j E +
          if j = β a then ∑ E ∈ (P.filter (β · = j)).powerset, F j (insert a E) else 0 := by
      intro j _
      rw [filter_insert]
      by_cases h : j = β a
      · rw [ite_eq_left h.symm, ite_eq_left h,
          sum_powerset_insert fun h' => ha (mem_filter.1 h').1]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, add_zero]
    have hF : ∀ j ∈ J, ∑ E ∈ (P.filter (β · = j)).powerset,
        (if j = β a then fun E => F j (insert a E) else F j) E =
          if j = β a then ∑ E ∈ (P.filter (β · = j)).powerset, F j (insert a E)
          else ∑ E ∈ (P.filter (β · = j)).powerset, F j E := by
      intro j _
      split_ifs <;> rfl
    rw [sum_powerset_insert ha, sum_congr rfl hD, ih hP', ih hP', prod_congr rfl hE,
      prod_congr rfl hF, prod_add_ite hj]
noncomputable def blk (z : ℝ) (p : ℕ) : ℕ :=
  Nat.log 2 ⌊Real.log z / Real.log p⌋₊
theorem blk_spec {z: ℝ} {p: ℕ} (hp: p.Prime) (hpz: (p: ℝ) ≤ z) :
    2 ^ blk z p * Real.log p ≤ Real.log z ∧ Real.log z < 2 ^ (blk z p + 1) * Real.log p := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hy : 1 ≤ Real.log z / Real.log p := by
    rw [le_div_iff₀ hlogp, one_mul]
    exact Real.log_le_log (by exact_mod_cast hp.pos) hpz
  have hn : ⌊Real.log z / Real.log p⌋₊ ≠ 0 := (Nat.floor_pos.2 hy).ne'
  constructor
  · have h₁ : ((2 ^ blk z p : ℕ) : ℝ) ≤ Real.log z / Real.log p :=
      (Nat.cast_le.2 (Nat.pow_log_le_self 2 hn)).trans (Nat.floor_le (by linarith))
    rw [le_div_iff₀ hlogp] at h₁
    exact_mod_cast h₁
  · have h₂ : Real.log z / Real.log p < ((2 ^ (blk z p + 1) : ℕ) : ℝ) :=
      calc Real.log z / Real.log p < (⌊Real.log z / Real.log p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        _ ≤ _ := by exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) one_lt_two _
    rw [div_lt_iff₀ hlogp] at h₂
    exact_mod_cast h₂
theorem sum_block_le {P: Finset ℕ} {z C₀: ℝ} {g: ℕ → ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hC : ∀ w : ℝ, 1 < w → ∑ p ∈ P.filter (fun p : ℕ => w < p ∧ (p : ℝ) ≤ w ^ 2), g p ≤ C₀)
    (j : ℕ) : ∑ p ∈ P.filter (blk z · = j), g p ≤ C₀ := by
  rcases (P.filter (blk z · = j)).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · rw [h, sum_empty]
    exact (sum_nonneg fun p hp => hg p (mem_filter.1 hp).1).trans (hC 2 one_lt_two)
  obtain ⟨hp₀P, rfl⟩ := mem_filter.1 hp₀
  have hlogz : 0 < Real.log z := by
    have := (blk_spec (hP p₀ hp₀P).1 (hP p₀ hp₀P).2).1
    have : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast (hP p₀ hp₀P).1.one_lt)
    nlinarith [pow_pos (two_pos (α := ℝ)) (blk z p₀)]
  set y := Real.log z / 2 ^ (blk z p₀ + 1)
  have hw : 1 < exp y := one_lt_exp_iff.2 (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => hg p (mem_filter.1 hp).1).trans
    (hC (exp y) hw)
  obtain ⟨hpP, hpj⟩ := mem_filter.1 hp
  obtain ⟨hlo, hhi⟩ := blk_spec (hP p hpP).1 (hP p hpP).2
  rw [hpj] at hlo hhi
  have hp : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).1.pos
  refine mem_filter.2 ⟨hpP, (Real.lt_log_iff_exp_lt hp).1 ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity), mul_comm]
    exact hhi
  · rw [sq, ← exp_add, ← Real.log_le_iff_le_exp hp]
    have : y + y = Real.log z / 2 ^ blk z p₀ := by
      simp only [y, pow_succ]
      field_simp
      ring
    rw [this, le_div_iff₀ (by positivity), mul_comm]
    exact hlo
theorem sum_range_div_two_pow_le (h N: ℕ) :
    ∑ j ∈ range N, (((j + 1) * h + 1 : ℕ) : ℝ) / 2 ^ j ≤ 4 * h + 2 := by
  have hid : ∀ N : ℕ, ∑ j ∈ range N, ((j : ℝ) + 1) / 2 ^ j + (2 * N + 4) / 2 ^ N = 4 := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      have : ((N : ℝ) + 1) / 2 ^ N + (2 * ((N : ℝ) + 1) + 4) / (2 ^ N * 2) =
          (2 * N + 4) / 2 ^ N := by
        field_simp
        ring
      push_cast
      rw [sum_range_succ, pow_succ]
      linarith
  have hsplit : ∑ j ∈ range N, (((j + 1) * h + 1 : ℕ) : ℝ) / 2 ^ j =
      h * ∑ j ∈ range N, ((j : ℝ) + 1) / 2 ^ j + ∑ j ∈ range N, (1 / (2 : ℝ)) ^ j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rw [div_pow, one_pow]
    ring
  have h₁ : ∑ j ∈ range N, ((j : ℝ) + 1) / 2 ^ j ≤ 4 := by
    have : 0 ≤ (2 * (N : ℝ) + 4) / 2 ^ N := by positivity
    linarith [hid N]
  rw [hsplit]
  nlinarith [sum_geometric_two_le N, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
theorem prod_le_of_card_block_le {P D: Finset ℕ} {z: ℝ} (hz: 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) (hD : D ⊆ P) (h : ℕ)
    (hcard : ∀ j ∈ P.image (blk z), (D.filter (blk z · = j)).card ≤ (j + 1) * h + 1) :
    ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2) := by
  have hpos : ∀ p ∈ D, 0 < (p : ℝ) := fun p hp => by exact_mod_cast (hP p (hD hp)).1.pos
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg hz
  have hmap : ∀ p ∈ D, blk z p ∈ P.image (blk z) := fun p hp => mem_image_of_mem _ (hD hp)
  have hfib : ∀ j ∈ P.image (blk z), ∑ p ∈ D with blk z p = j, Real.log p ≤
      (((j + 1) * h + 1 : ℕ) : ℝ) / 2 ^ j * Real.log z := by
    intro j hj
    calc ∑ p ∈ D with blk z p = j, Real.log p
        ≤ ∑ p ∈ D with blk z p = j, Real.log z / 2 ^ j := sum_le_sum fun p hp => by
          obtain ⟨hpD, rfl⟩ := mem_filter.1 hp
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact (blk_spec (hP p (hD hpD)).1 (hP p (hD hpD)).2).1
      _ = (D.filter (blk z · = j)).card * (Real.log z / 2 ^ j) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((j + 1) * h + 1 : ℕ) : ℝ) * (Real.log z / 2 ^ j) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j hj) (by positivity)
      _ = _ := by ring
  obtain ⟨N, hN⟩ : ∃ N, P.image (blk z) ⊆ range N :=
    ⟨(P.image (blk z)).sup id + 1, fun j hj => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hj))⟩
  have hlog : Real.log (∏ p ∈ D, (p : ℝ)) ≤ ((4 * h + 2 : ℕ) : ℝ) * Real.log z :=
    calc Real.log (∏ p ∈ D, (p : ℝ))
        = ∑ j ∈ P.image (blk z), ∑ p ∈ D with blk z p = j, Real.log p := by
          rw [Real.log_prod fun p hp => (hpos p hp).ne', sum_fiberwise_of_maps_to hmap]
      _ ≤ ∑ j ∈ P.image (blk z), (((j + 1) * h + 1 : ℕ) : ℝ) / 2 ^ j * Real.log z :=
          sum_le_sum hfib
      _ = (∑ j ∈ P.image (blk z), (((j + 1) * h + 1 : ℕ) : ℝ) / 2 ^ j) * Real.log z := by
          rw [sum_mul]
      _ ≤ (4 * h + 2) * Real.log z := mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity).trans
            (sum_range_div_two_pow_le h N)) hlogz
      _ = _ := by push_cast; ring
  push_cast
  rw [← Real.exp_log (prod_pos hpos), ← Real.exp_log (by linarith : (0 : ℝ) < z), ← exp_nat_mul]
  exact exp_le_exp.2 hlog
noncomputable def blockU (z : ℝ) (P : Finset ℕ) (h j : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ E ∈ (P.filter (blk z · = j)).powerset, trunc ((j + 1) * h) E * ∏ p ∈ E, x p
noncomputable def blockE (z : ℝ) (P : Finset ℕ) (h j : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ E ∈ (P.filter (blk z · = j)).powerset, layer ((j + 1) * h) E * ∏ p ∈ E, x p
noncomputable def upperCoeff (z : ℝ) (J : Finset ℕ) (h : ℕ) (D : Finset ℕ) : ℝ :=
  ∏ j ∈ J, trunc ((j + 1) * h) (D.filter (blk z · = j))
noncomputable def corrCoeff (z : ℝ) (J : Finset ℕ) (h k : ℕ) (D : Finset ℕ) : ℝ :=
  ∏ j ∈ J, (if j = k then layer ((j + 1) * h) else trunc ((j + 1) * h)) (D.filter (blk z · = j))
noncomputable def lowerCoeff (z : ℝ) (J : Finset ℕ) (h : ℕ) (D : Finset ℕ) : ℝ :=
  upperCoeff z J h D - ∑ k ∈ J, corrCoeff z J h k D
theorem sum_prod_blocks_mul {z: ℝ} {J P: Finset ℕ} (hJ: ∀ p ∈ P, blk z p ∈ J)
    (f : ℕ → Finset ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ D ∈ P.powerset, (∏ j ∈ J, f j (D.filter (blk z · = j))) * ∏ p ∈ D, x p =
      ∏ j ∈ J, ∑ E ∈ (P.filter (blk z · = j)).powerset, f j E * ∏ p ∈ E, x p := by
  rw [← sum_powerset_prod_blocks (blk z) J P hJ fun j E => f j E * ∏ p ∈ E, x p]
  refine sum_congr rfl fun D hD => ?_
  rw [prod_mul_distrib, prod_fiberwise_of_maps_to fun p hp => hJ p (mem_powerset.1 hD hp)]
theorem sum_upperCoeff_mul {z: ℝ} {J P: Finset ℕ} (hJ: ∀ p ∈ P, blk z p ∈ J) (h: ℕ)
    (x : ℕ → ℝ) :
    ∑ D ∈ P.powerset, upperCoeff z J h D * ∏ p ∈ D, x p = ∏ j ∈ J, blockU z P h j x :=
  sum_prod_blocks_mul hJ _ x
theorem sum_lowerCoeff_mul {z: ℝ} {J P: Finset ℕ} (hJ: ∀ p ∈ P, blk z p ∈ J) (h: ℕ)
    (x : ℕ → ℝ) :
    ∑ D ∈ P.powerset, lowerCoeff z J h D * ∏ p ∈ D, x p =
      ∏ j ∈ J, blockU z P h j x - ∑ k ∈ J, blockE z P h k x * ∏ j ∈ J.erase k, blockU z P h j x := by
  have hcorr : ∀ k ∈ J, ∑ D ∈ P.powerset, corrCoeff z J h k D * ∏ p ∈ D, x p =
      blockE z P h k x * ∏ j ∈ J.erase k, blockU z P h j x := by
    intro k hk
    simp only [corrCoeff]
    rw [sum_prod_blocks_mul hJ, ← mul_prod_erase J _ hk, ite_eq_left rfl]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [ite_eq_right (ne_of_mem_erase hj)]
    rfl
  simp only [lowerCoeff, sub_mul, sum_mul, sum_sub_distrib]
  rw [sum_upperCoeff_mul hJ, sum_comm, sum_congr rfl hcorr]
theorem trunc_ne_zero {n: ℕ} {E: Finset ℕ} (h: trunc n E ≠ 0): E.card ≤ n := by
  unfold trunc at h
  split_ifs at h with hE
  · exact hE
  · exact absurd rfl h
theorem layer_ne_zero {n: ℕ} {E: Finset ℕ} (h: layer n E ≠ 0): E.card = n + 1 := by
  unfold layer at h
  split_ifs at h with hE
  · exact hE
  · exact absurd rfl h
theorem abs_upperCoeff_le (z: ℝ) (J: Finset ℕ) (h: ℕ) (D: Finset ℕ) :
    |upperCoeff z J h D| ≤ 1 := by
  rw [upperCoeff, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_trunc_le _ _
theorem abs_corrCoeff_le (z: ℝ) (J: Finset ℕ) (h k: ℕ) (D: Finset ℕ) :
    |corrCoeff z J h k D| ≤ 1 := by
  rw [corrCoeff, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
  split_ifs
  exacts [abs_layer_le _ _, abs_trunc_le _ _]
theorem card_le_of_upperCoeff_ne_zero {z: ℝ} {J: Finset ℕ} {h: ℕ} {D: Finset ℕ}
    (hD : upperCoeff z J h D ≠ 0) : ∀ j ∈ J, (D.filter (blk z · = j)).card ≤ (j + 1) * h :=
  fun j hj => trunc_ne_zero (prod_ne_zero_iff.1 hD j hj)
theorem card_of_corrCoeff_ne_zero {z: ℝ} {J: Finset ℕ} {h k: ℕ} {D: Finset ℕ}
    (hD : corrCoeff z J h k D ≠ 0) : ∀ j ∈ J,
      (j = k → (D.filter (blk z · = j)).card = (j + 1) * h + 1) ∧
        (j ≠ k → (D.filter (blk z · = j)).card ≤ (j + 1) * h) := by
  intro j hj
  have := prod_ne_zero_iff.1 hD j hj
  refine ⟨fun hjk => ?_, fun hjk => ?_⟩
  · rw [ite_eq_left hjk] at this
    exact layer_ne_zero this
  · rw [ite_eq_right hjk] at this
    exact trunc_ne_zero this
theorem lowerCoeff_spec (z: ℝ) (J: Finset ℕ) (h: ℕ) (D: Finset ℕ) :
    |lowerCoeff z J h D| ≤ 1 ∧ (lowerCoeff z J h D ≠ 0 →
      ∀ j ∈ J, (D.filter (blk z · = j)).card ≤ (j + 1) * h + 1) := by
  by_cases hk : ∃ k ∈ J, corrCoeff z J h k D ≠ 0
  · obtain ⟨k, hkJ, hk⟩ := hk
    have hother : ∀ k' ∈ J, k' ≠ k → corrCoeff z J h k' D = 0 := by
      intro k' _ hne
      by_contra h'
      have := (card_of_corrCoeff_ne_zero h' k hkJ).2 (Ne.symm hne)
      have := (card_of_corrCoeff_ne_zero hk k hkJ).1 rfl
      omega
    have hU : upperCoeff z J h D = 0 := by
      by_contra h'
      have := card_le_of_upperCoeff_ne_zero h' k hkJ
      have := (card_of_corrCoeff_ne_zero hk k hkJ).1 rfl
      omega
    rw [lowerCoeff, hU, sum_eq_single_of_mem k hkJ hother, zero_sub, abs_neg]
    refine ⟨abs_corrCoeff_le z J h k D, fun _ j hj => ?_⟩
    by_cases hjk : j = k
    · exact ((card_of_corrCoeff_ne_zero hk j hj).1 hjk).le
    · exact ((card_of_corrCoeff_ne_zero hk j hj).2 hjk).trans (Nat.le_succ _)
  · push Not at hk
    rw [lowerCoeff, sum_eq_zero hk, sub_zero]
    exact ⟨abs_upperCoeff_le z J h D, fun hD j hj =>
      (card_le_of_upperCoeff_ne_zero hD j hj).trans (Nat.le_succ _)⟩
theorem abs_sum_coeff_mul_le {P: Finset ℕ} {c r: Finset ℕ → ℝ} {Z: ℝ}
    (hc : ∀ D ∈ P.powerset, |c D| ≤ 1)
    (hlev : ∀ D ∈ P.powerset, c D ≠ 0 → ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Z) :
    |∑ D ∈ P.powerset, c D * r D| ≤
      ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Z, |r D| := by
  rw [← sum_filter_of_ne fun D hD h => hlev D hD (left_ne_zero_of_mul h)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc D (mem_filter.1 hD).1)
noncomputable def blockError (z : ℝ) (P : Finset ℕ) (K : ℝ) (h : ℕ) : ℝ :=
  ∑ j ∈ P.image (blk z), K * exp (-(((j + 1) * h + 1 : ℕ) : ℝ))
theorem blockError_le {z K: ℝ} {P: Finset ℕ} (hK: 0 ≤ K) {h: ℕ} (h1: 1 ≤ h) :
    blockError z P K h ≤ K * exp (-(h : ℝ)) := by
  have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  have hterm : ∀ j : ℕ, exp (-(((j + 1) * h + 1 : ℕ) : ℝ)) ≤ exp (-(h : ℝ)) * (1 / 2) ^ (j + 1) := by
    intro j
    calc exp (-(((j + 1) * h + 1 : ℕ) : ℝ))
        ≤ exp (-(h : ℝ) + ((j + 1 : ℕ) : ℝ) * (-1)) := exp_le_exp.2 (by
          have : (1 : ℝ) ≤ h := by exact_mod_cast h1
          push_cast
          nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      _ = exp (-(h : ℝ)) * exp (-1) ^ (j + 1) := by rw [exp_add, exp_nat_mul]
      _ ≤ exp (-(h : ℝ)) * (1 / 2) ^ (j + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h2 _) (exp_pos _).le
  obtain ⟨N, hN⟩ : ∃ N, P.image (blk z) ⊆ range N :=
    ⟨(P.image (blk z)).sup id + 1, fun j hj => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hj))⟩
  have hgeom : ∑ j ∈ range N, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have := sum_geometric_two_le N
    simp only [pow_succ, ← sum_mul]
    linarith
  calc blockError z P K h
      ≤ ∑ j ∈ P.image (blk z), K * (exp (-(h : ℝ)) * (1 / 2) ^ (j + 1)) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm j) hK
    _ ≤ ∑ j ∈ range N, K * (exp (-(h : ℝ)) * (1 / 2) ^ (j + 1)) :=
        sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity
    _ = K * exp (-(h : ℝ)) * ∑ j ∈ range N, (1 / 2 : ℝ) ^ (j + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ K * exp (-(h : ℝ)) := mul_le_of_le_one_right (by positivity) hgeom
theorem sifted_bounds {ι: Type} (objs: Finset ι) (wt: ι → ℝ) (P: Finset ℕ) (z X: ℝ)
    (bad : ℕ → ι → Prop) [∀ p i, Decidable (bad p i)] (g : ℕ → ℝ) {η₀ C₀ : ℝ} (hη : 0 < η₀)
    (hwt : ∀ i ∈ objs, 0 ≤ wt i) (hz : 1 ≤ z) (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z)
    (hX : 0 ≤ X) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 - η₀)
    (hC : ∀ w : ℝ, 1 < w → ∑ p ∈ P.filter (fun p : ℕ => w < p ∧ (p : ℝ) ≤ w ^ 2), g p ≤ C₀)
    {h : ℕ} (hh : Even h) :
    (∑ i ∈ objs with ∀ p ∈ P, ¬ bad p i, wt i) ≤
        X * (∏ p ∈ P, (1 - g p)) * exp (blockError z P (exp (exp 1 * C₀ + C₀ / η₀)) h) +
          ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2),
            |(∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p| ∧
      (blockError z P (exp (exp 1 * C₀ + C₀ / η₀)) h ≤ 1 →
        X * (∏ p ∈ P, (1 - g p)) * (1 - blockError z P (exp (exp 1 * C₀ + C₀ / η₀)) h) -
            ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2),
              |(∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p| ≤
          ∑ i ∈ objs with ∀ p ∈ P, ¬ bad p i, wt i) := by
  set K₂ := exp (exp 1 * C₀ + C₀ / η₀)
  set σ := blockError z P K₂ h
  set R := ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ z ^ (4 * h + 2),
    |(∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p|
  set J := P.image (blk z)
  have hJ : ∀ p ∈ P, blk z p ∈ J := fun p hp => mem_image_of_mem _ hp
  have hev : ∀ j, Even ((j + 1) * h) := fun j => hh.mul_left _
  have heval : ∀ c : Finset ℕ → ℝ, ∑ i ∈ objs, wt i *
      ∑ D ∈ P.powerset, c D * ∏ p ∈ D, (if bad p i then (1 : ℝ) else 0) =
        X * ∑ D ∈ P.powerset, c D * ∏ p ∈ D, g p +
          ∑ D ∈ P.powerset, c D * ((∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p) := by
    intro c
    simp only [prod_boole, mul_ite, mul_one, mul_zero, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    rw [show ∀ G S : ℝ, X * (c D * G) + c D * (S - X * G) = c D * S from fun _ _ => by ring,
      sum_filter, mul_sum]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
  have hR : ∀ c : Finset ℕ → ℝ, (∀ D ∈ P.powerset, |c D| ≤ 1) →
      (∀ D ∈ P.powerset, c D ≠ 0 → ∀ j ∈ J, (D.filter (blk z · = j)).card ≤ (j + 1) * h + 1) →
      |∑ D ∈ P.powerset, c D * ((∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p)| ≤ R :=
    fun c hc hcard => abs_sum_coeff_mul_le hc fun D hD hne =>
      prod_le_of_card_block_le hz hP (mem_powerset.1 hD) h (hcard D hD hne)
  have hRU := hR (upperCoeff z J h) (fun D _ => abs_upperCoeff_le z J h D) fun D _ hD j hj =>
    (card_le_of_upperCoeff_ne_zero hD j hj).trans (Nat.le_succ _)
  have hRV := hR (lowerCoeff z J h) (fun D _ => (lowerCoeff_spec z J h D).1) fun D _ =>
    (lowerCoeff_spec z J h D).2
  have hsift : (∑ i ∈ objs with ∀ p ∈ P, ¬ bad p i, wt i) = ∑ i ∈ objs, wt i *
      ∏ j ∈ J, (if ∀ p ∈ P.filter (blk z · = j), ¬ bad p i then (1 : ℝ) else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    have hiff : (∀ j ∈ J, ∀ p ∈ P.filter (blk z · = j), ¬ bad p i) ↔ ∀ p ∈ P, ¬ bad p i :=
      ⟨fun H p hp => H _ (hJ p hp) p (mem_filter.2 ⟨hp, rfl⟩),
        fun H _ _ p hp => H p (mem_filter.1 hp).1⟩
    rw [prod_boole, if_congr hiff rfl rfl, mul_ite, mul_one, mul_zero]
  have hobj : ∀ (i : ι) (j : ℕ),
      (if ∀ p ∈ P.filter (blk z · = j), ¬ bad p i then (1 : ℝ) else 0) ≤
          blockU z P h j (fun p => if bad p i then 1 else 0) ∧
        blockU z P h j (fun p => if bad p i then 1 else 0) ≤
          (if ∀ p ∈ P.filter (blk z · = j), ¬ bad p i then (1 : ℝ) else 0) +
            blockE z P h j (fun p => if bad p i then 1 else 0) :=
    fun i j => bonferroni_boole (hev j) (P.filter (blk z · = j)) (bad · i)
  set a : ℕ → ℝ := fun j => ∏ p ∈ P.filter (blk z · = j), (1 - g p)
  set ε : ℕ → ℝ := fun j => K₂ * exp (-(((j + 1) * h + 1 : ℕ) : ℝ))
  have hgB : ∀ j, ∀ p ∈ P.filter (blk z · = j), 0 ≤ g p ∧ g p ≤ 1 := fun j p hp =>
    ⟨(hg p (mem_filter.1 hp).1).1, by linarith [(hg p (mem_filter.1 hp).1).2]⟩
  have hmodel : ∀ j, a j ≤ blockU z P h j g ∧ blockU z P h j g ≤ a j + blockE z P h j g :=
    fun j => bonferroni_model (hev j) (P.filter (blk z · = j)) g (hgB j)
  have ha : ∀ j, 0 ≤ a j := fun j => prod_nonneg fun p hp => by linarith [(hgB j p hp).2]
  have hε : ∀ j, 0 ≤ ε j := fun j => by positivity
  have hmass := sum_block_le hP (fun p hp => (hg p hp).1) hC
  have he : ∀ j, blockE z P h j g ≤ ε j * a j := by
    intro j
    have h₁ := sum_layer_le (P.filter (blk z · = j)) g (fun p hp => (hgB j p hp).1) ((j + 1) * h)
    have h₂ := exp_le_prod_one_sub (P.filter (blk z · = j)) g hη fun p hp => hg p (mem_filter.1 hp).1
    have h₃ : exp (exp 1 * ∑ p ∈ P.filter (blk z · = j), g p) ≤ exp (exp 1 * C₀) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (hmass j) (exp_pos 1).le)
    have h₄ : exp (-C₀ / η₀) ≤ exp (-(∑ p ∈ P.filter (blk z · = j), g p) / η₀) :=
      exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg (hmass j)) hη.le)
    have h₅ : exp (exp 1 * C₀) * exp (-(((j + 1) * h + 1 : ℕ) : ℝ)) =
        ε j * exp (-C₀ / η₀) := by
      simp only [ε, K₂, ← exp_add]
      congr 1
      ring
    calc blockE z P h j g ≤ exp (exp 1 * C₀) * exp (-(((j + 1) * h + 1 : ℕ) : ℝ)) :=
          h₁.trans (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
      _ = ε j * exp (-C₀ / η₀) := h₅
      _ ≤ ε j * a j := mul_le_mul_of_nonneg_left (h₄.trans h₂) (hε j)
  have hu0 : ∀ j, 0 ≤ blockU z P h j g := fun j => (ha j).trans (hmodel j).1
  have hA : ∏ j ∈ J, a j = ∏ p ∈ P, (1 - g p) := prod_fiberwise_of_maps_to hJ _
  have hA0 : 0 ≤ ∏ j ∈ J, a j := prod_nonneg fun j _ => ha j
  have hMlo : ∏ j ∈ J, a j ≤ ∏ j ∈ J, blockU z P h j g :=
    prod_le_prod₀ (fun j _ => ha j) fun j _ => (hmodel j).1
  have hMhi : ∏ j ∈ J, blockU z P h j g ≤ (∏ j ∈ J, a j) * exp σ :=
    calc ∏ j ∈ J, blockU z P h j g ≤ ∏ j ∈ J, (a j * (1 + ε j)) :=
          prod_le_prod₀ (fun j _ => hu0 j) fun j _ => by
            linarith [(hmodel j).2, he j, mul_comm (ε j) (a j)]
      _ = (∏ j ∈ J, a j) * ∏ j ∈ J, (1 + ε j) := prod_mul_distrib
      _ ≤ (∏ j ∈ J, a j) * exp σ :=
          mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum J hε) hA0
  have hcorr : ∑ k ∈ J, blockE z P h k g * ∏ j ∈ J.erase k, blockU z P h j g ≤
      σ * ∏ j ∈ J, blockU z P h j g := by
    rw [show σ = ∑ k ∈ J, ε k from rfl, sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_prod_erase J _ hk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((he k).trans (mul_le_mul_of_nonneg_left (hmodel k).1 (hε k)))
      (prod_nonneg fun j _ => hu0 j)
  constructor
  ·
    calc (∑ i ∈ objs with ∀ p ∈ P, ¬ bad p i, wt i)
        ≤ ∑ i ∈ objs, wt i * ∑ D ∈ P.powerset, upperCoeff z J h D *
            ∏ p ∈ D, (if bad p i then (1 : ℝ) else 0) := by
          rw [hsift]
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hwt i hi)
          rw [sum_upperCoeff_mul hJ]
          exact prod_le_prod₀ (fun j _ => by split_ifs <;> norm_num) fun j _ => (hobj i j).1
      _ ≤ X * (∏ p ∈ P, (1 - g p)) * exp σ + R := by
          rw [heval, sum_upperCoeff_mul hJ, ← hA, mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left hMhi hX) ((le_abs_self _).trans hRU)
  ·
    intro hσ
    calc X * (∏ p ∈ P, (1 - g p)) * (1 - σ) - R
        ≤ X * ∑ D ∈ P.powerset, lowerCoeff z J h D * ∏ p ∈ D, g p +
            ∑ D ∈ P.powerset, lowerCoeff z J h D *
              ((∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p) := by
          rw [sum_lowerCoeff_mul hJ, ← hA, mul_assoc, sub_eq_add_neg]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hX) (neg_le_of_abs_le hRV)
          nlinarith [mul_le_mul_of_nonneg_right hMlo (sub_nonneg.2 hσ)]
      _ = ∑ i ∈ objs, wt i * ∑ D ∈ P.powerset, lowerCoeff z J h D *
            ∏ p ∈ D, (if bad p i then (1 : ℝ) else 0) := (heval _).symm
      _ ≤ (∑ i ∈ objs with ∀ p ∈ P, ¬ bad p i, wt i) := by
          rw [hsift]
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hwt i hi)
          rw [sum_lowerCoeff_mul hJ, sub_le_comm]
          exact prod_sub_prod_le J (fun j _ => by split_ifs <;> norm_num)
            (fun j _ => (hobj i j).1) fun j _ => by linarith [(hobj i j).2]
end BlockSieve
open BlockSieve in
theorem blockSieve: BlockSieve := by
  intro η₀ C₀ hη
  set K₂ := exp (exp 1 * C₀ + C₀ / η₀) with hK₂_def
  refine ⟨⌈K₂⌉₊ + 1, 2 * K₂ + exp K₂, ?_⟩
  intro ι objs wt P z X bad _ g hwt hz hP hX hg hC
  dsimp only
  have hK₂ : 0 < K₂ := exp_pos _
  have hK : 1 ≤ 2 * K₂ + exp K₂ := by linarith [one_le_exp hK₂.le]
  have hmain : 0 ≤ X * ∏ p ∈ P, (1 - g p) :=
    mul_nonneg hX (prod_nonneg fun p hp => by linarith [(hg p hp).2])
  have hσ0 : ∀ h, 0 ≤ blockError z P K₂ h := fun h => sum_nonneg fun _ _ => by positivity
  have hR0 : ∀ Z : ℝ, 0 ≤ ∑ D ∈ P.powerset with ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Z,
      |(∑ i ∈ objs with ∀ p ∈ D, bad p i, wt i) - X * ∏ p ∈ D, g p| :=
    fun Z => sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · intro h hh hh₀
    obtain ⟨hU, hV⟩ := sifted_bounds objs wt P z X bad g hη hwt hz hP hX hg hC hh
    rw [← hK₂_def] at hU hV
    have hσ := blockError_le (z := z) (P := P) hK₂.le (h := h) (by omega)
    have hKh : K₂ * exp (-(h : ℝ)) ≤ 1 := by
      have hlt : K₂ < h := by
        have h₁ := Nat.le_ceil K₂
        have h₂ : ((⌈K₂⌉₊ + 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast hh₀
        push_cast at h₂
        linarith
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h : ℝ)]
    have hσ1 := hσ.trans hKh
    have hexp : exp (blockError z P K₂ h) - 1 ≤ 2 * blockError z P K₂ h := by
      have := abs_exp_sub_one_le (x := blockError z P K₂ h) (by rw [abs_of_nonneg (hσ0 h)]; exact hσ1)
      rw [abs_of_nonneg (hσ0 h)] at this
      exact (le_abs_self _).trans this
    have hV := hV hσ1
    have p₁ := mul_le_mul_of_nonneg_left hσ hmain
    have p₂ := mul_le_mul_of_nonneg_left hexp hmain
    have p₃ : 0 ≤ exp K₂ * exp (-(h : ℝ)) * (X * ∏ p ∈ P, (1 - g p)) := by positivity
    have p₅ : 0 ≤ K₂ * exp (-(h : ℝ)) * (X * ∏ p ∈ P, (1 - g p)) := by positivity
    have p₄ := le_mul_of_one_le_left (hR0 (z ^ (4 * h + 2))) hK
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨hU, -⟩ := sifted_bounds objs wt P z X bad g hη hwt hz hP hX hg hC (h := 2) even_two
    rw [← hK₂_def, show 4 * 2 + 2 = 10 from rfl] at hU
    have hσ : blockError z P K₂ 2 ≤ K₂ := (blockError_le hK₂.le (by norm_num)).trans
      (mul_le_of_le_one_right hK₂.le (exp_le_one_iff.2 (by norm_num)))
    have p₁ := mul_le_mul_of_nonneg_left (exp_le_exp.2 hσ) hmain
    have p₂ := le_mul_of_one_le_left (hR0 (z ^ 10)) hK
    have p₃ : 0 ≤ 2 * K₂ * (X * ∏ p ∈ P, (1 - g p)) := by positivity
    nlinarith
end Erdos408
end

section
namespace Erdos408
theorem LFunction_ne_zero_of_seven_eighths_lt_re
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  apply LFunction_ne_zero_of_half_lt_re q χ s (by linarith)
  by_cases h : χ = 1
  · exact Or.inr (fun h' => hpole ⟨h,h'⟩)
  · exact Or.inl h
end Erdos408
end

section
namespace Erdos408
open Complex Metric DirichletCharacter MeasureTheory Filter Asymptotics
open scoped Topology
lemma exists_LSeries_eq_add {f: ℕ → ℂ} (hf: ∀ n, ‖f n‖ ≤ 1) (a: ℂ) {B: ℝ}
    (hB : ∀ t : ℝ, 1 ≤ t → ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) - a * t‖ ≤ B) :
    ∃ I : ℂ → ℂ, DifferentiableOn ℂ I {s | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → ‖I s‖ ≤ B / s.re) ∧
      ∀ s : ℂ, 1 < s.re → LSeries f s = a * s / (s - 1) + s * I s := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  let S : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k
  let A : ℝ → ℂ := fun t ↦ S t - a * t
  let g : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator fun _ ↦ (1 : ℂ)
  let F : ℝ → ℂ := fun t ↦ g t * S t - g t * (a * t)
  have hF (t : ℝ) : ‖F t‖ ≤ B := by
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simpa [F, g, ht, S] using hB t (Set.mem_Ioi.mp ht).le
    · simpa [F, g, ht] using hB₀
  let I : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(z + 1))
  have hImellin : I = fun z ↦ mellin F (-z) := by
    funext z
    have hint : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • F t) =
        (Set.Ioi (1 : ℝ)).indicator (fun t ↦ A t * (t : ℂ) ^ (-(z + 1))) := by
      funext t
      rw [show -z - 1 = -(z + 1) by ring]
      by_cases ht : t ∈ Set.Ioi (1 : ℝ)
      · simp [F, g, A, ht, mul_comm, mul_sub]
      · simp [F, g, ht]
    rw [mellin, hint, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      sup_eq_right.mpr zero_le_one]
  refine ⟨I, ?_, ?_, ?_⟩
  ·
    intro z hz
    have hmellin : DifferentiableAt ℂ (mellin F) (-z) := by
      refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1) ?_ ?_
        (by simpa using (show 0 < z.re from hz)) ?_ (by simp)
      · have hg : LocallyIntegrableOn g (Set.Ici 0) :=
          ((locallyIntegrable_const 1).indicator measurableSet_Ioi).locallyIntegrableOn _
        have h₁ := (locallyIntegrableOn_mul_sum_Icc (m := 1) f le_rfl hg).mono_set
          Set.Ioi_subset_Ici_self
        have h₂ : LocallyIntegrableOn (fun t : ℝ ↦ g t * (a * t)) (Set.Ioi 0) := by
          have : (fun t : ℝ ↦ g t * (a * t)) =
              (Set.Ioi (1 : ℝ)).indicator fun t : ℝ ↦ a * t := by
            funext t
            by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;> simp [g, ht]
          rw [this]
          exact ((Continuous.locallyIntegrable (by fun_prop)).indicator
            measurableSet_Ioi).locallyIntegrableOn _
        exact h₁.sub h₂
      · exact IsBigO.of_bound B (Eventually.of_forall fun t ↦ by simpa using hF t)
      · refine EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht
        simp [F, g, not_lt.mpr (Set.mem_Iio.mp ht).le]
    rw [hImellin]
    exact (hmellin.comp z differentiableAt_id.neg).differentiableWithinAt
  ·
    intro s hs
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    calc ‖I s‖
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), B * t ^ (-s.re - 1) := by
        refine norm_integral_le_of_norm_le (hrpow.const_mul _) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
        have ht₀ : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
        have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
        rw [hre]
        gcongr
        exact hB t (Set.mem_Ioi.mp ht).le
      _ = B / s.re := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
          show -s.re - 1 + 1 = -s.re by ring, Real.one_rpow]
        field_simp
  ·
    intro s hs
    have hs₁ : s - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      have h₁ : ∑ k ∈ Finset.Icc 1 n, ‖f k‖ ≤ n := by
        calc ∑ k ∈ Finset.Icc 1 n, ‖f k‖
          _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hf k
          _ = n := by simp
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), Real.rpow_one,
        Real.norm_natCast, one_mul]
      exact h₁
    rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ A t * (t : ℂ) ^ (-(s + 1)))
        (volume.restrict (Set.Ioi 1)) := by
      have hS : Measurable S :=
        (measurable_from_nat (f := fun n ↦ ∑ k ∈ Finset.Icc 1 n, f k)).comp
          Nat.measurable_floor
      refine ((hS.sub (by fun_prop)).aestronglyMeasurable).mul ?_
      exact (measurable_ofReal.pow_const _).aestronglyMeasurable
    have hA : IntegrableOn (fun t : ℝ ↦ A t * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
      have hrpow : IntegrableOn (fun t : ℝ ↦ B * t ^ (-s.re - 1)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
      refine hrpow.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      have ht₀ : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
      have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
      rw [hre]
      gcongr
      exact hB t (Set.mem_Ioi.mp ht).le
    have hpow : IntegrableOn (fun t : ℝ ↦ a * (t : ℂ) ^ (-s)) (Set.Ioi 1) :=
      (integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one).const_mul _
    have hsplit : ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (A t * (t : ℂ) ^ (-(s + 1)) + a * (t : ℂ) ^ (-s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hcpow : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-(s + 1)) * t := by
        rw [show -s = -(s + 1) + 1 by ring, cpow_add _ _ ht₀, cpow_one]
      simp only [A, hcpow]
      ring
    have hmain : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
      have hs₂ : -s + 1 ≠ 0 := by
        rw [show -s + 1 = -(s - 1) by ring]
        exact neg_ne_zero.mpr hs₁
      rw [integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one, ofReal_one, one_cpow,
        show s - 1 = -(-s + 1) by ring]
      field_simp
    rw [hsplit, integral_add hA hpow, integral_const_mul, hmain]
    field_simp
    ring
lemma norm_sum_Icc_le {N: ℕ} [NeZero N] {χ: DirichletCharacter ℂ N} (hχ: χ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ N := by
  let f : ℕ → ℂ := fun k ↦ χ k
  have h₀ : ∑ k ∈ Finset.range N, f k = 0 := by
    rw [← χ.sum_eq_zero_of_ne_one hχ]
    exact Finset.sum_nbij' (fun k ↦ (k : ZMod N)) ZMod.val (by simp)
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun k hk ↦ ZMod.val_cast_of_lt (Finset.mem_range.mp hk))
      (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)
  have hperiod : ∑ k ∈ Finset.range N, f (k + 1) = 0 := by
    have h₁ := Finset.sum_range_succ f N
    have h₂ := Finset.sum_range_succ' f N
    have hN : f N = f 0 := by simp [f, ZMod.natCast_self]
    linear_combination h₁ - h₂ + h₀ + hN
  have hIcc (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
  have hbound (n : ℕ) : ‖∑ k ∈ Finset.range n, f (k + 1)‖ ≤ N := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n N with hn | hn
      · calc ‖∑ k ∈ Finset.range n, f (k + 1)‖
          _ ≤ ∑ k ∈ Finset.range n, ‖f (k + 1)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ χ.norm_le_one _
          _ = n := by simp
          _ ≤ N := by exact_mod_cast hn.le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        have hshift (k : ℕ) : f (N + k + 1) = f (k + 1) := by
          change χ ((N + k + 1 : ℕ) : ZMod N) = χ ((k + 1 : ℕ) : ZMod N)
          push_cast
          rw [ZMod.natCast_self, zero_add]
        rw [Finset.sum_range_add, hperiod, zero_add]
        simp_rw [hshift]
        exact ih m (by have := NeZero.pos N; omega)
  exact (hIcc n).symm ▸ hbound n
theorem norm_LFunction_le_of_ne_one {k: ℕ} [NeZero k] {χ: DirichletCharacter ℂ k}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : ‖LFunction χ s‖ ≤ k * ‖s‖ / s.re := by
  obtain ⟨I, hI, hIb, hL⟩ := exists_LSeries_eq_add (f := fun n ↦ χ n)
    (fun n ↦ χ.norm_le_one n) 0 (B := k) (fun t _ ↦ by simpa using norm_sum_Icc_le hχ ⌊t⌋₊)
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hEq : Set.EqOn (LFunction χ) (fun z ↦ z * I z) U := by
    have hLan := (differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
    refine hLan.eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_id.mul hI).analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp [U]) ?_
    filter_upwards [(show IsOpen {z : ℂ | (1 : ℝ) < z.re} from isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [LFunction_eq_LSeries χ hz, hL z hz]
    simp
  calc ‖LFunction χ s‖
    _ = ‖s‖ * ‖I s‖ := by rw [hEq hs, norm_mul]
    _ ≤ ‖s‖ * (k / s.re) := by gcongr; exact hIb s hs
    _ = k * ‖s‖ / s.re := by ring
theorem norm_riemannZeta_le {s: ℂ} (hs: 0 < s.re) (hs₁: s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  have hfloor (t : ℝ) (ht : 1 ≤ t) :
      ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) - 1 * t‖ ≤ 1 := by
    have h₁ := Nat.floor_le (zero_le_one.trans ht)
    have h₂ := Nat.lt_floor_add_one t
    simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, one_mul]
    rw [show (⌊t⌋₊ : ℂ) - t = ((⌊t⌋₊ - t : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  obtain ⟨I, hI, hIb, hL⟩ := exists_LSeries_eq_add (f := 1) (fun n ↦ by simp) 1 hfloor
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hEq : Set.EqOn (LFunctionTrivChar₁ 1) (fun z ↦ z + (z - 1) * z * I z) U := by
    have hZan := (differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hU
    refine hZan.eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_id.add (((differentiableOn_id.sub_const 1).mul
        differentiableOn_id).mul hI)).analyticOnNhd hU)
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp [U]) ?_
    filter_upwards [(show IsOpen {z : ℂ | (1 : ℝ) < z.re} from isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz₁ : z - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [LFunctionTrivChar₁, Function.update_of_ne (sub_ne_zero.mp hz₁), LFunctionTrivChar,
      LFunction_modOne_eq, ← LSeries_one_eq_riemannZeta hz, hL z hz]
    field_simp
  have hs₁' : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  have hζ : riemannZeta s = s / (s - 1) + s * I s := by
    have h := hEq hs
    rw [LFunctionTrivChar₁, Function.update_of_ne hs₁, LFunctionTrivChar,
      LFunction_modOne_eq] at h
    field_simp
    linear_combination h
  calc ‖riemannZeta s‖
    _ ≤ ‖s / (s - 1)‖ + ‖s * I s‖ := by rw [hζ]; exact norm_add_le _ _
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * (1 / s.re) := by
      rw [norm_div, norm_mul]
      gcongr
      exact hIb s hs
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by ring
theorem norm_LFunction_one_le {k: ℕ} [NeZero k] {s: ℂ} (hs: 0 < s.re) (hs₁: s ≠ 1) :
    ‖LFunction (1 : DirichletCharacter ℂ k) s‖ ≤ k * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := by
  rw [← LFunctionTrivChar, LFunctionTrivChar_eq_mul_riemannZeta hs₁, norm_mul]
  gcongr
  ·
    rw [norm_prod]
    calc ∏ p ∈ k.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖
      _ ≤ ∏ p ∈ k.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ ?_)
        have hp := Nat.prime_of_mem_primeFactors hp
        calc ‖1 - (p : ℂ) ^ (-s)‖
          _ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_one, norm_natCast_cpow_of_pos hp.pos]
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
              (by simp; linarith)
          _ ≤ p := by exact_mod_cast hp.two_le
      _ ≤ k := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (NeZero.pos k) (Nat.prod_primeFactors_dvd k)
  · exact norm_riemannZeta_le hs hs₁
private lemma norm_div_re_le {s: ℂ} (hs: 1 / 2 ≤ s.re): ‖s‖ / s.re ≤ 1 + 2 * |s.im| := by
  have hσ : 0 < s.re := by linarith
  have h := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_pos hσ] at h
  rw [div_le_iff₀ hσ]
  nlinarith [abs_nonneg s.im]
theorem norm_LFunction_le_two_mul {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k) {s: ℂ}
    (hs : 1 / 2 ≤ s.re) (hs₁ : 1 ≤ ‖s - 1‖) :
    ‖LFunction χ s‖ ≤ 2 * k * (|s.im| + 3) := by
  have hσ : 0 < s.re := by linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht := norm_div_re_le hs
  have hti := abs_nonneg s.im
  rcases eq_or_ne χ 1 with rfl | hχ
  · have hs₁' : s ≠ 1 := by
      rintro rfl
      norm_num at hs₁
    have hpole : ‖s‖ / ‖s - 1‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := norm_le_norm_sub_add s 1
      rw [norm_one] at this
      linarith
    calc ‖LFunction 1 s‖
      _ ≤ k * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := norm_LFunction_one_le hσ hs₁'
      _ ≤ k * (2 + (1 + 2 * |s.im|)) := by gcongr
      _ ≤ 2 * k * (|s.im| + 3) := by nlinarith
  · calc ‖LFunction χ s‖
      _ ≤ k * ‖s‖ / s.re := norm_LFunction_le_of_ne_one hχ hσ
      _ = k * (‖s‖ / s.re) := by ring
      _ ≤ k * (1 + 2 * |s.im|) := by gcongr
      _ ≤ 2 * k * (|s.im| + 3) := by nlinarith
private lemma tsum_one_div_rpow_le {σ: ℝ} (hσ: 1 < σ) :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ ≤ σ / (σ - 1) := by
  have hσ₀ : 0 < σ := by linarith
  have hσ₁ : 0 < σ - 1 := by linarith
  have h₀ : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) σ
  rw [ZetaAsymptotics.termTSum_of_lt hσ] at h₀
  rw [le_div_iff₀ hσ₁]
  have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mp h₀) (mul_nonneg hσ₀.le hσ₁.le)
  field_simp at h₁
  linarith
theorem norm_LFunction_le_of_one_lt_re {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k)
    {s : ℂ} (hs : 1 < s.re) : ‖LFunction χ s‖ ≤ s.re / (s.re - 1) := by
  have hsum : LSeriesSummable (fun n ↦ χ n) s := LSeriesSummable_of_one_lt_re χ hs
  have hζsum : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s.re := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hterm (n : ℕ) : ‖LSeries.term (fun n ↦ χ n) s (n + 1)‖ ≤ 1 / ((n : ℝ) + 1) ^ s.re := by
    simp only [LSeries.norm_term_eq, Nat.add_one_ne_zero, ↓reduceIte]
    push_cast
    gcongr
    exact χ.norm_le_one _
  have hshift : Summable fun n : ℕ ↦ ‖LSeries.term (fun n ↦ χ n) s (n + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum.norm
  rw [LFunction_eq_LSeries χ hs, LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  calc ‖∑' n : ℕ, LSeries.term (fun n ↦ χ n) s (n + 1)‖
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n ↦ χ n) s (n + 1)‖ := norm_tsum_le_tsum_norm hshift
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := hshift.tsum_le_tsum hterm hζsum
    _ ≤ s.re / (s.re - 1) := tsum_one_div_rpow_le hs
open scoped ArithmeticFunction.Moebius in
theorem le_norm_LFunction {k: ℕ} [NeZero k] (χ: DirichletCharacter ℂ k) {s: ℂ}
    (hs : 1 < s.re) : (s.re - 1) / s.re ≤ ‖LFunction χ s‖ := by
  have hmul : LFunction χ s * LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s = 1 := by
    rw [LFunction_eq_LSeries χ hs]
    exact LSeries.mul_mu_eq_one χ hs
  have hsum : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s :=
    LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hζsum : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ s.re := by
    exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)
  have hterm (n : ℕ) :
      ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s (n + 1)‖ ≤ 1 / ((n : ℝ) + 1) ^ s.re := by
    simp only [LSeries.norm_term_eq, Nat.add_one_ne_zero, ↓reduceIte, Pi.mul_apply, norm_mul]
    push_cast
    gcongr
    calc ‖χ (n + 1)‖ * ‖(μ (n + 1) : ℂ)‖
      _ ≤ 1 * 1 := by
        gcongr
        · exact χ.norm_le_one _
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      _ = 1 := one_mul 1
  have hM : ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ ≤ s.re / (s.re - 1) := by
    have hshift : Summable fun n : ℕ ↦ ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr hsum.norm
    rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    calc ‖∑' n : ℕ, LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s (n + 1)‖
      _ ≤ ∑' n : ℕ, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s (n + 1)‖ :=
        norm_tsum_le_tsum_norm hshift
      _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s.re := hshift.tsum_le_tsum hterm hζsum
      _ ≤ s.re / (s.re - 1) := tsum_one_div_rpow_le hs
  have hnorm : ‖LFunction χ s‖ * ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hMpos : 0 < ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) s‖ := by
    refine norm_pos_iff.mpr fun h ↦ ?_
    simp [h] at hmul
  rw [eq_comm, ← div_eq_iff hMpos.ne'] at hnorm
  rw [← hnorm, ← one_div_div]
  exact one_div_le_one_div_of_le hMpos hM
lemma differentiableOn_of_exp_eq {U: Set ℂ} (hU: IsOpen U) {G g: ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (hg : ContinuousOn g U)
    (he : Set.EqOn (Complex.exp ∘ g) G U) :
    DifferentiableOn ℂ g U := by
  intro z hz
  have hgc : ContinuousAt g z := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hGc : DifferentiableAt ℂ G z := (hG z hz).differentiableAt (hU.mem_nhds hz)
  have hs := Complex.hasStrictDerivAt_exp (g z)
  let inv := hs.localInverse Complex.exp (Complex.exp (g z)) (g z) (Complex.exp_ne_zero _)
  have hi : DifferentiableAt ℂ inv (G z) := by
    rw [← he hz]
    exact (hs.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
  have heq : (fun w ↦ inv (G w)) =ᶠ[nhds z] g := by
    have hlocal := hgc.eventually (hs.eventually_left_inverse (Complex.exp_ne_zero _))
    filter_upwards [hlocal, hU.mem_nhds hz] with w hw hwU
    simpa only [← he hwU, Function.comp_apply] using hw
  exact ((hi.comp z hGc).congr_of_eventuallyEq heq.symm).differentiableWithinAt
lemma exists_holomorphic_log {G: ℂ → ℂ} {c: ℂ} {R: ℝ} (hR: 0 < R)
    (hG : DifferentiableOn ℂ G (ball c R)) (h0 : ∀ z ∈ ball c R, G z ≠ 0) (hc : G c = 1) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c R) ∧
      Set.EqOn (Complex.exp ∘ h) G (ball c R) ∧ h c = 0 := by
  have : ContractibleSpace (ball c R) := contractibleSpace_ball hR
  have hsc : IsSimplyConnected (ball c R) := by
    change SimplyConnectedSpace (ball c R)
    infer_instance
  obtain ⟨h, hh, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    hG.continuousOn (by rintro ⟨z, hz, heq⟩; exact h0 z hz heq)
  refine ⟨fun z ↦ h z - h c, (differentiableOn_of_exp_eq isOpen_ball hG hh he).sub_const _,
    fun z hz ↦ ?_, sub_self _⟩
  have hec : Complex.exp (h c) = 1 := (he (mem_ball_self hR)).trans hc
  simp only [Function.comp_apply, Complex.exp_sub, hec, div_one]
  exact he hz
lemma norm_deriv_le_of_re_le {h: ℂ → ℂ} {c z: ℂ} {r₁ r₂ B: ℝ} (h₁: 0 ≤ r₁)
    (h₁₂ : r₁ < r₂) (hB : 0 ≤ B) (hh : DifferentiableOn ℂ h (ball c r₂)) (hc : h c = 0)
    (hre : ∀ w ∈ ball c r₂, (h w).re ≤ B) (hz : z ∈ closedBall c r₁) :
    ‖deriv h z‖ ≤ 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2 * B := by
  set r₃ := (r₁ + r₂) / 2 with hr₃
  have h₁₃ : r₁ < r₃ := by linarith
  have h₃₂ : r₃ < r₂ := by linarith
  have hC : 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2 = 2 * r₃ / (r₂ - r₃) / (r₃ - r₁) := by
    have : r₂ - r₁ ≠ 0 := by linarith
    rw [show r₂ - r₃ = (r₂ - r₁) / 2 by linarith, show r₃ - r₁ = (r₂ - r₁) / 2 by linarith, hr₃]
    field_simp
    ring
  rw [hC]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set C := 2 * r₃ / (r₂ - r₃) / (r₃ - r₁)
  have hCpos : 0 < C := by
    have : 0 < r₃ := by linarith
    have : 0 < r₂ - r₃ := by linarith
    have : 0 < r₃ - r₁ := by linarith
    positivity
  have hbc : ∀ w ∈ closedBall c r₃, ‖h w‖ ≤ 2 * (B + ε / C) * r₃ / (r₂ - r₃) := by
    intro w hw
    have hw' : ‖w - c‖ ≤ r₃ := by simpa [dist_eq_norm] using hw
    have hh' : DifferentiableOn ℂ (fun v ↦ h (c + v)) (ball 0 r₂) := by
      refine hh.comp (by fun_prop) fun v hv ↦ ?_
      simpa [mem_ball, dist_eq_norm] using hv
    have hb := Complex.borelCaratheodory (M := B + ε / C) (by positivity) hh'
      (fun v hv ↦ (hre _ (by simpa [mem_ball, dist_eq_norm] using hv)).trans
        (le_add_of_nonneg_right (by positivity)))
      (by linarith) (show w - c ∈ ball 0 r₂ by simpa using hw'.trans_lt h₃₂)
    simp only [add_sub_cancel, add_zero, hc, norm_zero, zero_mul, zero_div] at hb
    refine hb.trans ?_
    have : 0 < r₂ - ‖w - c‖ := by linarith
    have : 0 ≤ r₃ := by linarith
    gcongr
  have hzc : ‖z - c‖ ≤ r₁ := by simpa [dist_eq_norm] using hz
  have hsub : closedBall z (r₃ - r₁) ⊆ closedBall c r₃ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ r₃ := by linarith
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
    (hh.diffContOnCl_ball (hsub.trans (closedBall_subset_ball h₃₂)))
    (fun w hw ↦ hbc w (hsub (sphere_subset_closedBall hw)))
  refine hd.trans (le_of_eq ?_)
  rw [show 2 * (B + ε / C) * r₃ / (r₂ - r₃) / (r₃ - r₁) = C * (B + ε / C) by simp only [C]; ring,
    mul_add, mul_div_cancel₀ _ hCpos.ne']
lemma norm_le_of_re_le {h: ℂ → ℂ} {c z: ℂ} {r R B: ℝ} (hrR: r < R) (hB: 0 < B)
    (hh : DifferentiableOn ℂ h (ball c R)) (hc : h c = 0)
    (hre : ∀ w ∈ ball c R, (h w).re ≤ B) (hz : z ∈ closedBall c r) :
    ‖h z‖ ≤ 2 * B * r / (R - r) := by
  have hz' : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
  have hh' : DifferentiableOn ℂ (fun v ↦ h (c + v)) (ball 0 R) := by
    refine hh.comp (by fun_prop) fun v hv ↦ ?_
    simpa [mem_ball, dist_eq_norm] using hv
  have hb := Complex.borelCaratheodory_zero (M := B) hB hh'
    (fun v hv ↦ hre _ (by simpa [mem_ball, dist_eq_norm] using hv))
    (by linarith [norm_nonneg (z - c)]) (show z - c ∈ ball 0 R by simpa using hz'.trans_lt hrR)
    (by simpa using hc)
  simp only [add_sub_cancel] at hb
  refine hb.trans ?_
  have : 0 < R - ‖z - c‖ := by linarith
  have : 0 < R - r := by linarith
  have : 0 ≤ r := (norm_nonneg _).trans hz'
  gcongr
theorem norm_logDeriv_le_of_norm_le {F: ℂ → ℂ} {c z: ℂ} {r₁ r₂ M: ℝ} (h₁: 0 ≤ r₁)
    (h₁₂ : r₁ < r₂) (hM : 1 ≤ M) (hF : DifferentiableOn ℂ F (ball c r₂))
    (h0 : ∀ w ∈ ball c r₂, F w ≠ 0) (hFM : ∀ w ∈ ball c r₂, ‖F w‖ ≤ M * ‖F c‖)
    (hz : z ∈ closedBall c r₁) :
    ‖deriv F z / F z‖ ≤ 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2 * Real.log M := by
  have h₂ : 0 < r₂ := h₁.trans_lt h₁₂
  have hc0 : F c ≠ 0 := h0 c (mem_ball_self h₂)
  obtain ⟨h, hh, hexp, hc⟩ := exists_holomorphic_log h₂ (G := fun w ↦ F w / F c)
    (hF.div_const _) (fun w hw ↦ div_ne_zero (h0 w hw) hc0) (div_self hc0)
  have hre : ∀ w ∈ ball c r₂, (h w).re ≤ Real.log M := by
    intro w hw
    have hFw : 0 < ‖F w‖ := norm_pos_iff.mpr (h0 w hw)
    have hFc : 0 < ‖F c‖ := norm_pos_iff.mpr hc0
    calc (h w).re = Real.log ‖Complex.exp (h w)‖ := by rw [Complex.norm_exp, Real.log_exp]
      _ = Real.log (‖F w‖ / ‖F c‖) := by
        rw [← norm_div]; exact congrArg _ (congrArg _ (hexp hw))
      _ ≤ Real.log M := Real.log_le_log (div_pos hFw hFc) ((div_le_iff₀ hFc).mpr (hFM w hw))
  have hzb : z ∈ ball c r₂ := closedBall_subset_ball h₁₂ hz
  have hlogh : deriv F z / F z = deriv h z := by
    have hev : (fun w ↦ F w / F c) =ᶠ[nhds z] Complex.exp ∘ h := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw using (hexp hw).symm
    have hFF : logDeriv (fun w ↦ F w / F c) z = logDeriv F z := by
      simp_rw [div_eq_mul_inv]
      exact logDeriv_mul_const z _ (inv_ne_zero hc0)
    rw [← logDeriv_apply, ← hFF, (logDeriv_congr_nhds hev).eq_of_nhds,
      logDeriv_comp Complex.differentiableAt_exp (hh.differentiableAt (isOpen_ball.mem_nhds hzb)),
      Complex.logDeriv_exp, Pi.one_apply, one_mul]
  rw [hlogh]
  exact norm_deriv_le_of_re_le h₁ h₁₂ (Real.log_nonneg hM) hh hc hre hz
theorem norm_le_of_three_circles {h: ℂ → ℂ} {c z: ℂ} {r₁ r₃ a b: ℝ} (h₁: 0 < r₁)
    (h₁₃ : r₁ < r₃) (hh : DifferentiableOn ℂ h (closedBall c r₃))
    (ha : ∀ w ∈ sphere c r₁, ‖h w‖ ≤ a) (hb : ∀ w ∈ closedBall c r₃, ‖h w‖ ≤ b)
    (hz₁ : r₁ ≤ ‖z - c‖) (hz₃ : ‖z - c‖ ≤ r₃) :
    ‖h z‖ ≤ a ^ (1 - (Real.log ‖z - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) *
      b ^ ((Real.log ‖z - c‖ - Real.log r₁) / (Real.log r₃ - Real.log r₁)) := by
  have hlu : Real.log r₁ < Real.log r₃ := Real.log_lt_log h₁ h₁₃
  let g : ℂ → ℂ := fun w ↦ h (c + Complex.exp w)
  have hmem (w : ℂ) (hw : w.re ≤ Real.log r₃) : c + Complex.exp w ∈ closedBall c r₃ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hw
      _ = r₃ := Real.exp_log (h₁.trans h₁₃)
  have hz0 : z - c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz₁
    linarith
  have hg : DifferentiableOn ℂ g {w | w.re ≤ Real.log r₃} :=
    hh.comp (by fun_prop) fun w hw ↦ hmem w hw
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) ⊆
      {w | w.re ≤ Real.log r₃} :=
    closure_minimal (fun w hw ↦ hw.2.le) (isClosed_le continuous_re continuous_const)
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := g)
    (z := Complex.log (z - c)) (a := a) (b := b) hlu ?_ ((hg.mono hcl).diffContOnCl) ?_ ?_ ?_
  · rw [Complex.log_re] at key
    calc ‖h z‖ = ‖g (Complex.log (z - c))‖ := by
          simp only [g]
          rw [Complex.exp_log hz0, add_sub_cancel]
      _ ≤ _ := key
  · rw [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Complex.log_re]
    exact ⟨Real.log_le_log h₁ hz₁, Real.log_le_log (h₁.trans_le hz₁) hz₃⟩
  · refine ⟨b, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hb _ (hmem w hw.2)
  · intro w hw
    refine ha _ ?_
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
    rw [hw, Real.exp_log h₁]
  · intro w hw
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
    exact hb _ (hmem w hw.le)
private lemma one_le_log_mul (k: ℕ) [NeZero k] (t: ℝ): 1 ≤ Real.log (k * (|t| + 3)) := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  nlinarith [abs_nonneg t]
private lemma norm_sub_center (s: ℂ): ‖s - (2 + s.im * I)‖ = |s.re - 2| := by
  have : s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [this, norm_real, Real.norm_eq_abs]
private lemma mem_ball_aux {c w: ℂ} {r: ℝ} (hw: w ∈ ball c r) :
    c.re - r < w.re ∧ w.re < c.re + r ∧ |w.im - c.im| < r := by
  rw [mem_ball, dist_eq_norm] at hw
  have h₁ := abs_re_le_norm (w - c)
  have h₂ := abs_im_le_norm (w - c)
  simp only [sub_re, sub_im] at h₁ h₂
  refine ⟨?_, ?_, by linarith⟩
  · linarith [neg_abs_le (w.re - c.re)]
  · linarith [le_abs_self (w.re - c.re)]
theorem norm_LFunction_le_poly: ∃ C: ℝ, ∀ (k: ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (s : ℂ), 1 / 2 ≤ s.re → 1 ≤ ‖s - 1‖ →
    ‖DirichletCharacter.LFunction χ s‖ ≤ C * k * (|s.im| + 3) :=
  ⟨2, fun _ _ χ _ hs hs₁ ↦ norm_LFunction_le_two_mul χ hs hs₁⟩
theorem norm_logDeriv_LFunction_le: ∃ C: ℝ, ∀ (k: ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (s : ℂ), 15 / 16 ≤ s.re → s.re ≤ 2 → 1 ≤ ‖s - 1‖ →
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      C * Real.log (k * (|s.im| + 3)) := by
  refine ⟨11201, fun k _ χ s hσ hσ₂ hs₁ ↦ ?_⟩
  set t := s.im
  set c : ℂ := 2 + t * I with hc
  set M : ℝ := 16 * k * (|t| + 3) ^ 2 with hM
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have ht := abs_nonneg t
  have hℓ := one_le_log_mul k t
  have hcre : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hball (w : ℂ) (hw : w ∈ ball c (9 / 8)) : 7 / 8 < w.re ∧ ‖w‖ ≤ |t| + 17 / 4 := by
    obtain ⟨h₁, h₂, h₃⟩ := mem_ball_aux hw
    rw [hcre] at h₁ h₂
    rw [hcim] at h₃
    refine ⟨by linarith, ?_⟩
    have h₄ := Complex.norm_le_abs_re_add_abs_im w
    have h₅ : |w.re| ≤ 2 + 9 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₆ : |w.im| ≤ |t| + 9 / 8 := by
      have := abs_sub_abs_le_abs_sub w.im t
      linarith
    linarith
  have hLc : 1 / 2 ≤ ‖LFunction χ c‖ := by
    have h := le_norm_LFunction χ (s := c) (by rw [hcre]; norm_num)
    rw [hcre] at h
    norm_num at h
    linarith
  have hs : s ∈ closedBall c (17 / 16) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_center, abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨F, hF, hF0, hFM, hLF⟩ : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c (9 / 8)) ∧
      (∀ w ∈ ball c (9 / 8), F w ≠ 0) ∧ (∀ w ∈ ball c (9 / 8), ‖F w‖ ≤ M * ‖F c‖) ∧
      ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ ‖deriv F s / F s‖ + 1 := by
    rcases eq_or_ne χ 1 with rfl | hχ
    ·
      refine ⟨LFunctionTrivChar₁ k, (differentiable_LFunctionTrivChar₁ k).differentiableOn,
        ?_, ?_, ?_⟩
      · intro w hw
        rcases eq_or_ne w 1 with rfl | hw₁
        · exact LFunctionTrivChar₁_apply_one_ne_zero k
        · rw [LFunctionTrivChar₁, Function.update_of_ne hw₁]
          exact mul_ne_zero (sub_ne_zero.mpr hw₁)
            (LFunction_ne_zero_of_seven_eighths_lt_re 1 (hball w hw).1 (fun h ↦ hw₁ h.2))
      · have hc₁ : c ≠ 1 := by
          intro h
          have := congrArg re h
          rw [hcre] at this
          norm_num at this
        have hFc : 1 / 2 ≤ ‖LFunctionTrivChar₁ k c‖ := by
          rw [LFunctionTrivChar₁, Function.update_of_ne hc₁, norm_mul]
          have h₁ : 1 ≤ ‖c - 1‖ := by
            have := abs_re_le_norm (c - 1)
            rw [sub_re, hcre] at this
            norm_num at this
            exact this
          calc (1 / 2 : ℝ) = 1 * (1 / 2) := by norm_num
            _ ≤ ‖c - 1‖ * ‖LFunction 1 c‖ := mul_le_mul h₁ hLc (by norm_num) (by positivity)
        intro w hw
        obtain ⟨hw₁, hw₂⟩ := hball w hw
        have hbound : ‖LFunctionTrivChar₁ k w‖ ≤ 8 * k * (|t| + 3) ^ 2 := by
          rcases eq_or_ne w 1 with rfl | hw1
          · simp only [LFunctionTrivChar₁, Function.update_self]
            calc ‖∏ p ∈ k.primeFactors, (1 - (p : ℂ)⁻¹)‖
              _ ≤ ∏ p ∈ k.primeFactors, (1 : ℝ) := by
                rw [norm_prod]
                refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ ?_)
                have hp := (Nat.prime_of_mem_primeFactors hp).one_lt
                have hp' : (1 : ℝ) < p := by exact_mod_cast hp
                rw [show (1 - (p : ℂ)⁻¹) = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
                  norm_real, Real.norm_eq_abs, abs_le]
                have : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
                have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp'
                constructor <;> linarith
              _ ≤ 8 * k * (|t| + 3) ^ 2 := by
                rw [Finset.prod_const_one]
                nlinarith
          · rw [LFunctionTrivChar₁, Function.update_of_ne hw1, norm_mul]
            have hL := norm_LFunction_one_le (k := k) (by linarith : 0 < w.re) hw1
            have hw1' : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
            have hw1'' : ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w 1
            have hwre : 0 < w.re := by linarith
            calc ‖w - 1‖ * ‖LFunction 1 w‖
              _ ≤ ‖w - 1‖ * (k * (‖w‖ / ‖w - 1‖ + ‖w‖ / w.re)) := by gcongr
              _ = k * (‖w‖ + ‖w - 1‖ * ‖w‖ / w.re) := by field_simp
              _ ≤ k * ((|t| + 17 / 4) + (|t| + 21 / 4) * (|t| + 17 / 4) / (7 / 8)) := by
                gcongr
                linarith
              _ ≤ k * (8 * (|t| + 3) ^ 2) := by
                gcongr
                rw [add_div' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
                nlinarith
              _ = 8 * k * (|t| + 3) ^ 2 := by ring
        calc ‖LFunctionTrivChar₁ k w‖
          _ ≤ 8 * k * (|t| + 3) ^ 2 := hbound
          _ = M * (1 / 2) := by rw [hM]; ring
          _ ≤ M * ‖LFunctionTrivChar₁ k c‖ := by gcongr
      ·
        have hs1 : s ≠ 1 := by
          rintro rfl
          norm_num at hs₁
        have hLs : LFunction (1 : DirichletCharacter ℂ k) s ≠ 0 :=
          LFunction_ne_zero_of_seven_eighths_lt_re 1 (by linarith) (fun h ↦ hs1 h.2)
        have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        rw [deriv_LFunctionTrivChar₁_apply_of_ne_one k hs1, LFunctionTrivChar₁,
          Function.update_of_ne hs1]
        have h : ((s - 1) * deriv (LFunctionTrivChar k) s + LFunctionTrivChar k s) /
            ((s - 1) * LFunctionTrivChar k s) =
            deriv (LFunctionTrivChar k) s / LFunctionTrivChar k s + 1 / (s - 1) := by
          field_simp
        rw [h]
        set q := deriv (LFunctionTrivChar k) s / LFunctionTrivChar k s
        calc ‖q‖
          _ = ‖(q + 1 / (s - 1)) - 1 / (s - 1)‖ := by ring_nf
          _ ≤ ‖q + 1 / (s - 1)‖ + ‖1 / (s - 1)‖ := norm_sub_le _ _
          _ ≤ ‖q + 1 / (s - 1)‖ + 1 := by
            gcongr
            rw [norm_div, norm_one]
            exact div_le_one_of_le₀ hs₁ (norm_nonneg _)
    ·
      refine ⟨LFunction χ, (differentiable_LFunction hχ).differentiableOn,
        fun w hw ↦ LFunction_ne_zero_of_seven_eighths_lt_re χ (hball w hw).1 (fun h ↦ hχ h.1),
        fun w hw ↦ ?_, le_add_of_nonneg_right zero_le_one⟩
      obtain ⟨hw₁, hw₂⟩ := hball w hw
      calc ‖LFunction χ w‖
        _ ≤ k * ‖w‖ / w.re := norm_LFunction_le_of_ne_one hχ (by linarith)
        _ ≤ k * (|t| + 17 / 4) / (7 / 8) := by gcongr
        _ ≤ k * (8 * (|t| + 3) ^ 2) := by
          rw [mul_div_assoc]
          gcongr
          rw [div_le_iff₀ (by norm_num)]
          nlinarith
        _ = M * (1 / 2) := by rw [hM]; ring
        _ ≤ M * ‖LFunction χ c‖ := by gcongr
  have hM₁ : 1 ≤ M := by rw [hM]; nlinarith
  have hBC := norm_logDeriv_le_of_norm_le (by norm_num) (by norm_num) hM₁ hF hF0 hFM hs
  have hlogM : Real.log M ≤ 5 * Real.log (k * (|t| + 3)) := by
    have hx : 3 ≤ (k : ℝ) * (|t| + 3) := by nlinarith
    have hx' : |t| + 3 ≤ (k : ℝ) * (|t| + 3) := by nlinarith
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    calc M = 16 * (k * (|t| + 3)) * (|t| + 3) := by rw [hM]; ring
      _ ≤ 16 * (k * (|t| + 3)) * (k * (|t| + 3)) := by gcongr
      _ ≤ (k * (|t| + 3)) ^ 3 * (k * (|t| + 3)) * (k * (|t| + 3)) := by
        gcongr
        calc (16 : ℝ) ≤ 3 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx 3
      _ = (k * (|t| + 3)) ^ 5 := by ring
  calc ‖deriv (LFunction χ) s / LFunction χ s‖
    _ ≤ ‖deriv F s / F s‖ + 1 := hLF
    _ ≤ 4 * (17 / 16 + 9 / 8) / (9 / 8 - 17 / 16) ^ 2 * Real.log M + 1 := by gcongr
    _ ≤ 2240 * (5 * Real.log (k * (|t| + 3))) + 1 := by norm_num; linarith
    _ ≤ 11201 * Real.log (k * (|t| + 3)) := by linarith
theorem norm_LFunction_le_exp_sqrt: ∃ C: ℝ, ∀ (k: ℕ) [NeZero k]
    (χ : DirichletCharacter ℂ k) (s : ℂ), 63 / 64 ≤ s.re → s.re ≤ 2 → 3 ≤ |s.im| →
    ‖DirichletCharacter.LFunction χ s‖ ≤
      Real.exp (C * Real.sqrt (Real.log (k * (|s.im| + 3)))) := by
  refine ⟨193537, fun k _ χ s hσ hσ₂ ht₃ ↦ ?_⟩
  set t := s.im
  set c : ℂ := 2 + t * I with hc
  set ℓ := Real.log (k * (|t| + 3)) with hℓdef
  set A : ℝ := 193536 with hA
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (NeZero.pos k)
  have hℓ : 1 ≤ ℓ := one_le_log_mul k t
  have hcre : c.re = 2 := by simp [c]
  have hcim : c.im = t := by simp [c]
  have hball (w : ℂ) (hw : w ∈ ball c (9 / 8)) :
      7 / 8 < w.re ∧ 1 ≤ ‖w - 1‖ ∧ |w.im| ≤ |t| + 9 / 8 := by
    obtain ⟨h₁, -, h₃⟩ := mem_ball_aux hw
    rw [hcre] at h₁
    rw [hcim] at h₃
    have h₄ := abs_sub_abs_le_abs_sub w.im t
    have h₅ := abs_sub_abs_le_abs_sub t w.im
    rw [abs_sub_comm] at h₅
    refine ⟨by linarith, ?_, by linarith⟩
    have := abs_im_le_norm (w - 1)
    simp only [sub_im, one_im, sub_zero] at this
    linarith
  have hne (w : ℂ) (hw : w ∈ ball c (9 / 8)) : w ≠ 1 := by
    rintro rfl
    have := (hball 1 hw).2.1
    norm_num at this
  have hLd : DifferentiableOn ℂ (LFunction χ) (ball c (9 / 8)) := fun w hw ↦
    (differentiableAt_LFunction χ w (Or.inl (hne w hw))).differentiableWithinAt
  have hL0 (w : ℂ) (hw : w ∈ ball c (9 / 8)) : LFunction χ w ≠ 0 :=
    LFunction_ne_zero_of_seven_eighths_lt_re χ (hball w hw).1 (fun h ↦ hne w hw h.2)
  have hLc : 1 / 2 ≤ ‖LFunction χ c‖ := by
    have h := le_norm_LFunction χ (s := c) (by rw [hcre]; norm_num)
    rw [hcre] at h
    norm_num at h
    linarith
  have hLc₂ : ‖LFunction χ c‖ ≤ 2 := by
    have h := norm_LFunction_le_of_one_lt_re χ (s := c) (by rw [hcre]; norm_num)
    rw [hcre] at h
    norm_num at h
    exact h
  have hc0 : LFunction χ c ≠ 0 := hL0 c (mem_ball_self (by norm_num))
  obtain ⟨h, hh, hexp, hc⟩ := exists_holomorphic_log (by norm_num : (0 : ℝ) < 9 / 8)
    (G := fun w ↦ LFunction χ w / LFunction χ c) (hLd.div_const _)
    (fun w hw ↦ div_ne_zero (hL0 w hw) hc0) (div_self hc0)
  have hre (w : ℂ) (hw : w ∈ ball c (9 / 8)) :
      (h w).re = Real.log (‖LFunction χ w‖ / ‖LFunction χ c‖) := by
    calc (h w).re = Real.log ‖Complex.exp (h w)‖ := by rw [Complex.norm_exp, Real.log_exp]
      _ = Real.log (‖LFunction χ w‖ / ‖LFunction χ c‖) := by
        rw [← norm_div]; exact congrArg _ (congrArg _ (hexp hw))
  have hre₁ : ∀ w ∈ ball c (127 / 128), (h w).re ≤ 768 := by
    intro w hw
    have hw' : w ∈ ball c (9 / 8) := ball_subset_ball (by norm_num) hw
    obtain ⟨h₁, h₂, -⟩ := mem_ball_aux hw
    rw [hcre] at h₁ h₂
    have hLw := norm_LFunction_le_of_one_lt_re χ (s := w) (by linarith)
    have h₃ : w.re / (w.re - 1) ≤ 384 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hpos : 0 < ‖LFunction χ w‖ / ‖LFunction χ c‖ :=
      div_pos (norm_pos_iff.mpr (hL0 w hw')) (norm_pos_iff.mpr hc0)
    rw [hre w hw']
    calc Real.log (‖LFunction χ w‖ / ‖LFunction χ c‖)
      _ ≤ ‖LFunction χ w‖ / ‖LFunction χ c‖ := Real.log_le_self hpos.le
      _ ≤ 384 / (1 / 2) := by gcongr; linarith
      _ = 768 := by norm_num
  have hre₂ : ∀ w ∈ ball c (9 / 8), (h w).re ≤ 3 * ℓ := by
    intro w hw
    obtain ⟨h₁, h₂, h₃⟩ := hball w hw
    have hLw := norm_LFunction_le_two_mul χ (s := w) (by linarith) h₂
    have hpos : 0 < ‖LFunction χ w‖ / ‖LFunction χ c‖ :=
      div_pos (norm_pos_iff.mpr (hL0 w hw)) (norm_pos_iff.mpr hc0)
    have hx : 6 ≤ (k : ℝ) * (|t| + 3) := by nlinarith
    rw [hre w hw, hℓdef, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log hpos ?_
    calc ‖LFunction χ w‖ / ‖LFunction χ c‖
      _ ≤ 2 * k * (|t| + 9 / 8 + 3) / (1 / 2) := by
        refine div_le_div₀ (by positivity) (hLw.trans ?_) (by norm_num) hLc
        gcongr
      _ ≤ 8 * (k * (|t| + 3)) := by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith
      _ ≤ (k * (|t| + 3)) ^ 2 * (k * (|t| + 3)) := by gcongr; nlinarith
      _ = (k * (|t| + 3)) ^ 3 := by ring
  have hA₁ : ∀ w ∈ closedBall c (63 / 64), ‖h w‖ ≤ A := by
    intro w hw
    have := norm_le_of_re_le (r := 63 / 64) (R := 127 / 128) (B := 768) (by norm_num)
      (by norm_num) (hh.mono (ball_subset_ball (by norm_num))) hc hre₁ hw
    rw [hA]
    norm_num at this
    linarith
  have hA₃ : ∀ w ∈ closedBall c (17 / 16), ‖h w‖ ≤ A * ℓ := by
    intro w hw
    have := norm_le_of_re_le (r := 17 / 16) (R := 9 / 8) (B := 3 * ℓ) (by norm_num)
      (by linarith) hh hc hre₂ hw
    rw [hA]
    norm_num at this
    linarith
  have hsqrt : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.mpr hℓ
  have hhs : ‖h s‖ ≤ A * Real.sqrt ℓ := by
    have hsc : ‖s - c‖ = 2 - s.re := by
      rw [norm_sub_center, abs_of_nonpos (by linarith)]
      ring
    by_cases hρ : ‖s - c‖ ≤ 63 / 64
    · have := hA₁ s (by rw [mem_closedBall, dist_eq_norm]; exact hρ)
      nlinarith
    · push Not at hρ
      have key := norm_le_of_three_circles (by norm_num) (by norm_num)
        (hh.mono (closedBall_subset_ball (by norm_num)))
        (fun w hw ↦ hA₁ w (sphere_subset_closedBall hw)) hA₃ hρ.le (by linarith)
      set θ := (Real.log ‖s - c‖ - Real.log (63 / 64)) /
        (Real.log (17 / 16) - Real.log (63 / 64)) with hθ
      have hθ₂ : θ ≤ 1 / 2 := by
        have hlog : Real.log (63 / 64) < Real.log (17 / 16) := Real.log_lt_log (by norm_num)
          (by norm_num)
        have hρ₂ : Real.log ‖s - c‖ ≤ Real.log (65 / 64) :=
          Real.log_le_log (by linarith) (by linarith)
        have h₂ : 2 * Real.log (65 / 64) ≤ Real.log (17 / 16) + Real.log (63 / 64) := by
          rw [← Real.log_mul (by norm_num) (by norm_num),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
          exact Real.log_le_log (by norm_num) (by norm_num)
        rw [hθ, div_le_iff₀ (by linarith)]
        linarith
      calc ‖h s‖
        _ ≤ A ^ (1 - θ) * (A * ℓ) ^ θ := key
        _ = A * ℓ ^ θ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
            ← Real.rpow_add (by positivity)]
          simp
        _ ≤ A * ℓ ^ (1 / 2 : ℝ) := by
          gcongr
        _ = A * Real.sqrt ℓ := by rw [Real.sqrt_eq_rpow]
  have hsb : s ∈ ball c (9 / 8) := by
    rw [mem_ball, dist_eq_norm, norm_sub_center, abs_of_nonpos (by linarith)]
    linarith
  have hLs : LFunction χ s = LFunction χ c * Complex.exp (h s) := by
    have := hexp hsb
    simp only [Function.comp_apply] at this
    rw [this]
    field_simp
  calc ‖LFunction χ s‖
    _ = ‖LFunction χ c‖ * Real.exp (h s).re := by rw [hLs, norm_mul, Complex.norm_exp]
    _ ≤ 2 * Real.exp (A * Real.sqrt ℓ) := by
      gcongr
      exact (re_le_norm _).trans hhs
    _ ≤ Real.exp 1 * Real.exp (A * Real.sqrt ℓ) := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ = Real.exp (1 + A * Real.sqrt ℓ) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (193537 * Real.sqrt ℓ) := by
      gcongr
      rw [hA]
      linarith
end Erdos408
end

section
open Filter Topology
namespace Asymptotics
variable {α: Type*} {β: Type*} {E: Type*} {F: Type*} {G: Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}
variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']
theorem isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop
theorem isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
 (isLittleO_const_id_cocompact c).mono atTop_le_cocompact
theorem isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact
theorem Filter.Eventually.natCast {f: ℝ → Prop} (hf: ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf
theorem IsBigO.natCast {f g: ℝ → E} (h: f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop
end Asymptotics
end

section
open Filter
open Topology
namespace Asymptotics
variable {α ι E F: Type*} {s: Set ι}
section Basic
variable [Norm E] [Norm F] {f: ι × α → E} {g: α → F} {l: Filter α}
theorem isBigO_of_isBigOUniformly (h: f =O[𝓟 s ×ˢ l] (g ∘ Prod.snd)) {i: ι}
    (hi : i ∈ s) : (fun x ↦ f (i, x)) =O[l] g := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨t, htl, ht⟩ := hC.exists_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp htl
  refine isBigO_iff.mpr ⟨C, Filter.eventually_iff_exists_mem.mpr ⟨v, hv, ?_⟩⟩
  exact fun y hy ↦ ht _ <| huv ⟨hu hi, hy⟩
theorem isBigO_rev_of_isBigOUniformly_rev (h: (g ∘ Prod.snd) =O[𝓟 s ×ˢ l] f) {i: ι}
    (hi : i ∈ s) : g =O[l] fun x ↦ f (i, x) := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨t, htl, ht⟩ := hC.exists_mem
  obtain ⟨u, hu, v, hv, huv⟩ := Filter.mem_prod_iff.mp htl
  refine isBigO_iff.mpr ⟨C, Filter.eventually_iff_exists_mem.mpr ⟨v, hv, ?_⟩⟩
  exact fun y hy ↦ ht (i, y) <| huv ⟨hu hi, hy⟩
theorem isTheta_of_isThetaUniformly (h: f =Θ[𝓟 s ×ˢ l] (g ∘ Prod.snd)) {i: ι}
    (hi : i ∈ s) : (fun x ↦ f (i, x)) =Θ[l] g :=
  ⟨isBigO_of_isBigOUniformly h.1 hi, isBigO_rev_of_isBigOUniformly_rev h.2 hi⟩
end Basic
section Order
variable [NormedAddCommGroup α] [LinearOrder α] [ProperSpace α] [NormedAddCommGroup F]
theorem isLittleO_const_fst_atBot [NoMinOrder α] [ClosedIicTopology α] (c: F) (ly: Filter E) :
    (fun (_ : α × E) ↦ c) =o[atBot ×ˢ ly] Prod.fst := by
  refine ly.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.fst) =o[atBot ×ˢ ly] (id ∘ Prod.fst)
  rewrite [← isLittleO_map, map_fst_prod]
  exact isLittleO_const_id_atBot2 c
theorem isLittleO_const_snd_atBot [NoMinOrder α] [ClosedIicTopology α] (c: F) (lx: Filter E) :
    (fun (_ : E × α) ↦ c) =o[lx ×ˢ atBot] Prod.snd := by
  refine lx.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.snd) =o[lx ×ˢ atBot] (id ∘ Prod.snd)
  rewrite [← isLittleO_map, map_snd_prod]
  exact isLittleO_const_id_atBot2 c

theorem isLittleO_const_snd_atTop [NoMaxOrder α] [ClosedIciTopology α] (c: F) (lx: Filter E) :
    (fun (_ : E × α) ↦ c) =o[lx ×ˢ atTop] Prod.snd := by
  refine lx.eq_or_neBot.casesOn (fun h ↦ by simp [h]) (fun _ ↦ ?_)
  change ((fun _ ↦ c) ∘ Prod.snd) =o[lx ×ˢ atTop] (id ∘ Prod.snd)
  rewrite [← isLittleO_map, map_snd_prod]
  exact isLittleO_const_id_atTop2 c
end Order
end Asymptotics
open Asymptotics
variable {α ι E F: Type*} {s: Set ι}
section ContinuousOn
variable [TopologicalSpace ι] {C: ι → E} {c: F}
section IsBigO
variable [SeminormedAddGroup E] [Norm F]
theorem ContinuousOn.const_isBigOWithUniformlyOn_isCompact
    (hf : ContinuousOn C s) (hs : IsCompact s) (hc : ‖c‖ ≠ 0) (l : Filter α) :
    IsBigOWith (sSup ((fun x => ‖x‖) '' (C '' s)) / ‖c‖) (𝓟 s ×ˢ l)
    (fun (i, _x) ↦ C i) fun _ => c := by
  refine isBigOWith_iff.mpr <| eventually_of_mem ?_ (fun x hx ↦ ?_) (U := s ×ˢ Set.univ)
  · exact prod_mem_prod (mem_principal_self s) univ_mem
  · rw [div_mul_cancel₀ _ hc]
    replace hs := hs.image_of_continuousOn hf |>.image continuous_norm
    have h_sSup := hs.isLUB_sSup <| Set.image_nonempty.mpr <| Set.image_nonempty.mpr ⟨x.1, hx.1⟩
    exact h_sSup.1 <| Set.mem_image_of_mem _ <| Set.mem_image_of_mem _ hx.1
theorem ContinuousOn.const_isBigOUniformlyOn_isCompact
    (hf : ContinuousOn C s) (hs : IsCompact s) (hc : ‖c‖ ≠ 0) (l : Filter α) :
    (fun (i, _x) ↦ C i) =O[𝓟 s ×ˢ l] fun _ => c :=
  (hf.const_isBigOWithUniformlyOn_isCompact hs hc l).isBigO
end IsBigO
section IsTheta
variable [NormedAddGroup E] [SeminormedAddGroup F]
theorem ContinuousOn.const_isBigOWithUniformlyOn_isCompact_rev
    (hf : ContinuousOn C s) (hs : IsCompact s) (hC : ∀ i ∈ s, C i ≠ 0) (l : Filter α) :
    IsBigOWith (‖c‖ / sInf ((fun x => ‖x‖) '' (C '' s))) (𝓟 s ×ˢ l)
    (fun _ => c) fun (i, _x) ↦ C i := by
  refine isBigOWith_iff.mpr <| eventually_of_mem ?_ (fun x hx ↦ ?_) (U := s ×ˢ Set.univ)
  · exact prod_mem_prod (mem_principal_self s) univ_mem
  · rewrite [mul_comm_div]
    replace hs := hs.image_of_continuousOn hf |>.image continuous_norm
    have h_sInf := hs.isGLB_sInf <| Set.image_nonempty.mpr <| Set.image_nonempty.mpr ⟨x.1, hx.1⟩
    refine le_mul_of_one_le_right (norm_nonneg c) <| (one_le_div ?_).mpr <|
      h_sInf.1 <| Set.mem_image_of_mem _ <| Set.mem_image_of_mem _ hx.1
    obtain ⟨_, ⟨x, hx, hCx⟩, hnormCx⟩ := hs.sInf_mem h_sInf.nonempty
    rewrite [← hnormCx, ← hCx]
    exact (norm_ne_zero_iff.mpr (hC x hx)).symm.lt_of_le (norm_nonneg _)
theorem ContinuousOn.const_isBigOUniformlyOn_isCompact_rev
    (hf : ContinuousOn C s) (hs : IsCompact s) (hC : ∀ i ∈ s, C i ≠ 0) (l : Filter α) :
    (fun _ => c) =O[𝓟 s ×ˢ l] (fun (i, _x) ↦ C i) :=
  (hf.const_isBigOWithUniformlyOn_isCompact_rev hs hC l).isBigO
theorem ContinuousOn.const_isThetaUniformlyOn_isCompact (hf: ContinuousOn C s)
    (hs : IsCompact s) (hc : ‖c‖ ≠ 0) (hC : ∀ i ∈ s, C i ≠ 0) (l : Filter α) :
    (fun (i, _x) ↦ C i) =Θ[𝓟 s ×ˢ l] fun _ => c :=
  ⟨hf.const_isBigOUniformlyOn_isCompact hs hc l,
    hf.const_isBigOUniformlyOn_isCompact_rev hs hC l⟩
end IsTheta
end ContinuousOn
end

section
open Complex Set Topology
open scoped Interval
variable {z w: ℂ} {c: ℝ}
namespace Rectangle
lemma symm: Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]
lemma symm_re: Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]
end Rectangle
def RectangleBorder (z w: ℂ): Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
def Square (p: ℂ) (c: ℝ): Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t: Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl
@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R: Type*} {S: Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl
lemma segment_reProdIm_segment_eq_convexHull (z w: ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto

lemma mem_Rect {z w: ℂ} (zRe_lt_wRe: z.re ≤ w.re) (zIm_lt_wIm: z.im ≤ w.im) (p: ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc
lemma square_neg (p: ℂ) (c: ℝ): Square p (-c) = Square p c := by
  simpa [Square] using! Rectangle.symm
theorem Set.left_not_mem_uIoo {a b: ℝ}: a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
theorem Set.right_not_mem_uIoo {a b: ℝ}: b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
theorem Set.ne_left_of_mem_uIoo {a b c: ℝ} (hc: c ∈ Set.uIoo a b): c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)
theorem Set.ne_right_of_mem_uIoo {a b c: ℝ} (hc: c ∈ Set.uIoo a b): c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)
lemma left_mem_rect (z w: ℂ): z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩
lemma right_mem_rect (z w: ℂ): w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩
lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃: ℝ} (x₀_le_x₁: x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith
lemma RectSubRect' {z₀ z₁ z₂ z₃: ℂ} (x₀_le_x₁: z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃
lemma rectangleBorder_subset_rectangle (z w: ℂ): RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma rectangle_disjoint_singleton {z w p: ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)
lemma rectangleBorder_disjoint_singleton {z w p: ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p: ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by rcases hz with ⟨hr₀, hr₁, hr₂, hi₀, hi₁, hi₂⟩; apply RectSubRect' <;> assumption, rectangle_disjoint_singleton hp⟩
lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p: ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by rcases hz with ⟨hr₀, hr₁, hr₂, hi₀, hi₁, hi₂⟩; apply RectSubRect' <;> assumption),
    rectangleBorder_disjoint_singleton hp⟩
lemma rectangle_mem_nhds_iff {z w p: ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma mapsTo_rectangle_left_re (z w: ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩
lemma mapsTo_rectangle_right_re (z w: ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩
lemma mapsTo_rectangle_left_im (z w: ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩
lemma mapsTo_rectangle_right_im (z w: ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩
lemma mapsTo_rectangleBorder_left_re (z w: ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_re (z w: ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_left_im (z w: ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma mapsTo_rectangleBorder_right_im (z w: ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]
lemma mapsTo_rectangle_left_re_NoP (z w: ℂ) {p: ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩



theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p: ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩
theorem Complex.nhds_hasBasis_square (p: ℂ): (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _
lemma square_mem_nhds (p: ℂ) {c: ℝ} (hc: c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos
lemma square_subset_square {p: ℂ} {c₁ c₂: ℝ} (hc₁: 0 < c₁) (hc: c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith
lemma SmallSquareInRectangle {z w p: ℂ} (pInRectInterior: Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε
end

section
namespace Erdos408
noncomputable def F (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else
    ∑ p ∈ n.primeFactors.attach, n.factorization p * if (p : ℕ) = 2 then 1 else F (p - 1)
termination_by n
decreasing_by
  have hp := Nat.prime_of_mem_primeFactors p.2
  have hle := Nat.le_of_mem_primeFactors p.2
  have := hp.two_le
  omega
private theorem F_eq_sum {n: ℕ} (hn: 2 ≤ n) :
    F n = ∑ p ∈ n.primeFactors, n.factorization p * if p = 2 then 1 else F (p - 1) := by
  rw [F, ite_eq_right (by omega)]
  exact Finset.sum_attach n.primeFactors fun p =>
    n.factorization p * if p = 2 then 1 else F (p - 1)
theorem F_one: F 1 = 0 := by
  rw [F]
  simp
private theorem F_prime {p: ℕ} (hp: p.Prime): F p = if p = 2 then 1 else F (p - 1) := by
  rw [F_eq_sum hp.two_le, hp.primeFactors, Finset.sum_singleton, hp.factorization_self,
    one_mul]
theorem F_eq_sum_factorization {n: ℕ} (hn: n ≠ 0) :
    F n = ∑ q ∈ n.primeFactors, n.factorization q * F q := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp [F_one]
  rw [F_eq_sum h]
  exact Finset.sum_congr rfl fun q hq => by rw [F_prime (Nat.prime_of_mem_primeFactors hq)]
private theorem F_eq_finsuppSum {n: ℕ} (hn: n ≠ 0) :
    F n = n.factorization.sum fun q e => e * F q := by
  rw [F_eq_sum_factorization hn, Finsupp.sum, Nat.support_factorization]
theorem F_mul {m n: ℕ} (hm: m ≠ 0) (hn: n ≠ 0): F (m * n) = F m + F n := by
  rw [F_eq_finsuppSum (mul_ne_zero hm hn), Nat.factorization_mul hm hn,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    ← F_eq_finsuppSum hm, ← F_eq_finsuppSum hn]
theorem F_two: F 2 = 1 := by
  rw [F_prime Nat.prime_two, ite_eq_left rfl]
theorem F_prime_of_ne_two {p: ℕ} (hp: p.Prime) (h2: p ≠ 2): F p = F (p - 1) := by
  rw [F_prime hp, ite_eq_right h2]
private theorem F_pow {p: ℕ} (hp: p ≠ 0) (k: ℕ): F (p ^ k) = k * F p := by
  induction k with
  | zero => simp [F_one]
  | succ k ih => rw [pow_succ, F_mul (pow_ne_zero _ hp) hp, ih]; ring
private theorem F_odd_prime {p: ℕ} (hp: p.Prime) (h2: p ≠ 2) :
    1 ≤ (p - 1) / 2 ∧ p = 2 * ((p - 1) / 2) + 1 ∧ F p = 1 + F ((p - 1) / 2) := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two h2
  have := hp.two_le
  refine ⟨by omega, by omega, ?_⟩
  rw [F_prime_of_ne_two hp h2, show p - 1 = 2 * ((p - 1) / 2) by omega,
    F_mul two_ne_zero (by omega), F_two]
  congr 2
  omega
private theorem induction_on_primes_mul {P: ℕ → Prop} (h1: P 1)
    (hp : ∀ p, p.Prime → (∀ m, m ≠ 0 → m < p → P m) → P p)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → P a → P b → P (a * b)) : ∀ n, n ≠ 0 → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact h1
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < n by omega)
    have hdvd := Nat.minFac_dvd n
    have hq : n / n.minFac < n := Nat.div_lt_self (by omega) hmin.one_lt
    have hq0 : n / n.minFac ≠ 0 := (Nat.div_pos hle hmin.pos).ne'
    rw [← Nat.mul_div_cancel' hdvd]
    exact hmul _ _ hmin.ne_zero hq0
      (hp _ hmin fun m hm hlt => ih m (by omega) hm) (ih _ hq hq0)
theorem log_div_log_three_le_F {n: ℕ} (hn: n ≠ 0): Real.log n / Real.log 3 ≤ F n := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine induction_on_primes_mul (P := fun n => Real.log n / Real.log 3 ≤ F n)
    (by simp [F_one]) (fun p hp ih => ?_) (fun a b ha hb iha ihb => ?_) n hn
  · by_cases h2 : p = 2
    · subst h2
      simp only [F_two, Nat.cast_one, Nat.cast_ofNat]
      rw [div_le_one h3]
      exact Real.log_le_log (by norm_num) (by norm_num)
    obtain ⟨hm1, hpm, hF⟩ := F_odd_prime hp h2
    set m := (p - 1) / 2
    have ihm := ih m (by omega) (by omega)
    have hlog : Real.log p ≤ Real.log 3 + Real.log m := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by rw [hpm]; push_cast; linarith)
    rw [hF, Nat.cast_add, Nat.cast_one, div_le_iff₀ h3]
    rw [div_le_iff₀ h3] at ihm
    linarith
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div, F_mul ha hb,
      Nat.cast_add]
    exact add_le_add iha ihb
theorem F_le_log_div_log_two {n: ℕ} (hn: n ≠ 0): (F n: ℝ) ≤ Real.log n / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine induction_on_primes_mul (P := fun n => (F n : ℝ) ≤ Real.log n / Real.log 2)
    (by simp [F_one]) (fun p hp ih => ?_) (fun a b ha hb iha ihb => ?_) n hn
  · by_cases hp2 : p = 2
    · subst hp2
      simp only [F_two, Nat.cast_one, Nat.cast_ofNat, div_self h2.ne', le_refl]
    obtain ⟨hm1, hpm, hF⟩ := F_odd_prime hp hp2
    set m := (p - 1) / 2
    have ihm := ih m (by omega) (by omega)
    have hlog : Real.log 2 + Real.log m ≤ Real.log p := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [hpm]; push_cast; linarith)
    rw [hF, Nat.cast_add, Nat.cast_one, le_div_iff₀ h2]
    rw [le_div_iff₀ h2] at ihm
    linarith
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div, F_mul ha hb,
      Nat.cast_add]
    exact add_le_add iha ihb
private theorem F_totient_add {n: ℕ} (hn: n ≠ 0) :
    F (Nat.totient n) + (if 2 ∣ n then 1 else 0) = F n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    rw [Nat.totient_prime_pow hp hk, F_mul (pow_ne_zero _ hp.ne_zero) hp1, F_pow hp.ne_zero,
      F_pow hp.ne_zero]
    by_cases h2 : p = 2
    · subst h2
      rw [ite_eq_left (dvd_pow_self 2 hk.ne'), F_two]
      simp only [Nat.reduceSub, F_one]
      omega
    · have hndvd : ¬ 2 ∣ p ^ k := fun h =>
        h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
          (Nat.prime_two.dvd_of_dvd_pow h)).symm
      rw [ite_eq_right hndvd, ← F_prime_of_ne_two hp h2]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
      simp only [zero_add, Nat.add_sub_cancel]
      ring
  | zero => exact absurd rfl hn
  | one => simp [F_one]
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have iha := iha ha0
    have ihb := ihb hb0
    rw [Nat.totient_mul hab, F_mul (by simpa using ha0) (by simpa using hb0), F_mul ha0 hb0]
    have hmul : 2 ∣ a * b ↔ 2 ∣ a ∨ 2 ∣ b := Nat.prime_two.dvd_mul
    have hnot : ¬ (2 ∣ a ∧ 2 ∣ b) := fun h => by
      have := Nat.dvd_gcd h.1 h.2
      rw [hab.gcd_eq_one] at this
      omega
    split_ifs at iha ihb ⊢ <;> omega
private theorem f_eq_of_iterate_iff {n c: ℕ} (hc: 1 ≤ c)
    (h : ∀ k, 1 ≤ k → (Nat.totient^[k] n = 1 ↔ c ≤ k)) : f n = c :=
  le_antisymm (Nat.sInf_le ⟨hc, (h c hc).2 le_rfl⟩)
    (le_csInf ⟨c, hc, (h c hc).2 le_rfl⟩ fun k hk => (h k hk.1).1 hk.2)
private theorem iterate_totient_eq_one_iff_of_even {n: ℕ} (hn: 2 ≤ n) (he: Even n) (k: ℕ) :
    Nat.totient^[k] n = 1 ↔ F n ≤ k := by
  induction k generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := he
    rw [← two_mul, F_mul two_ne_zero (by omega), F_two]
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ k ih =>
    have hF := F_totient_add (show n ≠ 0 by omega)
    rw [ite_eq_left (even_iff_two_dvd.1 he)] at hF
    rw [Function.iterate_succ_apply]
    by_cases h1 : Nat.totient n = 1
    · rw [h1, Function.iterate_fixed Nat.totient_one, ← hF, h1, F_one]
      simp
    have h0 : Nat.totient n ≠ 0 := (Nat.totient_pos.2 (by omega)).ne'
    have h3 : 2 < n := by
      by_contra h
      exact h1 (Nat.totient_eq_one_iff.2 (by omega))
    rw [ih (by omega) (Nat.totient_even h3)]
    omega
theorem f_eq_F_of_even {n: ℕ} (hn: 2 ≤ n) (he: Even n): f n = F n := by
  have hF := (iterate_totient_eq_one_iff_of_even hn he 0).not.1
    (by simp only [Function.iterate_zero, id_eq]; omega)
  exact f_eq_of_iterate_iff (by omega) fun k _ => iterate_totient_eq_one_iff_of_even hn he k
theorem f_eq_F_add_one_of_odd {n: ℕ} (hn: 2 ≤ n) (ho: Odd n): f n = F n + 1 := by
  have h3 : 2 < n := by obtain ⟨m, rfl⟩ := ho; omega
  have hF := F_totient_add (show n ≠ 0 by omega)
  rw [ite_eq_right (Nat.not_even_iff_odd.2 ho ∘ even_iff_two_dvd.2), add_zero] at hF
  have h2 : 2 ≤ Nat.totient n := by
    have h0 : Nat.totient n ≠ 0 := (Nat.totient_pos.2 (by omega)).ne'
    have h1 : Nat.totient n ≠ 1 := fun h => by have := Nat.totient_eq_one_iff.1 h; omega
    omega
  refine f_eq_of_iterate_iff (by omega) fun k hk => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply, iterate_totient_eq_one_iff_of_even h2 (Nat.totient_even h3),
    hF]
  omega
theorem abs_f_sub_F_le_one {n: ℕ} (hn: 1 ≤ n): |(f n: ℝ) - F n| ≤ 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have : f 1 = 1 :=
      f_eq_of_iterate_iff le_rfl fun k hk => by simp [Function.iterate_fixed Nat.totient_one, hk]
    simp [this, F_one]
  rcases Nat.even_or_odd n with he | ho
  · simp [f_eq_F_of_even h he]
  · simp [f_eq_F_add_one_of_odd h ho]
end Erdos408
end

section
namespace Erdos408
noncomputable def primesIoc (y z : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime
theorem dyadicPrimes_eq_primesIoc (x: ℝ): dyadicPrimes x = primesIoc x (2 * x) :=
  rfl
theorem mem_primesIoc {y z: ℝ} {q: ℕ} :
    q ∈ primesIoc y z ↔ q.Prime ∧ y < q ∧ (q : ℝ) ≤ z := by
  simp only [primesIoc, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hy, hz⟩, hq⟩
    exact ⟨hq, (Nat.floor_lt' hq.ne_zero).1 hy, (Nat.le_floor_iff' hq.ne_zero).1 hz⟩
  · rintro ⟨hq, hy, hz⟩
    exact ⟨⟨(Nat.floor_lt' hq.ne_zero).2 hy, (Nat.le_floor_iff' hq.ne_zero).2 hz⟩, hq⟩
theorem mem_primesIoc_one {x: ℝ} {q: ℕ}: q ∈ primesIoc 1 x ↔ q.Prime ∧ (q: ℝ) ≤ x := by
  rw [mem_primesIoc]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by exact_mod_cast h.1.one_lt, h.2⟩⟩
theorem sum_primesIoc_add (g: ℕ → ℝ) {y z w: ℝ} (hyz: y ≤ z) (hzw: z ≤ w) :
    ∑ p ∈ primesIoc y z, g p + ∑ p ∈ primesIoc z w, g p = ∑ p ∈ primesIoc y w, g p := by
  simp only [primesIoc, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor hyz) (Nat.floor_le_floor hzw)
noncomputable def harmonicF (x : ℝ) : ℝ :=
  ∑ q ∈ primesIoc 1 x, (F q : ℝ) / q
noncomputable def harmonicFSq (x : ℝ) : ℝ :=
  ∑ q ∈ primesIoc 1 x, (F q : ℝ) ^ 2 / q
noncomputable def harmonicFPair (x : ℝ) : ℝ :=
  ∑ q ∈ primesIoc 1 x, ∑ r ∈ primesIoc 1 (x / q) with r ≠ q, (F q : ℝ) * F r / (q * r)
noncomputable def primeF (x : ℝ) : ℝ :=
  ∑ p ∈ primesIoc 1 x, (F p : ℝ)
noncomputable def primeFSq (x : ℝ) : ℝ :=
  ∑ p ∈ primesIoc 1 x, (F p : ℝ) ^ 2
end Erdos408
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.

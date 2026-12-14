import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Tactic

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def WangSieveS4S5S6SingleMarkUpperPremises : Prop :=
  by
    classical
    exact
      let defect : ℕ → ℝ := fun p =>
          if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
      let universal : ℝ := ∏' p : ℕ, (1 - defect p)
      let divisors : ℕ → ℝ := fun N =>
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let H : ℕ → ℝ := fun N =>
        universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
      let primeInputs : ℕ → Finset ℕ := fun N =>
        (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
      let allowed : ℕ → Finset ℕ := fun N =>
        (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
      let hasSurvived : ℕ → ℕ → Prop := fun N m =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
      let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
        m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
      let normalizedSieve : ℝ → ℝ → ℕ → ℝ := fun a b N =>
        (∑ p ∈ Finset.range N,
          @ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
            (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
              (Classical.propDecidable (hasSurvived N (N - p))))
            ((interval N (N - p) a b).card : ℝ) 0) / H N
      let upper : ℝ → ℝ → ℝ → Prop := fun a b c =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → normalizedSieve a b N ≤ c + ε
      show Prop from
        upper (25 / 128) (1 / 4) (3259340659879813 / 1000000000000000) ∧
        upper (1 / 4) (57 / 224) (272399240070581 / 1000000000000000) ∧
        upper (57 / 224) (29 / 100) (459350772621713 / 200000000000000)

def WangSieveS2SecondCutoffBaseLower : Prop :=
  by
    classical
    exact
      let defect : ℕ → ℝ := fun p =>
          if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
      let universal : ℝ := ∏' p : ℕ, (1 - defect p)
      let divisors : ℕ → ℝ := fun N =>
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let H : ℕ → ℝ := fun N =>
        universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
      let primeInputs : ℕ → Finset ℕ := fun N =>
        (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
      let allowed : ℕ → Finset ℕ := fun N =>
        (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
      let hasSurvived : ℕ → ℕ → Prop := fun N m =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
      let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
        m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
      let survivedAt : ℕ → ℕ → ℝ → Prop := fun N m t =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ t → ¬ q ∣ m
      let normalized := fun (weight : ℕ → ℕ → ℝ) (N : ℕ) =>
        (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
          (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
            (Classical.propDecidable (hasSurvived N (N - p))))
          (weight N (N - p)) 0)) / H N
      let lower := fun (a : ℝ) (f : ℕ → ℝ) =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → a - ε ≤ f N
      let upper := fun (a : ℝ) (f : ℕ → ℝ) =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → f N ≤ a + ε
      show Prop from
        lower (215509262438483 / 31000000000000)
          (normalized fun N m => @ite ℝ (survivedAt N m (31 / 200))
            (Classical.propDecidable _) 1 0)

def WangSieveS7ThirdBandSingleMarkUpper : Prop :=
  by
    classical
    exact
      let defect : ℕ → ℝ := fun p =>
          if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
      let universal : ℝ := ∏' p : ℕ, (1 - defect p)
      let divisors : ℕ → ℝ := fun N =>
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let H : ℕ → ℝ := fun N =>
        universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
      let primeInputs : ℕ → Finset ℕ := fun N =>
        (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
      let allowed : ℕ → Finset ℕ := fun N =>
        (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
      let hasSurvived : ℕ → ℕ → Prop := fun N m =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
      let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
        m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
      let survivedAt : ℕ → ℕ → ℝ → Prop := fun N m t =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ t → ¬ q ∣ m
      let normalized := fun (weight : ℕ → ℕ → ℝ) (N : ℕ) =>
        (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
          (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
            (Classical.propDecidable (hasSurvived N (N - p))))
          (weight N (N - p)) 0)) / H N
      let lower := fun (a : ℝ) (f : ℕ → ℝ) =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → a - ε ≤ f N
      let upper := fun (a : ℝ) (f : ℕ → ℝ) =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → f N ≤ a + ε
      show Prop from
        upper (2207972642452751 / 1000000000000000)
          (normalized fun N m => ((interval N m (25 / 128) (29 / 125)).card : ℝ))

def WangSieveS8S10PairMarkLowerBounds : Prop :=
  by
    classical
    exact
      let defect : ℕ → ℝ := fun p =>
          if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
      let universal : ℝ := ∏' p : ℕ, (1 - defect p)
      let divisors : ℕ → ℝ := fun N =>
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let H : ℕ → ℝ := fun N =>
        universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
      let primeInputs : ℕ → Finset ℕ := fun N =>
        (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
      let allowed : ℕ → Finset ℕ := fun N =>
        (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
      let hasSurvived : ℕ → ℕ → Prop := fun N m =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
      let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
        m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
      let survivedAt : ℕ → ℕ → ℝ → Prop := fun N m t =>
        ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ t → ¬ q ∣ m
      let normalized := fun (weight : ℕ → ℕ → ℝ) (N : ℕ) =>
        (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
          (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
            (Classical.propDecidable (hasSurvived N (N - p))))
          (weight N (N - p)) 0)) / H N
      let lower := fun (a : ℝ) (f : ℕ → ℝ) =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → a - ε ≤ f N
      let upper := fun (a : ℝ) (f : ℕ → ℝ) =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → f N ≤ a + ε
      show Prop from
        let A := fun N m : ℕ => interval N m (9 / 100) (31 / 200)
        let B := fun N m : ℕ => interval N m (31 / 200) (25 / 128)
        let C := fun N m : ℕ => interval N m (25 / 128) (29 / 125)
        (lower (872214265541087 / 500000000000000 + 1103947732167 / 62500000000000)
          (normalized fun N m => (((A N m).powersetCard 2).card : ℝ))) ∧
        (lower (1382621979308897 / 1000000000000000 + 5986965065431 / 1000000000000000)
          (normalized fun N m => (((B N m) ×ˢ (A N m)).card : ℝ))) ∧
        (lower (178112306973303 / 250000000000000)
          (normalized fun N m => (((C N m) ×ˢ (A N m)).card : ℝ)))

def MarkedNestedCharacterErrorBudget : Prop :=
  by
    classical
    exact
      ∀ {ι : Type*} {characters : ι → Type*}
        (support : Finset ι) (indices : ∀ i, Finset (characters i))
        (coeff error : ι → ℝ) (column center : ∀ i, characters i → ℂ),
        (∀ i ∈ support, ∀ χ ∈ indices i, ‖column i χ - center i χ‖ ≤ error i) →
        ‖(∑ i ∈ support, (coeff i : ℂ) * ∑ χ ∈ indices i, column i χ) -
          (∑ i ∈ support, (coeff i : ℂ) * ∑ χ ∈ indices i, center i χ)‖ ≤
          ∑ i ∈ support, |coeff i| * ((indices i).card : ℝ) * error i

def MarkedSlabIntegerLabelEnclosure : Prop :=
  by
    classical
    exact
      ∀ (denominator prime base step : ℕ),
        0 < denominator → 2 < prime → step ≤ 16 →
        let scale : ℕ := 10 ^ 10
        let numerator := scale * base * (16 * (prime - 1))
        let divisor := denominator * (16 * (prime - 1) - step)
        let roundedUp := numerator / divisor + if numerator % divisor = 0 then 0 else 1
        let label := ((base : ℝ) / denominator) / (1 - ((step : ℝ) / 16) / ((prime : ℝ) - 1))
        ((numerator / divisor : ℕ) : ℝ) ≤ (scale : ℝ) * label ∧
          (scale : ℝ) * label ≤ (roundedUp : ℝ)

def OrdinaryMarkedLogThresholdBandEnclosure : Prop :=
  by
    classical
    exact
      ∀ {left right length : ℝ} {first last mark : ℕ},
        0 < left → left ≤ length → length ≤ right → 0 < first → first ≤ mark → mark ≤ last →
        let level := (19 / 40 : ℝ) * length - Real.log (mark : ℝ)
        (19 / 40 : ℝ) - Real.log (last : ℝ) / left ≤ level / length ∧
          level / length ≤ (19 / 40 : ℝ) - Real.log (first : ℝ) / right

def BinaryPolynomialLiouvilleBoundedSquareDivisorExpansion : Prop :=
  by
    classical
    exact
      ∀ (f : Polynomial (ZMod 2)), f.Monic → ∀ N : ℕ, f.natDegree / 2 ≤ N →
        letI : Fintype (Polynomial.degreeLT (ZMod 2) (N + 1)) :=
          Fintype.ofEquiv (Fin (N + 1) → ZMod 2)
            (Polynomial.degreeLTEquiv (ZMod 2) (N + 1)).toEquiv.symm
        let monicDegLE := ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N + 1))).image
            Subtype.val).filter Polynomial.Monic
        (if f = 0 then (0 : ℤ) else (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) =
          ∑ D ∈ monicDegLE, if D ^ 2 ∣ f then
            UniqueFactorizationMonoid.moebius (Polynomial.divByMonic f (D ^ 2)) else 0

def BinaryPolynomialCompatibleTupleLcmDegreeBudget : Prop :=
  by
    classical
    exact
      ∀ (L : ℕ) (h d : Fin L → Polynomial (ZMod 2)),
        Function.Injective h →
        ((∀ i, (d i).Monic) ∧ ∃ r : Polynomial (ZMod 2), ∀ i, (d i) ^ 2 ∣ r + h i) →
        let indices : Finset (Fin L) := Finset.univ
        let support := fun f : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
        let mult := fun f P : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).count P
        let D := ∏ P ∈ indices.biUnion (fun i => support (d i)), P ^ (indices.sup (fun i => mult (d i) P))
        let B := ∑ p ∈ (indices ×ˢ indices).filter (fun p => p.1 < p.2),
          (h p.1 + h p.2).natDegree / 2
        (∑ i : Fin L, (d i).natDegree) ≤ D.natDegree + B

def BinaryPolynomialLiouvilleCrtDegreeWeightSum : Prop :=
  by
    classical
    exact
      ∀ L B : ℕ, ∃ A > (0 : ℝ), ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ((k + B + 1 : ℕ) : ℝ) ^ L *
          ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ A

end
end GoldbachPaperPorts

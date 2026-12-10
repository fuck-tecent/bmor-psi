import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ZetaValues
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.Abel

/- Adapted from the analytic number theory library of lixiang90 at project revision 0851ae8f, AnalyticNumberTheory.SieveMethods.CombinatorialSieve, Apache License 2.0. -/
noncomputable section

open Finset Filter Asymptotics

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical



namespace AnalyticNumberTheory.SieveMethods

 

section SieveSetting

 

def primeFinset (z : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊z⌋₊

 

theorem mem_primeFinset_iff {z : ℝ} {p : ℕ} :
    p ∈ primeFinset z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  unfold primeFinset
  rw [Nat.mem_primesLE]
  constructor
  · rintro ⟨hp_le, hp⟩
    refine ⟨hp, ?_⟩
    by_cases hz : 0 ≤ z
    · exact (Nat.le_floor_iff hz).mp hp_le
    · have hz_lt : z < 0 := lt_of_not_ge hz
      rw [Nat.floor_of_nonpos hz_lt.le] at hp_le
      have hp0 : p = 0 := Nat.le_zero.mp hp_le
      subst hp0
      exact absurd hp Nat.not_prime_zero
  · rintro ⟨hp, hpz⟩
    have hz : 0 ≤ z := le_trans (Nat.cast_nonneg p) hpz
    exact ⟨(Nat.le_floor_iff hz).mpr hpz, hp⟩

 

def primeProd (z : ℝ) : ℕ :=
  ∏ p ∈ primeFinset z, p

 

theorem primeProd_eq_primorial (z : ℝ) : primeProd z = primorial ⌊z⌋₊ := by
  rw [primeProd, primeFinset, primorial_eq_prod_primesLE]

 

theorem primeProd_pos (z : ℝ) : 0 < primeProd z := by
  rw [primeProd_eq_primorial]
  exact primorial_pos _

 

theorem primeProd_ne_zero (z : ℝ) : primeProd z ≠ 0 :=
  (primeProd_pos z).ne'

 

theorem primeProd_squarefree (z : ℝ) : Squarefree (primeProd z) := by
  rw [primeProd_eq_primorial]
  exact squarefree_primorial _

 

theorem primeFactors_primeProd (z : ℝ) : (primeProd z).primeFactors = primeFinset z := by
  rw [primeProd_eq_primorial, primeFactors_primorial, primeFinset]

 

theorem prime_dvd_primeProd_iff {z : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∣ primeProd z ↔ (p : ℝ) ≤ z := by
  constructor
  · intro h
    have hmem : p ∈ (primeProd z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, h, primeProd_ne_zero z⟩
    rw [primeFactors_primeProd, mem_primeFinset_iff] at hmem
    exact hmem.2
  · intro h
    have hmem : p ∈ (primeProd z).primeFactors := by
      rw [primeFactors_primeProd, mem_primeFinset_iff]
      exact ⟨hp, h⟩
    exact (Nat.mem_primeFactors.mp hmem).2.1

 

def sieveMultiple (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter (fun n => d ∣ n)

 

def siftedCountOf (A : Finset ℕ) (P : ℕ) : ℕ :=
  (A.filter (fun n => Nat.Coprime n P)).card

 

@[simp]
theorem siftedCountOf_one (A : Finset ℕ) : siftedCountOf A 1 = A.card := by
  simp [siftedCountOf]

 

structure SieveData where
   
  A : Finset ℕ
   
  prodPrimes : ℝ → ℕ
   
  prodPrimes_squarefree : ∀ z : ℝ, Squarefree (prodPrimes z)
   
  X : ℝ
   
  omega : ArithmeticFunction ℝ
   
  omega_mult : omega.IsMultiplicative
   
  omega_nonneg_of_prime : ∀ p : ℕ, p.Prime → 0 ≤ omega p
   
  omega_lt_of_prime : ∀ p : ℕ, p.Prime → omega p < (p : ℝ)

namespace SieveData

 

def density (s : SieveData) (d : ℕ) : ℝ :=
  s.omega d / (d : ℝ)

 

@[simp]
theorem density_zero (s : SieveData) : s.density 0 = 0 := by
  simp [density]

 

@[simp]
theorem density_one (s : SieveData) : s.density 1 = 1 := by
  simp [density, s.omega_mult.map_one]

 

def densityArith (s : SieveData) : ArithmeticFunction ℝ where
  toFun := s.density
  map_zero' := s.density_zero

 

@[simp]
theorem densityArith_apply (s : SieveData) (d : ℕ) : s.densityArith d = s.density d :=
  rfl

 

end SieveData

end SieveSetting

 

section InclusionExclusionAndWeights

private lemma sum_divisors_moebius_gcd_eq_ite {P : ℕ} (hP : P ≠ 0) (n : ℕ) :
    ∑ d ∈ P.divisors, (if d ∣ n then (μ d : ℤ) else 0) =
      if Nat.Coprime n P then 1 else 0 := by
  let g := Nat.gcd n P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (Nat.pos_of_ne_zero hP)
  have hg_dvd : g ∣ P := Nat.gcd_dvd_right n P
  have hflt : P.divisors.filter (· ∣ n) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, g, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdP, _⟩, hdn⟩
      exact ⟨⟨hdn, hdP⟩, hg_pos.ne'⟩
    · rintro ⟨⟨hdn, hdP⟩, _⟩
      exact ⟨⟨hdP, hP⟩, hdn⟩
  rw [← Finset.sum_filter, hflt]
  have hzeta := congrArg (fun f : ArithmeticFunction ℤ => f g)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hzeta
  have hsum : ∑ x ∈ g.divisorsAntidiagonal,
      (μ x.1 : ℤ) * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ g.divisors, (μ d : ℤ) := by
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x hx
      exact Nat.fst_mem_divisors_of_mem_antidiagonal hx
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Nat.mem_divisorsAntidiagonal.mp hx₁
      have h2 := Nat.mem_divisorsAntidiagonal.mp hx₂
      have hx1_nz : x₁.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact hg_pos.ne' h1.1.symm
      have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1_nz)
        (h1.1.trans (heq ▸ h2.1.symm))
      exact Prod.ext heq hsnd
    · intro d hd
      have hdg := Nat.dvd_of_mem_divisors hd
      exact ⟨(d, g / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdg, hg_pos.ne'⟩,
        rfl⟩
    · intro x hx
      have hx2_nz : x.2 ≠ 0 := by
        intro h0
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [h0, mul_zero] at h1
        exact hg_pos.ne' h1.symm
      have hζ : (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 = 1 := by
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2_nz]
      rw [hζ, mul_one]
  rw [← hsum, hzeta]

 

theorem legendre_inclusion_exclusion_int (A : Finset ℕ) {P : ℕ} (hP : P ≠ 0) :
    (siftedCountOf A P : ℤ) =
      ∑ d ∈ P.divisors, (μ d : ℤ) * ((sieveMultiple A d).card : ℤ) := by
  have h1 : (siftedCountOf A P : ℤ) =
      ∑ n ∈ A, (if Nat.Coprime n P then (1 : ℤ) else 0) := by
    unfold siftedCountOf
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [h1]
  calc
    ∑ n ∈ A, (if Nat.Coprime n P then (1 : ℤ) else 0)
        = ∑ n ∈ A, ∑ d ∈ P.divisors, (if d ∣ n then (μ d : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            exact (sum_divisors_moebius_gcd_eq_ite hP n).symm
    _ = ∑ d ∈ P.divisors, ∑ n ∈ A, (if d ∣ n then (μ d : ℤ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ P.divisors, (μ d : ℤ) * ((sieveMultiple A d).card : ℤ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [sieveMultiple, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul, mul_comm]

 

theorem legendre_inclusion_exclusion (A : Finset ℕ) {P : ℕ} (hP : P ≠ 0) :
    (siftedCountOf A P : ℝ) =
      ∑ d ∈ P.divisors, (μ d : ℝ) * ((sieveMultiple A d).card : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (legendre_inclusion_exclusion_int A hP)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h

 

end InclusionExclusionAndWeights

 

section BrunsPureSieve

 

def brunPureWeights (r : ℕ) (d : ℕ) : ℝ :=
  if d.primeFactors.card ≤ r then (μ d : ℝ) else 0

 

@[simp]
theorem brunPureWeights_one (r : ℕ) : brunPureWeights r 1 = 1 := by
  simp [brunPureWeights]

 

end BrunsPureSieve

 

section BuchstabIdentity

 

end BuchstabIdentity

 

section RosserIwaniecSieve

 

def descPrimeList (d : ℕ) : List ℕ :=
  (d.primeFactors.sort (· ≤ ·)).reverse

 

@[simp]
theorem descPrimeList_one : descPrimeList 1 = [] := by
  simp [descPrimeList]

 

mutual
def rosserCondPlus (C : List ℕ → Prop) : List ℕ → Prop
  | [] => True
  | p :: t => C [p] ∧ rosserCondMinus (fun u => C (p :: u)) t
termination_by L => L.length

 

def rosserCondMinus (C : List ℕ → Prop) : List ℕ → Prop
  | [] => True
  | p :: t => rosserCondPlus (fun u => C (p :: u)) t
termination_by L => L.length

end

 

def rosserWeightsPlus (C : List ℕ → Prop) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d ≠ 0 ∧ rosserCondPlus C (descPrimeList d) then (μ d : ℝ) else 0

 

def rosserWeightsMinus (C : List ℕ → Prop) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d ≠ 0 ∧ rosserCondMinus C (descPrimeList d) then (μ d : ℝ) else 0

 

@[simp]
theorem rosserWeightsPlus_one (C : List ℕ → Prop) : rosserWeightsPlus C 1 = 1 := by
  simp [rosserWeightsPlus, rosserCondPlus]

 

@[simp]
theorem rosserWeightsMinus_one (C : List ℕ → Prop) : rosserWeightsMinus C 1 = 1 := by
  simp [rosserWeightsMinus, rosserCondMinus]

 

end RosserIwaniecSieve

 

section BrunsTwinPrimes

 

def twinOmega : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, (if p = 2 then (1 : ℝ) else 2)
  map_zero' := by simp

 

@[simp]
theorem twinOmega_one : twinOmega 1 = 1 := by
  simp [twinOmega]

 

end BrunsTwinPrimes

end AnalyticNumberTheory.SieveMethods

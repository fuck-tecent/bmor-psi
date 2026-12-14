import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P007

/- Ported and adapted to 4.36.0 from OpenAI Math and contributors. Apache 2.0.
   PrimeRows.NormFiberExtraction
   Mellin.FiniteEulerRestoration
   Hecke.FiniteEulerFactors
-/

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics

open Filter
open MulChar AddChar
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology

namespace ConcretePrimeRowBridge

section

open ActualEisensteinCubic ShortDraftHeckeBridge

abbrev K := CyclotomicField 3 ℚ
abbrev O := NumberField.RingOfIntegers K

instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

instance : IsPrincipalIdealRing O :=
  IsCyclotomicExtension.Rat.three_pid K

noncomputable def idealGenerator (I : Ideal O) : O :=
  Submodule.IsPrincipal.generator I

theorem span_idealGenerator (I : Ideal O) :
    Ideal.span {idealGenerator I} = I := by
  exact Submodule.IsPrincipal.span_singleton_generator I

theorem idealGenerator_injective : Function.Injective idealGenerator := by
  intro I J h
  calc
    I = Ideal.span {idealGenerator I} := (span_idealGenerator I).symm
    _ = Ideal.span {idealGenerator J} := by rw [h]
    _ = J := span_idealGenerator J

noncomputable def idealsUpTo (D : ℕ) : Finset (Ideal O) :=
  (Finset.Icc 1 D).biUnion
    (fun n => (Ideal.finite_setOfPred_absNorm_eq (S := O) n).toFinset)

theorem mem_idealsUpTo {D : ℕ} {I : Ideal O} :
    I ∈ idealsUpTo D ↔ 1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ D := by
  classical
  simp [idealsUpTo, Finset.mem_biUnion, Finset.mem_Icc]

noncomputable def columnsUpTo (D : ℕ) : Finset O :=
  by
    classical
    exact (idealsUpTo D).image idealGenerator

noncomputable def columnWeight {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (x : O) : ℂ :=
  baseChangeWeight χ (Ideal.span {x}) * W (Ideal.absNorm (Ideal.span {x}))

theorem columnWeight_idealGenerator {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (I : Ideal O) :
    columnWeight χ W (idealGenerator I) =
      baseChangeWeight χ I * W (Ideal.absNorm I) := by
  simp [columnWeight, span_idealGenerator]

theorem columnsUpTo_sum_eq_ideal_sum {q D : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) :
    (∑ x ∈ columnsUpTo D, columnWeight χ W x) =
      ∑ I ∈ idealsUpTo D,
        baseChangeWeight χ I * W (Ideal.absNorm I) := by
  classical
  rw [columnsUpTo, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro I hI
    exact columnWeight_idealGenerator χ W I
  · intro I hI J hJ h
    exact idealGenerator_injective h

noncomputable def goodLambda : O :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1

noncomputable def primePool (F : Finset (Ideal O)) : Finset (Ideal O) :=
  F.biUnion (fun I => (UniqueFactorizationMonoid.normalizedFactors I).toFinset)

theorem mem_primePool_iff {F : Finset (Ideal O)} {P : Ideal O} :
    P ∈ primePool F ↔
      ∃ I ∈ F, P ∈ UniqueFactorizationMonoid.normalizedFactors I := by
  classical
  simp only [primePool, Finset.mem_biUnion, Multiset.mem_toFinset]

theorem primePool_maximal (F : Finset (Ideal O))
    (_hFpos : ∀ I ∈ F, I ≠ ⊥) (i : primePool F) :
    (i.1).IsMaximal := by
  obtain ⟨I, hIF, hfac⟩ := mem_primePool_iff.mp i.property
  have hp : Prime i.1 := UniqueFactorizationMonoid.prime_of_normalized_factor i.1 hfac
  exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero

theorem primePool_good (F : Finset (Ideal O))
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    (i : primePool F) : goodLambda ∉ i.1 := by
  obtain ⟨I, hIF, hfac⟩ := mem_primePool_iff.mp i.property
  exact hFgood I hIF i.1 hfac

noncomputable def idealSupport (F : Finset (Ideal O)) (I : Ideal O) :
    Finset (primePool F) :=
  Finset.univ.filter (fun i => i.1 ∈ UniqueFactorizationMonoid.normalizedFactors I)

theorem mem_idealSupport_iff (F : Finset (Ideal O)) (I : Ideal O)
    (i : primePool F) :
    i ∈ idealSupport F I ↔ i.1 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
  classical
  simp [idealSupport]

theorem idealGenerator_mem_prime_of_support
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (I : Ideal O) (hIF : I ∈ F) (i : primePool F)
    (hi : i ∈ idealSupport F I) : idealGenerator I ∈ i.1 := by
  have hfac := (mem_idealSupport_iff F I i).mp hi
  have hle := ((Ideal.mem_normalizedFactors_iff (hFpos I hIF)).mp hfac).2
  have hmem : idealGenerator I ∈ Ideal.span {idealGenerator I} :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [span_idealGenerator I] at hmem
  exact hle hmem

noncomputable def idealSexticRow
    (F : Finset (Ideal O))
    (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    (I : Ideal O) (u : O) : ℂ := by
  letI : ∀ i : primePool F, (i.1).IsMaximal := primePool_maximal F hFpos
  exact ActualEisensteinCubic.finiteSquarefreeRow
    (fun i : primePool F => i.1) (primePool_good F hFgood)
    (idealSupport F I) u

theorem idealSexticRow_one
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    (I : Ideal O) : idealSexticRow F hFpos hFgood I 1 = 1 := by
  let : ∀ i : primePool F, (i.1).IsMaximal := primePool_maximal F hFpos
  exact ActualEisensteinCubic.finiteSquarefreeRow_one
    (fun i : primePool F => i.1) (primePool_good F hFgood)
    (idealSupport F I)

theorem baseChangeWeight_zero_of_not_squarefree {q : ℕ}
    (χ : DirichletCharacter ℂ q) (I : Ideal O)
    (hI : ¬ Squarefree I) : baseChangeWeight χ I = 0 := by
  rw [baseChangeWeight, UniqueFactorizationMonoid.moebius_of_not_squarefree hI]
  simp

private theorem idealMoebius_norm_le_one (I : Ideal O) :
    ‖((UniqueFactorizationMonoid.moebius I : ℤ) : ℂ)‖ ≤ 1 := by
  classical
  by_cases h : Squarefree I
  · rw [h.moebius_eq]
    simp
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    simp

theorem baseChangeWeight_norm_le_one {q : ℕ}
    (χ : DirichletCharacter ℂ q) (I : Ideal O) :
    ‖baseChangeWeight χ I‖ ≤ 1 := by
  rw [baseChangeWeight, norm_mul]
  have hμ := idealMoebius_norm_le_one I
  have hχ := χ.norm_le_one (Ideal.absNorm I)
  exact (mul_le_mul hμ hχ (norm_nonneg _) (by positivity)).trans (by norm_num)

theorem columnWeight_norm_le_one {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ)
    (hW : ∀ n, ‖W n‖ ≤ 1) (x : O) :
    ‖columnWeight χ W x‖ ≤ 1 := by
  rw [columnWeight, norm_mul]
  have hμ := baseChangeWeight_norm_le_one χ (Ideal.span {x})
  have hW' := hW (Ideal.absNorm (Ideal.span {x}))
  exact (mul_le_mul hμ hW' (norm_nonneg _) (by positivity)).trans (by norm_num)

noncomputable def elementRow
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (u : O) : ℂ := by
  classical
  letI : ∀ i : primePool F, (i.1).IsMaximal := primePool_maximal F hFpos
  exact ∑ x ∈ F.image idealGenerator,
    columnWeight χ W x *
      finiteSquarefreeRow (fun i : primePool F => i.1)
        (primePool_good F hFgood)
        (idealSupport F (Ideal.span {x})) u

noncomputable def idealRowSum
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (u : O) : ℂ :=
  ∑ I ∈ F,
    baseChangeWeight χ I * W (Ideal.absNorm I) *
      idealSexticRow F hFpos hFgood I u

theorem elementRow_eq_idealRowSum
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (u : O) :
    elementRow F hFpos hFgood χ W u =
      idealRowSum F hFpos hFgood χ W u := by
  classical
  let : ∀ i : primePool F, (i.1).IsMaximal := primePool_maximal F hFpos
  unfold elementRow idealRowSum
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro I hI
    rw [columnWeight_idealGenerator, span_idealGenerator]
    rfl
  · intro I hI J hJ h
    exact idealGenerator_injective h

theorem idealRowSum_one
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) :
    idealRowSum F hFpos hFgood χ W 1 =
      ∑ I ∈ F, baseChangeWeight χ I * W (Ideal.absNorm I) := by
  unfold idealRowSum
  apply Finset.sum_congr rfl
  intro I hI
  rw [idealSexticRow_one]
  ring

open ActualEisensteinCubic ShortDraftHeckeBridge
open scoped Classical

noncomputable def rowNormDisk (H : ℕ) : Finset O := by
  classical
  exact (ShortDraftLatticeCount.rowNormBall H).filter
    (fun u => 0 < Ideal.absNorm (Ideal.span {u}) ∧
      Ideal.absNorm (Ideal.span {u}) ≤ H)

theorem mem_rowNormDisk {H : ℕ} {u : O} :
    u ∈ rowNormDisk H ↔
      0 < Ideal.absNorm (Ideal.span {u}) ∧
      Ideal.absNorm (Ideal.span {u}) ≤ H := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr
      ⟨ShortDraftLatticeCount.mem_rowNormBall_of_absNorm_le H u h.2, h⟩

theorem sixth_power_rows_in_rowNormDisk
    {β : Type*} (selected : Finset β) (p : β → O)
    (D H : ℕ) (hD : 1 ≤ D)
    (hp : ∀ i ∈ selected, p i ≠ 0)
    (hnormupper : ∀ i ∈ selected,
      (Ideal.absNorm (Ideal.span {p i}) : ℝ) ≤
        (D : ℝ) ^ (11 / 60 : ℝ))
    (hH : Nat.floor ((D : ℝ) ^ (11 / 10 : ℝ)) ≤ H) :
    selected.image (fun i => p i ^ 6) ⊆ rowNormDisk H := by
  classical
  intro u hu
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  rw [mem_rowNormDisk]
  have hpNorm : Ideal.absNorm (Ideal.span {p i}) ≠ 0 :=
    (Ideal.absNorm_eq_zero_iff).not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr (hp i hi))
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one hDreal
  have hupper : (Ideal.absNorm (Ideal.span {p i ^ 6}) : ℝ) ≤
      (D : ℝ) ^ (11 / 10 : ℝ) := by
    calc
      (Ideal.absNorm (Ideal.span {p i ^ 6}) : ℝ) =
          (Ideal.absNorm (Ideal.span {p i}) : ℝ) ^ 6 := by
            exact_mod_cast ActualEisensteinCubic.principal_absNorm_pow (p i) 6
      _ ≤ ((D : ℝ) ^ (11 / 60 : ℝ)) ^ 6 := by
        gcongr
        exact hnormupper i hi
      _ = (D : ℝ) ^ (11 / 10 : ℝ) := by
        rw [← Real.rpow_mul_natCast hDpos.le (11 / 60 : ℝ) 6]
        congr 1
        norm_num
  constructor
  · rw [ActualEisensteinCubic.principal_absNorm_pow]
    exact pow_pos (Nat.pos_of_ne_zero hpNorm) 6
  · exact (Nat.le_floor hupper).trans hH

theorem baseChange_prime_extraction_from_MS
    {β : Type*} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ)
    (F : Finset (Ideal O))
    (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    (hW : ∀ n, ‖W n‖ ≤ 1)
    (selected : Finset β) (p : β → O)
    (D H : ℕ) (ε : ℝ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hFnorm : ∀ I ∈ F, Ideal.absNorm I ≤ D)
    (hp : ∀ i ∈ selected, p i ≠ 0)
    (hprime : ∀ i ∈ selected, (Ideal.span {p i} : Ideal O).IsMaximal)
    (hinj : Set.InjOn (fun i => (Ideal.span {p i} : Ideal O)) (selected : Set β))
    (hnormlower : ∀ i ∈ selected,
      (D : ℝ) ^ (11 / 60 : ℝ) / 2 ≤
        (Ideal.absNorm (Ideal.span {p i}) : ℝ))
    (hnormupper : ∀ i ∈ selected,
      (Ideal.absNorm (Ideal.span {p i}) : ℝ) ≤
        (D : ℝ) ^ (11 / 60 : ℝ))
    (hH : Nat.floor ((D : ℝ) ^ (11 / 10 : ℝ)) ≤ H)
    (hcount : (D : ℝ) ^ ((11 / 60 : ℝ) - ε) ≤ (selected.card : ℝ))
    (hmean :
      (∑ u ∈ rowNormDisk H,
        ‖idealRowSum F hFpos hFgood χ W u‖ ^ 2) ≤
        (D : ℝ) ^ ((21 / 10 : ℝ) + ε)) :
    ‖∑ I ∈ F, baseChangeWeight χ I * W (Ideal.absNorm I)‖ ≤
      384 * (D : ℝ) ^ ((23 / 24 : ℝ) + ε) := by
  classical
  let : ∀ i : primePool F, (i.1).IsMaximal := primePool_maximal F hFpos
  let P : primePool F → Ideal O := fun i => i.1
  let support : O → Finset (primePool F) :=
    fun x => idealSupport F (Ideal.span {x})
  let columns : Finset O := F.image idealGenerator
  let weight : O → ℂ := columnWeight χ W
  have hsupport : ∀ x ∈ columns, ∀ i ∈ support x, x ∈ P i := by
    intro x hx i hi
    obtain ⟨I, hIF, rfl⟩ := Finset.mem_image.mp hx
    dsimp [support, P] at hi ⊢
    rw [span_idealGenerator I] at hi
    exact idealGenerator_mem_prime_of_support F hFpos I hIF i hi
  have hcolnorm : ∀ x ∈ columns,
      Ideal.absNorm (Ideal.span {x}) ≤ D := by
    intro x hx
    obtain ⟨I, hIF, rfl⟩ := Finset.mem_image.mp hx
    rw [span_idealGenerator I]
    exact hFnorm I hIF
  have hweight : ∀ x ∈ columns, ‖weight x‖ ≤ 1 := by
    intro x hx
    exact columnWeight_norm_le_one χ W hW x
  have hmean' :
      (∑ u ∈ rowNormDisk H,
        ‖∑ x ∈ columns,
          weight x * finiteSquarefreeRow P (primePool_good F hFgood)
            (support x) u‖ ^ 2) ≤
        (D : ℝ) ^ ((21 / 10 : ℝ) + ε) := by
    calc
      _ = ∑ u ∈ rowNormDisk H,
          ‖idealRowSum F hFpos hFgood χ W u‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro u hu
            change ‖elementRow F hFpos hFgood χ W u‖ ^ 2 =
              ‖idealRowSum F hFpos hFgood χ W u‖ ^ 2
            rw [elementRow_eq_idealRowSum]
      _ ≤ _ := hmean
  have hrows : selected.image (fun i => p i ^ 6) ⊆ rowNormDisk H :=
    sixth_power_rows_in_rowNormDisk selected p D H hD hp hnormupper hH
  have hbound := finite_actual_prime_extraction_dyadic
    P (primePool_good F hFgood) columns support weight selected p
    (rowNormDisk H) D ε hD hε hp hprime hinj hrows
    hsupport hcolnorm hweight hnormlower hcount hmean'
  have hsum :
      (∑ x ∈ columns, weight x) =
        ∑ I ∈ F, baseChangeWeight χ I * W (Ideal.absNorm I) := by
    change (∑ x ∈ F.image idealGenerator, columnWeight χ W x) = _
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro I hIF
      exact columnWeight_idealGenerator χ W I
    · intro I hIF J hJF h
      exact idealGenerator_injective h
  rwa [hsum] at hbound

end

open ShortDraftHeckeBridge FiniteSFactor

noncomputable def outsideIdealsUpTo (S : Finset (Ideal O)) (D : ℕ) :
    Finset (Ideal O) := by
  classical
  exact (idealsUpTo D).filter (fun I => ∀ P ∈ S, ¬ P ∣ I)

theorem mem_outsideIdealsUpTo {S : Finset (Ideal O)} {D : ℕ}
    {I : Ideal O} :
    I ∈ outsideIdealsUpTo S D ↔
      1 ≤ Ideal.absNorm I ∧ Ideal.absNorm I ≤ D ∧
        (∀ P ∈ S, ¬ P ∣ I) := by
  classical
  simp [outsideIdealsUpTo, mem_idealsUpTo, and_assoc]

theorem outsideIdealsUpTo_ne_bot (S : Finset (Ideal O)) (D : ℕ)
    (I : Ideal O) (hI : I ∈ outsideIdealsUpTo S D) : I ≠ ⊥ := by
  have hn := (mem_outsideIdealsUpTo.mp hI).1
  intro h
  subst I
  simp at hn

theorem outsideIdealsUpTo_norm_le (S : Finset (Ideal O)) (D : ℕ)
    (I : Ideal O) (hI : I ∈ outsideIdealsUpTo S D) :
    Ideal.absNorm I ≤ D :=
  (mem_outsideIdealsUpTo.mp hI).2.1

theorem goodLambda_prime : Prime goodLambda := by
  let : IsCyclotomicExtension {3} ℚ K :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (IsCyclotomicExtension.zeta_spec 3 ℚ K).zeta_sub_one_prime'

theorem goodLambdaIdeal_maximal :
    (Ideal.span {goodLambda} : Ideal O).IsMaximal := by
  have hp : (Ideal.span {goodLambda} : Ideal O).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime goodLambda_prime
  have hne : (Ideal.span {goodLambda} : Ideal O) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr goodLambda_prime.ne_zero
  exact hp.isMaximal hne

theorem badPrime_cover_of_lambdaIdeal_mem
    (S : Finset (Ideal O))
    (hS : (Ideal.span {goodLambda} : Ideal O) ∈ S) :
    ∀ P : Ideal O, P.IsMaximal → goodLambda ∈ P → P ∈ S := by
  intro P hP hmem
  have hle : (Ideal.span {goodLambda} : Ideal O) ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr hmem
  have heq : (Ideal.span {goodLambda} : Ideal O) = P :=
    goodLambdaIdeal_maximal.eq_of_le hP.ne_top hle
  rwa [heq] at hS

theorem outsideIdealsUpTo_good
    (S : Finset (Ideal O)) (D : ℕ)
    (hSbad : ∀ P : Ideal O, P.IsMaximal → goodLambda ∈ P → P ∈ S)
    (I : Ideal O) (hI : I ∈ outsideIdealsUpTo S D)
    (Q : Ideal O) (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    goodLambda ∉ Q := by
  intro hmemLam
  have hne : I ≠ ⊥ := outsideIdealsUpTo_ne_bot S D I hI
  have hp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
  have hmax : Q.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hQS : Q ∈ S := hSbad Q hmax hmemLam
  have hdiv : Q ∣ I := (Ideal.dvd_iff_le).mpr
    ((Ideal.mem_normalizedFactors_iff hne).mp hQ).2
  exact (mem_outsideIdealsUpTo.mp hI).2.2 Q hQS hdiv

theorem idealsUpTo_eq_biUnion_fibers (D : ℕ) :
    idealsUpTo D =
      (Finset.Icc 1 D).biUnion FiniteSFactor.fiber := by
  rfl

private theorem normFibers_pairwiseDisjoint (D : ℕ) :
    ((Finset.Icc 1 D : Finset ℕ) : Set ℕ).PairwiseDisjoint
      FiniteSFactor.fiber := by
  intro n hn m hm hnm
  apply Finset.disjoint_left.mpr
  intro I hIn hIm
  exact hnm ((FiniteSFactor.mem_fiber.mp hIn).symm.trans
    (FiniteSFactor.mem_fiber.mp hIm))

theorem outsideIdealSum_eq_outsideCoeff_sum
    (S : Finset (Ideal O)) (D : ℕ)
    (w : Ideal O → ℂ) (W : ℕ → ℂ) :
    (∑ I ∈ outsideIdealsUpTo S D,
      w I * W (Ideal.absNorm I)) =
      ∑ n ∈ Finset.Icc 1 D,
        FiniteSFactor.outsideCoeff S w n * W n := by
  classical
  have hsets : outsideIdealsUpTo S D =
      (Finset.Icc 1 D).biUnion (fun n =>
        (FiniteSFactor.fiber n).filter (fun I => ∀ P ∈ S, ¬P ∣ I)) := by
    ext I
    simp [outsideIdealsUpTo, idealsUpTo_eq_biUnion_fibers,
      FiniteSFactor.mem_fiber, Finset.mem_biUnion]
  rw [hsets, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [FiniteSFactor.outsideCoeff, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I hI
    rw [FiniteSFactor.mem_fiber.mp hI]
    by_cases hgood : ∀ P ∈ S, ¬P ∣ I <;>
      simp [FiniteSFactor.outsideWeight, hgood]
  · intro n hn m hm hnm
    exact Finset.disjoint_filter_filter
      (normFibers_pairwiseDisjoint D hn hm hnm)

theorem outsideCoeff_prime_extraction_from_MS
    {β : Type*} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ)
    (S : Finset (Ideal O))
    (hSbad : ∀ P : Ideal O, P.IsMaximal → goodLambda ∈ P → P ∈ S)
    (hW : ∀ n, ‖W n‖ ≤ 1)
    (selected : Finset β) (p : β → O)
    (D H : ℕ) (ε : ℝ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hp : ∀ i ∈ selected, p i ≠ 0)
    (hprime : ∀ i ∈ selected, (Ideal.span {p i} : Ideal O).IsMaximal)
    (hinj : Set.InjOn (fun i => (Ideal.span {p i} : Ideal O)) (selected : Set β))
    (hnormlower : ∀ i ∈ selected,
      (D : ℝ) ^ (11 / 60 : ℝ) / 2 ≤
        (Ideal.absNorm (Ideal.span {p i}) : ℝ))
    (hnormupper : ∀ i ∈ selected,
      (Ideal.absNorm (Ideal.span {p i}) : ℝ) ≤
        (D : ℝ) ^ (11 / 60 : ℝ))
    (hH : Nat.floor ((D : ℝ) ^ (11 / 10 : ℝ)) ≤ H)
    (hcount : (D : ℝ) ^ ((11 / 60 : ℝ) - ε) ≤ (selected.card : ℝ))
    (hmean :
      (∑ u ∈ rowNormDisk H,
        ‖idealRowSum (outsideIdealsUpTo S D)
            (outsideIdealsUpTo_ne_bot S D)
            (outsideIdealsUpTo_good S D hSbad)
            χ W u‖ ^ 2) ≤
        (D : ℝ) ^ ((21 / 10 : ℝ) + ε)) :
    ‖∑ n ∈ Finset.Icc 1 D,
        FiniteSFactor.outsideCoeff S (baseChangeWeight χ) n * W n‖ ≤
      384 * (D : ℝ) ^ ((23 / 24 : ℝ) + ε) := by
  let F := outsideIdealsUpTo S D
  have hbound := baseChange_prime_extraction_from_MS χ W F
    (outsideIdealsUpTo_ne_bot S D)
    (outsideIdealsUpTo_good S D hSbad)
    hW selected p D H ε hD hε
    (outsideIdealsUpTo_norm_le S D)
    hp hprime hinj hnormlower hnormupper hH hcount hmean
  simpa only [F, outsideIdealSum_eq_outsideCoeff_sum] using hbound

open ShortDraftHeckeBridge FiniteSFactor Filter

theorem eventually_absorb_MS_and_count_constants
    (Cmean Ccount eta : ℝ) (hcount : 0 < Ccount) (heta : 0 < eta) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      Cmean ≤ (D : ℝ) ^ eta ∧ 1 ≤ Ccount * (D : ℝ) ^ eta := by
  have hpow : Tendsto (fun D : ℕ => (D : ℝ) ^ eta) atTop atTop :=
    (tendsto_rpow_atTop heta).comp tendsto_natCast_atTop_atTop
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp
    (hpow.eventually_ge_atTop (max Cmean Ccount⁻¹))
  refine ⟨D₀, fun D hD => ?_⟩
  have hlarge := hD₀ D hD
  constructor
  · exact (le_max_left _ _).trans hlarge
  · have hinv : Ccount⁻¹ ≤ (D : ℝ) ^ eta :=
      (le_max_right _ _).trans hlarge
    have hmul := mul_le_mul_of_nonneg_left hinv hcount.le
    simpa [hcount.ne'] using hmul

theorem outsideCoeff_prime_extraction_with_constants
    {β : Type*} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ)
    (S : Finset (Ideal O))
    (hSbad : ∀ P : Ideal O, P.IsMaximal → goodLambda ∈ P → P ∈ S)
    (hW : ∀ n, ‖W n‖ ≤ 1)
    (selected : Finset β) (p : β → O)
    (D H : ℕ) (ε : ℝ) (eta : ℝ) (Cmean Ccount : ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (heta : 0 ≤ eta)
    (hp : ∀ i ∈ selected, p i ≠ 0)
    (hprime : ∀ i ∈ selected, (Ideal.span {p i} : Ideal O).IsMaximal)
    (hinj : Set.InjOn (fun i => (Ideal.span {p i} : Ideal O)) (selected : Set β))
    (hnormlower : ∀ i ∈ selected,
      (D : ℝ) ^ (11 / 60 : ℝ) / 2 ≤
        (Ideal.absNorm (Ideal.span {p i}) : ℝ))
    (hnormupper : ∀ i ∈ selected,
      (Ideal.absNorm (Ideal.span {p i}) : ℝ) ≤
        (D : ℝ) ^ (11 / 60 : ℝ))
    (hH : Nat.floor ((D : ℝ) ^ (11 / 10 : ℝ)) ≤ H)
    (hcount : Ccount * (D : ℝ) ^ ((11 / 60 : ℝ) - ε) ≤
      (selected.card : ℝ))
    (hmean :
      (∑ u ∈ rowNormDisk H,
        ‖idealRowSum (outsideIdealsUpTo S D)
            (outsideIdealsUpTo_ne_bot S D)
            (outsideIdealsUpTo_good S D hSbad)
            χ W u‖ ^ 2) ≤
        Cmean * (D : ℝ) ^ ((21 / 10 : ℝ) + ε))
    (hmeanAbsorb : Cmean ≤ (D : ℝ) ^ eta)
    (hcountAbsorb : 1 ≤ Ccount * (D : ℝ) ^ eta) :
    ‖∑ n ∈ Finset.Icc 1 D,
        FiniteSFactor.outsideCoeff S (baseChangeWeight χ) n * W n‖ ≤
      384 * (D : ℝ) ^ ((23 / 24 : ℝ) + (ε + eta)) := by
  have hDreal : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one hDreal
  have hcount' :
      (D : ℝ) ^ ((11 / 60 : ℝ) - (ε + eta)) ≤
        (selected.card : ℝ) := by
    calc
      (D : ℝ) ^ ((11 / 60 : ℝ) - (ε + eta)) =
          1 * (D : ℝ) ^ ((11 / 60 : ℝ) - (ε + eta)) := by ring
      _ ≤ (Ccount * (D : ℝ) ^ eta) *
          (D : ℝ) ^ ((11 / 60 : ℝ) - (ε + eta)) :=
            mul_le_mul_of_nonneg_right hcountAbsorb
              (Real.rpow_nonneg hDpos.le _)
      _ = Ccount * (D : ℝ) ^ ((11 / 60 : ℝ) - ε) := by
            rw [mul_assoc, ← Real.rpow_add hDpos]
            congr 1
            ring_nf
      _ ≤ (selected.card : ℝ) := hcount
  have hmean' :
      (∑ u ∈ rowNormDisk H,
        ‖idealRowSum (outsideIdealsUpTo S D)
            (outsideIdealsUpTo_ne_bot S D)
            (outsideIdealsUpTo_good S D hSbad)
            χ W u‖ ^ 2) ≤
        (D : ℝ) ^ ((21 / 10 : ℝ) + (ε + eta)) := by
    calc
      _ ≤ Cmean * (D : ℝ) ^ ((21 / 10 : ℝ) + ε) := hmean
      _ ≤ (D : ℝ) ^ eta * (D : ℝ) ^ ((21 / 10 : ℝ) + ε) :=
          mul_le_mul_of_nonneg_right hmeanAbsorb
            (Real.rpow_nonneg hDpos.le _)
      _ = (D : ℝ) ^ ((21 / 10 : ℝ) + (ε + eta)) := by
          rw [← Real.rpow_add hDpos]
          congr 1
          ring
  exact outsideCoeff_prime_extraction_from_MS χ W S hSbad hW selected p
    D H (ε + eta) hD (add_nonneg hε heta) hp hprime hinj
    hnormlower hnormupper hH hcount' hmean'

end ConcretePrimeRowBridge

end

end OAI

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics

open Filter
open MulChar AddChar
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid

open Filter Asymptotics

namespace FiniteEulerRestoration

theorem isBigO_power_atTop_div_const {A : ℝ → ℂ} {σ N : ℝ}
    (hN : 0 < N) (hA : A =O[atTop] fun D : ℝ => D ^ σ) :
    (fun D : ℝ => A (D / N)) =O[atTop] (fun D : ℝ => D ^ σ) := by
  have hshift : (fun D : ℝ => A (D / N)) =O[atTop]
      (fun D : ℝ => (D / N) ^ σ) :=
    hA.comp_tendsto ((tendsto_div_const_atTop_of_pos hN).2 tendsto_id)
  have hconst : (fun D : ℝ => (N ^ σ)⁻¹ * D ^ σ) =O[atTop]
      (fun D : ℝ => D ^ σ) :=
    isBigO_const_mul_self (N ^ σ)⁻¹ (fun D : ℝ => D ^ σ) atTop
  have hpower : (fun D : ℝ => (D / N) ^ σ) =O[atTop]
      (fun D : ℝ => D ^ σ) := by
    apply hconst.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with D hD
    rw [Real.div_rpow hD hN.le]
    ring
  exact hshift.trans hpower

theorem isBigO_finite_Euler_shifts {ι : Type*} (s : Finset ι)
    (A : ℝ → ℂ) (c : ι → ℂ) (N : ι → ℝ) {σ : ℝ}
    (hN : ∀ i ∈ s, 0 < N i)
    (hA : A =O[atTop] fun D : ℝ => D ^ σ) :
    (fun D : ℝ => ∑ i ∈ s, c i * A (D / N i)) =O[atTop]
      (fun D : ℝ => D ^ σ) := by
  have hsum : (∑ i ∈ s, fun D : ℝ => c i * A (D / N i)) =O[atTop]
      (fun D : ℝ => D ^ σ) := by
    apply IsBigO.sum
    intro i hi
    exact (isBigO_power_atTop_div_const (hN i hi) hA).const_mul_left (c i)
  exact hsum.congr_left (by
    intro D
    simp only [Finset.sum_apply])

theorem tsum_dvd_shift {N : ℕ} (hN : 0 < N)
    (b : ℕ → ℂ) (φ : ℕ → ℂ) :
    (∑' n : ℕ, if N ∣ n then b (n / N) * φ n else 0) =
      ∑' m : ℕ, b m * φ (N * m) := by
  classical
  let f : ℕ → ℂ := fun n => if N ∣ n then b (n / N) * φ n else 0
  let g : ℕ → ℂ := fun m => b m * φ (N * m)
  have hindex (m : ℕ) : f (N * m) = g m := by
    simp [f, g, hN]
  change (∑' n : ℕ, f n) = ∑' m : ℕ, g m
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun x : Function.support g => N * x.1) ?_ ?_ ?_
  · intro x y hxy
    apply Subtype.ext
    exact Nat.mul_left_cancel hN hxy
  · intro n hn
    have hdiv : N ∣ n := by
      by_contra hnot
      have : f n = 0 := by simp [f, hnot]
      exact hn this
    let m := n / N
    have hnm : N * m = n := Nat.mul_div_cancel' hdiv
    have hgm : g m ≠ 0 := by
      intro hg
      apply hn
      rw [← hnm, hindex, hg]
    exact ⟨⟨m, hgm⟩, hnm⟩
  · intro x
    exact hindex x.1

theorem tsum_restore_one_prime {N : ℕ} (hN : 0 < N)
    (c : ℂ) (a b φ : ℕ → ℂ)
    (hcoeff : ∀ n, a n = b n + if N ∣ n then c * b (n / N) else 0)
    (hb : Summable (fun n => b n * φ n))
    (hshift : Summable (fun m => b m * φ (N * m))) :
    (∑' n : ℕ, a n * φ n) =
      (∑' n : ℕ, b n * φ n) +
        c * (∑' m : ℕ, b m * φ (N * m)) := by
  classical
  let f : ℕ → ℂ := fun n => if N ∣ n then b (n / N) * φ n else 0
  have hcomp : (fun m => f (N * m)) = (fun m => b m * φ (N * m)) := by
    funext m
    simp [f, hN]
  have hinj : Function.Injective (fun m : ℕ => N * m) :=
    fun _ _ h => Nat.mul_left_cancel hN h
  have hsupport : ∀ n, n ∉ Set.range (fun m : ℕ => N * m) → f n = 0 := by
    intro n hn
    have hnot : ¬N ∣ n := by
      intro hd
      exact hn ⟨n / N, Nat.mul_div_cancel' hd⟩
    simp [f, hnot]
  have hf : Summable f := by
    rw [← (hinj.summable_iff hsupport)]
    change Summable (fun m => f (N * m))
    rw [hcomp]
    exact hshift
  have hfc : Summable (fun n => c * f n) := hf.mul_left c
  have hpoint (n : ℕ) : a n * φ n = b n * φ n + c * f n := by
    rw [hcoeff n]
    by_cases hd : N ∣ n
    · simp [f, hd]
      ring
    · simp [f, hd]
  calc
    (∑' n : ℕ, a n * φ n) = ∑' n : ℕ, (b n * φ n + c * f n) := by
      congr 1
      funext n
      exact hpoint n
    _ = (∑' n : ℕ, b n * φ n) + ∑' n : ℕ, c * f n :=
      hb.tsum_add hfc
    _ = (∑' n : ℕ, b n * φ n) + c * (∑' m : ℕ, b m * φ (N * m)) := by
      rw [tsum_mul_left, tsum_dvd_shift hN b φ]

theorem tsum_restore_one_prime_exp {N : ℕ} (hN : 0 < N)
    (c : ℂ) (a b : ℕ → ℂ) (t : ℝ)
    (hcoeff : ∀ n, a n = b n + if N ∣ n then c * b (n / N) else 0)
    (hb : Summable (fun n => b n * Real.exp (-(n : ℝ) * t)))
    (hscaled : Summable (fun m => b m * Real.exp (-(m : ℝ) * ((N : ℝ) * t)))) :
    (∑' n : ℕ, a n * Real.exp (-(n : ℝ) * t)) =
      (∑' n : ℕ, b n * Real.exp (-(n : ℝ) * t)) +
        c * (∑' m : ℕ, b m * Real.exp (-(m : ℝ) * ((N : ℝ) * t))) := by
  have hscale (m : ℕ) :
      Real.exp (-((N * m : ℕ) : ℝ) * t) =
        Real.exp (-(m : ℝ) * ((N : ℝ) * t)) := by
    congr 1
    simp only [Nat.cast_mul]
    ring
  have hshift : Summable (fun m : ℕ =>
      b m * Real.exp (-((N * m : ℕ) : ℝ) * t)) := by
    convert hscaled using 1
    funext m
    rw [hscale]
  simpa only [hscale] using
    tsum_restore_one_prime hN c a b
      (fun n : ℕ => (Real.exp (-(n : ℝ) * t) : ℂ)) hcoeff hb hshift

end FiniteEulerRestoration

namespace FiniteSFactor

noncomputable def outsideExpSum (S : Finset (Ideal O))
    (w : Ideal O → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, outsideCoeff S w n * Real.exp (-(n : ℝ) * t)

theorem outsideExpSum_restore_insert_prime
    (S : Finset (Ideal O)) (hprime : ∀ Q ∈ S, Prime Q)
    (P : Ideal O) (hP : Prime P) (hPnot : P ∉ S)
    (w : Ideal O → ℂ)
    (hzero : ∀ I, ¬Squarefree I → w I = 0)
    (hmul : ∀ I J, IsRelPrime I J → w (I * J) = w I * w J)
    (t : ℝ)
    (hbase : Summable (fun n : ℕ =>
      outsideCoeff (insert P S) w n * Real.exp (-(n : ℝ) * t)))
    (hscaled : Summable (fun n : ℕ =>
      outsideCoeff (insert P S) w n *
        Real.exp (-(n : ℝ) * ((Ideal.absNorm P : ℝ) * t)))) :
    outsideExpSum S w t = outsideExpSum (insert P S) w t +
      w P * outsideExpSum (insert P S) w ((Ideal.absNorm P : ℝ) * t) := by
  let N : ℕ := Ideal.absNorm P
  have hN : 0 < N :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.1)
  have hcoeff (n : ℕ) :
      outsideCoeff S w n = outsideCoeff (insert P S) w n +
        (if N ∣ n then w P * outsideCoeff (insert P S) w (n / N) else 0) :=
    restore_insert_prime S hprime P hP hPnot w hzero hmul n
  unfold outsideExpSum
  exact FiniteEulerRestoration.tsum_restore_one_prime_exp hN
    (w P) (outsideCoeff S w) (outsideCoeff (insert P S) w)
    t hcoeff hbase hscaled

end FiniteSFactor
open Filter Asymptotics MeasureTheory
open scoped Topology

namespace CompactMellinBridge

theorem mellin_weighted_sum
    (a : ℕ → ℂ) (W F : ℝ → ℂ) (s : ℂ)
    (ha0 : a 0 = 0)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * W ((n : ℝ) * t)) (F t))
    (hint : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t)))
        (Set.Ioi 0))
    (hsumint : Summable (fun n : ℕ =>
      ∫ t : ℝ in Set.Ioi 0,
        ‖(t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t))‖))
    (hlsum : LSeriesSummable a s) :
    mellin (fun D : ℝ => F D⁻¹) (-s) =
      mellin W s * LSeries a s := by
  have hterm (n : ℕ) :
      (∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t))) =
        mellin W s * LSeries.term a s n := by
    by_cases hn : n = 0
    · subst n
      simp [ha0, LSeries.term_zero]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hscale := mellin_comp_mul_left W s hnpos
      have hmul : mellin (fun t : ℝ => a n * W ((n : ℝ) * t)) s =
          a n * mellin (fun t : ℝ => W ((n : ℝ) * t)) s := by
        simpa only [smul_eq_mul] using
          (mellin_const_smul (fun t : ℝ => W ((n : ℝ) * t)) s (a n))
      change mellin (fun t : ℝ => a n * W ((n : ℝ) * t)) s = _
      rw [hmul, hscale, LSeries.term_of_ne_zero hn]
      simp only [smul_eq_mul, Complex.ofReal_natCast, Complex.cpow_neg]
      ring
  have hsum :
      (∑' n : ℕ, ∫ t : ℝ in Set.Ioi 0,
        (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t))) =
        ∫ t : ℝ in Set.Ioi 0,
          ∑' n : ℕ, (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t)) :=
    integral_tsum_of_summable_integral_norm hint hsumint
  have hseries :
      (∑' n : ℕ, mellin W s * LSeries.term a s n) =
        mellin W s * LSeries a s := by
    simpa only [LSeries] using hlsum.hasSum.mul_left (mellin W s) |>.tsum_eq
  calc
    mellin (fun D : ℝ => F D⁻¹) (-s) = mellin F s := by
      simpa using mellin_comp_inv F (-s)
    _ = ∫ t : ℝ in Set.Ioi 0,
          ∑' n : ℕ, (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t)) := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change (t : ℂ) ^ (s - 1) * F t =
        ∑' n : ℕ, (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t))
      rw [← (hF t ht).tsum_eq]
      rw [← tsum_mul_left]
    _ = ∑' n : ℕ, ∫ t : ℝ in Set.Ioi 0,
          (t : ℂ) ^ (s - 1) * (a n * W ((n : ℝ) * t)) := hsum.symm
    _ = ∑' n : ℕ, mellin W s * LSeries.term a s n := by simp_rw [hterm]
    _ = mellin W s * LSeries a s := hseries

theorem normFiber_compact_euler_identity
    {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (weight : Ideal ShortDraftHeckeBridge.O → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 →
      ShortDraftHeckeBridge.normFiberCoeff weight n =
        ShortDraftHeckeBridge.pairInverseCoeff χ ψ n)
    (hcoeff0 : ShortDraftHeckeBridge.normFiberCoeff weight 0 = 0)
    (W F : ℝ → ℂ)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ =>
        ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)) (F t))
    (s : ℂ) (hs : 1 < s.re)
    (hint : ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)))
        (Set.Ioi 0))
    (hsumint : Summable (fun n : ℕ =>
      ∫ t : ℝ in Set.Ioi 0,
        ‖(t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t))‖)) :
    (χ.LFunction s * ψ.LFunction s) *
      mellin (fun D : ℝ => F D⁻¹) (-s) = mellin W s := by
  have hM := mellin_weighted_sum
    (ShortDraftHeckeBridge.normFiberCoeff weight) W F s hcoeff0 hF
    hint hsumint
    ((LSeriesSummable_congr s (fun {n} hn => hcoeff n hn)).mpr
      (ShortDraftHeckeBridge.pairInverseCoeff_LSeriesSummable χ ψ s hs))
  rw [hM,
    ShortDraftHeckeBridge.normFiber_LSeries_eq_pair_inverse χ ψ weight hcoeff s]
  have hEuler := ShortDraftHeckeBridge.pair_inverse_euler_identity χ ψ s hs
  calc
    (χ.LFunction s * ψ.LFunction s) *
        (mellin W s * LSeries (ShortDraftHeckeBridge.pairInverseCoeff χ ψ) s) =
        (χ.LFunction s * ψ.LFunction s *
          LSeries (ShortDraftHeckeBridge.pairInverseCoeff χ ψ) s) * mellin W s := by ring
    _ = mellin W s := by rw [hEuler]; ring

theorem weighted_sum_zero_of_large_t
    (a : ℕ → ℂ) (ha0 : a 0 = 0) (W F : ℝ → ℂ)
    (hW : ∀ y : ℝ, 2 ≤ y → W y = 0)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * W ((n : ℝ) * t)) (F t))
    (t : ℝ) (ht : 2 ≤ t) : F t = 0 := by
  have hterm (n : ℕ) : a n * W ((n : ℝ) * t) = 0 := by
    by_cases hn : n = 0
    · simp [hn, ha0]
    · have hn1 : (1 : ℝ) ≤ n := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hnt : 2 ≤ (n : ℝ) * t := by
        calc
          2 ≤ t := ht
          _ = (1 : ℝ) * t := by ring
          _ ≤ (n : ℝ) * t :=
            mul_le_mul_of_nonneg_right hn1 (by linarith)
      simp [hW _ hnt]
  have hzero : HasSum (fun n : ℕ => a n * W ((n : ℝ) * t)) 0 := by
    simpa only [hterm] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  exact (hF t (lt_of_lt_of_le (by norm_num) ht)).unique hzero

theorem weighted_sum_zero_near_small_D
    (a : ℕ → ℂ) (ha0 : a 0 = 0) (W F : ℝ → ℂ)
    (hW : ∀ y : ℝ, 2 ≤ y → W y = 0)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => a n * W ((n : ℝ) * t)) (F t)) :
    (fun D : ℝ => F D⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with D hD
  have hDpos : 0 < D := hD.1
  have hDsmall : D < 1 / 2 := hD.2
  have hDinvpos : 0 < D⁻¹ := inv_pos.mpr hDpos
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hDsmall) hDinvpos.le
  have hinv : 2 ≤ D⁻¹ := by
    rw [mul_inv_cancel₀ (ne_of_gt hDpos)] at hmul
    nlinarith
  exact weighted_sum_zero_of_large_t a ha0 W F hW hF D⁻¹ hinv

theorem compact_weight_mellin_analytic
    (W : ℝ → ℂ) (hW : ContDiff ℝ (↑(⊤ : ℕ∞)) W)
    (hsupp : ∀ y : ℝ, y ≤ 1 ∨ 2 ≤ y → W y = 0)
    (σ : ℝ) :
    AnalyticOnNhd ℂ (mellin W) {s : ℂ | σ < s.re} := by
  let A : ℝ → ℂ := fun D => W D⁻¹
  have hcont : ContinuousOn A (Set.Ioi (0 : ℝ)) := by
    have hcontW : ContinuousOn W Set.univ := hW.continuous.continuousOn
    apply hcontW.comp
      (continuousOn_inv₀.mono (by
        intro D hD
        exact ne_of_gt hD))
    intro D hD
    simp
  have hlocal : LocallyIntegrableOn A (Set.Ioi (0 : ℝ)) :=
    hcont.locallyIntegrableOn measurableSet_Ioi
  have hzero : A =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with D hD
    have hDpos : 0 < D := hD.1
    have hDsmall : D < 1 / 2 := hD.2
    have hDinvpos : 0 < D⁻¹ := inv_pos.mpr hDpos
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hDsmall) hDinvpos.le
    have hinv : 2 ≤ D⁻¹ := by
      rw [mul_inv_cancel₀ (ne_of_gt hDpos)] at hmul
      nlinarith
    exact hsupp D⁻¹ (Or.inr hinv)
  have hzeroTop : A =ᶠ[atTop] (fun _ => 0) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
    have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
    have hDinvpos : 0 < D⁻¹ := inv_pos.mpr hDpos
    have hmul := mul_le_mul_of_nonneg_right hD hDinvpos.le
    have hinv : D⁻¹ ≤ 1 := by
      rw [mul_inv_cancel₀ (ne_of_gt hDpos)] at hmul
      nlinarith
    exact hsupp D⁻¹ (Or.inl hinv)
  have htop : A =O[atTop] (fun D : ℝ => D ^ σ) :=
    hzeroTop.isBigO.trans (isBigO_zero _ _)
  have hM := ShortDraftMellin.inverse_mellin_analytic A σ hlocal htop hzero
  simpa only [A, mellin_comp_inv, neg_neg] using hM

theorem pair_zero_free_of_compact_weight_bound
    {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (weight : Ideal ShortDraftHeckeBridge.O → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 →
      ShortDraftHeckeBridge.normFiberCoeff weight n =
        ShortDraftHeckeBridge.pairInverseCoeff χ ψ n)
    (hcoeff0 : ShortDraftHeckeBridge.normFiberCoeff weight 0 = 0)
    (W F : ℝ → ℂ)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ =>
        ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)) (F t))
    (hint : ∀ (s : ℂ), 1 < s.re → ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)))
        (Set.Ioi 0))
    (hsumint : ∀ (s : ℂ), 1 < s.re → Summable (fun n : ℕ =>
      ∫ t : ℝ in Set.Ioi 0,
        ‖(t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t))‖))
    (σ : ℝ) (hσ : σ < 1)
    (hlocal : LocallyIntegrableOn (fun D : ℝ => F D⁻¹) (Set.Ioi 0))
    (hzero : (fun D : ℝ => F D⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0))
    (htop : (fun D : ℝ => F D⁻¹) =O[atTop] (fun D : ℝ => D ^ σ))
    (hWanalytic : AnalyticOnNhd ℂ (mellin W) {s : ℂ | σ < s.re})
    (ρ : ℂ) (hρ : σ < ρ.re) (hWρ : mellin W ρ ≠ 0) :
    χ.LFunction ρ ≠ 0 ∧ ψ.LFunction ρ ≠ 0 := by
  let a : ℕ → ℂ := ShortDraftHeckeBridge.normFiberCoeff weight
  have ha0 : a 0 = 0 := hcoeff0
  have hMseries (s : ℂ) (hs : 1 < s.re) :
      mellin (fun D : ℝ => F D⁻¹) (-s) =
        mellin W s * LSeries a s := by
    apply mellin_weighted_sum a W F s ha0 (fun t ht => hF t ht)
      (hint s hs) (hsumint s hs)
    exact (LSeriesSummable_congr s (fun {n} hn => hcoeff n hn)).mpr
      (ShortDraftHeckeBridge.pairInverseCoeff_LSeriesSummable χ ψ s hs)
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hLχ : AnalyticOnNhd ℂ χ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (χ.differentiable_LFunction hχ).differentiableOn
  have hLψ : AnalyticOnNhd ℂ ψ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (ψ.differentiable_LFunction hψ).differentiableOn
  have hL : AnalyticOnNhd ℂ (fun s => χ.LFunction s * ψ.LFunction s) U :=
    hLχ.mul hLψ
  have hM : AnalyticOnNhd ℂ
      (fun s : ℂ => mellin (fun D : ℝ => F D⁻¹) (-s)) U :=
    ShortDraftMellin.inverse_mellin_analytic _ σ hlocal htop hzero
  have heq (s : ℂ) (hs : 1 < s.re) :
      (χ.LFunction s * ψ.LFunction s) *
        mellin (fun D : ℝ => F D⁻¹) (-s) = mellin W s := by
    rw [hMseries s hs,
      ShortDraftHeckeBridge.normFiber_LSeries_eq_pair_inverse χ ψ weight hcoeff s]
    have hEuler := ShortDraftHeckeBridge.pair_inverse_euler_identity χ ψ s hs
    calc
      (χ.LFunction s * ψ.LFunction s) *
          (mellin W s * LSeries (ShortDraftHeckeBridge.pairInverseCoeff χ ψ) s) =
          (χ.LFunction s * ψ.LFunction s *
            LSeries (ShortDraftHeckeBridge.pairInverseCoeff χ ψ) s) * mellin W s := by ring
      _ = mellin W s := by rw [hEuler]; ring
  have hprod : χ.LFunction ρ * ψ.LFunction ρ ≠ 0 :=
    ShortDraft.zero_free_of_analytic_identity σ hσ
      (fun s => χ.LFunction s * ψ.LFunction s)
      (fun s => mellin (fun D : ℝ => F D⁻¹) (-s)) (mellin W)
      hL hM hWanalytic heq ρ hρ hWρ
  exact mul_ne_zero_iff.mp hprod

theorem pair_zero_free_of_weighted_identity_principal_left
    {q r : ℕ} [NeZero q] [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ ≠ 1)
    (σ : ℝ) (hσ : σ < 1) (M W : ℂ → ℂ)
    (hM : AnalyticOnNhd ℂ M {s : ℂ | σ < s.re})
    (hW : AnalyticOnNhd ℂ W {s : ℂ | σ < s.re})
    (heq : ∀ s : ℂ, 1 < s.re →
      ((1 : DirichletCharacter ℂ q).LFunction s * ψ.LFunction s) * M s = W s)
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1) (hWρ : W ρ ≠ 0) :
    (1 : DirichletCharacter ℂ q).LFunction ρ ≠ 0 ∧
      ψ.LFunction ρ ≠ 0 := by
  let U : Set ℂ := {s : ℂ | σ < s.re}
  have hopen : IsOpen U := Complex.isOpen_re_gt σ
  have hLregular₁ : AnalyticOnNhd ℂ
      (DirichletCharacter.LFunctionTrivChar₁ q) U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn
  have hLψ : AnalyticOnNhd ℂ ψ.LFunction U :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).2
      (ψ.differentiable_LFunction hψ).differentiableOn
  have hLregular : AnalyticOnNhd ℂ
      (fun s => DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s) U :=
    hLregular₁.mul hLψ
  have hregular : ∀ s : ℂ, σ < s.re → s ≠ 1 →
      DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s =
        (s - 1) * ((1 : DirichletCharacter ℂ q).LFunction s * ψ.LFunction s) := by
    intro s _ hs
    simp [DirichletCharacter.LFunctionTrivChar₁,
      DirichletCharacter.LFunctionTrivChar, Function.update_of_ne hs]
    ring
  have heqregular : ∀ s : ℂ, 1 < s.re →
      (DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s) * M s =
        (s - 1) * W s := by
    intro s hs
    rw [hregular s (lt_trans hσ hs) (by
      intro h; subst s; norm_num at hs)]
    calc
      (s - 1) * ((1 : DirichletCharacter ℂ q).LFunction s * ψ.LFunction s) * M s =
          (s - 1) * (((1 : DirichletCharacter ℂ q).LFunction s * ψ.LFunction s) * M s) := by ring
      _ = (s - 1) * W s := by rw [heq s hs]
  have hprod :
      (1 : DirichletCharacter ℂ q).LFunction ρ * ψ.LFunction ρ ≠ 0 :=
    ShortDraft.zero_free_of_regularized_analytic_identity σ hσ
      (fun s => (1 : DirichletCharacter ℂ q).LFunction s * ψ.LFunction s)
      (fun s => DirichletCharacter.LFunctionTrivChar₁ q s * ψ.LFunction s)
      M W hLregular hM hW hregular heqregular ρ hρ hρone hWρ
  exact mul_ne_zero_iff.mp hprod

theorem pair_zero_free_of_compact_weight_bound_principal_left
    {q r : ℕ} [NeZero q] [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ ≠ 1)
    (weight : Ideal ShortDraftHeckeBridge.O → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 →
      ShortDraftHeckeBridge.normFiberCoeff weight n =
        ShortDraftHeckeBridge.pairInverseCoeff
          (1 : DirichletCharacter ℂ q) ψ n)
    (hcoeff0 : ShortDraftHeckeBridge.normFiberCoeff weight 0 = 0)
    (W F : ℝ → ℂ)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ =>
        ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)) (F t))
    (hint : ∀ (s : ℂ), 1 < s.re → ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)))
        (Set.Ioi 0))
    (hsumint : ∀ (s : ℂ), 1 < s.re → Summable (fun n : ℕ =>
      ∫ t : ℝ in Set.Ioi 0,
        ‖(t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t))‖))
    (σ : ℝ) (hσ : σ < 1)
    (hlocal : LocallyIntegrableOn (fun D : ℝ => F D⁻¹) (Set.Ioi 0))
    (hzero : (fun D : ℝ => F D⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0))
    (htop : (fun D : ℝ => F D⁻¹) =O[atTop] (fun D : ℝ => D ^ σ))
    (hWanalytic : AnalyticOnNhd ℂ (mellin W) {s : ℂ | σ < s.re})
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1)
    (hWρ : mellin W ρ ≠ 0) :
    (1 : DirichletCharacter ℂ q).LFunction ρ ≠ 0 ∧
      ψ.LFunction ρ ≠ 0 := by
  have hM : AnalyticOnNhd ℂ
      (fun s : ℂ => mellin (fun D : ℝ => F D⁻¹) (-s))
      {s : ℂ | σ < s.re} :=
    ShortDraftMellin.inverse_mellin_analytic _ σ hlocal htop hzero
  have heq (s : ℂ) (hs : 1 < s.re) :
      ((1 : DirichletCharacter ℂ q).LFunction s * ψ.LFunction s) *
        mellin (fun D : ℝ => F D⁻¹) (-s) = mellin W s :=
    normFiber_compact_euler_identity 1 ψ weight hcoeff hcoeff0 W F
      hF s hs (hint s hs) (hsumint s hs)
  exact pair_zero_free_of_weighted_identity_principal_left ψ hψ σ hσ
    (fun s => mellin (fun D : ℝ => F D⁻¹) (-s)) (mellin W)
    hM hWanalytic heq ρ hρ hρone hWρ

theorem pair_zero_free_of_compact_weight_bound_principal_right
    {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (weight : Ideal ShortDraftHeckeBridge.O → ℂ)
    (hcoeff : ∀ n : ℕ, n ≠ 0 →
      ShortDraftHeckeBridge.normFiberCoeff weight n =
        ShortDraftHeckeBridge.pairInverseCoeff χ
          (1 : DirichletCharacter ℂ r) n)
    (hcoeff0 : ShortDraftHeckeBridge.normFiberCoeff weight 0 = 0)
    (W F : ℝ → ℂ)
    (hF : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ =>
        ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)) (F t))
    (hint : ∀ (s : ℂ), 1 < s.re → ∀ n : ℕ,
      IntegrableOn
        (fun t : ℝ => (t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t)))
        (Set.Ioi 0))
    (hsumint : ∀ (s : ℂ), 1 < s.re → Summable (fun n : ℕ =>
      ∫ t : ℝ in Set.Ioi 0,
        ‖(t : ℂ) ^ (s - 1) *
          (ShortDraftHeckeBridge.normFiberCoeff weight n * W ((n : ℝ) * t))‖))
    (σ : ℝ) (hσ : σ < 1)
    (hlocal : LocallyIntegrableOn (fun D : ℝ => F D⁻¹) (Set.Ioi 0))
    (hzero : (fun D : ℝ => F D⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0))
    (htop : (fun D : ℝ => F D⁻¹) =O[atTop] (fun D : ℝ => D ^ σ))
    (hWanalytic : AnalyticOnNhd ℂ (mellin W) {s : ℂ | σ < s.re})
    (ρ : ℂ) (hρ : σ < ρ.re) (hρone : ρ ≠ 1)
    (hWρ : mellin W ρ ≠ 0) :
    χ.LFunction ρ ≠ 0 ∧
      (1 : DirichletCharacter ℂ r).LFunction ρ ≠ 0 := by
  have hcoeff' : ∀ n : ℕ, n ≠ 0 →
      ShortDraftHeckeBridge.normFiberCoeff weight n =
        ShortDraftHeckeBridge.pairInverseCoeff
          (1 : DirichletCharacter ℂ r) χ n := by
    intro n hn
    rw [hcoeff n hn, ShortDraftHeckeBridge.pairInverseCoeff_comm]
  have h := pair_zero_free_of_compact_weight_bound_principal_left
    χ hχ weight hcoeff' hcoeff0 W F hF hint hsumint
    σ hσ hlocal hzero htop hWanalytic ρ hρ hρone hWρ
  exact ⟨h.2, h.1⟩

structure BaseChangeCompactTest
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) where
  W : ℝ → ℂ
  F : ℝ → ℂ
  sigma : ℝ
  sigma_pos : 0 < sigma
  sigma_lt : sigma < ρ.re
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) W
  support : ∀ y : ℝ, y ≤ 1 ∨ 2 ≤ y → W y = 0
  sum_eq : ∀ t : ℝ, 0 < t →
    HasSum (fun n : ℕ =>
      ShortDraftHeckeBridge.normFiberCoeff
        (ShortDraftHeckeBridge.baseChangeWeight χ) n * W ((n : ℝ) * t)) (F t)
  term_integrable : ∀ (s : ℂ), 1 < s.re → ∀ n : ℕ,
    IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) *
        (ShortDraftHeckeBridge.normFiberCoeff
          (ShortDraftHeckeBridge.baseChangeWeight χ) n * W ((n : ℝ) * t)))
      (Set.Ioi 0)
  fubini : ∀ (s : ℂ), 1 < s.re → Summable (fun n : ℕ =>
    ∫ t : ℝ in Set.Ioi 0,
      ‖(t : ℂ) ^ (s - 1) *
        (ShortDraftHeckeBridge.normFiberCoeff
          (ShortDraftHeckeBridge.baseChangeWeight χ) n * W ((n : ℝ) * t))‖)
  locally_integrable : LocallyIntegrableOn
    (fun D : ℝ => F D⁻¹) (Set.Ioi 0)
  power_bound : (fun D : ℝ => F D⁻¹) =O[atTop]
    (fun D : ℝ => D ^ sigma)
  mellin_nonzero : mellin W ρ ≠ 0

theorem dirichletTarget_of_compact_normFiber_tests
    (hTest : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (ρ : ℂ), (23 / 24 : ℝ) < ρ.re → ρ.re < 1 →
        BaseChangeCompactTest χ ρ) :
    ShortDraft.DirichletTarget := by
  intro q _ χ ρ h23 hprincipal
  by_cases hρ : ρ.re < 1
  · let T := hTest q χ ρ h23 hρ
    have hσone : T.sigma < 1 := lt_trans T.sigma_lt hρ
    have hρone : ρ ≠ 1 := by
      intro hh
      subst ρ
      norm_num at hρ
    have hc := ShortDraftHeckeBridge.normFiberCoeff_baseChange_eq_pairInverseCoeff χ
    have hz := ShortDraftHeckeBridge.normFiberCoeff_baseChangeWeight_zero χ
    have hzeroTest :
        (fun D : ℝ => T.F D⁻¹) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) :=
      weighted_sum_zero_near_small_D
        (ShortDraftHeckeBridge.normFiberCoeff
          (ShortDraftHeckeBridge.baseChangeWeight χ)) hz T.W T.F
        (fun y hy => T.support y (Or.inr hy)) T.sum_eq
    have hWanalytic : AnalyticOnNhd ℂ (mellin T.W)
        {s : ℂ | T.sigma < s.re} :=
      compact_weight_mellin_analytic T.W T.smooth T.support T.sigma
    by_cases hχ : χ = 1
    · have hψ : ShortDraftHeckeBridge.baseChangeChar χ ≠ 1 :=
        ShortDraftHeckeBridge.baseChangeChar_ne_one_of_one χ hχ
      have hc' : ∀ n : ℕ, n ≠ 0 →
          ShortDraftHeckeBridge.normFiberCoeff
            (ShortDraftHeckeBridge.baseChangeWeight χ) n =
            ShortDraftHeckeBridge.pairInverseCoeff
              (1 : DirichletCharacter ℂ q)
              (ShortDraftHeckeBridge.baseChangeChar χ) n := by
        intro n hn
        simpa only [hχ] using hc n hn
      have hpair := pair_zero_free_of_compact_weight_bound_principal_left
        (q := q) (ShortDraftHeckeBridge.baseChangeChar χ) hψ
        (ShortDraftHeckeBridge.baseChangeWeight χ) hc' hz
        T.W T.F T.sum_eq T.term_integrable T.fubini
        T.sigma hσone T.locally_integrable hzeroTest T.power_bound
        hWanalytic ρ T.sigma_lt hρone T.mellin_nonzero
      simpa only [hχ] using hpair.1
    · by_cases hψ : ShortDraftHeckeBridge.baseChangeChar χ = 1
      · have hc' : ∀ n : ℕ, n ≠ 0 →
            ShortDraftHeckeBridge.normFiberCoeff
              (ShortDraftHeckeBridge.baseChangeWeight χ) n =
              ShortDraftHeckeBridge.pairInverseCoeff χ
                (1 : DirichletCharacter ℂ (q * 3)) n := by
          intro n hn
          simpa only [hψ] using hc n hn
        exact (pair_zero_free_of_compact_weight_bound_principal_right
          χ hχ (ShortDraftHeckeBridge.baseChangeWeight χ) hc' hz
          T.W T.F T.sum_eq T.term_integrable T.fubini
          T.sigma hσone T.locally_integrable hzeroTest T.power_bound
          hWanalytic ρ T.sigma_lt hρone T.mellin_nonzero).1
      · exact (pair_zero_free_of_compact_weight_bound
          χ (ShortDraftHeckeBridge.baseChangeChar χ) hχ hψ
          (ShortDraftHeckeBridge.baseChangeWeight χ) (fun n hn => hc n hn) hz
          T.W T.F T.sum_eq T.term_integrable T.fubini
          T.sigma hσone T.locally_integrable hzeroTest T.power_bound
          hWanalytic ρ T.sigma_lt T.mellin_nonzero).1
  · exact ShortDraft.dirichlet_target_of_one_le_re q χ ρ
      (le_of_not_gt hρ) hprincipal

end CompactMellinBridge

end

end OAI

namespace OAI

noncomputable section

open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics

open Filter
open MulChar AddChar
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology

open Filter Asymptotics Ideal NumberField
namespace FiniteSFactor

private theorem fiber_card_natCard (n : ℕ) :
    (fiber n).card = Nat.card {I : Ideal O // Ideal.absNorm I = n} := by
  change (Ideal.finite_setOfPred_absNorm_eq (S := O) n).toFinset.card =
    Set.ncard {I : Ideal O | Ideal.absNorm I = n}
  exact (Set.ncard_eq_toFinset_card _ _).symm

private theorem fiber_card_le_count (n : ℕ) :
    (fiber n).card ≤ Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} := by
  let f : {I : Ideal O // Ideal.absNorm I = n} →
      {I : Ideal O // Ideal.absNorm I ≤ n} :=
    fun I => ⟨I.1, I.2.le⟩
  have hinj : Function.Injective f := by
    intro I J h
    have hval : I.1 = J.1 :=
      congrArg (fun x : {I : Ideal O // Ideal.absNorm I ≤ n} => x.1) h
    exact Subtype.ext hval
  have hfin : Finite {I : Ideal O // Ideal.absNorm I ≤ n} :=
    Ideal.finite_setOfPred_absNorm_le n
  simpa only [fiber_card_natCard] using Nat.card_le_card_of_injective f hinj

private theorem count_isBigO :
    (fun n : ℕ =>
      (Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have hlim :=
    (NumberField.Ideal.tendsto_norm_le_div_atTop (CyclotomicField 3 ℚ)).comp
      tendsto_natCast_atTop_atTop
  have hlim' : Filter.Tendsto
      (fun n : ℕ =>
        (Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ) / (n : ℝ))
      atTop (nhds ((2 ^ NumberField.InfinitePlace.nrRealPlaces (CyclotomicField 3 ℚ) *
        (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (CyclotomicField 3 ℚ) *
        NumberField.Units.regulator (CyclotomicField 3 ℚ) *
        (NumberField.classNumber (CyclotomicField 3 ℚ) : ℝ)) /
        ((NumberField.Units.torsionOrder (CyclotomicField 3 ℚ) : ℝ) *
          Real.sqrt |(NumberField.discr (CyclotomicField 3 ℚ) : ℝ)|))) := by
    simpa [Function.comp_def] using hlim
  have hzero : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) = 0 →
        (Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ) = 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn hz
    have hn0 : n = 0 := by exact_mod_cast hz
    exact (Nat.ne_of_gt hn hn0).elim
  exact Asymptotics.isBigO_of_div_tendsto_nhds hzero _ hlim'

private theorem fiber_card_eventually_le_linear :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ((fiber n).card : ℝ) ≤ C * n := by
  obtain ⟨C, hC⟩ := count_isBigO.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  calc
    ((fiber n).card : ℝ) ≤
        (Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ) := by
          exact_mod_cast fiber_card_le_count n
    _ = ‖(Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ)‖ := by simp
    _ ≤ C * ‖(n : ℝ)‖ := hn
    _ = C * n := by simp

private theorem outsideCoeff_norm_le_card (S : Finset (Ideal O))
    (w : Ideal O → ℂ) (hw : ∀ I, ‖w I‖ ≤ 1) (n : ℕ) :
    ‖outsideCoeff S w n‖ ≤ ((fiber n).card : ℝ) := by
  classical
  have hweight (I : Ideal O) : ‖outsideWeight S w I‖ ≤ 1 := by
    by_cases hgood : ∀ P ∈ S, ¬P ∣ I
    · change ‖if ∀ P ∈ S, ¬P ∣ I then w I else 0‖ ≤ 1
      rw [ite_eq_left hgood]
      exact hw I
    · change ‖if ∀ P ∈ S, ¬P ∣ I then w I else 0‖ ≤ 1
      rw [ite_eq_right hgood]
      simp
  unfold outsideCoeff
  calc
    ‖∑ I ∈ fiber n, outsideWeight S w I‖ ≤
        ∑ I ∈ fiber n, ‖outsideWeight S w I‖ := norm_sum_le _ _
    _ ≤ ∑ _I ∈ fiber n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro I hI
      exact hweight I
    _ = ((fiber n).card : ℝ) := by simp

private theorem baseChangeWeight_norm_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (I : Ideal O) :
    ‖ShortDraftHeckeBridge.baseChangeWeight χ I‖ ≤ 1 := by
  have hμ : ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖ ≤ 1 := by
    by_cases hsq : Squarefree I
    · simp [hsq.moebius_eq]
    · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
  have hχ : ‖χ (Ideal.absNorm I)‖ ≤ 1 := χ.norm_le_one _
  rw [ShortDraftHeckeBridge.baseChangeWeight, norm_mul]
  calc
    ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖ * ‖χ (Ideal.absNorm I)‖ ≤
        1 * ‖χ (Ideal.absNorm I)‖ :=
      mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    _ ≤ 1 := by simpa using hχ

private theorem outsideCoeff_baseChange_isBigO_linear {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset (Ideal O)) :
    (fun n : ℕ => outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ) n)
      =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C, hC⟩ := fiber_card_eventually_le_linear
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC] with n hn
  calc
    ‖outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ) n‖ ≤
        ((fiber n).card : ℝ) := outsideCoeff_norm_le_card S
          (ShortDraftHeckeBridge.baseChangeWeight χ)
          (baseChangeWeight_norm_le_one χ) n
    _ ≤ C * (n : ℝ) := hn
    _ = C * ‖(n : ℝ)‖ := by simp

theorem outsideCoeff_LSeriesSummable_baseChange {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset (Ideal O))
    (s : ℂ) (hs : 2 < s.re) :
    LSeriesSummable (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ)) s := by
  have hO :
      (fun n : ℕ => outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ) n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1)) := by
    simpa only [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one] using
      outsideCoeff_baseChange_isBigO_linear χ S
  exact LSeriesSummable_of_isBigO_rpow hs hO

theorem outsideCoeff_exp_summable_baseChange {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset (Ideal O))
    (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ => outsideCoeff S
      (ShortDraftHeckeBridge.baseChangeWeight χ) n * Real.exp (-(n : ℝ) * t)) := by
  obtain ⟨C, hC⟩ := fiber_card_eventually_le_linear
  have hexp : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) * t)) := by
    convert Real.summable_pow_mul_exp_neg_nat_mul 1 ht using 1
    ext n
    simp only [pow_one]
    congr 1
    ring_nf
  apply (hexp.mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [hC] with n hn
  have hcoeff := outsideCoeff_norm_le_card S
    (ShortDraftHeckeBridge.baseChangeWeight χ)
    (baseChangeWeight_norm_le_one χ) n
  have hlin : ‖outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ) n‖ ≤
      C * (n : ℝ) := hcoeff.trans hn
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(n : ℝ) * t)).le)

theorem outsideExpSum_restore_baseChange {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal O)) (hS : ∀ Q ∈ S, Prime Q)
    (P : Ideal O) (hP : Prime P) (hPnot : P ∉ S)
    (t : ℝ) (ht : 0 < t) :
    outsideExpSum S (ShortDraftHeckeBridge.baseChangeWeight χ) t =
      outsideExpSum (insert P S) (ShortDraftHeckeBridge.baseChangeWeight χ) t +
        ShortDraftHeckeBridge.baseChangeWeight χ P *
          outsideExpSum (insert P S) (ShortDraftHeckeBridge.baseChangeWeight χ)
            ((Ideal.absNorm P : ℝ) * t) := by
  have hN : (0 : ℝ) < (Ideal.absNorm P : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.1)
  exact outsideExpSum_restore_insert_prime S hS P hP hPnot
    (ShortDraftHeckeBridge.baseChangeWeight χ)
    (ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefree χ)
    (ShortDraftHeckeBridge.baseChangeWeight_mul_of_isRelPrime χ)
    t
    (outsideCoeff_exp_summable_baseChange χ (insert P S) t ht)
    (outsideCoeff_exp_summable_baseChange χ (insert P S)
      ((Ideal.absNorm P : ℝ) * t) (mul_pos hN ht))

theorem outsideExpSum_empty_eq_normFiberExpSum {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    outsideExpSum ∅ (ShortDraftHeckeBridge.baseChangeWeight χ) t =
      ShortDraftHeckeBridge.normFiberExpSum
        (ShortDraftHeckeBridge.baseChangeWeight χ) t := by
  unfold outsideExpSum ShortDraftHeckeBridge.normFiberExpSum
  congr 1

theorem normFiberExpSum_restore_two_primes {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (P Q : Ideal O) (hP : Prime P) (hQ : Prime Q) (hPQ : P ≠ Q)
    (t : ℝ) (ht : 0 < t) :
    ShortDraftHeckeBridge.normFiberExpSum
      (ShortDraftHeckeBridge.baseChangeWeight χ) t =
        outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ) t +
        ShortDraftHeckeBridge.baseChangeWeight χ Q *
          outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ)
            ((Ideal.absNorm Q : ℝ) * t) +
        ShortDraftHeckeBridge.baseChangeWeight χ P *
          outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ)
            ((Ideal.absNorm P : ℝ) * t) +
        ShortDraftHeckeBridge.baseChangeWeight χ P *
          ShortDraftHeckeBridge.baseChangeWeight χ Q *
          outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ)
            ((Ideal.absNorm Q : ℝ) * ((Ideal.absNorm P : ℝ) * t)) := by
  have hPnot : P ∉ (∅ : Finset (Ideal O)) := by simp
  have hQnot : Q ∉ ({P} : Finset (Ideal O)) := by simpa using hPQ.symm
  have hSP : ∀ R ∈ ({P} : Finset (Ideal O)), Prime R := by
    intro R hR
    simp only [Finset.mem_singleton] at hR
    subst R
    exact hP
  have hNP : (0 : ℝ) < (Ideal.absNorm P : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.1)
  have h0 := outsideExpSum_restore_baseChange χ ∅ (by simp) P hP hPnot t ht
  have h1 := outsideExpSum_restore_baseChange χ {P} hSP Q hQ hQnot t ht
  have h2 := outsideExpSum_restore_baseChange χ {P} hSP Q hQ hQnot
    ((Ideal.absNorm P : ℝ) * t) (mul_pos hNP ht)
  rw [outsideExpSum_empty_eq_normFiberExpSum] at h0
  simp only [Finset.insert_empty] at h0
  rw [h1, h2] at h0
  calc
    ShortDraftHeckeBridge.normFiberExpSum
        (ShortDraftHeckeBridge.baseChangeWeight χ) t =
      outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ) t +
      ShortDraftHeckeBridge.baseChangeWeight χ Q *
        outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ)
          ((Ideal.absNorm Q : ℝ) * t) +
      ShortDraftHeckeBridge.baseChangeWeight χ P *
        (outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ)
          ((Ideal.absNorm P : ℝ) * t) +
        ShortDraftHeckeBridge.baseChangeWeight χ Q *
          outsideExpSum (insert Q {P}) (ShortDraftHeckeBridge.baseChangeWeight χ)
            ((Ideal.absNorm Q : ℝ) * ((Ideal.absNorm P : ℝ) * t))) := h0
    _ = _ := by ring

private noncomputable def dirichletKernel (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ (-s)

private theorem term_eq_mul_kernel (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term a s n = a n * dirichletKernel s n := by
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term, dirichletKernel]
  · simp [LSeries.term, dirichletKernel, hn, div_eq_mul_inv, Complex.cpow_neg]

private theorem kernel_shift {N : ℕ} (hN : 0 < N) (s : ℂ) (m : ℕ) :
    dirichletKernel s (N * m) =
      (N : ℂ) ^ (-s) * dirichletKernel s m := by
  by_cases hm : m = 0
  · subst m
    simp [dirichletKernel]
  · have hNm : N * m ≠ 0 := mul_ne_zero hN.ne' hm
    simp only [dirichletKernel, ite_eq_right hNm, ite_eq_right hm]
    simpa only [Nat.cast_mul] using Complex.natCast_mul_natCast_cpow N m (-s)

private theorem tsum_mul_kernel_eq_LSeries (a : ℕ → ℂ) (s : ℂ) :
    (∑' n : ℕ, a n * dirichletKernel s n) = LSeries a s := by
  unfold LSeries
  apply tsum_congr
  intro n
  exact (term_eq_mul_kernel a s n).symm

theorem outsideLSeries_restore_baseChange {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal O)) (hS : ∀ Q ∈ S, Prime Q)
    (P : Ideal O) (hP : Prime P) (hPnot : P ∉ S)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ)) s =
      (1 + ShortDraftHeckeBridge.baseChangeWeight χ P *
        (Ideal.absNorm P : ℂ) ^ (-s)) *
        LSeries (outsideCoeff (insert P S)
          (ShortDraftHeckeBridge.baseChangeWeight χ)) s := by
  let N : ℕ := Ideal.absNorm P
  let a : ℕ → ℂ := outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ)
  let b : ℕ → ℂ := outsideCoeff (insert P S) (ShortDraftHeckeBridge.baseChangeWeight χ)
  let c : ℂ := ShortDraftHeckeBridge.baseChangeWeight χ P
  have hN : 0 < N :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.1)
  have hcoeff (n : ℕ) :
      a n = b n + if N ∣ n then c * b (n / N) else 0 :=
    restore_insert_prime S hS P hP hPnot
      (ShortDraftHeckeBridge.baseChangeWeight χ)
      (ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefree χ)
      (ShortDraftHeckeBridge.baseChangeWeight_mul_of_isRelPrime χ) n
  have hbsum : LSeriesSummable b s :=
    outsideCoeff_LSeriesSummable_baseChange χ (insert P S) s hs
  change Summable (LSeries.term b s) at hbsum
  have hb : Summable (fun n : ℕ => b n * dirichletKernel s n) := by
    simpa only [← term_eq_mul_kernel b s] using hbsum
  have hshiftPoint (m : ℕ) :
      b m * dirichletKernel s (N * m) =
        (N : ℂ) ^ (-s) * LSeries.term b s m := by
    rw [kernel_shift hN s m, term_eq_mul_kernel]
    ring
  have hshift : Summable (fun m : ℕ => b m * dirichletKernel s (N * m)) := by
    simpa only [hshiftPoint] using hbsum.mul_left ((N : ℂ) ^ (-s))
  have hgeneric := FiniteEulerRestoration.tsum_restore_one_prime hN c a b
    (dirichletKernel s) hcoeff hb hshift
  rw [tsum_mul_kernel_eq_LSeries a s, tsum_mul_kernel_eq_LSeries b s] at hgeneric
  have hshiftSum :
      (∑' m : ℕ, b m * dirichletKernel s (N * m)) =
        (N : ℂ) ^ (-s) * LSeries b s := by
    calc
      (∑' m : ℕ, b m * dirichletKernel s (N * m)) =
          ∑' m : ℕ, (N : ℂ) ^ (-s) * LSeries.term b s m := by
            apply tsum_congr
            exact hshiftPoint
      _ = (N : ℂ) ^ (-s) * LSeries b s := by
            rw [tsum_mul_left]
            rfl
  rw [hshiftSum] at hgeneric
  change LSeries a s = (1 + c * (N : ℂ) ^ (-s)) * LSeries b s
  calc
    LSeries a s = LSeries b s + c * ((N : ℂ) ^ (-s) * LSeries b s) := hgeneric
    _ = (1 + c * (N : ℂ) ^ (-s)) * LSeries b s := by ring

theorem outsideLSeries_finiteEuler_baseChange {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal O))
    (hS : ∀ P ∈ S, Prime P)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries (outsideCoeff ∅ (ShortDraftHeckeBridge.baseChangeWeight χ)) s =
      (∏ P ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeight χ P *
        (Ideal.absNorm P : ℂ) ^ (-s))) *
      LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ)) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hPnot ih =>
      have hSP : ∀ Q ∈ S, Prime Q := by
        intro Q hQ
        exact hS Q (Finset.mem_insert_of_mem hQ)
      have hPP : Prime P := hS P (Finset.mem_insert_self P S)
      have hrest := outsideLSeries_restore_baseChange χ S hSP P hPP hPnot s hs
      calc
        LSeries (outsideCoeff ∅ (ShortDraftHeckeBridge.baseChangeWeight χ)) s =
            (∏ Q ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeight χ Q *
              (Ideal.absNorm Q : ℂ) ^ (-s))) *
            LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ)) s :=
          ih hSP
        _ = (∏ Q ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeight χ Q *
              (Ideal.absNorm Q : ℂ) ^ (-s))) *
            ((1 + ShortDraftHeckeBridge.baseChangeWeight χ P *
              (Ideal.absNorm P : ℂ) ^ (-s)) *
              LSeries (outsideCoeff (insert P S)
                (ShortDraftHeckeBridge.baseChangeWeight χ)) s) := by rw [hrest]
        _ = (∏ Q ∈ insert P S, (1 + ShortDraftHeckeBridge.baseChangeWeight χ Q *
              (Ideal.absNorm Q : ℂ) ^ (-s))) *
            LSeries (outsideCoeff (insert P S)
              (ShortDraftHeckeBridge.baseChangeWeight χ)) s := by
          rw [Finset.prod_insert hPnot]
          ring

theorem outsideCoeff_empty_eq_normFiberCoeff (w : Ideal O → ℂ) (n : ℕ) :
    outsideCoeff ∅ w n = ShortDraftHeckeBridge.normFiberCoeff w n := by
  simp [outsideCoeff, outsideWeight, fiber, ShortDraftHeckeBridge.normFiberCoeff]

theorem normFiberLSeries_finiteEuler_baseChange {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries (ShortDraftHeckeBridge.normFiberCoeff
      (ShortDraftHeckeBridge.baseChangeWeight χ)) s =
      (∏ P ∈ S, (1 - χ (Ideal.absNorm P) *
        (Ideal.absNorm P : ℂ) ^ (-s))) *
      LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeight χ)) s := by
  have h := outsideLSeries_finiteEuler_baseChange χ S hS s hs
  have hfun : outsideCoeff ∅ (ShortDraftHeckeBridge.baseChangeWeight χ) =
      ShortDraftHeckeBridge.normFiberCoeff
        (ShortDraftHeckeBridge.baseChangeWeight χ) := by
    funext n
    exact outsideCoeff_empty_eq_normFiberCoeff _ n
  rw [hfun] at h
  have hprod :
      (∏ P ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeight χ P *
        (Ideal.absNorm P : ℂ) ^ (-s))) =
      (∏ P ∈ S, (1 - χ (Ideal.absNorm P) *
        (Ideal.absNorm P : ℂ) ^ (-s))) := by
    apply Finset.prod_congr rfl
    intro P hPS
    rw [ShortDraftHeckeBridge.baseChangeWeight_prime χ P (hS P hPS)]
    ring
  rw [hprod] at h
  exact h

end FiniteSFactor

open Filter

namespace CompactScaleBridge

open ConcretePrimeRowBridge ShortDraftHeckeBridge

abbrev O := ConcretePrimeRowBridge.O

theorem idealsUpTo_card_le (N : ℕ) :
    (idealsUpTo N).card ≤ 64 * (N + 1) := by
  classical
  have himage : (columnsUpTo N).card = (idealsUpTo N).card := by
    unfold columnsUpTo
    exact Finset.card_image_of_injective _ idealGenerator_injective
  rw [← himage]
  apply ShortDraftLatticeCount.actual_eisenstein_count
  intro x hx
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hx
  have hnorm : Ideal.absNorm I ≤ N := (mem_idealsUpTo.mp hI).2
  have hqNat : ShortDraftLatticeCount.qNat (idealGenerator I) ≤ N := by
    rw [ActualEisensteinCubic.qNat_eq_absNorm_span, span_idealGenerator]
    exact hnorm
  have hnonneg := ShortDraftLatticeCount.qO_nonneg (idealGenerator I)
  have hcast : ((ShortDraftLatticeCount.q
      (ActualEisensteinCoordinates.coords (idealGenerator I))).toNat : ℤ) =
      ShortDraftLatticeCount.q
        (ActualEisensteinCoordinates.coords (idealGenerator I)) :=
    Int.toNat_of_nonneg hnonneg
  change (ShortDraftLatticeCount.q
    (ActualEisensteinCoordinates.coords (idealGenerator I))).toNat ≤ N at hqNat
  have hqInt :
      ((ShortDraftLatticeCount.q
        (ActualEisensteinCoordinates.coords (idealGenerator I))).toNat : ℤ) ≤ N := by
    exact_mod_cast hqNat
  simpa only [hcast] using hqInt

theorem outsideIdealsUpTo_card_le (S : Finset (Ideal O)) (N : ℕ) :
    (outsideIdealsUpTo S N).card ≤ 64 * (N + 1) := by
  classical
  calc
    (outsideIdealsUpTo S N).card ≤ (idealsUpTo N).card := by
      apply Finset.card_le_card
      intro I hI
      exact (Finset.mem_filter.mp hI).1
    _ ≤ _ := idealsUpTo_card_le N

theorem integer_fixed_test_identity
    (S : Finset (Ideal O)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (m : ℕ) (hm : 0 < m) :
    (∑ I ∈ outsideIdealsUpTo S (2 * m),
      baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ))) =
    ∑ n ∈ Finset.Icc 1 (2 * m),
      FiniteSFactor.outsideCoeff S (baseChangeWeight χ) n *
        (fun y : ℝ => W (2 * y)) ((n : ℝ) / (2 * m : ℕ)) := by
  convert outsideIdealSum_eq_outsideCoeff_sum S (2 * m)
    (baseChangeWeight χ) (fun n => W ((n : ℝ) / (m : ℝ))) using 1
  simp only
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  push_cast
  field_simp

theorem real_to_integer_compact_bound
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal O)) (W : ℝ → ℂ)
    (LipC D : ℝ) (m : ℕ)
    (hL : 0 ≤ LipC) (hLip : ∀ x y : ℝ, ‖W x - W y‖ ≤ LipC * |x - y|)
    (hD : 1 ≤ D) (hmLower : D ≤ (m : ℝ))
    (hmUpper : (m : ℝ) ≤ D + 1) :
    ‖(∑ I ∈ outsideIdealsUpTo S (2 * m),
        baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / D)) -
      (∑ I ∈ outsideIdealsUpTo S (2 * m),
        baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ)))‖ ≤
      640 * LipC := by
  classical
  let F := outsideIdealsUpTo S (2 * m)
  have hDpos : 0 < D := by linarith
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hDpos hmLower
  have hcardNat : F.card ≤ 64 * (2 * m + 1) :=
    outsideIdealsUpTo_card_le S (2 * m)
  have hcard : (F.card : ℝ) ≤ 320 * D := by
    have hcardReal : (F.card : ℝ) ≤ 64 * (2 * (m : ℝ) + 1) := by
      exact_mod_cast hcardNat
    nlinarith
  have hpoint (I : Ideal O) (hIF : I ∈ F) :
      ‖baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / D) -
        baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ))‖ ≤
      2 * LipC / D := by
    let n : ℝ := Ideal.absNorm I
    have hn0 : 0 ≤ n := by positivity
    have hn : n ≤ 2 * (m : ℝ) := by
      have hh : Ideal.absNorm I ≤ 2 * m :=
        (mem_outsideIdealsUpTo.mp hIF).2.1
      have hh' : (Ideal.absNorm I : ℝ) ≤ (2 * m : ℕ) := by
        exact_mod_cast hh
      simpa only [n, Nat.cast_mul, Nat.cast_ofNat] using hh'
    have hgap : 0 ≤ (m : ℝ) - D := sub_nonneg.mpr hmLower
    have hgap1 : (m : ℝ) - D ≤ 1 := by linarith
    have hnum : n * ((m : ℝ) - D) ≤ 2 * (m : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hgap,
        mul_nonneg hn0 (sub_nonneg.mpr hgap1)]
    have hxy : n / (m : ℝ) ≤ n / D := by
      apply (div_le_div_iff₀ hmpos hDpos).2
      nlinarith [mul_nonneg hn0 hgap]
    have hdiff : n / D - n / (m : ℝ) ≤ 2 / D := by
      have haux : n * ((m : ℝ) - D) / (D * (m : ℝ)) ≤ 2 / D := by
        apply (div_le_div_iff₀ (mul_pos hDpos hmpos) hDpos).2
        nlinarith [mul_le_mul_of_nonneg_right hnum hDpos.le]
      have hfactor : n / D - n / (m : ℝ) =
          n * ((m : ℝ) - D) / (D * (m : ℝ)) := by
        field_simp
      rw [hfactor]
      exact haux
    have habs : |n / D - n / (m : ℝ)| ≤ 2 / D := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hW := hLip (n / D) (n / (m : ℝ))
    have hwNorm := baseChangeWeight_norm_le_one χ I
    calc
      ‖baseChangeWeight χ I * W (n / D) -
          baseChangeWeight χ I * W (n / (m : ℝ))‖ =
          ‖baseChangeWeight χ I‖ *
            ‖W (n / D) - W (n / (m : ℝ))‖ := by
              rw [← mul_sub, norm_mul]
      _ ≤ 1 * (LipC * |n / D - n / (m : ℝ)|) :=
        mul_le_mul hwNorm hW (norm_nonneg _) (by positivity)
      _ ≤ 1 * (LipC * (2 / D)) := by
        gcongr
      _ = 2 * LipC / D := by ring
  calc
    ‖(∑ I ∈ F, baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / D)) -
      (∑ I ∈ F, baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ)))‖ =
        ‖∑ I ∈ F,
          (baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / D) -
            baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ)))‖ := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ I ∈ F,
          ‖baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / D) -
            baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _I ∈ F, (2 * LipC / D) := by
      apply Finset.sum_le_sum
      exact hpoint
    _ = (F.card : ℝ) * (2 * LipC / D) := by simp [mul_comm]
    _ ≤ 640 * LipC := by
      have hcoef : 0 ≤ 2 * LipC / D := by positivity
      calc
        (F.card : ℝ) * (2 * LipC / D) ≤
            (320 * D) * (2 * LipC / D) :=
          mul_le_mul_of_nonneg_right hcard hcoef
        _ = 640 * LipC := by
          field_simp
          ring

theorem smooth_supported_hasLipschitzConstant
    (W : ℝ → ℂ) (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) W)
    (hSupp : ∀ y : ℝ, y ≤ 1 ∨ 2 ≤ y → W y = 0) :
    ∃ LipC : ℝ, 0 ≤ LipC ∧
      ∀ x y : ℝ, ‖W x - W y‖ ≤ LipC * |x - y| := by
  have hCompact : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro x hx
    constructor
    · by_contra h
      have hxle : x ≤ 1 := le_of_not_ge h
      exact hx (hSupp x (Or.inl hxle))
    · by_contra h
      have hxge : 2 ≤ x := le_of_not_ge h
      exact hx (hSupp x (Or.inr hxge))
  obtain ⟨C, hC⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hCompact hSmooth (by simp)
  refine ⟨(C : ℝ), C.2, ?_⟩
  intro x y
  simpa only [dist_eq_norm, Real.norm_eq_abs] using hC.dist_le_mul x y

noncomputable def fixedTestWeight (W : ℝ → ℂ) (m n : ℕ) : ℂ :=
  W (2 * ((n : ℝ) / (2 * m : ℕ)))

theorem fixedTestWeight_eq (W : ℝ → ℂ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    fixedTestWeight W m n = W ((n : ℝ) / (m : ℝ)) := by
  unfold fixedTestWeight
  congr 1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  push_cast
  field_simp

structure FixedTestPrimeMS
    {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset (Ideal O))
    (hSbad : ∀ P : Ideal O, P.IsMaximal → goodLambda ∈ P → P ∈ S)
    (W : ℝ → ℂ) (m : ℕ) (ε : ℝ) where
  H : ℕ
  selected : Finset O
  hp : ∀ p ∈ selected, p ≠ 0
  hprime : ∀ p ∈ selected, (Ideal.span {p} : Ideal O).IsMaximal
  hinj : Set.InjOn (fun p : O => (Ideal.span {p} : Ideal O)) (selected : Set O)
  hnormlower : ∀ p ∈ selected,
    ((2 * m : ℕ) : ℝ) ^ (11 / 60 : ℝ) / 2 ≤
      (Ideal.absNorm (Ideal.span {p}) : ℝ)
  hnormupper : ∀ p ∈ selected,
    (Ideal.absNorm (Ideal.span {p}) : ℝ) ≤
      ((2 * m : ℕ) : ℝ) ^ (11 / 60 : ℝ)
  hH : Nat.floor (((2 * m : ℕ) : ℝ) ^ (11 / 10 : ℝ)) ≤ H
  hcount : ((2 * m : ℕ) : ℝ) ^ ((11 / 60 : ℝ) - ε) ≤
    (selected.card : ℝ)
  hmean :
    (∑ u ∈ rowNormDisk H,
      ‖idealRowSum (outsideIdealsUpTo S (2 * m))
          (outsideIdealsUpTo_ne_bot S (2 * m))
          (outsideIdealsUpTo_good S (2 * m) hSbad)
          χ (fixedTestWeight W m) u‖ ^ 2) ≤
      ((2 * m : ℕ) : ℝ) ^ ((21 / 10 : ℝ) + ε)

theorem FixedTestPrimeMS.bound
    {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset (Ideal O))
    (hSbad : ∀ P : Ideal O, P.IsMaximal → goodLambda ∈ P → P ∈ S)
    (W : ℝ → ℂ) (m : ℕ) (ε : ℝ)
    (h : FixedTestPrimeMS χ S hSbad W m ε)
    (hm : 0 < m) (hε : 0 ≤ ε) (hW : ∀ y : ℝ, ‖W y‖ ≤ 1) :
    ‖∑ I ∈ outsideIdealsUpTo S (2 * m),
      baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / (m : ℝ))‖ ≤
      384 * ((2 * m : ℕ) : ℝ) ^ ((23 / 24 : ℝ) + ε) := by
  have hWeight : ∀ n : ℕ, ‖fixedTestWeight W m n‖ ≤ 1 := by
    intro n
    exact hW _
  have hD : 1 ≤ 2 * m := by omega
  have hbound := outsideCoeff_prime_extraction_from_MS χ
    (fixedTestWeight W m) S hSbad hWeight h.selected (fun p : O => p)
    (2 * m) h.H ε hD hε h.hp h.hprime h.hinj h.hnormlower
    h.hnormupper h.hH h.hcount h.hmean
  rw [← outsideIdealSum_eq_outsideCoeff_sum] at hbound
  simpa only [fixedTestWeight_eq W hm] using hbound

end CompactScaleBridge

end

end OAI

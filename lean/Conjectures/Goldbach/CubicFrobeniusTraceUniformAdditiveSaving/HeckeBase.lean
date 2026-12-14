import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P009

/- Adapted from OpenAI Math and contributors under Apache 2.0 for periodic ideal weights. -/

namespace OAI

open ActualEisensteinCubic

structure IdealTwist (q : ℕ) where
  val : Ideal ActualEisensteinCubic.O →*₀ ℂ
  norm_le_one : ∀ I, ‖val I‖ ≤ 1
  periodic : ∀ x y : ActualEisensteinCubic.O,
    x - y ∈ Ideal.span {(q : ActualEisensteinCubic.O)} →
    val (Ideal.span {x}) = val (Ideal.span {y})

end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter Asymptotics

open Filter
open MulChar AddChar
namespace ShortDraftHeckeBridge

noncomputable def baseChangeWeightIdealLift {q : ℕ}
    (χ : IdealTwist q) (I : Ideal O) : ℂ :=
  (UniqueFactorizationMonoid.moebius I : ℂ) * χ.val I

theorem baseChangeWeight_primeIdealLift {q : ℕ} (χ : IdealTwist q)
    (P : Ideal O) (hP : Prime P) :
    baseChangeWeightIdealLift χ P = -χ.val P := by
  rw [baseChangeWeightIdealLift, hP.irreducible.moebius_eq]
  norm_num

end ShortDraftHeckeBridge
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter
open MulChar AddChar

open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
namespace ShortDraftHeckeBridge

theorem baseChangeWeight_zero_of_not_squarefreeIdealLift {q : ℕ}
    (χ : IdealTwist q) (I : Ideal O) (hsq : ¬Squarefree I) :
    baseChangeWeightIdealLift χ I = 0 := by
  rw [baseChangeWeightIdealLift, UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
  simp

theorem baseChangeWeight_mul_of_isRelPrimeIdealLift {q : ℕ}
    (χ : IdealTwist q) (I J : Ideal O) (h : IsRelPrime I J) :
    baseChangeWeightIdealLift χ (I * J) =
      baseChangeWeightIdealLift χ I * baseChangeWeightIdealLift χ J := by
  simp only [baseChangeWeightIdealLift, map_mul, h.moebius_mul, Int.cast_mul]
  ring

end ShortDraftHeckeBridge
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter
open MulChar AddChar

open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
namespace ConcretePrimeRowBridge
section
open ActualEisensteinCubic ShortDraftHeckeBridge

theorem baseChangeWeight_zero_of_not_squarefreeIdealLift {q : ℕ}
    (χ : IdealTwist q) (I : Ideal O)
    (hI : ¬ Squarefree I) : baseChangeWeightIdealLift χ I = 0 := by
  rw [baseChangeWeightIdealLift, UniqueFactorizationMonoid.moebius_of_not_squarefree hI]
  simp

private theorem idealMoebius_norm_le_oneIdealLift (I : Ideal O) :
    ‖((UniqueFactorizationMonoid.moebius I : ℤ) : ℂ)‖ ≤ 1 := by
  classical
  by_cases h : Squarefree I
  · rw [h.moebius_eq]
    simp
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    simp

theorem baseChangeWeight_norm_le_oneIdealLift {q : ℕ}
    (χ : IdealTwist q) (I : Ideal O) :
    ‖baseChangeWeightIdealLift χ I‖ ≤ 1 := by
  rw [baseChangeWeightIdealLift, norm_mul]
  have hμ := idealMoebius_norm_le_oneIdealLift I
  have hχ := χ.norm_le_one I
  exact (mul_le_mul hμ hχ (norm_nonneg _) (by positivity)).trans (by norm_num)

end
end ConcretePrimeRowBridge
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter
open MulChar AddChar

open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
namespace ConcretePrimeRowBridge
section
open ActualEisensteinCubic ShortDraftHeckeBridge

noncomputable def idealRowSumIdealLift
    (F : Finset (Ideal O)) (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F,
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
        goodLambda ∉ P)
    {q : ℕ} (χ : IdealTwist q) (W : ℕ → ℂ) (u : O) : ℂ :=
  ∑ I ∈ F,
    baseChangeWeightIdealLift χ I * W (Ideal.absNorm I) *
      idealSexticRow F hFpos hFgood I u

end
end ConcretePrimeRowBridge
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter
open MulChar AddChar

open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
namespace FiniteSFactor

private theorem fiber_card_natCardIdealLift (n : ℕ) :
    (fiber n).card = Nat.card {I : Ideal O // Ideal.absNorm I = n} := by
  change (Ideal.finite_setOfPred_absNorm_eq (S := O) n).toFinset.card =
    Set.ncard {I : Ideal O | Ideal.absNorm I = n}
  exact (Set.ncard_eq_toFinset_card _ _).symm

private theorem fiber_card_le_countIdealLift (n : ℕ) :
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
  simpa only [fiber_card_natCardIdealLift] using Nat.card_le_card_of_injective f hinj

private theorem count_isBigOIdealLift :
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

private theorem fiber_card_eventually_le_linearIdealLift :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ((fiber n).card : ℝ) ≤ C * n := by
  obtain ⟨C, hC⟩ := count_isBigOIdealLift.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  calc
    ((fiber n).card : ℝ) ≤
        (Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ) := by
          exact_mod_cast fiber_card_le_countIdealLift n
    _ = ‖(Nat.card {I : Ideal O // Ideal.absNorm I ≤ n} : ℝ)‖ := by simp
    _ ≤ C * ‖(n : ℝ)‖ := hn
    _ = C * n := by simp

private theorem outsideCoeff_norm_le_cardIdealLift (S : Finset (Ideal O))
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

private theorem baseChangeWeight_norm_le_oneIdealLift {q : ℕ} [NeZero q]
    (χ : IdealTwist q) (I : Ideal O) :
    ‖ShortDraftHeckeBridge.baseChangeWeightIdealLift χ I‖ ≤ 1 := by
  have hμ : ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖ ≤ 1 := by
    by_cases hsq : Squarefree I
    · simp [hsq.moebius_eq]
    · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
  have hχ : ‖χ.val I‖ ≤ 1 := χ.norm_le_one _
  rw [ShortDraftHeckeBridge.baseChangeWeightIdealLift, norm_mul]
  calc
    ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖ * ‖χ.val I‖ ≤
        1 * ‖χ.val I‖ :=
      mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    _ ≤ 1 := by simpa using hχ

private theorem outsideCoeff_baseChange_isBigO_linearIdealLift {q : ℕ} [NeZero q]
    (χ : IdealTwist q) (S : Finset (Ideal O)) :
    (fun n : ℕ => outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ) n)
      =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨C, hC⟩ := fiber_card_eventually_le_linearIdealLift
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hC] with n hn
  calc
    ‖outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ) n‖ ≤
        ((fiber n).card : ℝ) := outsideCoeff_norm_le_cardIdealLift S
          (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)
          (baseChangeWeight_norm_le_oneIdealLift χ) n
    _ ≤ C * (n : ℝ) := hn
    _ = C * ‖(n : ℝ)‖ := by simp

theorem outsideCoeff_LSeriesSummable_baseChangeIdealLift {q : ℕ} [NeZero q]
    (χ : IdealTwist q) (S : Finset (Ideal O))
    (s : ℂ) (hs : 2 < s.re) :
    LSeriesSummable (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s := by
  have hO :
      (fun n : ℕ => outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ) n)
        =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1)) := by
    simpa only [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one] using
      outsideCoeff_baseChange_isBigO_linearIdealLift χ S
  exact LSeriesSummable_of_isBigO_rpow hs hO

end FiniteSFactor
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter
open MulChar AddChar

open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
namespace FiniteSFactor

private noncomputable def dirichletKernelIdealLift (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ (-s)

private theorem term_eq_mul_kernelIdealLift (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term a s n = a n * dirichletKernelIdealLift s n := by
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term, dirichletKernelIdealLift]
  · simp [LSeries.term, dirichletKernelIdealLift, hn, div_eq_mul_inv, Complex.cpow_neg]

private theorem kernel_shiftIdealLift {N : ℕ} (hN : 0 < N) (s : ℂ) (m : ℕ) :
    dirichletKernelIdealLift s (N * m) =
      (N : ℂ) ^ (-s) * dirichletKernelIdealLift s m := by
  by_cases hm : m = 0
  · subst m
    simp [dirichletKernelIdealLift]
  · have hNm : N * m ≠ 0 := mul_ne_zero hN.ne' hm
    simp only [dirichletKernelIdealLift, ite_eq_right hNm, ite_eq_right hm]
    simpa only [Nat.cast_mul] using Complex.natCast_mul_natCast_cpow N m (-s)

private theorem tsum_mul_kernel_eq_LSeriesIdealLift (a : ℕ → ℂ) (s : ℂ) :
    (∑' n : ℕ, a n * dirichletKernelIdealLift s n) = LSeries a s := by
  unfold LSeries
  apply tsum_congr
  intro n
  exact (term_eq_mul_kernelIdealLift a s n).symm

theorem outsideLSeries_restore_baseChangeIdealLift {q : ℕ} [NeZero q]
    (χ : IdealTwist q)
    (S : Finset (Ideal O)) (hS : ∀ Q ∈ S, Prime Q)
    (P : Ideal O) (hP : Prime P) (hPnot : P ∉ S)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s =
      (1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ P *
        (Ideal.absNorm P : ℂ) ^ (-s)) *
        LSeries (outsideCoeff (insert P S)
          (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s := by
  let N : ℕ := Ideal.absNorm P
  let a : ℕ → ℂ := outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)
  let b : ℕ → ℂ := outsideCoeff (insert P S) (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)
  let c : ℂ := ShortDraftHeckeBridge.baseChangeWeightIdealLift χ P
  have hN : 0 < N :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.1)
  have hcoeff (n : ℕ) :
      a n = b n + if N ∣ n then c * b (n / N) else 0 :=
    restore_insert_prime S hS P hP hPnot
      (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)
      (ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefreeIdealLift χ)
      (ShortDraftHeckeBridge.baseChangeWeight_mul_of_isRelPrimeIdealLift χ) n
  have hbsum : LSeriesSummable b s :=
    outsideCoeff_LSeriesSummable_baseChangeIdealLift χ (insert P S) s hs
  change Summable (LSeries.term b s) at hbsum
  have hb : Summable (fun n : ℕ => b n * dirichletKernelIdealLift s n) := by
    simpa only [← term_eq_mul_kernelIdealLift b s] using hbsum
  have hshiftPoint (m : ℕ) :
      b m * dirichletKernelIdealLift s (N * m) =
        (N : ℂ) ^ (-s) * LSeries.term b s m := by
    rw [kernel_shiftIdealLift hN s m, term_eq_mul_kernelIdealLift]
    ring
  have hshift : Summable (fun m : ℕ => b m * dirichletKernelIdealLift s (N * m)) := by
    simpa only [hshiftPoint] using hbsum.mul_left ((N : ℂ) ^ (-s))
  have hgeneric := FiniteEulerRestoration.tsum_restore_one_prime hN c a b
    (dirichletKernelIdealLift s) hcoeff hb hshift
  rw [tsum_mul_kernel_eq_LSeriesIdealLift a s, tsum_mul_kernel_eq_LSeriesIdealLift b s] at hgeneric
  have hshiftSum :
      (∑' m : ℕ, b m * dirichletKernelIdealLift s (N * m)) =
        (N : ℂ) ^ (-s) * LSeries b s := by
    calc
      (∑' m : ℕ, b m * dirichletKernelIdealLift s (N * m)) =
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

theorem outsideLSeries_finiteEuler_baseChangeIdealLift {q : ℕ} [NeZero q]
    (χ : IdealTwist q)
    (S : Finset (Ideal O))
    (hS : ∀ P ∈ S, Prime P)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries (outsideCoeff ∅ (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s =
      (∏ P ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ P *
        (Ideal.absNorm P : ℂ) ^ (-s))) *
      LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hPnot ih =>
      have hSP : ∀ Q ∈ S, Prime Q := by
        intro Q hQ
        exact hS Q (Finset.mem_insert_of_mem hQ)
      have hPP : Prime P := hS P (Finset.mem_insert_self P S)
      have hrest := outsideLSeries_restore_baseChangeIdealLift χ S hSP P hPP hPnot s hs
      calc
        LSeries (outsideCoeff ∅ (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s =
            (∏ Q ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ Q *
              (Ideal.absNorm Q : ℂ) ^ (-s))) *
            LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s :=
          ih hSP
        _ = (∏ Q ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ Q *
              (Ideal.absNorm Q : ℂ) ^ (-s))) *
            ((1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ P *
              (Ideal.absNorm P : ℂ) ^ (-s)) *
              LSeries (outsideCoeff (insert P S)
                (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s) := by rw [hrest]
        _ = (∏ Q ∈ insert P S, (1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ Q *
              (Ideal.absNorm Q : ℂ) ^ (-s))) *
            LSeries (outsideCoeff (insert P S)
              (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s := by
          rw [Finset.prod_insert hPnot]
          ring

end FiniteSFactor
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open Filter
open MulChar AddChar

open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
namespace FiniteSFactor

theorem normFiberLSeries_finiteEuler_baseChangeIdealLift {q : ℕ} [NeZero q]
    (χ : IdealTwist q)
    (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P)
    (s : ℂ) (hs : 2 < s.re) :
    LSeries (ShortDraftHeckeBridge.normFiberCoeff
      (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s =
      (∏ P ∈ S, (1 - χ.val P *
        (Ideal.absNorm P : ℂ) ^ (-s))) *
      LSeries (outsideCoeff S (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ)) s := by
  have h := outsideLSeries_finiteEuler_baseChangeIdealLift χ S hS s hs
  have hfun : outsideCoeff ∅ (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ) =
      ShortDraftHeckeBridge.normFiberCoeff
        (ShortDraftHeckeBridge.baseChangeWeightIdealLift χ) := by
    funext n
    exact outsideCoeff_empty_eq_normFiberCoeff _ n
  rw [hfun] at h
  have hprod :
      (∏ P ∈ S, (1 + ShortDraftHeckeBridge.baseChangeWeightIdealLift χ P *
        (Ideal.absNorm P : ℂ) ^ (-s))) =
      (∏ P ∈ S, (1 - χ.val P *
        (Ideal.absNorm P : ℂ) ^ (-s))) := by
    apply Finset.prod_congr rfl
    intro P hPS
    rw [ShortDraftHeckeBridge.baseChangeWeight_primeIdealLift χ P (hS P hPS)]
    ring
  rw [hprod] at h
  exact h

end FiniteSFactor
end
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar

open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
namespace CompactMellinBridge

noncomputable def finiteEulerFactorIdealLift
    {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ShortDraftHeckeBridge.O)) (s : ℂ) : ℂ :=
  ∏ P ∈ S,
    (1 - χ.val P *
      ((Ideal.absNorm P : ℂ) ^ (-s)))

theorem finiteEulerFactor_analyticIdealLift
    {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ShortDraftHeckeBridge.O))
    (hprime : ∀ P ∈ S, Prime P) (σ : ℝ) :
    AnalyticOnNhd ℂ (finiteEulerFactorIdealLift χ S)
      {s : ℂ | σ < s.re} := by
  have hE : Differentiable ℂ (finiteEulerFactorIdealLift χ S) := by
    unfold finiteEulerFactorIdealLift
    apply Differentiable.fun_finsetProd
    intro P hPS
    have hN : Ideal.absNorm P ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (hprime P hPS).1
    have hNc : (Ideal.absNorm P : ℂ) ≠ 0 := by exact_mod_cast hN
    have hcpow : Differentiable ℂ
        (fun s : ℂ => ((Ideal.absNorm P : ℂ) ^ (-s))) :=
      (differentiable_id.neg).const_cpow (Or.inl hNc)
    exact (differentiable_const (1 : ℂ)).sub
      ((differentiable_const (χ.val P)).mul hcpow)
  exact (Complex.analyticOnNhd_iff_differentiableOn
    (Complex.isOpen_re_gt σ)).2 hE.differentiableOn

end CompactMellinBridge
end
end OAI

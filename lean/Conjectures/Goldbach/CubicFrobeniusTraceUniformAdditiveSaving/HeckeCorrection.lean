import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.HeckeMellin
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.P066

/- Adapted from OpenAI Math and contributors under Apache 2.0 for periodic ideal weights. -/

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
section
open ActualEisensteinCubic
open Filter

def primeCharacterTermIdealLift {q : ℕ} (χ : IdealTwist q) (P : PrimeIdeal) (s : ℂ) : ℂ :=
  χ.val P.val * primeNormPower P s

end
end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
section
open ActualEisensteinCubic
open Filter

lemma primeCharacterTerm_norm_leIdealLift {q : ℕ} (χ : IdealTwist q) (P : PrimeIdeal)
    (s : ℂ) (σ : ℝ) (hs : σ ≤ s.re) :
    ‖primeCharacterTermIdealLift χ P s‖≤(Ideal.absNorm P.val:ℝ)^(-σ) := by
  rw [primeCharacterTermIdealLift,norm_mul,norm_primeNormPower]
  have hn1 : (1:ℝ)≤Ideal.absNorm P.val := by exact_mod_cast (by have:=prime_norm_two_le P;omega)
  calc
    _ ≤ 1*(Ideal.absNorm P.val:ℝ)^(-s.re) :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hs)

lemma primeCharacterTerm_norm_lt_oneIdealLift {q : ℕ} (χ : IdealTwist q) (P : PrimeIdeal)
    (s : ℂ) (hs : 0<s.re) : ‖primeCharacterTermIdealLift χ P s‖<1 := by
  apply (primeCharacterTerm_norm_leIdealLift χ P s s.re le_rfl).trans_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg (by have:=prime_norm_two_le P;exact_mod_cast (by omega:1<Ideal.absNorm P.val)) (by linarith)

end
end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
section
open ActualEisensteinCubic
open Filter

lemma correctionDenominator_ne_zeroIdealLift {q : ℕ} (χ : IdealTwist q) (P : PrimeIdeal)
    (s : ℂ) (hs : 0<s.re) : 1-primeDensity P*primeCharacterTermIdealLift χ P s≠0 := by
  apply one_sub_ne_zero
  rw [norm_mul]
  calc
    _ ≤ 1*‖primeCharacterTermIdealLift χ P s‖ :=
      mul_le_mul_of_nonneg_right (primeDensity_norm_le_one P) (norm_nonneg _)
    _ < 1 := by rw [one_mul];exact primeCharacterTerm_norm_lt_oneIdealLift χ P s hs

def correctionTermIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (P : PrimeIdeal) (s : ℂ) : ℂ :=
  if P.val∈S then 0 else
    -((1:ℂ)/(Ideal.absNorm P.val:ℂ))*primeCharacterTermIdealLift χ P s /
      (1-primeDensity P*primeCharacterTermIdealLift χ P s)

def eulerCorrectionIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O)) (s : ℂ) : ℂ :=
  ∏' P : PrimeIdeal, (1+correctionTermIdealLift χ S P s)

lemma correctionTerm_factorIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (P : PrimeIdeal) (s : ℂ) (hs : 0<s.re) :
    1+correctionTermIdealLift χ S P s =
      if P.val∈S then 1 else (1-primeCharacterTermIdealLift χ P s)/(1-primeDensity P*primeCharacterTermIdealLift χ P s) := by
  by_cases hP : P.val∈S
  · simp [correctionTermIdealLift,hP]
  · simp only [correctionTermIdealLift,ite_eq_right hP]
    have hd := correctionDenominator_ne_zeroIdealLift χ P s hs
    apply (eq_div_iff hd).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hd]
    dsimp [primeDensity]
    ring

lemma correctionFactor_ne_zeroIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (P : PrimeIdeal) (s : ℂ) (hs : 0<s.re) : 1+correctionTermIdealLift χ S P s≠0 := by
  rw [correctionTerm_factorIdealLift χ S P s hs]
  split_ifs
  · exact one_ne_zero
  · exact div_ne_zero (one_sub_ne_zero (primeCharacterTerm_norm_lt_oneIdealLift χ P s hs))
      (correctionDenominator_ne_zeroIdealLift χ P s hs)

lemma correctionTerm_uniform_boundIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (σ : ℝ) (hσ : 0<σ) (P : PrimeIdeal) (s : ℂ) (hs : σ ≤ s.re) :
    ‖correctionTermIdealLift χ S P s‖ ≤
      (1-(2:ℝ)^(-σ))⁻¹*(Ideal.absNorm P.val:ℝ)^(-(1+σ)) := by
  have hn := prime_norm_pos P
  have hn2 : (2:ℝ)≤Ideal.absNorm P.val := by exact_mod_cast prime_norm_two_le P
  have hr : (2:ℝ)^(-σ)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0<1-(2:ℝ)^(-σ) := sub_pos.mpr hr
  have hx := primeCharacterTerm_norm_leIdealLift χ P s σ hs
  have hx2 : ‖primeCharacterTermIdealLift χ P s‖≤(2:ℝ)^(-σ) := hx.trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hn2 (by linarith))
  have hd : 1-(2:ℝ)^(-σ)≤‖1-primeDensity P*primeCharacterTermIdealLift χ P s‖ := by
    have hb : ‖primeDensity P*primeCharacterTermIdealLift χ P s‖≤(2:ℝ)^(-σ) := by
      rw [norm_mul]
      calc
        _ ≤ 1*‖primeCharacterTermIdealLift χ P s‖ :=
          mul_le_mul_of_nonneg_right (primeDensity_norm_le_one P) (norm_nonneg _)
        _ ≤ _ := by simpa using hx2
    have hh := norm_sub_norm_le (1:ℂ) (primeDensity P*primeCharacterTermIdealLift χ P s)
    simpa only [norm_one] using (show 1-(2:ℝ)^(-σ) ≤ ‖(1:ℂ)‖-‖primeDensity P*primeCharacterTermIdealLift χ P s‖ from by simpa using sub_le_sub_left hb 1) |>.trans hh
  by_cases hP : P.val∈S
  · simp only [correctionTermIdealLift,ite_eq_left hP,norm_zero]
    positivity
  · rw [correctionTermIdealLift,ite_eq_right hP,norm_div,norm_mul,norm_neg,norm_div,norm_one,Complex.norm_natCast]
    calc
      _ ≤ ((1:ℝ)/(Ideal.absNorm P.val:ℝ)*(Ideal.absNorm P.val:ℝ)^(-σ))/(1-(2:ℝ)^(-σ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (by positivity)) hr0 hd
      _ = _ := by
        rw [show -(1+σ)=(-1)+(-σ) by ring,Real.rpow_add hn,Real.rpow_neg_one]
        ring

end
end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
section
open ActualEisensteinCubic
open Filter

lemma correctionTerm_summableIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (hs : 0<s.re) : Summable (fun P : PrimeIdeal => ‖correctionTermIdealLift χ S P s‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun P => correctionTerm_uniform_boundIdealLift χ S s.re hs P s le_rfl)
  exact (prime_norm_series_summable s.re hs).mul_left _

theorem eulerCorrection_ne_zeroIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (hs : 0<s.re) : eulerCorrectionIdealLift χ S s≠0 :=
  tprod_one_add_ne_zero_of_summable (fun P => correctionFactor_ne_zeroIdealLift χ S P s hs)
    (correctionTerm_summableIdealLift χ S s hs)

lemma primeCharacterTerm_differentiableIdealLift {q : ℕ} (χ : IdealTwist q)
    (P : PrimeIdeal) : Differentiable ℂ (primeCharacterTermIdealLift χ P) := by
  have hn : (Ideal.absNorm P.val:ℂ)≠0 := by
    exact_mod_cast (ne_of_gt (prime_norm_pos P))
  exact ((differentiable_id.neg).const_cpow (Or.inl hn)).const_mul _

lemma correctionTerm_differentiableOnIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (P : PrimeIdeal) (σ : ℝ) (hσ : 0≤σ) :
    DifferentiableOn ℂ (correctionTermIdealLift χ S P) {s:ℂ | σ<s.re} := by
  unfold correctionTermIdealLift
  by_cases hP : P.val∈S
  · simpa only [ite_eq_left hP] using (differentiableOn_const (𝕜 := ℂ) (s := {s:ℂ | σ<s.re}) (c := (0:ℂ)))
  · simp only [ite_eq_right hP]
    intro s hs
    have hx := primeCharacterTerm_differentiableIdealLift χ P s
    convert ((hx.const_mul (-((1:ℂ)/(Ideal.absNorm P.val:ℂ)))).div
      ((differentiableAt_const (1:ℂ)).sub (hx.const_mul (primeDensity P)))
      (correctionDenominator_ne_zeroIdealLift χ P s (lt_of_le_of_lt hσ hs))).differentiableWithinAt using 1

lemma eulerCorrection_locally_uniformIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (σ : ℝ) (hσ : 0<σ) :
    HasProdLocallyUniformlyOn (fun P s => 1+correctionTermIdealLift χ S P s)
      (eulerCorrectionIdealLift χ S) {s:ℂ | σ<s.re} := by
  have hu := (prime_norm_series_summable σ hσ).mul_left ((1-(2:ℝ)^(-σ))⁻¹)
  exact hu.hasProdLocallyUniformlyOn_one_add
    (isOpen_lt continuous_const Complex.continuous_re)
    (Filter.Eventually.of_forall (fun P s hs => correctionTerm_uniform_boundIdealLift χ S σ hσ P s hs.le))
    (fun P => (correctionTerm_differentiableOnIdealLift χ S P σ hσ.le).continuousOn)

theorem eulerCorrection_differentiableOn_halfplaneIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (σ : ℝ) (hσ : 0<σ) :
    DifferentiableOn ℂ (eulerCorrectionIdealLift χ S) {s:ℂ | σ<s.re} := by
  apply (eulerCorrection_locally_uniformIdealLift χ S σ hσ).differentiableOn
  · apply Filter.Eventually.of_forall
    intro t
    change DifferentiableOn ℂ (fun z => ∏ P ∈ t, (1+correctionTermIdealLift χ S P z)) _
    apply DifferentiableOn.fun_finsetProd
    intro P hP
    exact (differentiableOn_const (𝕜 := ℂ) (c := (1:ℂ))).add
      (correctionTerm_differentiableOnIdealLift χ S P σ hσ.le)
  · exact isOpen_lt continuous_const Complex.continuous_re

theorem eulerCorrection_differentiableOnIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) : DifferentiableOn ℂ (eulerCorrectionIdealLift χ S) {s:ℂ | 0<s.re} := by
  intro s hs
  have hh := eulerCorrection_differentiableOn_halfplaneIdealLift χ S (s.re/2) (by dsimp at hs;linarith)
  exact (hh.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show s∈{z:ℂ | s.re/2<z.re} by dsimp at *;linarith))).differentiableWithinAt

end
end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
section
open ActualEisensteinCubic
open ShortDraftHeckeBridge hiding O
open IdealMobiusDivisorSum hiding O
open UniqueFactorizationMonoid
open CanonicalRowCompletion (primeValueHom primeValueHom_prime)

lemma primeNormTerm_prodIdealLift {q : ℕ} (χ : IdealTwist q) (t : Finset PrimeIdeal) (s : ℂ) :
    (∏P∈t,χ.val P.val*(Ideal.absNorm P.val:ℂ)^(-s))=
      χ.val (primeProduct t)*(Ideal.absNorm (primeProduct t):ℂ)^(-s) := by
  rw [Finset.prod_mul_distrib]
  simp only [primeProduct,map_prod,Nat.cast_prod]
  congr 1
  simpa only [Nat.cast_prod] using (nat_cpow_prod t (fun P=>Ideal.absNorm P.val) (-s)).symm

def ordinaryPrimeValueIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (I : Ideal ActualEisensteinCubic.O) : ℂ :=
  if I∈S then 0 else χ.val I*(Ideal.absNorm I:ℂ)^(-s)

def dampedPrimeValueIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (I : Ideal ActualEisensteinCubic.O) : ℂ :=
  if I∈S then 0 else (1-(1:ℂ)/(Ideal.absNorm I:ℂ))*(χ.val I*(Ideal.absNorm I:ℂ)^(-s))

def ordinarySeriesTermIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (I : Ideal ActualEisensteinCubic.O) : ℂ :=
  outsideMask S I * baseChangeWeightIdealLift χ I * CubicEisenstein.fullIdealWeight s I

def dampedSeriesTermIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (I : Ideal ActualEisensteinCubic.O) : ℂ :=
  ordinarySeriesTermIdealLift χ S s I * SixthPowerAverage.totientDensity I

lemma ordinarySeriesTerm_eqIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (hS : ∀P∈S,Prime P) (s : ℂ) (I : Ideal ActualEisensteinCubic.O) :
    ordinarySeriesTermIdealLift χ S s I = mobiusPrimeCoeff (ordinaryPrimeValueIdealLift χ S s) I := by
  by_cases hI : Squarefree I
  · rw [mobiusPrimeCoeff,primeValueHom_squarefree _ I hI]
    simp only [ordinaryPrimeValueIdealLift]
    rw [prod_cut_primes S hS (primeSet I) (fun P => χ.val P*(Ideal.absNorm P:ℂ)^(-s)),
      primeNormTerm_prodIdealLift,primeProduct_primeSet I hI]
    simp only [ordinarySeriesTermIdealLift,baseChangeWeightIdealLift,CubicEisenstein.fullIdealWeight,ite_eq_right hI.ne_zero]
    ring
  · simp [ordinarySeriesTermIdealLift,baseChangeWeightIdealLift,mobiusPrimeCoeff_nonsquarefree _ I hI,
      moebius_of_not_squarefree hI]

lemma dampedSeriesTerm_eqIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (hS : ∀P∈S,Prime P) (s : ℂ) (I : Ideal ActualEisensteinCubic.O) :
    dampedSeriesTermIdealLift χ S s I = mobiusPrimeCoeff (dampedPrimeValueIdealLift χ S s) I := by
  by_cases hI : Squarefree I
  · rw [mobiusPrimeCoeff,primeValueHom_squarefree _ I hI]
    simp only [dampedPrimeValueIdealLift]
    rw [prod_cut_primes S hS (primeSet I) (fun P => (1-(1:ℂ)/(Ideal.absNorm P:ℂ))*(χ.val P*(Ideal.absNorm P:ℂ)^(-s))),
      Finset.prod_mul_distrib,primeNormTerm_prodIdealLift,
      prod_primeSet I (fun P => (1-(1:ℂ)/(Ideal.absNorm P:ℂ))),
      primeProduct_primeSet I hI]
    simp only [dampedSeriesTermIdealLift,ordinarySeriesTermIdealLift,baseChangeWeightIdealLift,SixthPowerAverage.totientDensity,
      CubicEisenstein.fullIdealWeight,ite_eq_right hI.ne_zero]
    ring
  · simp [dampedSeriesTermIdealLift,ordinarySeriesTermIdealLift,baseChangeWeightIdealLift,mobiusPrimeCoeff_nonsquarefree _ I hI,
      moebius_of_not_squarefree hI]

end
end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open ActualEisensteinCubic

lemma ordinaryPrimeValue_norm_leIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (P : PrimeIdeal) (s : ℂ) :
    ‖ordinaryPrimeValueIdealLift χ S s P.val‖≤(Ideal.absNorm P.val:ℝ)^(-s.re) := by
  by_cases hP : P.val∈S
  · simp only [ordinaryPrimeValueIdealLift,ite_eq_left hP,norm_zero]
    positivity
  · simpa only [ordinaryPrimeValueIdealLift,ite_eq_right hP,primeCharacterTermIdealLift,primeNormPower] using
      primeCharacterTerm_norm_leIdealLift χ P s s.re le_rfl

lemma dampedPrimeValue_norm_leIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (P : PrimeIdeal) (s : ℂ) :
    ‖dampedPrimeValueIdealLift χ S s P.val‖≤(Ideal.absNorm P.val:ℝ)^(-s.re) := by
  by_cases hP : P.val∈S
  · simp only [dampedPrimeValueIdealLift,ite_eq_left hP,norm_zero]
    positivity
  · change ‖if P.val∈S then 0 else primeDensity P*primeCharacterTermIdealLift χ P s‖≤_
    rw [ite_eq_right hP,norm_mul]
    exact (mul_le_mul_of_nonneg_right (primeDensity_norm_le_one P) (norm_nonneg _)).trans
      (by simpa using primeCharacterTerm_norm_leIdealLift χ P s s.re le_rfl)

end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open ActualEisensteinCubic

lemma ordinaryPrimeValue_summableIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (hs : 1<s.re) : Summable (fun P : PrimeIdeal => ‖ordinaryPrimeValueIdealLift χ S s P.val‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun P => ordinaryPrimeValue_norm_leIdealLift χ S P s) (prime_reciprocal_series_summable s hs)

lemma dampedPrimeValue_summableIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (hs : 1<s.re) : Summable (fun P : PrimeIdeal => ‖dampedPrimeValueIdealLift χ S s P.val‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun P => dampedPrimeValue_norm_leIdealLift χ S P s) (prime_reciprocal_series_summable s hs)

lemma ordinarySeries_eulerIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (hS : ∀P∈S,Prime P) (s : ℂ) (hs : 1<s.re) :
    (∑'I : Ideal ActualEisensteinCubic.O,ordinarySeriesTermIdealLift χ S s I)=
      ∏'P : PrimeIdeal,(1-ordinaryPrimeValueIdealLift χ S s P.val) := by
  simp_rw [ordinarySeriesTerm_eqIdealLift χ S hS]
  exact mobiusPrimeCoeff_euler _ (ordinaryPrimeValue_summableIdealLift χ S s hs)

lemma dampedSeries_eulerIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (hS : ∀P∈S,Prime P) (s : ℂ) (hs : 1<s.re) :
    (∑'I : Ideal ActualEisensteinCubic.O,dampedSeriesTermIdealLift χ S s I)=
      ∏'P : PrimeIdeal,(1-dampedPrimeValueIdealLift χ S s P.val) := by
  simp_rw [dampedSeriesTerm_eqIdealLift χ S hS]
  exact mobiusPrimeCoeff_euler _ (dampedPrimeValue_summableIdealLift χ S s hs)

lemma local_correction_identityIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (P : PrimeIdeal) (s : ℂ) (hs : 0<s.re) :
    (1-dampedPrimeValueIdealLift χ S s P.val)*(1+correctionTermIdealLift χ S P s)=
      1-ordinaryPrimeValueIdealLift χ S s P.val := by
  rw [correctionTerm_factorIdealLift χ S P s hs]
  by_cases hP : P.val∈S
  · simp [dampedPrimeValueIdealLift,ordinaryPrimeValueIdealLift,hP]
  · simp only [dampedPrimeValueIdealLift,ordinaryPrimeValueIdealLift,ite_eq_right hP]
    change (1-primeDensity P*primeCharacterTermIdealLift χ P s)*
      ((1-primeCharacterTermIdealLift χ P s)/(1-primeDensity P*primeCharacterTermIdealLift χ P s))=
      1-primeCharacterTermIdealLift χ P s
    exact mul_div_cancel₀ _ (correctionDenominator_ne_zeroIdealLift χ P s hs)

theorem actual_dirichlet_correctionIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (hS : ∀P∈S,Prime P) (s : ℂ) (hs : 1<s.re) :
    (∑'I : Ideal ActualEisensteinCubic.O,ordinarySeriesTermIdealLift χ S s I)=
      eulerCorrectionIdealLift χ S s*(∑'I : Ideal ActualEisensteinCubic.O,dampedSeriesTermIdealLift χ S s I) := by
  rw [ordinarySeries_eulerIdealLift χ S hS s hs,dampedSeries_eulerIdealLift χ S hS s hs,mul_comm]
  have hd : Multipliable (fun P : PrimeIdeal => 1-dampedPrimeValueIdealLift χ S s P.val) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable
      (show Summable (fun P : PrimeIdeal => ‖-dampedPrimeValueIdealLift χ S s P.val‖) by
        simpa only [norm_neg] using dampedPrimeValue_summableIdealLift χ S s hs)
  have hc := multipliable_one_add_of_summable (correctionTerm_summableIdealLift χ S s (by linarith))
  change _ = (∏' P : PrimeIdeal, (1-dampedPrimeValueIdealLift χ S s P.val))*(∏' P : PrimeIdeal, (1+correctionTermIdealLift χ S P s))
  rw [←hd.tprod_mul hc]
  apply tprod_congr
  intro P
  exact (local_correction_identityIdealLift χ S P s (by linarith)).symm

end SmoothMobiusCorrection
end
end OAI

namespace OAI
noncomputable section
namespace SmoothMobiusCorrection
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open Filter Real Asymptotics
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
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
open ActualEisensteinCubic
open ShortDraftHeckeBridge hiding O

lemma ordinarySeriesTerm_outsideIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (I : Ideal ActualEisensteinCubic.O) : ordinarySeriesTermIdealLift χ S s I=
      FiniteSFactor.outsideWeight S (baseChangeWeightIdealLift χ) I*CubicEisenstein.fullIdealWeight s I := by
  unfold ordinarySeriesTermIdealLift outsideMask FiniteSFactor.outsideWeight
  split_ifs <;> simp

lemma dampedSeriesTerm_outsideIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (I : Ideal ActualEisensteinCubic.O) : dampedSeriesTermIdealLift χ S s I=
      SixthPowerAverage.outsideWeightIdealLift χ S I*CubicEisenstein.fullIdealWeight s I := by
  unfold dampedSeriesTermIdealLift ordinarySeriesTermIdealLift outsideMask SixthPowerAverage.outsideWeightIdealLift
    FiniteSFactor.outsideWeight SixthPowerAverage.weightedMoebiusIdealLift
  split_ifs <;> ring

lemma ordinarySeries_eq_LSeriesIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (hs : 1<s.re) : (∑'I : Ideal ActualEisensteinCubic.O,ordinarySeriesTermIdealLift χ S s I)=
      LSeries (FiniteSFactor.outsideCoeff S (baseChangeWeightIdealLift χ)) s := by
  simp_rw [ordinarySeriesTerm_outsideIdealLift]
  apply idealDirichlet_eq_LSeries
  intro I
  unfold FiniteSFactor.outsideWeight
  split_ifs
  · exact ConcretePrimeRowBridge.baseChangeWeight_norm_le_oneIdealLift χ I
  · simp
  exact hs

lemma dampedSeries_eq_LSeriesIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O))
    (s : ℂ) (hs : 1<s.re) : (∑'I : Ideal ActualEisensteinCubic.O,dampedSeriesTermIdealLift χ S s I)=
      LSeries (SixthPowerAverage.weightedCoeffIdealLift χ S) s := by
  simp_rw [dampedSeriesTerm_outsideIdealLift]
  exact idealDirichlet_eq_LSeries _ (SixthPowerAverage.outsideWeight_norm_le_oneIdealLift χ S) s hs

theorem actual_LSeries_correctionIdealLift {q : ℕ} (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (hS : ∀P∈S,Prime P) (s : ℂ) (hs : 1<s.re) :
    LSeries (FiniteSFactor.outsideCoeff S (baseChangeWeightIdealLift χ)) s=
      eulerCorrectionIdealLift χ S s*LSeries (SixthPowerAverage.weightedCoeffIdealLift χ S) s := by
  rw [←ordinarySeries_eq_LSeriesIdealLift χ S s hs,←dampedSeries_eq_LSeriesIdealLift χ S s hs]
  exact actual_dirichlet_correctionIdealLift χ S hS s hs

theorem full_LSeries_correctionIdealLift {q : ℕ} [NeZero q] (χ : IdealTwist q)
    (S : Finset (Ideal ActualEisensteinCubic.O)) (hS : ∀P∈S,Prime P) (s : ℂ) (hs : 2<s.re) :
    LSeries (normFiberCoeff (baseChangeWeightIdealLift χ)) s=
      (CompactMellinBridge.finiteEulerFactorIdealLift χ S s*eulerCorrectionIdealLift χ S s)*
        LSeries (SixthPowerAverage.weightedCoeffIdealLift χ S) s := by
  rw [FiniteSFactor.normFiberLSeries_finiteEuler_baseChangeIdealLift χ S hS s hs,
    actual_LSeries_correctionIdealLift χ S hS s (by linarith)]
  exact (mul_assoc _ _ _).symm

theorem eulerCorrection_analyticIdealLift {q : ℕ} (χ : IdealTwist q) (S : Finset (Ideal ActualEisensteinCubic.O)) :
    AnalyticOnNhd ℂ (eulerCorrectionIdealLift χ S) {s : ℂ | 0<s.re} :=
  (Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0)).mpr
    (eulerCorrection_differentiableOnIdealLift χ S)

end SmoothMobiusCorrection
end
end OAI

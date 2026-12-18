import Conjectures.Goldbach.AlreadFourTerm.Abc.ArithmeticConstants
import Conjectures.Goldbach.AlreadFourTerm.Abc.VanishingBounds
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittExponentials
import Conjectures.Goldbach.AlreadFourTerm.Higher.AlgebraicDependence
import Conjectures.Goldbach.AlreadFourTerm.Higher.CoordinateProximities
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.Elimination
import Conjectures.Goldbach.AlreadFourTerm.Higher.EliminationBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldSizeBounds
import Conjectures.Goldbach.AlreadFourTerm.Higher.FunctionFieldModels
import Conjectures.Goldbach.AlreadFourTerm.Higher.FunctionFields
import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightAssembly
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelApproximations
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelRelations
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic
import Conjectures.Goldbach.AlreadFourTerm.Higher.TangentSizes
import Conjectures.Goldbach.AlreadFourTerm.Higher.TaylorApproximation
import Conjectures.Goldbach.AlreadFourTerm.Higher.TensorDerivatives
import Conjectures.Goldbach.AlreadFourTerm.Higher.UltrafilterFrames
import Conjectures.Goldbach.AlreadFourTerm.Higher.WittDerivatives
import Conjectures.Goldbach.AlreadFourTerm.Higher.WittTaylorTransfer




/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M37839 -/
/- Derivation · 取超越基并在素元处局部化。借助整闭包中的素理想检出非整性，为函数域上的导子估计作准备。 -/
section
namespace Arithmetic.V.w850248

open MvPolynomial IsLocalRing

section Fractions

variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ} (T : Fin s → K) {q : MvPolynomial (Fin s) κ}

def w883634 (hq : Prime q) : Subalgebra ℚ K := {
  carrier := {x | ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hb0Aux, hx⟩ ⟨c, d, hd, hd0Aux, hy⟩
    refine ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero hb0Aux hd0Aux, ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring, add_mem' := by
    rintro x y ⟨a, b, hb, hb0Aux, hx⟩ ⟨c, d, hd, hd0Aux, hy⟩
    refine ⟨a * d + b * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero hb0Aux hd0Aux, ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' r := ⟨C (algebraMap ℚ κ r), 1, hq.not_dvd_one, by simp, by
    rw [map_one, mul_one, aeval_C, IsScalarTower.algebraMap_apply ℚ κ K]⟩ }

theorem w679541 (hq : Prime q) {x : K} :
    x ∈ w883634 T hq ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a :=
  Iff.rfl

noncomputable def w021680 (hq : Prime q) : MvPolynomial (Fin s) κ →+* w883634 T hq :=
  (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K).toRingHom.codRestrict (w883634 T hq) fun p =>
    ⟨p, 1, hq.not_dvd_one, by simp, by simp⟩

noncomputable instance (hq : Prime q) : Algebra (MvPolynomial (Fin s) κ) (w883634 T hq) := (w021680 T hq).toAlgebra

theorem w496751 (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) (hq : Prime q) :
    IsDiscreteValuationRing (w883634 T hq) ∧ ∀ I : Ideal (w883634 T hq), I.IsPrime → I ≠ ⊥ →
      algebraMap (MvPolynomial (Fin s) κ) (w883634 T hq) q ∈ I := by
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : IsLocalization.AtPrime (w883634 T hq) (Ideal.span {q}) := by
    refine ⟨fun b => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · have hb : ¬ q ∣ (b : MvPolynomial (Fin s) κ) := fun h => b.2 (Ideal.mem_span_singleton.2 h)
      have hb0Aux : aeval T (b : MvPolynomial (Fin s) κ) ≠ 0 := fun h =>
        hb (by rw [hT (h.trans (map_zero _).symm)]; exact dvd_zero q)
      exact isUnit_iff_exists_inv.2 ⟨⟨(aeval T (b : MvPolynomial (Fin s) κ))⁻¹, 1, b, hb, hb0Aux, by
        rw [map_one, inv_mul_cancel₀ hb0Aux]⟩, Subtype.ext (mul_inv_cancel₀ hb0Aux)⟩
    · obtain ⟨a, b, hb, -, h⟩ := (w679541 T hq).1 z.2
      exact ⟨(a, ⟨b, fun hm => hb (Ideal.mem_span_singleton.1 hm)⟩), Subtype.ext h⟩
    · exact ⟨1, by rw [hT (congrArg Subtype.val h)]⟩
  have : IsLocalRing (w883634 T hq) := IsLocalization.AtPrime.isLocalRing (w883634 T hq) (Ideal.span {q})
  have : IsNoetherianRing (w883634 T hq) :=
    IsLocalization.isNoetherianRing (Ideal.span {q}).primeCompl _ inferInstance
  have hmax : maximalIdeal (w883634 T hq) = Ideal.span {algebraMap (MvPolynomial (Fin s) κ) (w883634 T hq) q} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {q}) (w883634 T hq), Ideal.map_span,
      Set.image_singleton]
  have w581550 : ¬ IsField (w883634 T hq) := fun h => by
    have h0 := isField_iff_maximalIdeal_eq.1 h
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hq.ne_zero (hT ((congrArg Subtype.val h0).trans (map_zero (aeval T)).symm))
  have : IsDiscreteValuationRing (w883634 T hq) :=
    ((IsDiscreteValuationRing.TFAE (w883634 T hq) w581550).out 1 5).2
      (⟨⟨_, hmax⟩⟩ : (maximalIdeal (w883634 T hq)).IsPrincipal)
  refine ⟨inferInstance, fun I hI hI0 => ?_⟩
  rw [IsLocalRing.eq_maximalIdeal (hI.isMaximal hI0), hmax]
  exact Ideal.mem_span_singleton_self _

theorem w295069 (p : MvPolynomial (Fin s) κ) : aeval T p ∈ IntermediateField.adjoin κ (Set.range T) :=
  IntermediateField.algebra_adjoin_le_adjoin κ _
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

theorem w130129 (hq : Prime q) {x : K} (hx : x ∈ w883634 T hq) :
    x ∈ IntermediateField.adjoin κ (Set.range T) := by
  obtain ⟨a, b, -, hb0Aux, h⟩ := (w679541 T hq).1 hx
  rw [eq_div_of_mul_eq hb0Aux h]
  exact div_mem (w295069 T a) (w295069 T b)

noncomputable instance (hq : Prime q) : Algebra (w883634 T hq) (IntermediateField.adjoin κ (Set.range T)) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨x, w130129 T hq x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

instance (hq : Prime q) : IsScalarTower (w883634 T hq) (IntermediateField.adjoin κ (Set.range T)) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem w106129 (hq : Prime q) :
    IsFractionRing (w883634 T hq) (IntermediateField.adjoin κ (Set.range T)) := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by
    have hxy : (x : K) = y := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    rw [Subtype.ext hxy]⟩⟩
  · refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero y ?_
    have hy : ((y : w883634 T hq) : K) = 0 := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    exact Subtype.ext hy
  · obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases hb0Aux : aeval T b = 0
    · refine ⟨(0, 1), Subtype.ext ?_⟩
      simp [hz, hb0Aux]
    · refine ⟨(w021680 T hq a, ⟨w021680 T hq b, mem_nonZeroDivisors_of_ne_zero fun h => hb0Aux (congrArg Subtype.val h)⟩),
        Subtype.ext ?_⟩
      show (z : K) * aeval T b = aeval T a
      rw [hz, div_mul_cancel₀ _ hb0Aux]

theorem w544903 (hK : (⊤ : IntermediateField κ K).FG) (hT : IsTranscendenceBasis κ T) :
    FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := by
  obtain ⟨S, hS⟩ := hK
  have := hT.isAlgebraic_field
  have htop : IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin κ (S : Set K) := hS ▸ IntermediateField.mem_top
    exact (IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ (S : Set K)) :
      IntermediateField.adjoin κ (S : Set K) ≤
        (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)).restrictScalars κ) hx
  have hfd : FiniteDimensional (IntermediateField.adjoin κ (Set.range T))
      (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

theorem w508051 (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) {c : K}
    (hc : c ∈ IntermediateField.adjoin κ (Set.range T)) (hCNotMemAdjoin : c ∉ Algebra.adjoin κ (Set.range T)) :
    ∃ (p : MvPolynomial (Fin s) κ) (hp : Prime p), c ∉ w883634 T hp := by
  let D : Set (MvPolynomial (Fin s) κ) := {b | b ≠ 0 ∧ ∃ a : MvPolynomial (Fin s) κ, c * aeval T b = aeval T a}
  have hD : D.Nonempty := by
    obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    have hb0Aux : aeval T b ≠ 0 := fun h => hCNotMemAdjoin (by rw [hz, h, div_zero]; exact zero_mem _)
    exact ⟨b, fun h => hb0Aux (by rw [h, map_zero]), a, by rw [hz, div_mul_cancel₀ _ hb0Aux]⟩
  obtain ⟨b, ⟨hb0Aux, a, hab⟩, hminAux⟩ := wellFounded_dvdNotUnit.has_min D hD
  have hbu : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    apply hCNotMemAdjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine (AlgHom.mem_range _).2 ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hab, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  obtain ⟨p, hpi, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb0Aux
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  refine ⟨p, hp, fun hcp => ?_⟩
  obtain ⟨a', b', hb', -, hab'⟩ := (w679541 T hp).1 hcp
  have key : a * b' = a' * b := hT (by rw [map_mul, map_mul, ← hab, ← hab']; ring)
  obtain ⟨a₁, rfl⟩ : p ∣ a :=
    (hp.dvd_or_dvd (by rw [key]; exact dvd_mul_of_dvd_right hpb a')).resolve_right hb'
  obtain ⟨b₁, rfl⟩ := hpb
  have hp0 : aeval T p ≠ 0 := fun h => hp.ne_zero (hT (h.trans (map_zero _).symm))
  rw [map_mul, map_mul] at hab
  refine hminAux b₁ ⟨right_ne_zero_of_mul hb0Aux, a₁, mul_left_cancel₀ hp0 ?_⟩
    ⟨right_ne_zero_of_mul hb0Aux, p, hpi.not_isUnit, mul_comm _ _⟩
  rw [← hab]
  ring

theorem w597192 {ρ : K} (hρ : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ)
    (w586594 : IsIntegral (IntermediateField.adjoin κ (Set.range T)) ρ) :
    ∃ n, ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ Algebra.adjoin κ (Set.range T) := by
  by_contra! h
  apply hρ
  have hlift : (minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).map
      (algebraMap (IntermediateField.adjoin κ (Set.range T)) K) ∈
        Polynomial.lifts (algebraMap (Algebra.adjoin κ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic w586594).map _)
  refine ⟨f, hfm, ?_⟩
  rw [← Polynomial.eval_map, hf, Polynomial.eval_map_algebraMap, minpoly.aeval]

theorem w550017 (hq : Prime q) [IsIntegrallyClosed (w883634 T hq)] {ρ : K} {n : ℕ}
    (hc : ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ w883634 T hq) :
    ¬ IsIntegral (w883634 T hq) ρ := by
  intro h
  have := w106129 T hq
  apply hc
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (IntermediateField.adjoin κ (Set.range T)) h,
    Polynomial.coeff_map]
  exact ((minpoly (w883634 T hq) ρ).coeff n).2

end Fractions

section w875754

open IsDedekindDomain

set_option maxHeartbeats 1200000 in
theorem w850077 : w657585 := by
  classical
  intro K _ _ κ hK s T hT ρ hρ
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) := hT.1
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := w544903 T hK hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin κ (Set.range T)) K := hT.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin κ (Set.range T)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨n, hn⟩ := w597192 T hρ (Algebra.IsIntegral.isIntegral ρ)
  obtain ⟨q, hq, hcqImpl⟩ :=
    w508051 T hinj ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n).2 hn
  obtain ⟨w257657, hprime⟩ := w496751 T hinj hq
  have := w257657
  have := w106129 T hq
  have hRStrictBound : ¬ IsIntegral (w883634 T hq) ρ := w550017 T hq hcqImpl
  have : IsDedekindDomain (integralClosure (w883634 T hq) K) :=
    integralClosure.isDedekindDomain (w883634 T hq) (IntermediateField.adjoin κ (Set.range T)) K
  have : IsFractionRing (integralClosure (w883634 T hq) K) K :=
    integralClosure.isFractionRing_of_finite_extension (IntermediateField.adjoin κ (Set.range T)) K
  have : Module.Finite (w883634 T hq) (integralClosure (w883634 T hq) K) :=
    IsIntegralClosure.finite (w883634 T hq) (IntermediateField.adjoin κ (Set.range T)) K
      (integralClosure (w883634 T hq) K)
  obtain ⟨v, hvAux⟩ : ∃ v : HeightOneSpectrum (integralClosure (w883634 T hq) K), 1 < v.valuation K ρ := by
    by_contra! h
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (HeightOneSpectrum.mem_integers_of_valuation_le_one K ρ h)
    exact hRStrictBound (by rw [← hb]; exact b.2)
  have hqv : v.valuation K (aeval T q) < 1 := by
    let p := HeightOneSpectrum.under (w883634 T hq) v
    let z := algebraMap (MvPolynomial (Fin s) κ) (w883634 T hq) q
    have hm : z ∈ p.asIdeal := hprime p.asIdeal p.isPrime p.ne_bot
    let b := algebraMap (w883634 T hq) (integralClosure (w883634 T hq) K) z
    have hb : b ∈ v.asIdeal := hm
    exact (v.valuation_lt_one_iff_mem (K := K) b).2 hb
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := w883634 T hq) (M := integralClosure (w883634 T hq) K)
  refine ⟨q, v.valuation K, w883634 T hq, (integralClosure (w883634 T hq) K).restrictScalars ℚ,
    Finset.univ.image fun i => (g i : K), hq, hvAux, hqv, fun x => ?_, fun x => ?_, fun x => ?_,
    fun b hb => v.valuation_le_one ⟨b, hb⟩, fun x hx => ?_⟩
  · rw [w679541]
    constructor
    · rintro ⟨a, b, hb, -, h⟩
      exact ⟨a, b, hb, h⟩
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, fun h0 => hb (by rw [hinj (h0.trans (map_zero _).symm)]; exact dvd_zero q), h⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subalgebra.mem_restrictScalars]
    constructor
    · intro hx
      have h1 : (⟨x, hx⟩ : integralClosure (w883634 T hq) K) ∈ Submodule.span (w883634 T hq) (Set.range g) := by
        rw [hg]
        exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := (integralClosure (w883634 T hq) K).val.toLinearMap) h1
      rwa [Submodule.map_span, ← Set.range_comp] at h2
    · intro hx
      exact (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure (w883634 T hq) K))).2
        (by rintro _ ⟨i, rfl⟩; exact (g i).2) hx
  · obtain ⟨a, d, h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v x hx.le
    refine ⟨_, a.2, _, (d : integralClosure (w883634 T hq) K).2, ?_, h⟩
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun hlt => d.2 ((v.valuation_lt_one_iff_mem _).1 hlt))

end w875754

end Arithmetic.V.w850248
end

/- P.M09392 -/
/- Arithmetic2 · 把局部整性判据与前面的导子恒等式合并。 -/
section
namespace Arithmetic.V.w850248

theorem w914795 : w877112 :=
  w786089 w207820 w122785 w550607 w464224 w850077 w929561 w474531
    w300746 w125583 w523634 w985374

theorem w130639 : w866641 := w297016 w207820

theorem v985864 : Arithmetic.V.v910554 := w330053 w914795

end Arithmetic.V.w850248
end

/- P.M90862 -/
/- OfCoords · 在给定整基坐标下把数域元素写为整数向量，准备一次情形的传递。 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w962366
open NumberField Module Polynomial
open Arithmetic.modularCard (varLocalHeight logDiscr)

variable {F : Type} [Field F] [NumberField F]

def w430494 {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem w792267 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    w430494 θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def w489593 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem w512511 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ w489593 y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold w489593
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem w903329 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : intHt n ≤ E := by
  have := w850587 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (bGt : w291650)
include bGt

theorem w571427 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : varLocalHeight x ≤ varLocalHeight ((w : 𝓞 F) * x) := by
  have h0 := valueNonneg_7 bGt ((w : 𝓞 F) * x)
  rw [w763320 bGt x h0]
  intro σ
  have h1 := (w763320 bGt ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem w032456 {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : varLocalHeight (w430494 θ m i) ≤ E + d * varLocalHeight θ + d := by
  rw [w792267]
  have hValuePos_26 := valueNonneg_7 bGt θ
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)), varLocalHeight (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * varLocalHeight θ := by
    intro a _
    have h1 := w102211 bGt (m (i, a)) (θ ^ (a : ℕ))
    have h2 := w903329 hE (hm a)
    have h3 := w200685 bGt θ a
    have h4 : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) hValuePos_26
    linarith
  have hnn : 0 ≤ E + d * varLocalHeight θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hValuePos_26
    linarith
  have h := w119883 bGt Finset.univ _ hnn htermA
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem w331432 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumFieldPolyRankNullData F d θ f Δ co) (a : ℕ) : varLocalHeight (w478021 f θ a) ≤ (d + 1) * primitiveElementConstant d * logDiscr F + d := by
  unfold w478021
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hθ : varLocalHeight θ ≤ primitiveElementConstant d * logDiscr F := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have htermA : ∀ i ∈ Finset.range (f.natDegree - a),
      varLocalHeight (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * primitiveElementConstant d * logDiscr F := by
    intro i hi
    rw [Finset.mem_range, hT.hNatDegreeEqD] at hi
    have h1 := w102211 bGt (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : intHt (f.coeff (a + 1 + i)) ≤ primitiveElementConstant d * logDiscr F := hT.hCoeffLePrimitiveElementConstant (a + 1 + i)
    have h3 := w200685 bGt θ i
    have h4 : (i : ℝ) * varLocalHeight θ ≤ d * (primitiveElementConstant d * logDiscr F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ hValuePos_26 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * logDiscr F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := w119883 bGt _ _ hnn htermA
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.hNatDegreeEqD]; exact_mod_cast Nat.sub_le d a
  linarith

theorem w278058 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumFieldPolyRankNullData F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, varLocalHeight (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w)
    (finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    submoduleMatrix.Core.w473657 ((w489593 y w).comap (w430494 (d := d) θ)) w B := by
  classical
  intro l hl hdivAux
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hθ : varLocalHeight θ ≤ primitiveElementConstant d * logDiscr F := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have integerAux_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hvan : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (w489593 y w).comap (w430494 (d := d) θ) := by
      rw [AddSubgroup.mem_comap, w512511]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [w792267, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have hRangeNotMem := hdivAux _ hmem
    apply Int.eq_zero_of_abs_lt_dvd hRangeNotMem
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
      intro p
      refine (expBound_31 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : intHt (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ varLocalHeight (θ ^ (j : ℕ) * y p.1) + primitiveElementConstant d * logDiscr F :=
        hT.hLogBound_22 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := w137327 bGt (θ ^ (j : ℕ)) (y p.1)
      have h3 := w200685 bGt θ j
      have h4 : (j : ℝ) * varLocalHeight θ ≤ d * (primitiveElementConstant d * logDiscr F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ hValuePos_26 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨w022392, hNeA⟩ := w367354 hT y l hvan
  by_contra hAlgNeZero
  apply hNeA hAlgNeZero
  apply hrel _ _ w022392
  intro i
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight (l (i, a) • w478021 f θ a) ≤ Real.log B + ((d + 1) * primitiveElementConstant d * logDiscr F + d) := by
    intro a _
    have h1 := w102211 bGt (l (i, a)) (w478021 f θ a)
    have h2 : intHt (l (i, a)) ≤ Real.log B := w850587 integerAux_17 (by exact_mod_cast hl (i, a))
    have h3 := w331432 bGt hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * primitiveElementConstant d * logDiscr F + d) := by
    have h1 := Real.log_nonneg integerAux_17
    have h2 : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * logDiscr F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := w119883 bGt Finset.univ _ hnn htermA
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem w693691 {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (hvAux : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => w430494 θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hMvPolyEq_23 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [hMvPolyEq_23, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr hvAux
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have w330226 : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have w853819 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [w330226]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, hspanA]
    intro z _
    exact w853819 z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have w382661 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp w382661
  have w821403 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have w841431 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => w430494 θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, w792267, map_sum,
      map_pow, r, hMvPolyEq_23, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply w821403.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => w430494 θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, w841431] at h1
  exact h1

theorem w967700 (bGt : w291650) (indep : submoduleMatrix.Core.w198181)
    (residue : w210387) : w650853 := by
  intro d μ _ _
  classical
  obtain ⟨w230289, w050874⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hcomapA
  set w087687 : ℝ := max w230289 0 with w061572
  refine ⟨C1 + d * K + 3 * M + 2 * d + w087687 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + w087687 + 3 with hC
  set D : ℝ := logDiscr F with den12
  have hD : 1 ≤ D := oneBound_5 bGt
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0Aux : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w854885 : 0 ≤ w087687 := le_max_right _ _
  have w300612 : w230289 ≤ w087687 := le_max_left _ _
  have w881256 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hcomapA]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have w786837 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have w272381 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + w087687 * D + 3 * D := by rw [hC]; ring
  have w682920 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hM0Aux hD
  have w811978 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hd0Aux hD
  have w118070 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hd0Aux hK0) (by linarith)
  have w453467 : w230289 * D ≤ w087687 * D := mul_le_mul_of_nonneg_right w300612 (by linarith)
  have w271370 : 0 ≤ w087687 * D := mul_nonneg w854885 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hY0Aux : 0 ≤ Y := (valueNonneg_7 bGt (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have w447218 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have w725344 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have w815067 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rwa [Int.cast_natCast, w154764 hw1] at this
  have hLogNonneg : 0 ≤ Real.log w := Real.log_nonneg w447218
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBdefA
  rcases Nat.eq_zero_or_pos B with hB0 | w633376
  ·
    have loc62 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hbiAux : b = i
        · simp [hbiAux]
        · simp [hbiAux, Matrix.diagonal_apply_ne _ hbiAux]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hbiAux : b = i
        · rw [if_pos hbiAux, zero_mul, zero_add, mul_one, w815067]
          linarith
        · rw [if_neg hbiAux, zero_mul, zero_add, mul_zero, w214858 bGt]
          linarith
      · rw [w214858 bGt]
        linarith
      · by_cases hbiAux : b = i
        · rw [if_pos hbiAux, w915336 bGt]
          linarith
        · rw [if_neg hbiAux, w214858 bGt]
          linarith
  have hB1 : 1 ≤ B := w633376
  have integerAux_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have w896707 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have w120725 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have w837082 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr w896707
  obtain ⟨θ, f, Δ, co, hT⟩ := w554632 F d hd
  have hθ : varLocalHeight θ ≤ K * D := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 w896707 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := w725344
  have w654747 := w278058 bGt hT y w B hB1 hY hsize finsuppSingle_53 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (w489593 y w).comap (w430494 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, w512511]
    refine ⟨0, w430494 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, w792267, w792267, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, w973153, hdetAux, w144868⟩ := indep (μ × Fin d) ((w489593 y w).comap (w430494 (d := d) θ)) w B
    (by omega) (by omega) hU w654747
  rw [← hM] at w144868
  obtain ⟨e, he⟩ := w693691 hind hd v hdetAux
  have w787427 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = w430494 θ (v (e k)) i := by
    intro k
    have := w973153 (e k)
    rwa [AddSubgroup.mem_comap, w512511] at this
  choose P U hP using w787427
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ varLocalHeight t ≤ intHt (w : ℤ) + w230289 * D :=
    fun k => w050874 F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T w334259 w764600 using hres
  choose Q hQ using w334259
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have w357609 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (w144868 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have e3A : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have w899229 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have w833991 := mul_le_mul_of_nonneg_right w899229 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have h6Aux : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hM0Aux h5
      have h8Aux : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right e3A h8Aux
      have e4 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have e5 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [e5]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [w725344]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have w786434 : ∀ k i, varLocalHeight (w430494 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hE0 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := w032456 bGt θ (v (e k)) i hE0 (fun a => w357609 k (i, a))
    have h2 : (d : ℝ) * varLocalHeight θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hd0Aux
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have w841431 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => w430494 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [w841431]
    exact he
  · intro k i
    have cofNorm : varLocalHeight (T k) ≤ Real.log w + w230289 * D := by
      have := w764600 k
      rwa [w154764 hw1] at this
    have w083031 : varLocalHeight (T k * y i) ≤ Real.log w + w230289 * D + Y := by
      linarith [w137327 bGt (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := w571427 bGt hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := w608365 bGt (w430494 θ (v (e k)) i) (-(T k * y i))
      rw [houseCanonicalEmbeddingEq bGt] at h1
      have h2 := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (varLocalHeight (w430494 θ (v (e k)) i)) (varLocalHeight (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) := max_le_max h2 w083031
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end Arithmetic.V.v801307.w962366

namespace Arithmetic.V.v801307
open w962366

theorem w191250 : w504554 := fun bGt indep =>
  ⟨w687048 bGt, w967700 bGt indep (w687048 bGt)⟩

end Arithmetic.V.v801307
end
end

/- P.M16095 -/
/- IndepPowBound · 放大次数参数，使独立性与幂界同时适用于转移后的数据。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open NumberField Module Arithmetic.V.v801307 Arithmetic.V.v801307.w962366
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem w759716 {G : ℕ → ℕ} (hG : ValH G) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[j] x ≤ (G^[j] x + 2) ^ (G^[j] x + 2) :=
      (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    exact ih.trans (h1.trans (hG.2 _))

private theorem w794003 {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : (n + 2) ^ 2 ≤ G n :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 n)
  have h2 : 3 * (n + 1) ≤ G n + 2 := by nlinarith
  have h3 : (G n + 2) ^ 4 ≤ G (G n) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans (hG.2 (G n))
  have h4 : G (G n) ≤ G^[99] n := by
    rw [show 99 = 97 + 2 from rfl, Function.iterate_add_apply]
    exact w759716 hG 97 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ (G n + 2) ^ 4 := Nat.pow_le_pow_left h2 4
    _ ≤ G' n := h3.trans (h4.trans (h.2 n))

private theorem w747217 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      varLocalHeight y ≤ intHt m + (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) * logDiscr F := by
  have bGt := w692435
  obtain ⟨θ, f, Δ, co, hT⟩ := w554632 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intHt Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have w892405 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a  %  (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a  %  (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have w647932 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := w249476 bGt y w647932
  rw [hd, arithmeticEqLog bGt] at h1
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a  %  (Δ * m)) • θ ^ (a : ℕ)) ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    intro a _
    have r1 := w102211 bGt (co x a  %  (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intHt (co x a  %  (Δ * m)) ≤ intHt (Δ * m) := by
      apply w089074
      have hn := Int.emod_nonneg (co x a) w892405
      have hl := Int.emod_lt (co x a) w892405
      have : |co x a  %  (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := w200685 bGt θ a
    have hbdaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    have := valNonneg15 Δ; have := valNonneg15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := w119883 bGt Finset.univ _ hB htermA
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Aux : ((d : ℝ) - 1) * intHt Δ ≤ d * intHt Δ := by nlinarith [valNonneg15 Δ]
  have w041014 : (d : ℝ) * intHt Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have w644369 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have w811978 : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem w125955 (d : ℕ) :
    2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [primitiveElementConstant]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]

private theorem w883609 {G G' : ℕ → ℕ} (h : Lift G G') : w973198 G' := by
  intro F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := w747217 _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ logDiscr F := zero_le_one.trans (oneBound_5 w692435)
  have h1 := w125955 (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast w794003 h (finrank ℚ F)
  gcongr
  exact h1.trans h2

private theorem w509487 (d k : ℕ) :
    ((d : ℝ) + 1) * (primitiveElementConstant d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d * (primitiveElementConstant d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) 0 + 3 ≤ 81 * (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [primitiveElementConstant]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem w922721 (indep : submoduleMatrix.Core.w198181) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
          varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w := by
  classical
  have bGt := w692435
  set w230289 : ℝ := 2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d with w465725
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hcomapA
  set w087687 : ℝ := max w230289 0 with w061572
  refine ⟨C1 + d * K + 3 * M + 2 * d + w087687 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [hcomapA, hMk]
    exact w509487 d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + w087687 + 3 with hC
  set D : ℝ := logDiscr F with den12
  have hD : 1 ≤ D := oneBound_5 bGt
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0Aux : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w854885 : 0 ≤ w087687 := le_max_right _ _
  have w300612 : w230289 ≤ w087687 := le_max_left _ _
  have w881256 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hcomapA]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have w786837 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have w272381 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + w087687 * D + 3 * D := by
    rw [hC]; ring
  have w682920 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hM0Aux hD
  have w811978 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hd0Aux hD
  have w118070 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hd0Aux hK0) (by linarith)
  have w453467 : w230289 * D ≤ w087687 * D := mul_le_mul_of_nonneg_right w300612 (by linarith)
  have w271370 : 0 ≤ w087687 * D := mul_nonneg w854885 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hY0Aux : 0 ≤ Y := (valueNonneg_7 bGt (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have w447218 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have w725344 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have w815067 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rwa [Int.cast_natCast, w154764 hw1] at this
  have hLogNonneg : 0 ≤ Real.log w := Real.log_nonneg w447218
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBdefA
  rcases Nat.eq_zero_or_pos B with hB0 | w633376
  ·
    have loc62 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hbiAux : b = i
        · simp [hbiAux]
        · simp [hbiAux]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hbiAux : b = i
        · rw [ite_eq_left hbiAux, zero_mul, zero_add, mul_one, w815067]
          linarith
        · rw [ite_eq_right hbiAux, zero_mul, zero_add, mul_zero, w214858 bGt]
          linarith
      · rw [w214858 bGt]
        linarith
      · by_cases hbiAux : b = i
        · rw [ite_eq_left hbiAux, w915336 bGt]
          linarith
        · rw [ite_eq_right hbiAux, w214858 bGt]
          linarith
  have hB1 : 1 ≤ B := w633376
  have integerAux_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have w896707 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have w120725 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have w837082 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr w896707
  obtain ⟨θ, f, Δ, co, hT⟩ := w554632 F d hd
  have hθ : varLocalHeight θ ≤ K * D := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 w896707 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := w725344
  have w654747 := w278058 bGt hT y w B hB1 hY hsize finsuppSingle_53 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (w489593 y w).comap (w430494 (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, w512511]
    refine ⟨0, w430494 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, w792267, w792267, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, w973153, hdetAux, w144868⟩ :=
    indep (μ × Fin d) ((w489593 y w).comap (w430494 (d := d) θ)) w B
    (by omega) (by omega) hU w654747
  rw [← hM] at w144868
  obtain ⟨e, he⟩ := w693691 hind hd v hdetAux
  have w787427 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = w430494 θ (v (e k)) i := by
    intro k
    have := w973153 (e k)
    rwa [AddSubgroup.mem_comap, w512511] at this
  choose P U hP using w787427
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ varLocalHeight t ≤ intHt (w : ℤ) + w230289 * D :=
    fun k => w747217 d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T w334259 w764600 using hres
  choose Q hQ using w334259
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have w357609 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (w144868 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have e3A : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have w899229 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have w833991 := mul_le_mul_of_nonneg_right w899229 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have h6Aux : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hM0Aux h5
      have h8Aux : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right e3A h8Aux
      have e4 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have e5 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [e5]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [w725344]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have w786434 : ∀ k i, varLocalHeight (w430494 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hE0 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := w032456 bGt θ (v (e k)) i hE0 (fun a => w357609 k (i, a))
    have h2 : (d : ℝ) * varLocalHeight θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hd0Aux
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have w841431 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => w430494 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [w841431]
    exact he
  · intro k i
    have cofNorm : varLocalHeight (T k) ≤ Real.log w + w230289 * D := by
      have := w764600 k
      rwa [w154764 hw1] at this
    have w083031 : varLocalHeight (T k * y i) ≤ Real.log w + w230289 * D + Y := by
      linarith [w137327 bGt (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := w571427 bGt hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = w430494 θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := w608365 bGt (w430494 θ (v (e k)) i) (-(T k * y i))
      rw [houseCanonicalEmbeddingEq bGt] at h1
      have h2 := w786434 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (varLocalHeight (w430494 θ (v (e k)) i)) (varLocalHeight (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) := max_le_max h2 w083031
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + w230289 * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

theorem w037588 : w559380 := fun indep _ _ h =>
  ⟨w883609 h, fun d μ _ _ => by
    obtain ⟨C, hC, hP⟩ := w922721 indep d μ
    exact ⟨C, hC.trans (by exact_mod_cast w794003 h _), hP⟩⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M67862 -/
/- PNeTotalDegree · 在特征 p 下使用截断 Witt 坐标并比较总次数，完成多项式消元。 -/
section
noncomputable section
namespace Arithmetic.V.v621234.Affine
open APF.PPM.WCP MvPolynomial Arithmetic.V.v621234.w731818
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def w893768 : Pt p (Option (Fin s)) (MatCoeffCarrier K n (Fin s)) := fun o => o.elim 1 (aevalId p _ K)

variable (K s n) in
abbrev w917687 : Type := psIdl (MatCoeffCarrier K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev w063802 : WVD.MulSubgroups (w917687 K s n) := WVD.mvP14 _ fun v => -w731818.w724118 p v

variable (p K s n) in
abbrev w541269 : WVD.MulSubgroups (w917687 K s n) :=
  w731818.w739323 K (w731818.w724118 p) fun v : inrE (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else w731818.w724118 p v

variable (K s) in
def pNeTotalDegree : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X

theorem w854765 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v => -w731818.w724118 p v) a = -Finsupp.weight (w731818.w724118 p) a := by
  have h := finsuppEq_19 (-1) (w731818.w724118 p) a
  simp only [neg_one_mul] at h
  exact h

theorem w858541 (f : w917687 K s n) : f ∈ (w063802 p K s n).F 0 := by
  refine WVD.mvPIffSupp.2 fun a _ => ?_
  rw [w854765]
  linarith [w415493 (p := p) a]

theorem w259210 {f : w917687 K s n} {x : ℤ} (hf : f ∈ (w063802 p K s n).F x)
    {a : ProjH fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (w731818.w724118 p) a := by
  have h1 := WVD.mvPIffSupp.1 hf a ha
  rw [w854765] at h1
  linarith

theorem w799128 (c : K) : algebraMap K (w917687 K s n) c ∈ (w063802 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WVD.mvPMem _ _

theorem w882304 (c : K) : algebraMap K (w917687 K s n) c ∈ (w541269 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact w731818.w890533 (WVD.mvPMem _ _)

theorem w049111 (o : Option (Fin s)) (m : ℕ) :
    WVD.AnalyticAtH (w063802 p K s n) (-1) m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) o) :=
  univGt _ o m fun v _ => by
    rw [neg_one_mul]
    exact WVD.mvPMem2 _ v

theorem w233886 (m : ℕ) :
    WVD.AnalyticAtH (w541269 p K s n) 0 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) none) :=
  univGt _ none m fun v hvAux => by
    have h := w731818.w300543 (K := K) (wz := w731818.w724118 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else w731818.w724118 p v) v
    simp only [hvAux, if_true] at h
    rw [zero_mul]
    exact h

theorem w690709 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (w541269 p K s n) 1 m (aevalId p (fun _ : Option (Fin s) => n) (MatCoeffCarrier K n (Fin s)) (some l)) :=
  univGt _ (some l) m fun v hvAux => by
    have h := w731818.w300543 (K := K) (wz := w731818.w724118 (dep := fun _ : Fin s => n) p)
      (ws := fun v : inrE (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else w731818.w724118 p v) v
    simp only [hvAux, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem w299060 (w : WittVector p (MatCoeffCarrier K n (Fin s))) (m : ℕ) :
    WVD.AnalyticAtH (w063802 p K s n) 0 m (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* w917687 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _

theorem w485495 (l : Fin s) (m : ℕ) :
    WVD.AnalyticAtH (w541269 p K s n) 1 m
      (WittVector.map (C : MatCoeffCarrier K n (Fin s) →+* w917687 K s n) (aevalId p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine w731818.w890533 ?_
  by_cases hj : j < n
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact WVD.mvPMem2 (w731818.w724118 p) _
  · have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _

theorem w678514 (hn : 0 < n) {A : MatCoeffCarrier K n (Option (Fin s))} {c : ℕ} (hA : A ∈ smDep p _ K 1 c) :
    ev K _ (w893768 p K s n) A ∈ smDep p _ K 1 c := by
  refine w420796 hn ?_ le_rfl
  unfold ev
  refine WVD.MulSubgroups.mvPLeSupp _ (WVD.monotoneMvP _) (fun a => ?_) (w731818.w724118 p) _ _ A (fun v _ => ?_)
    fun a ha => w463160 hn (depIffSupp.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (MatCoeffCarrier K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WVD.monotoneMvP _ (by simp [w731818.w724118]) (WVD.mvP14 K (w731818.w724118 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (aevalId p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aevalId p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
      rw [hc]
      exact WVD.mvPMem2 (w731818.w724118 p) _

theorem w182512 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (w893768 p K s n) (grpOver p (fun _ : Option (Fin s) => n) K f) =
      grpOver p (fun _ : Fin s => n) K (pNeTotalDegree K s f) := by
  have h : (ev K _ (w893768 p K s n)).comp (grpOver p (fun _ : Option (Fin s) => n) K) =
      (grpOver p (fun _ : Fin s => n) K).comp (pNeTotalDegree K s) := by
    refine algHom_ext fun o => ?_
    have hvAux : (aevalId p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (FinsuppWt.numEqOne (fun _ => hn) o) := by
      rw [← FinsuppWt.aevalIdEqZero (p := p) (A := K) (FinsuppWt.numEqOne (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, grpOver, aeval_X, map_pow, hvAux, depEqCoeff]
    cases o with
    | none => simp [FinsuppWt.numEqOne, w893768, pNeTotalDegree]
    | some l => simp [FinsuppWt.numEqOne, w893768, pNeTotalDegree, grpOver]
  exact DFunLike.congr_fun h f

theorem w785507 (f : MvPolynomial (Option (Fin s)) K) :
    pNeTotalDegree K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : pNeTotalDegree K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [pNeTotalDegree, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem w840077 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (pNeTotalDegree K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [w785507, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem w585934 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem w047917 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    pNeTotalDegree K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (pNeTotalDegree K s f).coeff a.some = 0 := by simp [hz]
  rw [w840077] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNeA
    have h1 := hf hNeA
    have h2 := hf ha
    rw [← hae, w585934] at h2
    rw [w585934] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem w834474 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (pNeTotalDegree K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [w840077] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [w585934] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

set_option maxHeartbeats 1000000 in
theorem w420143 {k N : ℕ} (hN : 0 < N) {Q : MatCoeffCarrier K n (Fin s)} {Qs : MatCoeffCarrier K n (Option (Fin s))}
    (hclAux : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : ProjH fun _ : Option (Fin s) => n) (hI : Finsupp.weight (w731818.w724118 p) I < N) :
    ∃ (t : Finset (ProjH fun _ : Fin s => n)) (c : (ProjH fun _ : Fin s => n) → MatCoeffCarrier K n (Fin s)),
      ev K _ (w893768 p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (w731818.w724118 p) J ≤ Finsupp.weight (w731818.w724118 p) I ∧
        c J ∈ (WVD.mvP14 K (w731818.w724118 p)).F (Finsupp.weight (w731818.w724118 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (w917687 K s n), e = aevalId p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (w917687 K s n), z = Pt.map C (aevalId p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (w917687 K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (w917687 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (w917687 K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, hptAux⟩ : ∃ pt : Pt p (Option (Fin s)) (w917687 K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (w063802 p K s n).F := WVD.monotoneMvP _
  have he1 : ∀ o, WVD.AnalyticAtH (w063802 p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact w049111 o _
  have hz0Aux : ∀ j, WVD.AnalyticAtH (w063802 p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact w299060 _ _
  have w938469 : WVD.AnalyticAtH (w541269 p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact w233886 _
  have w039821 : ∀ j, WVD.AnalyticAtH (w541269 p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact w690709 j _
  have hzJ : ∀ j, WVD.AnalyticAtH (w541269 p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact w485495 j _
  have hu1 : WVD.AnalyticAtH (w063802 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WVD.AnalyticAtH.mprA fun i _ => WVD.AnalyticAtH.mono m1 ((he1 none).exAlgClos.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WVD.AnalyticAtH (w063802 p K s n) 0 (n - 1) u := by
    have h := (WVD.AnalyticAtH.ackMem (Φ := w063802 p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (w917687 K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have w556180 : WVD.AnalyticAtH (w541269 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WVD.AnalyticAtH.mprA fun i _ => (w938469.exAlgClos.pow i).ofeqA (mul_zero _)
  have hxJ : WVD.AnalyticAtH (w541269 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WVD.AnalyticAtH.ackMem (Φ := w541269 p K s n) (m := n - 1)).add w938469
  have hOneBd22 : ∀ j, WVD.AnalyticAtH (w063802 p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0Aux j).mul hu1).ofeqA (by norm_num)).add (((he1 (some j)).mul hu0).ofeqA (by norm_num))
  have w954744 : ∀ j, WVD.AnalyticAtH (w541269 p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (w039821 j)).mul w556180).ofeqA (add_zero _)).add (hzJ j).exAlgClos
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (w917687 K s n), d = Pt.map C (w893768 p K s n) + e - pt :=
    ⟨_, rfl⟩
  have w084702 : ∀ o, WVD.AnalyticAtH (w063802 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hptAux, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map, w893768, map_one]
        ring
      rw [h0]
      exact WVD.AnalyticAtH.aevalIff
    | some j =>
      have w004750 : Pt.map C (w893768 p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hptAux, Pi.sub_apply, Pi.add_apply, Option.elim_some, w004750, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0Aux j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).exAlgClos.pow (M + 1))).ofeqA
        (by push_cast; ring)
  have h1 : ev K _ (w893768 p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (w893768 p K s n) + e := by rw [hd]; abel
    rw [hs, he, dep17]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (isRelBind p _ K Qs).support ⊆ insert 0 (isRelBind p _ K Qs).support := Finset.subset_insert _ _
    have h10Aux : ev K _ d (monomial (0 : ProjH fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [eval10 pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, depEqOne,
      Module.End.one_apply, h10Aux, mul_one]
    have hmem : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (w063802 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJA => ?_
      have hm := depMemFinsupp (w063802 p K s n) m1 w799128 w084702 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (w731818.w724118 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := w092448 (p := p) (Finset.ne_of_mem_erase hJA)
        nlinarith
      have h := (w063802 p K s n).mul (w858541 (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hz0Aux : (∑ J ∈ (insert 0 (isRelBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hNeA
      have := w259210 hmem (mem_support_iff.2 hNeA)
      push_cast at this hI
      omega
    rw [hz0Aux, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (isRelBind p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [eval10 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, w850502, depEqQ]
  refine ⟨(isRelBind p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hptAux, hclAux, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have w422429 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (w541269 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (w541269 p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WVD.MulSubgroups.pow _ (WVD.MulSubgroups.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have w771924 := depMemFinsupp (w541269 p K s n) w731818.w405972 w882304 w954744 J
    have w653040 := depMemFinsupp (w063802 p K s n) m1 w799128 hOneBd22 J
    have w036316 := (w541269 p K s n).mul w422429 w771924
    have w697741 := (w063802 p K s n).mul (w858541 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) w653040
    refine ⟨?_, ?_⟩
    · have := w259210 w697741 (mem_support_iff.2 hc)
      linarith
    · have hc' := w036316 I
      refine WVD.monotoneMvP _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : inrE (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else w731818.w724118 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [w731818.w724118, nsmul_eq_mul] <;> positivity
      linarith

end affine

end Arithmetic.V.v621234.Affine

namespace Arithmetic.V.v621234
open APF.PPM.WCP MvPolynomial Arithmetic.V.v621234.w731818 Arithmetic.V.v621234.Affine
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier)

theorem w047151 : w932006 := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q hAevalGtElim realAux_53 => ?_⟩
  classical
  obtain ⟨Qs, w442760, hclAux⟩ := clear p K (Fin s) n k Q hn realAux_53
  have w901466 : ev K _ (w893768 p K s n) Qs = Q := by
    have h1 := hclAux (MatCoeffCarrier K n (Fin s)) 1 (aevalId p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have w601673 : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← w901466, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringAux_116⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) w601673 w442760 le_rfl
  have hspanA := rMemSm w442760 (grpDep (fun _ => hn) hhom) valuationSubringAux_116
  obtain ⟨G, hG⟩ : ∃ G : Set (MatCoeffCarrier K n (Fin s)), G = {x | ∃ J : ProjH fun _ : Fin s => n,
      idlEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : ProjH fun _ : Option (Fin s) => n, idlEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ smDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (w893768 p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : idlEqP p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := w463160 (p := p) hn hI'
    obtain ⟨t, c, hexpAux, hc⟩ := w420143 (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) hclAux I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpAux, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ smDep p _ K 1 (κ : ℝ) := depIffSupp.2 fun a ha => (depIffSupp.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : c J ∈ smDep p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := w420796 hn hcF (hJI.trans hw)
    have h2 := mulDep h1 (w678514 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (w601685 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (w893768 p K s n) A, depIffSupp.2 fun a ha => (depIffSupp.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (w893768 p K s n) (grpOver p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (w893768 p K s n)).toLinearMap)).2 ?_ hspanA
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [w182512 hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjH fun _ : Fin s => n, idlEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatCoeffCarrier K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J hJA A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, pNeTotalDegree K s h, w047917 hhom listHeightLog,
    (w834474 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJA i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end Arithmetic.V.v621234
end
end

/- P.M10649 -/
/- Indep · 保持代数无关条件，控制辅助关系的系数及其对数高度。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open AbcStatement NumberField MvPolynomial Arithmetic.V.w618655 Arithmetic.V.MatrixLinearIndependentCondition Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD

namespace w626318

theorem w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : BddDegA g p) (hg : g ≤ g') :
    BddDegA g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hb hg, he⟩

theorem w002415 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  simp [support_one, Nat.one_le_two_pow]

theorem w371948 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (hp : BddDegA g p) {F : Type} [Field F]
    [NumberField F] (w : InfinitePlace F) (ξ : σ → F) (hξ : ∀ j, w (ξ j) ≤ 1) : w (aeval ξ p) ≤ (2 ^ g : ℕ) := by
  have htermA : ∀ v, w (aeval ξ (monomial v (p.coeff v))) ≤ ((p.coeff v).natAbs : ℝ) := by
    intro v
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, w823990]
    have h1 : w (v.prod fun n e => ξ n ^ e) ≤ 1 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun n _ => by
        rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ n)
    calc |((p.coeff v : ℤ) : ℝ)| * w (v.prod fun n e => ξ n ^ e) ≤ |((p.coeff v : ℤ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = ((p.coeff v).natAbs : ℝ) := by rw [mul_one, Nat.cast_natAbs, Int.cast_abs]
  calc w (aeval ξ p) = w (∑ v ∈ p.support, aeval ξ (monomial v (p.coeff v))) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
    _ ≤ ∑ v ∈ p.support, w (aeval ξ (monomial v (p.coeff v))) := w.1.sum_le _ _
    _ ≤ ∑ v ∈ p.support, ((p.coeff v).natAbs : ℝ) := Finset.sum_le_sum fun v _ => htermA v
    _ ≤ (2 ^ g : ℕ) := by rw [← Nat.cast_sum]; exact_mod_cast hp.2

abbrev w328027 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : w198150 :=
  { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h }

theorem w308219 (P : Pair) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : w806722 P 0 p = aeval P.x p := by
  simp only [w806722, P.x_zero, div_one]

theorem w430738 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : MatrixLinearIndependentCondition.v748001 P m k f) :
    ∃ t, C.chartA t = 0 ∧ aeval P.x (C.s t) ≠ 0 := by
  by_contra h
  push Not at h
  have hp := C.partition 0
  rw [Finset.sum_eq_zero] at hp
  · exact (Nat.cast_ne_zero.2 C.den_pos.ne') hp.symm
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [w308219, map_mul, h t ht.2, mul_zero]

theorem w044544 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : MatrixLinearIndependentCondition.v748001 P m k f) {t : Fin C.msLeVolume}
    (ht : C.chartA t = 0) (hs : aeval P.x (C.s t) ≠ 0) (i : Fin N) :
    f i = (aeval P.x (C.s t))⁻¹ * ∑ a, aeval P.x (C.c t i a) * ∏ l, P.w965591 (C.u t a l) := by
  have he := C.expand t i
  simp only [ht, w308219, P.x_zero, one_pow, div_one] at he
  rw [← he, inv_mul_cancel_left₀ hs]

theorem w293542 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) :
    ∑ a, v a = (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K)).det + -1 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem matEqAdd12 {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) (a b : ι) :
    (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K) : Matrix ι ι K) a b =
      ((if a = b then 1 else 0 : ℤ) : K) + v a := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
  split_ifs <;> simp

theorem w842941 {μ K : Type} [Fintype μ] [DecidableEq μ] [Field K] (c : K) (J : μ → K) :
    c * ∏ l, J l = (Matrix.diagonal fun o : Option μ => o.elim c J).det := by
  rw [Matrix.det_diagonal, Fintype.prod_option]
  rfl


theorem rkLeNcard {M N p t m n g B : ℕ} (hM : M ≤ g) (hN : N ≤ g) (hp : p ≤ g) (ht : t ≤ g) (hm : m ≤ g)
    (hn : n ≤ g + 1) (hB : g + 2 ≤ B) (frameA8 : 4 ≤ B) :
    M + 1 + (M + 1) + (N + 2 + (p * (t * m) + p * (t * m) + (p * (t * (m * n)) + p * (t * (m * n))))) ≤
      B ^ 6 := by
  have h1 : p * (t * m) ≤ B * B * B := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : p * (t * (m * n)) ≤ B * B * B * B := by
    rw [show p * (t * (m * n)) = p * (t * m) * n by ring]; exact Nat.mul_le_mul h1 (by omega)
  have h3 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : B ≤ B * B * B * B := by nlinarith
  have h5 : 8 * (B * B * B * B) ≤ B ^ 6 := by
    have : 8 ≤ B * B := by nlinarith
    calc 8 * (B * B * B * B) ≤ B * B * (B * B * B * B) := Nat.mul_le_mul_right _ this
      _ = B ^ 6 := by ring
  omega

theorem finsuppLeCard {x d p t g B : ℕ} (hx : x ≤ B * B * B) (hd : d ≤ B) (hp : p ≤ B) (ht : t ≤ B) (hg : 2 ^ g ≤ B)
    (frameA8 : 4 ≤ B) : x + d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B ^ 6 := by
  have h1 : p * t * 2 ^ g * 2 ^ g ≤ B * B * B * B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp ht) hg) hg
  have h2 : d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B * (B * B * B * B + 1) := Nat.mul_le_mul hd (by omega)
  have e : B ^ 6 = B * (B * B * B * B * B) := by ring
  have h3 : B * B * B ≤ B * B * B * B * B :=
    calc B * B * B = B * B * B * 1 := (mul_one _).symm
      _ ≤ B * B * B * (B * B) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = B * B * B * B * B := by ring
  have h4 : B ≤ B * B * B * B * B := by nlinarith
  have h5 : 4 * (B * B * B * B * B) ≤ B * (B * B * B * B * B) := Nat.mul_le_mul_right _ frameA8
  have h6Aux : B * (B * B * B * B + 1) = B * B * B * B * B + B := by ring
  rw [e]
  omega

theorem powBd493 {G : ℕ → ℕ} (hG : ValH G) {B : ℕ} (frameA8 : 4 ≤ B) : B ^ 6 ≤ G B :=
  calc B ^ 6 ≤ B ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ G B := hG.2 B

end w626318

open w626318 in
theorem w528527 : w805485 := by
  classical
  intro G G' hL hS g P T m k N f C hf hP hD hC
  obtain ⟨w571516, w890316, -, -, -, -, -, w188932, -⟩ := hS
  obtain ⟨w864562, hGG'⟩ := hL
  have hle : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (w864562.2 b)
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij =>
    Monotone.monotone_iterate_of_le_map w864562.1 (hle g) hij
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hB : (g + 2) ^ (g + 2) ≤ G g := w864562.2 g
  have hB2 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans hB
  have frameA8 : 4 ≤ G g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hBg : 2 ^ g ≤ G g :=
    ((Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) g).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hB
  have hg2 : ∀ {i}, 1 ≤ i → g + 2 ≤ G^[i] g := fun hi => hB2.trans (hmono hi)
  have htop : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99)).trans (hGG' g)
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := w328027 P T hind
  have hx : ∀ b, w854558 g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, w854558 (G^[i] g) (P.x ∘ T) a → i ≤ j → w854558 (G^[j] g) (P.x ∘ T) a :=
    fun h hij => w968506 h (hmono hij)
  have hx0 : ∀ i, w854558 (G^[i] g) (P.x ∘ T) (P.x 0) := fun i => up (i := 0) (hx 0) (Nat.zero_le i)
  have add : ∀ {i} {a b : P.K}, w854558 (G^[i] g) (P.x ∘ T) a → w854558 (G^[i] g) (P.x ∘ T) b →
      w854558 (G^[i + 1] g) (P.x ∘ T) (a + b) := fun ha hb => by rw [← hs]; exact (w571516 E _ _ _ ha hb).1
  have mul : ∀ {i} {a b : P.K}, w854558 (G^[i] g) (P.x ∘ T) a → w854558 (G^[i] g) (P.x ∘ T) b →
      w854558 (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by rw [← hs]; exact (w571516 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, w854558 (G^[i] g) (P.x ∘ T) a → w854558 (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (w571516 E _ _ _ ha ha).2.2.2.1
  have coeffEqSupp : ∀ i (c : ℤ), c.natAbs ≤ 1 → w854558 (G^[i + 1] g) (P.x ∘ T) (c : P.K) := fun i c hc => by
    rw [← hs]; exact (w571516 E _ _ _ (hx0 i) (hx0 i)).2.2.2.2.2 c (hc.trans Nat.one_le_two_pow)
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K), Fintype.card ι ≤ G^[i] g →
      (∀ a b, w854558 (G^[i] g) (P.x ∘ T) (A a b)) → w854558 (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (w890316 E _ _).2 A hc hA
  have poly : ∀ p : MvPolynomial (Fin (P.M + 1)) ℤ, BddDegA g p → w854558 (G^[1] g) (P.x ∘ T) (aeval P.x p) :=
    fun p hp => by
      rw [Function.iterate_one]
      exact (w890316 E g _).1 P.x _ hx ⟨p, 1, hp, w002415 g, by simp, by simp⟩
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  have hExpSymNonneg := hC.1
  have hu : ∀ t a l i, w854558 (G^[1] g) (P.x ∘ T) (C.u t a l i) := fun t a l i => by
    rw [Function.iterate_one]; exact (w890316 E g _).1 P.x _ hx (hC.2.2.2 t a l i)
  have hdy : ∀ j i, w854558 (G^[1] g) (P.x ∘ T) (P.evalEqPoly j (P.x (T i))) := fun j i => by
    rw [hD i j]
    split_ifs
    · simpa using coeffEqSupp 0 1 (by norm_num)
    · simpa using coeffEqSupp 0 0 (by norm_num)
  have hderAux : ∀ j {a : P.K}, w854558 (G^[1] g) (P.x ∘ T) a → w854558 (G^[2] g) (P.x ∘ T) (P.evalEqPoly j a) := fun j a ha => by
    rw [← hs]
    have h1 := hg2 (i := 1) le_rfl
    exact w188932 E _ (P.evalEqPoly j) a ⟨(Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g),
      (Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g), hdy j⟩ ha
  have hJA : ∀ t a l, w854558 (G^[4] g) (P.x ∘ T) (P.w965591 (C.u t a l)) := fun t a l => by
    unfold Pair.w965591
    have h1 := hg2 (i := 3) (by norm_num)
    refine det _ (by rw [Fintype.card_fin]; omega) fun i j => ?_
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul (hderAux j (hu t a l i)) (inv (hu t a l i))
  obtain ⟨t₀, ht₀, hs₀⟩ := w430738 C
  have htermA : ∀ i a, w854558 (G^[5] g) (P.x ∘ T) (aeval P.x (C.c t₀ i a) * ∏ l, P.w965591 (C.u t₀ a l)) :=
    fun i a => by
      rw [w842941]
      have h1 := hg2 (i := 4) (by norm_num)
      refine det _ (by rw [Fintype.card_option, Fintype.card_fin]; omega) fun o o' => ?_
      rw [Matrix.diagonal_apply]
      split_ifs
      · rcases o with _ | l
        · exact up (poly _ (hC.2.2.1 t₀ i a)) (by norm_num)
        · exact hJA t₀ a l
      · simpa using coeffEqSupp 3 0 (by norm_num)
  have hsum : ∀ i, w854558 (G^[8] g) (P.x ∘ T)
      (∑ a, aeval P.x (C.c t₀ i a) * ∏ l, P.w965591 (C.u t₀ a l)) := fun i => by
    rw [w293542]
    have h1 := hg2 (i := 6) (by norm_num)
    refine add (det _ (by rw [Fintype.card_fin]; omega) fun a b => ?_) (by simpa using coeffEqSupp 6 (-1) (by norm_num))
    rw [matEqAdd12]
    exact add (coeffEqSupp 4 _ (by split_ifs <;> norm_num)) (htermA i a)
  have w596599 : ∀ i, w854558 (G^[9] g) (P.x ∘ T) (f i) := fun i => by
    rw [w044544 C ht₀ hs₀ i]
    exact mul (up (inv (poly _ (hC.2.1 t₀).1)) (by norm_num)) (hsum i)
  obtain ⟨j₀, hMulLeAdd⟩ := P.proper
  let e := (Fintype.equivFin
    {q : Fin C.msLeVolume × Fin C.algMapIff × Fin m // P.w965591 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.msLeVolume × Fin C.algMapIff × Fin m) ⊕ (Fin C.msLeVolume × Fin C.algMapIff × Fin m)) ⊕
      ((Fin C.msLeVolume × Fin C.algMapIff × Fin m × Fin P.n) ⊕ (Fin C.msLeVolume × Fin C.algMapIff × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.w965591 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.w965591 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  have hgen : ∀ q, w854558 (G^[10] g) (P.x ∘ T) (gen q) := by
    rintro ((b | b) | (i | c) | (q | q) | (q | q))
    · exact up (i := 0) (hx b) (by norm_num)
    · exact up (inv (i := 0) (hx b)) (by norm_num)
    · exact up (w596599 i) (by norm_num)
    · cases c
      · exact up (inv (poly _ (hP.2.2.2 j₀))) (by norm_num)
      · exact inv (w596599 i₀)
    · exact up (hJA _ _ _) (by norm_num)
    · exact up (inv (hJA _ _ _)) (by norm_num)
    · exact up (hu _ _ _ _) (by norm_num)
    · exact up (inv (hu _ _ _ _)) (by norm_num)
  refine ⟨_, C.den * (C.msLeVolume * C.algMapIff * 2 ^ g * 2 ^ g + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, ?_, ⟨?_, ?_⟩, fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  · refine le_trans ?_ ((powBd493 w864562 frameA8).trans htop)
    refine finsuppLeCard ?_ (by omega : C.den ≤ G g) (by omega : C.msLeVolume ≤ G g) (by omega : C.algMapIff ≤ G g) hBg frameA8
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : C.msLeVolume ≤ G g) (by omega : C.algMapIff ≤ G g))
      (by omega : m ≤ G g)
  · refine (Finset.card_image_le.trans ?_).trans ((powBd493 w864562 frameA8).trans htop)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hM := hP.1
    exact rkLeNcard (by omega : P.M ≤ g) (by omega : N ≤ g) (by omega : C.msLeVolume ≤ g) (by omega : C.algMapIff ≤ g)
      (by omega : m ≤ g) hn hB2 frameA8
  · rintro _ hq
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
    exact w968506 (hgen q) ((hmono (by norm_num : 10 ≤ 99)).trans (hGG' g))
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have hJA : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.w965591 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (v122144 z (hf i₀) hfi hi₀).2
  choose tFA w020604 constantH hbF huF using fun w : FinitePlace F =>
    w792380 P C z hx hxi hf hJA hu hui hy (R := C.den * (C.msLeVolume * C.algMapIff * 2 ^ g * 2 ^ g + 1))
      (Dvd.intro _ rfl) w
  choose w204303 aI w249795 w577920 using fun w : InfinitePlace F =>
    w181948 P C z hx hxi hf hJA hy (R := C.den * (C.msLeVolume * C.algMapIff * 2 ^ g * 2 ^ g + 1)) w
      (fun t ξ hξ => w371948 (hC.2.1 t).2 w ξ hξ)
      (fun t i a ξ hξ => w371948 (hC.2.2.1 t i a) w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (v122144 z (hJA _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (v122144 z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(w204303 w, aI w, l), w249795 w l⟩, fun l w => e.symm ⟨(tFA w, w020604 w, l), constantH w l⟩, ?_, ?_, ?_⟩
  · rw [← (w921950 z P.x hx (P.g j₀)).2]
    exact (v122144 z (w921950 z P.x hx (P.g j₀)).1 hgi hMulLeAdd).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using w577920 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic.V.w618655.w798481
end
end

/- P.M77327 -/
/- ClearHgood · 对正截断深度的坐标清分母，核对模型关系在代入后仍成立。 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF.PPM.WCP MvPolynomial Arithmetic.V.v621234.w731818 Arithmetic.V.v621234.Affine
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem depEq_4 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl

private theorem w595817 [Finite ι] (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      grpOver p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (depEq_4 (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm

private theorem w907220 [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  have := Fintype.ofFinite ι
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ :=
    depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'

end elimination

private theorem w463465 (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : psIdl K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := w595817 h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, FinsuppWt.qMemIdealDep (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (hLe_74.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have hNle : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := w595817 h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (hLe_74.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := w907220 hl2Aux hQ hγ hN (by omega)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    have hstepA : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ :=
      ih ((N + 1) * N) (hstepA.trans_lt hp) _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, hMulBound_30.trans hstepA, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)

private theorem w288987 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : G^[3] b ≤ jump G b := by
  have hidAux : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le hidAux
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem w810593 {G : ℕ → ℕ} (hG : ValH G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu hvAux =>
    (Nat.mul_le_mul hu hvAux).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have hpowA : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have w885757 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z := add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem w666411 : w513652 := by
  intro clear G G' hG s n k hn
  have hgood : ValH G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (w810593 hgood s n k).trans
    ((w288987 hgood _).trans (hG.2 _)), fun p _ hp K _ _ _ Q hAevalGtElim realAux_53 => ?_⟩
  classical
  obtain ⟨Qs, w442760, hclAux⟩ := clear p K (Fin s) n k Q hn realAux_53
  have w901466 : ev K _ (w893768 p K s n) Qs = Q := by
    have h1 := hclAux (MatCoeffCarrier K n (Fin s)) 1 (aevalId p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have w601673 : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← w901466, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringAux_116⟩ := w463465 ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) w601673 w442760 le_rfl
  have hspanA := rMemSm w442760 (grpDep (fun _ => hn) hhom) valuationSubringAux_116
  obtain ⟨T, hT⟩ : ∃ T : Set (MatCoeffCarrier K n (Fin s)), T = {x | ∃ J : ProjH fun _ : Fin s => n,
      idlEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : ProjH fun _ : Option (Fin s) => n, idlEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ smDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (w893768 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : idlEqP p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := w463160 (p := p) hn hI'
    obtain ⟨t, c, hexpAux, hc⟩ := w420143 (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) hclAux I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpAux, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ smDep p _ K 1 (κ : ℝ) :=
      depIffSupp.2 fun a ha => (depIffSupp.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : c J ∈ smDep p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      w420796 hn hcF (hJI.trans hw)
    have h2 := mulDep h1 (w678514 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (w601685 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (w893768 p K s n) A,
      depIffSupp.2 fun a ha => (depIffSupp.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (w893768 p K s n) (grpOver p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (w893768 p K s n)).toLinearMap)).2 ?_ hspanA
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [w182512 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjH fun _ : Fin s => n, idlEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatCoeffCarrier K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hJA A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, pNeTotalDegree K s h, w047917 hhom listHeightLog,
    (w834474 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJA i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end Arithmetic.V.w618655.MatFld
end
end

/- P.M10940 -/
section

end

/- P.M35572 -/
/- PrimrecNatAdd · 将各引理按依赖次序合成有效 Vojta 界。取 G(g) 为第十二层 Ackermann 函数在 g 加五处的值，并验证其可计算性。 -/
section
namespace Arithmetic.w832602.CSys

open Arithmetic Arithmetic.V Arithmetic.V.w618655

theorem w673938 : w588281 := fun G G' h => w634007
  CardAbs.w399050 CardAbs.w856862 CardAbs.arithmeticBddDegree CardAbs.w523646 CardAbs.w096824 CardAbs.w043554
  CardAbs.w198417 CardAbs.w351493 CardAbs.w681519 CardAbs.w180071 CardAbs.w932055 CardAbs.w103264 CardAbs.w001969
  CardAbs.w382330 CardAbs.w469906 CardAbs.w510258 CardAbs.w058427 CardAbs.w138827
  CardAbs.w906852
  CardAbs.w172511 CardAbs.w985522 G G' h

theorem w572856 : ∀ (p : ℕ) [Fact p.Prime], submoduleMatrix.SubgroupCoreConditionCondition.w865998 p (APF.ResGeo.PFC p) :=
  fun p _ => submoduleMatrix.SubgroupCoreConditionCondition.w030099.w068539 p _ (V.w199459 p _) (submoduleMatrix.SubgroupCoreConditionCondition.w489867 p
  _ submoduleMatrix.SubgroupCoreConditionCondition.w808530)
    (submoduleMatrix.SubgroupCoreConditionCondition.w726493 p _ (submoduleMatrix.SubgroupCoreConditionCondition.w370617 p) submoduleMatrix.SubgroupCoreConditionCondition.w808530)
    (submoduleMatrix.SubgroupCoreConditionCondition.w338110 p _ (submoduleMatrix.SubgroupCoreConditionCondition.w370617 p) submoduleMatrix.SubgroupCoreConditionCondition.w808530) (submoduleMatrix.SubgroupCoreConditionCondition.w706375
    _)

theorem w852117 : w850248.w791401 :=
  w850248.w300746 w850248.w207820 w850248.w550607 w850248.w464224
  w850248.w850077

theorem w550878 : w015205 :=
  w803010 V.w661399 V.w658402 (v801307.w392772 v801307.w692435
  v801307.w869169)
    (v801307.w053685 v801307.w692435) v748001.v452367 v621234.v572614
    v621234.w567295.w364708
    (v621234.w895729 V.w661399) v756704.w664557 w572856
    (v756704.w360409 v756704.w099184 v756704.w441799 (v756704.w197134 v756704.w884432)
      v756704.w890001 v756704.w782458)
    w140429 MatFld.w439930 MatFld.w568140 MatFld.w841533
    MatFld.w605143 MatFld.w037588 MatFld.w052170 MatFld.w799549
    MatFld.w930052
    MatFld.w107240 MatFld.w184258 MatFld.w931891 MatFld.w402613
    MatFld.w474198
    MatFld.w992722 MatFld.w357785 MatFld.w901169 MatFld.w286412
    MatFld.w878301 MatFld.w126252 MatFld.w923017 MatFld.w786950
    MatFld.w666411 MatFld.w947217 MatFld.w998232
    MatFld.w783495 MatFld.w131178 MatFld.w206210 MatFld.w142654
    MatFld.w408459

theorem w408690 : w971860 :=
  w350765 w850248.w130639 w850248.w207820 w850248.w122785
    (w850248.w125583 w852117) w850248.w929561 w972680.w383526
    w972680.w864393 w972680.w723419 w972680.w148485
    CharZeroH.w838263 w140429 w899681 Field.w013826 Field.w615318
    Field.w390934 Field.w595493 Field.w164784 Field.w144316
    Field.w253166 Field.w686574 Field.w223224 Field.w314193
    Field.w293407 Field.w338706 Field.w121153 Field.w946423
    Field.w144541 Field.w694943 Field.w627316

theorem w302579 : w863452 :=
  v633830.w763276 w174552 v633830.arithmeticAux_12 v633830.w719839

theorem w863047 : w329741 :=
  w118543 w850248.w130639 w850248.w122785 CharZeroH.w729029 valAuxL.w448752
    MatrixLinearIndependentCondition.w716125 MatrixLinearIndependentCondition.w184405 w140429 w899681 Field.w164784
    Field.w144316 w798481.w250979 w798481.w800121 w798481.w441173
    w798481.w044061 w798481.w942175 w798481.w833285 w798481.w785298 w798481.w613709
    w798481.w534922 w798481.w174525 w798481.w189232 w798481.w422456
    w798481.w226809 w798481.w528527 w798481.w348893 w798481.w518379

def w945811 : ℕ → ℕ := fun g => ack 12 (g + 5)

/-- 从整数消失判据推出有效的 Vojta 界。这里显式传入整数判据，使其证明和函数域论证能并行核验。
四项方程中使用 NumberFieldAbc 给出的 constantZeroAux，其结论展开后正是此判据。 -/
theorem w780095 (hInteger : IntegerControl E.constZeroA) : w902747 w945811 :=
  w367688 w451582 w310451 w673938 w550878 w408690 w302579 w863047 hInteger
    blockSizeAux _
    w780623

theorem w350495 : Computable w945811 :=
  computable₂_ack.comp (Computable.const 12)
    ((Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp)

theorem w545724 (hInteger : IntegerControl E.constZeroA) : w313156.w547078 :=
  ⟨w945811, w300917 w945811, w350495,
    (w350495.comp (Primrec.nat_add.to_comp)).to₂, (w780095 hInteger).2.1⟩

theorem w585511 (hInteger : IntegerControl E.constZeroA) : w811703 w945811 (w300917 w945811) := (w780095 hInteger).1

theorem w962301 (hInteger : IntegerControl E.constZeroA) : w313156.w299671 w945811 (w300917 w945811) := (w780095 hInteger).2.1

/-- 抽取平面曲线的高度二择估计，供四项幂方程的消元步骤使用。 -/
theorem w099564 (hInteger : IntegerControl E.constZeroA) : w302033 w945811 (w300917 w945811) := (w780095 hInteger).2.2.1

theorem w239188 (hInteger : IntegerControl E.constZeroA) : w015560 w945811 w945811 := (w780095 hInteger).2.2.2.1

theorem w082756 (hInteger : IntegerControl E.constZeroA) : w134627 w945811 (w300917 w945811) := (w780095 hInteger).2.2.2.2.1

theorem w096148 (hInteger : IntegerControl E.constZeroA) : w368785 w945811 (w300917 w945811) := (w780095 hInteger).2.2.2.2.2

end Arithmetic.w832602.CSys
end

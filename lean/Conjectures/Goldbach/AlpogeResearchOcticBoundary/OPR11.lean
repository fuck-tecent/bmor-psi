import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR10

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module TwoAdicOcticApproximation.Subring -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
structure subringInProof_4 (C : RealDepData K t) (al p q k l r s j : subringInProof_32 K t) : Prop where
  caImpl : addSubgroupLam al
  cp : addSubgroupLam p
  isAdicCompleteIdeal : addSubgroupLam q
  matrixInProof_23 : addSubgroupLam k
  cl : addSubgroupLam l
  cjImpl : addSubgroupLam j
  h2 : al ^ 4 = 2
  one : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  grImpl : subgroupEquiv 2 r
  valuationLtIsAlgebraic : subgroupEquiv 2 s
  ha : C.x ^ 2 + k * (sumIffAeval K t) ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * (sumIffAeval K t)) = al ^ 2 * s
  n1 : ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (j * C.x * C.z ^ 9 - ((sumIffAeval K t) ^ 7 * y + y')) ≤ pairedWronskianRatio (al ^ 13)
  n2Impl : ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (j * C.x ^ 9 * C.z - ((sumIffAeval K t) ^ 7 * y + y')) ≤ pairedWronskianRatio (al ^ 13)
  hw : ∀ (L : List (ℕ × subringInProof_32 K t)) (π S y₀ y₁ : subringInProof_32 K t), (L.Forall fun q => subgroupEquiv q.1 q.2) → addSubgroupLam π → pairedWronskianRatio (2 : subringInProof_32 K t) ≤ pairedWronskianRatio π →
    subgroupEquiv 3 y₀ → subgroupEquiv 3 y₁ → (sumIffAeval K t) ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + ((sumIffAeval K t) ^ 7 * y₀ + y₁) → ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧
      ∃ y y', R.ValuationCondition 3 y ∧ R.ValuationCondition 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  rtImpl : ∃ S, pairedWronskianRatio (S ^ 2 - (sumIffAeval K t)) < 1
  oneMemPow : ∀ π g d d', addSubgroupLam π → π ≠ 0 → r = π * g → addSubgroupLam d → addSubgroupLam d' → pairedWronskianRatio (g - (d * (sumIffAeval K t) ^ 2 + d' * C.z)) < 1 → pairedWronskianRatio g < 1
  powBoundInProof : ∀ π g d d', addSubgroupLam π → π ≠ 0 → s = π * g → addSubgroupLam d → addSubgroupLam d' → pairedWronskianRatio (g - (d * 1 + d' * (C.x * (sumIffAeval K t)))) < 1 → pairedWronskianRatio g < 1

namespace subringInProof_4
variable {C : RealDepData K t} {al p q k l r s j : subringInProof_32 K t} (N : subringInProof_4 C al p q k l r s j)
include N
theorem aevalEqCoeff : al ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using N.h2.symm)
theorem hasDerivAtGtAeval : pairedWronskianRatio al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem subgroupEquivEqPow {y m f g : subringInProof_32 K t} (subIffAsIdeal : addSubgroupLam y) (hy : pairedWronskianRatio (al ^ 7) < pairedWronskianRatio y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.caImpl; have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl; have := N.cjImpl; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial
  have lt : pairedWronskianRatio (al ^ 13) < pairedWronskianRatio (al ^ 6 * y) :=
    (congrArg pairedWronskianRatio (by ring)).trans_lt ((N.caImpl.pow 6).up (pow_ne_zero 6 N.aevalEqCoeff) hy)
  have key : ∀ {X S V y₀ y₁ : subringInProof_32 K t}, X = al ^ 6 * y * S + al ^ 13 * V + ((sumIffAeval K t) ^ 7 * y₀ + y₁) → subgroupEquiv 3 y₀ → subgroupEquiv 3 y₁ →
      (∃ z z', subgroupEquiv 3 z ∧ subgroupEquiv 3 z' ∧ pairedWronskianRatio (j * X - ((sumIffAeval K t) ^ 7 * z + z')) ≤ pairedWronskianRatio (al ^ 13)) →
      ∃ u u', subgroupEquiv 3 u ∧ subgroupEquiv 3 u' ∧ ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl g0Impl g1 ⟨z, z', existsIsUnitFactorial, subgroupEquiv_12, h⟩
    exact C.subInProof_6 (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide))
      (((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeLeR h (nonnegativeBound _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := powIdentity_364 N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := powIdentity_230 N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', isUnitDet_2, hLogMax, h⟩ := key e (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide)) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', subInProof_6, hLocIdentity_35, h'⟩ := key e' (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide)) (by simpa only [mul_assoc] using N.n2Impl)
  refine ⟨⟨u, u', isUnitDet_2, hLogMax, fun R v => ?_⟩, w, w', subInProof_6, hLocIdentity_35, fun R v => ?_⟩
  · obtain ⟨b1Impl, b2Impl, -, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := N.one R v
    have := h R v
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat] at this
    rw [b1Impl, b2Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof] at this
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, neg_zero, sub_self])) this
  · obtain ⟨b1Impl, b2Impl, b3Impl, -, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat] at this
    rw [b1Impl, b2Impl, b3Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof] at this
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, neg_zero, sub_self])) this
theorem isWeightedHomogeneousIffFilter (L : List (ℕ × subringInProof_32 K t)) {y m f : subringInProof_32 K t} (hL : L.Forall fun q => subgroupEquiv q.1 q.2) (subIffAsIdeal : addSubgroupLam y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : KillingFormToSubmoduleCondition K t, R.SrcCompatAevalIffTgtData L ∧
      ∃ z z', R.ValuationCondition 3 z ∧ R.ValuationCondition 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.caImpl; have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial
  obtain ⟨W, e⟩ := powIdentity_302 N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', existsIsUnitFactorial, subgroupEquiv_12, h⟩ := N.hw L _ _ _ _ hL (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow))
    ((congrArg pairedWronskianRatio (by linear_combination al ^ 2 * hr - N.h2)).trans_le (nonnegativeBound (al ^ 2 * y) f)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide)) e
  refine ⟨R, hR, z, z', existsIsUnitFactorial, subgroupEquiv_12, fun v => ?_⟩
  obtain ⟨b1Impl, b2Impl, -, -, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow] at this
  rw [b1Impl, b2Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof] at this
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero])) this
theorem topIdentity {R : KillingFormToSubmoduleCondition K t} (o : R.ValuationCondition 1 fun _ => 1) (addBoundMinpolyIdentity : R.ValuationCondition 1 R.T) {π f g a b d : subringInProof_32 K t} {i : ∀ v, R.κ v}
    (twoInProof_3 : addSubgroupLam π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (caImpl : addSubgroupLam a) (cbImpl : addSubgroupLam b) (cd : addSubgroupLam d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.ValuationCondition 2 fun v => R.ρ v f) (hg : R.ValuationCondition 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    pairedWronskianRatio f < 1 ∧ pairedWronskianRatio g < 1 := by
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  obtain ⟨c, cc, hc⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 2) (k := 2) o addBoundMinpolyIdentity hi 0 0
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, sub_self])) e2 v)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v f + R.ρ v b) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o)); decide)) fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, sub_self])) e1 v)
  refine ⟨N.oneMemPow π f c b twoInProof_3 h0 hr cc cbImpl ((R.ker _).2 fun v => ?_),
    N.powBoundInProof π g (c + d) a twoInProof_3 h0 hs (cc.add cd) caImpl ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_one]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem nonnegativeStrictBound_6 : pairedWronskianRatio (al ^ 7) < pairedWronskianRatio (al ^ 2) := (congrArg pairedWronskianRatio (by ring)).trans_lt
  ((N.caImpl.pow 2).valuationStrictBound_2 (pow_ne_zero 2 N.aevalEqCoeff) ((nonnegativeBound al (al ^ 4)).trans_lt N.hasDerivAtGtAeval))
theorem evalGtIdentity : ∃ m, addSubgroupLam m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl
  have countableMvPolynomial : addSubgroupLam (p ^ 2 * q ^ 2 - k * l) := by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul | apply addSubgroupLam.pow)
  obtain ⟨m, hm, cm, -⟩ := (N.caImpl.pow 2).mulIdentity_10 (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := countableMvPolynomial.mulIdentity_10 h.le
    have hMulLeMulOfNonnegLeftIdentity_8 := countableMvPolynomial.nonnegativeLtOne ((congrArg pairedWronskianRatio hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', isUnitDet_2, hLogMax, e⟩, -⟩ := N.subgroupEquivEqPow (f := θ * r) (g := θ * s) countableMvPolynomial (N.nonnegativeStrictBound_6.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨isUnitDet_2, hLogMax⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z hMulLeMulOfNonnegLeftIdentity_8, map_one] at this
    exact submoduleCompletion.monoOneLeTwo (R.submoduleMembership_4 R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm countableMvPolynomial, hm⟩
theorem mulMemOfReal [IsAlgClosed K] : pairedWronskianRatio r < 1 ∧ pairedWronskianRatio s < 1 := by
  have := N.cp; have := N.isAdicCompleteIdeal; have := N.matrixInProof_23; have := N.cl
  have continuousGtFderiv : addSubgroupLam (k * q ^ 2 - l * p ^ 2) := by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul | apply addSubgroupLam.pow)
  obtain ⟨m, cm, hm⟩ := N.evalGtIdentity
  obtain ⟨d, hd, cd, -⟩ := (N.caImpl.pow 2).mulIdentity_10 (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := continuousGtFderiv.mulIdentity_10 h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.isWeightedHomogeneousIffFilter [] trivial continuousGtFderiv (mul_one _).symm hθ
    have := e R.root
    rw [R.z (continuousGtFderiv.nonnegativeLtOne ((congrArg pairedWronskianRatio hθ.symm).trans_lt h)), map_one] at this
    exact submoduleCompletion.monoOneLeTwo (R.submoduleMembership_4 R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd continuousGtFderiv
  obtain ⟨n, hContinuousIdIdentity, hn⟩ := (cm.intermediateFieldGt cd).pNeNatDegree four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', isUnitDet_2, hLogMax, e1⟩, w, w', subInProof_6, hLocIdentity_35, e2⟩ := N.subgroupEquivEqPow (N.caImpl.pow 2) N.nonnegativeStrictBound_6 hm rfl rfl
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', e3Impl⟩ := N.isWeightedHomogeneousIffFilter
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.grImpl, N.valuationLtIsAlgebraic, isUnitDet_2, hLogMax, subInProof_6, hLocIdentity_35⟩ (N.caImpl.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.rtImpl
  replace hr : R.ValuationCondition 2 fun v => R.ρ v r := hr
  replace hs : R.ValuationCondition 2 fun v => R.ρ v s := hs
  replace hu' : R.ValuationCondition 3 fun v => R.ρ v u' := hu'
  replace hw : R.ValuationCondition 3 fun v => R.ρ v w := hw
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  choose i hi a ha b hb f1 f2 f3Impl f4 f5 pairIdentity_2 using fun v => submoduleCompletion.powIdentity_347 (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.submoduleMembership_4 v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (KillingFormToSubmoduleCondition.comapIdentity hContinuousIdIdentity v) (KillingFormToSubmoduleCondition.comapIdentity cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := e3Impl v; rwa [map_one, one_mul] at this)
  obtain ⟨a', caImpl, singleIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 6) (k := 9) o addBoundMinpolyIdentity ha 1 2 (KillingFormToSubmoduleCondition.ValuationCondition.congr (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) f3Impl)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) f4)
  obtain ⟨b', cbImpl, evalIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 9) (k := 6) o addBoundMinpolyIdentity hb 2 1 (KillingFormToSubmoduleCondition.ValuationCondition.congr (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) f5)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) pairIdentity_2)
  exact N.topIdentity o addBoundMinpolyIdentity (d := d + a' ^ 2 + b' ^ 2) addSubgroupLam.ackMembership one_ne_zero (one_mul _).symm (one_mul _).symm caImpl cbImpl (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.pow)) hi hr hs
    (fun v => by rw [← evalIdentity v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← singleIdentity v, ← evalIdentity v]; linear_combination f2 v
theorem natDegreeNeEval [IsAlgClosed K] : pairedWronskianRatio r ≤ pairedWronskianRatio (al ^ 5) ∧ pairedWronskianRatio s ≤ pairedWronskianRatio (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.evalGtIdentity
  obtain ⟨r1, s1⟩ := N.mulMemOfReal
  obtain ⟨y1Impl, -, e1⟩ := primrecSuccNonneg_4 r s
  obtain ⟨y, subIffAsIdeal, e⟩ := primrecSuccNonneg_4 y1Impl m
  rw [e1] at e
  have b1Impl := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have b2Impl := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : pairedWronskianRatio y ≤ pairedWronskianRatio (al ^ 5) from ⟨b1Impl.trans h, b2Impl.trans h⟩
  refine le_of_not_gt fun h => ?_
  have y0Impl := nonnegativeNeZero ((isOfFinOrderLeSpan _).trans_lt h)
  obtain ⟨f, hf, -, subInProof_11⟩ := subIffAsIdeal.mulIdentity_10 b1Impl
  obtain ⟨g, hg, -, gg'⟩ := subIffAsIdeal.mulIdentity_10 b2Impl
  obtain ⟨n, hn, hContinuousIdIdentity, -⟩ := subIffAsIdeal.mulIdentity_10 ((le_max_right _ _).trans e.ge)
  replace hContinuousIdIdentity := hContinuousIdIdentity cm
  obtain ⟨⟨u, u', isUnitDet_2, hLogMax, e2⟩, -⟩ := N.subgroupEquivEqPow (m := n) (f := f) (g := g) ((N.caImpl.pow 2).mul subIffAsIdeal)
    ((congrArg pairedWronskianRatio (by ring)).trans_lt ((N.caImpl.pow 2).up (pow_ne_zero 2 N.aevalEqCoeff) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, addBoundMinpolyIdentity, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨subInProof_11 _ N.grImpl, gg' _ N.valuationLtIsAlgebraic, isUnitDet_2, hLogMax⟩
  replace hr : R.ValuationCondition 2 fun v => R.ρ v f := hr
  replace hs : R.ValuationCondition 2 fun v => R.ρ v g := hs
  replace hu : R.ValuationCondition 3 fun v => R.ρ v u := hu
  replace hu' : R.ValuationCondition 3 fun v => R.ρ v u' := hu'
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  have e3Impl : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 f3Impl f4 using fun v => submoduleCompletion.powIdentity_288 (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.submoduleMembership_4 v) (hr.1 v) (hs.1 v) (KillingFormToSubmoduleCondition.comapIdentity hContinuousIdIdentity v) (hu.1 v) (hu'.1 v) (e3Impl v)
  obtain ⟨a', caImpl, singleIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 3) (k := 7) o addBoundMinpolyIdentity ha 0 0 (hu.congr fun v => by linear_combination -f3Impl v)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, sub_self])) e3Impl v + R.T v ^ 7 * f3Impl v)
  obtain ⟨b', cbImpl, evalIdentity⟩ := KillingFormToSubmoduleCondition.existsLeTotalMulOne (j := 4) (k := 3) o addBoundMinpolyIdentity hb 0 0
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.mul | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * singleIdentity v)
    (hu'.congr fun v => by linear_combination -f4 v)
  obtain ⟨c1, c3Impl⟩ := N.topIdentity o addBoundMinpolyIdentity subIffAsIdeal y0Impl hf hg caImpl cbImpl hContinuousIdIdentity hi hr hs (fun v => by rw [← evalIdentity v]; exact f1 v)
    fun v => by rw [← singleIdentity v]; exact f2 v
  have ofNatCond := e3Impl R.root
  rw [R.z c1, R.z c3Impl] at ofNatCond
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (submoduleCompletion.H.comapIdentity (zero_mem _)).mono (by decide)
  have ofNatCond_2 := R.hOneStrictBound _ hContinuousIdIdentity _ (submoduleCompletion.submoduleEqM (R.submoduleMembership_4 R.root) (KillingFormToSubmoduleCondition.comapIdentity hContinuousIdIdentity _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination ofNatCond)).1
  exact (max_lt (max_lt ((congrArg pairedWronskianRatio hf).trans_lt (subIffAsIdeal.valuationStrictBound_2 y0Impl c1)) ((congrArg pairedWronskianRatio hg).trans_lt (subIffAsIdeal.valuationStrictBound_2 y0Impl c3Impl)))
    ((congrArg pairedWronskianRatio hn).trans_lt (subIffAsIdeal.valuationStrictBound_2 y0Impl ofNatCond_2))).ne e.symm
end subringInProof_4

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.HBLevelSeven -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem intCard {f : ℝ} (pairIdentity : 0 ≤ f) (h : f ^ 16 = 1 / 2) (q : ℝ) (m : ℕ) (e : q * (16 : ℕ) = m) : f ^ m = mvPolynomialInProof_3 q :=
  (pow_left_inj₀ (pow_nonneg pairIdentity m) (mPos_2 q).le (by norm_num : 16 ≠ 0)).1 (by
    rw [mvPolynomialEqPow_2 q 16 m e, ← h, ← pow_mul, ← pow_mul, mul_comm])

theorem hBLevelSeven : ArithmeticLevelSevenCondition_2 := by
  rintro hSp K F _ _ _ _ _ _ D a la h2 hR ⟨α, v₁, v₂, ρ, s, hα, h1, h3, h4, h5, h6Impl, h7, h8Impl⟩
  have := hR.comapIdentity_2
  obtain ⟨C, hx, hz, hp, hz', h12⟩ := hR.basicInProof h2
  have s1 : siImpl a = (C.z - 1 : subringInProof_32 K (a 1)) := by rw [siImpl, ← hz]; rfl
  have s2 : indepConditionFlow a = (C.x - sumIffAeval K (a 1) : subringInProof_32 K (a 1)) := by rw [indepConditionFlow, ← hx]; rfl
  have n2Impl : ‖v₂‖ ≤ max ‖v₁‖ ‖ρ‖ := by
    have := IsUltrametricDist.norm_add_le_max v₁ (v₂ - v₁)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le_max le_rfl h4)
  have hNormEqNormOfNonneg : ‖ρ‖ < 1 := lt_of_not_ge fun b => by
    have b1Impl := (IsUltrametricDist.norm_add_le_max 1 v₂).trans
      (max_le (norm_one.le.trans b) (n2Impl.trans (max_le (h3.le.trans b) le_rfl)))
    have b2Impl := congrArg norm h5
    rw [norm_pow, norm_mul, norm_mul] at b2Impl
    have b3Impl : ‖α‖ * ‖v₁‖ < 1 := (mul_le_of_le_one_right (norm_nonneg _) h3.le).trans_lt (h1.trans h3)
    nlinarith [mul_le_mul_of_nonneg_left b1Impl (mul_nonneg (norm_nonneg α) (norm_nonneg v₁))]
  have toNNRealSubmodule := n2Impl.trans_lt (max_lt h3 hNormEqNormOfNonneg)
  have hMulLeMulOfNonnegLeftIdentity := h7.isUnitIffEval h2 one_pos
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio g = ‖c‖ :=
    fun c h => ⟨toSubringInProof c h, toSubringInProof_4 _ _, rfl, nonnegativeEqNorm _ _⟩
  obtain ⟨μ, twoInProof, specOfHom, hZDistinct_2⟩ := lift v₁ h3.le
  obtain ⟨ν, hCardEqBy_16, hEquiv_2, hMemPtsIdentity⟩ := lift v₂ toNNRealSubmodule.le
  obtain ⟨r, cr, erImpl, finrankEqProd⟩ := lift ρ hNormEqNormOfNonneg.le
  obtain ⟨β, cβ, eβ, nβ⟩ := lift α (h1.trans h3).le
  obtain ⟨S, rfl⟩ : ∃ S : subringInProof_32 K (a 1), (S : F) = s := ⟨⟨s, (pow_le_one_iff_of_nonneg (valueNonneg_64 _) two_ne_zero).1 (by
    rw [← powIdentity_100]; simpa using ad hMulLeMulOfNonnegLeftIdentity.le oneBound_82)⟩, rfl⟩
  have hS : pairedWronskianRatio (S ^ 2 - sumIffAeval K (a 1)) < 1 := hMulLeMulOfNonnegLeftIdentity
  have e1 : β ^ 4 = 2 := Subtype.ext ((show (β : F) ^ 4 = 2 by rw [eβ, ← map_pow, hα, map_ofNat]).trans
    (map_ofNat (subringInProof_32 K (a 1)).subtype 2).symm)
  have e2 : r ^ 2 = β * μ * (1 + ν) := Subtype.ext (show (r : F) ^ 2 = β * μ * (1 + ν) by
    rw [erImpl, eβ, specOfHom, hEquiv_2, ← map_pow, h5, map_mul, map_mul, map_add, map_one])
  have e3Impl : C.z - 1 = μ * sumIffAeval K (a 1) + ν + r * S := Subtype.ext (by rw [← s1, h6Impl, ← specOfHom, ← hEquiv_2, ← erImpl]; rfl)
  have e4 : pairedWronskianRatio (ν - μ) ≤ pairedWronskianRatio r := by
    rw [finrankEqProd]; refine le_trans (le_of_eq ?_) h4
    rw [norm_sub_rev, ← ofRealEqComapIdentity (t := a 1), map_sub, ← specOfHom, ← hEquiv_2]; rfl
  have e5 : pairedWronskianRatio (C.x - sumIffAeval K (a 1) - (C.z - 1)) ≤ pairedWronskianRatio r := by rw [s1, s2] at h8Impl; rw [finrankEqProd]; exact h8Impl.isUnitIffEval
  have hβ : pairedWronskianRatio β < pairedWronskianRatio μ := by rwa [nβ, hZDistinct_2]
  have hμ : pairedWronskianRatio μ < 1 := by rwa [hZDistinct_2]
  have hr : pairedWronskianRatio r ≤ pairedWronskianRatio μ := (nonnegativeEqDet (((congrArg pairedWronskianRatio e2).trans_le (nonnegativeBound _ _)).trans_lt (nonnegativeStrictBound hβ le_rfl))).le
  have m1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by linear_combination e3Impl)).trans_le
    (addGt_3 (addGt_3 (nonnegativeBound μ (1 + sumIffAeval K (a 1))) (e4.trans hr)) ((nonnegativeBound r S).trans hr))
  have maxLeMaxRightMap : pairedWronskianRatio (2 : subringInProof_32 K (a 1)) < pairedWronskianRatio (μ ^ 4) := by
    rw [← e1, primrecSuccNonneg_2, primrecSuccNonneg_2]; exact pow_lt_pow_left₀ hβ (isOfFinOrderLeSpan _) four_ne_zero
  obtain ⟨φ, b, δ, N⟩ := C.dNotMemAdjoin twoInProof maxLeMaxRightMap.le m1 ((congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 (e5.trans hr) m1))
  obtain ⟨π, twoInProof_3, rfl⟩ := N.twoInProof_2.pNeNatDegree two_pos
  have hπ : pairedWronskianRatio π < 1 := by
    have := (twoInProof.pow 4).nonnegativeLtOne ((congrArg pairedWronskianRatio N.two.symm).trans_lt maxLeMaxRightMap)
    rw [← pow_mul, primrecSuccNonneg_2] at this
    exact lt_of_pow_lt_pow_left₀ _ zero_le_one (by rwa [one_pow])
  have e6 : r ^ 8 = (μ * π ^ 2) ^ 8 * (1 + ν) ^ 4 := by
    rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, e2]; linear_combination μ ^ 4 * (1 + ν) ^ 4 * (e1 + N.two)
  have e7Impl := nonnegativeBound_2 (by norm_num) ((congrArg pairedWronskianRatio e6).trans_le (nonnegativeBound _ _))
  obtain ⟨j, argInProof, -⟩ := (twoInProof.mul N.twoInProof_2).mulIdentity_10 e7Impl
  obtain ⟨w, vAddRingChar, padicIntDistinct, -⟩ := (twoInProof.mul N.twoInProof_2).mulIdentity_10 (e4.trans e7Impl)
  replace padicIntDistinct := padicIntDistinct (hCardEqBy_16.intermediateFieldGt twoInProof)
  have e8 : j ^ 2 ^ 3 = (1 + ν) ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 8 (mul_ne_zero N.valueNeZero_2 N.toOverBaseChange)) (by rw [← e6, argInProof]; ring)
  have singleIdentity : b = 1 + sumIffAeval K (a 1) + π ^ 2 * (j * S + w) :=
    mul_left_cancel₀ N.valueNeZero_2 (by linear_combination e3Impl - N.hz + vAddRingChar + S * argInProof)
  obtain ⟨R, -⟩ := C.red [] trivial
  have univIdentityMemSpan : subgroupEquiv 1 (j * S) := by
    have := N.ga
    have e : b - 1 - sumIffAeval K (a 1) - π ^ 2 * w = π ^ 2 * (j * S) := by linear_combination singleIdentity
    obtain ⟨y, hy, -, gy⟩ := N.twoInProof_2.mulIdentity_10 ((congrArg pairedWronskianRatio e).trans_le (nonnegativeBound _ _))
    rw [mul_left_cancel₀ N.toOverBaseChange (e.symm.trans hy)]; exact gy 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide))
  obtain ⟨b', c, r', n, Q, M⟩ := N.freeAlgebraLePow hμ hπ twoInProof_3 padicIntDistinct univIdentityMemSpan singleIdentity ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) e8
    have a2 := R.z hS v
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 ⊢
    rw [R.z (hMemPtsIdentity.trans_lt toNNRealSubmodule), add_zero, one_pow] at a1
    rw [KillingFormToSubmoduleCondition.valuationBound_3 (R.G v) 3 (R.ρ v j) 1 (by rw [a1, one_pow]), one_mul, a2])
  have l1 : C.z - 1 - μ * (1 + sumIffAeval K (a 1)) = μ * (π * (π * (j * S + w))) := by linear_combination N.hz + μ * singleIdentity
  have l2Impl : C.x - sumIffAeval K (a 1) - μ * (1 + sumIffAeval K (a 1)) = μ * (π * (π * (j * S + w + δ))) := by
    linear_combination N.hx + μ * singleIdentity
  have expLeNorm : ∀ {y z : subringInProof_32 K (a 1)}, y = μ * (π * z) → pairedWronskianRatio y < pairedWronskianRatio μ := fun e =>
    (congrArg pairedWronskianRatio e).trans_lt (twoInProof.valuationStrictBound_2 N.valueNeZero_2 ((nonnegativeBound _ _).trans_lt hπ))
  have logLeMul : ∀ {y z : subringInProof_32 K (a 1)}, y - μ * (1 + sumIffAeval K (a 1)) = μ * (π * z) →
      LtImpl K (a 1) ((y : F) ^ 2 - (algebraMap K F v₁ * (1 + a 1)) ^ 2) (‖v₁‖ ^ 2) := fun {y z} e => by
    rw [← hZDistinct_2, ← specOfHom, ← primrecSuccNonneg_2]
    exact leRflSqrtBound ((congrArg pairedWronskianRatio (show y ^ 2 - (μ * (1 + sumIffAeval K (a 1))) ^ 2 = _ by
      linear_combination (y - μ * (1 + sumIffAeval K (a 1))) * e)).trans_lt
      (nonnegativeStrictBound (expLeNorm e) (nonnegativeBound μ (π * z + 2 * (1 + sumIffAeval K (a 1))))))
  obtain ⟨f1, f2, ⟨k, k', ⟨k₀, algebraMapIdentity_6⟩, ⟨k₁, hNcardCardEqNNReal⟩, f3Impl⟩, ⟨i, ⟨i₀, condInr⟩, f4⟩, l, l', ⟨l₀, el⟩, ⟨l₁, existsIdealMemSpanSingletonSelf⟩, f5, pairIdentity_2, valueEqZero_24⟩ :=
    M.fin fun k k' m ⟨k₀, algebraMapIdentity_6⟩ ⟨k₁, hNcardCardEqNNReal⟩ cm m0 a1 a2 => by
      obtain ⟨m₀, -, nm⟩ := cm.val
      have p1 := nonnegativePos N.valueNeZero_2
      obtain ⟨c, hc⟩ := hSp K F D a la h2 hR v₁ 0 k₀ k₁ (pairedWronskianRatio (μ * m)) (nonnegativePos (mul_ne_zero N.valueNeZero_2 m0)) h3 (by simp)
        (by rw [map_zero, zero_mul, add_zero, s1]; exact logLeMul l1)
        (by rw [map_zero, zero_mul, zero_mul, add_zero, s2]; exact logLeMul l2Impl)
        (by rw [← h12, ← algebraMapIdentity_6, ← hx]; exact sqrtBoundLeRfl a1) (by rw [← hz', ← hNcardCardEqNNReal, ← hz]; exact sqrtBoundLeRfl a2)
        (norm_pos_iff.1 (p1.trans_eq hZDistinct_2))
      rw [twoInProof.primrecSuccNonneg_3, ← hZDistinct_2, mul_div_cancel_left₀ _ p1.ne', nm, ← hp, ← hx, ← hz] at hc
      have b1Impl := hc.isUnitIffEval.trans nm.ge
      have b2Impl := constantCoeffEqAdd (succGt C.p) (b1Impl.trans (succGt m))
      have b3Impl : isUnitIffEval K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg pairedWronskianRatio (mul_one (C.x * C.z)).symm).trans (C.mvPolynomialIffMatrix fun R v => by
        rw [map_mul, M.submatrixInProof, M.algebraMapEqSingle, mul_one]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v))).trans nonnegativeEqOne
      rw [sub_sub_cancel, mul_assoc, placeEq, b3Impl, mul_one] at b2Impl
      exact ⟨toSubringInProof c b2Impl, toSubringInProof_4 _ _, b1Impl⟩
  rw [primrecSuccNonneg_2] at f1 f3Impl f4 valueEqZero_24
  rw [intCard (isOfFinOrderLeSpan _) f1 (7 / 4) 28 (by norm_num)] at f3Impl
  rw [intCard (isOfFinOrderLeSpan _) f1 (3 / 2) 24 (by norm_num)] at f4
  rw [intCard (isOfFinOrderLeSpan _) f1 (1 / 2) 8 (by norm_num)] at valueEqZero_24
  have two : ((2 : subringInProof_32 K (a 1)) : F) = 2 := map_ofNat (subringInProof_32 K (a 1)).subtype 2
  refine ⟨⟨⟨v₁, ?_, ?_, ?_⟩, ⟨_, h7⟩, ⟨k₀, k₁, ?_⟩, i₀, ?_⟩, l₀, l₁, ?_, ?_, ?_⟩
  · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← specOfHom, ← two]; exact f2
  · rw [s1, ← hZDistinct_2, ← specOfHom]; exact leRflSqrtBound (expLeNorm l1)
  · rw [s2, ← hZDistinct_2, ← specOfHom]; exact leRflSqrtBound (expLeNorm l2Impl)
  · rw [← hz, ← algebraMapIdentity_6, ← hNcardCardEqNNReal]; exact sqrtBoundLeRfl f3Impl
  · rw [← hp, ← hx, ← hz, ← condInr]; exact sqrtBoundLeRfl f4
  · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one, ← el]; exact f5
  · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← existsIdealMemSpanSingletonSelf, ← two]; exact pairIdentity_2
  · rw [← hx, ← hz, ← el, ← existsIdealMemSpanSingletonSelf]; exact sqrtBoundLeRfl valueEqZero_24

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.MvPolynomialHaveI2 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem powEqMul_95 (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem maxIdentity_170 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (_hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) {i j : Fin 4} (_hi : i = 0 ∨ i = 1) (_hj : j = 2 ∨ j = 3)
    (_hmi : v (b i) = max (v (b 0)) (v (b 1))) (_hmjImpl : v (b j) = max (v (b 2)) (v (b 3))) :
    univSup_11 D v b = FourTermEighthPowers.inlIdentityInr D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have hvImpl : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (le_max_left _ _))
  have hm2Impl : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 2)) (le_max_left _ _))
  have hN := maxIdentity_26 v b
  have inlInr : maxCoordinateValuation v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have hminImpl : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [FourTermEighthPowers.inlIdentityInr, univSupIdentity_5, smallerPairValuationRatio, powEqMul_95 _ _ _ hminImpl inlInr, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 hm2Impl)]

theorem mvPolynomialEqOne_26 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) {mvPolynomialInProof : K} {L : Γ} (hL : FourTermEighthPowers.inlIdentityInr D v b = L)
    (hk : v (algebraMap K F mvPolynomialInProof) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hmjImpl : v (b j) = max (v (b 2)) (v (b 3))) :
    v (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) = 1 := by
  have hvImpl : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := maxIdentity_170 D v δ s side hR hi hj hmi hmjImpl
  have htop := (maxIdentity_50 D v δ s side hR).1 i j hi hj hmi hmjImpl
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (le_max_left _ _))
  have hm2Impl : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 2)) (le_max_left _ _))
  have hE0 : univSup_11 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.atTopAlgebraMap 0 1 (by decide)))) (univSupBound D v b 0 1))
  have hSumNonnegIdentity_8 : FourTermEighthPowers.inlIdentityInr D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact hE0 hE
  rw [algebraMapMvPolynomial_3, map_div₀, map_mul, map_mul, valuationMapNegEq D v b j i, htop, hE, hmi, hmjImpl, hk, ← hL,
    mul_comm (FourTermEighthPowers.inlIdentityInr D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 hm2Impl) hSumNonnegIdentity_8)


theorem mvPolynomialLtOne_8 [CharZero F] {b : Fin 4 → F} (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (side : Bool)
    (hR : FourTermEighthPowers.ToMultisetCondition D v δ (FourTermEighthPowers.resultantIffRoots side b)) {mvPolynomialInProof : K} {L : Γ} (hL : FourTermEighthPowers.inlIdentityInr D v b = L)
    (hk : v (algebraMap K F mvPolynomialInProof) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (hmjImpl : v (b j) = max (v (b 2)) (v (b 3)))
    (sideInProof_7 : v (b i') = max (v (b 0)) (v (b 1))) (sideInProof_8 : v (b j') = max (v (b 2)) (v (b 3))) :
    v (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMapMvPolynomial_3 D b mvPolynomialInProof i' j') < 1 := by
  have hvImpl : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := maxIdentity_170 D v δ s side hR hi hj hmi hmjImpl
  rw [hL] at hE
  obtain ⟨-, z1Impl, z2Impl⟩ := maxIdentity_50 D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 0)) (le_max_left _ _))
  have hm2Impl : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl 2)) (le_max_left _ _))
  have hE0 : univSup_11 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.atTopAlgebraMap 0 1 (by decide)))) (univSupBound D v b 0 1))
  have hL0Impl : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact hE0 hE
  have hk0Impl : algebraMap K F mvPolynomialInProof ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact hL0Impl hk.symm
  have e : algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMapMvPolynomial_3 D b mvPolynomialInProof i' j' =
      coordinateWronskian D b i' i / (b i * b i' * algebraMap K F mvPolynomialInProof) - coordinateWronskian D b j' j / (b j * b j' * algebraMap K F mvPolynomialInProof) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [algebraMapMvPolynomial_3, coordinateWronskian]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [coordinateWronskian]
    have hp : v (coordinateWronskian D b i' i) = v (coordinateWronskian D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact valuationMapNegEq D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, sideInProof_7, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) hL0Impl))).2
    apply bLtC (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (coordinateWronskian D b 0 1) < max (v (b 0)) (v (b 1)) * univSup_11 D v b := z1Impl
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases hjj : j' = j
    · rw [hjj]; simp [coordinateWronskian]
    have hp : v (coordinateWronskian D b j' j) = v (coordinateWronskian D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl hjj
      · exact valuationMapNegEq D v b 3 2
      · rfl
      · exact absurd rfl hjj
    rw [map_div₀, map_mul, map_mul, hp, hmjImpl, sideInProof_8, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm2Impl hm2Impl) hL0Impl))).2
    apply bLtC (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (coordinateWronskian D b 2 3) < max (v (b 2)) (v (b 3)) * univSup_11 D v b := z2Impl
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem algebraMapIdentity_442 (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have n2Impl : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [multiplicativeIff n1 n2Impl]; exact Or.inr ⟨S.size d _, by rw [S.hPrimrecSuccEqZero, S.const d c]⟩
  · rw [multiplicativeIff n2Impl n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.hPrimrecSuccEqZero, S.const d c]⟩

theorem leMaxLeftLeMaxRightLe_2 (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.finsuppStrictBound (b k) ≤ S.finsuppStrictBound (b i) := by
  apply lamLeB S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem mvPolynomialHaveI_3 : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_2 := by
  intro K F _ _ _ _ _ _ D S b X L mvPolynomialInProof s hN _ hF hSt hk
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, finiteDimensionalInProof_43⟩ := hF
  obtain ⟨hL0Impl, hDifferentiableOnStrictBound, -⟩ := hSt
  have factorialInProof_2 : ∀ d, S.w d (algebraMap K F mvPolynomialInProof) = L := fun d => by rw [algebraMapIdentity_442, hk]
  obtain ⟨⟨s0, hR0Impl, -⟩, -⟩ := hF0
  have hInsertNotMem : ∀ d, ∃ sd, FourTermEighthPowers.ToMultisetCondition D (S.w d) (S.δ d) (FourTermEighthPowers.resultantIffRoots sd b) := fun d => by
    obtain ⟨⟨sd, hInsertNotMem, -⟩, -⟩ := finiteDimensionalInProof_43 d
    exact ⟨sd, hInsertNotMem⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, hmjImpl⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, hmjImpl⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.finsuppStrictBound (b i) = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ∧ S.finsuppStrictBound (b j) = max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) := by
    intro d i j hi hj hmi hmjImpl
    constructor
    · have a0 : S.finsuppStrictBound (b 0) ≤ S.finsuppStrictBound (b i) := lamLeB S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.finsuppStrictBound (b 1) ≤ S.finsuppStrictBound (b i) := lamLeB S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.finsuppStrictBound (b 2) ≤ S.finsuppStrictBound (b j) := lamLeB S d (by rw [hmjImpl]; exact le_max_left _ _)
      have a3 : S.finsuppStrictBound (b 3) ≤ S.finsuppStrictBound (b j) := lamLeB S d (by rw [hmjImpl]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, j0Impl, hi0Impl, hj0, hCoeffNeMemSupportIff, hExpBound_24⟩ := ex S.finsuppStrictBound
  have g0Impl : S.finsuppStrictBound (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) = 1 := mvPolynomialEqOne_26 D S.finsuppStrictBound S.δ0 s s0 hR0Impl hL0Impl hk hi0Impl hj0 hCoeffNeMemSupportIff hExpBound_24
  have valuationLtOne : ∀ d, S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, hmjImpl⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := hInsertNotMem d
    obtain ⟨u1, primrecGtUnpair⟩ := up d i j hi hj hmi hmjImpl
    have h1 : S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) = 1 := mvPolynomialEqOne_26 D (S.w d) (S.δ d) s sd hR (hDifferentiableOnStrictBound d) (factorialInProof_2 d) hi hj hmi hmjImpl
    have h2 : S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) < 1 :=
      oneStrictBound_2 S d (mvPolynomialLtOne_8 D S.finsuppStrictBound S.δ0 s s0 hR0Impl hL0Impl hk hi0Impl hj0 hi hj hCoeffNeMemSupportIff hExpBound_24 u1 primrecGtUnpair)
    calc S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) = S.w d ((algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) + algebraMapMvPolynomial_3 D b mvPolynomialInProof i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMapMvPolynomial_3 D b mvPolynomialInProof i j)) (S.w d (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ valuationLtOne
  have hc1 : S.finsuppStrictBound (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.finsuppStrictBound (by rw [g0Impl]; exact hc), g0Impl]
  have hcnImpl : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have spanIdentity_13 : MaxMvPolynomialCondition D b mvPolynomialInProof c S.finsuppStrictBound := by
    intro i j hi hj hmi hmjImpl
    have h2 := mvPolynomialLtOne_8 D S.finsuppStrictBound S.δ0 s s0 hR0Impl hL0Impl hk hi hj hi0Impl hj0 hmi hmjImpl hCoeffNeMemSupportIff hExpBound_24
    calc S.finsuppStrictBound (algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMap K F c)
        = S.finsuppStrictBound ((algebraMapMvPolynomial_3 D b mvPolynomialInProof i j - algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl) + (algebraMapMvPolynomial_3 D b mvPolynomialInProof i0 j0Impl - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.finsuppStrictBound.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, hcnImpl, spanIdentity_13, fun d i j hi hj hmi hmjImpl => ?_⟩
  obtain ⟨u1, primrecGtUnpair⟩ := up d i j hi hj hmi hmjImpl
  exact oneStrictBound_2 S d (spanIdentity_13 i j hi hj u1 primrecGtUnpair)

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.HaveIComapIdentity -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem haveIComapIdentity_3 : ProConditionAvoidsCentersCondition_2 := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, hAddEqBy⟩ ⟨d1, d2⟩
  have := hR.comapIdentity_2
  obtain ⟨C, hx, hz, -⟩ := hR.basicInProof h2
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨m, cm, hm⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2 : addSubgroupLam (2 : subringInProof_32 K (a 1))).pNeNatDegree four_pos
  have nm : mvPolynomialInProof_3 (1 / 4) = pairedWronskianRatio m := (pow_left_inj₀ (mPos_2 _).le (isOfFinOrderLeSpan _) four_ne_zero).1 (by
    rw [mvPolynomialEqPow_2 _ 4 1 (by norm_num), ← primrecSuccNonneg_2, hm, C.n2Impl, pow_one])
  obtain ⟨k, algebraMapIdentity_6, mulIdentity_16⟩ := cm.val
  rw [nm, mulIdentity_16, siImpl, ← hz] at d1
  rw [nm, mulIdentity_16, indepConditionFlow, ← hx] at d2
  replace d1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio m := d1.isUnitIffEval.trans mulIdentity_16.ge
  replace d2 : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio m := d2.isUnitIffEval.trans mulIdentity_16.ge
  obtain ⟨s, hs, -, valuationLtIsAlgebraic⟩ := cm.mulIdentity_10 d1
  obtain ⟨r, hr, -, grImpl⟩ := cm.mulIdentity_10 d2
  replace valuationLtIsAlgebraic := valuationLtIsAlgebraic 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.intermediateFieldGt)); decide))
  replace grImpl := grImpl 1 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt)); decide))
  have N : matrixInProof_2 C m 1 s (r - s) :=
    ⟨cm, addSubgroupLam.ackMembership, valuationLtIsAlgebraic, by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | apply subgroupEquiv.intermediateFieldGt)); decide), by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.aevalIdentity_8 grImpl
  have p0 : 0 < ‖k‖ := (nonnegativePos N.valueNeZero_2).trans_eq mulIdentity_16
  have mvPolynomialInProof : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have submoduleInProof_54 : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using placeMax.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← algebraMapIdentity_6]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (submoduleInProof_54 k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have b1Impl : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (submoduleInProof_54 (-c / k))
    have b2Impl := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le b1Impl (submoduleInProof_54 (-c / k))) (submoduleInProof_54 c))
    have b3Impl := mul_lt_one_of_lt_of_le u1 b1Impl
    rw [← map_mul] at b2Impl b3Impl
    convert u.map_add_lt b2Impl b3Impl using 2
    rw [map_mul, map_add]; ring
  have g2 : subgroupEquiv 2 (r ^ 2 + r * sumIffAeval K (a 1)) := by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  have h5 := (C.spec.val 2 _ _ u c _ g2 (isOfFinOrderLeSpan _) (sqrtBoundLeRfl le_rfl) hu u1 hAddEqBy h4).trans_lt h1
  have k1Impl : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← mulIdentity_16, ← primrecSuccNonneg_2, hm, C.n2Impl]; norm_num)
  have b1Impl : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← mulIdentity_16, ← nm]; exact c1
  have b2Impl : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b k1Impl)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le b1Impl (one_le_mul_of_one_le_of_one_le b1Impl b2Impl))

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.HaveICharZero -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem mvPolynomialEqPow_12 (q : ℝ) (n m : ℕ) (h : q * n = m) : mvPolynomialInProof_3 q ^ n = (1 / 2) ^ m := by
  rw [mvPolynomialInProof_3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem haveICharZero_11 : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB coreInProof_100 hN hR pderivInProof_11 hCt flatAlgebraMap hcyc
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hFMembership : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have hNormIdentity_59 : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at hNormIdentity_59; exact zero_ne_one hNormIdentity_59
  obtain ⟨p, q, ε, p0, q0, ε0, hPowIdentity_276, e0, e1, e3Impl⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 0 = a 0 ∧
      FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [FourTermEighthPowers.evalEqZero_3], by simp [FourTermEighthPowers.evalEqZero_3]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [FourTermEighthPowers.evalEqZero_3], by simp [FourTermEighthPowers.evalEqZero_3]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, hNormIdentity_59, rfl, by simp [FourTermEighthPowers.evalEqZero_3], by simp [FourTermEighthPowers.evalEqZero_3]⟩
  set b := FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a with hb
  have constantCoeffEqAdd : FourTermEighthPowers.SubMatrixRelEqCases D b := by
    have h := (pderivInProof_11 K F D (C.S C.root).finsuppStrictBound (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).subgroupEquivIdentity hFMembership hS (i, false)).1
    simpa [FourTermEighthPowers.subMemSubmodule, FourTermEighthPowers.resultantIffRoots] using h
  have analyticAtGtPolynomial : ∀ j, a j ≠ 0 := hS.ne
  have hAlgebraMapNeMapNeZero_16 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have hMulDivMulLeftIdentity : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, e3Impl, mul_div_mul_left _ _ hAlgebraMapNeMapNeZero_16, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := InvMemClassProdEqMulTheory.placeLtOne_2 hD (constantCoeffEqAdd.ne 3) (constantCoeffEqAdd.atTopAlgebraMap 0 3 (by decide))
  have valueNeZero_50 : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (analyticAtGtPolynomial j)
  have isUnitInProof_125 : u (algebraMap K F ε) = 1 := InvMemClassProdEqMulTheory.algebraMapEqOne_4 hu ε0
  have hByIdentity_730 : u (a 0) < u (a q) := by
    have h := mulStrictBound_3 hu0 ((Valuation.ne_zero_iff u).2 (constantCoeffEqAdd.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (constantCoeffEqAdd.ne 3), one_mul, e0, e3Impl, map_mul, isUnitInProof_125, one_mul] at h
    exact h
  have hq : u (a q) = maxCoordinateValuation u a := (max_eq_right hByIdentity_730.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = maxCoordinateValuation u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) hByIdentity_730.ne
  have hMulIdentity_518 : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (valueNeZero_50 u q)]
  have hNormOne : u (a 0) < u (a p) := hp ▸ hq ▸ hByIdentity_730
  have hMulIdentity_290 : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := mulStrictBound_3 h (inv_ne_zero (valueNeZero_50 u 0))
    rwa [mul_inv_cancel₀ (valueNeZero_50 u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := InvMemClassProdEqMulTheory.injectiveGt hC hu (div_ne_zero (constantCoeffEqAdd.ne 0) (constantCoeffEqAdd.ne 3)) hu0 hMulIdentity_518.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hMulIdentity_518] at huc
    exact lt_irrefl _ huc
  have hBotIdentity : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, hmkImpl⟩ := coreInProof_100.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, hBotIdentity 0, (InvMemClassProdEqMulTheory.primrecSuccPos hu (analyticAtGtPolynomial 0) z).ne'⟩
    · exact ⟨a q, hBotIdentity q, (InvMemClassProdEqMulTheory.primrecSuccNeg hu (analyticAtGtPolynomial q) (z.trans_lt hByIdentity_730)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ FourTermEighthPowers.rangeEqTop D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))

  have mem : ∀ j k, a j * (a k)⁻¹ ∈ FourTermEighthPowers.algebraMapIff D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    InvMemClassProdEqMulTheory.mulMemUnivImage_2 (by norm_num) (ha j) (ha k)
  have analyticAtEqDet : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (hmkImpl.1 _ (mem p q)).2 c c0 huc
  have submoduleInProof_112 : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (hMulIdentity_290 j h)) ((hmkImpl.1 _ (mem j 0)).1 z)
    have := mulStrictBound_3 h1 (valueNeZero_50 w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (valueNeZero_50 w 0)] at this
  have hAlgebraMapIdentity_167 : w (algebraMap K F ε) = 1 := by
    rw [hw, eqOrNeNeZeroIffEq (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [hPowIdentity_276, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [hPowIdentity_276, norm_one])
  have h01Impl : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, hAlgebraMapIdentity_167, one_mul]; exact submoduleInProof_112 p hNormOne
  have hAddNeZero_2 : w (b 0) < w (b 3) := by rw [e0, e3Impl, map_mul, hAlgebraMapIdentity_167, one_mul]; exact submoduleInProof_112 q hByIdentity_730
  have w2Impl : w 2 = (C.S x).finsuppStrictBound 2 := by
    rw [hw]; exact eqOrNeNeZeroIffEq (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have hOneStrictBound_8 : w 2 < 1 := by rw [w2Impl]; simpa using (C.S x).small
  have hZImpl : FourTermEighthPowers.MaxNonnegativeFullCondition D w ((C.S x).δ d) b X := ((flatAlgebraMap x).1.2.2.2 d).1
  have hL : w 2 * FourTermEighthPowers.inlIdentityInr D w b ^ 2 ≤ X := by rw [w2Impl, hw, (flatAlgebraMap x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := powStrictBound_29 hOneStrictBound_8 constantCoeffEqAdd h01Impl hAddNeZero_2 hZImpl hL
  have hValuationDistinct_42 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (constantCoeffEqAdd.ne 3)
  have hAlgebraMapIdentity_202 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← analyticAtEqDet, e1, e3Impl, map_mul, map_mul, map_mul, hAlgebraMapIdentity_167, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (valueNeZero_50 w q)]
  have submoduleSubmoduleGt : w (algebraMap K F c) < 1 := aLtB_2 (by rw [one_mul, ← hAlgebraMapIdentity_202]; exact f1)
  have mvPolynomialSubmoduleMatrixGt : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine aLeB_25 (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 hValuationDistinct_42)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [hAlgebraMapIdentity_202, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).finsuppStrictBound (algebraMap K F c) := by
    rw [hw]; exact eqOrNeNeZeroIffEq (C.S x) d ((C.S x).const d c)
  have hNormEqBy_19 : ‖c‖ < 1 := by
    by_contra z
    push Not at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (submoduleSubmoduleGt.trans_le this))
  have hNormEqPow_3 : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← w2Impl, map_pow, map_pow, ← wι]; exact mvPolynomialSubmoduleMatrixGt)
  rw [h2, norm_pow] at hNormEqPow_3
  have submoduleIdentity_108 : mvPolynomialInProof_3 (1 / 4) ^ 4 = 1 / 2 := by rw [mvPolynomialEqPow_12 (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [hMulDivMulLeftIdentity]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (submoduleIdentity_108 ▸ hNormEqPow_3),
    hNormEqBy_19.le⟩

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.HaveIComapIdentity3 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem haveIComapIdentity_2 : LatticeIndexCardCarrierCoordinate := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, q1Impl, q2Impl, q3Impl⟩, k₂, x₂, q4Impl, q5, q6⟩
  have := hR.comapIdentity_2
  obtain ⟨C, hx, hz, -⟩ := hR.basicInProof h2
  have two : ((2 : subringInProof_32 K (a 1)) : F) = 2 := map_ofNat (subringInProof_32 K (a 1)).subtype 2
  have rtImpl : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧
      pairedWronskianRatio g = ‖c‖ ∧ pairedWronskianRatio (g ^ n) = pairedWronskianRatio (2 : subringInProof_32 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio g = ‖c‖ :=
      ⟨toSubringInProof c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), toSubringInProof_4 _ _, rfl, nonnegativeEqNorm _ _⟩
    refine ⟨g, a1, a2, a3, nonnegativeIdentity_2 ?_⟩
    rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.n2Impl]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨toSubringInProof c (this.trans (max_le h.le le_rfl)), toSubringInProof_4 _ _, rfl⟩
  obtain ⟨ω, finiteIndexInProof_32, hω⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2 : addSubgroupLam (2 : subringInProof_32 K (a 1))).pNeNatDegree (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have padicIntDistinct : addSubgroupLam w := hw ▸ finiteIndexInProof_32.pow 2
  have mulIdentity_213 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have finsuppStrictBound : w ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using mulIdentity_213.symm)
  have hLogEqBy_40 : max (mvPolynomialInProof_3 (7 / 4)) 0 = pairedWronskianRatio (w ^ 14) := by
    rw [max_eq_left (mPos_2 _).le, hw, ← pow_mul, primrecSuccNonneg_2,
      intCard (isOfFinOrderLeSpan _) (by rw [← primrecSuccNonneg_2, hω, C.n2Impl]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : subringInProof_32 K (a 1)}, addSubgroupLam g → pairedWronskianRatio (g ^ 4) = pairedWronskianRatio (2 : subringInProof_32 K (a 1)) → ∃ p, addSubgroupLam p ∧ g = w ^ 2 * p ∧ pairedWronskianRatio p = 1 :=
    fun {g} cg h => by
      have e : pairedWronskianRatio (g ^ 4) = pairedWronskianRatio ((w ^ 2) ^ 4) := h.trans (congrArg pairedWronskianRatio (by linear_combination -mulIdentity_213))
      have e' := nonnegativeBound_2 four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (padicIntDistinct.pow 2).mulIdentity_10 (nonnegativeBound_2 four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (succGt _) (le_of_not_gt fun b => e'.not_gt ((padicIntDistinct.pow 2).valuationStrictBound_2 (pow_ne_zero 2 finsuppStrictBound) b))⟩
  obtain ⟨μ, twoInProof, specOfHom, hZDistinct_2, modelInProof_4⟩ := rtImpl v 8 (by norm_num) v1
  replace modelInProof_4 := modelInProof_4.trans (congrArg pairedWronskianRatio mulIdentity_213.symm)
  have modelInProof_5 : pairedWronskianRatio μ = pairedWronskianRatio w := le_antisymm (nonnegativeBound_2 (by norm_num) modelInProof_4.le) (nonnegativeBound_2 (by norm_num) modelInProof_4.ge)
  have p0 : 0 < pairedWronskianRatio μ := (nonnegativePos finsuppStrictBound).trans_eq modelInProof_5.symm
  have hμ : pairedWronskianRatio μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← primrecSuccNonneg_2, modelInProof_4, mulIdentity_213, C.n2Impl]; norm_num)
  rw [← hZDistinct_2, ← specOfHom, siImpl, ← hz] at v2
  rw [← hZDistinct_2, ← specOfHom, indepConditionFlow, ← hx] at v3
  replace v2 : pairedWronskianRatio (C.z - 1 - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v2.isUnitIffEval h2 p0
  replace v3 : pairedWronskianRatio (C.x - sumIffAeval K (a 1) - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v3.isUnitIffEval h2 p0
  have m1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v2.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  have prodEqMul : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v3.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  obtain ⟨b, hb, -⟩ := twoInProof.mulIdentity_10 m1
  obtain ⟨b', hb', -⟩ := twoInProof.mulIdentity_10 prodEqMul
  obtain ⟨K₁, c1, e1⟩ := un k₁ q1Impl
  obtain ⟨K₂, c3Impl, e2⟩ := un k₂ q4Impl
  obtain ⟨X₁, ofNatCond, e3Impl, -, wittVector⟩ := rtImpl x₁ 4 (by norm_num) q2Impl
  obtain ⟨X₂, ofNatCond_2, e4, -, u4⟩ := rtImpl x₂ 4 (by norm_num) q5
  obtain ⟨p, cp, rfl, valuationIdentity_7⟩ := fr ofNatCond wittVector
  obtain ⟨q, isAdicCompleteIdeal, rfl, instValuationSubringMax⟩ := fr ofNatCond_2 u4
  rw [← hx, ← hz, ← e1, ← e3Impl] at q3Impl
  rw [← hx, ← hz, ← e2, ← e4] at q6
  replace q3Impl : pairedWronskianRatio (C.x ^ 2 + K₁ * sumIffAeval K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ pairedWronskianRatio (w ^ 14) := (q3Impl.maxBound_2 h2).trans_eq hLogEqBy_40
  replace q6 : pairedWronskianRatio (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * sumIffAeval K (a 1))) ≤ pairedWronskianRatio (w ^ 14) := (q6.maxBound_2 h2).trans_eq hLogEqBy_40
  obtain ⟨r, hr, -⟩ := (padicIntDistinct.pow 14).mulIdentity_10 q3Impl
  obtain ⟨s, hs, -⟩ := (padicIntDistinct.pow 14).mulIdentity_10 q6
  obtain ⟨z1Impl, z2Impl, al, f1, f2, d1, d2, d3, mulLePow, valuationIdentity_8, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem⟩ := C.fullEqSingle (a := b) (b := b') (s := s) twoInProof
    (by linear_combination hb) (by linear_combination hb')
    (twoInProof.nonnegativeLtOne ((congrArg pairedWronskianRatio (by linear_combination -hb)).trans_lt v2))
    (twoInProof.nonnegativeLtOne ((congrArg pairedWronskianRatio (by linear_combination -hb')).trans_lt v3)) padicIntDistinct mulIdentity_213 modelInProof_5 cp isAdicCompleteIdeal c1 c3Impl valuationIdentity_7 instValuationSubringMax hr
    (by linear_combination hs)
  obtain ⟨y1Impl, y2, -, -, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := htdefLeTrans C d1 d2 d3 mulLePow valuationIdentity_8 g1 g2 continuousLinearMapInProof (prodEqMul.trans_lt hμ) (m1.trans_lt hμ) subgroupInProof_2 decayLog liftExistsNatGe impLieMem
  refine boxCondition_11 a hR.1.one y1Impl y2 al (congrArg Subtype.val j1Impl) (congrArg Subtype.val j2Impl)
    ((congrArg Subtype.val continuousLinearMapInProof).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val hValuationSubringGtPowerSeries
  · rw [← hx, ← hz]; exact congrArg Subtype.val hPowerSeriesGt

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.AlgebraicClosureLt -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

theorem matrixLow : ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → CondSuccCondition K a (mvPolynomialInProof_3 (1 / 2)) →
    CondSuccCondition K a (mvPolynomialInProof_3 (7 / 4)) := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, ⟨s, hs⟩, ⟨k, k', hβ⟩, j, hj⟩ ⟨⟨k₁, x₁, q1Impl, q2Impl, q3Impl⟩, k₂, x₂, q4Impl, q5, q6⟩
  have := hR.comapIdentity_2
  obtain ⟨C, hx, hz, hp, -⟩ := hR.basicInProof h2
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have le : ∀ {g : F} {q : ℝ}, Le K (a 1) g (mvPolynomialInProof_3 q) → isUnitIffEval K (a 1) g ≤ mvPolynomialInProof_3 q := fun h =>
    (h.maxBound_2 h2).trans (max_le le_rfl (mPos_2 _).le)
  have l1 : ∀ q : ℝ, 0 ≤ q → mvPolynomialInProof_3 q ≤ 1 := fun q h => Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 h)
  have lift : ∀ c : K, ‖c‖ ≤ 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio g = ‖c‖ :=
    fun c h => ⟨toSubringInProof c h, toSubringInProof_4 _ _, rfl, nonnegativeEqNorm _ _⟩
  have two : ((2 : subringInProof_32 K (a 1)) : F) = 2 := map_ofNat (subringInProof_32 K (a 1)).subtype 2
  have rtImpl : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧
      pairedWronskianRatio g = ‖c‖ ∧ pairedWronskianRatio (g ^ n - 2) < pairedWronskianRatio (2 : subringInProof_32 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ := lift c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
      (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num))))
    refine ⟨g, a1, a2, a3, ?_⟩
    rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.n2Impl]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : subringInProof_32 K (a 1), addSubgroupLam g ∧ (g : F) = algebraMap K F c ∧ pairedWronskianRatio (g - 1) < 1 := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    obtain ⟨g, a1, a2, -⟩ := lift c (this.trans (max_le h.le le_rfl))
    rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one, ← a2] at h
    exact ⟨g, a1, a2, h⟩
  obtain ⟨ω, finiteIndexInProof_32, hω⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2 : addSubgroupLam (2 : subringInProof_32 K (a 1))).pNeNatDegree (n := 16) (by norm_num)
  have f1 : pairedWronskianRatio ω ^ 16 = 1 / 2 := by rw [← primrecSuccNonneg_2, hω, C.n2Impl]
  obtain ⟨al, halImpl⟩ : ∃ al, al = ω ^ 4 := ⟨_, rfl⟩
  have caImpl : addSubgroupLam al := halImpl ▸ finiteIndexInProof_32.pow 4
  have a4Impl : al ^ 4 = 2 := by rw [halImpl, ← hω]; ring
  have hMvPolynomialEqNonnegative : ∀ (q : ℝ) (m : ℕ), q * (16 : ℕ) = (4 * m : ℕ) → mvPolynomialInProof_3 q = pairedWronskianRatio (al ^ m) := fun q m e => by
    rw [halImpl, ← pow_mul, primrecSuccNonneg_2, intCard (isOfFinOrderLeSpan _) f1 q _ e]
  have a0 : al ≠ 0 := by rintro rfl; exact C.valueNeZero_38 (by simpa using a4Impl.symm)
  have aevalMemSubmodule : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w al = 0 := fun R w => pow_eq_zero_iff four_ne_zero |>.1 (by
    rw [← map_pow, a4Impl, map_ofNat, (R.G w).two])
  have fr : ∀ {g : subringInProof_32 K (a 1)}, addSubgroupLam g → pairedWronskianRatio (g ^ 4 - 2) < pairedWronskianRatio (2 : subringInProof_32 K (a 1)) → ∃ p, addSubgroupLam p ∧ g = al * p ∧
      ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w p = 1 := fun {g} cg h => by
    obtain ⟨p, rfl, cp, -⟩ := caImpl.mulIdentity_10 (nonnegativeBound_2 four_ne_zero ((nonnegativeIdentity_2 h).trans (congrArg pairedWronskianRatio a4Impl.symm)).le)
    refine ⟨p, cp cg, rfl, fun R w => KillingFormToSubmoduleCondition.valuationBound_3 (R.G w) 2 _ 1 ?_⟩
    have := R.z ((addSubgroupLam.contDiffAtEqFderiv_2 2).nonnegativeLtOne (g := p ^ 4 - 1) ((congrArg pairedWronskianRatio (by linear_combination -p ^ 4 * a4Impl)).trans_lt h)) w
    rw [map_sub, map_pow, map_one] at this
    linear_combination this
  obtain ⟨μ, twoInProof, specOfHom, hZDistinct_2, modelInProof_4⟩ := rtImpl v 8 (by norm_num) v1
  replace modelInProof_4 := nonnegativeIdentity_2 modelInProof_4
  have hμ : pairedWronskianRatio μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← primrecSuccNonneg_2, modelInProof_4, C.n2Impl]; norm_num)
  have valueNeZero_2 : μ ≠ 0 := by rintro rfl; exact (nonnegativePos C.valueNeZero_38).ne (by simpa [evalEqZero_25] using modelInProof_4)
  rw [← hZDistinct_2, ← specOfHom, siImpl, ← hz] at v2
  rw [← hZDistinct_2, ← specOfHom, indepConditionFlow, ← hx] at v3
  replace v2 : pairedWronskianRatio (C.z - 1 - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v2.isUnitIffEval h2 (nonnegativePos valueNeZero_2)
  replace v3 : pairedWronskianRatio (C.x - sumIffAeval K (a 1) - μ * (1 + sumIffAeval K (a 1))) < pairedWronskianRatio μ := v3.isUnitIffEval h2 (nonnegativePos valueNeZero_2)
  have m1 : pairedWronskianRatio (C.z - 1) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v2.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  have prodEqMul : pairedWronskianRatio (C.x - sumIffAeval K (a 1)) ≤ pairedWronskianRatio μ := (congrArg pairedWronskianRatio (by ring)).trans_le (addGt_3 v3.le (nonnegativeBound μ (1 + sumIffAeval K (a 1))))
  have maxLeMaxRightMap : pairedWronskianRatio (2 : subringInProof_32 K (a 1)) < pairedWronskianRatio (μ ^ 4) := modelInProof_4.symm.trans_lt ((congrArg pairedWronskianRatio (by ring)).trans_lt
    ((twoInProof.pow 4).valuationStrictBound_2 (pow_ne_zero 4 valueNeZero_2) ((nonnegativeBound μ (μ ^ 3)).trans_lt hμ)))
  obtain ⟨φ, b, δ, N⟩ := C.dNotMemAdjoin twoInProof maxLeMaxRightMap.le m1 prodEqMul
  have hφ : pairedWronskianRatio (φ ^ 4) < 1 := (nonnegativeEqDet (g := 1) (by
    rw [one_pow, nonnegativeEqOne, ← pow_mul]; exact (twoInProof.pow 4).nonnegativeLtOne ((congrArg pairedWronskianRatio N.two.symm).trans_lt maxLeMaxRightMap))).trans_eq nonnegativeEqOne
  have submatrixInProof : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w C.x = R.T w := fun R w => by
    have := R.z (prodEqMul.trans_lt hμ) w; rwa [map_sub, sub_eq_zero] at this
  have algebraMapEqSingle : ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w C.z = 1 := fun R w => by
    have := R.z (m1.trans_lt hμ) w; rwa [map_sub, map_one, sub_eq_zero] at this
  have sep : ∀ (n : ℕ) (R : KillingFormToSubmoduleCondition K (a 1)) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨b1Impl, b2Impl⟩ := submoduleCompletion.zero' (R.submoduleMembership_4 w) hy ((submoduleCompletion.H.comapIdentity hx).mul (submoduleCompletion.H.sumIffAeval.pow n)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G w).two, mul_zero, neg_zero])) e)
    exact ⟨(mul_eq_zero.1 b2Impl).resolve_right (pow_ne_zero n (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 w))), b1Impl⟩
  rw [← hz] at hβ
  replace hβ := le hβ
  have mulIdentity_16 : ∀ i, ‖![k, k'] i‖ ≤ 1 := fun i => (aevalEqZero_4 R₀ ![sumIffAeval K (a 1) ^ 8, 1] R₀.root (fun c hc e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (sep 7 R₀ _ _ (hc 0) _ (hc 1) (by simpa using e))) ![k, k'] i).trans (by
      rw [Fin.sum_univ_two]
      refine (congrArg (isUnitIffEval K (a 1)) ?_).trans_le (constantCoeffEqAdd (succGt (C.z ^ 8)) (hβ.trans (l1 _ (by norm_num))))
      show algebraMap K F k * a 1 ^ 8 + algebraMap K F k' * 1 = (C.z : F) ^ 8 - _
      ring)
  obtain ⟨κ, hCardLeR_2, hCardEquiv, -⟩ := lift k (mulIdentity_16 0)
  obtain ⟨κ', hLiftMulIdentity, hLiftMulIdentity_2, -⟩ := lift k' (mulIdentity_16 1)
  rw [← hp, ← hx, ← hz] at hj
  replace hj := le hj
  obtain ⟨j₀, cjImpl, argInProof, -⟩ := lift j (by
    have b2Impl := constantCoeffEqAdd (succGt C.p) (hj.trans (l1 _ (by norm_num)))
    have b3Impl : isUnitIffEval K (a 1) ((C.x : F) * C.z) = 1 := ((congrArg pairedWronskianRatio (mul_one (C.x * C.z)).symm).trans (C.mvPolynomialIffMatrix fun R v => by
      rw [map_mul, submatrixInProof, algebraMapEqSingle, mul_one]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v))).trans nonnegativeEqOne
    rwa [sub_sub_cancel, mul_assoc, placeEq, b3Impl, mul_one] at b2Impl)
  rw [← hCardEquiv, ← hLiftMulIdentity_2] at hβ
  rw [← argInProof] at hj
  have hDepthEqBy := C.mulLeAck_3 cjImpl hCardLeR_2 hLiftMulIdentity hβ hj
  rw [hMvPolynomialEqNonnegative (13 / 4) 13 (by norm_num)] at hDepthEqBy
  replace hj : pairedWronskianRatio (C.p - j₀ * C.x * C.z) < pairedWronskianRatio (2 : subringInProof_32 K (a 1)) := (hj.trans_eq (hMvPolynomialEqNonnegative _ 6 (by norm_num))).trans_lt
    ((congrArg pairedWronskianRatio (by linear_combination al ^ 2 * a4Impl)).trans_lt ((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 (g := al * al) C.valueNeZero_38
      ((R₀.ker _).2 fun w => by rw [map_mul, aevalMemSubmodule, zero_mul])))
  obtain ⟨K₁, c1, e1, u1⟩ := un k₁ q1Impl
  obtain ⟨K₂, c3Impl, e2, primrecGtUnpair⟩ := un k₂ q4Impl
  obtain ⟨X₁, ofNatCond, e3Impl, -, wittVector⟩ := rtImpl x₁ 4 (by norm_num) q2Impl
  obtain ⟨X₂, ofNatCond_2, e4, -, u4⟩ := rtImpl x₂ 4 (by norm_num) q5
  obtain ⟨p, cp, rfl, residueEqZero⟩ := fr ofNatCond wittVector
  obtain ⟨q, isAdicCompleteIdeal, rfl, aevalIff_2⟩ := fr ofNatCond_2 u4
  rw [← hx, ← hz, ← e1, ← e3Impl] at q3Impl
  rw [← hx, ← hz, ← e2, ← e4] at q6
  replace q3Impl : pairedWronskianRatio (C.x ^ 2 + K₁ * sumIffAeval K (a 1) ^ 2 - al * p * C.z) ≤ pairedWronskianRatio (al ^ 2) :=
    (le q3Impl).trans_eq (hMvPolynomialEqNonnegative _ 2 (by norm_num))
  replace q6 : pairedWronskianRatio (C.z ^ 2 + K₂ * 1 ^ 2 - al * q * (C.x * sumIffAeval K (a 1))) ≤ pairedWronskianRatio (al ^ 2) :=
    (le q6).trans_eq (hMvPolynomialEqNonnegative _ 2 (by norm_num))
  obtain ⟨r, hr, -, grImpl⟩ := (caImpl.pow 2).mulIdentity_10 q3Impl
  obtain ⟨s', hs', -, valuationLtIsAlgebraic⟩ := (caImpl.pow 2).mulIdentity_10 q6
  replace grImpl := grImpl 2 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide))
  replace valuationLtIsAlgebraic := valuationLtIsAlgebraic 2 (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide))
  obtain ⟨d1, d2, cardIdentity_14, cardIdentity_32, -, -, oneMemPow⟩ := C.nonnegativeStrictBound_3 (f := sumIffAeval K (a 1) ^ 2) (f' := C.z) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption)); decide))
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, algebraMapEqSingle, mul_one] at e)) grImpl
  obtain ⟨d3, mulLePow, mulBoundInProof_235, hMulBoundPowBound, -, -, powBoundInProof⟩ := C.nonnegativeStrictBound_3 (f := 1) (f' := C.x * sumIffAeval K (a 1)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.mul)); decide))
    (fun R w x hx y hy e => (sep 1 R w y hy x hx (by
      rw [map_one, map_mul, submatrixInProof] at e; linear_combination e)).symm) valuationLtIsAlgebraic
  have r1 : ∀ {g : subringInProof_32 K (a 1)} (d : subringInProof_32 K (a 1)), pairedWronskianRatio (g - 1) < 1 → ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w (g - al ^ 2 * d) = 1 :=
    fun d h R w => by
      have := R.z h w
      simp only [map_sub, map_mul, map_pow, map_one] at this ⊢
      rw [aevalMemSubmodule]; linear_combination this
  have r2 : ∀ {g : subringInProof_32 K (a 1)} (d : subringInProof_32 K (a 1)), (∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w g = 1) →
      ∀ (R : KillingFormToSubmoduleCondition K (a 1)) w, R.ρ w (g + al * d) = 1 := fun d h R w => by rw [map_add, map_mul, h, aevalMemSubmodule, zero_mul, add_zero]
  have h7 := hs.isUnitIffEval h2 one_pos
  have M : subringInProof_4 C al (p + al * d2) (q + al * mulLePow) (K₁ - al ^ 2 * d1) (K₂ - al ^ 2 * d3)
      (r - (d1 * sumIffAeval K (a 1) ^ 2 + d2 * C.z)) (s' - (d3 * 1 + mulLePow * (C.x * sumIffAeval K (a 1)))) j₀ :=
    ⟨caImpl, by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.mul), by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.mul), by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul | apply addSubgroupLam.pow), by (repeat' with_reducible first | assumption | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.mul | apply addSubgroupLam.pow), cjImpl, a4Impl, fun R w => ⟨r2 _ residueEqZero R w, r2 _ aevalIff_2 R w, r1 _ u1 R w, r1 _ primrecGtUnpair R w, (by
      have b1Impl := R.z (hj.trans (by rw [C.n2Impl]; norm_num)) w
      have b2Impl := R.z C.speed w
      simp only [map_sub, map_mul] at b1Impl b2Impl
      rw [submatrixInProof, algebraMapEqSingle] at b1Impl b2Impl
      exact mul_right_cancel₀ (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 w)) (by linear_combination b2Impl - b1Impl)), submatrixInProof R w, algebraMapEqSingle R w, aevalMemSubmodule R w⟩,
    by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide), by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide), by linear_combination hr, by linear_combination hs', hDepthEqBy.1, hDepthEqBy.2,
    fun L π S y₀ y₁ hL twoInProof_3 hπ g0Impl g1 e => by
      have gp := C.gp
      refine C.subInProof L μ π _ (j₀ * y₀ - sumIffAeval K (a 1) * C.p) (j₀ * y₁ + C.p) hL twoInProof_3 maxLeMaxRightMap.le m1 prodEqMul
        (((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 C.valueNeZero_38 ((congrArg pairedWronskianRatio (pow_two μ)).trans_lt ((nonnegativeBound _ _).trans_lt hμ))).trans_le hπ)
        (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | apply subgroupEquiv.add | apply subgroupEquiv.mul)); decide)) (((congrArg pairedWronskianRatio (by rw [e]; ring)).trans_le (N.nonnegativeLeMax j₀)).trans_lt
        ((max_lt (((twoInProof.pow 8).valuationStrictBound_2 (pow_ne_zero 8 valueNeZero_2) hφ).trans_eq modelInProof_4) hj).trans_le hπ)),
    ⟨⟨s, (pow_le_one_iff_of_nonneg (valueNonneg_64 _) two_ne_zero).1 (by rw [← powIdentity_100]; simpa using ad h7.le oneBound_82)⟩, h7⟩,
    oneMemPow, powBoundInProof⟩
  have fin : ∀ {k p x y z r : subringInProof_32 K (a 1)}, addSubgroupLam k → addSubgroupLam p → (∀ w, R₀.ρ w k = 1) → (∀ w, R₀.ρ w p = 1) →
      x ^ 2 + k * y ^ 2 - al * p * z = al ^ 2 * r → pairedWronskianRatio r ≤ pairedWronskianRatio (al ^ 5) → arithmeticAbelianHeights_3 K (a 1) (x : F) y z (mvPolynomialInProof_3 (7 / 4)) := by
    rintro k p x y z r ⟨k₀, algebraMapIdentity_6⟩ cp b1Impl b2Impl e b3Impl
    obtain ⟨c, polynomialEqMvPolynomial⟩ := caImpl.mul cp
    refine ⟨k₀, c, ?_, ?_, sqrtBoundLeRfl ?_⟩
    · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_one, ← algebraMapIdentity_6]
      exact (R₀.ker (k - 1)).2 fun w => by rw [map_sub, b1Impl, map_one, sub_self]
    · rw [← ofRealEqComapIdentity (t := a 1), map_sub, map_pow, map_ofNat, ← polynomialEqMvPolynomial, ← two, ← C.n2Impl]
      exact (congrArg pairedWronskianRatio (show (al * p) ^ 4 - 2 = 2 * (p ^ 4 - 1) by linear_combination p ^ 4 * a4Impl)).trans_lt
        ((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 C.valueNeZero_38 ((R₀.ker _).2 fun w => by rw [map_sub, map_pow, b2Impl, map_one, one_pow, sub_self]))
    · rw [← algebraMapIdentity_6, ← polynomialEqMvPolynomial, hMvPolynomialEqNonnegative _ 7 (by norm_num), show al ^ 7 = al ^ 2 * al ^ 5 by ring, (caImpl.pow 2).primrecSuccNonneg_3]
      exact ((congrArg pairedWronskianRatio e).trans ((caImpl.pow 2).primrecSuccNonneg_3 r)).trans_le (mul_le_mul_of_nonneg_left b3Impl (isOfFinOrderLeSpan _))
  rw [CondSuccCondition, ← hx, ← hz]
  exact ⟨fin M.matrixInProof_23 M.cp (r1 _ u1 R₀) (r2 _ residueEqZero R₀) M.ha M.natDegreeNeEval.1, fin (x := C.z) (y := 1) (z := C.x * sumIffAeval K (a 1)) M.cl M.isAdicCompleteIdeal
    (r1 _ primrecGtUnpair R₀) (r2 _ aevalIff_2 R₀) (by linear_combination M.hc) M.natDegreeNeEval.2⟩

theorem rpowLtRpowOfExponentLtOneLtTwo : SubDegLowFlagData := fun K F _ _ _ _ _ _ D a la h2 h c n =>
  ⟨_, Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num), matrixLow K F D a la h2 h c n⟩
theorem algebraicClosureLt : CharZeroIntermediateFieldCondition_2 := fun K F _ _ _ _ _ _ D a la h2 h c _ hr ⟨⟨k, x, a1, a2, a3⟩, k', x', b1Impl, b2Impl, b3Impl⟩ =>
  matrixLow K F D a la h2 h c ⟨⟨k, x, a1, a2, fun w hw c hc => a3 w hw c (hr.le.trans hc)⟩,
    k', x', b1Impl, b2Impl, fun w hw c hc => b3Impl w hw c (hr.le.trans hc)⟩

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.InterCondition -/
section
namespace Arithmetic.TwoAdicEighthPowers

theorem interCondition_3 : InterCondition :=
  interCondition_2 arithmeticInProof_196 binaryPolynomial_12 mvPolynomialHaveI_3 haveICharZero_11 hfHg mvPolynomialMax mvPolynomialAlgebraMap_10

end Arithmetic.TwoAdicEighthPowers
end

import Conjectures.Goldbach.Ogp14SecondUnion14.Determinant

open WeierstrassCurve hiding IsIntegral
open OAI.NumberTheory.Transcendence Arith Local Affine FiniteLevel Polynomial
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {field : Type} [Field field] [DecidableEq field] {value : Type}
  [LinearOrderedCommGroupWithZero value]

omit [DecidableEq field] in
lemma integral_root (ring : ValuationSubring field) (poly : Polynomial ring) (arg : field)
    (unit : IsUnit poly.leadingCoeff) (root : aeval arg poly = 0) : arg ∈ ring := by
  obtain ⟨coeff,eq⟩ := unit
  have integral : IsIntegral ring arg := by
    refine ⟨poly * C (↑coeff⁻¹ : ring),?_,?_⟩
    · rw [Monic,leadingCoeff_mul,leadingCoeff_C,← eq]
      exact coeff.val_inv
    · rw [← aeval_def,map_mul,root,zero_mul]
  obtain ⟨val,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  exact val.property

lemma torsion_integral (valuation : Valuation field value) {ec : WeierstrassCurve field}
    [WeierstrassCurve.IsIntegral valuation.valuationSubring ec] (ell : ℕ)
    (unit : IsUnit (ell : valuation.valuationSubring)) {absc ord : field}
    (good : ec.toAffine.Nonsingular absc ord) (zero : ell • Point.some absc ord good = 0) :
    valuation absc ≤ 1 := by
  let base := integralModel valuation.valuationSubring ec
  have root := (WeierstrassCurve.eval_ΨSq_eq_zero_iff_zsmul_eq_zero ec good (ell : ℤ)).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by rwa [natCast_zsmul]))
  have eq : base.baseChange field = ec := by
    obtain ⟨witness,same⟩ : ∃ witness : WeierstrassCurve valuation.valuationSubring,
        ec = witness.baseChange field := WeierstrassCurve.IsIntegral.integral
    unfold base
    rw [integralModel_eq_of_baseChange_eq same.symm]
    exact same.symm
  have eval : aeval absc (base.ΨSq (ell : ℤ)) = 0 := by
    rw [aeval_def,← eval_map,← WeierstrassCurve.map_ΨSq]
    change Polynomial.eval absc ((base.baseChange field).ΨSq _) = _
    rwa [eq]
  apply (valuation.mem_valuationSubring_iff absc).mp
  refine integral_root _ _ _ ?_ eval
  rw [WeierstrassCurve.leadingCoeff_ΨSq _ (by simpa only [Int.cast_natCast] using unit.ne_zero),
    Int.cast_natCast]
  exact unit.pow 2

theorem torsion_reduction_inj (valuation : Valuation field value) {ec : WeierstrassCurve field}
    [WeierstrassCurve.IsIntegral valuation.valuationSubring ec]
    [(integralModel valuation.valuationSubring ec).IsElliptic]
    (ell : ℕ) (unit : IsUnit (ell : valuation.valuationSubring))
    (left right : ec.toAffine.Point) (same : ell • left = ell • right)
    (equal : Point.reductionHom valuation left = Point.reductionHom valuation right) : left = right := by
  have zero : ell • (left-right) = 0 := by rw [smul_sub,same,sub_self]
  have vanish : Point.reductionHom valuation (left-right) = 0 := by rw [map_sub,equal,sub_self]
  apply sub_eq_zero.mp
  rcases (Point.reductionHom_eq_zero_iff valuation _).mp vanish with done | high
  · exact done
  generalize left-right = pt at zero high ⊢
  cases pt with
  | zero => rfl
  | some absc ord good =>
    rw [Point.xCoord_some] at high
    exact (high.not_ge (torsion_integral valuation ell unit good zero)).elim

end Conjectures.Goldbach.Ogp14SecondUnion14_aux

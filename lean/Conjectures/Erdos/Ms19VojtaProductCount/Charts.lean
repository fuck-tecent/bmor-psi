import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Fields_Kaehler
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLogarithmicDifferentialLaws.Geometry_LogDifferential_Basic

/-!
The two logarithmic charts on each factor have opposite numerators
in the differential basis dx / (x (x - 1)).
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open Module IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry (dlog)

variable {K : Type*} [Field K] {I : Type} {x : I → K}

def chart (x : I → K) (a : I → Bool) (i : I) : K :=
  if a i then x i else x i - 1

def other (x : I → K) (a : I → Bool) (i : I) : K :=
  if a i then x i - 1 else x i

theorem chart_ne (h : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (a : I → Bool) (i : I) :
    chart x a i ≠ 0 := by
  unfold chart
  split
  · exact (h i).1
  · exact sub_ne_zero.mpr (h i).2

theorem other_ne (h : ∀ i, x i ≠ 0 ∧ x i ≠ 1) (a : I → Bool) (i : I) :
    other x a i ≠ 0 := by
  unfold other
  split
  · exact sub_ne_zero.mpr (h i).2
  · exact (h i).1

theorem chart_map {L : Type*} [Field L] (e : K →+* L) (a : I → Bool) (i : I) :
    e (chart x a i) = chart (e ∘ x) a i := by
  simp only [chart, Function.comp_apply, apply_ite e, map_sub, map_one]

theorem other_map {L : Type*} [Field L] (e : K →+* L) (a : I → Bool) (i : I) :
    e (other x a i) = other (e ∘ x) a i := by
  simp only [other, Function.comp_apply, apply_ite e, map_sub, map_one]

variable [CharZero K]

theorem chart_det [Fintype I] [DecidableEq I] (hx : IsTranscendenceBasis ℚ x)
    (h : ∀ i, x i ≠ 0 ∧ x i ≠ 1) :
    ∃ b : Basis I K Ω[K⁄ℚ], ∀ a : I → Bool,
      ∏ i, other x a i = b.det (fun i => dlog ℚ (chart x a i)) := by
  let w := fun i => (x i * (x i - 1))⁻¹
  have hw : ∀ i, IsUnit (w i) := fun i =>
    isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero (h i).1 (sub_ne_zero.mpr (h i).2)))
  let b := (kaehlerBasis hx).isUnitSMul hw
  refine ⟨b, ?_⟩
  intro a
  have key (i : I) : dlog ℚ (chart x a i) = other x a i • b i := by
    have h0 := (h i).1
    have h1 := sub_ne_zero.mpr (h i).2
    have hD : KaehlerDifferential.D ℚ K (chart x a i) = KaehlerDifferential.D ℚ K (x i) := by
      unfold chart
      split <;> simp
    rw [dlog, hD]
    simp only [b, Basis.isUnitSMul_apply, kaehlerBasis_apply, smul_smul]
    congr 1
    unfold chart other w
    split <;> field_simp
  simp_rw [key]
  rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]

theorem generated_basis (ha : AlgebraicIndependent ℚ x)
    {L : IntermediateField ℚ K} (hL : L = IntermediateField.adjoin ℚ (Set.range x))
    (z : I → L) (hz : L.val ∘ z = x) : IsTranscendenceBasis ℚ z := by
  rw [IntermediateField.tb_iff]
  refine ⟨AlgebraicIndependent.of_comp L.val (by rw [hz]; exact ha), ?_⟩
  have he : IntermediateField.adjoin ℚ (Set.range z) = ⊤ := by
    apply L.lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    exact (congrArg (fun t => IntermediateField.adjoin ℚ (Set.range t)) hz).trans hL.symm
  exact top_unique (he.ge.trans (le_acl _))

end OAI.NumberTheory.EffectiveVojta.Product

end

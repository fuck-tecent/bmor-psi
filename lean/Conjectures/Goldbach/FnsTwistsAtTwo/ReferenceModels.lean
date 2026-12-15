import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveCertificates
import Conjectures.Goldbach.FnsTwistsAtTwo.FrobeniusLift
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionChange

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates WeierstrassCurve

private abbrev L := AlgebraicClosure ℚ

/-- The certificate row for each additive reference curve.
The first two entries serve as defaults. -/
def additiveReferenceParameter : Fin 7 → Fin 13 := ![0, 0, 12, 0, 10, 11, 8]

/-- The twist parameter of the short Frey model for each additive reference curve. -/
def additiveReferenceTwist : Fin 7 → ℤ := ![1, 1, 1, 1, 1, 2, 2]

/-- Reference two requires a translation and scaling. The other additive reference curves
already have the indicated short model. -/
def additiveReferenceChange (i : Fin 7) : VariableChange ℚ :=
  if i = 2 then ⟨Units.mk0 (1 / 3) (by norm_num), -1 / 3, 0, 0⟩ else 1

theorem reference_two_change_coefficients :
    additiveReferenceChange 2 • referenceCurve 2 = (⟨0, 0, 0, -189, 540⟩ : WeierstrassCurve ℚ) := by
  ext <;> norm_num [additiveReferenceChange, referenceCurve, variableChange_def,
    Units.val_inv_eq_inv_val, Units.val_mk0]

theorem reference_additive_frey_change (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    additiveReferenceChange i • referenceCurve i =
      freyCurve (parameters (additiveReferenceParameter i)).1 (parameters (additiveReferenceParameter i)).2
        (additiveReferenceTwist i) := by
  fin_cases i
  · exact (hi.1 rfl).elim
  · exact (hi.2 rfl).elim
  · change additiveReferenceChange 2 • referenceCurve 2 = _
    rw [reference_two_change_coefficients]
    ext <;> norm_num [freyCurve, parameters, additiveReferenceParameter, additiveReferenceTwist]
  all_goals
    ext <;> norm_num [additiveReferenceChange, referenceCurve, freyCurve, parameters,
      additiveReferenceParameter, additiveReferenceTwist]

/-- Each additive reference curve has the torsion representation of its short Frey model. -/
theorem reference_torsion_congruent_additive_frey (p : ℕ) (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    TorsionCongruent p (referenceCurve i)
      (freyCurve (parameters (additiveReferenceParameter i)).1 (parameters (additiveReferenceParameter i)).2
        (additiveReferenceTwist i)) := by
  rw [← reference_additive_frey_change i hi]
  exact rational_change_torsion_congruent p (additiveReferenceChange i) (referenceCurve i)

theorem additive_reference_twist_dvd_six (i : Fin 7) : additiveReferenceTwist i ∣ 6 := by
  fin_cases i <;> decide

theorem additive_reference_parameter_eq_ten (i : Fin 7) : additiveReferenceParameter i = 10 ↔ i = 4 := by
  fin_cases i <;> decide

theorem additive_reference_class_data (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    (if additiveReferenceTwist i % 2 = 0 then
      (![2, 3, 0, 1] : Fin 4 → Fin 4) (comparisonClass (additiveReferenceParameter i))
    else comparisonClass (additiveReferenceParameter i)) = if i = 2 ∨ i = 6 then 1 else 0 := by
  fin_cases i <;> first | exact (hi.1 rfl).elim | exact (hi.2 rfl).elim | decide

theorem additive_reference_delta_special :
    (parameters (additiveReferenceParameter 4)).1 ^ 2 +
      (parameters (additiveReferenceParameter 4)).2 ^ 3 = (2 : ℤ) ^ 3 := by
  decide

private theorem additive_reference_delta_odd (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) (h₄ : i ≠ 4) :
    Odd ((parameters (additiveReferenceParameter i)).1 ^ 2 +
      (parameters (additiveReferenceParameter i)).2 ^ 3) := by
  fin_cases i <;> first | exact (hi.1 rfl).elim | exact (hi.2 rfl).elim | exact (h₄ rfl).elim | decide

/-- The parity options used by the local root comparison. -/
theorem additive_reference_local_parity (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    let a := (parameters (additiveReferenceParameter i)).1
    let b := (parameters (additiveReferenceParameter i)).2
    Odd (a ^ 2 + b ^ 3) ∨ Odd b := by
  fin_cases i <;> first | exact (hi.1 rfl).elim | exact (hi.2 rfl).elim | decide

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem additive_reference_delta_valuation (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    let a := (parameters (additiveReferenceParameter i)).1
    let b := (parameters (additiveReferenceParameter i)).2
    v ((a : L) ^ 2 + (b : L) ^ 3) = if i = 4 then v (2 : L) ^ 3 else 1 := by
  intro a b
  by_cases h₄ : i = 4
  · have hδ : a ^ 2 + b ^ 3 = (2 : ℤ) ^ 3 := by
      subst i
      exact additive_reference_delta_special
    have hδL : (a : L) ^ 2 + (b : L) ^ 3 = (2 : L) ^ 3 := by exact_mod_cast hδ
    rw [ite_eq_left h₄, hδL, map_pow]
  · have ho : Odd (a ^ 2 + b ^ 3) := additive_reference_delta_odd i hi h₄
    have hv : v (((a ^ 2 + b ^ 3 : ℤ) : L)) = 1 := by
      refine le_antisymm (intCast_valuation_le_one v _) (le_of_not_gt fun ht => ?_)
      have hd := (intCast_valuation_lt_one_iff v h2 (a ^ 2 + b ^ 3)).mp ht
      obtain ⟨j, hj⟩ := ho
      obtain ⟨k, hk⟩ := hd
      omega
    simpa only [Int.cast_add, Int.cast_pow, ite_eq_right h₄] using hv

/-- The model parameters satisfy the discriminant bound for potential good reduction. -/
theorem additive_reference_disc_bound (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    (i : Fin 7) (hi : i ≠ 0 ∧ i ≠ 1) :
    let a := (parameters (additiveReferenceParameter i)).1
    let b := (parameters (additiveReferenceParameter i)).2
    v (2 : L) ^ 3 ≤ v ((a : L) ^ 2 + (b : L) ^ 3) := by
  have hv := additive_reference_delta_valuation v h2 i hi
  dsimp only at hv ⊢
  rw [hv]
  split
  · exact le_rfl
  · simpa only [one_pow] using (pow_le_pow_left₀ zero_le h2.le 3)

end Conjectures.Goldbach.FnsTwistsAtTwoAux

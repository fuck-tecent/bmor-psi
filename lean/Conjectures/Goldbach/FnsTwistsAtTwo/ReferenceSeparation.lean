import Conjectures.Goldbach.FnsTwistsAtTwo.ProjectiveRamification
import Conjectures.Goldbach.FnsTwistsAtTwo.RadicalBase
import Conjectures.Goldbach.FnsTwistsAtTwo.ReductionSeparation
import Conjectures.Goldbach.FnsTwistsAtTwo.ReferenceModels
import Conjectures.Goldbach.FnsTwistsAtTwo.FreyNodalModel

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates RadicalBase AdditiveRootCases
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem reference_zero_eq_good : referenceCurve 0 = goodCurve 0 (-7) := by
  ext <;> norm_num [referenceCurve, goodCurve]

theorem reference_one_congruent_nodal (p : ℕ) :
    TorsionCongruent p (referenceCurve 1) referenceNodalCurve := by
  simpa only [referenceNodalCurve_change] using
    rational_change_torsion_congruent p (scaleTwo (-1) 1 0) (referenceCurve 1)

/-- Every square of inertia fixes a nonzero point of prime torsion on either
semistable reference curve. -/
theorem semistable_reference_has_nonzero_fixed (v : Valuation L Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hpodd : Odd p) {i : Fin 7} (hi : i = 0 ∨ i = 1) (g : L ≃ₐ[ℚ] L)
    (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) :
    ∃ P : torsion p (referenceCurve i), P ≠ 0 ∧ torsionAction p (referenceCurve i) (g * g) P = P := by
  have hgg := residue_trivial_at_product v g g hg hg
  rcases hi with rfl | rfl
  · rw [reference_zero_eq_good]
    exact good_exists_nonzero_fixed_torsion v h2 hp hpodd 0 (-7) (g * g) hgg
  · apply ((reference_one_congruent_nodal p).nonzero_fixed_iff (g * g)).mpr
    obtain ⟨hΔ, ha₂, -, ha₄, ha₆, -⟩ := referenceNodalCurve_bounds v h2
    exact nodal_exists_nonzero_fixed_torsion v h2 hp hpodd rfl rfl hΔ ha₂ ha₄ ha₆ (g * g) hgg

/-- Each additive reference has an inertia square with no nonzero fixed prime
torsion point. -/
theorem additive_reference_exists_square_with_no_fixed (v : Valuation L Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) {i : Fin 7} (hi : i ≠ 0 ∧ i ≠ 1) :
    ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      ¬ ∃ P : torsion p (referenceCurve i), P ≠ 0 ∧ torsionAction p (referenceCurve i) (g * g) P = P := by
  obtain ⟨B⟩ := RadicalBase.exists_realization (K := L)
  let j := additiveReferenceParameter i
  let a := (parameters j).1
  let b := (parameters j).2
  let d := additiveReferenceTwist i
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) (additive_reference_twist_dvd_six i)
  obtain ⟨C⟩ := model_root (B := B.basis) h2 j
  obtain ⟨hpot, hΔ⟩ := frey_supersingular_of_disc_bound v h2 hd (additive_reference_disc_bound v h2 i hi)
  have hmove : ∃ g : L ≃ₐ[ℚ] L, (∀ z, v z ≤ 1 → v (g z - z) < 1) ∧
      ∃ P : GeometricPoint (freyCurve a b d), (3 : ℕ) • P = 0 ∧
        Point.map (W' := (freyCurve a b d).toAffine) (g * g).toAlgHom P ≠ P := by
    by_cases h4 : i = 4
    · subst i
      exact exists_frey_inertia_square_moves_three_special v h2 C hd hΔ
    · have hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6)) := by
        fin_cases i <;> first | exact (hi.1 rfl).elim | exact (hi.2 rfl).elim | exact (h4 rfl).elim | decide
      have hodd : Odd (a ^ 2 + b ^ 3) := by
        fin_cases i <;> first | exact (hi.1 rfl).elim | exact (hi.2 rfl).elim | exact (h4 rfl).elim | decide
      exact exists_frey_inertia_square_moves_three v h2 C hodd hpar hd hΔ
  obtain ⟨g, hres, P, hP, hPmove⟩ := hmove
  refine ⟨g, hres, fun hh => ?_⟩
  apply not_nonzero_fixed_square_of_moved_three v h2 hp hp₃ hpot g hres P hP hPmove
  exact ((reference_torsion_congruent_additive_frey p i hi).nonzero_fixed_iff (g * g)).mp hh

end Conjectures.Goldbach.FnsTwistsAtTwoAux

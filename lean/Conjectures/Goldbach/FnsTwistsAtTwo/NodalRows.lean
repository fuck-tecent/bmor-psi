import Conjectures.Goldbach.FnsTwistsAtTwo.ReferenceSeparation
import Conjectures.Goldbach.FnsTwistsAtTwo.AbsoluteQuadraticTwist
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalTwistInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.ReductionCases

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem nodal_row_of_congruence (v : Valuation L Γ₀) (h2 : v 2 < 1) {p : ℕ}
    (hp : p.Prime) (hp₁₁ : 11 ≤ p) {a b c d : ℤ} {i : Fin 7}
    (hc₀ : c ≠ 0) (hab : Nat.Coprime a.natAbs b.natAbs) (heq : a ^ 2 + b ^ 3 = c ^ p)
    (hc : c % 2 = 0) (hd : d ∣ 6) (hfit : TorsionCongruent p (freyCurve a b d) (referenceCurve i)) :
    b % 8 = 7 ∧ i = 1 ∧ NodalTwistSign a d := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hp₃ : 3 < p := by omega
  obtain ⟨ha, hb⟩ := even_c_residues (by omega : 3 ≤ p) hab heq hc
  let d₀ := nodalTwist a
  obtain ⟨hd₀, hd₀odd, hd₀sign⟩ := nodalTwist_properties ha
  have hdne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) hd
  have hd₀ne : d₀ ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) hd₀
  let N := freyNodalCurve a b d₀
  let C := freyNodalChange a b d₀
  obtain ⟨hC, hΔ, h₂, h₂sq, h₄, h₆, h₄₆⟩ := frey_nodal_model_at_two v h2 hp₁₁ hc hc₀ hd₀odd hd₀sign heq
  have hni (g : L ≃ₐ[ℚ] L) (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) :
      ∃ P : torsion p (freyCurve a b d), P ≠ 0 ∧ torsionAction p (freyCurve a b d) (g * g) P = P :=
    exists_nonzero_fixed_square_frey_nodal_twist v h2 hp hpodd hdne hd₀ne C hC rfl rfl hΔ h₂ h₄ h₆ g hg
  have hI₀ : i ≠ 0 := by
    intro hi
    rw [hi, reference_zero_eq_good] at hfit
    have hCN : TorsionCongruent p (freyCurve a b d₀) N := by
      rw [← (show C • freyCurve a b d₀ = N from hC)]
      exact rational_change_torsion_congruent p C (freyCurve a b d₀)
    apply not_fourth_congruent_nodal_good v h2 hp hp₁₁ (E := N) rfl rfl hΔ h₂ h₂sq h₄ h₆
    exact hCN.symm.fourth.trans ((frey_twists_fourth_congruent p a b hdne hd₀ne).symm.trans hfit.fourth)
  have hI : i = 1 := by
    by_contra hi
    obtain ⟨g, hg, hG⟩ := additive_reference_exists_square_with_no_fixed v h2 hp hp₃ ⟨hI₀, hi⟩
    exact hG ((hfit.nonzero_fixed_iff (g * g)).mp (hni g hg))
  refine ⟨hb, hI, ?_⟩
  by_contra hwrong
  obtain ⟨w, g, hw, hg, hflip⟩ := exists_absolute_ramified_quadratic_twist v h2
    (d * d₀) (nodal_wrong_squareClass ha hd hwrong)
  have hd₀sq : (d₀ : L) ^ 2 = 1 := by
    by_cases he : a % 4 = 1 <;> norm_num [d₀, nodalTwist, he]
  have hmul : w ^ 2 * (d₀ : L) = (d : L) := by
    rw [hw, Int.cast_mul, mul_assoc, ← pow_two, hd₀sq, mul_one]
  have hw₀ : w ≠ 0 := by
    intro he
    rw [he, zero_pow two_ne_zero, zero_mul] at hmul
    exact (by exact_mod_cast hdne : (d : L) ≠ 0) hmul.symm
  let u := Units.mk0 w hw₀
  rw [hI] at hfit
  exact not_frey_twist_torsionCongruent_reference_one_of_inertia v h2 hp hpodd hC h₂ h₄₆ h₆
    u hmul g hg hflip hfit

end Conjectures.Goldbach.FnsTwistsAtTwoAux

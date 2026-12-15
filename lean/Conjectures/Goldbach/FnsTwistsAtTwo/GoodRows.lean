import Conjectures.Goldbach.FnsTwistsAtTwo.ReferenceSeparation
import Conjectures.Goldbach.FnsTwistsAtTwo.AbsoluteQuadraticTwist
import Conjectures.Goldbach.FnsTwistsAtTwo.ReductionCases

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem good_row_of_congruence (v : Valuation L Γ₀) (h2 : v 2 < 1) {p : ℕ}
    (hp : p.Prime) (hp₁₁ : 11 ≤ p) {a b d : ℤ} {i : Fin 7}
    (ha : a % 2 = 1) (hb : (4 : ℤ) ∣ b) (hd : d ∣ 6)
    (hfit : TorsionCongruent p (freyCurve a b d) (referenceCurve i)) :
    b % 8 = 0 ∧ i = 0 ∧ GoodTwistSign a d := by
  have hpodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hp₃ : 3 < p := by omega
  let d₀ := goodTwist a
  obtain ⟨hd₀, hs₀⟩ := goodTwist_properties ha
  have hdne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) hd
  have hd₀ne : d₀ ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) hd₀
  obtain ⟨δ, k, m, -, hW, -, -⟩ := frey_good_model_at_two hd₀ hb hs₀
  let C := scaleTwo 0 0 4
  have hC : C • freyCurve a b d₀ = goodCurve (3 * k) (-m) := by
    dsimp only [C]
    rw [hW]
    ext <;> simp [goodCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have hni (g : L ≃ₐ[ℚ] L) (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) :
      ∃ P : torsion p (freyCurve a b d), P ≠ 0 ∧ torsionAction p (freyCurve a b d) (g * g) P = P :=
    exists_nonzero_fixed_square_frey_good_twist v h2 hp hpodd hdne hd₀ne C hC g hg
  have hI₁ : i ≠ 1 := by
    intro hi
    rw [hi] at hfit
    have hCG : TorsionCongruent p (freyCurve a b d₀) (goodCurve (3 * k) (-m)) := by
      simpa only [hC] using rational_change_torsion_congruent p C (freyCurve a b d₀)
    obtain ⟨hΔ, h₂, h₂sq, h₄, h₆, -⟩ := referenceNodalCurve_bounds v h2
    apply not_fourth_congruent_nodal_good v h2 hp hp₁₁ (E := referenceNodalCurve) rfl rfl hΔ h₂ h₂sq h₄ h₆
    exact (reference_one_congruent_nodal p).symm.fourth.trans
      (hfit.symm.fourth.trans ((frey_twists_fourth_congruent p a b hdne hd₀ne).trans hCG.fourth))
  have hI : i = 0 := by
    by_contra hi
    obtain ⟨g, hg, hG⟩ := additive_reference_exists_square_with_no_fixed v h2 hp hp₃ ⟨hi, hI₁⟩
    exact hG ((hfit.nonzero_fixed_iff (g * g)).mp (hni g hg))
  rw [hI] at hfit
  have hsign : GoodTwistSign a d := by
    by_contra hwrong
    obtain ⟨q, t, ht, hq, he⟩ := good_wrong_squareClass ha hd hwrong
    obtain ⟨w, g, hw, hg, hflip⟩ := exists_absolute_ramified_quadratic_twist v h2 q hq
    let u := w / (t : L)
    have htL : (t : L) ≠ 0 := by exact_mod_cast ht
    have hu : u ^ 2 * (d₀ : L) = (d : L) := by
      dsimp only [u]
      rw [div_pow, hw]
      field_simp
      exact_mod_cast he
    have hgu : g u = -u := by
      simp only [u, map_div₀, hflip, map_intCast, neg_div]
    exact not_torsionCongruent_good_twist_of_flip v h2 hp hp₁₁ C hC hdne hu g hgu hg hfit
  obtain h | h := frey_good_row_of_congruent_to_reference_zero hp hp₁₁ hd hb hsign hfit
  · exact ⟨h.2.1, hI, hsign⟩
  · exact ⟨h.2.1, hI, hsign⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux

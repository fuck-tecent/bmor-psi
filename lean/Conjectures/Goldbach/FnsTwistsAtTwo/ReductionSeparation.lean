import Conjectures.Goldbach.FnsTwistsAtTwo.FreyInertiaKernel
import Conjectures.Goldbach.FnsTwistsAtTwo.NodalVsGood
import Conjectures.Goldbach.FnsTwistsAtTwo.TwistFixedPoint

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Equivalence of torsion actions on fourth powers of Galois automorphisms. -/
def FourthTorsionCongruent (p : ℕ) (E F : WeierstrassCurve ℚ) : Prop :=
  ∃ e : torsion p E ≃+ torsion p F, ∀ (g : L ≃ₐ[ℚ] L) P,
    e (torsionAction p E (g ^ 4) P) = torsionAction p F (g ^ 4) (e P)

theorem TorsionCongruent.fourth {p : ℕ} {E F : WeierstrassCurve ℚ} (h : TorsionCongruent p E F) :
    FourthTorsionCongruent p E F := by
  obtain ⟨u, hu, hgu⟩ := h
  exact ⟨AddEquiv.ofBijective u hu, fun g P => hgu (g ^ 4) P⟩

theorem FourthTorsionCongruent.trans {p : ℕ} {E F C : WeierstrassCurve ℚ}
    (h : FourthTorsionCongruent p E F) (h' : FourthTorsionCongruent p F C) :
    FourthTorsionCongruent p E C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun g P => ?_⟩
  simp only [AddEquiv.trans_apply, he, hf]

theorem FourthTorsionCongruent.symm {p : ℕ} {E F : WeierstrassCurve ℚ}
    (h : FourthTorsionCongruent p E F) : FourthTorsionCongruent p F E := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g P => e.injective ?_⟩
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

theorem frey_twists_fourth_congruent (p : ℕ) (a b : ℤ) {d d₀ : ℤ} (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) :
    FourthTorsionCongruent p (freyCurve a b d) (freyCurve a b d₀) :=
  exists_frey_twist_torsion_equiv_fourth p a b hd hd₀

theorem not_fourth_congruent_nodal_good (v : Valuation L Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hp₁₁ : 11 ≤ p) {E : WeierstrassCurve ℚ} {A B : ℤ}
    (h₁ : E.a₁ = 1) (h₃ : E.a₃ = 0) (hΔ : (E.baseChange L).Δ ≠ 0)
    (h₂ : v (E.baseChange L).a₂ ≤ 1) (h₂sq : v ((E.baseChange L).a₂ ^ 2 - (E.baseChange L).a₂) < 1)
    (h₄ : v (E.baseChange L).a₄ < 1) (h₆ : v (E.baseChange L).a₆ < 1) :
    ¬ FourthTorsionCongruent p E (goodCurve A B) := by
  rintro ⟨e, he⟩
  exact not_nodal_good_of_fourth_power_equivariant v h2 hp hp₁₁ h₁ h₃ hΔ h₂ h₂sq h₄ h₆
    e.toAddMonoidHom e.injective he

/-- A projective inertia element whose square moves a three-torsion point has
no nonzero fixed prime torsion on the potentially supersingular model. -/
theorem not_nonzero_fixed_square_of_moved_three (v : Valuation L Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) {E : WeierstrassCurve ℚ} (hpot : HasSupersingularModel v E)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1)
    (P : GeometricPoint E) (hP : (3 : ℕ) • P = 0)
    (hm : Point.map (W' := E.toAffine) (g * g).toAlgHom P ≠ P) :
    ¬ ∃ Q : torsion p E, Q ≠ 0 ∧ torsionAction p E (g * g) Q = Q := by
  obtain ⟨C, s, hC, hs⟩ := hpot
  rintro ⟨Q, hQ₀, hQ⟩
  apply hm
  exact supersingular_fixed_of_one_prime_point v h2 E C hC hs (g * g)
    (residue_trivial_at_product v g g hg hg) hp hp₃ (fun h => hQ₀ (Subtype.ext h))
    (nsmul_zero_of_mem_torsion Q) (congrArg Subtype.val hQ) (by decide : Odd (3 : ℕ)) hP

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux

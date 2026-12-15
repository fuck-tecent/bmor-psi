import Conjectures.Goldbach.FnsTwistsAtTwo.AbsoluteInertia
import Conjectures.Goldbach.FnsTwistsAtTwo.QuadraticTwistsAtTwo

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- An absolute residue-trivial automorphism changes the sign of the square root
of an integer congruent to two or three modulo four. -/
theorem exists_absolute_ramified_quadratic_twist (v : Valuation L Γ₀) (h2 : v (2 : L) < 1)
    (d : ℤ) (hd : d % 4 = 2 ∨ d % 4 = 3) :
    ∃ (w : L) (g : L ≃ₐ[ℚ] L), w ^ 2 = (d : L) ∧
      (∀ x : L, v x ≤ 1 → v (g x - x) < 1) ∧ g w = -w := by
  obtain ⟨w, M, wM, hco, hw, g₀, hg₀, hgw, _⟩ := exists_ramified_quadratic_twist_inertia v h2 d hd
  obtain ⟨g, hrestrict, hres⟩ := exists_absolute_inertia_lift v h2 M g₀ hg₀
  refine ⟨w, g, hw, hres, ?_⟩
  have hcomm := AlgEquiv.restrictNormal_commutes g M.toIntermediateField wM
  change algebraMap M L ((AlgEquiv.restrictNormalHom M.toIntermediateField g) wM) =
    g (algebraMap M L wM) at hcomm
  rw [hrestrict, hgw, map_neg] at hcomm
  change -(wM : L) = g (wM : L) at hcomm
  rw [hco] at hcomm
  exact hcomm.symm

end Conjectures.Goldbach.FnsTwistsAtTwoAux

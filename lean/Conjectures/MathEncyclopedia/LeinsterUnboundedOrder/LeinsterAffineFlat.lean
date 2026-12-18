import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineWithin
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineCount

namespace SelectionLeinster

open BigOperators LeinsterLattice Polynomial

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
    [Module (ZMod 2) V] [Module (ZMod 2) Z] [Fintype V]

open scoped Classical in
theorem affine_within_polynomial (W : Submodule (ZMod 2) V) (j : ℕ)
    (e : BinarySpace j ≃ₗ[ZMod 2] W) :
    (∑ L : NonemptyAffineWithin W,
      (X^(Module.finrank (ZMod 2) L.1.1.direction+1) : Polynomial ℚ))=affinePolynomial j := by
  letI : Fintype W := Fintype.ofFinite _
  let eA := (affineLinearEquiv e).trans (affineWithinEquiv W).symm
  have hs := Fintype.sum_equiv eA
    (fun L : NonemptyAffineSubspaces (V := BinarySpace j) =>
      (X^(Module.finrank (ZMod 2) L.1.direction+1) : Polynomial ℚ))
    (fun L : NonemptyAffineWithin W =>
      (X^(Module.finrank (ZMod 2) L.1.1.direction+1) : Polynomial ℚ)) (by
      intro L
      change (X^(Module.finrank (ZMod 2) L.1.direction+1) : Polynomial ℚ) =
        X^(Module.finrank (ZMod 2) ((affineWithinEquiv W).symm ((affineLinearEquiv e) L)).1.1.direction+1)
      rw [affineWithinEquiv_symm_finrank,affineLinearEquiv_finrank])
  exact hs.symm.trans (actualAffinePolynomial_eq j)

open scoped Classical in
theorem flat_polynomial_formula [FiniteDimensional (ZMod 2) V]
    (z : Z) (W : Submodule (ZMod 2) V) (j : ℕ)
    (e : BinarySpace j ≃ₗ[ZMod 2] W) :
    (∑ L : NonemptyAffineWithin W,
      (X^(Module.finrank (ZMod 2) (affineLineSubspace z L.1)) : Polynomial ℚ)) =
      affinePolynomial j := by
  simp_rw [finrank_affineLineSubspace]
  exact affine_within_polynomial W j e

end SelectionLeinster

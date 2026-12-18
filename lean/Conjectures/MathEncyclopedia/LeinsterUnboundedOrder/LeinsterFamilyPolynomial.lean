import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyWeight
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterGaussianSubspaceSum

namespace SelectionLeinster

open BigOperators LeinsterLattice

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))
    (Z : Submodule (ZMod 2) (γ → ZMod 2))

set_option maxHeartbeats 400000 in
instance familyConstruction_finite : Finite (familyConstruction d l M) := by
  classical
  letI (s : S) : Finite (Module.Dual (ZMod 2) (Fin (d s) → ZMod 2)) :=
    Finite.of_injective (fun f => (f : (Fin (d s) → ZMod 2) → ZMod 2)) DFunLike.coe_injective
  letI : Finite (CentralExtension (familyBilinear d l M)) :=
    Finite.of_equiv (FamilyModule d l × (γ → ZMod 2))
      (CentralExtension.equivProd (familyBilinear d l M)).symm
  exact Finite.of_equiv ((CentralExtension (familyBilinear d l M)) × FamilyGroup d)
    SemidirectProduct.equivProd.symm

set_option maxHeartbeats 400000 in
noncomputable instance familyNormalAt_fintype : Fintype (FamilyNormalAt d l M Z) :=
  Fintype.ofFinite _

open scoped Classical in
set_option maxHeartbeats 400000 in
theorem family_normal_coefficient_sum (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) (hZ : Z ≠ ⊤) :
    (∑ N : FamilyNormalAt d l M Z, familyNormalCoefficient d l M N.1) =
      ∏ s, phi (Module.finrank (ZMod 2) (commonRightKernel (M s) Z)) (2^(d s)) *
        phi (Module.finrank (ZMod 2) (commonLeftKernel (M s) Z)) (2^(d s)) := by
  letI (s : S) : Fintype (SubspacesWithin (commonRightKernel (M s) Z)) := Fintype.ofFinite _
  letI (s : S) : Fintype (SubspacesWithin (commonLeftKernel (M s) Z)) := Fintype.ofFinite _
  let e : FamilyNormalAt d l M Z ≃ FamilySubspacePairs
      (fun s => commonRightKernel (M s) Z) (fun s => commonLeftKernel (M s) Z) :=
    familyNormalMultiplicityEquiv d l M Z hd hM hZ
  have he := Fintype.sum_equiv e.symm
    (fun p : FamilySubspacePairs (fun s => commonRightKernel (M s) Z)
      (fun s => commonLeftKernel (M s) Z) =>
      ∏ s, Nat.card (pairedSubmodule (ι := Fin (d s)) (p s).1.1 (p s).2.1))
    (fun N => familyNormalCoefficient d l M N.1)
    (fun p => (family_normal_inverse_weight d l M Z hd hM hZ p).symm)
  rw [← he]
  exact family_paired_subspaces_weight_sum (κ := fun s => Fin (l s)) d (fun s => commonRightKernel (M s) Z)
    (fun s => commonLeftKernel (M s) Z)

open scoped Classical in
set_option maxHeartbeats 400000 in
noncomputable def familyNormalAtPolynomial (t : ℕ) : Polynomial ℚ :=
  ∑ N : FamilyNormalAt d l M Z,
    Polynomial.C (familyNormalCoefficient d l M N.1 : ℚ) * Polynomial.X^t

open scoped Classical in
set_option maxHeartbeats 400000 in
theorem familyNormalAtPolynomial_eq (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) (hZ : Z ≠ ⊤) (t : ℕ) :
    familyNormalAtPolynomial d l M Z t =
      Polynomial.C (∏ s,
        (phi (Module.finrank (ZMod 2) (commonRightKernel (M s) Z)) (2^(d s)) : ℚ) *
        (phi (Module.finrank (ZMod 2) (commonLeftKernel (M s) Z)) (2^(d s)) : ℚ)) * Polynomial.X^t := by
  dsimp [familyNormalAtPolynomial]
  rw [← Finset.sum_mul,← map_sum]
  have h := family_normal_coefficient_sum d l M Z hd hM hZ
  have hQ : (∑ N : FamilyNormalAt d l M Z, (familyNormalCoefficient d l M N.1 : ℚ)) =
    ∏ s,
      (phi (Module.finrank (ZMod 2) (commonRightKernel (M s) Z)) (2^(d s)) : ℚ) *
      (phi (Module.finrank (ZMod 2) (commonLeftKernel (M s) Z)) (2^(d s)) : ℚ) := by
    exact_mod_cast h
  rw [hQ]

end SelectionLeinster

import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyPolynomial

namespace SelectionLeinster

open BigOperators LeinsterLattice Polynomial

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

noncomputable instance familyConstruction_fintype : Fintype (familyConstruction d l M) :=
  Fintype.ofFinite _

def familyNormalFiberEquiv : NormalSubgroups (familyConstruction d l M) ≃
    (Σ Z : Submodule (ZMod 2) (γ → ZMod 2), FamilyNormalAt d l M Z) where
  toFun N := ⟨familyCentral d l M N.1,⟨N.1,N.2,rfl⟩⟩
  invFun N := ⟨N.2.1,N.2.2.1⟩
  left_inv N := rfl
  right_inv N := by
    rcases N with ⟨Z,N,hN,hZ⟩
    subst Z
    rfl

open scoped Classical in
noncomputable def familyPolynomial : Polynomial ℚ :=
  extensionPolynomial (familyConstruction d l M) (familyKernel d l M)
    (fun N => Module.finrank (ZMod 2) (familyCentral d l M N.1).dualAnnihilator)

open scoped Classical in
theorem familyPolynomial_eq_sum :
    familyPolynomial d l M =
      ∑ Z : Submodule (ZMod 2) (γ → ZMod 2),
        familyNormalAtPolynomial d l M Z (Module.finrank (ZMod 2) Z.dualAnnihilator) := by
  let e := familyNormalFiberEquiv d l M
  letI : Fintype (NormalSubgroups (familyConstruction d l M)) := Fintype.ofFinite _
  have he := Fintype.sum_equiv e
    (fun N : NormalSubgroups (familyConstruction d l M) =>
      C (familyNormalCoefficient d l M N.1 : ℚ) *
        X^(Module.finrank (ZMod 2) (familyCentral d l M N.1).dualAnnihilator))
    (fun N : Σ Z : Submodule (ZMod 2) (γ → ZMod 2), FamilyNormalAt d l M Z =>
      C (familyNormalCoefficient d l M N.2.1 : ℚ) * X^(Module.finrank (ZMod 2) N.1.dualAnnihilator))
    (fun N => rfl)
  change (∑ N : NormalSubgroups (familyConstruction d l M),
      C (familyNormalCoefficient d l M N.1 : ℚ) *
        X^(Module.finrank (ZMod 2) (familyCentral d l M N.1).dualAnnihilator)) = _
  rw [he,Fintype.sum_sigma]
  rfl

open scoped Classical in
theorem familyPolynomial_nonconstant_formula (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) :
    familyPolynomial d l M =
      familyNormalAtPolynomial d l M ⊤ 0 +
      ∑ Z ∈ (Finset.univ : Finset (Submodule (ZMod 2) (γ → ZMod 2))).erase ⊤,
        C (∏ s,
          (phi (Module.finrank (ZMod 2) (commonRightKernel (M s) Z)) (2^(d s)) : ℚ) *
          (phi (Module.finrank (ZMod 2) (commonLeftKernel (M s) Z)) (2^(d s)) : ℚ)) *
        X^(Module.finrank (ZMod 2) Z.dualAnnihilator) := by
  rw [familyPolynomial_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Submodule (ZMod 2) (γ → ZMod 2)))]
  congr 1
  · congr 1
    rw [Submodule.dualAnnihilator_top,finrank_bot]
  · apply Finset.sum_congr rfl
    intro Z hZ
    exact familyNormalAtPolynomial_eq d l M Z hd hM (Finset.mem_erase.mp hZ).1 _

end SelectionLeinster

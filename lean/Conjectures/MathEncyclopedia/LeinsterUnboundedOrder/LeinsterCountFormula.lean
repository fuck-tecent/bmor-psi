import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyEvaluation
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterConstant

namespace SelectionLeinster

open BigOperators LeinsterLattice Polynomial

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

open scoped Classical in
lemma familyNormalAtPolynomial_top (hd : ∀ s, 3 ≤ d s) :
    familyNormalAtPolynomial d l M ⊤ 0 =
      C (∏ s, ((Nat.card (SingleFactor (d s) (l s)) : ℚ) +
        (phi (l s) (2^(d s)) : ℚ)^2)) := by
  dsimp [familyNormalAtPolynomial]
  simp only [pow_zero,mul_one]
  rw [← map_sum]
  have h := familyConstantCoefficient d l M hd
  have hQ : (∑ N : FamilyNormalAt d l M ⊤, (familyNormalCoefficient d l M N.1 : ℚ)) =
      ∏ s, ((Nat.card (SingleFactor (d s) (l s)) : ℚ) + (phi (l s) (2^(d s)) : ℚ)^2) := by
    exact_mod_cast h
  rw [hQ]

open scoped Classical in
theorem familyPolynomial_count_formula (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) :
    familyPolynomial d l M =
      C (∏ s, ((Nat.card (SingleFactor (d s) (l s)) : ℚ) + (phi (l s) (2^(d s)) : ℚ)^2)) +
      ∑ Z ∈ (Finset.univ : Finset (Submodule (ZMod 2) (γ → ZMod 2))).erase ⊤,
        C (∏ s,
          (phi (Module.finrank (ZMod 2) (commonRightKernel (M s) Z)) (2^(d s)) : ℚ) *
          (phi (Module.finrank (ZMod 2) (commonLeftKernel (M s) Z)) (2^(d s)) : ℚ)) *
        X^(Module.finrank (ZMod 2) Z.dualAnnihilator) := by
  rw [familyPolynomial_nonconstant_formula d l M hd hM,familyNormalAtPolynomial_top d l M hd]

end SelectionLeinster

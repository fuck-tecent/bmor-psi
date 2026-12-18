import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyLinearCore

namespace SelectionLeinster
open BigOperators Polynomial LeinsterLattice
open scoped Matrix Classical

variable {γ Y : Type*} [Fintype γ]
  [AddCommGroup Y] [Module F₂ Y] (coord : (γ → F₂) ≃ₗ[F₂] Y)

variable {S : Type*} [Fintype S] [DecidableEq S]
  (d l : S → ℕ) (D : ∀ s, Y →ₗ[F₂] Matrix (Fin (l s)) (Fin (l s)) F₂)

open scoped Classical in
set_option maxHeartbeats 4000000 in
private lemma sum_erase_equiv {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (E : A ≃ B) (a : A) (b : B) (hb : E a = b)
    (f : A → R) (g : B → R) (h : ∀ a, f a = g (E a)) :
    (∑ a' ∈ (Finset.univ : Finset A).erase a, f a') =
      ∑ b' : {b' : B // b' ≠ b}, g b'.1 := by
  classical
  have hn (a' : A) : a' ≠ a ↔ E a' ≠ b := by rw [← hb, E.injective.ne_iff]
  let F : Fintype {a' : A // a' ≠ a} := Fintype.ofFinite _
  have hs := Finset.sum_subtype (F := F)
    ((Finset.univ : Finset A).erase a) (p := fun a' => a' ≠ a) (by simp) f
  rw [hs]
  exact @Fintype.sum_equiv _ _ _ F _ _ (E.subtypeEquiv hn) _ _ (fun a' => h a'.1)

open scoped Classical in
set_option maxHeartbeats 4000000 in
theorem familyPolynomial_linear_formula [Fintype Y] (hd : ∀ s, 3 ≤ d s)
    (hD : ∀ s, Function.Injective (D s)) :
    familyPolynomial d l (fun s => coordinateMatrix coord (D s)) =
      C (∏ s, ((Nat.card (SingleFactor (d s) (l s)) : ℚ) +
        (phi (l s) (2^(d s)) : ℚ)^2)) +
      ∑ A : {A : Submodule F₂ Y // A≠⊥},
        C (linearWeight d l D A.1) * X^(Module.finrank F₂ A.1) := by
  let M := fun s => coordinateMatrix coord (D s)
  have hM (s : S) : Function.Injective (matrixCombination (M s)) := by
    intro x y h
    simp only [M,coordinateMatrix_combination] at h
    exact coord.injective (hD s h)
  let E := parameterSubspace coord
  let f := fun Z : Submodule F₂ (γ → F₂) =>
    C (∏ s, (phi (Module.finrank F₂ (commonRightKernel (M s) Z)) (2^(d s)) : ℚ) *
      (phi (Module.finrank F₂ (commonLeftKernel (M s) Z)) (2^(d s)) : ℚ)) *
      X^(Module.finrank F₂ Z.dualAnnihilator)
  let g := fun A : Submodule F₂ Y =>
    C (linearWeight d l D A) * X^(Module.finrank F₂ A)
  have hg (Z : Submodule F₂ (γ → F₂)) : f Z = g (E Z) := by
    have hex : Module.finrank F₂ (E Z) = Module.finrank F₂ Z.dualAnnihilator :=
      finrank_parameterSubspace coord Z
    have hp : (∏ s, (phi (Module.finrank F₂ (commonRightKernel (M s) Z))
        (2^(d s)) : ℚ) * (phi (Module.finrank F₂ (commonLeftKernel (M s) Z))
        (2^(d s)) : ℚ)) = linearWeight d l D (E Z) := by
      unfold linearWeight
      apply Finset.prod_congr rfl
      intro s _
      have hr := congrArg (fun U : Submodule F₂ (Fin (l s) → F₂) => Module.finrank F₂ U)
        (familyRight_eq_commonRightKernel coord (D s) Z)
      have hl := congrArg (fun U : Submodule F₂ (Fin (l s) → F₂) => Module.finrank F₂ U)
        (familyLeft_eq_commonLeftKernel coord (D s) Z)
      dsimp only [M,E]
      rw [hr,hl]
    exact congrArg₂ (fun c e => (C c : ℚ[X]) * X^e) hp hex.symm
  have he := sum_erase_equiv E ⊤ ⊥ (parameterSubspace_top coord) f g hg
  exact (familyPolynomial_count_formula d l M hd hM).trans (congrArg (_ + ·) he)

open scoped Classical in
set_option maxHeartbeats 4000000 in
theorem familyPolynomial_linear_difference [Fintype Y]
    (D' : ∀ s, Y →ₗ[F₂] Matrix (Fin (l s)) (Fin (l s)) F₂)
    (hd : ∀ s, 3 ≤ d s) (hD : ∀ s, Function.Injective (D s))
    (hD' : ∀ s, Function.Injective (D' s)) :
    familyPolynomial d l (fun s => coordinateMatrix coord (D s)) -
    familyPolynomial d l (fun s => coordinateMatrix coord (D' s)) =
      ∑ A : {A : Submodule F₂ Y // A≠⊥},
        C (linearWeight d l D A.1-linearWeight d l D' A.1) *
          X^(Module.finrank F₂ A.1) := by
  rw [familyPolynomial_linear_formula coord d l D hd hD,
    familyPolynomial_linear_formula coord d l D' hd hD',add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [map_sub,sub_mul]


end SelectionLeinster

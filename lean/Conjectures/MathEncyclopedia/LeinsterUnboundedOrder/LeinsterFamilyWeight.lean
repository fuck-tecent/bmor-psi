import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyCount
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSplitWeight

namespace SelectionLeinster

open BigOperators

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))
    (Z : Submodule (ZMod 2) (γ → ZMod 2))

abbrev familyKernel :=
  (CentralExtension.constructionVectorProjection (familyBilinear d l M)
    (familyAction d l) (familyBilinear_invariant d l M)).ker

noncomputable def familyNormalCoefficient (N : Subgroup (familyConstruction d l M)) : ℕ :=
  Nat.card ((N ⊔ familyKernel d l M).map (QuotientGroup.mk' (familyKernel d l M)))

lemma family_radical_inverse_weight (W : FamilyRadicalStable d l M Z) :
    familyNormalCoefficient d l M (familyRadicalToNormal d l M Z W).1 = Nat.card W.1 := by
  classical
  exact CentralExtension.card_split_image_quotient (familyBilinear d l M)
    (familyAction d l) (familyBilinear_invariant d l M) W.1 Z
      (by intro v hv w; exact (W.2.2 v hv w).1)

lemma family_radical_inverse_card (W : FamilyRadicalStable d l M Z) :
    Nat.card (familyRadicalToNormal d l M Z W).1 = Nat.card W.1 * Nat.card Z := by
  exact CentralExtension.card_splitSubgroup (familyBilinear d l M)
    (familyAction d l) (familyBilinear_invariant d l M) W.1 Z
      (by intro v hv w; exact (W.2.2 v hv w).1)

lemma family_components_radical_card (W : FamilyPairedWithin d l M Z) :
    Nat.card (familyComponentsRadical d l M Z W).1 = ∏ s, Nat.card (W s).1.1 := by
  exact card_familyPiSubmodule d l (fun s => (W s).1)

lemma family_multiplicity_inverse_card (hd : ∀ s, 3 ≤ d s)
    (p : ∀ s, {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonRightKernel (M s) Z} ×
      {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonLeftKernel (M s) Z}) :
    Nat.card ((familyMultiplicityEquiv d l M Z hd).symm p).1 =
      ∏ s, Nat.card (pairedSubmodule (ι := Fin (d s)) (p s).1.1 (p s).2.1) := by
  dsimp only [familyMultiplicityEquiv]
  change Nat.card (familyComponentsRadical d l M Z
    (fun s => ⟨⟨pairedSubmodule (p s).1.1 (p s).2.1,pairedSubmodule_stable _ _⟩,
      (pairedSubmodule_le_iff ⟨0,by have := hd s; omega⟩ _ _ _ _).mpr ⟨(p s).1.2,(p s).2.2⟩⟩)).1 = _
  rw [family_components_radical_card]

theorem family_normal_inverse_weight (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) (hZ : Z ≠ ⊤)
    (p : ∀ s, {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonRightKernel (M s) Z} ×
      {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonLeftKernel (M s) Z}) :
    familyNormalCoefficient d l M ((familyNormalMultiplicityEquiv d l M Z hd hM hZ).symm p).1 =
      ∏ s, Nat.card (pairedSubmodule (ι := Fin (d s)) (p s).1.1 (p s).2.1) := by
  change familyNormalCoefficient d l M
    (familyRadicalToNormal d l M Z ((familyMultiplicityEquiv d l M Z hd).symm p)).1 = _
  rw [family_radical_inverse_weight,family_multiplicity_inverse_card]

end SelectionLeinster

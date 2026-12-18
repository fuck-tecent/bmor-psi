import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterCountFormula
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterParity
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterEvaluateBounds
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterLatticeToBox

namespace SelectionLeinster

open BigOperators Polynomial LeinsterLattice LeinsterSplice

variable {S γ : Type} [Fintype S] [DecidableEq S] [Fintype γ]
  (d l : S → ℕ) (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

abbrev fc := familyConstruction d l M

noncomputable def familyFactorCard : ℕ := ∏ s, Nat.card (SingleFactor (d s) (l s))

theorem familyGroup_card : Nat.card (fc d l M) = 2^(Fintype.card γ) * familyFactorCard d l := by
  rw [familyConstruction_card]
  have hc : Nat.card (γ → ZMod 2) = 2^(Fintype.card γ) := by
    rw [Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  rw [hc, mul_comm (Nat.card (FamilyModule d l)),mul_assoc]
  congr 1
  unfold familyFactorCard
  simp only [single_factor_card,Finset.prod_mul_distrib]
  rw [Nat.card_pi, Nat.card_pi]
  congr 1
  exact Finset.prod_congr rfl (fun s _ => paired_module_binary_card _ _)

lemma family_D_eq : (NormalOrderSum (fc d l M) : ℚ) =
    2^(Fintype.card γ)*(familyPolynomial d l M).eval (1/2) := by
  classical
  unfold NormalOrderSum
  push_cast
  exact family_D_evaluation d l M

lemma family_E_eq (hd : ∀ s, 3 ≤ d s) : (WeightedSquareCenter (fc d l M) : ℚ) =
    2^(Fintype.card γ)*(familyPolynomial d l M).eval 1 := by
  classical
  unfold WeightedSquareCenter
  push_cast
  exact family_E_evaluation d l M hd

lemma family_D_odd [Nonempty γ] (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) :
    Odd (NormalOrderSum (fc d l M)) :=
  family_normal_order_sum_odd d l M hd hM

open scoped Classical in
lemma le_D_E : NormalOrderSum (fc d l M) ≤ WeightedSquareCenter (fc d l M) := by
  unfold NormalOrderSum WeightedSquareCenter
  apply Finset.sum_le_sum
  intro N _
  letI : Nonempty (squareCenter (fc d l M ⧸ N.1)) := ⟨⟨1, by simp, by simp⟩⟩
  have h := Nat.card_pos (α := squareCenter (fc d l M ⧸ N.1))
  exact Nat.le_mul_of_pos_right _ h

open scoped Classical in
lemma card_lt_D [Nonempty γ] : Nat.card (fc d l M) < NormalOrderSum (fc d l M) := by
  classical
  let β := familyBilinear d l M
  let ρ := familyAction d l
  let hρ := familyBilinear_invariant d l M
  letI : Nontrivial (fc d l M) :=
    Function.Injective.nontrivial
      (f := CentralExtension.constructionCenterEmbedding β ρ hρ)
      (SemidirectProduct.inl_injective.comp (CentralExtension.centerEmbedding_injective β))
  let NN := NormalSubgroups (fc d l M)
  letI : Fintype NN := Fintype.ofFinite _
  let T : NN := ⟨⊤,inferInstance⟩
  let B : NN := ⟨⊥,inferInstance⟩
  have hne : B ≠ T := by
    intro h
    have ht := congrArg Subtype.val h
    exact bot_ne_top ht
  change _ < ∑ N : NN, Nat.card N.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T)]
  have ht : Nat.card T.1 = Nat.card (fc d l M) := Subgroup.card_top
  rw [ht]
  apply Nat.lt_add_of_pos_right
  apply Finset.sum_pos'
  · intro _ _; exact Nat.zero_le _
  · exact ⟨B,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,Nat.card_pos⟩

theorem family_hasPolynomialSums (hd : ∀ s, 3 ≤ d s) :
    HasPolynomialSums (2^(Fintype.card γ) * familyFactorCard d l)
      (Fintype.card γ) (familyPolynomial d l M) := by
  classical
  letI : Fintype (fc d l M) := Fintype.ofFinite _
  exact ⟨fc d l M,inferInstance,inferInstance,
    familyGroup_card d l M,family_D_eq d l M,family_E_eq d l M hd⟩

end SelectionLeinster

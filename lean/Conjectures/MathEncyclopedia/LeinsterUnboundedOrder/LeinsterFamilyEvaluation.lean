import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPolynomialFull
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterCenterCard

namespace SelectionLeinster

open BigOperators

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

lemma card_familyKernel : Nat.card (familyKernel d l M) = 2^(Fintype.card γ) := by
  classical
  rw [CentralExtension.card_constructionKernel,Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

open scoped Classical in
theorem family_D_evaluation :
    letI : Fintype (NormalSubgroups (familyConstruction d l M)) := Fintype.ofFinite _
    (∑ N : NormalSubgroups (familyConstruction d l M), (Nat.card N.1 : ℚ)) =
      2^(Fintype.card γ) * (familyPolynomial d l M).eval (1/2) := by
  exact normal_order_sum_evaluation (familyKernel d l M) (Fintype.card γ)
    (fun N => Module.finrank (ZMod 2) (familyCentral d l M N.1).dualAnnihilator)
    (card_familyKernel d l M)
    (fun N => CentralExtension.card_image_center_eq_pow (familyBilinear d l M)
      (familyAction d l) (familyBilinear_invariant d l M) N.1)

open scoped Classical in
theorem family_E_evaluation (hd : ∀ s, 3 ≤ d s) :
    letI : Fintype (NormalSubgroups (familyConstruction d l M)) := Fintype.ofFinite _
    (∑ N : NormalSubgroups (familyConstruction d l M),
      (Nat.card N.1 * Nat.card (SquareCenter ((familyConstruction d l M) ⧸ N.1)) : ℚ)) =
      2^(Fintype.card γ) * (familyPolynomial d l M).eval 1 := by
  exact weighted_center_sum_evaluation (familyKernel d l M) (Fintype.card γ)
    (fun N => Module.finrank (ZMod 2) (familyCentral d l M N.1).dualAnnihilator)
    (card_familyKernel d l M)
    (fun N => familyConstruction_center_quotient d l hd M N.1)
    (fun k hk => CentralExtension.kernel_square_eq_one (familyBilinear d l M)
      (familyAction d l) (familyBilinear_invariant d l M) k hk)

end SelectionLeinster

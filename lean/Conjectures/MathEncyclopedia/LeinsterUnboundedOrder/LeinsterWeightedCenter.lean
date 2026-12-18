import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterQuotientCenter
import Mathlib.GroupTheory.Index

namespace SelectionLeinster

abbrev SquareCenter (G : Type*) [Group G] := {z : G // z ∈ Subgroup.center G ∧ z ^ 2 = 1}

def squareCenterEquivCenter {G : Type*} [Group G]
    (h2 : ∀ z ∈ Subgroup.center G, z ^ 2 = 1) : SquareCenter G ≃ Subgroup.center G where
  toFun z := ⟨z.1, z.2.1⟩
  invFun z := ⟨z.1, z.2, h2 z.1 z.2⟩
  left_inv z := rfl
  right_inv z := rfl

theorem card_squareCenter_eq_card_center {G : Type*} [Group G]
    (h2 : ∀ z ∈ Subgroup.center G, z ^ 2 = 1) :
    Nat.card (SquareCenter G) = Nat.card (Subgroup.center G) :=
  Nat.card_congr (squareCenterEquivCenter h2)

theorem card_normal_mul_image_quotient {G : Type*} [Group G]
    (N K : Subgroup G) [N.Normal] :
    Nat.card N * Nat.card (K.map (QuotientGroup.mk' N)) = Nat.card (N ⊔ K :) := by
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  rw [← Subgroup.relIndex_sup_left K N]
  have h := Subgroup.relIndex_mul_card N (N ⊔ K)
  rw [inf_eq_left.mpr le_sup_left, mul_comm] at h
  exact h

theorem weighted_squareCenter_eq_card_sup {G : Type*} [Group G]
    (N K : Subgroup G) [N.Normal]
    (hc : Subgroup.center (G ⧸ N) = K.map (QuotientGroup.mk' N))
    (h2 : ∀ k ∈ K, k ^ 2 = 1) :
    Nat.card N * Nat.card (SquareCenter (G ⧸ N)) = Nat.card (N ⊔ K :) := by
  have hq2 : ∀ z ∈ Subgroup.center (G ⧸ N), z ^ 2 = 1 := by
    intro z hz
    rw [hc] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    rw [← map_pow, h2 k hk, map_one]
  rw [card_squareCenter_eq_card_center hq2, hc]
  exact card_normal_mul_image_quotient N K

end SelectionLeinster

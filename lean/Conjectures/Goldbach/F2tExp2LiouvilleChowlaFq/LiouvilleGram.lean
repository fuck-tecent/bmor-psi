import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29c1GoodSetsAndPackingFq

namespace LiouvilleGram
open Finset Char2Chowla.Part29c1
open scoped Classical

/-- Full-row energy from a Gram estimate outside an explicitly counted set of column
pairs. The total exceptional contribution loses only its cardinality times the row count. -/
theorem from_pairs {α β : Type*} (X : Finset α) (G Y : Finset β) (hGY : G ⊆ Y)
    (M : α → β → ℤ) (bad : β × β → Prop) (a b : ℝ) (ha : 0 ≤ a)
    (hu : ∀ x ∈ X, ∀ y ∈ G, |(M x y : ℝ)| ≤ 1)
    (hb : (((G ×ˢ G).filter bad).card : ℝ) ≤ b)
    (hg : ∀ y ∈ G, ∀ z ∈ G, ¬ bad (y,z) →
      (∑ x ∈ X, (M x y : ℝ)*(M x z : ℝ)) ≤ a) :
    (∑ x ∈ X, (∑ y ∈ G, (M x y : ℝ))^2) ≤ b * X.card + (Y.card : ℝ)^2 * a := by
  classical
  let v (p : β × β) := ∑ x ∈ X, (M x p.1 : ℝ) * (M x p.2 : ℝ)
  have hunit (y : β) (hy : y ∈ G) (z : β) (hz : z ∈ G) : v (y,z) ≤ X.card := by
    calc _ ≤ ∑ _x ∈ X, (1:ℝ) := by
            apply sum_le_sum
            intro x hx
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact (mul_le_mul (hu x hx y hy) (hu x hx z hz) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
         _ = _ := by simp
  rw [gram_l2_expand_eq, ← sum_product']
  change ∑ p ∈ G ×ˢ G, v p ≤ _
  rw [← sum_filter_add_sum_filter_not (G×ˢG) bad v]
  apply add_le_add
  · calc _ ≤ ∑ _p ∈ (G×ˢG).filter bad, (X.card:ℝ) := by
              apply sum_le_sum
              intro p hp
              obtain ⟨hy,hz⟩ := mem_product.mp (mem_filter.mp hp).1
              exact hunit _ hy _ hz
           _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg X.card)
  · have hcard : (((G×ˢG).filter (fun p => ¬ bad p)).card : ℝ) ≤ (Y.card:ℝ)^2 := by
      have hsub := card_le_card ((filter_subset (fun p : β×β => ¬bad p) (G×ˢG)).trans (product_subset_product hGY hGY))
      simpa [card_product, sq] using (Nat.cast_le (α := ℝ)).mpr hsub
    calc _ ≤ ∑ _p ∈ (G×ˢG).filter (fun p => ¬ bad p), a := by
              apply sum_le_sum
              rintro ⟨y,z⟩ hp
              obtain ⟨hy,hz⟩ := mem_product.mp (mem_filter.mp hp).1
              exact hg y hy z hz (mem_filter.mp hp).2
         _ ≤ _ := by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard ha

/-- Only Gram pairs sharing the same label are needed. Taking one label gives
the even-degree result; taking the leading coefficient as label gives odd degrees. -/
theorem from_same_label {α β γ : Type*} [DecidableEq γ] (X : Finset α) (G Y : Finset β)
    (hGY : G ⊆ Y) (C : Finset γ) (label : β → γ) (hc : ∀ y ∈ G, label y ∈ C)
    (M : α → β → ℤ) (bad : β × β → Prop) (a b : ℝ) (ha : 0 ≤ a)
    (hu : ∀ x ∈ X, ∀ y ∈ G, |(M x y : ℝ)| ≤ 1)
    (hb : (((G ×ˢ G).filter bad).card : ℝ) ≤ b)
    (hg : ∀ y ∈ G, ∀ z ∈ G, label y=label z → ¬ bad (y,z) →
      (∑ x ∈ X, (M x y : ℝ)*(M x z : ℝ)) ≤ a) :
    (∑ x ∈ X, (∑ y ∈ G, (M x y : ℝ))^2) ≤ (C.card:ℝ)^2 * (b * X.card + (Y.card : ℝ)^2 * a) := by
  classical
  apply (leading_coeff_l2_cs_le X G C label hc M).trans
  have hs (c : γ) : (∑ x ∈ X, (∑ y ∈ G.filter (label · = c), (M x y : ℝ))^2) ≤
      b * X.card + (Y.card:ℝ)^2 * a := by
    let Gc := G.filter (label · = c)
    have sub : Gc ⊆ G := filter_subset _ _
    apply from_pairs X Gc Y (sub.trans hGY) M bad a b ha
      (fun x hx y hy => hu x hx y (sub hy))
    · apply le_trans _ hb
      exact_mod_cast card_le_card (filter_subset_filter _ (product_subset_product sub sub))
    · intro y hy z hz hbad
      exact hg y (sub hy) z (sub hz) ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) hbad
  calc _ ≤ (C.card:ℝ) * ∑ _c ∈ C, (b*X.card+(Y.card:ℝ)^2*a) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => hs c) (Nat.cast_nonneg _)
       _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end LiouvilleGram

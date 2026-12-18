import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterWeightedCenter
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace SelectionLeinster

open BigOperators Polynomial

abbrev NormalSubgroups (G : Type*) [Group G] := {N : Subgroup G // N.Normal}

instance {G : Type*} [Group G] (N : NormalSubgroups G) : N.1.Normal := N.2

noncomputable def extensionPolynomial (G : Type*) [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (r : NormalSubgroups G → ℕ) : Polynomial ℚ := by
  classical
  letI := Fintype.ofFinite (NormalSubgroups G)
  exact ∑ N, Polynomial.C (Nat.card ((N.1 ⊔ K).map (QuotientGroup.mk' K)) : ℚ) *
    Polynomial.X ^ r N

lemma card_sup_eq_kernel_mul_quotient {G : Type*} [Group G]
    (N K : Subgroup G) [K.Normal] :
    Nat.card (N ⊔ K :) = Nat.card K * Nat.card ((N ⊔ K).map (QuotientGroup.mk' K)) := by
  have h := card_normal_mul_image_quotient K (N ⊔ K)
  rw [sup_eq_right.mpr le_sup_right] at h
  exact h.symm

lemma extension_term_evaluation {G : Type*} [Group G]
    (N K : Subgroup G) [N.Normal] [K.Normal] (m r : ℕ)
    (hK : Nat.card K = 2^m) (hR : Nat.card (K.map (QuotientGroup.mk' N)) = 2^r) :
    (Nat.card N : ℚ) = 2^m *
      (Nat.card ((N ⊔ K).map (QuotientGroup.mk' K)) : ℚ) * (1/2 : ℚ)^r := by
  have h := card_normal_mul_image_quotient N K
  rw [card_sup_eq_kernel_mul_quotient N K, hK,hR] at h
  have hc : (Nat.card N : ℚ) * 2^r = 2^m *
      (Nat.card ((N ⊔ K).map (QuotientGroup.mk' K)) : ℚ) := by exact_mod_cast h
  rw [one_div_pow]
  simpa only [one_div] using (eq_mul_inv_iff_mul_eq₀ (by positivity)).mpr hc

open scoped Classical in
theorem normal_order_sum_evaluation {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (m : ℕ) (r : NormalSubgroups G → ℕ)
    (hK : Nat.card K = 2^m)
    (hR : ∀ N : NormalSubgroups G, Nat.card (K.map (QuotientGroup.mk' N.1)) = 2^(r N)) :
    letI := Fintype.ofFinite (NormalSubgroups G)
    (∑ N : NormalSubgroups G, (Nat.card N.1 : ℚ)) =
      2^m * (extensionPolynomial G K r).eval (1/2) := by
  letI := Fintype.ofFinite (NormalSubgroups G)
  haveI (N : NormalSubgroups G) : N.1.Normal := N.2
  simp only [extensionPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N _
  rw [extension_term_evaluation N.1 K m (r N) hK (hR N)]
  ring

open scoped Classical in
theorem weighted_center_sum_evaluation {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (m : ℕ) (r : NormalSubgroups G → ℕ)
    (hK : Nat.card K = 2^m)
    (hZ : ∀ N : NormalSubgroups G,
      Subgroup.center (G ⧸ N.1) = K.map (QuotientGroup.mk' N.1))
    (h2 : ∀ k ∈ K, k^2=1) :
    letI := Fintype.ofFinite (NormalSubgroups G)
    (∑ N : NormalSubgroups G,
      (Nat.card N.1 * Nat.card (SquareCenter (G ⧸ N.1)) : ℚ)) =
      2^m * (extensionPolynomial G K r).eval 1 := by
  letI := Fintype.ofFinite (NormalSubgroups G)
  haveI (N : NormalSubgroups G) : N.1.Normal := N.2
  simp only [extensionPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N _
  have h := weighted_squareCenter_eq_card_sup N.1 K (hZ N) h2
  rw [card_sup_eq_kernel_mul_quotient N.1 K,hK] at h
  exact_mod_cast h

end SelectionLeinster

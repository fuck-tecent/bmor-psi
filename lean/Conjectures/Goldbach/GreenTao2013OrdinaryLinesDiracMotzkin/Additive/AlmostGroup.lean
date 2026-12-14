import Mathlib

namespace Conjectures.Goldbach.GreenTao2013.Additive
private def repDiff {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (d : G) : ℕ :=
  (A.filter (fun a => a - d ∈ A)).card
private lemma repDiff_le {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (d : G) : repDiff A d ≤ A.card := Finset.card_filter_le _ _
private lemma mem_diff_of_repDiff_pos {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d : G} (h : 0 < repDiff A d) : d ∈ Finset.image₂ (· - ·) A A := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h; rw [Finset.mem_filter] at ha
  exact Finset.mem_image₂.mpr ⟨a, ha.1, a - d, ha.2, sub_sub_cancel a d⟩
private lemma repDiff_sub_ge {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (u v : G) : repDiff A u + repDiff A v ≤ A.card + repDiff A (u - v) := by
  let S := A.filter (fun a => a - u ∈ A); let T := A.filter (fun a => a - v ∈ A)
  have hu : (S ∪ T).card ≤ A.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hi : (S ∩ T).card ≤ repDiff A (u - v) := Finset.card_le_card_of_injOn (fun a => a - v)
    (fun a ha => by simp only [S, T, Finset.mem_coe, Finset.mem_inter, Finset.mem_filter] at ha ⊢; exact ⟨ha.2.2, by simpa [sub_sub_sub_cancel_right] using ha.1.2⟩)
    (fun _ _ _ _ h => sub_left_injective h)
  have hst := Finset.card_union_add_card_inter S T; change S.card + T.card ≤ A.card + repDiff A (u - v); omega
private lemma sum_repDiff_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ∑ d ∈ Finset.image₂ (· - ·) A A, repDiff A d = A.card * A.card := by
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 - p.2 ∈ Finset.image₂ (· - ·) A A := fun p hp => by
    rw [Finset.mem_product] at hp; exact Finset.mem_image₂.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  rw [← Finset.card_product, ← Finset.filter_true_of_mem hmaps,
      ← Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) (Finset.image₂ (· - ·) A A) (fun p => p.1 - p.2)]
  exact Finset.sum_congr rfl fun d _ => Finset.card_bij (fun a _ => (a, a - d))
    (fun a ha => by rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_product.mpr ⟨ha.1, ha.2⟩, sub_sub_cancel a d⟩)
    (fun _ _ _ _ h => (Prod.mk.inj h).1)
    (fun p hp => by rw [Finset.mem_filter, Finset.mem_product] at hp; exact ⟨p.1, Finset.mem_filter.mpr ⟨hp.1.1, by rw [← hp.2, sub_sub_cancel]; exact hp.1.2⟩, Prod.ext rfl (by rw [← hp.2, sub_sub_cancel])⟩)
private lemma sum_repDiff_subgrp {G : Type*} [AddCommGroup G] [DecidableEq G] (A H : Finset G) (hH0 : (0 : G) ∈ H) (hHsub : ∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) :
    ∑ d ∈ H, repDiff A d = ∑ a ∈ A, (A ∩ H.image (a + ·)).card := by
  have h1 : ∑ d ∈ H, repDiff A d = ∑ a ∈ A, (H.filter (fun d => a - d ∈ A)).card := by simp only [repDiff, Finset.card_filter]; exact Finset.sum_comm
  rw [h1]; exact Finset.sum_congr rfl fun a _ => Finset.card_bij (fun d _ => a - d)
    (fun d hd => by rw [Finset.mem_filter] at hd; exact Finset.mem_inter.mpr ⟨hd.2, Finset.mem_image.mpr ⟨0 - d, hHsub 0 hH0 d hd.1, by abel⟩⟩)
    (fun _ _ _ _ h => sub_right_injective h)
    (fun b hb => by rw [Finset.mem_inter, Finset.mem_image] at hb; obtain ⟨h, hh, rfl⟩ := hb.2; exact ⟨0 - h, Finset.mem_filter.mpr ⟨hHsub 0 hH0 h hh, by simpa [sub_eq_add_neg] using hb.1⟩, by abel⟩)
private lemma card_symmDiff_eq {G : Type*} [DecidableEq G] (A B : Finset G) : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := by ext x; simp [symmDiff, Finset.mem_union, Finset.mem_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A B; have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2; rw [hsd, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
private lemma exists_mem_ge_avg {α : Type*} {S : Finset α} {f : α → ℝ} {c : ℝ} (hS : S.Nonempty) (hsum : c * S.card ≤ ∑ x ∈ S, f x) : ∃ x ∈ S, c ≤ f x := by
  by_contra h; push Not at h
  have hlt := Finset.sum_lt_sum_of_nonempty hS h; rw [Finset.sum_const, nsmul_eq_mul] at hlt; linarith
private lemma popular_is_subgrp {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty) (hcard : ((Finset.image₂ (· - ·) A A).filter (fun d => A.card < 4 * repDiff A d)).card <
      2 * ((Finset.image₂ (· - ·) A A).filter (fun d => 3 * A.card < 4 * repDiff A d)).card) :
    let H := (Finset.image₂ (· - ·) A A).filter (fun d => A.card < 2 * repDiff A d)
    (0 : G) ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) := by
  let D := Finset.image₂ (· - ·) A A; let H := D.filter (fun d => A.card < 2 * repDiff A d)
  let H3 := D.filter (fun d => 3 * A.card < 4 * repDiff A d); let H14 := D.filter (fun d => A.card < 4 * repDiff A d)
  change H14.card < 2 * H3.card at hcard
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [Finset.mem_filter]; obtain ⟨a, ha⟩ := hA; have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    exact ⟨Finset.mem_image₂.mpr ⟨a, ha, a, ha, sub_self a⟩, by simp only [repDiff, sub_zero, Finset.filter_true_of_mem fun _ h => h]; omega⟩
  · have hsub : ∀ z ∈ H, H3.image (z - ·) ⊆ H14 := fun z hz w hw => by
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw; rw [Finset.mem_filter] at hz hh ⊢; have hge := repDiff_sub_ge A z h
      exact ⟨mem_diff_of_repDiff_pos (by omega), by omega⟩
    have hnd : ¬ Disjoint (H3.image (x - ·)) (H3.image (y - ·)) := fun hd => by
      have hle := Finset.card_le_card (Finset.union_subset (hsub x hx) (hsub y hy))
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ sub_right_injective, Finset.card_image_of_injective _ sub_right_injective] at hle; omega
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.mp hw1; obtain ⟨h2, hh2, heq⟩ := Finset.mem_image.mp hw2
    have hxy : x - y = h1 - h2 := by have h0 := sub_eq_zero.mpr heq; rw [← sub_eq_zero]; convert neg_eq_zero.mpr h0 using 1; abel
    rw [hxy, Finset.mem_filter]; rw [Finset.mem_filter] at hh1 hh2; have hge := repDiff_sub_ge A h1 h2; exact ⟨mem_diff_of_repDiff_pos (by omega), by omega⟩

theorem fournier_lemma {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {ε : ℝ} (hA : A.Nonempty) (_hε0 : 0 ≤ ε) (hε : ε < 1 / 60)
    (hdiff : ((Finset.image₂ (· - ·) A A).card : ℝ) ≤ (1 + ε) * A.card) :
    ∃ (H : Finset G) (x : G), (0 : G) ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) ∧
      ((symmDiff A (H.image (x + ·))).card : ℝ) ≤ 6 * ε * A.card := by
  let D := Finset.image₂ (· - ·) A A; let H := D.filter (fun d => A.card < 2 * repDiff A d); let H3 := D.filter (fun d => 3 * A.card < 4 * repDiff A d)
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hH3_card : (1 - 3 * ε) * A.card ≤ H3.card := by
    have hsp : ∑ d ∈ H3, repDiff A d + ∑ d ∈ D \ H3, repDiff A d = A.card * A.card := by rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), sum_repDiff_eq]
    have h1 : ∑ d ∈ H3, repDiff A d ≤ H3.card * A.card := (Finset.sum_le_sum fun d _ => repDiff_le A d).trans (by simp)
    have h2 : 4 * ∑ d ∈ D \ H3, repDiff A d ≤ 3 * (D \ H3).card * A.card := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun d hd => by simp only [H3, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hd; exact hd.2 hd.1).trans (by simp [mul_comm, mul_assoc])
    have h3 : (D \ H3).card + H3.card = D.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hreal : 4 * (A.card : ℝ) * A.card ≤ ((H3.card : ℝ) + 3 * D.card) * A.card := by exact_mod_cast (by nlinarith : 4 * A.card * A.card ≤ (H3.card + 3 * D.card) * A.card)
    nlinarith only [hreal, hdiff, hApos]
  obtain ⟨hH0, hHsub⟩ := popular_is_subgrp hA (by
    have hle : ((D.filter (fun d => A.card < 4 * repDiff A d)).card : ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    exact_mod_cast (show ((D.filter (fun d => A.card < 4 * repDiff A d)).card : ℝ) < 2 * H3.card by nlinarith only [hle, hdiff, hH3_card, hε, hApos]))
  have hsum_H : (1 - 2 * ε) * A.card * A.card ≤ (∑ d ∈ H, repDiff A d : ℕ) := by
    have hsp : ∑ d ∈ H, repDiff A d + ∑ d ∈ D \ H, repDiff A d = A.card * A.card := by rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), sum_repDiff_eq]
    have h2 : 2 * ∑ d ∈ D \ H, repDiff A d ≤ (D \ H).card * A.card := by rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun d hd => by simp only [H, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hd; exact hd.2 hd.1).trans (by simp)
    have hDH : ((D \ H).card : ℝ) + H.card = D.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun d => A.card < 2 * repDiff A d) D)
    have hHge : (H3.card : ℝ) ≤ H.card := Nat.cast_le.mpr (Finset.card_le_card fun d hd => by rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, by omega⟩)
    have hspR : ((∑ d ∈ H, repDiff A d : ℕ) : ℝ) + ((∑ d ∈ D \ H, repDiff A d : ℕ) : ℝ) = (A.card : ℝ) * A.card := by exact_mod_cast hsp
    have h2R : 2 * ((∑ d ∈ D \ H, repDiff A d : ℕ) : ℝ) ≤ ((D \ H).card : ℝ) * A.card := by exact_mod_cast h2
    nlinarith only [hspR, h2R, hDH, hHge, hH3_card, hdiff, hApos]
  obtain ⟨x, _, hx⟩ := exists_mem_ge_avg hA (show ((1 - 2 * ε) * A.card) * A.card ≤ ∑ a ∈ A, ((A ∩ H.image (a + ·)).card : ℝ) by
    rw [← Nat.cast_sum, ← sum_repDiff_subgrp A H hH0 hHsub]; linarith only [hsum_H])
  have hHle : (H.card : ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
  have hsd : ((symmDiff A (H.image (x + ·))).card : ℝ) + 2 * ((A ∩ H.image (x + ·)).card : ℝ) = (A.card : ℝ) + H.card := by exact_mod_cast (Finset.card_image_of_injective H (add_right_injective x) ▸ card_symmDiff_eq A (H.image (x + ·)))
  exact ⟨H, x, hH0, hHsub, by nlinarith only [hsd, hx, hHle, hdiff, _hε0, hApos]⟩

theorem energy_almost_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {δ : ℝ} (hA : A.Nonempty) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 100)
    (hE : (1 - δ) * (A.card : ℝ) ^ 3 ≤ ∑ d ∈ Finset.image₂ (· - ·) A A, (repDiff A d : ℝ) ^ 2) :
    ∃ (H : Finset G) (x : G), (0 : G) ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) ∧
      ((∑ d ∈ Finset.image₂ (· - ·) A A \ H, repDiff A d : ℕ) : ℝ) ≤ 4 * δ * (A.card : ℝ) ^ 2 ∧
      ((A \ H.image (x + ·)).card : ℝ) ≤ 4 * δ * A.card ∧
      ((H.image (x + ·) \ A).card : ℝ) ≤ 136 * δ * A.card ∧
      ((symmDiff A (H.image (x + ·))).card : ℝ) ≤ 140 * δ * A.card := by
  let D := Finset.image₂ (· - ·) A A; let H := D.filter (fun d => A.card < 2 * repDiff A d)
  let H3 := D.filter (fun d => 3 * A.card < 4 * repDiff A d); let H14 := D.filter (fun d => A.card < 4 * repDiff A d)
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA); have hsumD : (∑ d ∈ D, (repDiff A d : ℝ)) = (A.card : ℝ) ^ 2 := by rw [← Nat.cast_sum, sum_repDiff_eq]; push_cast; ring
  have htail3 : (∑ d ∈ D \ H3, (repDiff A d : ℝ)) ≤ 4 * δ * (A.card : ℝ) ^ 2 := by
    have hdiff_sum : ∑ d ∈ D, (repDiff A d : ℝ) * ((A.card : ℝ) - repDiff A d) ≤ δ * (A.card : ℝ) ^ 3 := by
      have heq : ∑ d ∈ D, (repDiff A d : ℝ) * ((A.card : ℝ) - repDiff A d) = (∑ d ∈ D, (repDiff A d : ℝ)) * A.card - ∑ d ∈ D, (repDiff A d : ℝ) ^ 2 := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      rw [heq, hsumD]; nlinarith only [hE]
    have h1 : ((A.card : ℝ) / 4) * ∑ d ∈ D \ H3, (repDiff A d : ℝ) ≤ ∑ d ∈ D \ H3, (repDiff A d : ℝ) * ((A.card : ℝ) - repDiff A d) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
      simp only [H3, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hd
      have hle : 4 * (repDiff A d : ℝ) ≤ 3 * A.card := by exact_mod_cast hd.2 hd.1
      nlinarith only [hle, Nat.cast_nonneg (α := ℝ) (repDiff A d)]
    have h2 : ∑ d ∈ D \ H3, (repDiff A d : ℝ) * ((A.card : ℝ) - repDiff A d) ≤ ∑ d ∈ D, (repDiff A d : ℝ) * ((A.card : ℝ) - repDiff A d) := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun d _ _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (repDiff_le A d))); nlinarith only [h1, h2, hdiff_sum, hApos]
  have hH3_card : (1 - 4 * δ) * A.card ≤ H3.card := by
    have hsp : ∑ d ∈ H3, (repDiff A d : ℝ) + ∑ d ∈ D \ H3, (repDiff A d : ℝ) = (A.card : ℝ) ^ 2 := by rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hsumD]
    have h1 : ∑ d ∈ H3, (repDiff A d : ℝ) ≤ (H3.card : ℝ) * A.card := (Finset.sum_le_sum fun d _ => Nat.cast_le.mpr (repDiff_le A d)).trans (by simp); nlinarith only [hsp, h1, htail3, hApos]
  have hH14_card : (H14.card : ℝ) ≤ (4 / 3 + 16 * δ) * A.card := by
    have hH3_le : (H3.card : ℝ) ≤ (4 / 3) * A.card := by
      have h1 : (3 / 4 : ℝ) * A.card * H3.card ≤ ∑ d ∈ H3, (repDiff A d : ℝ) :=
        (by simp [mul_comm] : (3 / 4 : ℝ) * A.card * H3.card = ∑ _d ∈ H3, (3 / 4 : ℝ) * A.card).trans_le
          (Finset.sum_le_sum fun d hd => by rw [Finset.mem_filter] at hd; have h : 3 * (A.card : ℝ) ≤ 4 * repDiff A d := (by exact_mod_cast le_of_lt hd.2); linarith only [h])
      have h2 : ∑ d ∈ H3, (repDiff A d : ℝ) ≤ (A.card : ℝ) ^ 2 := by rw [← hsumD]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      nlinarith only [h1, h2, hApos]
    have hdiff_le : ((H14 \ H3).card : ℝ) ≤ 16 * δ * A.card := by
      have h1 : ((A.card : ℝ) / 4) * (H14 \ H3).card ≤ ∑ d ∈ H14 \ H3, (repDiff A d : ℝ) :=
        (by simp [mul_comm] : ((A.card : ℝ) / 4) * (H14 \ H3).card = ∑ _d ∈ H14 \ H3, (A.card : ℝ) / 4).trans_le
          (Finset.sum_le_sum fun d hd => by rw [Finset.mem_sdiff, Finset.mem_filter] at hd; have h : (A.card : ℝ) ≤ 4 * repDiff A d := (by exact_mod_cast le_of_lt hd.1.2); linarith only [h])
      have h2 : ∑ d ∈ H14 \ H3, (repDiff A d : ℝ) ≤ ∑ d ∈ D \ H3, (repDiff A d : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) subset_rfl) fun _ _ _ => Nat.cast_nonneg _; nlinarith only [h1, h2, htail3, hApos]
    have hadd : ((H14 \ H3).card : ℝ) + H3.card = H14.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card (show H3 ⊆ H14 from fun d hd => by rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, by omega⟩)
    linarith only [hadd, hH3_le, hdiff_le]
  obtain ⟨hH0, hHsub⟩ := popular_is_subgrp hA (by exact_mod_cast (show (H14.card : ℝ) < 2 * H3.card by nlinarith only [hH14_card, hH3_card, hδ, hApos]))
  have htailH : ((∑ d ∈ D \ H, repDiff A d : ℕ) : ℝ) ≤ 4 * δ * (A.card : ℝ) ^ 2 := by rw [Nat.cast_sum]; exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff subset_rfl (fun d hd => by rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, by omega⟩)) fun _ _ _ => Nat.cast_nonneg _).trans htail3
  have hsumH : (1 - 4 * δ) * (A.card : ℝ) ^ 2 ≤ ∑ d ∈ H, (repDiff A d : ℝ) := by
    have hsp : ∑ d ∈ H, (repDiff A d : ℝ) + ∑ d ∈ D \ H, (repDiff A d : ℝ) = (A.card : ℝ) ^ 2 := by rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hsumD]
    rw [Nat.cast_sum] at htailH; linarith only [hsp, htailH]
  obtain ⟨x, _, hx⟩ := exists_mem_ge_avg hA (show ((1 - 4 * δ) * A.card) * A.card ≤ ∑ a ∈ A, ((A ∩ H.image (a + ·)).card : ℝ) by
    rw [← Nat.cast_sum, ← sum_repDiff_subgrp A H hH0 hHsub, Nat.cast_sum]; nlinarith only [hsumH])
  let A1 := A ∩ H.image (x + ·); let B := A \ H.image (x + ·)
  have hA1_ge : (1 - 4 * δ) * A.card ≤ A1.card := hx
  have hBcard : (B.card : ℝ) ≤ 4 * δ * A.card := by
    have h : (B.card : ℝ) + A1.card = A.card := by exact_mod_cast Finset.card_sdiff_add_card_inter A (H.image (x + ·))
    linarith only [h, hA1_ge]
  have hA1_le : (A1.card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hsplit_r : ∀ d ∈ H, repDiff A d = repDiff A1 d + repDiff B d := fun d hd => by
    have hdisj : Disjoint (A1.filter (fun a => a - d ∈ A1)) (B.filter (fun a => a - d ∈ B)) := Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2)
    have hu : A.filter (fun a => a - d ∈ A) = A1.filter (fun a => a - d ∈ A1) ∪ B.filter (fun a => a - d ∈ B) := by
      ext a; simp only [A1, B, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      have hshift : a ∈ H.image (x + ·) ↔ a - d ∈ H.image (x + ·) := by
        simp only [Finset.mem_image]
        exact ⟨fun ⟨h, hh, heq⟩ => ⟨h - d, hHsub h hh d hd, by rw [← heq]; abel⟩,
               fun ⟨h, hh, heq⟩ => ⟨h - (0 - d), hHsub h hh (0 - d) (hHsub 0 hH0 d hd), by have h0 : x + (h - (0 - d)) = (x + h) + d := (by abel); rw [h0, heq, sub_add_cancel]⟩⟩
      tauto
    rw [repDiff, repDiff, repDiff, hu, Finset.card_union_of_disjoint hdisj]
  have hE_A1 : (1 - 17 * δ) * (A.card : ℝ) ^ 3 ≤ ∑ d ∈ H, (repDiff A1 d : ℝ) ^ 2 := by
    have hsp : ∑ d ∈ H, (repDiff A d : ℝ) ^ 2 + ∑ d ∈ D \ H, (repDiff A d : ℝ) ^ 2 = ∑ d ∈ D, (repDiff A d : ℝ) ^ 2 := by rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have htail2 : ∑ d ∈ D \ H, (repDiff A d : ℝ) ^ 2 ≤ 4 * δ * (A.card : ℝ) ^ 3 := by
      have h1 : ∑ d ∈ D \ H, (repDiff A d : ℝ) ^ 2 ≤ (A.card : ℝ) * ((∑ d ∈ D \ H, repDiff A d : ℕ) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (repDiff_le A d)) (Nat.cast_nonneg _)
      nlinarith only [h1, htailH, hApos]
    have hBsum : ∑ d ∈ H, (repDiff B d : ℝ) ≤ (B.card : ℝ) ^ 2 := by
      have hle : ∑ d ∈ H, repDiff B d ≤ ∑ d ∈ Finset.image₂ (· - ·) B B, repDiff B d := by rw [← Finset.sum_filter_ne_zero (s := H)]; exact Finset.sum_le_sum_of_subset fun d hd => mem_diff_of_repDiff_pos (Nat.pos_of_ne_zero (Finset.mem_filter.mp hd).2)
      rw [sum_repDiff_eq] at hle; rw [← Nat.cast_sum]; exact_mod_cast (by simpa [sq] using hle)
    have hdiff2 : ∑ d ∈ H, (repDiff A d : ℝ) ^ 2 ≤ ∑ d ∈ H, (repDiff A1 d : ℝ) ^ 2 + 3 * A.card * ∑ d ∈ H, (repDiff B d : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun d hd => ?_
      have hsr : (repDiff A d : ℝ) = repDiff A1 d + repDiff B d := by exact_mod_cast hsplit_r d hd
      have h1 : (repDiff A1 d : ℝ) ≤ A.card := le_trans (Nat.cast_le.mpr (repDiff_le A1 d)) hA1_le; have h2 : (repDiff B d : ℝ) ≤ A.card := Nat.cast_le.mpr ((repDiff_le B d).trans (Finset.card_le_card Finset.sdiff_subset))
      nlinarith only [hsr, h1, h2, Nat.cast_nonneg (α := ℝ) (repDiff B d)]
    have hBsq : (B.card : ℝ) ^ 2 ≤ 4 * δ * (A.card : ℝ) ^ 2 := by nlinarith only [hBcard, hδ0, hδ, hApos, Nat.cast_nonneg (α := ℝ) B.card]
    nlinarith only [hsp, htail2, hBsum, hdiff2, hBsq, hE, hApos]
  have hsum_A1 : ∑ d ∈ H, (repDiff A1 d : ℝ) = (A1.card : ℝ) ^ 2 := by
    have hsub : Finset.image₂ (· - ·) A1 A1 ⊆ H := fun d hd => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.mp hd
      obtain ⟨h1, hh1, heq1⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2; obtain ⟨h2, hh2, heq2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).2
      rw [← heq1, ← heq2, add_sub_add_left_eq_sub]; exact hHsub h1 hh1 h2 hh2
    have hle := (Finset.sum_subset hsub fun d _ hd => Nat.eq_zero_of_not_pos fun hpos => hd (mem_diff_of_repDiff_pos hpos)).symm
    rw [← Nat.cast_sum, hle, sum_repDiff_eq]; push_cast; ring
  have hH_minus_A1 : (H.card : ℝ) - A1.card ≤ 136 * δ * A.card := by
    have hlow : ((A.card : ℝ) / 4) * ((A1.card : ℝ) * ((H.card : ℝ) - A1.card)) ≤ ∑ d ∈ H, (repDiff A1 d : ℝ) * ((A1.card : ℝ) - repDiff A1 d) := by
      have heq : (A1.card : ℝ) * ((H.card : ℝ) - A1.card) = ∑ d ∈ H, ((A1.card : ℝ) - repDiff A1 d) := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_A1]; ring
      rw [heq, Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
      have hsr : (repDiff A d : ℝ) = repDiff A1 d + repDiff B d := by exact_mod_cast hsplit_r d hd
      have hrd : (A.card : ℝ) < 2 * repDiff A d := by exact_mod_cast (Finset.mem_filter.mp hd).2
      have hr1_ge : (A.card : ℝ) / 4 ≤ repDiff A1 d := by nlinarith only [hsr, hrd, Nat.cast_le (α := ℝ).mpr (repDiff_le B d), hBcard, hδ, hApos]
      nlinarith only [hr1_ge, Nat.cast_le (α := ℝ).mpr (repDiff_le A1 d)]
    have hup : ∑ d ∈ H, (repDiff A1 d : ℝ) * ((A1.card : ℝ) - repDiff A1 d) ≤ 17 * δ * (A.card : ℝ) ^ 3 := by
      have heq : ∑ d ∈ H, (repDiff A1 d : ℝ) * ((A1.card : ℝ) - repDiff A1 d) = (A1.card : ℝ) ^ 3 - ∑ d ∈ H, (repDiff A1 d : ℝ) ^ 2 := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_A1, sq]; ring
      rw [heq]; linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hA1_le 3, hE_A1]
    have hH_ge_A1 : (A1.card : ℝ) ≤ H.card := by
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := H.image (x + ·)))
      rw [Finset.card_image_of_injective _ (add_right_injective x)] at hle; exact_mod_cast hle
    have hprod1 : ((A.card : ℝ) / 4) * ((A.card : ℝ) / 2) * ((H.card : ℝ) - A1.card) ≤ 17 * δ * (A.card : ℝ) ^ 3 := by
      have hnn : 0 ≤ ((A.card : ℝ) / 4) * ((H.card : ℝ) - A1.card) := by nlinarith only [hApos, hH_ge_A1]
      nlinarith only [show (A.card : ℝ) / 2 ≤ A1.card by nlinarith only [hA1_ge, hδ, hApos], hnn, hlow, hup]
    nlinarith only [hprod1, sq_pos_of_pos hApos]
  have hHA : ((H.image (x + ·) \ A).card : ℝ) = (H.card : ℝ) - A1.card := by
    have h := Finset.card_sdiff_add_card_inter (H.image (x + ·)) A; rw [Finset.card_image_of_injective _ (add_right_injective x), Finset.inter_comm] at h
    have hR : ((H.image (x + ·) \ A).card : ℝ) + A1.card = H.card := by exact_mod_cast h
    linarith only [hR]
  have hsd : ((symmDiff A (H.image (x + ·))).card : ℝ) = (B.card : ℝ) + ((H.image (x + ·) \ A).card : ℝ) := by
    have h := card_symmDiff_eq A (H.image (x + ·)); have h1 := Finset.card_sdiff_add_card_inter A (H.image (x + ·)); change B.card + (A ∩ H.image (x + ·)).card = A.card at h1; have h2 := Finset.card_sdiff_add_card_inter (H.image (x + ·)) A; rw [Finset.inter_comm] at h2
    exact_mod_cast (show (symmDiff A (H.image (x + ·))).card = B.card + (H.image (x + ·) \ A).card by omega)
  exact ⟨H, x, hH0, hHsub, htailH, hBcard, by linarith only [hHA, hH_minus_A1], by linarith only [hsd, hBcard, hHA, hH_minus_A1]⟩

theorem almost_group_triples {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B C : Finset G} {n K : ℝ} (hK1 : 1 ≤ K) (hKn : K ≤ (1 / 10000 : ℝ) * n)
    (hAlo : n - K ≤ A.card) (hAhi : (A.card : ℝ) ≤ n + K)
    (hBlo : n - K ≤ B.card) (hBhi : (B.card : ℝ) ≤ n + K)
    (_hClo : n - K ≤ C.card) (hChi : (C.card : ℝ) ≤ n + K)
    (hbad : (((A ×ˢ B).filter (fun p => p.1 + p.2 ∉ C)).card : ℝ) ≤ K * n) :
    ∃ (H : Finset G) (x y : G), (0 : G) ∈ H ∧ (∀ u ∈ H, ∀ v ∈ H, u - v ∈ H) ∧
      ((symmDiff A (H.image (x + ·))).card : ℝ) ≤ 4000 * K ∧
      ((symmDiff B (H.image (y + ·))).card : ℝ) ≤ 4000 * K ∧
      ((symmDiff C (H.image (x + y + ·))).card : ℝ) ≤ 4000 * K := by
  have hn_pos : 0 < n := by linarith only [hK1, hKn]
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0 : ℝ) < A.card by linarith only [hAlo, hK1, hKn]))
  have hBne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0 : ℝ) < B.card by linarith only [hBlo, hK1, hKn]))
  let Γ := (A ×ˢ B).filter (fun p => p.1 + p.2 ∈ C)
  have hΓcard : n ^ 2 - 3 * K * n ≤ Γ.card := by
    have hpart : Γ.card + ((A ×ˢ B).filter (fun p => p.1 + p.2 ∉ C)).card = A.card * B.card := by rw [← Finset.card_product]; exact Finset.card_filter_add_card_filter_not _
    have hR : (Γ.card : ℝ) + (((A ×ˢ B).filter (fun p => p.1 + p.2 ∉ C)).card : ℝ) = (A.card : ℝ) * B.card := by exact_mod_cast hpart
    nlinarith only [hR, hAlo, hBlo, hbad, hK1, hKn]
  let DA := Finset.image₂ (· - ·) A A; let EAB : ℝ := ∑ d ∈ DA, (repDiff A d : ℝ) * (repDiff B d : ℝ)
  have hEAB_ge : n ^ 3 - 7 * K * n ^ 2 ≤ EAB := by
    let Q := ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2); let QΓ := (Γ ×ˢ Γ).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have hQΓ_le : QΓ.card ≤ Q.card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
    have hQΓ_eq : QΓ.card = ∑ c ∈ C, (Γ.filter (fun p => p.1 + p.2 = c)).card ^ 2 := by
      have hmaps : ∀ q ∈ QΓ, q.1.1 + q.1.2 ∈ C := fun q hq => (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1).2
      rw [← Finset.filter_true_of_mem hmaps, ← Finset.sum_card_fiberwise_eq_card_filter QΓ C (fun q => q.1.1 + q.1.2)]
      refine Finset.sum_congr rfl fun c _ => ?_; rw [sq, ← Finset.card_product]; congr 1; ext q; simp only [QΓ, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.1, h3⟩, ⟨h1.2, h2.symm.trans h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩⟩
    have hQ_eq : Q.card = ∑ d ∈ DA, repDiff A d * repDiff B d := by
      have hmaps : ∀ q ∈ Q, q.1.1 - q.2.1 ∈ DA := fun q hq => by
        have h := Finset.mem_product.mp (Finset.mem_filter.mp hq).1; exact Finset.mem_image₂.mpr ⟨q.1.1, (Finset.mem_product.mp h.1).1, q.2.1, (Finset.mem_product.mp h.2).1, rfl⟩
      rw [← Finset.filter_true_of_mem hmaps, ← Finset.sum_card_fiberwise_eq_card_filter Q DA (fun q => q.1.1 - q.2.1)]
      refine Finset.sum_congr rfl fun d _ => ?_; rw [repDiff, repDiff, ← Finset.card_product]
      refine Finset.card_bij (fun q _ => (q.1.1, q.2.2)) (fun q hq => ?_) (fun q1 hq1 q2 hq2 heq => ?_) (fun p hp => ?_)
      · simp only [Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.1.1.1, by rw [← hq.2, sub_sub_cancel]; exact hq.1.1.2.1⟩, ⟨hq.1.1.2.2, by rw [← hq.2, show q.2.2 - (q.1.1 - q.2.1) = q.1.2 by have h0 := sub_eq_zero.mpr hq.1.2; rw [← sub_eq_zero]; convert neg_eq_zero.mpr h0 using 1; abel]; exact hq.1.1.1.2⟩⟩
      · simp only [Q, Finset.mem_filter, Finset.mem_product] at hq1 hq2; simp only [Prod.mk.injEq] at heq
        have h21 : q1.2.1 = q2.2.1 := by rw [← sub_sub_cancel q1.1.1 q1.2.1, hq1.2, ← hq2.2, heq.1, sub_sub_cancel]
        have h12 : q1.1.2 = q2.1.2 := by have h1 := hq1.1.2; rw [heq.1, h21, heq.2, ← hq2.1.2] at h1; exact add_left_cancel h1
        exact Prod.ext (Prod.ext heq.1 h12) (Prod.ext h21 heq.2)
      · simp only [Finset.mem_product, Finset.mem_filter] at hp
        exact ⟨((p.1, p.2 - d), (p.1 - d, p.2)), by simp only [Q, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨⟨⟨hp.1.1, hp.2.2⟩, ⟨hp.1.2, hp.2.1⟩⟩, by abel⟩, sub_sub_cancel p.1 d⟩, rfl⟩
    have hsumΓ : ∑ c ∈ C, ((Γ.filter (fun p => p.1 + p.2 = c)).card : ℝ) = Γ.card := by rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem fun p hp => (Finset.mem_filter.mp hp).2]
    have hcs := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => ((Γ.filter (fun p => p.1 + p.2 = c)).card : ℝ)); rw [hsumΓ] at hcs
    have hQleR : ∑ c ∈ C, ((Γ.filter (fun p => p.1 + p.2 = c)).card : ℝ) ^ 2 ≤ EAB := by have h1 : (QΓ.card : ℝ) ≤ Q.card := Nat.cast_le.mpr hQΓ_le; rw [hQΓ_eq, hQ_eq] at h1; simpa [EAB, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h1
    have hEAB_nn : 0 ≤ EAB := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : (n ^ 2 - 3 * K * n) ^ 2 ≤ (n + K) * EAB := (pow_le_pow_left₀ (by nlinarith only [hK1, hKn, hn_pos]) hΓcard 2).trans
      ((hcs.trans (mul_le_mul_of_nonneg_left hQleR (Nat.cast_nonneg _))).trans (mul_le_mul_of_nonneg_right hChi hEAB_nn))
    have h2 : (n + K) * (n ^ 3 - 7 * K * n ^ 2) ≤ (n ^ 2 - 3 * K * n) ^ 2 := by
      have heq : (n ^ 2 - 3 * K * n) ^ 2 - (n + K) * (n ^ 3 - 7 * K * n ^ 2) = 16 * K ^ 2 * n ^ 2 := by ring
      nlinarith only [heq, show (0 : ℝ) ≤ K ^ 2 * n ^ 2 by positivity]
    exact le_of_mul_le_mul_left (h2.trans h1) (by linarith only [hK1, hn_pos])
  have hEA : (1 - 23 * K / n) * (A.card : ℝ) ^ 3 ≤ ∑ d ∈ DA, (repDiff A d : ℝ) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq DA (fun d => (repDiff A d : ℝ)) (fun d => (repDiff B d : ℝ))
    have hEB : ∑ d ∈ DA, (repDiff B d : ℝ) ^ 2 ≤ (B.card : ℝ) ^ 3 := by
      have h1 : ∑ d ∈ DA, (repDiff B d : ℝ) ^ 2 ≤ (B.card : ℝ) * ∑ d ∈ DA, (repDiff B d : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (repDiff_le B d)) (Nat.cast_nonneg _)
      have h2 : ∑ d ∈ DA, repDiff B d ≤ ∑ d ∈ Finset.image₂ (· - ·) B B, repDiff B d := by rw [← Finset.sum_filter_ne_zero (s := DA)]; exact Finset.sum_le_sum_of_subset fun d hd => mem_diff_of_repDiff_pos (Nat.pos_of_ne_zero (Finset.mem_filter.mp hd).2)
      rw [sum_repDiff_eq] at h2
      have h2R : ∑ d ∈ DA, (repDiff B d : ℝ) ≤ (B.card : ℝ) ^ 2 := by rw [← Nat.cast_sum]; exact_mod_cast (by simpa [sq] using h2)
      nlinarith only [h1, h2R, Nat.cast_nonneg (α := ℝ) B.card]
    have hEsq : EAB ^ 2 ≤ (∑ d ∈ DA, (repDiff A d : ℝ) ^ 2) * (B.card : ℝ) ^ 3 := hcs.trans (mul_le_mul_of_nonneg_left hEB (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    let t := K / n; have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 10000 := by rw [div_le_iff₀ hn_pos]; linarith only [hKn]
    have htn : t * n = K := div_mul_cancel₀ K (ne_of_gt hn_pos); have h1t3 : (1 + t) ^ 3 ≤ 1 + 4 * t := by nlinarith only [ht0, ht1, sq_nonneg t]
    have h1t6 : (1 + t) ^ 6 ≤ 1 + 9 * t := by
      have hsq := pow_le_pow_left₀ (by positivity) h1t3 2; have heq : (1 + t) ^ 6 = ((1 + t) ^ 3) ^ 2 := by ring
      nlinarith only [hsq, heq, ht0, ht1]
    have hpoly : (1 - 23 * t) * (1 + t) ^ 6 ≤ (1 - 7 * t) ^ 2 := by nlinarith only [h1t6, ht0, ht1]
    have hA3 : (A.card : ℝ) ^ 3 ≤ (1 + t) ^ 3 * n ^ 3 := by simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) (show (A.card : ℝ) ≤ (1 + t) * n by linarith only [hAhi, htn]) 3
    have hB3 : (B.card : ℝ) ^ 3 ≤ (1 + t) ^ 3 * n ^ 3 := by simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) (show (B.card : ℝ) ≤ (1 + t) * n by linarith only [hBhi, htn]) 3
    have hEAB2 : (1 - 7 * t) ^ 2 * n ^ 6 ≤ EAB ^ 2 := by
      have hge' : (1 - 7 * t) * n ^ 3 ≤ EAB := by have htn3 : t * n ^ 3 = K * n ^ 2 := by simp only [t]; field_simp
                                                  nlinarith only [hEAB_ge, htn3]
      simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by nlinarith only [ht0, ht1, pow_pos hn_pos 3]) hge' 2
    have hAB3 : (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 3 ≤ (1 + t) ^ 6 * n ^ 6 := by simpa only [show (1 + t) ^ 3 * n ^ 3 * ((1 + t) ^ 3 * n ^ 3) = (1 + t) ^ 6 * n ^ 6 by ring] using mul_le_mul hA3 hB3 (by positivity) (by positivity)
    have h1 : (1 - 23 * t) * (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 3 ≤ (1 - 7 * t) ^ 2 * n ^ 6 := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hAB3 (by linarith only [ht1])).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ n ^ 6))
    rw [show 1 - 23 * K / n = 1 - 23 * t by simp only [t]; ring]; exact le_of_mul_le_mul_right (h1.trans (hEAB2.trans hEsq)) (pow_pos (by linarith only [hBlo, hK1, hKn] : (0 : ℝ) < B.card) 3)
  obtain ⟨H, x, hH0, hHsub, htailH, hAB, hHA, hsdA⟩ := energy_almost_subgroup hAne (by positivity) (by rw [div_lt_iff₀ hn_pos]; linarith only [hKn, hn_pos]) hEA
  have hH_hi : (H.card : ℝ) ≤ n + 3200 * K := by
    have h1 := Finset.card_sdiff_add_card_inter (H.image (x + ·)) A; rw [Finset.card_image_of_injective _ (add_right_injective x), Finset.inter_comm] at h1
    have h2 : ((H.image (x + ·) \ A).card : ℝ) + ((A ∩ H.image (x + ·)).card : ℝ) = H.card := by exact_mod_cast h1
    have h3 : ((A ∩ H.image (x + ·)).card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
    have hδA : 136 * (23 * K / n) * A.card ≤ 3199 * K := by rw [show 136 * (23 * K / n) * A.card = 3128 * K * A.card / n by ring, div_le_iff₀ hn_pos]; nlinarith only [hAhi, hK1, hKn]
    linarith only [h2, h3, hAhi, hHA, hδA]
  have hsumB_H : n ^ 2 - 102 * K * n ≤ (∑ d ∈ H, repDiff B d : ℕ) := by
    have hE1 : EAB ≤ (A.card : ℝ) * ∑ d ∈ H, (repDiff B d : ℝ) + (B.card : ℝ) * ((∑ d ∈ DA \ H, repDiff A d : ℕ) : ℝ) := by
      have hd : Disjoint (DA ∩ H) (DA \ H) := Finset.disjoint_left.mpr fun d h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu : (DA ∩ H) ∪ (DA \ H) = DA := by ext d; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hsp : EAB = ∑ d ∈ DA ∩ H, (repDiff A d : ℝ) * repDiff B d + ∑ d ∈ DA \ H, (repDiff A d : ℝ) * repDiff B d := by rw [← Finset.sum_union hd, hu]
      have h1 : ∑ d ∈ DA ∩ H, (repDiff A d : ℝ) * repDiff B d ≤ (A.card : ℝ) * ∑ d ∈ H, (repDiff B d : ℝ) :=
        (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (repDiff_le A d)) (Nat.cast_nonneg _)).trans
          (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h2 : ∑ d ∈ DA \ H, (repDiff A d : ℝ) * repDiff B d ≤ (B.card : ℝ) * ((∑ d ∈ DA \ H, repDiff A d : ℕ) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun d _ => by rw [mul_comm (B.card : ℝ)]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (repDiff_le B d)) (Nat.cast_nonneg _)
      linarith only [hsp, h1, h2]
    have hA2_le : (A.card : ℝ) ^ 2 ≤ 1.01 * n ^ 2 := by nlinarith only [hAhi, hK1, hKn, Nat.cast_nonneg (α := ℝ) A.card]
    have htail_bd : (B.card : ℝ) * (4 * (23 * K / n) * (A.card : ℝ) ^ 2) ≤ 94 * K * n ^ 2 := by
      have h1 : (B.card : ℝ) * (A.card : ℝ) ^ 2 ≤ 1.02 * n ^ 3 := by nlinarith only [hBhi, hA2_le, hK1, hKn, hn_pos, Nat.cast_nonneg (α := ℝ) B.card]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hK1] : (0 : ℝ) ≤ 92 * K)
      rw [show (B.card : ℝ) * (4 * (23 * K / n) * (A.card : ℝ) ^ 2) = 92 * K * ((B.card : ℝ) * (A.card : ℝ) ^ 2) / n by ring, div_le_iff₀ hn_pos]
      have h3 : 92 * K * (1.02 * n ^ 3) ≤ 94 * K * n ^ 2 * n := by
        have : 94 * K * n ^ 2 * n - 92 * K * (1.02 * n ^ 3) = 0.16 * K * n ^ 3 := by ring
        nlinarith only [this, hK1, pow_pos hn_pos 3]
      linarith only [h2, h3]
    have hA_mul : n ^ 3 - 101 * K * n ^ 2 ≤ (A.card : ℝ) * ((∑ d ∈ H, repDiff B d : ℕ) : ℝ) := by rw [Nat.cast_sum]; linarith only [hE1, hEAB_ge, (mul_le_mul_of_nonneg_left htailH (Nat.cast_nonneg _)).trans htail_bd]
    have hprod : (n + K) * (n ^ 2 - 102 * K * n) ≤ (n + K) * ((∑ d ∈ H, repDiff B d : ℕ) : ℝ) := by
      have h0 : (n + K) * (n ^ 2 - 102 * K * n) = n ^ 3 - 101 * K * n ^ 2 - 102 * K ^ 2 * n := by ring
      have h1 : (A.card : ℝ) * ((∑ d ∈ H, repDiff B d : ℕ) : ℝ) ≤ (n + K) * ((∑ d ∈ H, repDiff B d : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hAhi (Nat.cast_nonneg _); nlinarith only [h0, h1, hA_mul, show (0 : ℝ) ≤ K ^ 2 * n by positivity]
    exact le_of_mul_le_mul_left hprod (by linarith only [hK1, hn_pos])
  obtain ⟨y, _, hy⟩ := exists_mem_ge_avg hBne (show (n - 104 * K) * B.card ≤ ∑ b ∈ B, ((B ∩ H.image (b + ·)).card : ℝ) by
    rw [← Nat.cast_sum, ← sum_repDiff_subgrp B H hH0 hHsub]; nlinarith only [hsumB_H, hBhi, hK1, hKn])
  let A1 := A ∩ H.image (x + ·); let B1 := B ∩ H.image (y + ·); let C1 := C ∩ H.image (x + y + ·)
  have hA1_lo : n - 100 * K ≤ A1.card := by
    have h1 : ((A \ H.image (x + ·)).card : ℝ) + A1.card = A.card := by exact_mod_cast Finset.card_sdiff_add_card_inter A (H.image (x + ·))
    have hδA : 4 * (23 * K / n) * A.card ≤ 99 * K := by rw [show 4 * (23 * K / n) * A.card = 92 * K * A.card / n by ring, div_le_iff₀ hn_pos]; nlinarith only [hAhi, hK1, hKn]
    linarith only [h1, hAB, hδA, hAlo]
  have hC1_lo : n - 106 * K ≤ C1.card := by
    let Γ1 := (A1 ×ˢ B1) ∩ Γ
    have hΓ1_ge : (A1.card : ℝ) * B1.card - K * n ≤ Γ1.card := by
      have hsub : A1 ×ˢ B1 \ Γ1 ⊆ (A ×ˢ B).filter (fun p => p.1 + p.2 ∉ C) := fun p hp => by
        simp only [Γ1, Γ, A1, B1, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product, Finset.mem_filter] at hp ⊢
        exact ⟨⟨hp.1.1.1, hp.1.2.1⟩, fun hc => hp.2 ⟨hp.1, ⟨⟨hp.1.1.1, hp.1.2.1⟩, hc⟩⟩⟩
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := A1 ×ˢ B1) (s₂ := Γ)); rw [Finset.card_product] at h1
      have h1R : ((A1 ×ˢ B1 \ Γ1).card : ℝ) + Γ1.card = (A1.card : ℝ) * B1.card := by exact_mod_cast h1
      linarith only [h1R, (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hbad]
    have hΓ1_le : Γ1.card ≤ C1.card * A1.card := by
      have hmaps : ∀ p ∈ Γ1, p.1 + p.2 ∈ C1 := fun p hp => by
        simp only [Γ1, Γ, A1, B1, C1, Finset.mem_inter, Finset.mem_product, Finset.mem_filter] at hp ⊢
        obtain ⟨h1, hh1, heq1⟩ := Finset.mem_image.mp hp.1.1.2; obtain ⟨h2, hh2, heq2⟩ := Finset.mem_image.mp hp.1.2.2
        exact ⟨hp.2.2, Finset.mem_image.mpr ⟨h1 - (0 - h2), hHsub h1 hh1 (0 - h2) (hHsub 0 hH0 h2 hh2), by rw [← heq1, ← heq2]; abel⟩⟩
      rw [← Finset.filter_true_of_mem hmaps, ← Finset.sum_card_fiberwise_eq_card_filter Γ1 C1 (fun p => p.1 + p.2)]
      exact (Finset.sum_le_sum fun c _ => Finset.card_le_card_of_injOn Prod.fst
        (fun p hp => by simp only [Γ1, Finset.mem_coe, Finset.mem_filter, Finset.mem_inter, Finset.mem_product] at hp; exact hp.1.1.1)
        (fun p1 hp1 p2 hp2 h => Prod.ext h (add_left_cancel ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm |>.trans (by rw [h]))))).trans (by simp)
    have hΓ1_leR : (Γ1.card : ℝ) ≤ (C1.card : ℝ) * A1.card := by exact_mod_cast hΓ1_le
    have hKn2 : K * n ≤ 2 * K * A1.card := by nlinarith only [hA1_lo, hK1, hKn]
    have hmul : (n - 106 * K) * A1.card ≤ (C1.card : ℝ) * A1.card := by nlinarith only [hΓ1_ge, hΓ1_leR, hy, hKn2, show (0 : ℝ) < A1.card by linarith only [hA1_lo, hK1, hKn]]
    exact le_of_mul_le_mul_right hmul (by linarith only [hA1_lo, hK1, hKn])
  have hsdA' : ((symmDiff A (H.image (x + ·))).card : ℝ) ≤ 4000 * K := by
    have hδA : 140 * (23 * K / n) * A.card ≤ 4000 * K := by rw [show 140 * (23 * K / n) * A.card = 3220 * K * A.card / n by ring, div_le_iff₀ hn_pos]; nlinarith only [hAhi, hK1, hKn]
    linarith only [hsdA, hδA]
  have hsdB' : ((symmDiff B (H.image (y + ·))).card : ℝ) ≤ 4000 * K := by
    have hR : ((symmDiff B (H.image (y + ·))).card : ℝ) + 2 * B1.card = (B.card : ℝ) + H.card := by exact_mod_cast (Finset.card_image_of_injective H (add_right_injective y) ▸ card_symmDiff_eq B (H.image (y + ·)))
    linarith only [hR, hBhi, hH_hi, hy]
  have hsdC' : ((symmDiff C (H.image (x + y + ·))).card : ℝ) ≤ 4000 * K := by
    have hR : ((symmDiff C (H.image (x + y + ·))).card : ℝ) + 2 * C1.card = (C.card : ℝ) + H.card := by exact_mod_cast (Finset.card_image_of_injective H (add_right_injective (x + y)) ▸ card_symmDiff_eq C (H.image (x + y + ·)))
    linarith only [hR, hChi, hH_hi, hC1_lo]
  exact ⟨H, x, y, hH0, hHsub, hsdA', hsdB', hsdC'⟩

end Conjectures.Goldbach.GreenTao2013.Additive

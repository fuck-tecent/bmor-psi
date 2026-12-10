import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Triples

/-!
Triples meeting a fixed set `W` without being inside it: the sum of `∏_{t \ W} p` is small.
-/

namespace PliegoTriples

open Finset Real PliegoProb PliegoAnalytic

variable {c α : ℝ}

lemma prod_three_sdiff (p : ℕ → ℝ) {a b d : ℕ} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (W : Finset ℕ) :
    ∏ x ∈ ({a, b, d} : Finset ℕ) \ W, p x =
      (if a ∈ W then 1 else p a) * (if b ∈ W then 1 else p b) * (if d ∈ W then 1 else p d) := by
  classical
  rw [Finset.sdiff_eq_filter, Finset.prod_filter]
  rw [Finset.prod_insert (by simp [hab, had]), Finset.prod_insert (by simp [hbd]),
    Finset.prod_singleton]
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> by_cases hd : d ∈ W <;> simp [ha, hb, hd] <;> ring

/-- Main bound. `B` bounds `p` on `[n/4, ∞)` and `U0` bounds `p` on `[u, ∞)`. -/
theorem tri_touch_le (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1) {u v n : ℕ}
    (hu : 1 ≤ u) (hv : v < n / 4) (W : Finset ℕ) :
    ∑ t ∈ (tri u v n).filter (fun t => (t ∩ W).Nonempty ∧ ¬ t ⊆ W), ∏ x ∈ t \ W, pw c α x ≤
      W.card * ((n + 1) * (c * ((n / 4 : ℕ) : ℝ) ^ (-α)) ^ 2) +
      2 * (W.card * ((c * ((n / 4 : ℕ) : ℝ) ^ (-α)) * (c * ((v : ℝ) ^ (1 - α) / (1 - α))))) +
      3 * W.card ^ 2 * (c * (u : ℝ) ^ (-α)) := by
  classical
  set p := pw c α with hpd
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := pw_bounds hc0 hc1 hα0
  set B := c * ((n / 4 : ℕ) : ℝ) ^ (-α) with hB
  set U0 := c * (u : ℝ) ^ (-α) with hU0
  have hn4 : 1 ≤ n / 4 := by omega
  have hpB : ∀ x, n / 4 ≤ x → p x ≤ B := fun x hx => pw_le hc0 hα0 hn4 hx
  have hpU : ∀ x, u ≤ x → p x ≤ U0 := fun x hx => pw_le hc0 hα0 hu hx
  have hB0 : 0 ≤ B := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  have hU00 : 0 ≤ U0 := mul_nonneg hc0 (rpow_nonneg (Nat.cast_nonneg _) _)
  let d : ℕ × ℕ → ℕ := fun q => n - q.1 - q.2
  let two : ℕ × ℕ → Prop := fun q =>
    (q.1 ∈ W ∧ q.2 ∈ W) ∨ (q.1 ∈ W ∧ d q ∈ W) ∨ (q.2 ∈ W ∧ d q ∈ W)
  let R : ℕ × ℕ → ℝ := fun q =>
    (if q.1 ∈ W then p q.2 * p (d q) else 0) + (if q.2 ∈ W then p q.1 * p (d q) else 0) +
      (if d q ∈ W then p q.1 * p q.2 else 0) + (if two q then U0 else 0)
  have hR0 : ∀ q, 0 ≤ R q := by
    intro q
    have h1 := mul_nonneg (hp q.2).1 (hp (d q)).1
    have h2 := mul_nonneg (hp q.1).1 (hp (d q)).1
    have h3 := mul_nonneg (hp q.1).1 (hp q.2).1
    simp only [R]
    split_ifs <;> linarith
  -- pointwise bound
  have hpt : ∀ q ∈ par u v n, ((tset n q ∩ W).Nonempty ∧ ¬ tset n q ⊆ W) →
      ∏ x ∈ tset n q \ W, p x ≤ R q := by
    intro q hq ⟨hne, hns⟩
    have hq' := (mem_par).mp hq
    have hab : q.1 ≠ q.2 := by omega
    have had : q.1 ≠ d q := by simp only [d]; omega
    have hbd : q.2 ≠ d q := by simp only [d]; omega
    have e := prod_three_sdiff p hab had hbd W
    unfold tset; rw [e]
    have pa := hpU q.1 hq'.1.1
    have pb := hpU q.2 (by omega)
    have pd := hpU (d q) (by simp only [d]; omega)
    have h1 := mul_nonneg (hp q.2).1 (hp (d q)).1
    have h2 := mul_nonneg (hp q.1).1 (hp (d q)).1
    have h3 := mul_nonneg (hp q.1).1 (hp q.2).1
    have a0 := (hp q.1).1; have b0 := (hp q.2).1; have d0 := (hp (d q)).1
    have hne' : q.1 ∈ W ∨ q.2 ∈ W ∨ d q ∈ W := by
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter] at hx
      unfold tset at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxW := hx.2
      rcases hx.1 with h | h | h
      · rw [h] at hxW; exact Or.inl hxW
      · rw [h] at hxW; exact Or.inr (Or.inl hxW)
      · rw [h] at hxW; exact Or.inr (Or.inr hxW)
    have hns' : ¬ (q.1 ∈ W ∧ q.2 ∈ W ∧ d q ∈ W) := by
      rintro ⟨h1, h2, h3⟩
      apply hns
      intro x hx
      unfold tset at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h] <;> assumption
    simp only [R, two]
    by_cases ha : q.1 ∈ W <;> by_cases hb : q.2 ∈ W <;> by_cases hd : d q ∈ W <;>
      simp only [ha, hb, hd, if_true, if_false, true_and, and_true, true_or, or_true,
        and_false, false_and, or_false, false_or, not_true, not_false_eq_true] at hne' hns' ⊢ <;>
      nlinarith
  -- sum over triples ≤ sum over parameters
  have hstep1 : ∑ t ∈ (tri u v n).filter (fun t => (t ∩ W).Nonempty ∧ ¬ t ⊆ W),
      ∏ x ∈ t \ W, p x ≤ ∑ q ∈ par u v n, R q := by
    unfold tri
    rw [Finset.filter_image]
    refine (Finset.sum_image_le_of_nonneg
      (fun t _ => Finset.prod_nonneg (fun x _ => (hp x).1))).trans ?_
    calc _ ≤ ∑ q ∈ (par u v n).filter (fun q => (tset n q ∩ W).Nonempty ∧ ¬ tset n q ⊆ W), R q :=
          Finset.sum_le_sum (fun q hq => hpt q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ => hR0 q)
  -- the four pieces
  have hsumIcc : ∑ a ∈ Icc u v, p a ≤ c * ((v : ℝ) ^ (1 - α) / (1 - α)) := by
    calc _ = c * ∑ a ∈ Icc u v, ((a : ℕ) : ℝ) ^ (-α) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha; rw [Finset.mem_Icc] at ha
          rw [hpd]; unfold pw; rw [if_neg (by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le α hα0 hα1 u v hu) hc0
  have hS1 : ∑ q ∈ par u v n, (if q.1 ∈ W then p q.2 * p (d q) else 0) ≤
      W.card * ((n + 1) * B ^ 2) := by
    rw [← Finset.sum_filter]
    have hb : ∀ q ∈ (par u v n).filter (fun q => q.1 ∈ W), p q.2 * p (d q) ≤ B ^ 2 := by
      intro q hq
      have hq' := (mem_par).mp (Finset.mem_filter.mp hq).1
      have := hpB q.2 hq'.2.1.1
      have := hpB (d q) (by simp only [d]; omega)
      rw [sq]; exact mul_le_mul (by assumption) (by assumption) (hp _).1 hB0
    have hcard : ((par u v n).filter (fun q => q.1 ∈ W)).card ≤ W.card * (n + 1) := by
      calc _ ≤ (W ×ˢ Icc (n / 4) n).card := by
            apply Finset.card_le_card
            intro q hq
            rw [Finset.mem_filter] at hq
            have hq' := (mem_par).mp hq.1
            rw [Finset.mem_product, Finset.mem_Icc]
            exact ⟨hq.2, hq'.2.1⟩
        _ = W.card * (n + 1 - n / 4) := by rw [Finset.card_product, Nat.card_Icc]
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ ∑ _q ∈ (par u v n).filter (fun q => q.1 ∈ W), B ^ 2 := Finset.sum_le_sum hb
      _ = ((par u v n).filter (fun q => q.1 ∈ W)).card * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((W.card * (n + 1) : ℕ) : ℝ) * B ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg B); exact_mod_cast hcard
      _ = _ := by push_cast; ring
  have hS2 : ∑ q ∈ par u v n, (if q.2 ∈ W then p q.1 * p (d q) else 0) ≤
      W.card * (B * (c * ((v : ℝ) ^ (1 - α) / (1 - α)))) := by
    rw [← Finset.sum_filter]
    calc _ ≤ ∑ q ∈ (par u v n).filter (fun q => q.2 ∈ W), p q.1 * B := by
          apply Finset.sum_le_sum
          intro q hq
          have hq' := (mem_par).mp (Finset.mem_filter.mp hq).1
          exact mul_le_mul_of_nonneg_left (hpB (d q) (by simp only [d]; omega)) (hp _).1
      _ ≤ ∑ q ∈ Icc u v ×ˢ W, p q.1 * B := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            rw [Finset.mem_filter] at hq
            have hq' := (mem_par).mp hq.1
            rw [Finset.mem_product, Finset.mem_Icc]
            exact ⟨hq'.1, hq.2⟩
          · intro q _ _; exact mul_nonneg (hp _).1 hB0
      _ = (∑ a ∈ Icc u v, p a) * (W.card * B) := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ (c * ((v : ℝ) ^ (1 - α) / (1 - α))) * (W.card * B) :=
          mul_le_mul_of_nonneg_right hsumIcc (by positivity)
      _ = _ := by ring
  have hS3 : ∑ q ∈ par u v n, (if d q ∈ W then p q.1 * p q.2 else 0) ≤
      W.card * (B * (c * ((v : ℝ) ^ (1 - α) / (1 - α)))) := by
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1, d q))
        ((par u v n).filter (fun q => d q ∈ W) : Set (ℕ × ℕ)) := by
      intro q hq q' hq' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hq hq'
      have a := (mem_par).mp hq.1; have b := (mem_par).mp hq'.1
      simp only [Prod.mk.injEq, d] at h
      exact Prod.ext h.1 (by omega)
    calc _ ≤ ∑ q ∈ (par u v n).filter (fun q => d q ∈ W), p q.1 * B := by
          apply Finset.sum_le_sum
          intro q hq
          have hq' := (mem_par).mp (Finset.mem_filter.mp hq).1
          exact mul_le_mul_of_nonneg_left (hpB q.2 hq'.2.1.1) (hp _).1
      _ = ∑ z ∈ ((par u v n).filter (fun q => d q ∈ W)).image (fun q => (q.1, d q)), p z.1 * B := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ z ∈ Icc u v ×ˢ W, p z.1 * B := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro z hz
            rw [Finset.mem_image] at hz
            obtain ⟨q, hq, rfl⟩ := hz
            rw [Finset.mem_filter] at hq
            have hq' := (mem_par).mp hq.1
            rw [Finset.mem_product, Finset.mem_Icc]
            exact ⟨hq'.1, hq.2⟩
          · intro q _ _; exact mul_nonneg (hp _).1 hB0
      _ = (∑ a ∈ Icc u v, p a) * (W.card * B) := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ (c * ((v : ℝ) ^ (1 - α) / (1 - α))) * (W.card * B) :=
          mul_le_mul_of_nonneg_right hsumIcc (by positivity)
      _ = _ := by ring
  have hS4 : ∑ q ∈ par u v n, (if two q then U0 else 0) ≤ 3 * W.card ^ 2 * U0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (par u v n).filter two ⊆
        ((W ×ˢ W).image (fun z => (z.1, z.2)) ∪ (W ×ˢ W).image (fun z => (z.1, n - z.1 - z.2))) ∪
          (W ×ˢ W).image (fun z => (n - z.1 - z.2, z.1)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hq' := (mem_par).mp hq.1
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product]
      rcases hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨q, ⟨h1, h2⟩, rfl⟩)
      · refine Or.inl (Or.inr ⟨(q.1, d q), ⟨h1, h2⟩, ?_⟩)
        simp only [d]; exact Prod.ext rfl (by simp only; omega)
      · refine Or.inr ⟨(q.2, d q), ⟨h1, h2⟩, ?_⟩
        simp only [d]; exact Prod.ext (by simp only; omega) rfl
    have hcard : ((par u v n).filter two).card ≤ 3 * W.card ^ 2 := by
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ ((W ×ˢ W).image (fun z => (z.1, z.2))).card +
              ((W ×ˢ W).image (fun z => (z.1, n - z.1 - z.2))).card +
              ((W ×ˢ W).image (fun z => (n - z.1 - z.2, z.1))).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (W ×ˢ W).card + (W ×ˢ W).card + (W ×ˢ W).card :=
            Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
              Finset.card_image_le
        _ = 3 * W.card ^ 2 := by rw [Finset.card_product]; ring
    calc _ ≤ ((3 * W.card ^ 2 : ℕ) : ℝ) * U0 := by
          apply mul_le_mul_of_nonneg_right _ hU00; exact_mod_cast hcard
      _ = _ := by push_cast; ring
  calc _ ≤ ∑ q ∈ par u v n, R q := hstep1
    _ = ∑ q ∈ par u v n, (if q.1 ∈ W then p q.2 * p (d q) else 0) +
        ∑ q ∈ par u v n, (if q.2 ∈ W then p q.1 * p (d q) else 0) +
        ∑ q ∈ par u v n, (if d q ∈ W then p q.1 * p q.2 else 0) +
        ∑ q ∈ par u v n, (if two q then U0 else 0) := by
      simp only [R, Finset.sum_add_distrib]
    _ ≤ W.card * ((n + 1) * B ^ 2) + W.card * (B * (c * ((v : ℝ) ^ (1 - α) / (1 - α)))) +
        W.card * (B * (c * ((v : ℝ) ^ (1 - α) / (1 - α)))) + 3 * W.card ^ 2 * U0 := by
      gcongr
    _ = _ := by ring

end PliegoTriples

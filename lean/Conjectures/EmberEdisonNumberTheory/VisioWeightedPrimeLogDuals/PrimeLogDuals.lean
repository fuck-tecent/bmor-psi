import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright Visio-Vanitas and contributors. Prime-log list section extracted for formal verification.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/WeightedSieveDualsAndRoughChowla.lean
-/

namespace SieveParity.WeightedSieveDualsAndRoughChowla
section PrimeLogDuals

open scoped Classical

 
noncomputable def m1 (t : List ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin t.length => t[i] ≤ (1 / 2 : ℝ)).card

 
noncomputable def m2 (t : List ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin t.length × Fin t.length => p.1 < p.2 ∧ t[p.1] + t[p.2] < (3 / 5 : ℝ)).card

private lemma m1_eq_sum (t : List ℝ) : m1 t = ∑ i : Fin t.length, if t[i] ≤ (1 / 2 : ℝ) then 1 else 0 := by
  rw [m1, Finset.card_filter]

private lemma m2_eq_sum (t : List ℝ) :
    m2 t = ∑ i : Fin t.length, ∑ j : Fin t.length, if i < j ∧ t[i] + t[j] < (3 / 5 : ℝ) then 1 else 0 := by
  rw [m2, Finset.card_filter, Fintype.sum_prod_type]

private lemma list_sum_gt_length_mul {c : ℝ} :
    ∀ {t : List ℝ}, t ≠ [] → (∀ x ∈ t, c < x) → (t.length : ℝ) * c < t.sum
  | [], hne, _ => (hne rfl).elim
  | [x], _, hgt => by have := hgt x (by simp); simp; linarith
  | x :: y :: rest, _, hgt => by
    have hx := hgt x (by simp)
    have ih := list_sum_gt_length_mul (t := y :: rest) (by simp) (fun z hz => hgt z (by simp [hz]))
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at ih ⊢; linarith

 
theorem prime_log_list_length_bounds {t : List ℝ}
    (ht_gt : ∀ x ∈ t, (1 / 5 : ℝ) < x) (ht_sum : t.sum = 1) : 1 ≤ t.length ∧ t.length ≤ 4 := by
  have ht_ne : t ≠ [] := by intro h; simp [h] at ht_sum
  have hlt : (t.length : ℝ) * (1 / 5 : ℝ) < t.sum := list_sum_gt_length_mul ht_ne ht_gt
  rw [ht_sum] at hlt
  have hlen5 : t.length < 5 := Nat.cast_lt.mp (show (t.length : ℝ) < (5 : ℕ) by push_cast; linarith)
  have hpos : 0 < t.length := List.length_pos_iff.mpr ht_ne
  omega

private lemma m1_two (a b : ℝ) :
    m1 [a, b] = (if a ≤ (1 / 2 : ℝ) then 1 else 0) + (if b ≤ (1 / 2 : ℝ) then 1 else 0) := by
  rw [m1_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two, Fin.isValue]; rfl

private lemma m2_two (a b : ℝ) : m2 [a, b] = if a + b < (3 / 5 : ℝ) then 1 else 0 := by
  rw [m2_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two,
    Fin.isValue, lt_self_iff_false, false_and, ↓reduceIte, zero_add, add_zero,
    show (0 : Fin 2) < 1 by decide, show ¬ ((1 : Fin 2) < 0) by decide, true_and]; rfl

private lemma m1_three (a b c : ℝ) :
    m1 [a, b, c] = (if a ≤ (1 / 2 : ℝ) then 1 else 0) + (if b ≤ (1 / 2 : ℝ) then 1 else 0) +
      (if c ≤ (1 / 2 : ℝ) then 1 else 0) := by
  rw [m1_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three, Fin.isValue]; rfl

private lemma m2_three (a b c : ℝ) :
    m2 [a, b, c] = (if a + b < (3 / 5 : ℝ) then 1 else 0) + (if a + c < (3 / 5 : ℝ) then 1 else 0) +
      (if b + c < (3 / 5 : ℝ) then 1 else 0) := by
  rw [m2_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_three,
    Fin.isValue, lt_self_iff_false, false_and, ↓reduceIte, zero_add, add_zero,
    show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide, show (1 : Fin 3) < 2 by decide,
    show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 0) by decide,
    show ¬ ((2 : Fin 3) < 1) by decide, true_and]; rfl

private lemma m1_four (a b c d : ℝ) :
    m1 [a, b, c, d] = (if a ≤ (1 / 2 : ℝ) then 1 else 0) + (if b ≤ (1 / 2 : ℝ) then 1 else 0) +
      (if c ≤ (1 / 2 : ℝ) then 1 else 0) + (if d ≤ (1 / 2 : ℝ) then 1 else 0) := by
  rw [m1_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_four, Fin.isValue]; rfl

private lemma m2_four (a b c d : ℝ) :
    m2 [a, b, c, d] = (if a + b < (3 / 5 : ℝ) then 1 else 0) + (if a + c < (3 / 5 : ℝ) then 1 else 0) +
      (if a + d < (3 / 5 : ℝ) then 1 else 0) + (if b + c < (3 / 5 : ℝ) then 1 else 0) +
      (if b + d < (3 / 5 : ℝ) then 1 else 0) + (if c + d < (3 / 5 : ℝ) then 1 else 0) := by
  rw [m2_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_four,
    Fin.isValue, lt_self_iff_false, false_and, ↓reduceIte, zero_add, add_zero,
    show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide, show (2 : Fin 4) < 3 by decide,
    show ¬ ((1 : Fin 4) < 0) by decide, show ¬ ((2 : Fin 4) < 0) by decide,
    show ¬ ((2 : Fin 4) < 1) by decide, show ¬ ((3 : Fin 4) < 0) by decide,
    show ¬ ((3 : Fin 4) < 1) by decide, show ¬ ((3 : Fin 4) < 2) by decide, true_and]
  change (((if a + b < 3 / 5 then 1 else 0) + (if a + c < 3 / 5 then 1 else 0) +
      (if a + d < 3 / 5 then 1 else 0)) + ((if b + c < 3 / 5 then 1 else 0) +
      (if b + d < 3 / 5 then 1 else 0)) + (if c + d < 3 / 5 then 1 else 0)) = _
  omega

 
theorem prime_log_list_cases {t : List ℝ}
    (ht_gt : ∀ x ∈ t, (1 / 5 : ℝ) < x) (ht_sum : t.sum = 1) :
    (t.length = 1 → m1 t = 0 ∧ m2 t = 0) ∧ (t.length = 2 → 1 ≤ m1 t ∧ m2 t = 0) ∧
    (t.length = 3 → 2 ≤ m1 t ∧ 2 * m2 t + 6 ≤ 4 * m1 t) ∧ (t.length = 4 → m1 t = 4 ∧ m2 t = 6) := by
  have hlen := prime_log_list_length_bounds ht_gt ht_sum
  match t with
  | [] => simp at ht_sum
  | [a] =>
    have ha : a = 1 := by simpa using ht_sum
    refine ⟨fun _ => ⟨?_, ?_⟩, by simp, by simp, by simp⟩
    · rw [m1_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_one, Fin.isValue]
      change (if a ≤ 1 / 2 then 1 else 0) = 0; simp only [show ¬ (a ≤ 1 / 2) by linarith, ↓reduceIte]
    · rw [m2_eq_sum]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_one,
        lt_self_iff_false, false_and, ↓reduceIte]
  | [a, b] =>
    have hab : a + b = 1 := by simpa [add_assoc] using ht_sum
    refine ⟨by simp, fun _ => ⟨by rw [m1_two]; split_ifs <;> linarith,
      by rw [m2_two]; split_ifs <;> linarith⟩, by simp, by simp⟩
  | [a, b, c] =>
    have ha := ht_gt a (by simp); have hb := ht_gt b (by simp); have hc := ht_gt c (by simp)
    have habc : a + b + c = 1 := by simpa [add_assoc] using ht_sum
    refine ⟨by simp, by simp, fun _ => ?_, by simp⟩
    rw [m1_three, m2_three]
    by_cases ha' : a ≤ (1 / 2 : ℝ) <;> by_cases hb' : b ≤ (1 / 2 : ℝ) <;> by_cases hc' : c ≤ (1 / 2 : ℝ)
    · simp only [ha', hb', hc', ↓reduceIte]; split_ifs <;> omega
    · simp only [ha', hb', hc', show a + b < 3 / 5 by linarith, show ¬ (a + c < 3 / 5) by linarith,
        show ¬ (b + c < 3 / 5) by linarith, ↓reduceIte]; omega
    · simp only [ha', hb', hc', show ¬ (a + b < 3 / 5) by linarith, show a + c < 3 / 5 by linarith,
        show ¬ (b + c < 3 / 5) by linarith, ↓reduceIte]; omega
    · linarith
    · simp only [ha', hb', hc', show ¬ (a + b < 3 / 5) by linarith, show ¬ (a + c < 3 / 5) by linarith,
        show b + c < 3 / 5 by linarith, ↓reduceIte]; omega
    · linarith
    · linarith
    · linarith
  | [a, b, c, d] =>
    have ha := ht_gt a (by simp); have hb := ht_gt b (by simp)
    have hc := ht_gt c (by simp); have hd := ht_gt d (by simp)
    have habcd : a + b + c + d = 1 := by simpa [add_assoc] using ht_sum
    refine ⟨by simp, by simp, by simp, fun _ => ⟨?_, ?_⟩⟩
    · rw [m1_four]; simp only [show a ≤ 1 / 2 by linarith, show b ≤ 1 / 2 by linarith,
        show c ≤ 1 / 2 by linarith, show d ≤ 1 / 2 by linarith, ↓reduceIte]
    · rw [m2_four]; simp only [show a + b < 3 / 5 by linarith, show a + c < 3 / 5 by linarith,
        show a + d < 3 / 5 by linarith, show b + c < 3 / 5 by linarith,
        show b + d < 3 / 5 by linarith, show c + d < 3 / 5 by linarith, ↓reduceIte]
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega

 
theorem prime_log_list_pointwise_duals {t : List ℝ}
    (ht_gt : ∀ x ∈ t, (1 / 5 : ℝ) < x) (ht_sum : t.sum = 1) :
    (3 - 2 * (m1 t : ℝ) - (-1 : ℝ) ^ t.length ≤ if t.length = 1 then 4 else 0) ∧
    (5 - 4 * (m1 t : ℝ) + 2 * (m2 t : ℝ) - (-1 : ℝ) ^ t.length ≤ if t.length = 1 then 6 else 0) := by
  obtain ⟨h1, h4⟩ := prime_log_list_length_bounds ht_gt ht_sum
  obtain ⟨hc1, hc2, hc3, hc4⟩ := prime_log_list_cases ht_gt ht_sum
  interval_cases hlen : t.length
  · obtain ⟨hm1, hm2⟩ := hc1 rfl; rw [hm1, hm2]; norm_num
  · obtain ⟨hm1, hm2⟩ := hc2 rfl; have : (1 : ℝ) ≤ m1 t := by exact_mod_cast hm1
    rw [hm2]; norm_num; constructor <;> linarith
  · obtain ⟨hm1, hm2⟩ := hc3 rfl; have : (2 : ℝ) ≤ m1 t := by exact_mod_cast hm1
    have : (2 : ℝ) * m2 t + 6 ≤ 4 * m1 t := by exact_mod_cast hm2
    norm_num; constructor <;> linarith
  · obtain ⟨hm1, hm2⟩ := hc4 rfl; rw [hm1, hm2]; norm_num

 
theorem weighted_sieve_6P1_zero_slack_cases :
    (∀ a b : ℝ, (1 / 5 : ℝ) < a → (1 / 5 : ℝ) < b → a + b = 1 → a < 1 / 2 →
      5 - 4 * (m1 [a, b] : ℝ) + 2 * (m2 [a, b] : ℝ) - (-1 : ℝ) ^ [a, b].length = 0) ∧
    (∀ t : List ℝ, (∀ x ∈ t, (1 / 5 : ℝ) < x) → t.sum = 1 → t.length = 4 →
      5 - 4 * (m1 t : ℝ) + 2 * (m2 t : ℝ) - (-1 : ℝ) ^ t.length = 0) := by
  refine ⟨fun a b _ha _hb hab ha_lt => ?_, fun t ht_gt ht_sum hlen4 => ?_⟩
  · have hm1 : m1 [a, b] = 1 := by
      rw [m1_two]; simp only [le_of_lt ha_lt, show ¬ (b ≤ 1 / 2) by linarith, ↓reduceIte]
    have hm2 : m2 [a, b] = 0 := by rw [m2_two]; simp only [show ¬ (a + b < 3 / 5) by linarith, ↓reduceIte]
    rw [hm1, hm2]; simp; norm_num
  · obtain ⟨hm1, hm2⟩ := (prime_log_list_cases ht_gt ht_sum).2.2.2 hlen4
    rw [hm1, hm2, hlen4]; norm_num

 
theorem weighted_sieve_4P1_inequality {α : Type*} (s : Finset α) (w : α → ℝ) (t : α → List ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (ht_gt : ∀ x ∈ s, ∀ y ∈ t x, (1 / 5 : ℝ) < y) (ht_sum : ∀ x ∈ s, (t x).sum = 1) :
    3 * (∑ x ∈ s, w x) - 2 * (∑ x ∈ s, (m1 (t x) : ℝ) * w x) - (∑ x ∈ s, (-1 : ℝ) ^ (t x).length * w x) ≤
      4 * (∑ x ∈ s, if (t x).length = 1 then w x else 0) := by
  calc _ = ∑ x ∈ s, (3 - 2 * (m1 (t x) : ℝ) - (-1 : ℝ) ^ (t x).length) * w x := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ x ∈ s, (if (t x).length = 1 then (4 : ℝ) else 0) * w x :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
            (prime_log_list_pointwise_duals (ht_gt x hx) (ht_sum x hx)).1 (hw x hx)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

 
theorem weighted_sieve_6P1_sharp_dual {α : Type*} (s : Finset α) (w : α → ℝ) (t : α → List ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (ht_gt : ∀ x ∈ s, ∀ y ∈ t x, (1 / 5 : ℝ) < y) (ht_sum : ∀ x ∈ s, (t x).sum = 1) :
    5 * (∑ x ∈ s, w x) - 4 * (∑ x ∈ s, (m1 (t x) : ℝ) * w x) + 2 * (∑ x ∈ s, (m2 (t x) : ℝ) * w x) -
        (∑ x ∈ s, (-1 : ℝ) ^ (t x).length * w x) ≤
      6 * (∑ x ∈ s, if (t x).length = 1 then w x else 0) := by
  calc _ = ∑ x ∈ s, (5 - 4 * (m1 (t x) : ℝ) + 2 * (m2 (t x) : ℝ) - (-1 : ℝ) ^ (t x).length) * w x := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ x ∈ s, (if (t x).length = 1 then (6 : ℝ) else 0) * w x :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
            (prime_log_list_pointwise_duals (ht_gt x hx) (ht_sum x hx)).2 (hw x hx)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

 
theorem weighted_sieve_4P1_abstract {α : Type*} (s : Finset α) (w : α → ℝ) (Ω m₁ : α → ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hΩ : ∀ x ∈ s, 1 ≤ Ω x ∧ Ω x ≤ 4) (hm1 : ∀ x ∈ s, Ω x - 1 ≤ m₁ x) :
    3 * (∑ x ∈ s, w x) - 2 * (∑ x ∈ s, (m₁ x : ℝ) * w x) - (∑ x ∈ s, (-1 : ℝ) ^ (Ω x) * w x) ≤
      4 * (∑ x ∈ s, if Ω x = 1 then w x else 0) := by
  calc _ = ∑ x ∈ s, (3 - 2 * (m₁ x : ℝ) - (-1 : ℝ) ^ (Ω x)) * w x := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ x ∈ s, (if Ω x = 1 then (4 : ℝ) else 0) * w x := by
          refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (hw x hx)
          obtain ⟨h1, h4⟩ := hΩ x hx; have hm := hm1 x hx
          interval_cases h : Ω x
          · have : (0 : ℝ) ≤ m₁ x := Nat.cast_nonneg _; norm_num; linarith
          · have : (1 : ℝ) ≤ m₁ x := (by exact_mod_cast (by omega : 1 ≤ m₁ x)); norm_num; linarith
          · have : (2 : ℝ) ≤ m₁ x := (by exact_mod_cast (by omega : 2 ≤ m₁ x)); norm_num; linarith
          · have : (3 : ℝ) ≤ m₁ x := (by exact_mod_cast (by omega : 3 ≤ m₁ x)); norm_num; linarith
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

end PrimeLogDuals
end SieveParity.WeightedSieveDualsAndRoughChowla

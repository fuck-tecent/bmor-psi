import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Tuple

/-
Copyright OpenAI and contributors.
SPDX-License-Identifier: Apache-2.0
https://github.com/openai/PrimeGaps186/tree/61340d0b74163003b32756bb16e91d9209a5e330
-/

open scoped BigOperators

namespace PrimeGap186

theorem weighted_prime_detection
    {𝓗 : Finset ℕ} (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hpos : 0 < ∑ n ∈ s,
      (((𝓗.filter (fun h ↦ (n + h).Prime)).card : ℝ) - 1) * w n) :
    ∃ n ∈ s, 2 ≤ (𝓗.filter (fun h ↦ (n + h).Prime)).card := by
  obtain ⟨n, hn, hterm⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
    (by simpa only [Finset.sum_const_zero] using hpos)
  refine ⟨n, hn, Nat.succ_le_of_lt ?_⟩
  exact_mod_cast (sub_pos.mp (pos_of_mul_pos_left hterm (hw n hn)))

theorem exists_prime_pair_of_two_prime_translates_admissibleTuple (n : ℕ)
    (hcount : 2 ≤ (admissibleTuple.filter (fun h ↦ (n + h).Prime)).card) :
    ∃ p q, n ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 186 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (show 1 < _ from Nat.lt_of_succ_le hcount)
  obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := Finset.mem_filter.mp hb
  have bounds : ∀ h ∈ admissibleTuple, h ≤ 186 := by decide
  have ha_bound := bounds a ha
  have hb_bound := bounds b hb
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨n + a, n + b, by omega, by omega, hpa, hpb, by omega⟩
  · exact ⟨n + b, n + a, by omega, by omega, hpb, hpa, by omega⟩

theorem unbounded_consecutive_prime_pairs_of_admissibleTuple_translates
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧
      2 ≤ (admissibleTuple.filter (fun h ↦ (n + h).Prime)).card) :
    ∀ N : ℕ, ∃ p q, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 186 ∧
      ∀ r, p < r → r < q → ¬ r.Prime := by
  intro N
  obtain ⟨n, hNn, hcount⟩ := h N
  obtain ⟨p, q, hnp, hpq, hp, hq, hgap⟩ :=
    exists_prime_pair_of_two_prime_translates_admissibleTuple n hcount
  have hex : ∃ s, p < s ∧ s.Prime := ⟨q, hpq, hq⟩
  have hsq : Nat.find hex ≤ q := Nat.find_min' hex ⟨hpq, hq⟩
  refine ⟨p, Nat.find hex, hNn.trans hnp, (Nat.find_spec hex).1,
    hp, (Nat.find_spec hex).2, (Nat.sub_le_sub_right hsq p).trans hgap, ?_⟩
  intro r hpr hrs hr
  exact Nat.find_min hex hrs ⟨hpr, hr⟩

end PrimeGap186

import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.BackwardExpansions

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.Descent

 

theorem UnitListAtMost.of_list {x : ℚ} {B : ℕ} (l : List ℕ)
    (hlen : l.length ≤ B) (hpos : ∀ n ∈ l, 0 < n)
    (hsum : (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x) :
    UnitListAtMost x B := by
  refine ⟨l.length, hlen, l.get, fun i => hpos _ (l.get_mem i), ?_⟩
  calc
    (∑ i : Fin l.length, (1 : ℚ) / (l.get i : ℚ)) =
        (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun n : ℕ => (1 : ℚ) / (n : ℚ)) ∘ l.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
    _ = x := hsum

 
theorem UnitListAtMost.of_list_real {x : ℚ} {L : ℝ} (l : List ℕ)
    (hlen : (l.length : ℝ) ≤ L) (hpos : ∀ n ∈ l, 0 < n)
    (hsum : (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x) :
    UnitListAtMost x ⌈L⌉₊ := by
  apply UnitListAtMost.of_list l _ hpos hsum
  exact_mod_cast hlen.trans (Nat.le_ceil L)

 

theorem UnitListAtMost.to_list {x : ℚ} {B : ℕ} (H : UnitListAtMost x B) :
    ∃ l : List ℕ, l.length ≤ B ∧ (∀ n ∈ l, 0 < n) ∧
      (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H
  refine ⟨List.ofFn n, by simpa using hk, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact hn i
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hsum

 
theorem UnitListAtMost.to_list_two {x : ℚ} {B : ℕ} (H : UnitListAtMost x B)
    (hx : x < 1) :
    ∃ l : List ℕ, l.length ≤ B ∧ (∀ n ∈ l, 2 ≤ n) ∧
      (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H.denominators_two hx
  refine ⟨List.ofFn n, by simpa using hk, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact hn i
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hsum

end Problem337.Descent

end

end OAI

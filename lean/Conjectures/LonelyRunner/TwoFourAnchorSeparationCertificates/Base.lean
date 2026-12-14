import Mathlib
open Finset
namespace TF
def arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun v s =>
  Finset.univ.filter (fun x : ZMod 401 => (v * x - s).val < 41)
def lo : (ZMod 401 → ℕ) → ℕ := fun f =>
  (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
def score : (Fin 11 → ZMod 401) → Finset (Fin 11) →
    (Fin 11 → ZMod 401) → ℕ := fun v A s =>
  let U := A.biUnion (fun i : Fin 11 => arc (v i) (s i))
  (41 * A.card - U.card) + (Finset.univ : Finset (Fin 11)).sum (fun r : Fin 11 =>
    if r ∈ A then 0 else lo (fun h : ZMod 401 => (U ∩ arc (v r) h).card))
def Q : Finset (Fin 11) := {0, 6, 8, 10}
def v₁ : Fin 11 → ZMod 401 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 71]
def v₂ : Fin 11 → ZMod 401 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 135, 150]

def J : Finset (Fin 11) := {6,8,10}

lemma arc_card {a : ZMod 401} (ha : a ≠ 0) (s : ZMod 401) : (arc a s).card ≤ 41 := by
  let _ : Fact (Nat.Prime 401) := ⟨by decide +kernel⟩
  have h : (arc a s).card ≤ (range 41).card := by
    apply card_le_card_of_injOn (fun x : ZMod 401 => (a * x - s).val)
    · exact fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    · exact fun x _ y _ he => mul_left_cancel₀ ha (sub_left_inj.mp (ZMod.val_injective 401 he))
  simpa only [card_range] using h
end TF

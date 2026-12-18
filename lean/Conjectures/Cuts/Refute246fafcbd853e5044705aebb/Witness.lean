import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.Graph
import Mathlib.Data.Set.Card

namespace Zhan62

open SimpleGraph

private theorem adjStep : ∀ i : Fin 36,
    G.Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by decide

def lineWalk : (n : ℕ) → (h : n ≤ 36) →
    G.Walk ⟨36 - n, by omega⟩ (36 : Fin 62)
  | 0, _ => Walk.nil
  | n + 1, h =>
    have edge : G.Adj ⟨36 - (n + 1), by omega⟩ ⟨36 - n, by omega⟩ := by
      have e := adjStep ⟨36 - (n + 1), by omega⟩
      have q : 36 - (n + 1) + 1 = 36 - n := by omega
      have he : (⟨36 - (n + 1) + 1, by omega⟩ : Fin 62) =
          ⟨36 - n, by omega⟩ := Fin.ext q
      exact he ▸ e
    Walk.cons edge (lineWalk n (by omega))

def line : G.Walk (0 : Fin 62) 36 := lineWalk 36 (by omega)

theorem line_length : line.length = 36 := rfl

theorem line_path : line.IsPath := by
  rw [Walk.isPath_def]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem no_bound : {v : Fin 62 | v ∈ line.support ∧ v ≠ (0 : Fin 62) ∧
    v ≠ (36 : Fin 62) ∧ ∀ w, G.Adj v w → w ∈ line.support} = ∅ := by
  have hc : ∀ v : Fin 62, ¬ (v ∈ line.support ∧ v ≠ (0 : Fin 62) ∧
      v ≠ (36 : Fin 62) ∧ ∀ w, G.Adj v w → w ∈ line.support) := by decide
  exact Set.eq_empty_iff_forall_notMem.mpr hc

end Zhan62

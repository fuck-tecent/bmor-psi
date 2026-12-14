import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.BuchstabSwitchingK2.FiniteSlabs.CoarseDpTypes

/-
Shared DP type layer of the coarse slab, Buchstab Switching version 3.
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup :
    (∀ {α : Type} {l : List (ℕ × α)} {idx : ℕ} {v : α},
  ((l.find? (fun p => p.1 == idx)).map Prod.snd) = some v → (idx, v) ∈ l) := by
  intro α l idx v h
  cases hs : l.find? (fun p => p.1 == idx) with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨k, w⟩ := p
    have hmatch : (k == idx) = true :=
      List.find?_some (p := fun x : ℕ × α => x.1 == idx) (a := (k, w)) hs
    have hk : k = idx := beq_iff_eq.mp hmatch
    have hw : w = v := by simpa [hs] using h
    have hmem : (k, w) ∈ l :=
      List.mem_of_find?_eq_some (p := fun x : ℕ × α => x.1 == idx) hs
    simpa only [hk, hw] using hmem

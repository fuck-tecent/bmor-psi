import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.LargestProjection : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ P, Five P → ∃ s, Maximal P s)) := by
  dsimp only
  intro P _
  let grid := Fin 10 × Fin 10
  let A := fun s : ℕ => ∃ (e : Fin 3 ↪ Fin 5) (U : Finset grid),
    U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  classical
  let S := (Finset.range 10).filter fun s => 1 ≤ s ∧ A s
  have h : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), le_rfl,
      Fin.castLEEmb (by decide), {((0 : Fin 10), (0 : Fin 10))}, ?_, ?_⟩
    · simp
    · intro i
      simp
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image S id ⟨1, h⟩
  obtain ⟨hs₁, hs₂, ha⟩ := Finset.mem_filter.mp hs
  exact ⟨s, hs₂, Finset.mem_range.mp hs₁, ha,
    fun e U t ht hu he => hm t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, ht, e, U, he⟩)⟩

import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftResidue
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CyclicForms

/-! Each list of cyclic residues is a signed reduction of the lifted list. -/
noncomputable section
namespace ShortAP.Lift
open Finset Directional
open scoped BigOperators

variable {q : ℕ}

private def slots1P : Fin 8 → Bool ⊕ Fin 2 ⊕ Bool × Fin 2 :=
  ![.inl false, .inl true, .inr (.inl 0),
    .inr (.inl 1), .inr (.inr (false,0)), .inr (.inr (false,1)),
    .inr (.inr (true,0)), .inr (.inr (true,1))]

theorem loss1P {A : Vec 2 → Fin 2 → ℤ} {B : Vec 2 → Fin 2 → ℤ} {r s : ℤ}
    (hl : LiftP q A B r s) (l : Vec 2) (h : ℤ) :
    loss (formsS1 A B r s l) h ≤ loss forms1P (row1 q l h) := by
  obtain ⟨hsg, hrel, hA, hB⟩ := hl
  have he : row1 q l h = ![↑(l 0), ↑(l 1), ↑h] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  apply loss_le (by simp) slots1P (↑r)
  intro i
  subst s
  rcases hsg with rfl | rfl <;> fin_cases i <;>
    simp [forms1P, slots1P, formsS1, hA, hB] <;> ring

private def slots2P : Fin 12 → Bool × Bool ⊕ Bool × Fin 2 ⊕ Bool × Fin 2 :=
  ![.inl (false,false), .inl (true,false), .inl (false,true),
    .inl (true,true), .inr (.inl (false,0)), .inr (.inl (false,1)),
    .inr (.inl (true,0)), .inr (.inl (true,1)), .inr (.inr (false,0)),
    .inr (.inr (false,1)), .inr (.inr (true,0)), .inr (.inr (true,1))]

theorem loss2P {A : Vec 2 → Fin 2 → ℤ} {B : Vec 2 → Fin 2 → ℤ} {r s : ℤ}
    (hl : LiftP q A B r s) (l : Vec 2) (h k : ℤ) :
    loss (formsS2 A B r s l h) k ≤ loss forms2P (row2 q l h k) := by
  obtain ⟨hsg, hrel, hA, hB⟩ := hl
  have he : row2 q l h k = ![↑(l 0), ↑(l 1), ↑h, ↑k] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  apply loss_le (by simp) slots2P (↑r)
  intro i
  subst s
  rcases hsg with rfl | rfl <;> fin_cases i <;>
    simp [forms2P, slots2P, formsS2, hA, hB] <;> ring

private def slots1T : Fin 12 → Bool ⊕ Fin 2 ⊕ Bool × Fin 4 :=
  ![.inl false, .inl true, .inr (.inl 0),
    .inr (.inl 1), .inr (.inr (false,0)), .inr (.inr (false,1)),
    .inr (.inr (false,2)), .inr (.inr (false,3)), .inr (.inr (true,0)),
    .inr (.inr (true,1)), .inr (.inr (true,2)), .inr (.inr (true,3))]

theorem loss1T {A : Vec 4 → Fin 2 → ℤ} {B : Vec 4 → Fin 4 → ℤ} {r s : ℤ}
    (hl : LiftT q A B r s) (l : Vec 4) (h : ℤ) :
    loss (formsS1 A B r s l) h ≤ loss forms1T (row1 q l h) := by
  obtain ⟨hsg, hrel, hA, hC, hB⟩ := hl
  have he : row1 q l h = ![↑(l 0), ↑(l 1), ↑(l 2), ↑(l 3), ↑h] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  apply loss_le (by simp) slots1T (↑s)
  intro i
  subst r
  rcases hsg with rfl | rfl <;> fin_cases i <;>
    simp [forms1T, slots1T, formsS1, hA, hC, hB] <;> ring

private def slots2T : Fin 16 → Bool × Bool ⊕ Bool × Fin 2 ⊕ Bool × Fin 4 :=
  ![.inl (false,false), .inl (true,false), .inl (false,true),
    .inl (true,true), .inr (.inl (false,0)), .inr (.inl (false,1)),
    .inr (.inl (true,0)), .inr (.inl (true,1)), .inr (.inr (false,0)),
    .inr (.inr (false,1)), .inr (.inr (false,2)), .inr (.inr (false,3)),
    .inr (.inr (true,0)), .inr (.inr (true,1)), .inr (.inr (true,2)),
    .inr (.inr (true,3))]

theorem loss2T {A : Vec 4 → Fin 2 → ℤ} {B : Vec 4 → Fin 4 → ℤ} {r s : ℤ}
    (hl : LiftT q A B r s) (l : Vec 4) (h k : ℤ) :
    loss (formsS2 A B r s l h) k ≤ loss forms2T (row2 q l h k) := by
  obtain ⟨hsg, hrel, hA, hC, hB⟩ := hl
  have he : row2 q l h k = ![↑(l 0), ↑(l 1), ↑(l 2), ↑(l 3), ↑h, ↑k] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  apply loss_le (by simp) slots2T (↑s)
  intro i
  subst r
  rcases hsg with rfl | rfl <;> fin_cases i <;>
    simp [forms2T, slots2T, formsS2, hA, hC, hB] <;> ring

end ShortAP.Lift

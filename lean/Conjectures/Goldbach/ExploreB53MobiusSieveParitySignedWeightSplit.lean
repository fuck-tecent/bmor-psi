import Mathlib

theorem Conjectures.Goldbach.ExploreB53MobiusSieveParitySignedWeightSplit : (letI := Classical.propDecidable;
∀ {α : Type} (A : Finset α) (w : α → ℝ) (P : α → Prop) (delta : ℝ),
  (∀ x ∈ A, 0 ≤ w x) → 0 < delta → delta ≤ 1 →
  let Wpos : ℝ := (A.filter P).sum w
  let Wneg : ℝ := (A.filter (fun x => ¬ P x)).sum w
  let W : ℝ := Wpos + Wneg
  let D : ℝ := Wpos - Wneg
  (W = A.sum w) ∧
  (Wpos = (W + D) / 2 ∧ Wneg = (W - D) / 2) ∧
  (0 < Wpos ↔ -W < D) ∧
  (delta * W ≤ Wpos ↔ (2 * delta - 1) * W ≤ D)) := by
  intro α A w P delta hw hd hδ Wpos Wneg W D
  classical
  constructor
  · dsimp only [W, Wpos, Wneg]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : P x <;> simp [h]
  · dsimp only [W, D]
    constructor
    · constructor <;> ring
    · constructor <;> constructor <;> intro h <;> linarith only [h]

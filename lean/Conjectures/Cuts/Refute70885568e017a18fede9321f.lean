import Mathlib
import Conjectures.Cuts.Refute70885568e017a18fede9321f.Closure

-- The construction follows Jeck Lim, Everywhere unbalanced point sets
-- in the plane, Hexagon 2612.02568v1, https://hexagonmath.org/pdf/2612.02568v1
-- Here each block has the same width. The induction starts with two wings
-- meeting at a single vertex, and the last lower block has a fixed left time.
-- Kup.every_width constructs a finite set for each width k at least three.

theorem Conjectures.Cuts.Refute70885568e017a18fede9321f : ¬ (by
  classical
  exact
    ∃ C : ℕ, ∀ X : Finset (ℝ × ℝ), 2 ≤ X.card → ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧
    let D := fun x : ℝ × ℝ => (q.1-p.1)*(x.2-p.2)-(q.2-p.2)*(x.1-p.1)
    |((X.filter (fun x => 0<D x)).card : ℤ) - ((X.filter (fun x => D x<0)).card : ℤ)| ≤ (C : ℤ)) := by
  rintro ⟨C,h⟩
  obtain ⟨X,hcard,hgap⟩ := Kup.every_width (C+3) (by omega)
  obtain ⟨p,hp,q,hq,hne,hsmall⟩ := h X hcard
  have hbig := hgap p hp q hq hne
  exact (show (C : ℤ) < ((C+3 : ℕ) : ℤ) by omega).not_ge (le_trans hbig hsmall)

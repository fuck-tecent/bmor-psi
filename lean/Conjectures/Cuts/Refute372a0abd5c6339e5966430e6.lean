import Mathlib
import Conjectures.Cuts.Refute70885568e017a18fede9321f

-- Apply the arbitrary-width construction in the companion proof at width 101.
-- Its geometric source is Jeck Lim, Hexagon 2612.02568v1.

theorem Conjectures.Cuts.Refute372a0abd5c6339e5966430e6 : ¬ (by
  classical
  exact
    let C : ℕ := 100
    ∀ X : Finset (ℝ × ℝ), 2 ≤ X.card → ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧
    let D := fun x : ℝ × ℝ => (q.1-p.1)*(x.2-p.2)-(q.2-p.2)*(x.1-p.1)
    |((X.filter (fun x => 0<D x)).card : ℤ) - ((X.filter (fun x => D x<0)).card : ℤ)| ≤ (C : ℤ)) := by
  intro h
  obtain ⟨X,hcard,hgap⟩ := Kup.every_width 101 (by norm_num)
  obtain ⟨p,hp,q,hq,hne,hsmall⟩ := h X hcard
  have hbig := hgap p hp q hq hne
  exact (show (100 : ℤ) < ((101 : ℕ) : ℤ) by norm_num).not_ge (le_trans hbig hsmall)

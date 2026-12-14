import Mathlib

theorem Conjectures.Cuts.Refute314019228eb3d5ac8f38ecf3 : ¬ (letI := Classical.propDecidable;
(∀ (k : ℕ) (N_p : Fin k → ℝ) (hit : Fin k → Bool),
  (∀ i : Fin k, 0 < N_p i) →
  (Finset.univ : Finset (Fin k)).prod
      (fun i => (if hit i then (1 : ℝ) else 0) - 1 / N_p i) =
    ((Finset.univ : Finset (Fin k)).powerset).sum (fun I =>
      ((-1 : ℝ) ^ I.card) * (1 / (I.prod N_p)) *
        (((Finset.univ : Finset (Fin k)) \ I).prod
          (fun i => if hit i then (1 : ℝ) else 0)))) ∧
(let sgn_c : ℂ → ℂ := fun w => if w = 0 then 0 else w / (‖w‖ : ℂ)
 ∀ u v : ℂ, star (sgn_c (u * v)) * u = (‖u‖ : ℂ) * star (sgn_c v)) ∧
(∀ (p : ℕ) [NeZero p],
  p.Prime →
  (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
    (fun xyz =>
      xyz.1 ≠ 0 ∧ xyz.2.1 ≠ 0 ∧ xyz.2.2 ≠ 0 ∧ xyz.1 + xyz.2.1 - xyz.2.2 ≠ 0)).card =
    (p - 1) * (p ^ 2 - 3 * p + 3)))) := by
  intro h
  -- At p = 2 only (1,1,1) survives. In the natural numbers 4 - 6 = 0.
  have hp := h.2.2 2 Nat.prime_two
  have bad : ((Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2)).filter
      (fun xyz => xyz.1 ≠ 0 ∧ xyz.2.1 ≠ 0 ∧ xyz.2.2 ≠ 0 ∧
        xyz.1 + xyz.2.1 - xyz.2.2 ≠ 0)).card ≠ (2 - 1) * (2 ^ 2 - 3 * 2 + 3) := by
    decide +kernel
  apply bad
  rw [← hp]
  congr 2
  all_goals exact Subsingleton.elim _ _

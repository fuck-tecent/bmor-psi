import Mathlib

theorem Conjectures.Goldbach.AnfCesaroOrder1AbelBridge : (by
  classical
  exact
    ∀ (f : ℕ → ℝ) (X : ℕ), 1 ≤ X →
      (Finset.Icc 1 X).sum (fun n => f n * ((X : ℝ) - (n : ℝ))) =
      (Finset.Icc 1 (X - 1)).sum (fun m => (Finset.Icc 1 m).sum f)) := by
  classical
  intro f X hX
  refine Nat.le_induction (m := 1) ?base ?step X hX
  · simp
  · intro m hm ih
    have hL : (Finset.Icc 1 (m + 1)).sum (fun n => f n * (((m + 1 : ℕ) : ℝ) - (n : ℝ))) =
        (Finset.Icc 1 m).sum (fun n => f n * ((m : ℝ) - (n : ℝ))) +
          (Finset.Icc 1 m).sum f := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hterm : ∀ n ∈ Finset.Icc 1 m,
          f n * (((m + 1 : ℕ) : ℝ) - (n : ℝ)) = f n * ((m : ℝ) - (n : ℝ)) + f n := by
        intro n hn
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp
    have hR : (Finset.Icc 1 ((m + 1) - 1)).sum (fun m' => (Finset.Icc 1 m').sum f) =
        (Finset.Icc 1 (m - 1)).sum (fun m' => (Finset.Icc 1 m').sum f) +
          (Finset.Icc 1 m).sum f := by
      have hsplit := Finset.sum_Icc_succ_top (a := 1) (b := m - 1)
        (by omega : 1 ≤ (m - 1) + 1) (fun m' => (Finset.Icc 1 m').sum f)
      rwa [show (m - 1) + 1 = m by omega] at hsplit
    rw [hL, hR, ih]

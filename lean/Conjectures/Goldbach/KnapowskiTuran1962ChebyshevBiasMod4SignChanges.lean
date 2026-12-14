import Conjectures.Goldbach.KnapowskiTuran1962ChebyshevBiasMod4SignChanges.Oscillation

/-!
The analytic proof adapted in the helper modules is by Pedro Bessa.
Left to Solve (https://lefttosolve.com).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License, Version 2.0. See LICENSE in the repository root.
The final counting argument specializes that proof to this frozen statement.
-/

private theorem primeCount_eq (n r : ℕ) (hr : r < 4) :
    letI := Classical.propDecidable;
    n.primeCountingMod 4 (r : ZMod 4) =
      ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ HMod.hMod p 4 = r)).card := by
  classical
  rw [Nat.primeCountingMod, ZMod.val_natCast_of_lt hr]
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_range, Nat.lt_succ_iff, and_assoc]

theorem Conjectures.Goldbach.KnapowskiTuran1962ChebyshevBiasMod4SignChanges : (letI := Classical.propDecidable;
∀ X : ℕ, 3 ≤ X →
  (∃ x1 : ℕ, X ≤ x1 ∧
    ((Finset.range (x1 + 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card <
    ((Finset.range (x1 + 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card) ∧
  (∃ x2 : ℕ, X ≤ x2 ∧
    ((Finset.range (x2 + 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card <
    ((Finset.range (x2 + 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card)) := by
  intro X _
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp GoldbachChebyshevModFour.prime_race_correction
  constructor
  · obtain ⟨n, hn, h⟩ := GoldbachChebyshevModFour.J_sum_neg_frequently (max K X)
    have hc := (hK n ((le_max_left K X).trans hn)).1
    refine ⟨n, (le_max_right K X).trans hn, ?_⟩
    rw [← primeCount_eq n 1 (by decide), ← primeCount_eq n 3 (by decide)]
    exact_mod_cast (by linarith : (n.primeCountingMod 4 1 : ℝ) < n.primeCountingMod 4 3)
  · obtain ⟨n, hn, h⟩ := GoldbachChebyshevModFour.J_sum_pos_frequently (max K X)
    have hc := (hK n ((le_max_left K X).trans hn)).2
    refine ⟨n, (le_max_right K X).trans hn, ?_⟩
    rw [← primeCount_eq n 3 (by decide), ← primeCount_eq n 1 (by decide)]
    exact_mod_cast (by linarith : (n.primeCountingMod 4 3 : ℝ) < n.primeCountingMod 4 1)

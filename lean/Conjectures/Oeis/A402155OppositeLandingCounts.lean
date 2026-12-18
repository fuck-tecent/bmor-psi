import Conjectures.Oeis.A402155OppositeLandingCounts.Bridge
import Conjectures.Oeis.A402155OppositeLandingCounts.Fuel
import Conjectures.Oeis.A402155OppositeLandingCounts.Symmetry

-- The finite-fuel bound and the bridge to the history-based simulator are
-- proved here in the accompanying Fuel and Bridge modules.
-- The opposite-count argument uses Left to Solve (Apache-2.0), adapted
-- from oeis-a402155.R1.H1 and the statement by Sudharsan Rajendiran.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- https://github.com/lefttosolve2/open-math-agents/tree/c8296e37de96613ef18ef7a37279a0e3b7337511
-- Conjecture of Alper Ferudun, https://oeis.org/A402155


theorem Conjectures.Oeis.A402155OppositeLandingCounts : (by
  classical
  exact
    let move (p : (ℤ × ℕ)) (departures : ℕ) : (ℤ × ℕ) :=
      match departures % 4 with
      | 0 => (p.1, p.2 - 1)
      | 1 => (p.1 + 1, p.2)
      | 2 => (p.1, p.2 + 1)
      | _ => (p.1 - 1, p.2)
    let simulate : ℕ → ℕ → (ℤ × ℕ) → List (ℤ × ℕ) → Option (List ℤ) :=
      Nat.rec (motive := fun _ => ℕ → (ℤ × ℕ) → List (ℤ × ℕ) → Option (List ℤ))
        (fun n _ _ => if n = 0 then some [] else none)
        (fun _ prev count p history =>
          match count with
          | 0 => some []
          | n+1 =>
            let q := move p (history.count p)
            if q.2 = 0 then (prev n (0,1) (p :: history)).map fun xs => q.1 :: xs
            else prev (n+1) q (p :: history))
    let landings (N : ℕ) : Option (List ℤ) := simulate (2 * N ^ 2) N (0, 1) []
    ∀ (N : ℕ) (m : ℤ), ∃ xs : List ℤ, landings N = some xs ∧
          |(xs.count m : ℤ) - (xs.count (-m) : ℤ)| ≤ 1) := by
  intro move simulate landings N m
  obtain ⟨xs,h⟩ := Landing.terminates N
  refine ⟨xs, h, ?_⟩
  rw [Landing.bridge _ _ _ h m, Landing.bridge _ _ _ h (-m)]
  exact A402155Symmetry.landingDiscrepancy N m

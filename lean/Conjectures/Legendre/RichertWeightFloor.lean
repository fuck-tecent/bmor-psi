import Conjectures.Legendre.RichertWeightFloor.GridMain
import Conjectures.Legendre.RichertWeightFloor.GridResults
import Conjectures.Legendre.RichertWeightFloor.GridCompute

/- Split the weight into a sifted count and a sum over marked primes.
Use the short interval method of Iwaniec and Laborde and the estimate
of Liu and Wu, Corollary 3, formula (3.4), for the bilinear remainders.
Run Buchstab's identity with opposite signs for the two estimates.
GridResults proves the bounds represented by the cells and GridCompute
checks the resulting rational inequality by reduction in the kernel. -/

open LegendreFloor.Grid

theorem Conjectures.Legendre.RichertWeightFloor : (by
  classical
  exact
    let W (n : ℕ) : ℝ :=
      let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
      ∑ m ∈ (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => n ≤ m.minFac ^ 4),
        (1 - ∑ q ∈ (Nat.primeFactors m).filter (fun (q : ℕ) => (q : ℝ) < y),
          (Nat.factorization m q : ℝ) * (1 - Real.log q / Real.log y))
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N, (4 / 3 : ℝ) * n / Real.log n ≤ W n) := by
  exact grid_main (U := (run 208).1) (V := (run 208).2) (@grid_proof) grid_numeric

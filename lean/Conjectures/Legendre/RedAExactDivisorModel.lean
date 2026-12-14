import Conjectures.Legendre.RedAExactDivisorModel.CertFinal
import Conjectures.Legendre.RedAExactDivisorModel.CertProjection

/- Correct the composite rows in two stages, first on low labels and
then on the reserved part of each exact signature. The finite comparisons
in CertProjection control the signed mass and leave room for perturbing
the label counts. CertFinal transfers them to the square interval. -/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem Conjectures.Legendre.RedAExactDivisorModel : (by
  classical
  exact
    let U (n : ℕ) := (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m =>
      n ≤ m.minFac ^ 4 ∧ m.primeFactorsList.length ≤ 3)
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      ∃ w : ℕ → ℝ,
        (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
        (∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), m.Prime → w m = 0) ∧
        (∀ d : ℕ, 0 < d → d ^ 5 ≤ (n + 1) ^ 2 →
          (∑ m ∈ (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => d ∣ m), w m) =
            (((Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => d ∣ m)).card : ℝ)) ∧
        c * n / Real.log n ≤ ∑ m ∈ U n, w m) := by
  exact @LegendreFloor.RedA.Cert.model_of_projectionLP
    (@LegendreFloor.RedA.Cert.projectionLP_of_cover LegendreFloor.RedA.Cert.highCovered)

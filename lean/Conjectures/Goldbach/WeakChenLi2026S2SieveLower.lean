import Mathlib
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeSum
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeTwo
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ChenTarget
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Quad
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Six
import Main

/-!
Use a lower sieve at exponent 0.58 and an upper sieve at 0.5676.
Failure of the multiset allocation test is charged only at the
first rejected even set. The four disjoint costs are at most
0.0018, 0.0053, 0.0043 and 0.0028. The discrepancy estimate uses
the fixed project input LFunction_eq_zero_re. The final transfer
to the sieve of distinct differences uses WeakChenLi2026S1SieveLower.

The support files adapt techniques from RoughSemiprimeJointTenth,
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower
in Goldbach-Proofs at 535756d182695a46dcc52db63def774131db933d
(Apache-2.0). Individual sources are cited where used.
-/

theorem Conjectures.Goldbach.WeakChenLi2026S2SieveLower : (by
  classical
  exact
    let base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
      1-1/((l.1 : ℝ)-1)^2 else 1
    let theta : ℕ → ℝ := fun N =>
      base * ((N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) * (N : ℝ) / (Real.log (N : ℝ))^2
    let sifted : ℕ → ℝ → Finset ℕ := fun N z =>
      (((Finset.range (N+1)).filter Nat.Prime).image (fun p => N - p)).filter
        (fun a => ∀ q ∈ (Finset.range ⌈z⌉₊).filter
          (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), ¬ q ∣ a)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ((6533916/1000000 : ℝ) - ε) * theta N ≤
        ((sifted N ((N : ℝ) ^ (50/309 : ℝ))).card : ℝ)) := by
  have hc := Wang2.chenLayer.certificates (fun _ => Wang2.chenLayer.both_ready)
    (Wang2.chen_loss Wang2.Tail.two Wang2.Tail.four Wang2.Tail.six)
  exact Wang2.Count.chen_finish (Wang2.Count.central_lower LFunction_eq_zero_re
    Wang2.chenLayer hc Wang2.chen_margin)


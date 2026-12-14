import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.MassBounds
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Absorb
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridUpper
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.ScoreBound
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.SumsBound

/-!
# A counterexample to a uniform mean gcd lower bound

Fix a squarefree product W of large primes and average over N = 1 + Wt.
The prime number theorem in the reduced classes gives a lower bound for
the total number of representations. By Cauchy, the proposed inequality
would give a uniform lower bound for the total score on this progression.

In the upper bound write the two predecessors as du and dv. Except for
representations involving small primes, d, u and v are all coprime to W.
Sieve (t,u,v) for small d and (t,d) for large d. The resulting upper
bound contains the factor sqrt (φ(W) / W), which can be arbitrarily small.
-/

open PreGcd Filter

theorem Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7 : ¬ (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let A := S.image (fun x => x-1)
    let T := A ×ˢ A
    let R := T.filter fun v => v.1 ≠ v.2
    M^2*L ≤ 100*∑ v ∈ R, (Nat.gcd v.1 v.2:ℝ)) := by
  obtain ⟨A,ha,hs⟩ := score_bound
  obtain ⟨C,hc,hg⟩ := grid_upper
  obtain ⟨D,hd,hm⟩ := mass_bounds
  apply obstruction ha (show 0 < 3*C*D by positivity)
  intro W hw
  filter_upwards [hs W hw, hg W hw, hm W hw, eventually_ge_atTop 2] with X hx hy hz hx2
  refine hx.trans ?_
  rw [add_assoc]
  exact add_le_add_right (sums_bound hx2 hw hc hd hy hz) _

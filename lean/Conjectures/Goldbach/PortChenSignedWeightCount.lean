import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
-- Independent proof of eighteen_D12_ge, after Nero-17/goldbach-below-two
-- (42aa1e5976dce65dc63631490c0f67958089c104, Main/SignedThreshold.lean).
-- Split at the complement predicate and bound the sums on each part.

theorem Conjectures.Goldbach.PortChenSignedWeightCount : (by
  classical
  exact
    let twoFactor : ℕ → Prop := fun m =>
        m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q
      ∀ (N : ℕ) (w : ℕ → ℝ), (∀ m, twoFactor m → w m ≤ 18) →
        let p := (Finset.range N).filter Nat.Prime
        let good := p.filter (fun q => twoFactor (N-q))
        let bad := p.filter (fun q => ¬ twoFactor (N-q))
        (∑ q ∈ p, w (N-q)) - (∑ q ∈ bad, max (w (N-q)) 0) ≤ 18*(good.card : ℝ)) := by
  classical
  intro twoFactor N w hw p good bad
  have hs : (∑ q ∈ good, w (N-q)) + (∑ q ∈ bad, w (N-q)) =
      ∑ q ∈ p, w (N-q) :=
    Finset.sum_filter_add_sum_filter_not p (fun q => twoFactor (N-q)) (fun q => w (N-q))
  have hg : (∑ q ∈ good, w (N-q)) ≤ 18 * (good.card : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ good, (18 : ℝ) := Finset.sum_le_sum fun q hq =>
        hw _ (Finset.mem_filter.mp hq).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hs, sub_le_iff_le_add]
  exact add_le_add hg (Finset.sum_le_sum fun q _ => le_max_left _ _)

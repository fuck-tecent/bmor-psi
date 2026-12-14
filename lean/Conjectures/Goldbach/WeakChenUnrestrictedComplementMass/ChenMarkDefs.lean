import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCommon
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/- Adapted from Goldbach-Proofs, Apache-2.0,
PortWangSieveS7ThirdBandSingleMarkUpper/Mark.lean, in turn based on
PortWangSieveS4S5S6SingleMarkUpperPremises/Selection.lean.
The small-prime cutoff now varies independently of the marking interval. -/
noncomputable section
namespace ChenMass
open Finset WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt)

def marks (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b

def markWeight (N : ℕ) (a b : ℝ) : ArithmeticFunction ℝ :=
  ∑ q ∈ marks N a b, WangSieve.mark q

def totalLevel (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (565/1000:ℝ)⌋₊

variable {N q : ℕ} {a b : ℝ}

theorem mem_marks : q ∈ marks N a b ↔ q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b := by
  simp only [marks,mem_filter,mem_range,Nat.lt_succ_iff]

theorem markWeight_apply (N : ℕ) (a b : ℝ) (r : ℕ) :
    markWeight N a b r = if r ∈ marks N a b then 1 else 0 := by
  rw [markWeight,arith_sum_apply]
  by_cases h : r ∈ marks N a b
  · have h₀ := (mem_marks.mp h).2.1.ne_zero
    simp [WangSieve.mark_apply,h₀,h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun q hq => by
      rw [WangSieve.mark_apply,ite_eq_right]
      exact fun he => h (he.1.symm ▸ hq)

theorem markWeight_bound (N : ℕ) (a b : ℝ) (r : ℕ) : |markWeight N a b r| ≤ 1 := by
  rw [markWeight_apply]
  split <;> norm_num

theorem markWeight_mem (h : markWeight N a b q ≠ 0) : q ∈ marks N a b := by
  by_contra hn
  exact h (by rw [markWeight_apply,ite_eq_right hn])

def upperWeight (η z a b d : ℝ) (N : ℕ) (seed : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  markWeight N a b * (seed * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)

def targetSum (N : ℕ) (z x y : ℝ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n *
    (divisorSum (markWeight N x y) (N-n) * sieveSetIndicator (primeSet z N) (N-n))

end ChenMass
end

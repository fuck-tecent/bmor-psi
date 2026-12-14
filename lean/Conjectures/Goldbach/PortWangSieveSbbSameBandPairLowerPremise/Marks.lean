import Mathlib

/- Marks -/
section

/-! The marks and their membership lemma are reproduced from
Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection,
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0.
This small common interface avoids importing a second copy of the sieve. -/

noncomputable section
namespace WangS4
open Finset

def marks (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b

variable {N q : ℕ} {a b : ℝ}

theorem mem_marks : q ∈ marks N a b ↔ q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b := by
  simp only [marks,mem_filter,mem_range,Nat.lt_succ_iff]


end WangS4
end

end

import Mathlib

namespace FixedCluster

def starts (X W b : ℕ) : Finset ℕ :=
  (Finset.Ioc (X / 3) (2 * X / 5)).filter fun n => n % W = b

theorem mem_starts {X W b n : ℕ} :
    n ∈ starts X W b ↔ X / 3 < n ∧ n ≤ 2 * X / 5 ∧ n % W = b := by
  simp only [starts, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

end FixedCluster

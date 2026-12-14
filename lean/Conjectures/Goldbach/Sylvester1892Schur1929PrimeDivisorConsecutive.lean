import Mathlib
import Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorProductConsecutive

set_option maxHeartbeats 400000 in
/-- Sylvester (1892) and Schur (1929): the product of `k` consecutive integers larger than `k`
has a prime divisor larger than `k`; this is the product form of the verified individual-factor
version in `Sylvester1892Schur1929PrimeDivisorProductConsecutive`. -/
theorem Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorConsecutive : (letI := Classical.propDecidable;
∀ k n : ℕ, k ≥ 1 → n > k →
  ∃ p : ℕ, Nat.Prime p ∧ p > k ∧ p ∣ (∏ j ∈ Finset.range k, (n + j))) := by
  intro k n hk hn
  obtain ⟨j, hj, p, hp, hpk, hdvd⟩ :=
    Conjectures.Goldbach.Sylvester1892Schur1929PrimeDivisorProductConsecutive n k hk hn
  refine ⟨p, hp, hpk, dvd_trans hdvd ?_⟩
  exact Finset.dvd_prod_of_mem (fun j => n + j) (Finset.mem_range.mpr hj)

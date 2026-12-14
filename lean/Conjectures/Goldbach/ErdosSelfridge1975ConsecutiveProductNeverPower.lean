import Conjectures.Goldbach.ErdosSelfridge1975ConsecutiveProductNeverPower.SupportD

open scoped BigOperators

theorem Conjectures.Goldbach.ErdosSelfridge1975ConsecutiveProductNeverPower : (letI := Classical.propDecidable;
∀ n k l m : ℕ, n ≥ 1 → k ≥ 2 → l ≥ 2 →
  (∏ j ∈ Finset.range k, (n + j)) ≠ m ^ l) := by
  classical
  intro n k l m hn hk hl
  have hprod : (∏ j ∈ Finset.range k, (n + j)) =
      ∏ r ∈ Finset.Ioc (n - 1) ((n - 1) + k), r := by
    refine Finset.prod_bij (fun j _ => n + j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjk := Finset.mem_range.mp hj
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj hij
      exact Nat.add_left_cancel hij
    · intro r hr
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hr
      refine ⟨r - n, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro j hj
      rfl
  rw [hprod]
  exact Conjectures.Goldbach.ErdosSelfridgeProof.OMA.consecutive_product_not_power
    k hk (n - 1) m l hl

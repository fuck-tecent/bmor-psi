import Mathlib

theorem Conjectures.Goldbach.ExploreBdhFixedResidueShiftedPrimeEnergyBound : (letI := Classical.propDecidable;
∀ (N : ℕ) (Q : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → ℝ),
  2 ≤ N → (∀ q ∈ Q, 2 ≤ q ∧ Nat.Coprime N q) →
  let rep : ℕ → ℕ := fun q => if N % q = 0 then q else N % q;
  (∑ q ∈ Q, |w q| * |E q (rep q)|) ^ 2 ≤
    (∑ q ∈ Q, (w q) ^ 2) *
      (∑ q ∈ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q), (E q a) ^ 2)) := by
  classical
  letI := Classical.propDecidable
  intro N Q w E _ hQ
  intro R
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Q (fun q => |w q|) (fun q => |E q (R q)|)
  simp only [sq_abs] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hsize, hcop⟩ := hQ q hq
  have hc : Nat.Coprime (N % q) q := by
    change Nat.gcd (N % q) q = 1
    rw [← Nat.gcd_rec q N]
    exact hcop.symm
  have hn : N % q ≠ 0 := by
    intro hz
    simp [hz] at hc
    exact (Nat.ne_of_gt hsize) hc
  apply Finset.single_le_sum (f := fun a => (E q a)^2) (fun _ _ => sq_nonneg _)
  simp only [Finset.mem_filter, R, ite_eq_right hn, Finset.mem_Icc]
  exact ⟨⟨Nat.pos_of_ne_zero hn, (Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one hsize)).le⟩,hc⟩

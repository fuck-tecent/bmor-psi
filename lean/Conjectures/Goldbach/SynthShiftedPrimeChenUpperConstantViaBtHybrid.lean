import Mathlib

/- Chen's switched sum with the Maynard-Iwaniec hybrid Brun-Titchmarsh constant: sum the
   per-modulus bounds and pay the reciprocal prime mass 4/3, giving (5/2)(4/3) = 10/3. -/

theorem Conjectures.Goldbach.SynthShiftedPrimeChenUpperConstantViaBtHybrid :
letI := Classical.propDecidable;
∀ (N : ℕ),
  16 ≤ N → 2 ∣ N →
  let P_sw : Finset ℕ := (Finset.Icc 2 N).filter (fun q : ℕ =>
    Nat.Prime q ∧ ¬ (q ∣ N) ∧
    ((N : ℝ) ^ ((1 : ℝ) / 8)) ≤ (q : ℝ) ∧ (q : ℝ) ≤ ((N : ℝ) ^ ((9 : ℝ) / 20)));
  (∀ q ∈ P_sw,
    (((Finset.Icc 1 N).filter (fun p : ℕ => Nat.Prime p ∧ q ∣ (N - p))).card : ℝ) ≤
      ((5 : ℝ) / 2) * (N : ℝ) / (((q : ℝ) - 1) * Real.log (N : ℝ))) →
  (∑ q ∈ P_sw, (1 : ℝ) / ((q : ℝ) - 1)) ≤ ((4 : ℝ) / 3) →
  (∑ q ∈ P_sw,
    (((Finset.Icc 1 N).filter (fun p : ℕ => Nat.Prime p ∧ q ∣ (N - p))).card : ℝ)) ≤
    ((10 : ℝ) / 3) * (N : ℝ) / Real.log (N : ℝ) := by
  classical
  intro N hN hNeven P_sw h1 h2
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos hN1
  have hK : (0 : ℝ) ≤ ((5 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) :=
    div_nonneg (by positivity) hlog.le
  have hid : (∑ q ∈ P_sw, ((5 : ℝ) / 2) * (N : ℝ) / (((q : ℝ) - 1) * Real.log (N : ℝ))) =
      (((5 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ)) * (∑ q ∈ P_sw, (1 : ℝ) / ((q : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by
      rw [mul_comm ((q : ℝ) - 1) (Real.log (N : ℝ)), div_mul_eq_div_div, div_eq_mul_inv, one_div]
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [hid]
  refine le_trans (mul_le_mul_of_nonneg_left h2 hK) (le_of_eq ?_)
  ring

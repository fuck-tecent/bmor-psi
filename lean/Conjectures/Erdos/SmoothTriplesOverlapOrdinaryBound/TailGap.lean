import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailBasic

namespace OrdinaryTailInput

theorem gap_nonneg (X : ℝ) (hX : 1 < X) (n : ℕ) (hn : 1 ≤ n) (hnX : (n:ℝ) ≤ X) :
    0 ≤ gap X n := by
  have hl := Real.log_pos hX
  unfold gap
  rw [sub_nonneg, div_le_iff₀ hl, one_mul]
  have hle : n.primeFactors.sup id ≤ n := Finset.sup_le_iff.mpr fun _ hp =>
    Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  by_cases h : n.primeFactors.sup id = 0
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact hl.le
  · exact Real.log_le_log (by positivity) ((Nat.cast_le.mpr hle).trans hnX)

theorem tail_gap (X u : ℝ) (hX : 1 < X) (hu : 0 < u) (hu' : u ≤ 3/28)
    (n : ℕ) (hn : 1 ≤ n) :
    tail X (1-u) n = if gap X n < u then 1 else 0 := by
  have hx : 0 < X := by linarith
  have hs : n ∈ Nat.smoothNumbers (⌊X ^ (1-u)⌋₊ + 1) ↔
      n.primeFactors.sup id ≤ ⌊X ^ (1-u)⌋₊ := by
    rw [Finset.sup_le_iff, Nat.mem_smoothNumbers']
    constructor
    · intro h p hp
      exact Nat.lt_succ_iff.mp (h p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
    · intro h p hp hd
      exact Nat.lt_succ_iff.mpr (h p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
  have he : n ∈ Nat.smoothNumbers (⌊X ^ (1-u)⌋₊ + 1) ↔ u ≤ gap X n := by
    rw [hs, Nat.le_floor_iff (by positivity), gap, le_sub_comm, div_le_iff₀ (Real.log_pos hX)]
    by_cases hz : n.primeFactors.sup id = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      exact iff_of_true (by positivity) (mul_nonneg (by linarith) (Real.log_pos hX).le)
    · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hx]
  unfold tail
  by_cases h : u ≤ gap X n
  · rw [ite_eq_left (he.mpr h), ite_eq_right (not_lt.mpr h)]
  · rw [ite_eq_right (fun hs => h (he.mp hs)), ite_eq_left (lt_of_not_ge h)]

theorem tail_mul (X a : ℝ) (k n : ℕ) (hk : 0 < k) (hk' : (k:ℝ) ≤ X ^ a)
    (hn : 0 < n) : tail X a (k*n) = tail X a n := by
  have he : k*n ∈ Nat.smoothNumbers (⌊X ^ a⌋₊ + 1) ↔ n ∈ Nat.smoothNumbers (⌊X ^ a⌋₊ + 1) :=
    ⟨fun h => Nat.mem_smoothNumbers.mpr ⟨hn.ne', (Nat.mem_smoothNumbers_of_dvd h (dvd_mul_left n k)).2⟩,
      Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt hk
        (Nat.lt_succ_iff.mpr (Nat.le_floor hk')))⟩
  unfold tail
  simp only [he]

end OrdinaryTailInput

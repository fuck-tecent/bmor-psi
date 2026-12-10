import Mathlib

theorem Conjectures.Goldbach.F2tU3KernelPhaseElimination : (∀ (ts : ℕ) (p β c u s a₁ b₁ a₂ b₂ a₃ b₃ : Polynomial (ZMod 2)),
      p.Monic → ts < p.natDegree →
      p ∣ (a₁ + β * b₁) → p ∣ (a₂ + β * b₂) → p ∣ (a₃ + β * b₃) →
      (∀ (x y : Polynomial (ZMod 2)), p ∣ (x + β * y) →
        p ∣ ((β * (u + y) + c + (s + x)) - (β * u + c + s))) ∧
      ((u + c) ^ 3 + (u + b₁ + c) ^ 3 + (u + b₂ + c) ^ 3 + (u + b₁ + b₂ + c) ^ 3 +
        (u + b₃ + c) ^ 3 + (u + b₁ + b₃ + c) ^ 3 + (u + b₂ + b₃ + c) ^ 3 +
        (u + b₁ + b₂ + b₃ + c) ^ 3 = 0) ∧
      (∀ (e e' : Fin ts → ZMod 2),
        p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) →
        p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) →
        e = e')) := by
  intro ts p β c u s a₁ b₁ a₂ b₂ a₃ b₃ _ hdeg _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    convert h using 1
    ring
  · have hz (n : ℕ) : ((2 * n : ℕ) : Polynomial (ZMod 2)) = 0 := by
      rw [Nat.cast_mul, CharP.cast_eq_zero (Polynomial (ZMod 2)) 2, zero_mul]
    have h4 : (4 : Polynomial (ZMod 2)) = 0 := by simpa using hz 2
    have h6 : (6 : Polynomial (ZMod 2)) = 0 := by simpa using hz 3
    have h8 : (8 : Polynomial (ZMod 2)) = 0 := by simpa using hz 4
    have h12 : (12 : Polynomial (ZMod 2)) = 0 := by simpa using hz 6
    have h24 : (24 : Polynomial (ZMod 2)) = 0 := by simpa using hz 12
    ring_nf
    simp [h4, h6, h8, h12, h24]
  · intro e e' h h'
    let box (f : Fin ts → ZMod 2) : Polynomial (ZMod 2) :=
      ∑ i, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
    change p ∣ β * u + c + box e at h
    change p ∣ β * u + c + box e' at h'
    have hd : p ∣ box e - box e' := by
      convert dvd_sub h h' using 1
      ring
    have low (f : Fin ts → ZMod 2) : (box f).natDegree ≤ ts := by
      dsimp [box]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.isLt.le
    have hz : box e - box e' = 0 := by
      apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hd
      exact (Polynomial.natDegree_sub_le _ _).trans_lt ((max_le (low e) (low e')).trans_lt hdeg)
    have coeff (f : Fin ts → ZMod 2) (i : Fin ts) : (box f).coeff i = f i := by
      dsimp [box]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        exact ite_eq_right (fun eq => hki (Fin.ext eq.symm))
      · intro hm
        exact (hm (Finset.mem_univ _)).elim
    funext i
    simpa only [coeff] using congrArg (fun t : Polynomial (ZMod 2) => t.coeff i)
      (sub_eq_zero.mp hz)

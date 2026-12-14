import Mathlib

theorem Conjectures.PrimeCertificateComplexity.AdditionChainDoubling : (by
  classical
  exact
    ∀ (v : ℕ → ℤ) (n : ℕ), v 0=1 →
     (∀ i < n, ∃ j ≤ i, ∃ k ≤ i, v (i+1)=v j+v k ∨ v (i+1)=v j-v k) →
     ∀ j ≤ n, (v j).natAbs ≤ 2^j) := by
  intro v n hv0 hstep
  induction n with
  | zero =>
      intro j hj
      interval_cases j
      simp [hv0]
  | succ n ih =>
      intro j hj
      by_cases hjn : j ≤ n
      · exact ih (fun i hi => hstep i (by omega)) j hjn
      · have hj' : j = n + 1 := by omega
        subst hj'
        obtain ⟨j0, hj0, k0, hk0, h⟩ := hstep n (by omega)
        have ih' : ∀ i < n, ∃ j ≤ i, ∃ k ≤ i, v (i+1)=v j+v k ∨ v (i+1)=v j-v k :=
          fun i hi => hstep i (by omega)
        have h1 : (v j0).natAbs ≤ 2^n :=
          le_trans (ih ih' j0 hj0) (Nat.pow_le_pow_right (by norm_num) hj0)
        have h2 : (v k0).natAbs ≤ 2^n :=
          le_trans (ih ih' k0 hk0) (Nat.pow_le_pow_right (by norm_num) hk0)
        have hsum : (v (n+1)).natAbs ≤ 2^n + 2^n := by
          rcases h with h | h
          · rw [h]
            exact le_trans (Int.natAbs_add_le _ _) (add_le_add h1 h2)
          · rw [h]
            have h2' : (-(v k0)).natAbs ≤ 2^n := by
              simpa [Int.natAbs_neg] using h2
            simpa [sub_eq_add_neg] using
              (le_trans (Int.natAbs_add_le (v j0) (-(v k0))) (add_le_add h1 h2'))
        calc (v (n+1)).natAbs ≤ 2^n + 2^n := hsum
          _ = 2^(n+1) := by rw [pow_succ]; ring

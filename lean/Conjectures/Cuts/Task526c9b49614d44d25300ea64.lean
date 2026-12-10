import Mathlib
import Main
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Analytic4
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K34Walk
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.K012Walk

open scoped BigOperators in
theorem Conjectures.Cuts.Task526c9b49614d44d25300ea64 :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → (∃ (x7 : ℕ), x1 = (2 : ℕ) ^ x7) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - (Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 hx1_lo hx1_hi hdvd hpow hlt hcop hx3
  obtain ⟨k, rfl⟩ := hpow
  have hk_lt : k < 7 := by
    by_contra hge
    have h7 : 7 ≤ k := Nat.le_of_not_lt hge
    have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h7
    omega
  have hk_ge : 2 ≤ k := by
    by_contra hlt2
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hx1_lo
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  have hd2pow : 2 ^ k = 4 ∨ 2 ^ k = 8 ∨ 2 ^ k = 16 ∨ 2 ^ k = 32 ∨ 2 ^ k = 64 := by
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases hcut : Conjectures.Cuts.Task526cAnalytic.xCut (2 ^ k) ≤ x3
  · exact Conjectures.Cuts.Task526cAnalytic.tail_bound (2 ^ k) x2 x3 hd2pow hcop hcut
  · have hx12 : 1000000000000 ≤ x3 := by norm_num at hx3; exact hx3
    refine Conjectures.Cuts.Task526cAnalytic.theta_of_psi_strong
      (fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne) hx12 ?_
    rw [← Conjectures.Cuts.Task526cAnalytic.sum_range_modEq_eq_psiAP]
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · exact Ap2PowK012Walk.psi_bound_k0 x2 x3 hlt (by simpa using hcop) hx12
        (by simpa [Conjectures.Cuts.Task526cAnalytic.xCut, Ap2PowWalk.xCutK] using hcut)
    · exact Ap2PowK012Walk.psi_bound_k1 x2 x3 hlt (by simpa using hcop) hx12
        (by simpa [Conjectures.Cuts.Task526cAnalytic.xCut, Ap2PowWalk.xCutK] using hcut)
    · exact Ap2PowK012Walk.psi_bound_k2 x2 x3 hlt (by simpa using hcop) hx12
        (by simpa [Conjectures.Cuts.Task526cAnalytic.xCut, Ap2PowWalk.xCutK] using hcut)
    · exact Ap2PowK34Walk.psi_bound_k3 x2 x3 hlt (by simpa using hcop) hx12
        (by simpa [Conjectures.Cuts.Task526cAnalytic.xCut, Ap2PowWalk.xCutK] using hcut)
    · exact Ap2PowK34Walk.psi_bound_k4 x2 x3 hlt (by simpa using hcop) hx12
        (by simpa [Conjectures.Cuts.Task526cAnalytic.xCut, Ap2PowWalk.xCutK] using hcut)

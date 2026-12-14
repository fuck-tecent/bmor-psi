import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerAll
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Nonpower

/-!
The four-divisible moduli split into five powers of two and 21 other
moduli. For the latter we use upper and lower tests at strict logarithmic
grid points, amortizing the bounds on the central term over cubic pages.
All finite comparisons are evaluated by the kernel.

We build on the Apache-2.0 constructions in the following public proofs.
* The wheel and bin computations of wanyank, be18a54a4 and 77ae03e9c.
* The even-modulus families of 1t1b5i7, 97e63d23f and e3c7b65ad.
* The dyadic arithmetic of yxydw98, 77918ecd6.
-/

theorem Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a n hq hu _ h4 ha hc hl hr
  by_cases hp : q = 4 ∨ q = 8 ∨ q = 16 ∨ q = 32 ∨ q = 64
  · exact QuadAP.power_all hp ha hc hl hr
  have hnp : ¬∃ k : ℕ, q = 2 ^ k := by
    rintro ⟨k, hk⟩
    have h7 : k < 7 := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    interval_cases k <;> norm_num at hk <;> omega
  have hm := Even4AP.modulus_cases hq hu h4 hnp
  have hlo : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (QuadAP.nonpower hm ha hc hl hr).trans
    (le_add_of_nonneg_right (Real.log_nonneg hlo))

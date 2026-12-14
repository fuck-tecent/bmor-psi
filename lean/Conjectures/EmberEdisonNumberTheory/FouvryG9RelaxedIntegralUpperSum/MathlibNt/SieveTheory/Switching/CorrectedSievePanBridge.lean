import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.Switching.Weights

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.Switching.CorrectedSievePanBridge (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset
open MeasureTheory intervalIntegral

open scoped Classical
open scoped Asymptotics

namespace Internal
end Internal

open Internal

set_option maxHeartbeats 6000000 in
noncomputable def correctedChenY (N : ℕ) : ℕ :=
  Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))

noncomputable def correctedChenCandidates (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p =>
    p.Prime ∧ 2 ≤ N - p ∧
      ∀ r : ℕ, r.Prime → r < correctedChenZ N → ¬ r ∣ N - p)

namespace Internal

theorem primeFactors_prod_eq_self {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) : (S.prod id).primeFactors = S := by
  exact MathlibNt.SieveTheory.LiuWeight.primeFactors_prod_eq_self_paperQ hS

end Internal

theorem moebius_sq_eq_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (((ArithmeticFunction.moebius d : ℤ) : ℝ) ^ 2) = 1 := by
  have hz : (ArithmeticFunction.moebius d : ℤ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_sq, if_pos hd]
  exact_mod_cast hz

end MathlibNt.SieveTheory.SwitchingPrinciple

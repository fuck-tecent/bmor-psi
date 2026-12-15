import Conjectures.Erdos.P398.FiberLocal
import Conjectures.Erdos.Oai14Beal.CyclicPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! The rational one-point specialization of openai/math's cyclic Global
inequality. Unlike Cyclic/FiberGlobal.lean, the choice of test slope and
whether to use an active flag depends on the prime. -/

namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real Finset
noncomputable section

lemma min_zero (p : Nat.Primes) {X : ℤ} (hx : X ≠ 0)
    {r : PadicAlgCl p.val} (hr : r^2 = (X : PadicAlgCl p.val)) :
    six.s.padMin r 1 = 0 := by
  have he := (JExact.intCast (p := p.val) hx).val
  rw [← hr] at he
  have hv := he.of_pow (by decide : 2 ≠ (0:ℕ))
  rw [Shape.padMin, hv.padVal, VExact.one.padVal,
    min_eq_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), mul_zero]

lemma count_cost (k : ℕ) (lo : 0 < k) (hi : k ≤ 4) :
    six.s.delta + max 0 (log ((six.s.n:ℝ) * k / 2) + budget six.q)
      + six.totalLoss ≤ 3.002 := by
  refine le_trans ?_ expense_six
  rw [expense, d_six]
  refine add_le_add (add_le_add le_rfl (max_le_max le_rfl
    (add_le_add (log_le_log ?_ ?_) le_rfl))) le_rfl
  · have pos := six.s.n_pos
    positivity
  · have h : (k:ℝ) ≤ 4 := by exact_mod_cast hi
    rw [show six.s.n = 3 from by decide]
    norm_num
    linarith


end
end Brocard.FiberCalc

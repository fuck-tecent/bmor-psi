import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Source MathlibNt/Wu2008DoubleSieve/SharpLogRecurrence.lean
-/

namespace Wu2008DoubleSieve.SharpLogRecurrence
open Set

theorem anchored_nonnegative {f d : ℝ → ℝ} (hd : ∀ t, 1 ≤ t → HasDerivAt f (d t) t)
    (hn : ∀ t, 1 ≤ t → 0 ≤ d t) {t : ℝ} (ht : 1 ≤ t) : f 1 ≤ f t := by
  have hm : MonotoneOn f (Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))
  exact hm (by simp) ht ht

end Wu2008DoubleSieve.SharpLogRecurrence

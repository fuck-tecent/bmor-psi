import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Conjectures.Goldbach.Balasubramanian1978RiemannZetaSecondMomentErrorThird.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Derived from TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: Codex
-/
section
open Filter Real
open scoped Topology
open Asymptotics Bornology
namespace TauCeti
variable {E : Type*} [SeminormedAddCommGroup E]
theorem isBigO_exp_mul_norm_rpow (c : ℝ) {a b : ℝ} (hab : a < b) :
    (fun s : E ↦ Real.exp (c * ‖s‖ ^ a)) =O[cobounded E] fun s ↦ Real.exp (‖s‖ ^ b) := by
  have h : ∀ᶠ x : ℝ in atTop, c * x ^ a ≤ x ^ b := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop c,
      eventually_gt_atTop 0] with x hx hx0
    calc c * x ^ a ≤ x ^ (b - a) * x ^ a :=
          mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _)
      _ = x ^ b := by rw [← Real.rpow_add hx0, sub_add_cancel]
  refine Real.isBigO_exp_comp_exp_comp.2 (isBoundedUnder_of_eventually_le (a := 0) ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually h] with s hs
  simpa using hs
end TauCeti
namespace Real
end Real

import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Hf4DirectDagSeedSoundness
import Conjectures.EmberEdisonNumberTheory.SubfishWuHf4ActualSigmaMoment.Hf4ActualSigma.Hf4ConstructiveDagSoundness

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
Based on subfish-zhou/goldbach-lean, including the Wu Hf4 constructive certificate candidate.
Adapted for Goldbach Proofs.
-/

/-! Original-kernel bridge. The interval premises are exactly the retained cell
domain: `h ≥ 0` and `m-h ≥ 1`; arithmetic precision and budgets are unchanged. -/
namespace WuHf4Actual.ConstructiveDag.Direct
open WuHf4Actual.CheckedDag
open WuHf4Actual.CheckedDag.DirectSemantics
open WuHf4Actual.Compact
open WuHf4Actual.RationalModel

theorem direct_model (m h : ℚ)
    (ok : checked DirectProgram.seeds m h DirectProgram.plan [] = true) :
    (getCert (run DirectProgram.seeds m h DirectProgram.plan []) 0).Valid
      (fun x => directKernel ((m:ℝ)+(h:ℝ)*x)) := by
  have good := run_sound DirectProgram.seeds (seedFun m h) m h
    (seed_sound m h) DirectProgram.plan [] [] nil_valid ok
  have last := good 0
  rw [original_f370] at last
  simpa only [DirectDag.direct_kernel_dag] using last

theorem original_compact_model (m h : ℚ)
    (hh : 0 ≤ (h:ℝ)) (hm : 1 ≤ (m:ℝ)-(h:ℝ))
    (ok : checked DirectProgram.seeds m h DirectProgram.plan [] = true) :
    (getCert (run DirectProgram.seeds m h DirectProgram.plan []) 0).Valid
      (fun x => compactKernel ((m:ℝ)+(h:ℝ)*x)) := by
  have good := direct_model m h ok
  intro x hx
  have hl := (abs_le.mp hx).1
  have hp : 0 ≤ (h:ℝ)*(x+1) := mul_nonneg hh (by linarith only [hl])
  have ht : 1 ≤ (m:ℝ)+(h:ℝ)*x := by nlinarith only [hm, hp]
  simpa only [compactKernel_eq_directKernel ht] using good x hx

end WuHf4Actual.ConstructiveDag.Direct

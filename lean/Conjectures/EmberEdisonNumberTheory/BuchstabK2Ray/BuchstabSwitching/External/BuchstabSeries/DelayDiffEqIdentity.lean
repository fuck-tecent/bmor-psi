import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.Sieve.BuchstabFunctions
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.Sieve.LinearSieveInduction
import Mathlib.Tactic

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitching/External/BuchstabSeries/DelayDiffEqIdentity.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitching.External

def BuchstabSeriesPremise : Prop :=
  (∀ s : ℝ, 1 ≤ s →
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * k + 1) s)
      (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s - 1)) ∧
  (∀ s : ℝ, 2 ≤ s →
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * (k + 1)) s)
      (1 - BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s))

theorem BuchstabSeriesPremise.hasSum_odd (h : BuchstabSeriesPremise) {s : ℝ} (hs : 1 ≤ s) :
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * k + 1) s)
      (BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s - 1) :=
  h.1 s hs

theorem BuchstabSeriesPremise.hasSum_even (h : BuchstabSeriesPremise) {s : ℝ} (hs : 2 ≤ s) :
    HasSum (fun k : ℕ => BuchstabSwitching.fHat (2 * (k + 1)) s)
      (1 - BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s) :=
  h.2 s hs

theorem BuchstabSeriesPremise.buchstabf_le_one_sub_sum (h : BuchstabSeriesPremise)
    {s : ℝ} (hs : 2 ≤ s) (K_even : ℕ) :
    BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s ≤
      1 - ∑ k ∈ Finset.Icc 1 K_even, BuchstabSwitching.fHat (2 * k) s :=
  BuchstabSwitching.buchstabf_le_one_sub_sum_fHat_of_hasSum (h.hasSum_even hs)

theorem BuchstabSeriesPremise.one_add_sum_le_buchstabF (h : BuchstabSeriesPremise)
    {s : ℝ} (hs : 1 ≤ s) (K_odd : ℕ) :
    1 + ∑ k ∈ Finset.range K_odd, BuchstabSwitching.fHat (2 * k + 1) s ≤
      BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab s :=
  BuchstabSwitching.one_add_sum_fHat_le_buchstabF_of_hasSum (h.hasSum_odd hs)

end BuchstabSwitching.External

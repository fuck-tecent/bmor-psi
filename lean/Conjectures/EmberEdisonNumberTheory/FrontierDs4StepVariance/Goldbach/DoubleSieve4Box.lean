import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieve4BoxFive
import Conjectures.EmberEdisonNumberTheory.FrontierDs4StepVariance.Goldbach.DoubleSieve4BoxTwo

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4Box (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS4Box

theorem two_le_sr2Z {X : ℕ} (hX : 3 ≤ X) : 2 ≤ sr2Z X ds4Theta := by
  unfold sr2Z
  have hx : (1 : ℝ) < x X := by
    unfold x
    exact_mod_cast (by omega : 1 < X)
  have h1 : (1 : ℝ) < x X ^ ds4Theta := Real.one_lt_rpow hx (by norm_num [ds4Theta])
  have h2 : 1 < ⌈x X ^ ds4Theta⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

end Goldbach.DS4Box

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

theorem ds4_box_window5_of (hTwist : ds_twisted_prefix) : ds4_box_window5 := by
  intro hGRH
  obtain ⟨K, hK, hTw⟩ := hTwist hGRH
  have hT : DSBox.TwistBound K := by
    intro q _ χ τ u hu
    by_cases hc : χ = 1
    · simpa only [if_pos hc, neg_mul] using hTw q χ τ u hu
    · simpa only [if_neg hc, neg_mul] using hTw q χ τ u hu
  refine ⟨7168 * DSBox.CK K, 30, mul_pos (by norm_num) (DSBox.CK_pos K), ?_⟩
  intro X d h _ χ lo hi hX hd hh1 hhX hbox hχ
  have hZ : (2 : ℝ) ≤ sr2Z X ds4Theta := by exact_mod_cast DS4Box.two_le_sr2Z hX
  have hcore := DS4Box.box_window_core5 hK hT hZ χ lo hi hX hd hh1 hhX hbox hχ
  unfold DSBox.Var at hcore
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hcore
    rw [if_pos h1]
    have hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i :=
      fun i => ⟨by linarith [hχ h1 i], (hbox i).2.1⟩
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos h1, DSBox.sum_dsBoxCount_eq, DSBox.Wbox_of_one h1, DSBox.Wbox_of_one h1,
      DSBox.dsBoxCont_eq hlo, DSBox.dsBoxCont_eq hlo]
    congr 2
    push_cast
    ring
  · rw [if_neg h1] at hcore
    rw [if_neg h1]
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg h1, sub_zero, DSBox.sum_dsBoxCount_eq, DSBox.Wbox_of_ne h1, DSBox.Wbox_of_ne h1]

theorem ds4_box_window2_of (hTwist : ds_twisted_prefix) : ds4_box_window2 := by
  intro hGRH
  obtain ⟨K, hK, hTw⟩ := hTwist hGRH
  have hT : DSBox.TwistBound K := by
    intro q _ χ τ u hu
    by_cases hc : χ = 1
    · simpa only [if_pos hc, neg_mul] using hTw q χ τ u hu
    · simpa only [if_neg hc, neg_mul] using hTw q χ τ u hu
  refine ⟨112 * DSBox.CK K, 24, mul_pos (by norm_num) (DSBox.CK_pos K), ?_⟩
  intro X d h _ χ lo hi hX hd hh1 hhX hbox hχ
  have hZ : (2 : ℝ) ≤ sr2Z X ds4Theta := by exact_mod_cast DS4Box.two_le_sr2Z hX
  have hcore := DS4Box.box_window_core2 hK hT hZ χ lo hi hX hd hh1 hhX hbox hχ
  unfold DSBox.Var at hcore
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hcore
    rw [if_pos h1]
    have hlo : ∀ i, 0 < lo i ∧ lo i ≤ hi i :=
      fun i => ⟨by linarith [hχ h1 i], (hbox i).2.1⟩
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos h1, DS4Box.sum_ds4BoxCount2_eq, DSBox.Wbox_of_one h1, DSBox.Wbox_of_one h1,
      DS4Box.ds4BoxCont2_eq hlo, DS4Box.ds4BoxCont2_eq hlo]
    congr 2
    push_cast
    ring
  · rw [if_neg h1] at hcore
    rw [if_neg h1]
    refine le_trans (le_of_eq ?_) hcore
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_neg h1, sub_zero, DS4Box.sum_ds4BoxCount2_eq, DSBox.Wbox_of_ne h1,
      DSBox.Wbox_of_ne h1]

theorem ds4_box_window5_closed : ds4_box_window5 :=
  ds4_box_window5_of ds_twisted_prefix_of

theorem ds4_box_window2_closed : ds4_box_window2 :=
  ds4_box_window2_of ds_twisted_prefix_of

end Goldbach

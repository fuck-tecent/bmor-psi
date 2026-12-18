import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccLabel
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileFinal

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Result.lean.
The last cut has moved to one third.
-/

/-! Pass from labelled prime tuples to each squarefree occupation class. -/

namespace OC

theorem normalized_bound (h : EXBrick.brickReady) {d : ℕ} (hd : 2 ≤ d)
    (hr : d+1 ≤ 11) (v : List ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ((targets d v N).card : ℝ) / WangSieve.H N ≤
        (678273257 / 100000000 : ℝ) * mass (slot d v) / ((v.map Nat.factorial).prod : ℝ) + ε := by
  have hf : 0 < ((v.map Nat.factorial).prod : ℝ) := by
    apply Nat.cast_pos.mpr
    refine List.prod_pos fun a ha => ?_
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos n
  obtain ⟨N₀,hs⟩ := Filter.eventually_atTop.1
    (shell_bound h hd hr (slot_le v) (mul_pos he hf))
  refine ⟨N₀,fun N hN hEven => ?_⟩
  have hH : 0 ≤ WangSieve.H N :=
    div_nonneg (mul_nonneg (by linarith [WangSieve.sing_half N]) (Nat.cast_nonneg N))
      (sq_nonneg _)
  have hcount : ((targets d v N).card : ℝ) * ((v.map Nat.factorial).prod : ℝ) ≤
      (shell (slot d v) N).card := by exact_mod_cast label_bound_all d v N
  apply (mul_le_mul_iff_of_pos_right hf).mp
  rw [add_mul, div_mul_cancel₀ _ hf.ne', div_mul_eq_mul_div]
  rw [show (678273257 / 100000000 : ℝ) = 6.78273257 by norm_num]
  exact (div_le_div_of_nonneg_right hcount hH).trans (hs N hN hEven)


end OC

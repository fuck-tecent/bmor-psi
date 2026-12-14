import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBill

/- BrickAuxBrickShortChoice -/
section

/-! A brick of rank at least three always has a short coordinate. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus

namespace EXBrick.Brick

theorem choose_short :
    ∀ᶠ k : ℕ in atTop, ∀ {r : ℕ}, 3 ≤ r → ∀ b : Brick r, b.Valid (2^k) →
      ∃ i : Fin r, 0.08 ≤ r6Log (2^k) (b.lo i) ∧ r6Log (2^k) (b.lo i) ≤ 0.33334 := by
  filter_upwards [BB.Blocks.logs.eventually_ge_atTop 100000] with k hk r hr b hv
  let H := (2^k : ℕ)
  change 100000 ≤ Real.log H at hk
  have hlog : 0 < Real.log H := by linarith
  have hH : 0 < (H : ℝ) := by unfold H; positivity
  have hp (i : Fin r) : 0 < (b.lo i : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hH _) (hv.ge i)
  have hlo (i : Fin r) : 0.08 ≤ r6Log H (b.lo i) := by
    apply (le_div_iff₀ hlog).mpr
    have he := Real.log_le_log (Real.rpow_pos_of_pos hH _) (hv.ge i)
    rwa [Real.log_rpow hH] at he
  by_contra hn
  have hhi (i : Fin r) : 0.33334 * Real.log H ≤ Real.log (b.lo i) := by
    apply (le_div_iff₀ hlog).mp
    exact le_of_not_ge (fun h => hn ⟨i, hlo i, h⟩)
  have hs : 3 * (0.33334 * Real.log H) ≤ Real.log (2 * (H:ℝ)) := by
    calc
      _ ≤ (r:ℝ) * (0.33334 * Real.log H) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)
      _ = ∑ _ : Fin r, (0.33334 * Real.log H) := by simp
      _ ≤ ∑ i, Real.log (b.lo i) := sum_le_sum (fun i _ => hhi i)
      _ = Real.log (∏ i, (b.lo i : ℝ)) := (Real.log_prod fun i _ => (hp i).ne').symm
      _ ≤ _ := by
        apply Real.log_le_log (prod_pos (fun i _ => hp i))
        have h : val b.lo ≤ val b.hi := prod_le_prod fun i _ => hv.ord i
        exact_mod_cast h.trans hv.size
  rw [Real.log_mul (by norm_num) hH.ne'] at hs
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end EXBrick.Brick

end

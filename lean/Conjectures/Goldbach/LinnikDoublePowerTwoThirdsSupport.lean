import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridLimit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoWheelMean
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSupport

/-!
A signed two-shift witness for odd integers. The first moment uses the
periodic weight of mean one. On the major arcs we evaluate both energies
at that same period. On the minor arcs we split the multiplier into bands,
using the rough-number residual on each positive band.
-/

open Lin2 Filter Finset

theorem Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport : (by
  classical
  exact
    let V := fun m : ℕ => ∃ p a b : ℕ, p.Prime ∧ m = p + 2^(a+1) + 2^(b+1)
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      let U := (Finset.Ioo 0 N).filter Odd
      2 * U.card ≤ 3 * (U.filter V).card) := by
  obtain ⟨W, hW⟩ := Wheel.exists_weight
  obtain ⟨H, hH, _, hf⟩ := hW 0
  have hb : ∃ C, ∀ n, |W n| ≤ C := by
    refine ⟨∑ x ∈ range H, |W x|, fun n => ?_⟩
    rw [← hf.1.map_mod_nat n]
    exact single_le_sum (f := fun m => |W m|) (fun m _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt n (NeZero.pos H)))
  obtain ⟨Y, hY⟩ := Grid.signal_bound hb
  obtain ⟨M, hM, hm, hw⟩ := hW Y
  refine support_limit (b := 1.4996) (μ := 1) (by norm_num)
    len_pad hw.signal_mean ?_
  intro ε hε
  filter_upwards [hY M hw hm] with N hN
  exact hN.trans (le_add_of_nonneg_right hε.le)

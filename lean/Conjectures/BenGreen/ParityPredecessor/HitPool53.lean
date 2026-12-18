import Conjectures.BenGreen.ParityPredecessor.Closure53
import Conjectures.BenGreen.ParityPredecessor.Scale53
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

open Filter Finset ChowlaPoolTypeI
open scoped Classical
namespace BG53

theorem pool_hit53 (g : GoldbachQuasiRh.q7f (1/2 : ℝ)) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ H : ℕ in atTop,
      (H:ℝ)/10 ≤ ∑ n ∈ (Finset.Ioo 0 H).filter (fun n =>
        3*k ≤ ((Finset.range (10000000*k)).filter
          (fun i => ∃ q ∈ poolH (1/2) H i, q ∣ n-1)).card), ArithmeticFunction.vonMangoldt n := by
  refine hit_many live_grh53 k hk (poolH (1/2)) ?_
  have hpos : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨M, hm, hmert⟩ := poolH_mertens g hpos
  filter_upwards [eventually_ge_atTop M, power100, bucket_big k] with H hM hpow hbig
  have hH := hm.trans hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi q hq
    have hi' : i < poolB (1/2) H := lt_of_lt_of_le (mem_range.mp hi) hbig
    obtain ⟨hp, _, hmin, hmax⟩ := poolH_mem_bounds hpos (by norm_num) hH hi' hq
    refine ⟨hp, ?_, hpow q hmax⟩
    have hl : 1 ≤ Real.log (H:ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have nh : (16:ℝ) ≤ H := by exact_mod_cast hH
      linarith [Real.exp_one_lt_d9]
    have h₁ : 1 ≤ (Real.log (H:ℝ)) ^ ((1/2:ℝ) / 8) :=
      Real.one_le_rpow hl (by norm_num)
    have h₂ : (2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact_mod_cast (h₂.trans_le (Real.exp_le_exp.mpr h₁)).trans hmin
  · exact fun _ _ _ _ h => poolH_disjoint (by omega) h
  · intro i _
    simpa only [one_div] using (hmert H hM i).1
  · intro i _
    simpa only [one_div] using (hmert H hM i).2

end BG53

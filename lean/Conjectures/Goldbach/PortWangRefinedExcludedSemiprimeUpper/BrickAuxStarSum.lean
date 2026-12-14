import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarLong
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarStop
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBin

/- BrickAuxStarSum -/
section

/-! Partition the rejected sets by their odd sizes, and transfer the
interval estimates to our larger sieve cutoff. Adapted from the
Goldbach-Proofs contributors, WeakChenLi2026S2SieveLower/FeeSum.lean
and TailBin.lean (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Star
open High

private theorem sum_step {P : Finset ℕ} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    {Fs : Finset (Finset ℕ)} {n : ℕ} {b c : ℝ}
    (hn : Estimate n b) (hm : Wang2.Tail.Measure P x w 0.19829)
    (h : ∀ s ∈ Fs, Bad P x w F s)
    (hr : (∑ s ∈ Fs with ¬ s.card = n, F s) ≤ c) :
    (∑ s ∈ Fs, F s) ≤ b + c := by
  rw [← sum_filter_add_sum_filter_not _ (fun s => s.card = n)]
  exact add_le_add (hn hm fun s hs => ⟨(mem_filter.mp hs).2, h s (mem_filter.mp hs).1⟩) hr

private theorem sum_bound {a b c d : ℝ} (hs : a + b + c + d ≤ 0.052)
    (h1 : Estimate 1 a) (h3 : Estimate 3 b) (h5 : Estimate 5 c) (h7 : LongEstimate d)
    {P : Finset ℕ} {Fs : Finset (Finset ℕ)} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}
    (hm : Wang2.Tail.Measure P x w 0.19829) (h : ∀ s ∈ Fs, Bad P x w F s) :
    (∑ s ∈ Fs, F s) ≤ 0.052 := by
  refine le_trans ?_ hs
  rw [add_assoc, add_assoc]
  refine sum_step h1 hm h (sum_step h3 hm ?_ (sum_step h5 hm ?_ (h7 hm ?_)))
  · exact fun s h' => h s (mem_filter.mp h').1
  · exact fun s h' => h s (mem_filter.mp (mem_filter.mp h').1).1
  · simp only [mem_filter]
    rintro s ⟨⟨⟨ht,he⟩,hf⟩,hg⟩
    have hb := h s ht
    have ho := Nat.odd_iff.mp hb.2.1
    exact ⟨by omega, hb⟩

private theorem measure_star :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L → ∀ η : ℝ,
      Wang2.Tail.Measure (ps η L) (Wang2.Sort.bin k) phiWeight 0.19829 := by
  filter_upwards [eventually_on_block Wang2.Tail.measure_perturbed, eventually_ge_atTop (10^13)]
    with k hm hk L h η
  have hL : 2 ≤ L := le_trans (by decide) h.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hclose (p : ℕ) (hp : p ∈ ps η L) :
      |Wang2.Sort.bin k p - Real.log p / Real.log L| ≤ 1/10^13 := by
    refine le_trans (Wang2.Tail.bin_close (by omega : 0 < k) hL h.low h.high
      (band_gt hp).1.pos ?_) (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
    exact (band_mem.mp hp).2.2.2.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hL'.le (by norm_num [z] : z ≤ 201/1000)).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.high) (by norm_num)))
  refine hm L h.low _ _ _ (fun _ hp => band_gt hp) ?_ hclose
  intro p hp
  have hx : Real.log p / Real.log L ≤ z := by
    rw [div_le_iff₀ (Real.log_pos hL'), ← Real.log_rpow (zero_lt_one.trans hL')]
    exact Real.log_le_log (Nat.cast_pos.mpr (band_gt hp).1.pos) (band_mem.mp hp).2.2.2.2
  unfold z at hx
  linarith only [hx, (abs_le.mp (hclose p hp)).2]

private theorem fee_of_bad {a b c d : ℝ} (hs : a + b + c + d ≤ 0.052)
    (h1 : Estimate 1 a) (h3 : Estimate 3 b) (h5 : Estimate 5 c) (h7 : LongEstimate d)
    {k L : ℕ} {η : ℝ}
    (hm : Wang2.Tail.Measure (ps η L) (Wang2.Sort.bin k) phiWeight 0.19829)
    (hb : ∀ s ∈ stops k L η pass, Bad (ps η L) (Wang2.Sort.bin k) phiWeight
      (fun F => Cut.lost (ps η L) (level L) F * densityLimit z / rosserDensityProduct (ps η L)) s) :
    FeeOK k L η pass := by
  have hv : 0 < rosserDensityProduct (ps η L) := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    have h2 : (2:ℝ) < p := by exact_mod_cast (band_gt h).2
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h := sum_bound hs h1 h3 h5 h7 hm hb
  rw [← sum_div, ← sum_mul, div_le_iff₀ hv, mul_comm 0.052] at h
  exact h

theorem fee_ok {a b c d : ℝ} (hs : a + b + c + d ≤ 0.052)
    (h1 : Estimate 1 a) (h3 : Estimate 3 b) (h5 : Estimate 5 c) (h7 : LongEstimate d)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L → High.FeeOK k L η pass := by
  filter_upwards [measure_star, stop hη hη'] with k hm hb L hL
  exact fee_of_bad hs h1 h3 h5 h7 (hm L hL η) (hb L hL)

end EXBrick.Star
end

end

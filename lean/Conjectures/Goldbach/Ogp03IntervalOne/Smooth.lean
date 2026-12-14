import Conjectures.Goldbach.Ogp03IntervalOne.Rankin
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaTypicalLiouvilleCancellation and Anon03Single.AsISmoothTail.
Use the sharp harmonic tail instead of the elementary product bound.
-/

open Finset Filter ChowlaCore ASingle.TI
open scoped Classical
noncomputable section
namespace Ogp

lemma large_smooth_le (z S₀ X : ℕ) (hS₀ : 1 ≤ S₀) :
    (((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).card : ℝ) ≤
      (X : ℝ) * ∑ a ∈ (Ioc (S₀-1) X).filter (GoldbachQuasiRh.q3i z), (1/(a:ℝ)) := by
  let Sset := (Icc 1 X).filter (fun s => S₀ ≤ s ∧ isSmooth z s)
  have hfib : (((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).card : ℝ) =
      ∑ s ∈ Sset, ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
        (fun n => smoothPart z n = s)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (s := (Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n))
      (t := Sset) (g := smoothPart z)]
    · refine sum_congr rfl fun s _ => by simp
    · intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hS⟩
      have hn1 : 1 ≤ n := (mem_Icc.mp hnI).1
      have hsm := smoothPart_isSmooth z n
      have hle : smoothPart z n ≤ n := by
        have hmul := smoothPart_mul_roughPart z n hn1
        have hr1 := (roughPart_isRough z n).1
        nlinarith
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hsm.1, hle.trans (mem_Icc.mp hnI).2⟩, hS, hsm⟩
  rw [hfib]
  calc ∑ s ∈ Sset, ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
          (fun n => smoothPart z n = s)).card : ℝ)
      ≤ ∑ s ∈ Sset, ((X : ℝ) / (s : ℝ)) := by
        refine sum_le_sum fun s hs => ?_
        have hs1 : 1 ≤ s := (mem_Icc.mp (mem_filter.mp hs).1).1
        have hcard : (((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
            (fun n => smoothPart z n = s)).card ≤ X / s := by
          have hinj : Set.InjOn (fun n => n / s)
              ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
                (fun n => smoothPart z n = s)) : Set ℕ) := by
            intro n₁ h₁ n₂ h₂ heq
            have h1 := mem_filter.mp (Finset.mem_coe.mp h₁)
            have h2 := mem_filter.mp (Finset.mem_coe.mp h₂)
            have hd1 : s ∣ n₁ := ⟨roughPart z n₁,
              by rw [← h1.2, smoothPart_mul_roughPart z n₁ (mem_Icc.mp (mem_filter.mp h1.1).1).1]⟩
            have hd2 : s ∣ n₂ := ⟨roughPart z n₂,
              by rw [← h2.2, smoothPart_mul_roughPart z n₂ (mem_Icc.mp (mem_filter.mp h2.1).1).1]⟩
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
          have hmaps : Set.MapsTo (fun n => n / s)
              ((((Icc 1 X).filter (fun n => S₀ ≤ smoothPart z n)).filter
                (fun n => smoothPart z n = s)) : Set ℕ) (Icc 1 (X / s) : Set ℕ) := by
            intro n hn
            have h1 := mem_filter.mp (Finset.mem_coe.mp hn)
            have hnI := mem_Icc.mp (mem_filter.mp h1.1).1
            have hd : s ∣ n := ⟨roughPart z n,
              by rw [← h1.2, smoothPart_mul_roughPart z n hnI.1]⟩
            exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnI.1 hd) hs1,
              Nat.div_le_div_right hnI.2⟩)
          simpa using Finset.card_le_card_of_injOn _ hmaps hinj
        have hdiv : ((X / s : ℕ) : ℝ) ≤ (X : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hs1)]
          exact_mod_cast Nat.div_mul_le_self X s
        exact (Nat.cast_le.mpr hcard).trans hdiv
    _ = (X : ℝ) * ∑ s ∈ Sset, (1 : ℝ) / (s : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro a ha
        obtain ⟨ha,hsa,hsm⟩ := mem_filter.mp ha
        have := mem_Icc.mp ha
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,this.2⟩,by exact ⟨by omega,hsm.2⟩⟩

lemma smooth_tail {ε A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℕ,
      (((Icc 1 Y).filter (fun n => Cut ε H ≤ ChowlaCore.smoothPart (bigZ ε H) n)).card : ℝ) ≤
        (Y : ℝ) / (Real.log H) ^ A := by
  filter_upwards [big_lower he he1,large_cut he he1,thin_smooth (A:=A) he,
    log_up.eventually_ge_atTop 1] with H ⟨hz,hz',hzc⟩ hc ht hl Y
  apply (large_smooth_le (bigZ ε H) (Cut ε H) Y (by omega)).trans
  rw [div_eq_mul_inv, ← Real.rpow_neg (zero_le_one.trans hl)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ht _ _ _ (hz.trans hz') (Nat.floor_le (Real.exp_nonneg _)) hc

end Ogp
end

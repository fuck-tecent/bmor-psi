import Conjectures.Goldbach.Ogp12SieveShift.SsLinear
import Conjectures.Goldbach.Ogp12SieveShift.SsLevel
import Conjectures.Goldbach.Ogp12SieveShift.SsSSums

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open GaussianChen

set_option maxHeartbeats 700000 in
lemma ssEarlyQ {c : ℤ} {X q : ℕ} {θ C : ℝ} (hx : 1 < X) (ht : 0.124 ≤ θ)
    (hs : 0 < ssScale c X)
    (hf : ∀ t ∈ Set.Icc (1/56:ℝ) 0.102,
      sieveF ((θ-t)*56) ≤ sieveF ((1/8-t)*56) + 0.00001)
    (he : ∀ D : ℝ, ssZ X ≤ D →
      ssAErr D C * sieveHPlus (Real.log D / Real.log (ssZ X)) ≤ 0.00001)
    (hq : q ∈ ssBlock X (1/56) 0.102)
    (hl : ((ssFiber c (ssRough c X) q).card:ℝ) ≤
      ssScale c X * ssG c q * (sieveF (Real.log ((X:ℝ)^θ/q) / Real.log (ssZ X)) +
      ssAErr ((X:ℝ)^θ/q) C * sieveHPlus (Real.log ((X:ℝ)^θ/q) / Real.log (ssZ X))) +
      ssErrQ c X q ((X:ℝ)^θ)) :
    ssWeight X q * (ssFiber c (ssRough c X) q).card ≤
      ssScale c X * (ssG c q * (ssWeight X q *
      (sieveF ((1/8 - ssT X q)*56) + 0.00002))) + ssErrQ c X q ((X:ℝ)^θ) := by
  obtain ⟨h1,h2⟩ := ssWeight_mem hx hq (by norm_num) (by norm_num)
  have hh := ssT_range hx hq
  have hp := (ssBlock_mem.mp hq).1
  have he' := he _ (ssLevelQ hx ht hq)
  rw [ssLogRatioQ hx hp] at hl he'
  have hb := hf (ssT X q) ⟨hh.1,hh.2.le⟩
  have hm := mul_le_mul_of_nonneg_left hl h1
  rw [mul_add] at hm
  refine hm.trans (add_le_add ?_ (mul_le_of_le_one_left (ssErrQ_nn _ _ _ _) h2))
  rw [← mul_assoc (ssScale c X), ← mul_assoc (ssScale c X * ssG c q)]
  rw [← mul_assoc, mul_comm (ssWeight X q)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb,he'])
    (mul_nonneg (mul_nonneg hs.le (ssG_mem c hp).1) h1)

set_option maxHeartbeats 1000000 in
lemma ssEarly (h : SsVolume) (hb : SsBV) {c : ℤ} (hc : c ≠ 0) (he : Even c) :
    ∀ᶠ X : ℕ in atTop,
      0.9994 * ssScale c X ≤ ((ssRough c X).card:ℝ) ∧
      ssPenalty c X (ssRough c X) (1/56) 0.102 ≤ 1.6462 * ssScale c X := by
  obtain ⟨θ,ht,hu,hf,hF⟩ := ssChoose
  obtain ⟨C,hC,hlin⟩ := ssLinear hc he
  have hθ : 0 ≤ θ := by linarith
  filter_upwards [eventually_gt_atTop 1,ssZ_top.eventually (eventually_ge_atTop 2),
    ssBase_pos h,ssScale_pos h c,ssLevelTiny C hC,
    ssTail_small h hb hc hθ hu (by norm_num : (0:ℝ) < 0.00005),ss_small_sum hc]
    with X hx hz hbase hs htiny herr hsum
  have hd : ssZ X ≤ (X:ℝ)^θ := Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx.le) (by linarith : (1/56:ℝ) ≤ θ)
  obtain ⟨hl,hr⟩ := hlin X _ hz hbase hd
  constructor
  · have hL := (htiny _ hd).2
    rw [ssLogRatio hx] at hl hL
    unfold ssAErr at hl
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub hf hL) hs.le
    linarith only [hl,hh,herr,hs]
  · have hq (q) (hq : q ∈ ssBlock X (1/56) 0.102) := ssEarlyQ hx ht hs hF
      (fun D hD => (htiny D hD).1) hq
      (hr q (ssBlock_mem.mp hq).1 (ssBlock_mem.mp hq).2.1 (ssLevelQ hx ht hq))
    unfold ssPenalty
    refine le_trans (sum_le_sum hq) ?_
    rw [sum_add_distrib, ← mul_sum]
    have hE := (ssErrQ_sum c X ((X:ℝ)^θ) (ssBlock X (1/56) 0.102)).trans herr
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hs.le) hE) ?_
    linarith

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

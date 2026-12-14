import Conjectures.Goldbach.Ogp12SieveShift.SsOmit
import Conjectures.Goldbach.Ogp12SieveShift.SsSSums
import Conjectures.Goldbach.Ogp12SieveShift.SsPFixed

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open scoped Classical

lemma ssClean_cond {X q : ℕ} {c : ℤ} :
    ∀ p ∈ ssFiber c (ssClean c X) q, p.Prime ∧
      (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-c ∧
      ∀ r:ℕ, r.Prime → (r:ℝ)<ssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-c := by
  intro p hp
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨h2,h3,h4,h5⟩ := ssClean_mem h1
  have hr := (Finset.mem_sdiff.mp h1).1
  have he := ssN_cast (ssRough_mem.mp hr).1
  refine ⟨h2,h3,h4,h5,?_,?_⟩
  · rw [← he]
    exact_mod_cast hd
  · intro r hr' hl
    rw [← he]
    exact_mod_cast (mem_filter.mp hr).2 r (mem_ssPr.mpr ⟨hr',hl⟩)

set_option maxHeartbeats 800000 in
lemma ssLate (h : SsVolume) (hray : SsRay) {c : ℤ} (hc : c ≠ 0) (he : Even c) :
    ∀ᶠ X : ℕ in atTop,
      ssPenalty c X (ssRough c X) 0.102 0.289 ≤ 1.2955 * ssScale c X := by
  filter_upwards [ssFixed h hray hc he,ss_large_sum hc,ss_large_recip,
    ssLow_small h hc,ssScale_pos h c,eventually_gt_atTop 1,
    ssPowSmall h hc (b := 0.999995) (by norm_num) 3 (by norm_num : (0:ℝ) < 0.00004)]
    with X hq hsum hrec hlow hs hx hsmall
  have hb (q : ℕ) (hm : q ∈ ssBlock X 0.102 0.289) :
      ssWeight X q * (ssFiber c (ssClean c X) q).card ≤
        ssScale c X * (ssG c q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) +
        (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
    obtain ⟨hp,hw,hy⟩ := ssBlock_mem.mp hm
    obtain ⟨h1,h2⟩ := ssWeight_mem hx hm (by norm_num) le_rfl
    have h3 := hq q hp hw hy (ssFiber c (ssClean c X) q) ssClean_cond
    refine (mul_le_mul_of_nonneg_left h3 h1).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · unfold ssT
      ring
    · rw [← mul_div_assoc _ (1:ℝ),mul_one]
      exact mul_le_of_le_one_left (by positivity) h2
  rw [ssSplit]
  refine le_trans (add_le_add (sum_le_sum hb) hlow) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht := mul_le_mul_of_nonneg_left hsum hs.le
  have hu := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (X:ℝ)^(0.999995:ℝ) by positivity)
  linarith only [hsmall,ht,hu]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

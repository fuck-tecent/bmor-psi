import Conjectures.Goldbach.Ogp12SieveQuarter.SqOmit
import Conjectures.Goldbach.Ogp12SieveShift.SsSSums
import Conjectures.Goldbach.Ogp12SieveQuarter.SqAScale

/- Adapted from Ogp12SieveShift.SsLate with odd factors of (p-1)/4. -/
namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open scoped Classical

lemma sqClean_cond {X q : ℕ} :
    ∀ p ∈ sqFiber (sqClean X) q, p.Prime ∧
      (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ p % 8 = 5 ∧ (q:ℤ) ∣ (p:ℤ)-1 ∧
      ∀ r:ℕ, r.Prime → r ≠ 2 → (r:ℝ)<ssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-1 := by
  intro p hp
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨h2,h3,h4,h5⟩ := sqClean_mem h1
  have hr := (Finset.mem_sdiff.mp h1).1
  have ha := (sqRough_mem.mp hr).1
  have he := sqN_cast ha
  refine ⟨h2,h3,h4,h5,(sqA_mem.mp ha).2.2.2,?_,?_⟩
  · rw [← he]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  · intro r hr' hr2 hl hdiv
    rw [← he] at hdiv
    have hd' : r ∣ 4 * sqN p := by exact_mod_cast hdiv
    rcases hr'.dvd_mul.mp hd' with h|h
    · have htwo : r ∣ 2 := hr'.dvd_of_dvd_pow (show r ∣ 2^2 from h)
      exact hr2 ((Nat.prime_two.dvd_iff_eq hr'.ne_one).mp htwo).symm
    · exact (mem_filter.mp hr).2 r (mem_ssPr.mpr ⟨hr',hl⟩) h

lemma sqLate_single {X q : ℕ} (hx : 1 < X) (hm : q ∈ ssBlock X 0.102 0.289)
    (hbound : (↑(sqFiber (sqClean X) q).card : ℝ) ≤
      (ssScale 1 X / 2) * (ssG 1 q * (1.00030 / (1/2-2/56-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q) :
    ssWeight X q * (sqFiber (sqClean X) q).card ≤
      sqScale X * (ssG 1 q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) +
      (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
  obtain ⟨h1,h2⟩ := ssWeight_mem hx hm (by norm_num) le_rfl
  refine (mul_le_mul_of_nonneg_left hbound h1).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold ssT sqScale
    ring
  · rw [← mul_div_assoc _ (1:ℝ),mul_one]
    exact mul_le_of_le_one_left (by positivity) h2

lemma sqLate (h : SsVolume) (hray : SqARay) :
    ∀ᶠ X : ℕ in atTop,
      sqPenalty X (sqRough X) 0.102 0.289 ≤ 1.2955 * sqScale X := by
  filter_upwards [sqFixed_of_count h hray,ss_large_sum (by decide : (1:ℤ) ≠ 0),ss_large_recip,
    sqLow_small h,sqScale_pos h,eventually_gt_atTop 1,
    sqPowSmall h (b := 0.999995) (by norm_num) 3 (by norm_num : (0:ℝ) < 0.00004)]
    with X hq hsum hrec hlow hs hx hsmall
  have hb (q : ℕ) (hm : q ∈ ssBlock X 0.102 0.289) :
      ssWeight X q * (sqFiber (sqClean X) q).card ≤
        sqScale X * (ssG 1 q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) +
        (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
    obtain ⟨hp,hw,hy⟩ := ssBlock_mem.mp hm
    exact sqLate_single hx hm (hq q hp hw hy (sqFiber (sqClean X) q) sqClean_cond)
  rw [sqSplit]
  refine le_trans (add_le_add (sum_le_sum hb) hlow) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht := mul_le_mul_of_nonneg_left hsum hs.le
  have hu := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (X:ℝ)^(0.999995:ℝ) by positivity)
  linarith only [hsmall,ht,hu]

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux

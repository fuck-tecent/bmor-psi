import Conjectures.Goldbach.Ogp12SieveEven.SePFixed
import Conjectures.Goldbach.Ogp12SieveEven.SePSums
import Conjectures.Goldbach.Ogp12SieveEven.SeOmit

/-!
The switched penalty from Ogp12SieveShift.SsLate for the shift X.
If q divides X, a prime p in its fiber must equal q. This cannot happen
after discarding the small primes p.
-/

namespace Conjectures.Goldbach.Ogp12SieveEven_aux
open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

lemma seClean_cond {X q : ℕ} :
    ∀ p ∈ seFiber X (seClean X) q, p.Prime ∧
      (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
      (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-X ∧
      ∀ r:ℕ, r.Prime → (r:ℝ)<ssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-X := by
  intro p hp
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨h2,h3,h4,h5⟩ := seClean_mem h1
  have hr := (Finset.mem_sdiff.mp h1).1
  have he : (p:ℤ)-X = -(seN X p:ℤ) := by
    rw [seN_cast (seRough_mem.mp hr).1, neg_sub]
  rw [he, Int.dvd_neg, Int.natCast_dvd_natCast]
  refine ⟨h2,h3,h4,h5,hd,?_⟩
  intro r hr' hl
  rw [Int.dvd_neg,Int.natCast_dvd_natCast]
  exact (mem_filter.mp hr).2 r (mem_ssPr.mpr ⟨hr',hl⟩)

lemma seClean_empty {X q : ℕ} (hx : 1 < X) (hq : q.Prime)
    (hy : (q:ℝ) < (X:ℝ)^(0.289:ℝ)) (hd : q ∣ X) :
    seFiber X (seClean X) q = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpr,_,hl,_,hdp,_⟩ := seClean_cond p hp
  have hdiv : q ∣ p := by
    have hdX : (q:ℤ) ∣ (X:ℤ) := by exact_mod_cast hd
    have he := dvd_add hdp hdX
    rw [sub_add_cancel] at he
    exact_mod_cast he
  have heq : p = q := (hpr.dvd_iff_eq hq.ne_one).mp hdiv
  have hlt := hy.trans_le (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hx.le) (by norm_num : (0.289:ℝ) ≤ 0.9999))
  exact (hlt.trans hl).ne (by rw [heq])

lemma seLate_single {X q : ℕ} (hx : 1 < X) (hm : q ∈ ssBlock X 0.102 0.289)
    (hbound : ¬ q ∣ X → (↑(seFiber X (seClean X) q).card : ℝ) ≤
      ssScale X X * (ssG X q * (1.00030 / (1/2-2/56-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q) :
    ssWeight X q * (seFiber X (seClean X) q).card ≤
      ssScale X X * (ssG X q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) +
      (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
  by_cases hd : q ∣ X
  · obtain ⟨hp,_,hy⟩ := ssBlock_mem.mp hm
    have h0 : ssG X q = 0 :=
      seG_zero fun hc => (ssRes_coprime hp _).mp hc (by exact_mod_cast hd)
    rw [seClean_empty hx hp hy hd,h0,card_empty,Nat.cast_zero,mul_zero,zero_mul,mul_zero,zero_add]
    positivity
  obtain ⟨h1,h2⟩ := ssWeight_mem hx hm (by norm_num) le_rfl
  refine (mul_le_mul_of_nonneg_left (hbound hd) h1).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold ssT
    ring
  · rw [← mul_div_assoc _ (1:ℝ),mul_one]
    exact mul_le_of_le_one_left (by positivity) h2

lemma seLate (h : SsVolume) (hray : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X →
      sePenalty X (seRough X) 0.102 0.289 ≤ 1.2955 * ssScale X X := by
  filter_upwards [seFixed h hray,se_large_sum,ss_large_recip,
    seLow_small h,seScale_pos h,eventually_gt_atTop 1,
    sePowSmall h (b := 0.999995) (by norm_num) 3 (by norm_num : (0:ℝ) < 0.00001)]
    with X hq hsum hrec hlow hs hx hsmall
  intro he
  have hb (q : ℕ) (hm : q ∈ ssBlock X 0.102 0.289) :
      ssWeight X q * (seFiber X (seClean X) q).card ≤
        ssScale X X * (ssG X q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) +
        (X:ℝ)^(0.999995:ℝ) * (1/(q:ℝ)) := by
    obtain ⟨hp,hw,hy⟩ := ssBlock_mem.mp hm
    exact seLate_single hx hm fun hd =>
      hq he q hp hd hw hy (seFiber X (seClean X) q) seClean_cond
  rw [seSplit]
  refine le_trans (add_le_add (sum_le_sum hb) hlow) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht := mul_le_mul_of_nonneg_left hsum hs.le
  have hu := mul_le_mul_of_nonneg_left hrec (show 0 ≤ (X:ℝ)^(0.999995:ℝ) by positivity)
  linarith only [hsmall,ht,hu]

end
end Conjectures.Goldbach.Ogp12SieveEven_aux

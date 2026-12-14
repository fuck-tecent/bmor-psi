import Conjectures.Goldbach.Ogp12SieveShift.SsRough
import Conjectures.Goldbach.Ogp12SieveShift.SsSPrimeSum

namespace Conjectures.Goldbach.Anon12Factor_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology
noncomputable section

def afInt (η b : ℝ) := Real.log ((1/2-η)/(1/2-b))

theorem afSum {c : ℤ} (hc : c ≠ 0) {η b ε : ℝ} (hη : 0.1 ≤ η)
    (hηb : η < b) (hb : b < 0.4) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X η b, ssG c q *
      (ssT X q / (1/2 - ssT X q))) ≤ afInt η b + ε := by
  let f := fun t : ℝ => t / (1/2 - t)
  have ha : 0 < η := by linarith
  have hpos (t : ℝ) (ht : t ∈ Set.Icc η b) : 0 < 1/2 - t := by linarith only [ht.2,hb]
  have hf : ContinuousOn f (Set.Icc η b) :=
    continuousOn_id.div (show ContinuousOn (fun t : ℝ => 1/2-t) (Set.Icc η b) by fun_prop)
      (fun t ht => (hpos t ht).ne')
  have hd (t : ℝ) (ht : t ∈ Set.uIcc η b) :
      HasDerivAt (fun x : ℝ => -Real.log (1/2-x)) (f t / t) t := by
    rw [Set.uIcc_of_le hηb.le] at ht
    have ht0 := (ha.trans_le ht.1).ne'
    have h := (((hasDerivAt_id' t).const_sub (1/2)).log (hpos t ht).ne').neg
    convert h using 1
    unfold f
    field_simp
  have hi : (∫ t in η..b, f t / t) = afInt η b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ss_cont_int ha hηb hf), afInt,
      Real.log_div (hpos η (Set.left_mem_Icc.mpr hηb.le)).ne'
        (hpos b (Set.right_mem_Icc.mpr hηb.le)).ne']
    ring
  have h := ss_prime_sum ha hηb f hf hc
  rw [hi] at h
  exact (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).mono fun _ h => h.le

theorem afChoose {c : ℝ} (hc : c < 1/2-(3/8)*Real.exp (-7/8)) :
    ∃ η b ε : ℝ, 0.1 ≤ η ∧ η < 1/8 ∧ η < b ∧ c < b ∧ b < 0.4 ∧ 0 < ε ∧ ε < 0.01 ∧
      η+(1+ε)*(afInt η b + ε)+10*ε < 1 := by
  have hh : (1/8 : ℝ) < 1/2-(3/8)*Real.exp (-7/8) := by
    have hp : Real.exp (-7/8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have h3 : (1/3:ℝ) < Real.exp (-7/8) := by
    rw [neg_div, Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos _)]
    exact (Real.exp_lt_exp.mpr (by norm_num : (7/8:ℝ) < 1)).trans Real.exp_one_lt_three
  obtain ⟨b, hcb, hb⟩ := exists_between (show max c (1/8) <
      min (1/2-(3/8)*Real.exp (-7/8)) 0.4 from
    max_lt (lt_min hc (by linarith only [hc,h3]))
      (lt_min hh (by norm_num)))
  have hlow := (max_lt_iff.mp hcb).2
  have hb1 := (lt_min_iff.mp hb).1
  have hb2 := (lt_min_iff.mp hb).2
  have hbpos : 0 < 1/2-b := by linarith
  have hi : afInt (1/8) b < 7/8 := by
    apply (Real.log_lt_iff_lt_exp (div_pos (by norm_num) hbpos)).mpr
    rw [div_lt_iff₀ hbpos]
    have hm := mul_lt_mul_of_pos_left
      (show 3/8*Real.exp (-7/8) < 1/2-b by linarith only [hb1]) (Real.exp_pos (7/8))
    rw [mul_left_comm, ← Real.exp_add, show (7/8 : ℝ)+ -7/8 = 0 by norm_num,
      Real.exp_zero, mul_one] at hm
    linarith only [hm]
  let H := fun e : ℝ => (1/8 - e)+(1+e)*(afInt (1/8 - e) b + e)+10*e
  have hH : ContinuousAt H 0 := by
    have hi : ContinuousAt (fun e : ℝ => afInt (1/8-e) b) 0 := by
      exact (show ContinuousAt (fun e : ℝ => (1/2-(1/8-e))/(1/2-b)) 0 by
        fun_prop).log (div_pos (by norm_num) hbpos).ne'
    unfold H
    fun_prop
  have h0 : H 0 < 1 := by
    unfold H
    rw [sub_zero]
    linarith only [hi]
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, H e < 1 :=
    (hH.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hep : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hel : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 0.01 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 0.01)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, h1, he₀, he₁⟩ := (he.and (hep.and hel)).exists
  exact ⟨1/8-e, b, e, by linarith, by linarith, by linarith, (max_lt_iff.mp hcb).1,
    hb2, he₀, he₁, h1⟩

end
end Conjectures.Goldbach.Anon12Factor_aux

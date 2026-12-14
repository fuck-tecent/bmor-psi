import Conjectures.Tfc.Tf081.Data

/- Adapted from Tf082SmoothTests.GroundProfile. The interaction scales
with k e², whereas the two moment errors initially scale with e². -/
open MeasureTheory Metric Set Function Filter Topology Real TF082Q
noncomputable section
namespace TF081

private theorem log_identity {i a b k e u v s : ℝ}
    (hi : 0 < i) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (he : 0 < e) (hs : 0 < s) :
    Real.log (i / (a^u * b^v)) / (k*e^2) =
      Real.log i / (k*e^2) -
        (u * (Real.log a / (-e)^2) + v * (Real.log b / (s*e)^2 * s^2))/k := by
  rw [Real.log_div hi.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ha,Real.log_rpow hb]
  field_simp

theorem limits_exponents {k e s : ℕ → ℝ} {t r : ℝ}
    (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t) :
    Tendsto (fun j => ea (k j) (e j) (s j)) atTop (𝓝 (t/(1+t))) ∧
    Tendsto (fun j => eb (k j) (e j) (s j)) atTop (𝓝 (1/(1+t))) := by
  have h := hs.const_add 1
  have hp := h.const_mul 3
  have hd : 1+t ≠ 0 := by positivity
  have hd' : 3*(1+t) ≠ 0 := by positivity
  constructor
  · simpa [ea] using ((hs.div h hd).add
      ((hk.mul ((he.const_mul 2).add (hs.mul (he.pow 2)))).div hp hd'))
  · simpa [eb] using (((tendsto_const_nhds (x := (1:ℝ))).div h hd).add
      ((hk.mul ((he.const_mul (-2)).add (he.pow 2))).div hp hd'))

theorem test_quotient {k e s : ℕ → ℝ} {r t : ℝ}
    (hk : Tendsto k atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t)
    (hkp : ∀ j, 1/2 ≤ k j) (hep : ∀ j, 0 < e j) {f : X → ℝ}
    (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hA : area f = 1) (hE : Ent f = 0) :
    (∀ᶠ j in atTop, 0 < quotient (k j) (e j) (s j) f) ∧
    Tendsto (fun j => Real.log (quotient (k j) (e j) (s j) f) / (k j * (e j)^2))
      atTop (𝓝 (F (t/r) f)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (ge_of_tendsto' hk hkp)
  have hk0 j : 0 < k j := lt_of_lt_of_le (by norm_num) (hkp j)
  have hp := hs.eventually_const_lt ht
  have hn : Tendsto (fun j => -(e j)) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [neg_zero] using he.neg
    · exact .of_forall fun j => neg_ne_zero.mpr (hep j).ne'
  have hq : Tendsto (fun j => s j * e j) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [mul_zero] using hs.mul he
    · filter_upwards [hp] with j hj using (mul_pos hj (hep j)).ne'
  have ha : Tendsto (fun j => k j*(e j)^2) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hk.mul (he.pow 2)
    · exact .of_forall fun j => mul_pos (hk0 j) (pow_pos (hep j) 2)
  obtain ⟨hi,hi'⟩ := interaction_log_limit hd hc hA
  obtain ⟨hm,hm'⟩ := moment_log_limit hd.continuous hc hA hE
  obtain ⟨hu,hv⟩ := limits_exponents hk he hs ht
  have hpos := (hi.comp ha).eventually_const_lt zero_lt_one
  have hnpos := (hm.comp hn).eventually_const_lt zero_lt_one
  have hqpos := (hm.comp hq).eventually_const_lt zero_lt_one
  have defq (j : ℕ) : quotient (k j) (e j) (s j) f =
      interact (k j*(e j)^2) f /
        ((moment 0 f (-e j))^(ea (k j) (e j) (s j)) *
        (moment 0 f (s j * e j))^(eb (k j) (e j) (s j))) := by
    rw [quotient,moment_eq,moment_eq,sub_eq_add_neg]
  constructor
  · filter_upwards [hpos,hnpos,hqpos] with j hi₁ hi₂ hi₃
    rw [defq]
    exact div_pos hi₁ (mul_pos (Real.rpow_pos_of_pos hi₂ _) (Real.rpow_pos_of_pos hi₃ _))
  · have hu' := hu.mul (hm'.comp hn)
    have hv' := hv.mul ((hm'.comp hq).mul (hs.pow 2))
    have hr := (hi'.comp ha).sub ((hu'.add hv').div hk hr0.ne')
    have hval : J f - (t/(1+t) * (M f/2) + 1/(1+t) * (M f/2 * t^2))/r = F (t/r) f := by
      unfold F
      have ht' : 0 < 1+t := by positivity
      field_simp
    rw [hval] at hr
    apply hr.congr'
    filter_upwards [hp,hpos,hnpos,hqpos] with j hj hi₁ hi₂ hi₃
    rw [defq]
    exact (log_identity hi₁ hi₂ hi₃ (hk0 j) (hep j) hj).symm

end TF081

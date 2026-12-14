import Conjectures.Goldbach.Ogp05Divisor.AdAHigh
import Conjectures.Goldbach.Ogp05Divisor.AdALow

open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical
noncomputable section
namespace Dv05Aux
namespace Repel

lemma chord_lower {u : ℝ} (hu : |u| ≤ π) :
    |u|/2 ≤ ‖phase u - 1‖ := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
  have hv : |u/2| ≤ π/2 := by rw [abs_div,Nat.abs_ofNat]; gcongr
  have he : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hi := (mul_le_mul_of_nonneg_right he (abs_nonneg (u/2))).trans (Real.mul_abs_le_abs_sin hv)
  rw [abs_div,Nat.abs_ofNat] at hi
  linarith

lemma gap_lower {L u : ℝ} (hl : 1 ≤ log L) (hl' : 4 * log L ≤ L)
    (hu : |u| ≤ π) (hs : (log L)^(-3/8:ℝ) ≤ |u|) :
    1/L ≤ gap u ∧ (log L)^(1/4:ℝ) ≤ 4*gap u * log L := by
  have hL : 0 < L := by linarith
  have hV : 0 < log L := by linarith
  have hv : (log L)^(1/4:ℝ) ≤ 4*gap u * log L := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hs
      (by norm_num : (0:ℝ) ≤ 2)).trans (chord_lower hu)) 2
    rw [div_pow,← Real.rpow_mul_natCast hV.le] at h
    have ht := mul_le_mul_of_nonneg_right h hV.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hV.ne',
      show (-3/8:ℝ) * ↑(2:ℕ) + 1 = 1/4 by norm_num] at ht
    unfold gap
    linarith
  refine ⟨(div_le_iff₀ hL).mpr ?_,hv⟩
  have hq := (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4)).trans hv
  linarith only [hq,mul_le_mul_of_nonneg_left hl' (show 0 ≤ gap u by unfold gap;positivity)]

lemma eventually_gap : ∀ᶠ X : ℝ in atTop, 4 * log (log X) ≤ log X := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hb hl
  simp only [Real.rpow_one,Real.norm_of_nonneg (log_nonneg hl),
    Real.norm_of_nonneg (zero_le_one.trans hl)] at hb
  linarith

end Repel
open Repel

theorem distance :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      (V X)^(-3/8:ℝ) ≤ |u| →
      c * V X ^ (1/4:ℝ) ≤ D X (log X) X X (F u) 0 := by
  refine ⟨1/10^50,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually Repel.big,ht.eventually Repel.low,
    ht.eventually eventually_gap, (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually
      (eventually_ge_atTop 1)] with X hbig hlow hl' hl u hu hs
  have hx0 : 0 ≤ (X:ℝ) := by positivity
  change 1 ≤ log (log X) at hl
  obtain ⟨hg,hg'⟩ := gap_lower hl hl' hu hs
  unfold V
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa using (show 1 ≤ log X by linarith),by simp [hx0],by simp [hx0],
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht',hper,hmul,hvan,hunit,rfl⟩
  have h : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hf : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hf⟩ := hf
    have hn := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [hlow q χ t u hg h hq₂ hf,hg',hn]
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hl
      (by norm_num : (1:ℝ)/4 ≤ 1)) (by positivity)) (hbig q χ m t u h hq₂ hm ht' hf)

end Dv05Aux

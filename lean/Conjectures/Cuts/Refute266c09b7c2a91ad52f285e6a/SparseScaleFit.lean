import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CofinalCutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
namespace SignedArcs

theorem eventual_cofactor_scale_fit (b : ℝ) (hb : 0<b) :
    ∀ᶠ X : ℝ in atTop, ∀ K M : ℝ, ∀ l : ℕ,
      Real.exp ((Real.log X)^(1/5:ℝ)/2)≤K →
      K≤Real.exp ((Real.log X)^(1/5:ℝ)) →
      0<M → M≤Real.exp ((Real.log X)^(3/20:ℝ)/4) →
      (9/20:ℝ)*(X/M)<l →
      M≤K^(1/10:ℝ) ∧ K<(l:ℝ) ∧
      (b+1)*(Real.log X)^(1/10:ℝ)≤((l-1:ℕ):ℝ) := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp Real.tendsto_log_atTop
  have hq := eventually_stretched_exp_lt_power (3/20) (1/4) (1/4) 1
    (by norm_num) (by norm_num) (by norm_num)
  have hKsmall := eventually_stretched_exp_lt_power (1/5) 1 (1/2) 1
    (by norm_num) (by norm_num) (by norm_num)
  have hLogsmall := Real.tendsto_log_atTop.eventually
    (eventual_power_le_stretched_exp (1/10) 1 (1/4) (b+1)
      (by norm_num) (by norm_num) (by linarith))
  have hxL := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hg.eventually_ge_atTop 5,hq,hKsmall,hLogsmall,hxL] with
    X hX hL hg hq hKsmall hLogsmall hxL K M l hKlo hKhi hM0 hM ht
  have hX0 : 0<X := by linarith
  let L := Real.log X
  have hL0 : 0<L := by dsimp [L]; linarith
  change 5≤L^(1/20:ℝ) at hg
  have hlogK : L^(3/20:ℝ)/4≤(1/20:ℝ)*L^(1/5:ℝ) := by
    have ht₁ := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hL0.le (3/20:ℝ))
    rw [← Real.rpow_add hL0,show (1/20:ℝ)+3/20=1/5 by norm_num] at ht₁
    linarith only [ht₁]
  have hrpow := Real.rpow_le_rpow (Real.exp_pos _).le hKlo (by norm_num : (0:ℝ)≤1/10)
  rw [← Real.exp_mul] at hrpow
  have hMb : M≤K^(1/10:ℝ) := hM.trans ((Real.exp_le_exp.mpr hlogK).trans (by
    convert hrpow using 2
    ring))
  have hMs : M≤X^(1/4:ℝ) := hM.trans (by simpa only [one_mul,div_eq_mul_inv,mul_comm] using hq.le)
  have hxl : (9/20:ℝ)*X^(3/4:ℝ)<l := by
    have hratio : X^(3/4:ℝ)≤X/M := by
      rw [show X^(3/4:ℝ)=X/X^(1/4:ℝ) by
        have h := Real.rpow_sub hX0 (1:ℝ) (1/4:ℝ)
        rwa [Real.rpow_one,show (1:ℝ)-1/4=3/4 by norm_num] at h]
      exact div_le_div_of_nonneg_left hX0.le hM0 hMs
    exact (mul_le_mul_of_nonneg_left hratio (by norm_num : (0:ℝ)≤9/20)).trans_lt ht
  have hh : X^(1/2:ℝ)<l := by
    have h := mul_le_mul_of_nonneg_right hxL (Real.rpow_nonneg hX0.le (1/2:ℝ))
    rw [← Real.rpow_add hX0,show (1/4:ℝ)+1/2=3/4 by norm_num] at h
    exact (show X^(1/2:ℝ)≤(9/20:ℝ)*X^(3/4:ℝ) by
      nlinarith only [h,Real.rpow_nonneg hX0.le (1/2:ℝ)]).trans_lt hxl
  have hKsmall' : K<X^(1/2:ℝ) := hKhi.trans_lt (by simpa using hKsmall)
  have hll : 1≤l := by
    have hlr : (0:ℝ)<l := (Real.rpow_pos_of_pos hX0 _).trans hh
    exact_mod_cast hlr
  have hLog' : (b+1)*L^(1/10:ℝ)<X^(1/4:ℝ) := by
    simpa only [Real.rpow_one,Real.rpow_def_of_pos hX0,L,mul_comm] using hLogsmall
  have hsub : X^(1/4:ℝ)+1≤X^(1/2:ℝ) := by
    have hs : (X^(1/4:ℝ))^2=X^(1/2:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hX0.le]; norm_num
    rw [← hs]
    nlinarith only [hxL,mul_nonneg (show 0≤X^(1/4:ℝ)-4 by linarith) (Real.rpow_nonneg hX0.le (1/4:ℝ))]
  refine ⟨hMb,hKsmall'.trans hh,?_⟩
  rw [Nat.cast_sub hll,Nat.cast_one]
  linarith only [hLog',hsub,hh]

end SignedArcs

namespace SignedArcs
theorem eventual_count_fits_cofinal_K :
    ∀ᶠ X : ℝ in atTop, ∀ K C : ℝ,
      Real.exp ((Real.log X)^(1/5:ℝ)/2)≤K →
      X/Real.exp ((Real.log X)^(3/20:ℝ)/2)<C →
      X/K^(1/10:ℝ)<C := by
  have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop 10
  filter_upwards [hg,eventually_ge_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X hg hX hL K C hK hc
  let L := Real.log X
  change 10≤L^(1/20:ℝ) at hg
  have ht := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hL.le (3/20:ℝ))
  rw [← Real.rpow_add hL,show (1/20:ℝ)+3/20=1/5 by norm_num] at ht
  have hR := Real.rpow_le_rpow (Real.exp_pos _).le hK (by norm_num : (0:ℝ)≤1/10)
  rw [← Real.exp_mul] at hR
  have hden : Real.exp (L^(3/20:ℝ)/2)≤K^(1/10:ℝ) := by
    apply le_trans (Real.exp_le_exp.mpr _) hR
    change L^(3/20:ℝ)/2≤L^(1/5:ℝ)/2*(1/10:ℝ)
    linarith only [ht]
  exact (div_le_div_of_nonneg_left hX (Real.exp_pos _) hden).trans_lt hc

end SignedArcs

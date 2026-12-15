import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealAll
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity

section

/-! Identify the two systems of delay equations. We use WuChen's
normalization, and the exact difference identity of ChenProgressions. -/

open Filter MeasureTheory Set BuchstabSwitching
open WuChen.Ideal
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section
namespace Compressed.Gap
variable {x y s a b : ℝ}

private lemma agree (n : ℕ) {s : ℝ} (hs : 1 ≤ s) (hu : s ≤ (n:ℝ)+2) :
    upper s = buchstabF suzukiLowerSieveAmplitude s ∧
    (2 ≤ s → suzukiContinuousLowerFactor s = buchstabf suzukiLowerSieveAmplitude s) := by
  have hp : 0 < s := by linarith
  induction n generalizing s with
  | zero =>
    have h₂ : s ≤ 2 := by simpa using hu
    constructor
    · rw [buchstabF_on_zero_three suzukiLowerSieveAmplitude hp (by linarith),upper,ite_eq_left (by linarith)]
    · intro hh
      have he := lower_integral hh
      rw [le_antisymm h₂ hh,intervalIntegral.integral_same] at he
      rw [buchstabf_le_two suzukiLowerSieveAmplitude h₂,le_antisymm h₂ hh]
      linarith
  | succ n ih =>
    push_cast at hu
    constructor
    · rcases le_total s 3 with h|h
      · rw [buchstabF_on_zero_three suzukiLowerSieveAmplitude hp h,upper,ite_eq_left h]
      have hu' := upper_integral hp
      rw [max_eq_right h] at hu'
      have hF := buchstabF_integral_eq suzukiLowerSieveAmplitude (by norm_num : (2:ℝ)≤3) h
      rw [buchstabF_on_zero_three suzukiLowerSieveAmplitude (by norm_num : (0:ℝ)<3) le_rfl] at hF
      have hsub : (∫ t in (3:ℝ)..s, suzukiContinuousLowerFactor (t-1)) =
          ∫ t in (3:ℝ)..s, buchstabf suzukiLowerSieveAmplitude (t-1) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le h] at ht
        exact (ih (s:=t-1) (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])).2
          (by linarith [ht.1])
      apply mul_left_cancel₀ hp.ne'
      linarith only [hu',hF,hsub]
    · intro h
      have hF := buchstabf_integral_eq_from_two suzukiLowerSieveAmplitude h
      rw [buchstabf_le_two suzukiLowerSieveAmplitude le_rfl,mul_zero,sub_zero] at hF
      apply mul_left_cancel₀ hp.ne'
      rw [lower_integral h,hF]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h] at ht
      exact (ih (s:=t-1) (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])).1

lemma lower_price {z R : ℝ} (hz : 0 < z) (hr : 2*z ≤ R) :
    minus R z = -(4/z * buchstabf 1 (R/z)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (R/z)
  have hR := (le_div_iff₀ hz).mpr hr
  rw [minus,(agree n (by linarith : 1 ≤ R/z) (by linarith)).2 hR,
    buchstabf_smul]
  field_simp [amp_pos.ne']

def rho (s : ℝ) := s * buchstabDiff 1 s

theorem rho_cont : ContinuousOn rho (Ioi 0) :=
  continuousOn_id.mul ((buchstabF_continuousOn 1).sub (buchstabf_continuousOn 1))

lemma rho_int (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable rho volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact rho_cont.mono fun _ h => ha.trans_le h.1

lemma rho_anti (hx : 2 ≤ x) (hxy : x ≤ y) : rho y ≤ rho x := by
  apply sub_nonpos.mp
  rw [rho,rho,buchstabDiff_integral_eq 1 hx hxy]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hxy fun t ht =>
    sub_nonneg.mpr (buchstabf_lt_buchstabF zero_lt_one (by linarith [ht.1])).le)

lemma diff_anti (hx : 0 < x) (hxy : x ≤ y) : buchstabDiff 1 y ≤ buchstabDiff 1 x :=
  sub_le_sub (buchstabF_antitoneOn zero_lt_one hx (hx.trans_le hxy) hxy)
    (buchstabf_monotoneOn zero_lt_one hx (hx.trans_le hxy) hxy)

end Compressed.Gap

end
end

section

/-! A trapezoidal majorant for the weighted difference. -/

open Filter MeasureTheory Set BuchstabSwitching
open WuChen.Ideal
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section
namespace Compressed.Gap
variable {x y s a b : ℝ}

def f (t : ℝ) := buchstabDiff 1 (t - 1)

lemma cont : ContinuousOn f (Ioi 1) :=
  ((buchstabF_continuousOn 1).sub (buchstabf_continuousOn 1)).comp
    (continuousOn_id.sub continuousOn_const) fun t h => show 0 < t - 1 from sub_pos.mpr h

lemma paired (ha : 2 ≤ a) (hx : a ≤ x) (hxb : x ≤ b) :
    rho x + rho (a+b-x) ≤ rho a + rho b := by
  let d := b-x
  have hd : 0 ≤ d := sub_nonneg.mpr hxb
  have hf : IntervalIntegrable f volume a x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact cont.mono fun t h => show 1 < t from by linarith [h.1]
  have hg : IntervalIntegrable (fun t => f (t+d)) volume a x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact cont.comp (continuousOn_id.add continuousOn_const)
      fun t h => show 1 < t + d from by linarith [h.1]
  have hle : (∫ t in a..x, f (t+d)) ≤ ∫ t in a..x, f t := by
    refine intervalIntegral.integral_mono_on hx hg hf fun t ht => ?_
    exact diff_anti (by linarith [ht.1] : 0 < t-1) (by linarith : t-1 ≤ t+d-1)
  rw [intervalIntegral.integral_comp_add_right,show a+d = a+b-x by unfold d;ring,
    show x+d = b by unfold d;ring] at hle
  have h₁ := buchstabDiff_integral_eq 1 ha hx
  have h₂ := buchstabDiff_integral_eq 1
    (by linarith : 2 ≤ a+b-x) (by linarith : a+b-x ≤ b)
  unfold f at hle
  unfold rho
  linarith only [h₁,h₂,hle]

lemma trap (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, rho t) ≤ (b-a)/2 * (rho a+rho b) := by
  have hf := rho_int (by linarith : 0 < a) hab
  have hg : IntervalIntegrable (fun t => rho (a+b-t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact rho_cont.comp (continuousOn_const.sub continuousOn_id)
      fun t h => show 0 < a+b-t from by linarith [h.2]
  have hle : (∫ t in a..b, rho t + rho (a+b-t)) ≤ ∫ _t in a..b, (rho a + rho b) :=
    intervalIntegral.integral_mono_on hab (hf.add hg) intervalIntegrable_const fun _ ht =>
      paired ha ht.1 ht.2
  rw [intervalIntegral.integral_add hf hg,
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

lemma sixth (hx : 2 ≤ x) :
    (12*x-1) * rho (x+1) ≤ rho x + 2 * (rho (x+1/6) + rho (x+2/6) +
      rho (x+3/6) + rho (x+4/6) + rho (x+5/6)) := by
  have hu : 0 < x := by linarith
  have hstep (a b : ℝ) (h₁ : x ≤ a) (h₂ : b-a = 1/6) :
      (∫ t in x..b, rho t) ≤ (∫ t in x..a, rho t) + (1/6)/2 * (rho a+rho b) := by
    have hab : a ≤ b := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (rho_int hu h₁)
      (rho_int (hu.trans_le h₁) hab)]
    exact add_le_add_right ((trap (hx.trans h₁) hab).trans_eq (by rw [h₂])) _
  have hh : x * rho (x+1) = ∫ t in x..x+1, rho t := by
    simpa only [add_sub_cancel_right,rho] using
      buchstabDiff_self_integral 1 (by linarith : 2 ≤ x+1)
  linarith only [hh,intervalIntegral.integral_same (f:=rho) (a:=x) (μ:=volume),
    hstep x (x+1/6) le_rfl (by ring),hstep (x+1/6) (x+2/6) (by linarith) (by ring),
    hstep (x+2/6) (x+3/6) (by linarith) (by ring),hstep (x+3/6) (x+4/6) (by linarith) (by ring),
    hstep (x+4/6) (x+5/6) (by linarith) (by ring),hstep (x+5/6) (x+1) (by linarith) (by ring)]

end Compressed.Gap

end
end

section

/-! Explicit bound for the change in the initial level. -/

open Filter MeasureTheory Set BuchstabSwitching
open WuChen.Ideal
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section
namespace Compressed.Gap
variable {x y s a b : ℝ}

lemma first (j : ℕ) (hs : 2 ≤ s) (hu : s ≤ 3) (hp : (2:ℝ)^j ≤ (s-1)^6) :
    rho s ≤ 1 - 0.693*j/6 := by
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at h
  have hl : 0.693*j ≤ 6*Real.log (s-1) :=
    by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] : 0.693 ≤ Real.log 2)
        (Nat.cast_nonneg j)).trans h
  have hs' : 0 < s := by linarith
  rw [rho,buchstabDiff,buchstabF_on_zero_three _ hs' hu,
    buchstabf_eq_on_2_4 _ hs (by linarith),mul_sub,mul_div_cancel₀ _ hs'.ne',
    mul_div_cancel₀ _ hs'.ne']
  linarith

set_option maxHeartbeats 1600000 in
lemma gap37 : rho (37/6) ≤ 0.000249 := by
  have h0 := first 0 (by norm_num : (2:ℝ) ≤ 12/6) (by norm_num) (by norm_num)
  norm_num at h0
  have h1 := first 1 (by norm_num : (2:ℝ) ≤ 13/6) (by norm_num) (by norm_num)
  norm_num at h1
  have h2 := first 2 (by norm_num : (2:ℝ) ≤ 14/6) (by norm_num) (by norm_num)
  norm_num at h2
  have h3 := first 3 (by norm_num : (2:ℝ) ≤ 15/6) (by norm_num) (by norm_num)
  norm_num at h3
  have h4 := first 4 (by norm_num : (2:ℝ) ≤ 16/6) (by norm_num) (by norm_num)
  norm_num at h4
  have h5 := first 5 (by norm_num : (2:ℝ) ≤ 17/6) (by norm_num) (by norm_num)
  norm_num at h5
  have h6 := first 6 (by norm_num : (2:ℝ) ≤ 18/6) (by norm_num) (by norm_num)
  norm_num at h6
  have h7 : rho (19/6) ≤ 0.2505800002 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 13/6)
    norm_num at h ⊢
    linarith only [h,h6,h5,h4,h3,h2,h1]
  norm_num at h7
  have h8 : rho (20/6) ≤ 0.1893392594 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 14/6)
    norm_num at h ⊢
    linarith only [h,h7,h6,h5,h4,h3,h2]
  norm_num at h8
  have h9 : rho (21/6) ≤ 0.1402875353 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 15/6)
    norm_num at h ⊢
    linarith only [h,h8,h7,h6,h5,h4,h3]
  norm_num at h9
  have h10 : rho (22/6) ≤ 0.1018520514 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 16/6)
    norm_num at h ⊢
    linarith only [h,h9,h8,h7,h6,h5,h4]
  norm_num at h10
  have h11 : rho (23/6) ≤ 0.0727459908 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 17/6)
    norm_num at h ⊢
    linarith only [h,h10,h9,h8,h7,h6,h5]
  norm_num at h11
  have h12 : rho (24/6) ≤ 0.0519031337 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 18/6)
    norm_num at h ⊢
    linarith only [h,h11,h10,h9,h8,h7,h6]
  norm_num at h12
  have h13 : rho (25/6) ≤ 0.0368334040 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 19/6)
    norm_num at h ⊢
    linarith only [h,h12,h11,h10,h9,h8,h7]
  norm_num at h13
  have h14 : rho (26/6) ≤ 0.0255534230 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 20/6)
    norm_num at h ⊢
    linarith only [h,h13,h12,h11,h10,h9,h8]
  norm_num at h14
  have h15 : rho (27/6) ≤ 0.0175137451 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 21/6)
    norm_num at h ⊢
    linarith only [h,h14,h13,h12,h11,h10,h9]
  norm_num at h15
  have h16 : rho (28/6) ≤ 0.0118825919 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 22/6)
    norm_num at h ⊢
    linarith only [h,h15,h14,h13,h12,h11,h10]
  norm_num at h16
  have h17 : rho (29/6) ≤ 0.0080026354 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 23/6)
    norm_num at h ⊢
    linarith only [h,h16,h15,h14,h13,h12,h11]
  norm_num at h17
  have h18 : rho (30/6) ≤ 0.0053505264 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 24/6)
    norm_num at h ⊢
    linarith only [h,h17,h16,h15,h14,h13,h12]
  norm_num at h18
  have h19 : rho (31/6) ≤ 0.0035395766 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 25/6)
    norm_num at h ⊢
    linarith only [h,h18,h17,h16,h15,h14,h13]
  norm_num at h19
  have h20 : rho (32/6) ≤ 0.0023163055 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 26/6)
    norm_num at h ⊢
    linarith only [h,h19,h18,h17,h16,h15,h14]
  norm_num at h20
  have h21 : rho (33/6) ≤ 0.0015037174 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 27/6)
    norm_num at h ⊢
    linarith only [h,h20,h19,h18,h17,h16,h15]
  norm_num at h21
  have h22 : rho (34/6) ≤ 0.0009692386 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 28/6)
    norm_num at h ⊢
    linarith only [h,h21,h20,h19,h18,h17,h16]
  norm_num at h22
  have h23 : rho (35/6) ≤ 0.0006203750 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 29/6)
    norm_num at h ⊢
    linarith only [h,h22,h21,h20,h19,h18,h17]
  norm_num at h23
  have h24 : rho (36/6) ≤ 0.0003940502 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 30/6)
    norm_num at h ⊢
    linarith only [h,h23,h22,h21,h20,h19,h18]
  norm_num at h24
  have h25 : rho (37/6) ≤ 0.0002483108 := by
    have h := sixth (by norm_num : (2:ℝ) ≤ 31/6)
    norm_num at h ⊢
    linarith only [h,h24,h23,h22,h21,h20,h19]
  exact h25.trans (by norm_num)

lemma root :
    minus 0.4949 0.0801 ≤ minus 0.62459 0.0801 + 0.00202 := by
  let x := (0.4949:ℝ)/0.0801
  let y := (0.62459:ℝ)/0.0801
  have h : rho x ≤ 0.000249 := (rho_anti
    (by norm_num : (2:ℝ)≤37/6) (by norm_num [x])).trans gap37
  have h' : buchstabf 1 y ≤ buchstabF 1 x :=
    (buchstabf_lt_buchstabF zero_lt_one (by norm_num [y] : 0 < y)).le.trans
      (buchstabF_antitoneOn_one zero_lt_one (by norm_num [x]) (by norm_num [y])
      (by norm_num [x,y]))
  rw [lower_price (by norm_num) (by norm_num),lower_price (by norm_num) (by norm_num)]
  unfold rho buchstabDiff x at h
  unfold x y at h'
  linarith only [h,h']

end Compressed.Gap

end
end

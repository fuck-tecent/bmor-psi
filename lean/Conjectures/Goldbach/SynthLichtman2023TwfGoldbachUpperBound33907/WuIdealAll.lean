import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealTelescope

-- Source WuIdealRegular
/-
Apache-2.0. Wu and Chen upper sieve estimates.
Based on RoughFifthMass and PortWangSieveS2SecondCutoffBaseLower.Integral
in the Goldbach community library. The Suzuki layers there credit
subfish-zhou/goldbach-lean and Nous Research.
-/

noncomputable section
namespace WuChen.Ideal

open MeasureTheory Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem upper_pos {s : ℝ} (hs : 0 < s) : 0 < upper s := by
  rcases le_or_gt s 3 with h | h
  · rw [upper, ite_eq_left h]
    exact div_pos amp_pos hs
  rw [upper_eq (by linarith), suzukiContinuousUpperFactor]
  exact add_pos_of_pos_of_nonneg one_pos
    (tsum_nonneg (suzukiLayer_one_two_odd_nonneg (s := s) (by linarith)))

theorem plus_pos {R z : ℝ} (hR : 0 < R) (hz : 0 < z) : 0 < plus R z := by
  rw [plus_as_upper hR hz]
  exact mul_pos (div_pos (div_pos (by norm_num) amp_pos) hz) (upper_pos (div_pos hR hz))

theorem plus_third {R : ℝ} : plus R (R / 3) = 4 / R :=
  plus_small (by linarith)

theorem minus_half {R : ℝ} (hR : 0 < R) : minus R (R / 2) = 0 := by
  rw [minus_first (by linarith) (by linarith) (by linarith),
    show (R - R/2) / (R/2) = 1 by field_simp; ring, Real.log_one]
  ring

theorem lower_integral {s : ℝ} (hs : 2 ≤ s) :
    s * suzukiContinuousLowerFactor s = ∫ t in (2 : ℝ)..s, upper (t - 1) := by
  have h0 : suzukiContinuousLowerFactor 2 = 0 := by
    unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
    rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract le_rfl (by norm_num),
      suzukiLowerSieveFactorFirstInterval_eq_log le_rfl (by norm_num)]
    norm_num
  have hd := lower_weighted_sub (x := 2) le_rfl hs
  rw [h0] at hd
  linarith only [hd]

theorem lower_nonneg {s : ℝ} (hs : 2 ≤ s) : 0 ≤ suzukiContinuousLowerFactor s := by
  apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < s)
  rw [lower_integral hs]
  exact intervalIntegral.integral_nonneg hs (fun _ ht => (upper_pos (by linarith [ht.1])).le)

theorem minus_nonpos {R z : ℝ} (hz : 0 < z) (h₂ : 2*z ≤ R) : minus R z ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (div_nonneg (div_nonneg (by norm_num) amp_pos.le) hz.le)
    (lower_nonneg ((le_div_iff₀ hz).mpr h₂)))

private theorem primitive {a : ℝ} {f : ℝ → ℝ}
    (hi : ∀ b, a ≤ b → IntervalIntegrable f volume a b) :
    ContinuousOn (fun s => ∫ t in a..s, f t) (Set.Ici a) := by
  intro x hx
  have hx' : a ≤ x := hx
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hi (x+1) (by linarith)) Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by linarith : a ≤ x + 1)] at h
  apply (h x ⟨hx', by linarith⟩).mono_of_mem_nhdsWithin
  exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith : x < x + 1)))) (by
      intro y hy
      exact ⟨hy.1, hy.2⟩)

theorem lower_continuous : ContinuousOn suzukiContinuousLowerFactor (Set.Ici 2) := by
  have hi : ∀ b : ℝ, 2 ≤ b → IntervalIntegrable (fun t => upper (t - 1)) volume 2 b := by
    intro b hb
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    intro x hx y _ hxy
    exact upper_antitone (by linarith [hx.1]) (by linarith)
  have h := (primitive hi).div continuousOn_id (by
    intro s hs
    change 2 ≤ s at hs
    exact (show 0 < s by linarith).ne')
  apply h.congr
  intro s hs
  symm
  change (∫ t in (2 : ℝ)..s, upper (t - 1)) / s = suzukiContinuousLowerFactor s
  change 2 ≤ s at hs
  rw [← lower_integral hs, mul_div_cancel_left₀ _ (by linarith : s ≠ 0)]

theorem upper_integral {s : ℝ} (hs : 0 < s) :
    s * upper s = suzukiLowerSieveAmplitude +
      ∫ t in (3 : ℝ)..max 3 s, suzukiContinuousLowerFactor (t - 1) := by
  rcases le_or_gt s 3 with h | h
  · rw [upper, ite_eq_left h, max_eq_left h, intervalIntegral.integral_same, add_zero]
    field_simp
  rw [max_eq_right h.le]
  have hd := upper_weighted_sub (x := 3) le_rfl h.le
  have h₃ : upper 3 = suzukiLowerSieveAmplitude / 3 := ite_eq_left le_rfl
  rw [h₃, intervalIntegral.integral_neg] at hd
  linarith only [hd]

theorem upper_continuous : ContinuousOn upper (Set.Ioi 0) := by
  have hi : ∀ b : ℝ, 3 ≤ b →
      IntervalIntegrable (fun t => suzukiContinuousLowerFactor (t - 1)) volume 3 b := by
    intro b hb
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    apply lower_continuous.comp (continuousOn_id.sub continuousOn_const)
    intro x hx
    change 2 ≤ x - 1
    linarith [hx.1]
  have hc : ContinuousOn (fun s => ∫ t in (3 : ℝ)..max 3 s,
      suzukiContinuousLowerFactor (t - 1)) (Set.Ioi 0) :=
    (primitive hi).comp (show ContinuousOn (fun s : ℝ => max 3 s) (Set.Ioi 0) by fun_prop)
      (fun s _ => show (3 : ℝ) ≤ max 3 s from le_max_left 3 s)
  have h := (continuousOn_const (c := suzukiLowerSieveAmplitude) |>.add hc).div
    continuousOn_id (fun _ hs => (show (0 : ℝ) < _ from hs).ne')
  apply h.congr
  intro s hs
  symm
  change (suzukiLowerSieveAmplitude + ∫ t in (3 : ℝ)..max 3 s,
    suzukiContinuousLowerFactor (t - 1)) / s = upper s
  change 0 < s at hs
  rw [← upper_integral hs, mul_div_cancel_left₀ _ hs.ne']

variable {X : Type*} [TopologicalSpace X] {K : Set X} {R z : X → ℝ}

theorem plus_continuousOn (hR : ContinuousOn R K) (hz : ContinuousOn z K)
    (hr : ∀ x ∈ K, 0 < R x) (ht : ∀ x ∈ K, 0 < z x) :
    ContinuousOn (fun x => plus (R x) (z x)) K := by
  have hu := upper_continuous.comp (hR.div hz fun _ hx => (ht _ hx).ne')
    (fun _ hx => div_pos (hr _ hx) (ht _ hx))
  have hc : ContinuousOn (fun x => 4 / suzukiLowerSieveAmplitude / z x) K :=
    continuousOn_const.div hz fun _ hx => (ht _ hx).ne'
  apply (hc.mul hu).congr
  exact fun x hx => plus_as_upper (hr x hx) (ht x hx)

theorem minus_continuousOn (hR : ContinuousOn R K) (hz : ContinuousOn z K)
    (ht : ∀ x ∈ K, 0 < z x) (h₂ : ∀ x ∈ K, 2*z x ≤ R x) :
    ContinuousOn (fun x => minus (R x) (z x)) K := by
  have hl := lower_continuous.comp (hR.div hz fun _ hx => (ht _ hx).ne')
    (fun _ hx => (le_div_iff₀ (ht _ hx)).mpr (h₂ _ hx))
  have hc : ContinuousOn (fun x => 4 / suzukiLowerSieveAmplitude / z x) K :=
    continuousOn_const.div hz fun _ hx => (ht _ hx).ne'
  exact (hc.mul hl).neg

end WuChen.Ideal
end

-- Source WuIdealLog
/-
Apache-2.0. Polynomial bounds for the Wu and Chen main term.
The integrals follow the Goldbach community linear sieve estimates.
-/

noncomputable section
namespace WuChen.Ideal.Bounds
open MeasureTheory Set

def poly (w : ℝ) : ℝ := 2 * (w + w^3 / 3 + w^5 / 5 + w^7 / 7)
def lr (w : ℝ) : ℝ := Real.log (1+w) - Real.log (1-w)

theorem poly_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ poly w := by
  unfold poly
  positivity

theorem poly_deriv (w : ℝ) :
    HasDerivAt poly (2 * (1 + w^2 + w^4 + w^6)) w := by
  have h := hasDerivAt_id' w
  convert (((h.add ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).add
    ((h.pow 7).div_const 7)).const_mul 2 using 1
  · rfl
  norm_num

theorem lr_eq {w : ℝ} (h : 0 ≤ w) (h' : w < 1) :
    lr w = Real.log ((1+w)/(1-w)) :=
  (Real.log_div (by linarith : 1+w ≠ 0) (by linarith : 1-w ≠ 0)).symm

theorem lr_deriv {w : ℝ} (h : 0 ≤ w) (h' : w < 1) :
    HasDerivAt lr (2 / (1 - w^2)) w := by
  have hu : 0 < 1 + w := by linarith
  have hv : 0 < 1 - w := by linarith
  have hd : 0 < 1 - w^2 := by nlinarith
  have hi := hasDerivAt_id' w
  convert (((hi.const_add 1).log hu.ne').sub ((hi.const_sub 1).log hv.ne')) using 1
  · rfl
  field_simp
  ring

private theorem tail_deriv {w : ℝ} (h : 0 ≤ w) (h' : w ≤ 3/10) :
    HasDerivAt (fun x => lr x - poly x) (2 * w^8 / (1-w^2)) w := by
  have hd : 0 < 1 - w^2 := by nlinarith
  convert (lr_deriv h (by linarith)).sub (poly_deriv w) using 1
  field_simp
  ring

private theorem nonneg_of_slope {f d : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) (3/10), HasDerivAt f (d x) x)
    (h' : ∀ x ∈ Set.Icc (0 : ℝ) (3/10), 0 ≤ d x)
    (h0 : f 0 = 0) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 3/10) : 0 ≤ f w := by
  have hm : MonotoneOn f (Set.Icc (0 : ℝ) (3/10)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => h' x (interior_subset hx))
  exact h0 ▸ hm (show 0 ∈ Set.Icc (0 : ℝ) (3/10) from ⟨le_rfl, by norm_num⟩) ⟨hw, hw'⟩ hw

theorem poly_le_lr {w : ℝ} (h : 0 ≤ w) (h' : w ≤ 3/10) :
    poly w ≤ lr w := by
  apply sub_nonneg.mp
  refine nonneg_of_slope (f := fun x => lr x - poly x)
    (d := fun x => 2 * x^8 / (1-x^2))
    (fun _ hx => tail_deriv hx.1 hx.2) ?_ ?_ h h'
  · intro x hx
    have hd : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    positivity
  · norm_num [lr, poly]

theorem lr_le_poly_tail {w : ℝ} (h : 0 ≤ w) (h' : w ≤ 3/10) :
    lr w ≤ poly w + w^9/4 := by
  have ht : 0 ≤ w^9/4 - (lr w - poly w) := by
    refine nonneg_of_slope (f := fun x => x^9 / 4 - (lr x - poly x))
      (d := fun x => 9*x^8/4 - 2 * x^8 / (1-x^2)) ?_ ?_ ?_ h h'
    · intro x hx
      convert (((hasDerivAt_id' x).pow 9).div_const 4).sub
        (tail_deriv hx.1 hx.2) using 1
      norm_num
    · intro x hx
      have hd : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
      apply sub_nonneg.mpr
      rw [div_le_iff₀ hd]
      have he : 2 ≤ 9/4 * (1-x^2) := by nlinarith [hx.1, hx.2]
      linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^8)]
    · norm_num [lr, poly]
  linarith only [ht]

theorem lr_le_poly {w : ℝ} (h : 0 ≤ w) (h' : w ≤ 3/10) :
    lr w ≤ poly w + 1/100000 := by
  apply (lr_le_poly_tail h h').trans
  have he := pow_le_pow_left₀ h h' 9
  linarith only [he]

theorem log_upper : Real.log (8609 / 6080) ≤ 3478035 / 10000000 := by
  have he := lr_le_poly_tail (w := 2529/14689) (by norm_num) (by norm_num)
  rw [lr_eq (by norm_num) (by norm_num),
    show ((1 + 2529/14689) / (1 - 2529/14689) : ℝ) = 8609/6080 by norm_num] at he
  exact he.trans (by norm_num [poly])

theorem log_lower : 7172678 / 10000000 ≤ Real.log (1403267 / 684912) := by
  have he := poly_le_lr (w := 1/5) (by norm_num) (by norm_num)
  have hf := poly_le_lr (w := 375899/2430635) (by norm_num) (by norm_num)
  rw [lr_eq (by norm_num) (by norm_num)] at he hf
  have hg := add_le_add he hf
  rw [← Real.log_mul (by norm_num) (by norm_num),
    show ((1 + 1/5) / (1 - 1/5) *
      ((1 + 375899/2430635) / (1 - 375899/2430635)) : ℝ) = 1403267/684912 by norm_num] at hg
  exact le_trans (by norm_num [poly]) hg

end WuChen.Ideal.Bounds
end

-- Source WuIdealPrimitive
/-
Apache-2.0. Polynomial bounds for the Wu and Chen main term.
The integrals follow the Goldbach community linear sieve estimates.
-/

noncomputable section
namespace WuChen.Ideal.Bounds
open MeasureTheory Set

def corr (v w : ℝ) : ℝ :=
  2 * ((1 + v^2/3 + v^4/5 + v^6/7) * w +
    (v/3 + v^3/5 + v^5/7) * w^2 / 2 +
    (1/3 + v^2/5 + v^4/7) * w^3 / 3 +
    (v/5 + v^3/7) * w^4 / 4 +
    (1/5 + v^2/7) * w^5 / 5 +
    (v/7) * w^6 / 6 +
    (1/7) * w^7 / 7)

private def dcorr (v w : ℝ) : ℝ :=
  2 * ((1 + v^2/3 + v^4/5 + v^6/7) +
    (v/3 + v^3/5 + v^5/7) * w +
    (1/3 + v^2/5 + v^4/7) * w^2 +
    (v/5 + v^3/7) * w^3 +
    (1/5 + v^2/7) * w^4 +
    (v/7) * w^5 +
    (1/7) * w^6)

private theorem corr_deriv (v w : ℝ) : HasDerivAt (corr v) (dcorr v w) w := by
  have h := hasDerivAt_id' w
  convert (((((((h.const_mul (1 + v^2/3 + v^4/5 + v^6/7)).add
    (((h.pow 2).const_mul (v/3 + v^3/5 + v^5/7)).div_const 2)).add
    (((h.pow 3).const_mul (1/3 + v^2/5 + v^4/7)).div_const 3)).add
    (((h.pow 4).const_mul (v/5 + v^3/7)).div_const 4)).add
    (((h.pow 5).const_mul (1/5 + v^2/7)).div_const 5)).add
    (((h.pow 6).const_mul (v/7)).div_const 6)).add
    (((h.pow 7).const_mul (1/7)).div_const 7)).const_mul 2 using 1
  · rfl
  unfold dcorr
  norm_num
  ring

private theorem corr_mul (v w : ℝ) :
    dcorr v w * (v - w) = poly v - poly w := by
  unfold dcorr poly
  ring

def prim (v e w : ℝ) : ℝ :=
  -(poly v + e) * Real.log (v - w) - corr v w

theorem prim_deriv (v e w : ℝ) (hw : w < v) :
    HasDerivAt (prim v e) ((poly w + e) / (v - w)) w := by
  have hv : 0 < v - w := sub_pos.mpr hw
  have h := ((hasDerivAt_id' w).const_sub v).log hv.ne'
  convert (h.const_mul (-(poly v + e))).sub (corr_deriv v w) using 1
  · rfl
  field_simp
  linarith only [corr_mul v w]

private theorem poly_int {a b v : ℝ} (hab : a ≤ b) (hb : b < v) (e : ℝ) :
    IntervalIntegrable (fun w => (poly w + e)/(v-w)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) ?_
  · exact fun w _ => ((poly_deriv w).continuousAt.add continuousAt_const).continuousWithinAt
  · exact fun _ h => (sub_pos.mpr (lt_of_le_of_lt h.2 hb)).ne'

theorem eval_poly {a b v : ℝ} (hab : a ≤ b) (hb : b < v) (e : ℝ) :
    (∫ w in a..b, (poly w + e)/(v-w)) =
      (poly v + e) * Real.log ((v-a)/(v-b)) - corr v b + corr v a := by
  have hf : ∀ w ∈ Set.uIcc a b, HasDerivAt (prim v e) ((poly w + e)/(v-w)) w := by
    rw [Set.uIcc_of_le hab]
    exact fun w h => prim_deriv v e w (lt_of_le_of_lt h.2 hb)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf (poly_int hab hb e),
    Real.log_div (sub_pos.mpr (lt_of_le_of_lt hab hb)).ne' (sub_pos.mpr hb).ne']
  unfold prim
  ring

private theorem lr_int {a b v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/10) (hv : b < v) :
    IntervalIntegrable (fun w => lr w / (v-w)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) ?_
  · exact fun w h => (lr_deriv (ha.trans h.1) (by linarith [h.2])).continuousAt.continuousWithinAt
  · exact fun _ h => (sub_pos.mpr (lt_of_le_of_lt h.2 hv)).ne'

theorem int_upper {a b v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/10) (hv : b < v) :
    (∫ w in a..b, lr w / (v-w)) ≤
      (poly v + 1/100000) * Real.log ((v-a)/(v-b)) - corr v b + corr v a := by
  rw [← eval_poly hab hv]
  apply intervalIntegral.integral_mono_on hab (lr_int ha hab hb hv) (poly_int hab hv _)
  intro w h
  exact div_le_div_of_nonneg_right (lr_le_poly (ha.trans h.1) (h.2.trans hb))
    (sub_pos.mpr (lt_of_le_of_lt h.2 hv)).le

theorem int_lower {a b v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/10) (hv : b < v) :
    poly v * Real.log ((v-a)/(v-b)) - corr v b + corr v a ≤
      ∫ w in a..b, lr w / (v-w) := by
  rw [← add_zero (poly v), ← eval_poly hab hv]
  apply intervalIntegral.integral_mono_on hab (poly_int hab hv 0) (lr_int ha hab hb hv)
  intro w h
  rw [add_zero]
  exact div_le_div_of_nonneg_right (poly_le_lr (ha.trans h.1) (h.2.trans hb))
    (sub_pos.mpr (lt_of_le_of_lt h.2 hv)).le

end WuChen.Ideal.Bounds
end

-- Source WuIdealTransform
/-
Apache-2.0. Polynomial bounds for the Wu and Chen main term.
The integrals follow the Goldbach community linear sieve estimates.
-/

noncomputable section
namespace WuChen.Ideal.Bounds
open MeasureTheory Set

def rate (c k t : ℝ) : ℝ := Real.log ((t - c) / c) / (t * (1-k*t))

private theorem rate_eq {c t k : ℝ} (hc : 0 < c) (ht : 2*c ≤ t) (_hk : 0 < 1-k*t) :
    rate c k t = lr (1-2*c/t) / (1-2*c*k - (1-2*c/t)) * (2*c/t^2) := by
  have ht' : 0 < t := by linarith
  have hu : 0 ≤ 1 - 2*c/t := sub_nonneg.mpr ((div_le_one ht').mpr ht)
  have hv : 1 - 2*c/t < 1 := sub_lt_self _ (by positivity)
  have hg : (1 + (1-2*c/t))/(1 - (1-2*c/t)) = (t-c)/c := by
    rw [sub_sub_cancel]
    field_simp
    ring
  have hd : 1-2*c*k - (1-2*c/t) = 2*c/t * (1-k*t) := by
    field_simp
    ring
  rw [rate, lr_eq hu hv, hg, hd]
  field_simp

theorem rate_integral {c k a b : ℝ} (hc : 0 < c) (ha : 2*c ≤ a) (hab : a ≤ b)
    (hk : ∀ t ∈ Set.Icc a b, 0 < 1-k*t) :
    (∫ t in a..b, rate c k t) =
      ∫ w in (1-2*c/a)..(1-2*c/b), lr w / (1-2*c*k-w) := by
  have hf : ContinuousOn (fun t => 1-2*c/t) (Set.uIcc a b) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div continuousOn_id
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (show 0 < t by linarith [ht.1]).ne'
  have hd : ∀ t ∈ Set.Ioo (min a b) (max a b),
      HasDerivAt (fun x => 1-2*c/x) (2*c/t^2) t := by
    rw [min_eq_left hab, max_eq_right hab]
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    convert (((hasDerivAt_const t (2*c)).div (hasDerivAt_id' t) ht'.ne').const_sub 1) using 1
    ring
  have hj := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun w => lr w / (1-2*c*k-w)) (f' := fun t => 2*c/t^2) hf hd
    (fun _ _ => by positivity)
  rw [← hj]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab]
  exact fun t ht => rate_eq hc (ha.trans ht.1) (hk t ht)

theorem upper_bound :
    (∫ t in (2 : ℝ)..(58245/100000 / (152/1000) - 1), Real.log (t-1) / t) ≤
      1097745/10000000 := by
  have hi := rate_integral (a := 2) (b := 8609/3040) (c := 1) (k := 0)
    (by norm_num) (by norm_num) (by norm_num) (by intros; norm_num)
  have hu := int_upper (a := 0) (b := 2529/8609) (v := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((1-0)/(1-2529/8609) : ℝ) = 8609/6080 by norm_num] at hu
  have he : (∫ t in (2 : ℝ)..(58245/100000 / (152/1000) - 1), Real.log (t-1) / t) =
      ∫ w in (0 : ℝ)..(2529/8609), lr w / (1-w) := by
    norm_num [rate] at hi ⊢
    exact hi
  apply he.le.trans
  apply hu.trans
  have h := mul_le_mul_of_nonneg_left log_upper
    (show 0 ≤ poly 1 + 1/100000 by exact add_nonneg (poly_nonneg zero_le_one) (by norm_num))
  exact (add_le_add_left (sub_le_sub_right h (corr 1 (2529/8609))) (corr 1 0)).trans
    (by norm_num [poly, corr])

theorem lower_bound :
    (3046409/10000000 : ℝ) ≤
      ∫ t in (58245/100000 - 2445/10000 : ℝ)..(58245/100000 - 152/1000),
        rate (152/1000) (1/(58245/100000)) t := by
  have hi := rate_integral (a := 58245/100000 - 2445/10000)
    (b := 58245/100000 - 152/1000) (c := 152/1000) (k := 1/(58245/100000))
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => by linarith [ht.2])
  have hl := int_lower (a := 679/6759) (b := 2529/8609) (v := 5569/11649)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show ((5569/11649-679/6759)/(5569/11649-2529/8609) : ℝ) =
    1403267/684912 by norm_num] at hl
  rw [hi]
  norm_num
  refine le_trans ?_ hl
  have h := mul_le_mul_of_nonneg_left log_lower
    (poly_nonneg (by norm_num : (0 : ℝ) ≤ 5569/11649))
  exact le_trans (by norm_num [poly, corr]) (add_le_add_left
    (sub_le_sub_right h (corr (5569/11649) (2529/8609))) (corr (5569/11649) (679/6759)))

end WuChen.Ideal.Bounds
end

-- Source WuIdeal
/-
Apache-2.0. Wu and Chen upper sieve estimates.
Based on RoughFifthMass and PortWangSieveS2SecondCutoffBaseLower.Integral
in the Goldbach community library. The Suzuki layers there credit
subfish-zhou/goldbach-lean and Nous Research.
-/

noncomputable section
namespace WuChen.Ideal

open MeasureTheory Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open Bounds

private theorem lower_root :
    (∫ x in (152/1000 : ℝ)..(2445/10000), minus (58245/100000-x) (152/1000) / x) =
      -(4/(58245/100000)) *
        (∫ t in (58245/100000 - 2445/10000 : ℝ)..(58245/100000 - 152/1000),
          rate (152/1000) (1/(58245/100000)) t) := by
  rw [← intervalIntegral.integral_comp_sub_left
      (a := (152/1000 : ℝ)) (b := (2445/10000 : ℝ))
      (rate (152/1000) (1/(58245/100000))) (58245/100000),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (152/1000 : ℝ) ≤ (2445/10000 : ℝ))]
  intro x hx
  dsimp only
  have hx0 : 0 < x := by linarith [hx.1]
  have hy : 0 < 58245/100000 - x := by linarith [hx.2]
  rw [minus_first (by norm_num) (by linarith [hx.2]) (by linarith [hx.1]),
    rate, show 1 - 1/(58245/100000) * (58245/100000-x) = x/(58245/100000) by ring]
  field_simp

theorem main_bound :
    plus (58245/100000) (152/1000) +
      (1/2) * (∫ x in (152/1000 : ℝ)..(2445/10000), minus (58245/100000-x) (152/1000) / x)
      ≤ 657537/100000 := by
  rw [plus_second (by norm_num) (by norm_num) (by norm_num), lower_root]
  linarith only [Bounds.upper_bound, Bounds.lower_bound]

end WuChen.Ideal
end

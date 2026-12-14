import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Integrals
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Mass

section

/-!
A polynomial upper bound for the second term of the upper linear
sieve. The coordinate v = (t - 2) / t runs from 0 to at most 1/3.
-/
noncomputable section
namespace WangS4
open Set MeasureTheory

def logCap (v : ℝ) := 2*v + 2/3*v^3 + 1/2*v^5

private def gap (v : ℝ) := logCap v - (Real.log (1+v) - Real.log (1-v))

private theorem logCap_deriv (v : ℝ) :
    HasDerivAt logCap (2 + 2*v^2 + 5/2*v^4) v := by
  have h := hasDerivAt_id' v
  unfold logCap
  convert (((h.const_mul 2).add ((h.pow 3).const_mul (2/3))).add
    ((h.pow 5).const_mul (1/2))) using 1
  ring

private theorem gap_deriv {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/3)) :
    HasDerivAt gap (2 + 2*v^2 + 5/2*v^4 - (1/(1+v) - (-1)/(1-v))) v := by
  have hp : 1+v ≠ 0 := by linarith [hv.1]
  have hm : 1-v ≠ 0 := by linarith [hv.2]
  have h := hasDerivAt_id' v
  exact (logCap_deriv v).sub (((h.const_add 1).log hp).sub ((h.const_sub 1).log hm))

private theorem gap_deriv_nonneg {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/3)) : 0 ≤ deriv gap v := by
  rw [(gap_deriv hv).deriv]
  have hp : 0 < 1+v := by linarith [hv.1]
  have hm : 0 < 1-v := by linarith [hv.2]
  have h1 : 0 ≤ 1-5*v^2 := by nlinarith [hv.1,hv.2]
  have he : 2 + 2*v^2 + 5/2*v^4 - (1/(1+v) - (-1)/(1-v)) =
      v^4 * (1-5*v^2) / (2*(1+v)*(1-v)) := by
    field_simp
    ring
  rw [he]
  positivity

theorem logCap_bound {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/3) :
    Real.log (1+v) - Real.log (1-v) ≤ logCap v := by
  have h : MonotoneOn gap (Icc (0:ℝ) (1/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ hx => (gap_deriv hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (gap_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
    · exact fun _ hx => gap_deriv_nonneg (interior_subset hx)
  have h0 : gap 0 = 0 := by simp [gap, logCap]
  have hh := h (show 0 ∈ Icc (0:ℝ) (1/3) from ⟨le_rfl,by norm_num⟩) ⟨hv,hu⟩ hv
  rw [h0, gap, sub_nonneg] at hh
  exact hh

def vCoord (t : ℝ) := (t-2)/t

theorem coord_range {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 3) : 0 ≤ vCoord t ∧ vCoord t ≤ 1/3 := by
  have h : 0 < t := by linarith
  unfold vCoord
  exact ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith)⟩

theorem log_bound {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 3) : Real.log (t-1) ≤ logCap (vCoord t) := by
  obtain ⟨h₁,h₂⟩ := coord_range ht hu
  have h := logCap_bound h₁ h₂
  have hp : 0 < 1+vCoord t := by linarith
  have hm : 0 < 1-vCoord t := by linarith
  have h0 : 0 < t := by linarith
  rw [← Real.log_div hp.ne' hm.ne'] at h
  have he : (1+vCoord t)/(1-vCoord t) = t-1 := by
    rw [div_eq_iff hm.ne', vCoord]
    field_simp
    ring
  rwa [he] at h

theorem log_ratio_upper {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y/x) ≤ ((y-x)*(x+y))/(2*x*y) := by
  have hy := hx.trans_le hxy
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg ((one_le_div hx).mpr hxy))
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hy hx)] at h
  exact h.trans_eq (by field_simp; ring)

end WangS4

end
end

section

/-! Polynomial primitive bounding the integral over the interval 3 ≤ s ≤ 4. -/
noncomputable section
namespace WangS4
open Set MeasureTheory

def poly (v : ℝ) : ℝ :=
  v^2 + 2/3*v^3 + 2/3*v^4 + 8/15*v^5 + 19/36*v^6 + 19/42*v^7 + 19/32*v^8

def polyD (v : ℝ) : ℝ :=
  2*v + 2*v^2 + 8/3*v^3 + 8/3*v^4 + 19/6*v^5 + 19/6*v^6 + 19/4*v^7

theorem poly_deriv (v : ℝ) : HasDerivAt poly (polyD v) v := by
  have h := hasDerivAt_id' v
  unfold poly polyD
  convert (((((((h.pow 2).add ((h.pow 3).const_mul (2/3))).add
    ((h.pow 4).const_mul (2/3))).add ((h.pow 5).const_mul (8/15))).add
    ((h.pow 6).const_mul (19/36))).add ((h.pow 7).const_mul (19/42))).add
    ((h.pow 8).const_mul (19/32))) using 1
  ring

theorem cap_le_polyD {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/3) :
    logCap v ≤ polyD v * (1-v) := by
  have h : 0 ≤ 1 - 3*v := by linarith
  rw [← sub_nonneg, show polyD v * (1-v) - logCap v = 19/12*v^7*(1-3*v) by
    unfold polyD logCap; ring]
  positivity

def majorant (t : ℝ) : ℝ := polyD (vCoord t) * ((1-vCoord t)/t)

private theorem majorant_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => poly (vCoord x)) (majorant t) t := by
  have h := hasDerivAt_id' t
  have hv : HasDerivAt vCoord ((1-vCoord t)/t) t := by
    unfold vCoord
    convert ((h.sub_const 2).div h ht.ne') using 1
    field_simp
  exact (poly_deriv _).comp t hv

private theorem density_le {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 3) :
    Real.log (t-1)/t ≤ majorant t := by
  obtain ⟨hv,hv'⟩ := coord_range ht hu
  rw [majorant,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((log_bound ht hu).trans (cap_le_polyD hv hv')) (by linarith)

theorem integral_upper {s : ℝ} (hl : 3 ≤ s) (hu : s ≤ 4) :
    (∫ t in (2:ℝ)..(s-1), Real.log (t-1)/t) ≤ poly ((s-3)/(s-1)) := by
  have ht : 2 ≤ s-1 := by linarith
  have hmem {t : ℝ} (ht' : t ∈ uIcc 2 (s-1)) : 0 < t ∧ 0 < t-1 := by
    rw [uIcc_of_le ht] at ht'
    constructor <;> linarith only [ht'.1]
  have hf : IntervalIntegrable (fun t : ℝ => Real.log (t-1)/t) volume 2 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    obtain ⟨h₁,h₂⟩ := hmem h
    have hc : ContinuousAt (fun x : ℝ => x-1) t := by fun_prop
    exact ((hc.log h₂.ne').div (continuousAt_id' t) h₁.ne').continuousWithinAt
  have hg : IntervalIntegrable majorant volume 2 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    have ht' := (hmem h).1
    have hd : Continuous polyD := by unfold polyD; fun_prop
    have hv : ContinuousAt vCoord t := by
      exact ((continuousAt_id' t).sub continuousAt_const).div (continuousAt_id' t) ht'.ne'
    exact ((hd.continuousAt.comp hv).mul
      ((continuousAt_const.sub hv).div (continuousAt_id' t) ht'.ne')).continuousWithinAt
  have hi := intervalIntegral.integral_mono_on ht hf hg
    (fun _ h => density_le h.1 (by linarith only [h.2,hu]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ h => majorant_deriv (hmem h).1) hg] at hi
  rwa [show vCoord (s-1) = (s-3)/(s-1) by unfold vCoord; ring,
    show vCoord 2 = 0 by norm_num [vCoord],show poly 0 = 0 by norm_num [poly],sub_zero] at hi

end WangS4

end
end

section

/-!
A directed-rounding certificate. The grid spacing is 1/3200.
All 175 terms use integer arithmetic and round up to a multiple of 10⁻¹⁰.
-/
noncomputable section
namespace WangS4
open Finset

def logPrice (x y : ℝ) := (y-x)*(x+y)/(2*x*y)
def price (j : ℕ) : ℝ :=
  4 / ((9/100)*s j) * (1+poly ((s j-3)/(s j-1))) * logPrice (a j) (b j)

namespace Grid

def X (j : ℕ) := 625+j
def U (j : ℕ) := 50436+625*(174-j)
def Y (j : ℕ) := U j+540000
def V (j : ℕ) := U j+360000
def terms (u v : ℕ) : ℕ :=
  10080*v^8 + 10080*u^2*v^6 + 6720*u^3*v^5 + 6720*u^4*v^4 +
  5376*u^5*v^3 + 5320*u^6*v^2 + 4560*u^7*v + 5985*u^8
def num (j : ℕ) := 4000000*(2*X j+1)*terms (U j) (V j)
def den (j : ℕ) := X j*(X j+1)*Y j*10080*V j^8
def roundUp (j : ℕ) := num j * 10^10 / den j + 1
def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + roundUp n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exact_total : total 175 = 32553575465 := by decide +kernel

theorem total_sum (n : ℕ) : total n = ∑ j ∈ range n, roundUp j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem x_pos (j : ℕ) : 0 < X j := by unfold X; omega
theorem y_lower {j : ℕ} (_hj : j < 175) : 540000 < Y j := by unfold Y U; omega
theorem v_pos {j : ℕ} (_hj : j < 175) : 0 < V j := by unfold V; omega

theorem price_log (j : ℕ) : logPrice (a j) (b j) =
    (2*(X j:ℝ)+1)/(2*X j*((X j:ℝ)+1)) := by
  have hx : 0 < (X j:ℝ) := by exact_mod_cast x_pos j
  have ha : a j = (X j:ℝ)/3200 := by unfold a X; push_cast; ring
  have hb : b j = ((X j:ℝ)+1)/3200 := by unfold b X; push_cast; ring
  rw [ha,hb,logPrice]
  field_simp
  ring

private theorem adjust {y : ℝ} (hy : 540000 < y) :
    4 / ((9/100)*(y/180000)) = 8000000/y ∧
    (y/180000-3)/(y/180000-1) = (y-540000)/(y-180000) := by
  have h₁ : 0 < y := by linarith
  have h₂ : 0 < y-180000 := by linarith
  have h₃ : 0 < y/180000-1 := by linarith
  constructor <;> field_simp <;> ring

theorem price_fraction {j : ℕ} (hj : j < 175) :
    4 / ((9/100)*s j) = 8000000/(Y j:ℝ) ∧
    (s j-3)/(s j-1) = (U j:ℝ)/(V j:ℝ) := by
  have hy := y_lower hj
  have he : s j = (Y j:ℝ)/180000 := by
    unfold s b Y U
    push_cast [Nat.cast_sub (show j ≤ 174 by omega)]
    ring
  have hU : (U j:ℝ) = (Y j:ℝ)-540000 := by
    unfold Y
    push_cast
    ring
  have hV : (V j:ℝ) = (Y j:ℝ)-180000 := by
    unfold V Y
    push_cast
    ring
  rw [he,hU,hV]
  exact adjust (by exact_mod_cast hy)

theorem terms_cast (u v : ℕ) (hv : 0 < v) :
    1+poly ((u:ℝ)/v) = (terms u v:ℝ)/(10080*(v:ℝ)^8) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  unfold poly terms
  push_cast
  field_simp
  ring

private theorem rearrange {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) :
    8000000/y * (u/(10080*v^8)) * ((2*x+1)/(2*x*(x+1))) =
      4000000*(2*x+1)*u/(x*(x+1)*y*10080*v^8) := by
  field_simp
  ring

theorem price_eq {j : ℕ} (hj : j < 175) :
    price j = (num j:ℝ)/(den j:ℝ) := by
  obtain ⟨he,hu⟩ := price_fraction hj
  rw [price,he,hu,terms_cast _ _ (v_pos hj),price_log,num,den]
  push_cast
  have hy : 0 < Y j := (by decide : 0 < 540000).trans (y_lower hj)
  exact rearrange (Nat.cast_pos.mpr (x_pos j)) (Nat.cast_pos.mpr hy)
    (Nat.cast_pos.mpr (v_pos hj))

theorem price_le {j : ℕ} (hj : j < 175) : price j ≤ (roundUp j:ℝ)/10^10 := by
  rw [price_eq hj]
  have hd : 0 < den j := by
    have hx := x_pos j
    have hy : 0 < Y j := (by decide : 0 < 540000).trans (y_lower hj)
    have hv := v_pos hj
    unfold den
    positivity
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hd) (by norm_num)]
  have h : num j*10^10 < roundUp j * den j :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast h.le

end Grid

theorem prices_total : (∑ j ∈ range 175, price j) ≤ 325536/100000 := by
  refine (sum_le_sum (fun j hj => Grid.price_le (mem_range.mp hj))).trans ?_
  rw [← sum_div,← Nat.cast_sum,← Grid.total_sum,Grid.exact_total]
  norm_num

end WangS4

end
end

section

/-!
The first two intervals of the Suzuki upper sieve. The integral formula
is from RoughFifthMass (subfish-zhou/goldbach-lean, revision
9d4c3a4010d42aedd9e7231bf94386019cfffccc, Apache-2.0).
-/
noncomputable section
namespace WangS4
open Finset Filter WangSieve
open Dyadic2k.RI (rosserSieveAmplitude_eq)
open scoped Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def rate (x y t e : ℝ) : ℝ :=
  (densityLimit (9/100)+e) * ((Real.log (y/x)+e) *
    (Real.exp e * (suzukiContinuousUpperFactor t+e)))

theorem rate_continuous (x y t : ℝ) : Continuous (rate x y t) := by
  unfold rate
  fun_prop

theorem factor_pos {t : ℝ} (ht : 1 < t) : 0 < suzukiContinuousUpperFactor t :=
  by exact add_pos_of_pos_of_nonneg zero_lt_one (suzuki_delay.plus_nonneg t ht)

theorem rate_zero (x y t : ℝ) :
    rate x y t 0 = densityLimit (9/100) * suzukiContinuousUpperFactor t * Real.log (y/x) := by
  simp only [rate,add_zero,Real.exp_zero,one_mul]
  ring

theorem first_rate {x y t : ℝ} (hx : 0 < x) (hy : x ≤ y) (hl : 1 < t) (hu : t ≤ 3) :
    rate x y t 0 ≤ 4/((9/100)*t) * logPrice x y := by
  have ht : 0 < t := by linarith
  have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub
    jr1965Section13HatSourceContract hl hu
  have hf : suzukiContinuousUpperFactor t = 2 * Real.exp Real.eulerMascheroniConstant / t := by
    rw [suzukiContinuousUpperFactor,eq_div_iff ht.ne']
    rw [rosserSieveAmplitude_eq] at he
    linarith only [he]
  have h : densityLimit (9/100) * suzukiContinuousUpperFactor t = 4/((9/100)*t) := by
    rw [hf,densityLimit,Real.exp_neg]
    field_simp
    <;> ring
  rw [rate_zero,h]
  exact mul_le_mul_of_nonneg_left (log_ratio_upper hx hy) (by positivity)

theorem second_rate {j : ℕ} (hj : j < 175) :
    rate (a j) (b j) (s j) 0 ≤ price j := by
  obtain ⟨hl,hu⟩ := s_bounds hj
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  have hs : 1 < s j := by linarith
  have hs' : 0 < s j := by linarith
  have hx : 0 < a j := by linarith
  have he := suzukiContinuousUpperFactor_eq_second_source_formula
    jr1965Section13HatSourceContract hl (by linarith only [hu])
  have hp : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have h : densityLimit (9/100) * suzukiContinuousUpperFactor (s j) ≤
      4/((9/100)*s j) * (1+poly ((s j-3)/(s j-1))) := by
    rw [he,rosserSieveAmplitude_eq,← mul_assoc]
    have hc : densityLimit (9/100) * (2 * Real.exp Real.eulerMascheroniConstant / s j) =
        4 / ((9/100)*s j) := by
      rw [densityLimit,Real.exp_neg]
      field_simp
      <;> ring
    rw [hc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (integral_upper hl hu)) (by positivity)
  rw [rate_zero,price]
  exact mul_le_mul h (log_ratio_upper hx hb.le) (Real.log_nonneg ((one_le_div hx).mpr hb.le))
    ((mul_pos hp (factor_pos hs)).le.trans h)

def fourthRate (e : ℝ) := ∑ j ∈ range 175, rate (a j) (b j) (s j) e
def fifthRate (e : ℝ) := rate (1/4) (57/224) (294/100) e
def sixthRate (e : ℝ) := rate (57/224) (29/100) (255/100) e

set_option maxRecDepth 4096 in
theorem fourth_zero : fourthRate 0 < 325540/100000 := by
  unfold fourthRate
  refine lt_of_le_of_lt ?_ (prices_total.trans_lt (by norm_num : (325536:ℝ)/100000 < 325540/100000))
  exact sum_le_sum fun j hj => second_rate (mem_range.mp hj)

theorem fifth_zero : fifthRate 0 < 268/1000 := by
  refine (first_rate (x := 1/4) (y := 57/224) (t := 294/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
  norm_num [logPrice]

theorem sixth_zero : sixthRate 0 < 2285/1000 := by
  refine (first_rate (x := 57/224) (y := 29/100) (t := 255/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
  norm_num [logPrice]

set_option maxRecDepth 4096 in
theorem eventually_rate_bounds :
    ∀ᶠ e : ℝ in 𝓝 (0:ℝ), fourthRate e ≤ 325540/100000 ∧
      fifthRate e ≤ 268/1000 ∧ sixthRate e ≤ 2285/1000 := by
  have hc : Continuous fourthRate := by
    unfold fourthRate
    exact continuous_finsetSum (range 175) (fun j _ => rate_continuous (a j) (b j) (s j))
  have hd : Continuous fifthRate := rate_continuous _ _ _
  have he : Continuous sixthRate := rate_continuous _ _ _
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds fourth_zero),
    hd.continuousAt.eventually (gt_mem_nhds fifth_zero),
    he.continuousAt.eventually (gt_mem_nhds sixth_zero)] with e h₁ h₂ h₃
  exact ⟨h₁.le,h₂.le,h₃.le⟩

end WangS4

end
end

section

/-! A uniform upper density estimate for one interval of marked primes. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory

structure Cell (x y z t : ℝ) : Prop where
  low : 9/100 < x
  order : x ≤ y
  cost : y + z ≤ 54522/100000
  min_s : 3/2 ≤ t
  max_s : t ≤ 4
  gap : 9/100 * t < z

namespace Ordinary

variable {x y z t η e : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem rosser_estimate (h : Cell x y z t) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) ≤
        rosserDensityProduct (largeQ η N) * (suzukiContinuousUpperFactor t+e) := by
  have ht : 0 < t := by linarith [h.min_s]
  have hz : 0 < z := by linarith [h.gap]
  filter_upwards [band_cut (by norm_num : (0:ℝ) ≤ 9/100) ht h.gap,
    (floor_power_tendsto hz).eventually (rosser_upper_density h.min_s h.max_s he)]
      with N hc hr η
  exact hr _ (fun _ hp => band_gt hp) (hc η)

theorem rate_estimate (h : Cell x y z t) (he : 0 < e) (hη : η < 1/100000)
    (hN : 1 < N) (hu : N ≤ 2^k) (hs : SeedPair η e N aL aU)
    (hm : (∑ q ∈ marks N x y, phiWeight q) ≤ Real.log (y/x)+e)
    (hr : oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) ≤
      rosserDensityProduct (largeQ η N) * (suzukiContinuousUpperFactor t+e))
    (hd : densityRatio (9/100) N ≤ densityLimit (9/100) + e) :
    (N:ℝ) * oddTotientMass (WangS4.totalLevel k) (upperWeight η x y z N aU) ≤
      rate x y t e * base N := by
  have ht : 1 < t := by linarith [h.min_s]
  have hy : 0 ≤ y := by linarith [h.low,h.order]
  have hz : 0 ≤ z := by linarith [h.gap]
  have hη' : η ≤ 9/100 := by linarith
  have hm' := mark_sum_nonneg N x y
  have hU := (density_nonneg η N).trans hs.massV
  have hQ := density_band_nonneg η (9/100) N
  have ht' := (add_pos (factor_pos ht) he).le
  have h₁ := (mul_le_mul_of_nonneg_left hr hU).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hQ ht'))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ hm').trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg (hU.trans hs.massU) (mul_nonneg hQ ht')))
  have hmass : oddTotientMass (WangS4.totalLevel k) (upperWeight η x y z N aU) ≤
      rosserDensityProduct (primeSet (9/100) N) *
        ((Real.log (y/x)+e) * (Real.exp e * (suzukiContinuousUpperFactor t+e))) := by
    rw [mass_identity hs.upper hη' hN hu h.low hy hz h.cost, ← density_split hN.le hη']
    exact h₂.trans_eq (by unfold largeQ; ring)
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _),rate]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (hm'.trans hm) (mul_nonneg (Real.exp_pos e).le ht')))
    (base_pos universal_half hN).le

def Controlled (η e x y z t : ℝ) (N : ℕ) : Prop :=
  ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
    (N:ℝ) * oddTotientMass (WangS4.totalLevel k) (upperWeight η x y z N aU) ≤
      rate x y t e * base N

theorem eventually_controlled (h : Cell x y z t) (he : 0 < e) (hη : η < 1/100000) :
    ∀ᶠ N : ℕ in atTop, Controlled η e x y z t N := by
  have hx : 0 < x := by linarith [h.low]
  filter_upwards [mark_mass_le hx h.order he,rosser_estimate h he,
    densityRatio_bounds (by norm_num : (0:ℝ) < 9/100) (by norm_num) he,
    eventually_gt_atTop 1] with N hm hr hd hN
  unfold Controlled
  intro k hu aL aU hs
  exact rate_estimate h he hη hN hu hs hm (hr η) hd.2

end Ordinary
end WangS4

end
end

section

/-! Simultaneous bounds for the three ordinary single-mark main terms. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI

theorem fourth_cell {j : ℕ} (hj : j < 175) : Cell (a j) (b j) (d j) (s j) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  obtain ⟨hl,hu⟩ := s_bounds hj
  exact ⟨by linarith only [ha],hb.le,(bd j).le,by linarith only [hl],hu,s_gap j⟩

theorem fifth_cell : Cell (1/4) (57/224) (265/1000) (294/100) := by
  constructor <;> norm_num

theorem sixth_cell : Cell (57/224) (29/100) (2298/10000) (255/100) := by
  constructor <;> norm_num

structure OrdinaryBound (η : ℝ) (N k : ℕ) (aU : ArithmeticFunction ℝ) : Prop where
  fourth :
    (∑ j ∈ range 175, (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (upperWeight η (a j) (b j) (d j) N aU)) ≤ 325540/100000 * base N
  fifth :
    (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (upperWeight η (1/4) (57/224) (265/1000) N aU) ≤ 268/1000 * base N
  sixth :
    (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (upperWeight η (57/224) (29/100) (2298/10000) N aU) ≤ 2285/1000 * base N

set_option maxRecDepth 4096 in
theorem ordinary_bound :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        OrdinaryBound η N k aU := by
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp eventually_rate_bounds
  refine ⟨r/2,half_pos hr,?_⟩
  intro e he he' η _ hη
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hr,he']
  obtain ⟨h₄,h₅,h₆⟩ := hc hdist
  have hs : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range 175,
      Ordinary.Controlled η e (a j) (b j) (d j) (s j) N := by
    exact (eventually_all_finset _).mpr (fun j hj =>
      Ordinary.eventually_controlled (fourth_cell (mem_range.mp hj)) he hη)
  filter_upwards [hs, Ordinary.eventually_controlled fifth_cell he hη,
    Ordinary.eventually_controlled sixth_cell he hη, eventually_gt_atTop 1]
    with N hs h5 h6 hN k hu aL aU hp
  have hB := (base_pos universal_half hN).le
  refine ⟨?_, (h5 k hu aL aU hp).trans (mul_le_mul_of_nonneg_right h₅ hB),
    (h6 k hu aL aU hp).trans (mul_le_mul_of_nonneg_right h₆ hB)⟩
  have h := mul_le_mul_of_nonneg_right h₄ hB
  rw [fourthRate,sum_mul] at h
  exact (sum_le_sum (fun j hj => hs j hj k hu aL aU hp)).trans h

end WangS4

end
end

section

/-! Final ordinary terms. Only the first interval needs a pruned sieve. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI

structure SelectedBound (η : ℝ) (N k : ℕ) (aU : ArithmeticFunction ℝ) : Prop where
  fourth :
    (∑ j ∈ range 175, (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (selectedWeight η (a j) (b j) (d j) k N aU)) ≤ 325540/100000 * base N
  fifth :
    (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (upperWeight η (1/4) (57/224) (265/1000) N aU) ≤ 268/1000 * base N
  sixth :
    (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (upperWeight η (57/224) (29/100) (2298/10000) N aU) ≤ 2285/1000 * base N

theorem fourth_cut :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ, ∀ j < 175, ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^(d j)⌋₊ := by
  filter_upwards [cut_level (by norm_num : (0:ℝ) ≤ 9/100) zero_lt_one
    (by norm_num : (9:ℝ)/100 * 1 < 295/1000), eventually_ge_atTop 1] with N h hN η j hj p hp
  rw [div_one,Real.rpow_one] at h
  have hd := (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt h)
  exact hd.trans_le (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN : (1:ℝ) ≤ N) (d_bounds hj).1))

set_option maxRecDepth 4096 in
theorem selected_bound :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        SelectedBound η N k aU := by
  obtain ⟨e₀,h₀,h⟩ := ordinary_bound
  refine ⟨e₀,h₀,?_⟩
  intro e he he₀ η hη hη'
  filter_upwards [h e he he₀ η hη hη',fourth_cut,eventually_gt_atTop 1]
    with N hn hc hN k hu aL aU hs
  have hr := hn k hu aL aU hs
  refine ⟨le_trans ?_ hr.fourth,hr.fifth,hr.sixth⟩
  refine sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
  have hj' := mem_range.mp hj
  have hcell := fourth_cell hj'
  exact masked_upper_le hs (by linarith only [hη']) hN hu hcell.low
    (by linarith only [hcell.low,hcell.order]) (by linarith only [(d_bounds hj').1])
    hcell.cost (hc η j hj')

end WangS4

end
end

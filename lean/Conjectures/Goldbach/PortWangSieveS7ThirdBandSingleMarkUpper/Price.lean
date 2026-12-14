import Mathlib

/- Adapted from WangS4.Ordinary and Selection in PortWangSieveS4S5S6SingleMarkUpperPremises
(Goldbach-Proofs, Apache-2.0). Recomputed for the shorter interval and level 0.56495. -/

section

/-!
A polynomial upper bound for the second term of the upper linear
sieve. The coordinate v = (t - 2) / t runs from 0 to at most 9/25.
-/
noncomputable section
namespace WangS7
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

private theorem gap_deriv {v : ℝ} (hv : v ∈ Icc (0:ℝ) (9/25)) :
    HasDerivAt gap (2 + 2*v^2 + 5/2*v^4 - (1/(1+v) - (-1)/(1-v))) v := by
  have hp : 1+v ≠ 0 := by linarith [hv.1]
  have hm : 1-v ≠ 0 := by linarith [hv.2]
  have h := hasDerivAt_id' v
  exact (logCap_deriv v).sub (((h.const_add 1).log hp).sub ((h.const_sub 1).log hm))

private theorem gap_deriv_nonneg {v : ℝ} (hv : v ∈ Icc (0:ℝ) (9/25)) : 0 ≤ deriv gap v := by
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

theorem logCap_bound {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 9/25) :
    Real.log (1+v) - Real.log (1-v) ≤ logCap v := by
  have h : MonotoneOn gap (Icc (0:ℝ) (9/25)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ hx => (gap_deriv hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (gap_deriv (interior_subset hx)).differentiableAt.differentiableWithinAt
    · exact fun _ hx => gap_deriv_nonneg (interior_subset hx)
  have h0 : gap 0 = 0 := by simp [gap, logCap]
  have hh := h (show 0 ∈ Icc (0:ℝ) (9/25) from ⟨le_rfl,by norm_num⟩) ⟨hv,hu⟩ hv
  rw [h0, gap, sub_nonneg] at hh
  exact hh

def vCoord (t : ℝ) := (t-2)/t

theorem coord_range {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 311/100) : 0 ≤ vCoord t ∧ vCoord t ≤ 9/25 := by
  have h : 0 < t := by linarith
  unfold vCoord
  exact ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith)⟩

theorem log_bound {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 311/100) : Real.log (t-1) ≤ logCap (vCoord t) := by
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

end WangS7

end
end

section

/-! Polynomial primitive bounding the integral over the interval 3 ≤ s ≤ 4.11. -/
noncomputable section
namespace WangS7
open Set MeasureTheory

def poly (v : ℝ) : ℝ :=
  v^2 + 2/3*v^3 + 2/3*v^4 + 8/15*v^5 + 19/36*v^6 + 19/42*v^7 + 5/8*v^8

def polyD (v : ℝ) : ℝ :=
  2*v + 2*v^2 + 8/3*v^3 + 8/3*v^4 + 19/6*v^5 + 19/6*v^6 + 5*v^7

theorem poly_deriv (v : ℝ) : HasDerivAt poly (polyD v) v := by
  have h := hasDerivAt_id' v
  unfold poly polyD
  convert (((((((h.pow 2).add ((h.pow 3).const_mul (2/3))).add
    ((h.pow 4).const_mul (2/3))).add ((h.pow 5).const_mul (8/15))).add
    ((h.pow 6).const_mul (19/36))).add ((h.pow 7).const_mul (19/42))).add
    ((h.pow 8).const_mul (5/8))) using 1
  ring

theorem cap_le_polyD {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 9/25) :
    logCap v ≤ polyD v * (1-v) := by
  have h : 0 ≤ 11/6 - 5*v := by linarith
  rw [← sub_nonneg, show polyD v * (1-v) - logCap v = v^7*(11/6-5*v) by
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

private theorem density_le {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 311/100) :
    Real.log (t-1)/t ≤ majorant t := by
  obtain ⟨hv,hv'⟩ := coord_range ht hu
  rw [majorant,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((log_bound ht hu).trans (cap_le_polyD hv hv')) (by linarith)

theorem integral_upper {s : ℝ} (hl : 3 ≤ s) (hu : s ≤ 411/100) :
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

end WangS7

end
end

namespace WangS7
noncomputable def a (j : ℕ) : ℝ := (390625 + 587*(j:ℝ))/2000000
noncomputable def b (j : ℕ) : ℝ := (390625 + 587*((j:ℝ)+1))/2000000
noncomputable def d (j : ℕ) : ℝ := 56495/100000 - b j
noncomputable def s (j : ℕ) : ℝ := (56494/100000 - b j)/(9/100)

theorem a_zero : a 0 = 25/128 := by norm_num [a]
theorem a_end : a 125 = 29/125 := by norm_num [a]
theorem b_next (j : ℕ) : b j = a (j+1) := by unfold b a; push_cast; ring
theorem interval_bounds {j : ℕ} (hj : j < 125) :
    25/128 ≤ a j ∧ a j < b j ∧ b j ≤ 29/125 := by
  have h : (j:ℝ) ≤ 124 := by exact_mod_cast (show j ≤ 124 by omega)
  unfold a b
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  constructor <;> linarith
theorem bd (j : ℕ) : b j + d j = 56495/100000 := by unfold d; ring
theorem d_bounds {j : ℕ} (hj : j < 125) : 33/100 ≤ d j ∧ d j ≤ 37/100 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold d
  constructor <;> linarith
theorem s_bounds {j : ℕ} (hj : j < 125) : 3 ≤ s j ∧ s j ≤ 411/100 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold s
  constructor <;> linarith
theorem s_gap (j : ℕ) : 9/100 * s j < d j := by
  unfold s d
  linarith
end WangS7
section

/-!
A directed-rounding certificate. The grid spacing is 9/25200.
All 125 terms use integer arithmetic and round up to a multiple of 10⁻¹⁰.
-/
noncomputable section
namespace WangS7
open Finset

def logPrice (x y : ℝ) := (y-x)*(x+y)/(2*x*y)
def price (j : ℕ) : ℝ :=
  4 / ((9/100)*s j) * (1+poly ((s j-3)/(s j-1))) * logPrice (a j) (b j)

namespace Grid

def X (j : ℕ) := 390625+587*j
def U (j : ℕ) := 125880+587*(124-j)
def Y (j : ℕ) := U j+540000
def V (j : ℕ) := U j+360000
def terms (u v : ℕ) : ℕ :=
  10080*v^8 + 10080*u^2*v^6 + 6720*u^3*v^5 + 6720*u^4*v^4 +
  5376*u^5*v^3 + 5320*u^6*v^2 + 4560*u^7*v + 6300*u^8
def num (j : ℕ) := 2348000000*(2*X j+587)*terms (U j) (V j)
def den (j : ℕ) := X j*(X j+587)*Y j*10080*V j^8
def roundUp (j : ℕ) := num j * 10^10 / den j + 1
def total : ℕ → ℕ
  | 0 => 0
  | n+1 => total n + roundUp n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem exact_total : total 125 = 22070502794 := by decide +kernel

theorem total_sum (n : ℕ) : total n = ∑ j ∈ range n, roundUp j := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem x_pos (j : ℕ) : 0 < X j := by unfold X; omega
theorem y_lower {j : ℕ} (_hj : j < 125) : 540000 < Y j := by unfold Y U; omega
theorem v_pos {j : ℕ} (_hj : j < 125) : 0 < V j := by unfold V; omega

theorem price_log (j : ℕ) : logPrice (a j) (b j) =
    (587*(2*(X j:ℝ)+587))/(2*X j*((X j:ℝ)+587)) := by
  have hx : 0 < (X j:ℝ) := by exact_mod_cast x_pos j
  have ha : a j = (X j:ℝ)/2000000 := by unfold a X; push_cast; ring
  have hb : b j = ((X j:ℝ)+587)/2000000 := by unfold b X; push_cast; ring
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

theorem price_fraction {j : ℕ} (hj : j < 125) :
    4 / ((9/100)*s j) = 8000000/(Y j:ℝ) ∧
    (s j-3)/(s j-1) = (U j:ℝ)/(V j:ℝ) := by
  have hy := y_lower hj
  have he : s j = (Y j:ℝ)/180000 := by
    unfold s b Y U
    push_cast [Nat.cast_sub (show j ≤ 124 by omega)]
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
    8000000/y * (u/(10080*v^8)) * ((587*(2*x+587))/(2*x*(x+587))) =
      2348000000*(2*x+587)*u/(x*(x+587)*y*10080*v^8) := by
  field_simp
  ring

theorem price_eq {j : ℕ} (hj : j < 125) :
    price j = (num j:ℝ)/(den j:ℝ) := by
  obtain ⟨he,hu⟩ := price_fraction hj
  rw [price,he,hu,terms_cast _ _ (v_pos hj),price_log,num,den]
  push_cast
  have hy : 0 < Y j := (by decide : 0 < 540000).trans (y_lower hj)
  exact rearrange (Nat.cast_pos.mpr (x_pos j)) (Nat.cast_pos.mpr hy)
    (Nat.cast_pos.mpr (v_pos hj))

theorem price_le {j : ℕ} (hj : j < 125) : price j ≤ (roundUp j:ℝ)/10^10 := by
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

theorem prices_total : (∑ j ∈ range 125, price j) ≤ 22071/10000 := by
  refine (sum_le_sum (fun j hj => Grid.price_le (mem_range.mp hj))).trans ?_
  rw [← sum_div,← Nat.cast_sum,← Grid.total_sum,Grid.exact_total]
  norm_num

end WangS7

end
end

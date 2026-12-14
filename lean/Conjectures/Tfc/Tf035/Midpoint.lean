import Conjectures.Tfc.Tf035.Bounds

namespace Tf035Proof

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

def cost (A B : ℝ → ℝ) (s : ℝ) := (A s - B s)^2 / (A s + B s)
def energy (A B : ℝ → ℝ) := ∫ s, (1-s) * cost A B s ∂seg 1
def shock (A B : ℝ → ℝ) (s : ℝ) :=
  (prefixH A s - prefixH B s)^2 / (s * (prefixH A s + prefixH B s))

def Envelope (m C : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) 1, (prefixH A s)^(m-2) ≤ C/s

variable {A B : ℝ → ℝ}

theorem cost_bounds (a : Ladder A) (b : Ladder B) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 ≤ cost A B s ∧ cost A B s ≤ A s + B s := by
  have ha := a.pos s hs
  have hb := b.pos s hs
  unfold cost
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [mul_nonneg ha.le hb.le])⟩

theorem cost_meas (a : Ladder A) (b : Ladder B) : Measurable (cost A B) :=
  ((a.meas.sub b.meas).pow_const _).div (a.meas.add b.meas)

theorem cost_int (a : Ladder A) (b : Ladder B) : Integrable (cost A B) (seg 1) := by
  refine (a.int.add b.int).mono' (cost_meas a b).aestronglyMeasurable ?_
  filter_upwards [on_seg] with s hs
  obtain ⟨hn,hu⟩ := cost_bounds a b hs
  rw [Real.norm_of_nonneg hn]
  exact hu

theorem energy_int (a : Ladder A) (b : Ladder B) :
    Integrable (fun s => (1-s) * cost A B s) (seg 1) := by
  refine (cost_int a b).mono' ((measurable_const.sub measurable_id).mul
    (cost_meas a b)).aestronglyMeasurable ?_
  filter_upwards [on_seg] with s hs
  have hn := (cost_bounds a b hs).1
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) hn)]
  exact mul_le_of_le_one_left hn (sub_le_self _ hs.1.le)

theorem energy_pos (a : Ladder A) (b : Ladder B) (hne : ¬ A =ᵐ[seg 1] B) :
    0 < energy A B := by
  have hn : ∀ᵐ s ∂seg 1, 0 ≤ (1-s)*cost A B s :=
    on_seg.mono fun _ hs => mul_nonneg (sub_nonneg.mpr hs.2.le) (cost_bounds a b hs).1
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (energy_int a b)).mp he.symm
  apply hne
  filter_upwards [on_seg,hz] with s hs hs'
  by_contra hh
  have h := mul_pos (sub_pos.mpr hs.2) (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
    (add_pos (a.pos s hs) (b.pos s hs)))
  exact h.ne' hs'

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

abbrev lo (s : ℝ) := (seg 1).restrict (Iic s)
abbrev hi (s : ℝ) := (seg 1).restrict (Ici s)
def rise (s : ℝ) := (Real.sqrt s)⁻¹
def fall (s : ℝ) := (s * Real.sqrt s)⁻¹

variable {s t : ℝ}

theorem on_lo (s : ℝ) : ∀ᵐ t ∂lo s, t ∈ Ioo (0:ℝ) 1 ∧ t ≤ s :=
  (ae_restrict_of_ae on_seg).and (ae_restrict_mem measurableSet_Iic)

theorem lo_eq (hs : s ∈ Ioo 0 1) : lo s = volume.restrict (Ioc 0 s) := by
  rw [lo,seg,Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext t
  simp only [mem_inter_iff,mem_Ioo,mem_Iic,mem_Ioc]
  exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt hs.2⟩⟩

theorem lo_length (hs : s ∈ Ioo 0 1) : (lo s).real univ = s := by
  rw [lo_eq hs,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hs.1.le]

theorem hi_eq (hs : s ∈ Ioo 0 1) : hi s = volume.restrict (Ioc s 1) := by
  rw [hi,seg,Measure.restrict_restrict measurableSet_Ici]
  refine Eq.trans ?_ (Measure.restrict_congr_set Ico_ae_eq_Ioc)
  congr 1
  ext t
  simp only [mem_inter_iff,mem_Ioo,mem_Ici,mem_Ico]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans_le h.1,h.2⟩⟩

theorem hi_length (hs : s ∈ Ioo 0 1) : (hi s).real univ = 1-s := by
  rw [hi_eq hs,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2.le)]

theorem rise_spec (hs : s ∈ Ioo 0 1) :
    Integrable rise (lo s) ∧ (∫ t, rise t ∂lo s) = 2 * Real.sqrt s := by
  have he : (∫ t, rise t ∂lo s) = 2 * Real.sqrt s := by
    rw [lo_eq hs]
    have hi : rise =ᵐ[volume.restrict (Ioc 0 s)] fun t => t^(-(1/2:ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [rise,Real.sqrt_eq_rpow,Real.rpow_neg ht.1.le]
    rw [integral_congr_ae hi,← intervalIntegral.integral_of_le hs.1.le,
      integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ))),
      show -(1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),
      Real.sqrt_eq_rpow]
    ring
  refine ⟨?_,he⟩
  by_contra hx
  rw [integral_undef hx] at he
  exact (mul_pos two_pos (Real.sqrt_pos_of_pos hs.1)).ne he

theorem fall_spec (hs : s ∈ Ioo 0 1) :
    Integrable fall (hi s) ∧ (∫ t, fall t ∂hi s) = 2 * ((Real.sqrt s)⁻¹-1) := by
  have he : (∫ t, fall t ∂hi s) = 2 * ((Real.sqrt s)⁻¹-1) := by
    rw [hi_eq hs]
    have hi' : fall =ᵐ[volume.restrict (Ioc s 1)] fun t => t^(-(3/2:ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := hs.1.trans ht.1
      rw [fall,Real.sqrt_eq_rpow,Real.rpow_neg ht'.le,
        show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add ht',Real.rpow_one]
    have hz : (0:ℝ) ∉ uIcc s 1 := by rw [uIcc_of_le hs.2.le]; exact fun hh => hs.1.not_ge hh.1
    rw [integral_congr_ae hi',← intervalIntegral.integral_of_le hs.2.le,
      integral_rpow (Or.inr ⟨(by norm_num : -(3/2:ℝ) ≠ -1),hz⟩),
      show -(3/2:ℝ)+1 = -(1/2) by norm_num,Real.one_rpow,
      Real.rpow_neg hs.1.le,Real.sqrt_eq_rpow]
    ring
  refine ⟨?_,he⟩
  by_contra hx
  rw [integral_undef hx] at he
  have hh : Real.sqrt s < 1 := by simpa using Real.sqrt_lt_sqrt hs.1.le hs.2
  exact (mul_pos two_pos (sub_pos.mpr ((one_lt_inv₀ (Real.sqrt_pos_of_pos hs.1)).mpr hh))).ne he

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {A : ℝ → ℝ} {m r C s : ℝ}

def Distribution {N : ℕ} (m C : ℝ) (f : Profile N) : Prop :=
  ∀ t : ℝ, 0 < t → t^(m-1) * breadth f t ≤ C

theorem grain_power (a : Ladder A) (hr : 0 < r) (s : ℝ) :
    Integrable (fun t => A t * prefixH A t ^ (r-1)) (lo s) ∧
    (∫ t, A t * prefixH A t ^ (r-1) ∂lo s) = prefixH A s ^ r / r := by
  let B := (Iic s).indicator A
  have hB : Integrable B (seg 1) := a.int.indicator measurableSet_Iic
  have hn : 0 ≤ᵐ[seg 1] B := by
    filter_upwards [a.nn] with t ht
    unfold B
    by_cases h : t ∈ Iic s
    · rwa [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      exact le_rfl
  have hp (t : ℝ) (ht : t ≤ s) : prefixH B t = prefixH A t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    exact indicator_of_mem (Iic_subset_Iic.mpr ht hu) _
  have he : (fun t => B t * prefixH B t ^ (r-1)) =
      (Iic s).indicator (fun t => A t * prefixH A t ^ (r-1)) := by
    funext t
    unfold B
    by_cases ht : t ∈ Iic s
    · rw [indicator_of_mem ht,indicator_of_mem ht,hp t ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,zero_mul]
  obtain ⟨hi,hj⟩ := prefix_power hr hB hn
  rw [he,integrable_indicator_iff measurableSet_Iic] at hi
  rw [he,integral_indicator measurableSet_Iic,
    show (∫ t, B t ∂seg 1) = prefixH A s from integral_indicator measurableSet_Iic] at hj
  exact ⟨hi,hj⟩

theorem nested_breadth (a : Ladder A) (hN : 1 ≤ N) (hs : s ∈ Ioo 0 1) :
    (A s)⁻¹ ≤ breadth (layer N A) (prefixH A s / 2) := by
  let S := ball (0 : Space N) (volumeRadius N (ENNReal.ofReal (A s)⁻¹))
  have hsub : S ⊆ {x : Space N | prefixH A s/2 < layer N A x} := by
    intro x hx
    refine (half_lt_self (a.pre_pos hs)).trans_le ?_
    rw [prefixH,← integral_indicator measurableSet_Iic]
    apply integral_mono_ae (a.int.indicator measurableSet_Iic) (a.point_int x)
    filter_upwards [on_seg] with t ht
    by_cases hts : t ∈ Iic s
    · rw [indicator_of_mem hts]
      exact (indicator_of_mem
        (ball_subset_ball (rad_mono N (a.pos t ht) (a.mono ht hs hts)) hx)
        (fun _ => A t)).symm.le
    · rw [indicator_of_notMem hts]
      exact (atom_bounds N (a.pos t ht) x).1
  have he : (lebesgue N S).toReal = (A s)⁻¹ := by
    rw [show lebesgue N S = _ from volumeRadius_ball_measure hN ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (inv_pos.mpr (a.pos s hs)).le]
  exact he.symm.le.trans (ENNReal.toReal_mono (superlevelDistribution_lt_top (a.l2 hN)
    (half_pos (a.pre_pos hs))).ne (measure_mono hsub))

theorem grain_lower (a : Ladder A) (hN : 1 ≤ N) (hm' : m ≤ 2)
    (hc : 0 < C) (hd : Distribution m C (layer N A)) (hs : s ∈ Ioo 0 1) :
    1/(2*C) ≤ A s * prefixH A s^(2-m-1) := by
  have hx := a.pre_pos hs
  have hy := a.pos s hs
  have hb := half_pos hx
  have hl := (mul_le_mul_of_nonneg_left (nested_breadth a hN hs)
    (Real.rpow_pos_of_pos hb (m-1)).le).trans (hd _ hb)
  have htmp : prefixH A s^(m-1) ≤ C*A s*2 := by
    rw [← div_eq_mul_inv,Real.div_rpow hx.le two_pos.le] at hl
    have hh := (div_le_iff₀ hy).mp hl
    have hv := (div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)).mp hh
    exact hv.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
          (by linarith : m - 1 ≤ 1))) (mul_pos hc hy).le)
  rw [show 2-m-1 = -(m-1) by ring,Real.rpow_neg hx.le,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [htmp]

theorem from_distribution (a : Ladder A) (hN : 1 ≤ N)
    (hm' : m ≤ 3/2)
    (hc : 0 < C) (hd : Distribution m C (layer N A)) : Envelope m (4*C) A := by
  intro s hs
  have hr : 0 < 2-m := by linarith
  obtain ⟨hi,he⟩ := grain_power a hr s
  have h := integral_mono_ae (integrable_const (1/(2*C))) hi ((on_lo s).mono fun _ ht =>
    grain_lower a hN (by linarith) hc hd ht.1)
  rw [he,integral_const,lo_length hs,smul_eq_mul] at h
  have hx := a.pre_pos hs
  have hs' := hs.1
  rw [show m-2 = -(2-m) by ring,Real.rpow_neg hx.le,← one_div,
    div_le_div_iff₀ (by positivity) hs']
  field_simp at h
  nlinarith only [h,mul_le_mul_of_nonneg_left hm' hs'.le]

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {r x y C s : ℝ}

theorem power_tangent (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    x^r - y^r ≤ r * y^(r-1) * (x-y) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hr (sub_nonneg.mpr hr') hx.le hy.le
    (by ring : r+(1-r)=1)
  have hl := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hy (r-1)).le
  have h1 : y^(1-r)*y^(r-1) = 1 := by
    rw [← Real.rpow_add hy,show 1-r+(r-1)=0 by ring,Real.rpow_zero]
  have h2 : y * y^(r-1) = y^r := by
    rw [mul_comm,← Real.rpow_add_one hy.ne',sub_add_cancel]
  rw [mul_assoc,h1,mul_one] at hl
  rw [← h2]
  linarith only [hl]

theorem power_step (hx : 0 < x) (r : ℝ) :
    x^(r-1)*x = x^r := by rw [← Real.rpow_add_one hx.ne',sub_add_cancel]

theorem loss_ordered (hr : 0 ≤ r) (hr' : r ≤ 1) (hy : 0 < y) (hyx : y ≤ x)
    (hs : 0 < s) (hB : y^(r-1) ≤ C/s) :
    ((x+y)/2)^r - (x^r+y^r)/2 ≤ r*C/2 * ((x-y)^2/(s*(x+y))) ∧
    (x^r-y^r)^2 ≤ r*C * ((x-y)^2/(s*(x+y))) * (x^r+y^r) := by
  have hx := hy.trans_le hyx
  have hz := half_pos (add_pos hx hy)
  have hp := Real.rpow_le_rpow hy.le hyx hr
  have hq := Real.rpow_le_rpow_of_nonpos hy hyx (sub_nonpos.mpr hr')
  have hdiff := sub_nonneg.mpr hyx
  have hB' : (y^(r-1)-x^(r-1))*(x+y) ≤ 2*(C/s)*(x-y) := by
    have hc : y^(r-1)*y ≤ x^(r-1)*x := by rw [power_step hx,power_step hy]; exact hp
    nlinarith only [hc,mul_le_mul_of_nonneg_right hB hdiff,
      mul_nonneg (sub_nonneg.mpr hq) hdiff]
  constructor
  · have h₁ := power_tangent hr hr' hz hx
    have h₂ := power_tangent hr hr' hz hy
    have h₃ := mul_le_mul_of_nonneg_right hB' (mul_nonneg hr hdiff)
    refine le_trans (b := r/4*((y^(r-1)-x^(r-1))*(x-y))) (by linarith only [h₁,h₂]) ?_
    field_simp at h₃ ⊢
    linarith only [h₃]
  · have hc : x^r*y ≤ y^r*x := by
      rw [← power_step hx,← power_step hy]
      exact by nlinarith only [mul_le_mul_of_nonneg_right hq (mul_pos hx hy).le]
    have h₄ : (x^r-y^r)*(x+y) ≤ (x^r+y^r)*(x-y) := by linarith only [hc]
    have h₅ : x^r-y^r ≤ r*(C/s)*(x-y) :=
      (power_tangent hr hr' hx hy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB hr) hdiff)
    have h₆ := mul_le_mul h₅ h₄ (mul_nonneg (sub_nonneg.mpr hp) (add_pos hx hy).le)
      ((sub_nonneg.mpr hp).trans h₅)
    field_simp at h₆ ⊢
    linarith only [h₆]

theorem loss_all (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) (hA : x^(r-1) ≤ C/s) (hB : y^(r-1) ≤ C/s) :
    ((x+y)/2)^r - (x^r+y^r)/2 ≤ r*C/2 * ((x-y)^2/(s*(x+y))) ∧
    (x^r-y^r)^2 ≤ r*C * ((x-y)^2/(s*(x+y))) * (x^r+y^r) := by
  rcases le_total y x with h|h
  · exact loss_ordered hr hr' hy h hs hB
  · rw [add_comm x y,add_comm (x^r) (y^r),sub_sq_comm x y,sub_sq_comm (x^r) (y^r)]
    exact loss_ordered hr hr' hx h hs hA

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


theorem top_gain (hn : 2 ≤ n) (hy : 0 < y) (hxy : y ≤ x)
    (hD : 1 ≤ D) (hxD : x ≤ D) (hx : 1/D ≤ x^n) :
    (x-y)^2/(4*D^3) ≤ (x^n + y^n)/2 - ((x+y)/2)^n := by
  have hp := hy.trans_le hxy
  have hd := zero_lt_one.trans_le hD
  have hs : 1 ≤ n/2 := by linarith
  have hz := half_pos (add_pos hp hy)
  have hl := (convexOn_rpow hs).2 (mem_Ici.mpr hp.le) (mem_Ici.mpr hy.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show 1/2*x+1/2*y=(x+y)/2 by ring] at hl
  have hsquare (a : ℝ) (ha : 0 < a) : (a^(n/2))^2 = a^n := by
    rw [← Real.rpow_mul_natCast ha.le,show n/2*↑(2:ℕ)=n by push_cast;ring]
  have ht := pow_le_pow_left₀ (Real.rpow_pos_of_pos hz (n/2)).le hl 2
  rw [hsquare _ hz] at ht
  have hu : y^(n/2) ≤ x^(n/2)*(y/x) := by
    have ha := Real.rpow_le_rpow_of_exponent_ge (div_pos hy hp)
      ((div_le_one hp).mpr hxy) hs
    rw [Real.div_rpow hy.le hp.le,Real.rpow_one] at ha
    exact (div_le_iff₀ (by positivity)).mp ha |>.trans_eq (mul_comm _ _)
  have hv : x^(n/2)*(x-y)/x ≤ x^(n/2)-y^(n/2) := by
    field_simp at hu ⊢
    linarith only [hu]
  have hw := pow_le_pow_left₀ (div_nonneg
    (mul_nonneg (Real.rpow_pos_of_pos hp (n/2)).le (sub_nonneg.mpr hxy)) hp.le) hv 2
  rw [div_pow,mul_pow,hsquare _ hp] at hw
  have hb : 1/D^3 ≤ x^n/x^2 := by
    refine le_trans (b := 1/D/D^2) (le_of_eq (by ring)) ?_
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hp.le hxD _))
  have hj := mul_le_mul_of_nonneg_right hb (sq_nonneg (x-y))
  have hj' : (x-y)^2/(4*D^3) ≤ (x^(n/2)-y^(n/2))^2/4 := by
    rw [show (x-y)^2/(4*D^3)=(1/D^3*(x-y)^2)/4 by ring]
    exact div_le_div_of_nonneg_right (hj.trans
      ((div_mul_eq_mul_div _ _ _).le.trans hw)) (by norm_num)
  refine hj'.trans ?_
  nlinarith only [ht,hsquare _ hp,hsquare _ hy]

theorem high_loss (hn : 2 ≤ n) (hy : 0 < y) (hxy : y ≤ x)
    (hD : 1 ≤ D) (hxD : x ≤ D) (hx : 1/D ≤ x^n) (hy' : 1 ≤ 4*D^6*y)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hsmall : d*(8*D^10) ≤ 1) :
    ((x+y)/2)^d + ((x+y)/2)^n ≤ (x^d+y^d)/2 + (x^n+y^n)/2 := by
  have hp := hy.trans_le hxy
  have hdp := zero_lt_one.trans_le hD
  have h1 : 1/D ≤ x := by
    rcases le_total x 1 with h|h
    · exact hx.trans ((Real.rpow_le_rpow_of_exponent_ge hp h (by linarith : 1 ≤ n)).trans_eq
      (Real.rpow_one _))
    · exact ((div_le_one hdp).mpr hD).trans h
  have h2 : y^(d-1) ≤ 4*D^6 / 1 := by
    rw [div_one]
    rcases le_total y 1 with h|h
    · refine le_trans (Real.rpow_le_rpow_of_exponent_ge hy h (by linarith : -1 ≤ d-1)) ?_
      rw [Real.rpow_neg_one,← one_div]
      exact (div_le_iff₀ hy).mpr hy'
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (sub_nonpos.mpr hd')).trans
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD))
  have hl := (loss_ordered hd hd' hy hxy zero_lt_one h2).1
  have h3 : 1 ≤ D*(x+y) := by rw [div_le_iff₀ hdp] at h1;nlinarith
  have h4 : d*(4*D^6)/2 * ((x-y)^2/(1*(x+y))) ≤ (x-y)^2/(4*D^3) := by
    rw [one_mul,show (x-y)^2/(4*D^3)=(1/(4*D^3))*(x-y)^2 by ring,← mul_div_assoc,
      mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    field_simp
    apply le_of_mul_le_mul_right _ hdp
    nlinarith only [hsmall,h3]
  linarith only [hl,h4,top_gain hn hy hxy hD hxD hx]

end Strict
end Height036
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {A B : ℝ → ℝ} {s t : ℝ}

theorem rise_above (ht : 0 < t) (hst : t ≤ s/4) :
    2 / Real.sqrt s ≤ rise t := by
  have h := Real.sqrt_le_sqrt hst
  have hs : 0 < s := by linarith
  rw [Real.sqrt_div hs.le,show Real.sqrt 4 = 2 by norm_num] at h
  rw [rise,← one_div,(div_le_div_iff₀ (by positivity) (by positivity))]
  linarith

theorem rise_below (hs : 0 < s) (hst : s/4 ≤ t) :
    rise t ≤ 2 / Real.sqrt s := by
  have h := Real.sqrt_le_sqrt hst
  have ht : 0 < t := by linarith
  rw [Real.sqrt_div hs.le,show Real.sqrt 4 = 2 by norm_num] at h
  rw [rise,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rise_int (a : Ladder A) (hs : s ∈ Ioo 0 1) :
    Integrable (fun t => A t * rise t) (lo s) := by
  refine ((rise_spec hs).1.const_mul (A s)).mono' (a.meas.mul
    (measurable_id.sqrt.inv)).aestronglyMeasurable ?_
  filter_upwards [on_lo s] with t ht
  have hn : 0 ≤ rise t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (a.pos t ht.1).le hn)]
  exact mul_le_mul_of_nonneg_right (a.mono ht.1 hs ht.2) hn

theorem rise_upper (a : Ladder A) (hs : s ∈ Ioo 0 1) :
    (∫ t, A t * rise t ∂lo s) ≤ 2 / Real.sqrt s * prefixH A s := by
  let c := 2 / Real.sqrt s
  let z := A (s/4)
  have h₀ := hs.1
  have h₁ := hs.2
  have hq : s/4 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hv : ∀ᵐ t ∂lo s, A t * rise t - c * A t ≤ z * (rise t-c) := by
    filter_upwards [on_lo s] with t ht
    rcases le_total t (s/4) with ht' | ht'
    · have hle : A t ≤ z := a.mono ht.1 hq ht'
      have hge : c ≤ rise t := rise_above ht.1.1 ht'
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hge)]
    · have hle : z ≤ A t := a.mono hq ht.1 ht'
      have hge : rise t ≤ c := rise_below h₀ ht'
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hge)]
  have hA : Integrable A (lo s) := a.int.integrableOn
  have hu := integral_mono_ae ((rise_int a hs).sub (hA.const_mul c))
    (((rise_spec hs).1.sub (integrable_const c)).const_mul z) hv
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (rise_int a hs) (hA.const_mul c),integral_const_mul,
    integral_const_mul,integral_sub (rise_spec hs).1 (integrable_const c),
    (rise_spec hs).2,integral_const,lo_length hs,smul_eq_mul] at hu
  have he : s*c = 2 * Real.sqrt s := by
    unfold c
    field_simp
    nlinarith only [Real.sq_sqrt h₀.le]
  rw [he,sub_self,mul_zero] at hu
  exact sub_nonpos.mp hu

def weighted (A B : ℝ → ℝ) (t : ℝ) := Real.sqrt t * cost A B t

theorem weighted_int (a : Ladder A) (b : Ladder B) :
    Integrable (weighted A B) (seg 1) := by
  refine (cost_int a b).mono' (measurable_id.sqrt.mul (cost_meas a b)).aestronglyMeasurable ?_
  filter_upwards [on_seg] with t ht
  have h := (cost_bounds a b ht).1
  rw [weighted,Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h)]
  exact mul_le_of_le_one_left h (by simpa using Real.sqrt_le_sqrt ht.2.le)

theorem weighted_nn (a : Ladder A) (b : Ladder B) (ht : t ∈ Ioo 0 1) :
    0 ≤ weighted A B t := mul_nonneg (Real.sqrt_nonneg _) (cost_bounds a b ht).1

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {A B : ℝ → ℝ} {s t : ℝ}

theorem one_scale (a : Ladder A) (b : Ladder B) (ht : t ∈ Ioo 0 1) (u : ℝ) :
    2*u*(A t-B t) ≤ weighted A B t + u^2*(A t * rise t+B t * rise t) := by
  have h0 := Real.sqrt_pos_of_pos ht.1
  have h1 := add_pos (a.pos t ht) (b.pos t ht)
  unfold weighted cost rise
  field_simp
  nlinarith only [sq_nonneg (Real.sqrt t*(A t-B t)-u*(A t+B t))]

theorem pre_scale (a : Ladder A) (b : Ladder B) (hs : s ∈ Ioo 0 1) (u : ℝ) :
    2*u*(prefixH A s-prefixH B s) ≤ prefixH (weighted A B) s +
      u^2*(2/Real.sqrt s*(prefixH A s+prefixH B s)) := by
  have hA : Integrable A (lo s) := a.int.integrableOn
  have hB : Integrable B (lo s) := b.int.integrableOn
  have hW : Integrable (weighted A B) (lo s) := (weighted_int a b).integrableOn
  have ha := rise_int a hs
  have hb := rise_int b hs
  have hF : Integrable (fun x => A x * rise x + B x * rise x) (lo s) := ha.add hb
  have hh := integral_mono_ae ((hA.sub hB).const_mul (2*u))
    (hW.add (hF.const_mul (u^2)))
      ((on_lo s).mono fun _ ht => one_scale a b ht.1 u)
  simp only [Pi.sub_apply,Pi.add_apply] at hh
  rw [integral_const_mul,integral_sub hA hB,integral_add hW (hF.const_mul _),
    integral_const_mul,integral_add ha hb] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  rw [mul_add]
  exact add_le_add (rise_upper a hs) (rise_upper b hs)

theorem cauchy_row (a : Ladder A) (b : Ladder B) (hs : s ∈ Ioo 0 1) :
    shock A B s ≤ 2 * (fall s * prefixH (weighted A B) s) := by
  let d := prefixH A s-prefixH B s
  let V := 2/Real.sqrt s*(prefixH A s+prefixH B s)
  have hs0 := hs.1
  have hv := add_pos (a.pre_pos hs) (b.pre_pos hs)
  have hv' : 0 < V := by unfold V; positivity
  have h := pre_scale a b hs (d/V)
  change 2*(d/V)*d ≤ prefixH (weighted A B) s + (d/V)^2*V at h
  have h' : d^2 ≤ V * prefixH (weighted A B) s := by
    field_simp at h
    linarith only [h]
  change d^2/(s*(prefixH A s+prefixH B s)) ≤ _
  apply (div_le_iff₀ (mul_pos hs0 hv)).mpr
  refine h'.trans_eq ?_
  unfold V fall
  field_simp

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Height036
variable {N : ℕ} {α p q c r s t a b C D γ L : ℝ} {u v : Profile N}

open Height033
variable {A B : ℝ → ℝ} {m : ℝ}

theorem layer_power (hN : 1 ≤ N) (hm : 1 < m) (a : Ladder A) :
    MemLp (layer N A) (ENNReal.ofReal m) volume ∧ Integrable (weight m A) (seg 1) := by
  have hm' := zero_lt_one.trans hm
  have hn := sub_pos.mpr hm
  have hi : Integrable (fun x => |layer N A x|^m) volume := by
    refine ((a.mass hN).1.mul_const ((∫ s, A s ∂seg 1)^(m-1))).mono'
      ((a.layer_meas N).abs.pow_const m).aestronglyMeasurable (.of_forall fun x => ?_)
    have hx := a.nonneg (N:=N) x
    have he := Real.rpow_add_of_nonneg hx zero_le_one hn.le
    rw [show 1+(m-1) = m by ring,Real.rpow_one] at he
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg hx,he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (a.bound x) hn.le) hx
  refine ⟨?_,(a.moments hN hm').1.mp hi⟩
  apply (integrable_norm_rpow_iff (a.layer_meas N).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hm').ne' ENNReal.ofReal_ne_top).mp
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hm'.le] using hi

theorem layer_candidate {N : ℕ} {A : ℝ → ℝ} {p q : ℝ} (hN : 1 ≤ N)
    (hp : 1 < p) (hp' : p < 2) (hq : 4 < q) (a : Ladder A) :
    Candidate p q (layer N A) ∧ 0 < charge p q (layer N A) ∧
      Integrable (fun s => (prefixH A s)^(2/p-1) + (prefixH A s)^(q/p-1)) (seg 1) ∧
      charge p q (layer N A) =
        (∫ s, (prefixH A s)^(2/p-1) + (prefixH A s)^(q/p-1) ∂seg 1)/p := by
  have hp0 := zero_lt_one.trans hp
  have hq0 : 0 < q := by linarith
  have hm := (one_lt_div hp0).mpr hp'
  have hn := (one_lt_div hp0).mpr (show p < q by linarith)
  obtain ⟨hl,hi⟩ := layer_power hN hm a
  obtain ⟨hl',hi'⟩ := layer_power hN hn a
  have ha := (a.moments hN (zero_lt_one.trans hm)).2 hi
  have hb := (a.moments hN (zero_lt_one.trans hn)).2 hi'
  have hne : ¬ layer N A =ᵐ[volume] (fun _ => 0) := by
    intro h
    have hz := (a.mass hN).2
    rw [integral_congr_ae h,integral_zero] at hz
    exact zero_ne_one hz
  refine ⟨⟨.of_forall (fun _ => a.nonneg _),hl,hl',hne⟩,?_,hi.add hi',?_⟩
  · rw [charge,ha,hb]
    have h₁ := a.weight_pos _ hi
    have h₂ := a.weight_pos _ hi'
    positivity
  · change charge p q (layer N A) = (∫ s, weight (2/p) A s + weight (q/p) A s ∂seg 1)/p
    rw [charge,ha,hb,integral_add hi hi']
    field_simp

theorem layer_blend_step {x y e : ℝ} (hx : 0 < x) (hy : 0 < y) (he : 0 ≤ e) :
    ((x+y)/2)^e ≤ x^e + y^e := by
  rcases le_total x y with h|h
  · exact (Real.rpow_le_rpow (by positivity) (by linarith : (x+y)/2 ≤ y) he).trans
      (le_add_of_nonneg_left (by positivity))
  exact (Real.rpow_le_rpow (by positivity) (by linarith : (x+y)/2 ≤ x) he).trans
    (le_add_of_nonneg_right (by positivity))

theorem charge_blend_le {N : ℕ} {A B : ℝ → ℝ} {p q : ℝ} (hN : 1 ≤ N) (hp : 1 < p)
    (hp' : p < 2) (hq : 4 < q) (a : Ladder A) (b : Ladder B) :
    charge p q (layer N (blend A B)) ≤ charge p q (layer N A) + charge p q (layer N B) := by
  have hp0 := zero_lt_one.trans hp
  have hm := sub_nonneg.mpr ((one_lt_div hp0).mpr hp').le
  have hn := sub_nonneg.mpr ((one_lt_div hp0).mpr (show p < q by linarith)).le
  obtain ⟨_,_,hi,ha⟩ := layer_candidate hN hp hp' hq a
  obtain ⟨_,_,hj,hb⟩ := layer_candidate hN hp hp' hq b
  obtain ⟨_,_,hk,hc⟩ := layer_candidate hN hp hp' hq (a.mid b)
  rw [ha,hb,hc,← add_div,← integral_add hi hj]
  apply div_le_div_of_nonneg_right _ hp0.le
  apply integral_mono_ae hk (hi.add hj)
  filter_upwards [on_seg] with s hs
  rw [a.pre_mid b s,Pi.add_apply,add_add_add_comm]
  exact add_le_add (layer_blend_step (a.pre_pos hs) (b.pre_pos hs) hm)
    (layer_blend_step (a.pre_pos hs) (b.pre_pos hs) hn)

end Height036
end
end

section
noncomputable section
namespace Height036

lemma charge_tangent {t z k : ℝ} (ht : 0 < t) (hz : 0 < z) (hk : 0 < k) :
    z^(1+k) + (1+k)*z^k*(t-z) ≤ t^(1+k) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ t/z-1 by linarith [div_pos ht hz]) (show 1 ≤ 1+k by linarith)
  rw [show 1+(t/z-1)=t/z by ring,Real.div_rpow ht.le hz.le] at h
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos hz _)).mp h
  refine le_trans (le_of_eq ?_) h'
  rw [Real.rpow_add hz,Real.rpow_one]
  field_simp

theorem charge_step {x y z M L p E k : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hM : 0 < M) (hL : 1 ≤ L)
    (hp : 1 < p) (he : 0 ≤ E) (hk : 0 < k) (hk' : k ≤ 1)
    (h1 : M*x^k ≤ 2*p*L) (h2 : M*y^k ≤ 2*p*L)
    (hz' : z ≤ x+y) (hl : z - (x+y)/2 ≤ E/p) :
    M*z^(1+k) ≤ (M*x^(1+k)+M*y^(1+k))/2 + 8*L*E := by
  have hp₀ := zero_lt_one.trans hp
  have hL₀ := zero_lt_one.trans_le hL
  have hmax : M*(max x y)^k ≤ 2*p*L := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hz₂ : z ≤ 2*max x y := by linarith [le_max_left x y,le_max_right x y]
  have hmax₀ := hx.trans_le (le_max_left x y)
  have hm : M*z^k ≤ 4*p*L := calc
    _ ≤ M*(2*max x y)^k :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le hz₂ hk.le) hM.le
    _ = (2:ℝ)^k*(M*(max x y)^k) := by rw [Real.mul_rpow (by norm_num) hmax₀.le];ring
    _ ≤ 2*(2*p*L) := mul_le_mul
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hk').trans_eq
        (Real.rpow_one _)) hmax (by positivity) (by norm_num)
    _ = _ := by ring
  have hprod : (1+k)*(M*z^k) ≤ 8*p*L :=
    (mul_le_mul (by linarith : 1+k ≤ 2) hm (by positivity) (by norm_num)).trans_eq (by ring)
  have hdelta : (1+k)*(M*z^k)*(z-(x+y)/2) ≤ 8*L*E := calc
    _ ≤ (1+k)*(M*z^k)*(E/p) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 8*p*L*(E/p) := mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = _ := by field_simp
  linarith only [hdelta,mul_le_mul_of_nonneg_left (charge_tangent hx hz hk) hM.le,
    mul_le_mul_of_nonneg_left (charge_tangent hy hz hk) hM.le]

end Height036
end
end

section
noncomputable section
namespace Height036.Ray
variable {N : ℕ} {α : ℝ}
theorem beta_pos (hN : 2 ≤ N) (hα' : α < (N:ℝ)) : 0 < beta N α := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < N)).mpr (by linarith))

theorem beta_lt (hN : 2 ≤ N) (hα : 0 < α) : beta N α < 1 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact sub_lt_self _ (div_pos hα (by linarith))

end Height036.Ray
end
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


structure Mild (e n D : ℝ) (A : ℝ → ℝ) : Prop where
  ladder : Ladder A
  mass : (∫ t, A t ∂seg 1) ≤ D
  low : ∀ s ∈ Ioo 0 1, (prefixH A s)^e ≤ D*A s
  high : ∀ s ∈ Ioo 0 1, (prefixH A s)^n < 1/D → A s ≤ D*(prefixH A s)^e

theorem mild_of_reg (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ)) (hC : 1 ≤ C)
    (ha : Reg N α p q C A) : Mild ((2/p-1)/(beta N α)) (q/p-1) (C^((beta N α)⁻¹)) A := by
  have hb := Ray.beta_pos hN hα'
  have hδ := (one_le_inv₀ hb).mpr (Ray.beta_lt hN hα).le
  have hc := zero_lt_one.trans_le hC
  have hu : C ≤ C^((beta N α)⁻¹) :=
    (Real.rpow_one C).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hC hδ)
  refine ⟨ha.ladder,ha.mass.trans hu,?_,?_⟩
  · intro s hs
    have hx := ha.ladder.pre_pos hs
    have hy := ha.ladder.pos s hs
    have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos hx _).le (ha.low s hs) (inv_pos.mpr hb).le
    rw [Real.mul_rpow hc.le (by positivity),Real.rpow_rpow_inv hy.le hb.ne',
      ← Real.rpow_mul hx.le,← div_eq_mul_inv] at h
    exact h
  · intro s hs hn'
    have hx := ha.ladder.pre_pos hs
    have hy := ha.ladder.pos s hs
    have h := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy _).le
      (ha.high s hs (hn'.trans_le (one_div_le_one_div_of_le hc hu))) (inv_pos.mpr hb).le
    rw [Real.mul_rpow hc.le (by positivity),Real.rpow_rpow_inv hy.le hb.ne',
      ← Real.rpow_mul hx.le,← div_eq_mul_inv] at h
    exact h

theorem pre_peak (a : Ladder A) (hs : s ∈ Ioo 0 1) :
    prefixH A s ≤ s*A s := by
  have h := integral_mono_ae (show Integrable A (lo s) from a.int.integrableOn)
    (integrable_const (A s)) ((on_lo s).mono fun t ht => a.mono ht.1 hs ht.2)
  rw [integral_const,lo_length hs,smul_eq_mul] at h
  exact h

theorem Mild.pre_line (a : Mild e n D A) (hs : s ∈ Ioo 0 1) : prefixH A s ≤ s*D := by
  have hl := integral_mono_ae (integrable_const (A s) : Integrable _ (hi s))
    (show Integrable A (hi s) from a.ladder.int.integrableOn)
    (by filter_upwards [ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae on_seg]
          with t ht ht';exact a.ladder.mono hs ht' ht)
  rw [integral_const,hi_length hs,smul_eq_mul] at hl
  have hid : prefixH A s + (∫ t, A t ∂hi s) = ∫ t, A t ∂seg 1 := by
    rw [prefixH,hi,← setIntegral_congr_set Iio_ae_eq_Iic,← compl_Iio,integral_add_compl measurableSet_Iio a.ladder.int]
  nlinarith only [pre_peak a.ladder hs, mul_le_mul_of_nonneg_left hl hs.1.le,
    mul_le_mul_of_nonneg_left (hid.trans_le a.mass) hs.1.le,
    mul_le_mul_of_nonneg_left (pre_peak a.ladder hs) (sub_nonneg.mpr hs.2.le)]

theorem Mild.root_lower (a : Mild e n D A) (hD : 1 ≤ D) (he : e ≤ 1/2)
    (hs : s ∈ Ioo 0 1) : s ≤ 2*D*(prefixH A s)^(1-e) := by
  have hd := zero_lt_one.trans_le hD
  have hr : 0 < 1-e := by linarith
  obtain ⟨hi,hj⟩ := grain_power a.ladder hr s
  have hle : ∀ᵐ t ∂lo s, 1/D ≤ A t * (prefixH A t)^(1-e-1) := by
    filter_upwards [on_lo s] with t ht
    have hx := a.ladder.pre_pos ht.1
    rw [show 1-e-1= -e by ring,Real.rpow_neg hx.le,← div_eq_mul_inv,
      div_le_div_iff₀ hd (by positivity),one_mul,mul_comm (A t)]
    exact a.low t ht.1
  have h := integral_mono_ae (integrable_const _) hi hle
  rw [integral_const,lo_length hs,smul_eq_mul,hj] at h
  field_simp at h
  nlinarith only [h,mul_le_mul_of_nonneg_right he hs.1.le]

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


theorem Mild.pre_small (a : Mild e n D A) (hD : 1 ≤ D) (he : e ≤ 1/2)
    (hs : s ∈ Ioo 0 1) : s^2 ≤ 4*D^2*prefixH A s := by
  have hd := zero_lt_one.trans_le hD
  have hx := a.ladder.pre_pos hs
  rcases le_total (prefixH A s) 1 with h|h
  · have ht := (a.root_lower hD he hs).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx h
        (by linarith : 1/2 ≤ 1-e)) (by positivity))
    rw [← Real.sqrt_eq_rpow] at ht
    have hn := pow_le_pow_left₀ hs.1.le ht 2
    rw [mul_pow,Real.sq_sqrt hx.le] at hn
    linarith only [hn]
  · have h1 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4) (one_le_pow₀ (n:=2) hD)) h
    exact (pow_le_one₀ hs.1.le hs.2.le).trans h1

theorem Mild.pre_small_upper (a : Mild e n D A) (hs : s ∈ Ioo 0 1)
    (ha : (prefixH A s)^n < 1/D) : (prefixH A s)^(1-e) ≤ D*s := by
  have h := (pre_peak a.ladder hs).trans (mul_le_mul_of_nonneg_left (a.high s hs ha) hs.1.le)
  have hx := a.ladder.pre_pos hs
  rw [Real.rpow_sub hx,Real.rpow_one,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem Mild.cross (a : Mild e n D A) (b : Mild e n D B)
    (hD : 1 ≤ D) (he0 : 0 ≤ e) (he : e ≤ 1/2)
    (hs : s ∈ Ioo 0 1) (hb : (prefixH B s)^n < 1/D) :
    B s ≤ 2*D^3*(prefixH A s)^e := by
  have hd := zero_lt_one.trans_le hD
  have hr : 0 < 1-e := by linarith
  have hx := a.ladder.pre_pos hs
  have hy := b.ladder.pre_pos hs
  have hu : (prefixH B s)^(1-e) ≤ (2*D^2)*(prefixH A s)^(1-e) := by
    nlinarith only [b.pre_small_upper hs hb,mul_le_mul_of_nonneg_left (a.root_lower hD he hs) hd.le]
  have hv := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy (1-e)).le hu (div_nonneg he0 hr.le)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx.le,
    ← Real.rpow_mul hy.le,mul_div_cancel₀ _ hr.ne'] at hv
  have hc : (2*D^2)^(e/(1-e)) ≤ 2*D^2 := by
    exact (Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hD))
      ((div_le_one hr).mpr (by linarith))).trans_eq (Real.rpow_one _)
  have hw := hv.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hx e).le)
  exact (b.high s hs hb).trans
    ((mul_le_mul_of_nonneg_left hw hd.le).trans_eq (by ring))

theorem Mild.coeff (a : Mild e n D A) (b : Mild e n D B)
    (hD : 1 ≤ D) (he0 : 0 ≤ e) (he : e ≤ 1/2) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hd : d = e*(1-k)) (hs : s ∈ Ioo 0 1)
    (ha : (prefixH A s)^n < 1/D) (hb : (prefixH B s)^n < 1/D) :
    (prefixH A s)^(d-1) * s * (A s+B s)^k ≤ 8*D^4 := by
  have hD' := zero_lt_one.trans_le hD
  have hx := a.ladder.pre_pos hs
  have hu := add_pos (a.ladder.pos _ hs) (b.ladder.pos _ hs)
  have h1 : A s+B s ≤ 4*D^3*(prefixH A s)^e := by
    linarith only [a.cross a hD he0 he hs ha, a.cross b hD he0 he hs hb]
  have h2 := Real.rpow_le_rpow hu.le h1 hk
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx.le] at h2
  have h3 := (Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4) (one_le_pow₀ (n:=3) hD))
      hk').trans_eq (Real.rpow_one _)
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hs' := hs.1
  refine le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (a.root_lower hD he hs) (by positivity)) (by positivity)) ?_
  calc
    _ = 8*D^4*((prefixH A s)^(d-1)*(prefixH A s)^(1-e)*(prefixH A s)^(e*k)) := by ring
    _ ≤ 8*D^4 := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,
        show d-1+(1-e)+e*k=0 by rw [hd];ring,Real.rpow_zero,mul_one]

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}

theorem sqrt_cell (hs : s ∈ Ioo 0 1) : s ≤ Real.sqrt s ∧ Real.sqrt s ≤ 1 := by
  refine ⟨Real.le_sqrt_of_sq_le ?_,by simpa using Real.sqrt_le_sqrt hs.2.le⟩
  rw [sq]
  exact mul_le_of_le_one_right hs.1.le hs.2.le


def wflow (R : ℝ → ℝ) (t : ℝ) := Real.sqrt t * R t

theorem edge_int {R : ℝ → ℝ} (hmR : Measurable R) (hiR : Integrable R (seg 1))
    (hnR : ∀ s ∈ Ioo 0 1, 0 ≤ R s) :
    Integrable (fun s => (1-s)*R s) (seg 1) := by
  refine hiR.mono' ((measurable_const.sub measurable_id).mul hmR).aestronglyMeasurable ?_
  filter_upwards [on_seg] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) (hnR s hs))]
  exact mul_le_of_le_one_left (hnR s hs) (sub_le_self _ hs.1.le)

theorem rev_flow {R : ℝ → ℝ} (hmR : Measurable R) (hiR : Integrable R (seg 1))
    (hnR : ∀ s ∈ Ioo 0 1, 0 ≤ R s) :
    Integrable (fun s => 2 * ((1-Real.sqrt s)*R s)) (seg 1) ∧
    (∫ s, 2 * ((1-Real.sqrt s)*R s) ∂seg 1) ≤ 2 * (∫ t, (1-t)*R t ∂seg 1) := by
  have hle : ∀ᵐ s ∂seg 1, 0 ≤ (1-Real.sqrt s)*R s ∧
      (1-Real.sqrt s)*R s ≤ (1-s)*R s := by
    filter_upwards [on_seg] with s hs
    have h := hnR s hs
    exact ⟨mul_nonneg (sub_nonneg.mpr (sqrt_cell hs).2) h,
      mul_le_mul_of_nonneg_right (sub_le_sub_left (sqrt_cell hs).1 _) h⟩
  have hi : Integrable (fun s => (1-Real.sqrt s)*R s) (seg 1) := by
    refine (edge_int hmR hiR hnR).mono' ((measurable_const.sub measurable_id.sqrt).mul
      (hmR)).aestronglyMeasurable ?_
    filter_upwards [hle] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hi (edge_int hmR hiR hnR)
    (hle.mono fun _ ht => ht.2)) two_pos.le

theorem lift_flow {R : ℝ → ℝ} (hmR : Measurable R) (hiR : Integrable R (seg 1))
    (hnR : ∀ s ∈ Ioo 0 1, 0 ≤ R s) :
    Integrable (fun s => fall s * prefixH (wflow R) s) (seg 1) ∧
    (∫ s, fall s * prefixH (wflow R) s ∂seg 1) ≤ 2 * (∫ t, (1-t)*R t ∂seg 1) := by
  have hWi : Integrable (wflow R) (seg 1) := by
    refine hiR.mono' (measurable_id.sqrt.mul hmR).aestronglyMeasurable ?_
    filter_upwards [on_seg] with s hs
    rw [wflow,Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hnR s hs))]
    exact mul_le_of_le_one_left (hnR s hs) (sqrt_cell hs).2
  have hWn (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 ≤ wflow R t :=
    mul_nonneg (Real.sqrt_nonneg _) (hnR t ht)
  let F := fun s t => if t ≤ s then fall s * wflow R t else 0
  have hf : Measurable fall := (measurable_id.mul measurable_id.sqrt).inv
  have hw : Measurable (wflow R) := measurable_id.sqrt.mul (hmR)
  have hm : Measurable (uncurry F) := Measurable.ite
    (measurableSet_le measurable_snd measurable_fst)
    ((hf.comp measurable_fst).mul (hw.comp measurable_snd)) measurable_const
  have nn (s t : ℝ) (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) : 0 ≤ F s t := by
    have hn : 0 ≤ fall s := inv_nonneg.mpr (mul_nonneg hs.1.le (Real.sqrt_nonneg _))
    unfold F
    split
    · exact mul_nonneg hn (hWn t ht)
    · exact le_rfl
  have row : ∀ᵐ s ∂seg 1, Integrable (F s) (seg 1) ∧ (∀ᵐ t ∂seg 1, 0 ≤ F s t) ∧
      (∫ t, F s t ∂seg 1) = fall s * prefixH (wflow R) s := by
    filter_upwards [on_seg] with s hs
    have he : F s = (Iic s).indicator (fun t => fall s * wflow R t) := rfl
    refine ⟨he.symm ▸ ((hWi).const_mul _).indicator measurableSet_Iic,
      on_seg.mono fun _ ht => nn _ _ hs ht,?_⟩
    rw [he,integral_indicator measurableSet_Iic,integral_const_mul]
    rfl
  have col : ∀ᵐ t ∂seg 1, Integrable (fun s => F s t) (seg 1) ∧
      (∀ᵐ s ∂seg 1, 0 ≤ F s t) ∧
      (∫ s, F s t ∂seg 1) = 2 * ((1-Real.sqrt t)*R t) := by
    filter_upwards [on_seg] with t ht
    have he : (fun s => F s t) = (Ici t).indicator (fun s => fall s * wflow R t) := rfl
    refine ⟨?_,on_seg.mono fun _ hs => nn _ _ hs ht,?_⟩
    · rw [he,integrable_indicator_iff measurableSet_Ici]
      exact (fall_spec ht).1.mul_const _
    · rw [he,integral_indicator measurableSet_Ici,integral_mul_const,(fall_spec ht).2,wflow]
      have h := Real.sqrt_pos_of_pos ht.1
      field_simp
  obtain ⟨h₁,h₂⟩ := nn_fubini hm row col
  have hro := h₁.mpr (rev_flow hmR hiR hnR).1
  exact ⟨hro,(h₂ hro).trans_le (rev_flow hmR hiR hnR).2⟩


end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


def costG (N : ℕ) (α : ℝ) (A B : ℝ → ℝ) (t : ℝ) := gap N α (A t) (B t)
def wave (N : ℕ) (α : ℝ) (A B : ℝ → ℝ) (s : ℝ) :=
  fall s * prefixH (wflow (costG N α A B)) s

theorem costG_nn (N : ℕ) (α : ℝ) (a : Ladder A) (b : Ladder B) (hs : s ∈ Ioo 0 1) :
    0 ≤ costG N α A B s :=
  div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (add_pos (a.pos s hs) (b.pos s hs)) _).le

theorem costG_meas (N : ℕ) (α : ℝ) (a : Ladder A) (b : Ladder B) :
    Measurable (costG N α A B) :=
  ((a.meas.sub b.meas).pow_const _).div ((a.meas.add b.meas).pow_const _)

theorem costG_int (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Ladder A) (b : Ladder B) : Integrable (costG N α A B) (seg 1) := by
  refine ((integrable_const (1:ℝ)).add (a.int.add b.int)).mono'
    (costG_meas N α a b).aestronglyMeasurable ?_
  filter_upwards [on_seg] with s hs
  rw [Real.norm_of_nonneg (costG_nn N α a b hs)]
  have ha := a.pos s hs
  have hb := b.pos s hs
  have hp := add_pos ha hb
  change (A s-B s)^2 / (A s+B s)^(1+α/N) ≤ 1+(A s+B s)
  refine le_trans (b := (A s+B s)^(beta N α)) ?_ ?_
  · rw [div_le_iff₀ (by positivity),← Real.rpow_add hp,beta,show 1-α/(N:ℝ)+(1+α/N)=2 by ring,
      Real.rpow_two]
    nlinarith only [mul_pos ha hb]
  · rcases le_total (A s+B s) 1 with h|h
    · exact (Real.rpow_le_one hp.le h (Ray.beta_pos hN hα').le).trans (le_add_of_nonneg_right hp.le)
    · exact (Real.rpow_le_rpow_of_exponent_le h (Ray.beta_lt hN hα).le).trans
        (by rw [Real.rpow_one];linarith)

theorem wave_bound (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Ladder A) (b : Ladder B) : Integrable (wave N α A B) (seg 1) ∧
    (∫ s, wave N α A B s ∂seg 1) ≤ 2 * Height036.energy N α A B :=
  lift_flow (costG_meas N α a b) (costG_int hN hα hα' a b) (fun _ => costG_nn N α a b)

theorem wave_nn (N : ℕ) (α : ℝ) (a : Ladder A) (b : Ladder B) (hs : s ∈ Ioo 0 1) :
    0 ≤ wave N α A B s := by
  have hs0 := hs.1
  refine mul_nonneg (show 0 ≤ fall s by unfold fall;positivity) ?_
  exact integral_nonneg_of_ae (ae_restrict_of_ae (on_seg.mono fun t ht =>
    mul_nonneg (Real.sqrt_nonneg _) (costG_nn N α a b ht)))

theorem wave_cost (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Ladder A) (b : Ladder B) (hs : s ∈ Ioo 0 1) :
    shock A B s ≤ 2 * (A s+B s)^(α/(N:ℝ)) * wave N α A B s := by
  have hs0 := hs.1
  have hfall : 0 ≤ fall s := by unfold fall; positivity
  let Q := (A s+B s)^(α/(N:ℝ))
  have hmeas := costG_meas N α a b
  have hWi : Integrable (wflow (costG N α A B)) (seg 1) := by
    refine (costG_int hN hα hα' a b).mono' (measurable_id.sqrt.mul hmeas).aestronglyMeasurable ?_
    filter_upwards [on_seg] with t ht
    have hn := costG_nn N α a b ht
    rw [wflow,Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn)]
    exact mul_le_of_le_one_left hn (sqrt_cell ht).2
  have hh : prefixH (weighted A B) s ≤ Q * prefixH (wflow (costG N α A B)) s := by
    rw [prefixH,prefixH,← integral_const_mul]
    apply integral_mono_ae (weighted_int a b).integrableOn (hWi.integrableOn.const_mul Q)
    filter_upwards [on_lo s] with t ht
    have hp := add_pos (a.pos t ht.1) (b.pos t ht.1)
    have hq : (A t+B t)^(α/(N:ℝ)) ≤ Q := Real.rpow_le_rpow hp.le
      (add_le_add (a.mono ht.1 hs ht.2) (b.mono ht.1 hs ht.2)) (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq
      (mul_nonneg (Real.sqrt_nonneg t) (costG_nn N α a b ht.1)))
    unfold wflow costG gap weighted cost
    rw [Real.rpow_add hp,Real.rpow_one]
    field_simp
  refine (cauchy_row a b hs).trans (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh hfall) zero_le_two) ?_)
  unfold Q wave
  exact le_of_eq (by ring)

theorem energy_strict (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ)) (a : Ladder A) (b : Ladder B)
    (hne : ¬A =ᵐ[seg 1] B) : 0 < Height036.energy N α A B := by
  have hn : ∀ᵐ s ∂seg 1, 0 ≤ (1-s)*costG N α A B s :=
    on_seg.mono fun _ hs => mul_nonneg (sub_nonneg.mpr hs.2.le) (costG_nn N α a b hs)
  have hi := edge_int (costG_meas N α a b) (costG_int hN hα hα' a b) (fun _ => costG_nn N α a b)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  apply hne
  filter_upwards [on_seg,hz] with s hs hs'
  by_contra hh
  have h := mul_pos (sub_pos.mpr hs.2) (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
    (Real.rpow_pos_of_pos (add_pos (a.pos s hs) (b.pos s hs)) (1+α/(N:ℝ))))
  exact h.ne' hs'

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


theorem high_case (a : Mild e n D A) (b : Mild e n D B)
    (hD : 1 ≤ D) (he : e ≤ 1/2) (hn : 2 ≤ n) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hsmall : d*(8*D^10) ≤ 1) (hs : s ∈ Ioo 0 1)
    (hxy : prefixH B s ≤ prefixH A s) (hx : 1/D ≤ (prefixH A s)^n) :
    ((prefixH A s+prefixH B s)/2)^d + ((prefixH A s+prefixH B s)/2)^n ≤
      ((prefixH A s)^d+(prefixH B s)^d)/2 + ((prefixH A s)^n+(prefixH B s)^n)/2 := by
  have hd0 := zero_lt_one.trans_le hD
  have hh := a.pre_line hs
  refine high_loss hn (b.ladder.pre_pos hs) hxy hD (hh.trans (mul_le_of_le_one_left hd0.le hs.2.le))
    hx ?_ hd hd' hsmall
  have h1 : 1/D ≤ prefixH A s := by
    rcases le_total (prefixH A s) 1 with h|h
    · exact hx.trans ((Real.rpow_le_rpow_of_exponent_ge (a.ladder.pre_pos hs) h
        (by linarith : 1 ≤ n)).trans_eq (Real.rpow_one _))
    · exact ((div_le_one hd0).mpr hD).trans h
  have h2 : 1 ≤ s * D^2 := by
    have h := (div_le_iff₀ hd0).mp (h1.trans hh)
    linarith only [h]
  have h3 := pow_le_pow_left₀ zero_le_one h2 2
  have h4 := mul_le_mul_of_nonneg_right (b.pre_small hD he hs) (show 0 ≤ D^4 by positivity)
  nlinarith only [h3,h4]

theorem either_high (a : Mild e n D A) (b : Mild e n D B)
    (hD : 1 ≤ D) (he : e ≤ 1/2) (hn : 2 ≤ n) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hsmall : d*(8*D^10) ≤ 1) (hs : s ∈ Ioo 0 1)
    (ht : 1/D ≤ (prefixH A s)^n ∨ 1/D ≤ (prefixH B s)^n) :
    ((prefixH A s+prefixH B s)/2)^d + ((prefixH A s+prefixH B s)/2)^n ≤
      ((prefixH A s)^d+(prefixH B s)^d)/2 + ((prefixH A s)^n+(prefixH B s)^n)/2 := by
  rcases le_total (prefixH B s) (prefixH A s) with h|h
  · exact high_case a b hD he hn hd hd' hsmall hs h
      (ht.elim id fun hv => hv.trans (Real.rpow_le_rpow (b.ladder.pre_pos hs).le h (by linarith)))
  rw [add_comm (prefixH A s) (prefixH B s),add_comm ((prefixH A s)^d), add_comm ((prefixH A s)^n)]
  exact high_case b a hD he hn hd hd' hsmall hs h
    (ht.elim (fun hv => hv.trans (Real.rpow_le_rpow (a.ladder.pre_pos hs).le h (by linarith))) id)

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


theorem low_case (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Mild e n D A) (b : Mild e n D B) (hD : 1 ≤ D)
    (he0 : 0 ≤ e) (he : e ≤ 1/2) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (heq : d = e*(beta N α)) (hs : s ∈ Ioo 0 1)
    (ha : (prefixH A s)^n < 1/D) (hb : (prefixH B s)^n < 1/D) :
    ((prefixH A s+prefixH B s)/2)^d - ((prefixH A s)^d+(prefixH B s)^d)/2 ≤
      d*(8*D^4) * wave N α A B s := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hk : 0 ≤ α/(N:ℝ) := by positivity
  have hk' : α/(N:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let Q := (A s+B s)^(α/(N:ℝ))
  have hq : 0 < Q := Real.rpow_pos_of_pos (add_pos (a.ladder.pos _ hs) (b.ladder.pos _ hs)) _
  have hu : (prefixH A s)^(d-1) ≤ (8*D^4/Q)/s := by
    rw [le_div_iff₀ hs.1,le_div_iff₀ hq]
    exact a.coeff b hD he0 he hk hk' heq hs ha hb
  have hv : (prefixH B s)^(d-1) ≤ (8*D^4/Q)/s := by
    rw [le_div_iff₀ hs.1,le_div_iff₀ hq]
    unfold Q
    rw [add_comm (A s) (B s)]
    exact b.coeff a hD he0 he hk hk' heq hs hb ha
  have h := (loss_all hd hd' (a.ladder.pre_pos hs) (b.ladder.pre_pos hs) hs.1 hu hv).1
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left
    (wave_cost hN hα hα' a.ladder b.ladder hs) (by positivity)) ?_)
  change d * (8*D^4 / Q) / 2 * (2 * Q * _) ≤ _
  exact le_of_eq (by field_simp)

def point (d n : ℝ) (A : ℝ → ℝ) (s : ℝ) := (prefixH A s)^d + (prefixH A s)^n

theorem point_loss (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Mild e n D A) (b : Mild e n D B) (hD : 1 ≤ D)
    (he0 : 0 ≤ e) (he : e ≤ 1/2) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (heq : d = e*(beta N α)) (hn : 2 ≤ n) (hsmall : d*(8*D^10) ≤ 1) (hs : s ∈ Ioo 0 1) :
    point d n (blend A B) s - (point d n A s + point d n B s)/2 ≤
      d*(8*D^4) * wave N α A B s := by
  unfold point
  rw [a.ladder.pre_mid b.ladder]
  by_cases h : 1/D ≤ (prefixH A s)^n ∨ 1/D ≤ (prefixH B s)^n
  · refine le_trans ?_ (mul_nonneg (show 0 ≤ d*(8*D^4) by positivity)
      (wave_nn N α a.ladder b.ladder hs))
    linarith only [either_high a b hD he hn hd hd' hsmall hs h]
  · push Not at h
    have hv := (convexOn_rpow (show 1 ≤ n by linarith)).2
      (mem_Ici.mpr (a.ladder.pre_pos hs).le) (mem_Ici.mpr (b.ladder.pre_pos hs).le)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,show 1/2*prefixH A s+1/2*prefixH B s=(prefixH A s+prefixH B s)/2 by ring] at hv
    linarith only [hv,low_case hN hα hα' a b hD he0 he hd hd' heq hs h.1 h.2]

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036
namespace Strict
open Height041
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C D s t r e x y k d n : ℝ}


theorem integral_loss (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Mild e n D A) (b : Mild e n D B) (hD : 1 ≤ D)
    (he0 : 0 ≤ e) (he : e ≤ 1/2) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (heq : d = e*(beta N α)) (hn : 2 ≤ n) (hsmall : d*(8*D^10) ≤ 1)
    (hi : Integrable (point d n A) (seg 1)) (hj : Integrable (point d n B) (seg 1))
    (hk : Integrable (point d n (blend A B)) (seg 1)) :
    (∫ s, point d n (blend A B) s ∂seg 1) -
    ((∫ s, point d n A s ∂seg 1) + (∫ s, point d n B s ∂seg 1))/2 ≤
      d*(16*D^4)*Height036.energy N α A B := by
  obtain ⟨hw,hb⟩ := wave_bound hN hα hα' a.ladder b.ladder
  have hh := integral_mono_ae (hk.sub ((hi.add hj).div_const (2:ℝ)))
    (hw.const_mul (d*(8*D^4)))
    (on_seg.mono fun _ => point_loss hN hα hα' a b hD he0 he hd hd' heq hn hsmall)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hk ((hi.add hj).div_const (2:ℝ)),integral_div,integral_const_mul] at hh
  simp only [Pi.add_apply,integral_add hi hj] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ d*(8*D^4))).trans_eq ?_)
  ring

theorem delta_bound (hp : 1 < p) (hp' : p < 2) : 0 < 2/p-1 ∧ 2/p-1 < 2-p := by
  have hp₀ := zero_lt_one.trans hp
  refine ⟨sub_pos.mpr ((one_lt_div hp₀).mpr hp'),?_⟩
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp₀]
  nlinarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hp')]

theorem exp_half (hN : 2 ≤ N) (hα' : α < (N:ℝ)) (hd : d ≤ beta N α/2) :
    d/(beta N α) ≤ 1/2 := by
  rw [div_le_iff₀ (Ray.beta_pos hN hα')]
  linarith only [hd]

theorem net_loss (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Reg N α p q C A) (b : Reg N α p q C B) (hC : 1 ≤ C)
    (hp : 1 < p) (hp' : p < 2) (hq : 6 < q)
    (hd : 2/p-1 ≤ beta N α/2) (hs : (2/p-1)*(8*(C^((beta N α)⁻¹))^10) ≤ 1)
    (hi : Integrable (point (2/p-1) (q/p-1) A) (seg 1))
    (hj : Integrable (point (2/p-1) (q/p-1) B) (seg 1))
    (hk : Integrable (point (2/p-1) (q/p-1) (blend A B)) (seg 1)) :
    (∫ s, point (2/p-1) (q/p-1) (blend A B) s ∂seg 1) -
    ((∫ s, point (2/p-1) (q/p-1) A s ∂seg 1) +
      (∫ s, point (2/p-1) (q/p-1) B s ∂seg 1))/2 ≤
      (2/p-1)*(16*(C^((beta N α)⁻¹))^4)*Height036.energy N α A B := by
  have hd0 := (delta_bound hp hp').1
  have hb := Ray.beta_pos hN hα'
  have hn : 2 ≤ q/p-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ (zero_lt_one.trans hp)]
    linarith
  exact integral_loss hN hα hα' (mild_of_reg hN hα hα' hC a) (mild_of_reg hN hα hα' hC b)
    (Real.one_le_rpow hC (inv_pos.mpr hb).le) (div_pos hd0 hb).le (exp_half hN hα' hd) hd0.le (by linarith only [(delta_bound hp hp').2,hp])
    (div_mul_cancel₀ _ hb.ne').symm hn hs hi hj hk

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036

namespace Strict
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C L M K : ℝ} {u v : Profile N}

theorem charge_loss (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Reg N α p q C A) (b : Reg N α p q C B) (hC : 1 ≤ C)
    (hp : 1 < p) (hp' : p < 2) (hq : 6 < q)
    (hd : 2/p-1 ≤ beta N α/2) (hs : (2/p-1)*(8*(C^((beta N α)⁻¹))^10) ≤ 1) :
    charge p q (layer N (blend A B)) -
      (charge p q (layer N A) + charge p q (layer N B))/2 ≤
      (2/p-1)*(16*(C^((beta N α)⁻¹))^4)*energy N α A B/p := by
  have hn : 1 ≤ N := by omega
  have hq' : 4 < q := by linarith
  obtain ⟨_,_,hi,ha⟩ := layer_candidate hn hp hp' hq' a.ladder
  obtain ⟨_,_,hj,hb⟩ := layer_candidate hn hp hp' hq' b.ladder
  obtain ⟨_,_,hk,hc⟩ := layer_candidate hn hp hp' hq' (a.ladder.mid b.ladder)
  have h := net_loss hN hα hα' a b hC hp hp' hq hd hs hi hj hk
  rw [ha,hb,hc]
  unfold point at h
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (zero_lt_one.trans hp).le)
  ring

def Gain (N : ℕ) (α K : ℝ) : Prop :=
  ∀ {A B : ℝ → ℝ}, Ladder A → Ladder B →
    (act α (layer N A) + act α (layer N B))/2 + K*energy N α A B ≤
      act α (layer N (blend A B))

def Saturate (N : ℕ) (α p q M L : ℝ) (A : ℝ → ℝ) : Prop :=
  act α (layer N A) = M * (charge p q (layer N A))^(1+α/(N:ℝ)) ∧
    M * (charge p q (layer N A))^(α/(N:ℝ)) ≤ 2*p*L

theorem layer_identical (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Reg N α p q C A) (b : Reg N α p q C B) (hC : 1 ≤ C)
    (hp : 1 < p) (hp' : p < 2) (hq : 6 < q) (hM : 0 < M) (hL : 1 ≤ L)
    (hd : 2/p-1 ≤ beta N α/2) (hs : (2/p-1)*(8*(C^((beta N α)⁻¹))^10) ≤ 1)
    (hk : (2/p-1) * (128*L*(C^((beta N α)⁻¹))^4) < K) (hg : Gain N α K)
    (hkey : ∀ {f : Profile N}, Candidate p q f → act α f ≤ M*(charge p q f)^(1+α/(N:ℝ)))
    (hsa : Saturate N α p q M L A) (hsb : Saturate N α p q M L B) :
    A =ᵐ[seg 1] B := by
  by_contra hne
  have he := energy_strict hN hα hα' a.ladder b.ladder hne
  have hn : 1 ≤ N := by omega
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hq' : 4 < q := by linarith
  have hx := (layer_candidate hn hp hp' hq' a.ladder).2.1
  have hy := (layer_candidate hn hp hp' hq' b.ladder).2.1
  obtain ⟨hi,hz,_⟩ := layer_candidate hn hp hp' hq' (a.ladder.mid b.ladder)
  have hb := charge_blend_le hn hp hp' hq' a.ladder b.ladder
  have hl := charge_loss hN hα hα' a b hC hp hp' hq hd hs
  have hd0 := (delta_bound hp hp').1
  have hc := charge_step hx hy hz hM hL hp (by positivity)
    (div_pos hα (by linarith : (0:ℝ) < N))
    ((div_le_one (by linarith)).mpr (by linarith)) hsa.2 hsb.2 hb hl
  have hgain := (hg a.ladder b.ladder).trans ((hkey hi).trans hc)
  rw [hsa.1,hsb.1] at hgain
  nlinarith only [hgain,mul_lt_mul_of_pos_right hk he]

theorem layer_ae {N : ℕ} (he : A =ᵐ[seg 1] B) : layer N A =ᵐ[volume] layer N B := by
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards [he] with s hs
  rw [hs]

end Strict
end Height036
end

open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Height033
open scoped ENNReal
noncomputable section
namespace Height036

namespace Strict
variable {N : ℕ} {A B : ℝ → ℝ} {α p q C L M K : ℝ} {u v : Profile N}

theorem known_one (hN : 2 ≤ N) (hα : 0 < α) (hα' : α < (N:ℝ))
    (a : Reg N α p q C A) (b : Reg N α p q C B) (hC : 1 ≤ C)
    (hp : 1 < p) (hp' : p < 2) (hq : 6 < q) (hL : 1 ≤ L)
    (hd : 2/p-1 ≤ beta N α/2) (hs : (2/p-1)*(8*(C^((beta N α)⁻¹))^10) ≤ 1)
    (hk : (2/p-1) * (128*L*(C^((beta N α)⁻¹))^4) < K) (hg : Gain N α K)
    (hu : IsGroundState ⟨N,α,p,q⟩ u) (hv : IsGroundState ⟨N,α,p,q⟩ v)
    (hu' : Bounds α p q L u) (hv' : Bounds α p q L v)
    (hua : unit p u =ᵐ[volume] layer N A) (hvb : unit p v =ᵐ[volume] layer N B) :
    u =ᵐ[volume] v := by
  obtain ⟨M,hM,hkey,hsat⟩ := key_of_ground hu.isAdmissible hu
  have hsa := hsat hL hu hu'
  have hsb := hsat hL hv hv'
  rw [act_congr_ae α hua,charge_congr_ae hua] at hsa
  rw [act_congr_ae α hvb,charge_congr_ae hvb] at hsb
  have he := layer_identical hN hα hα' a b hC hp hp' hq hM hL hd hs hk hg hkey hsa hsb
  have h0 := one_div_pos.mpr (zero_lt_one.trans_le hL)
  exact unit_inj hu hv (h0.trans_le hu'.mass) (h0.trans_le hv'.mass)
    (hua.trans ((layer_ae he).trans hvb.symm))

theorem single_of_atom (N : ℕ) (α : ℝ) (hN : 2 ≤ N) (hα : 0 < α) (hα2 : α < 2)
    (hGain : Height035.AtomGain N α) :
    Single N α := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hα' : α < (N:ℝ) := hα2.trans_le hn
  have hb := Ray.beta_pos hN hα'
  have hb' := Ray.beta_lt hN hα
  obtain ⟨L,d,Q,hL,hd,hd',_,hU⟩ := uniform_bounds N α hN hα hα'
  obtain ⟨C,hC,hR⟩ := reg_of_bounds hN hα hα' hL
  obtain ⟨K,hK,hG⟩ := Height035.layer_mid_of_gain hN hα hα2 hGain
  have hL0 := zero_lt_one.trans_le hL
  have hC0 := zero_lt_one.trans_le hC
  let r := min d (min (beta N α/2) (min (1/(8*(C^((beta N α)⁻¹))^10)) (K/(128*L*(C^((beta N α)⁻¹))^4))))
  have hr : 0 < r := by unfold r;positivity
  have hrd : r ≤ d := min_le_left _ _
  obtain ⟨hr₁,h₂⟩ := le_min_iff.mp (show r ≤ min (beta N α/2)
      (min (1/(8*(C^((beta N α)⁻¹))^10)) (K/(128*L*(C^((beta N α)⁻¹))^4))) from min_le_right _ _)
  obtain ⟨hr₂,hr₃⟩ := le_min_iff.mp h₂
  refine ⟨r,max Q 6,hr,hrd.trans_lt hd',lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro p q hp hp' hq u v hu hc hv hc'
  obtain ⟨hq1,hq2⟩ := max_lt_iff.mp hq
  have hp0 : 1 < p := by linarith
  have hq0 : 4 < q := by linarith
  have hz : 2/p-1 < r := (delta_bound hp0 hp').2.trans (by linarith)
  have hs := (lt_div_iff₀ (by positivity)).mp (hz.trans_le hr₂)
  have hk := (lt_div_iff₀ (by positivity)).mp (hz.trans_le hr₃)
  have hu' := hU p q (by linarith) hp' hq1 u hu hc
  have hv' := hU p q (by linarith) hp' hq1 v hv hc'
  obtain ⟨A,ha,he⟩ := hR hp0 hp' hq0 hu hc hu'
  obtain ⟨B,hb,hf⟩ := hR hp0 hp' hq0 hv hc' hv'
  exact known_one hN hα hα' ha hb hC hp0 hp' hq2 hL (hz.le.trans hr₁) hs.le hk hG
    hu hv hu' hv' he hf


end Strict
end Height036
end
end

end Tf035Proof

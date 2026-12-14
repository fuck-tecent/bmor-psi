import Conjectures.Tfc.Tf055.Prior041Profiles

namespace Tf55Prior041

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
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {A B : ℝ → ℝ} {s t : ℝ}

theorem sqrt_cell (hs : s ∈ Ioo 0 1) : s ≤ Real.sqrt s ∧ Real.sqrt s ≤ 1 := by
  refine ⟨Real.le_sqrt_of_sq_le ?_,by simpa using Real.sqrt_le_sqrt hs.2.le⟩
  rw [sq]
  exact mul_le_of_le_one_right hs.1.le hs.2.le

theorem reverse_int (a : Ladder A) (b : Ladder B) :
    Integrable (fun s => 2 * ((1-Real.sqrt s)*cost A B s)) (seg 1) ∧
    (∫ s, 2 * ((1-Real.sqrt s)*cost A B s) ∂seg 1) ≤ 2 * energy A B := by
  have hle : ∀ᵐ s ∂seg 1, 0 ≤ (1-Real.sqrt s)*cost A B s ∧
      (1-Real.sqrt s)*cost A B s ≤ (1-s)*cost A B s := by
    filter_upwards [on_seg] with s hs
    have h := (cost_bounds a b hs).1
    exact ⟨mul_nonneg (sub_nonneg.mpr (sqrt_cell hs).2) h,
      mul_le_mul_of_nonneg_right (sub_le_sub_left (sqrt_cell hs).1 _) h⟩
  have hi : Integrable (fun s => (1-Real.sqrt s)*cost A B s) (seg 1) := by
    refine (energy_int a b).mono' ((measurable_const.sub measurable_id.sqrt).mul
      (cost_meas a b)).aestronglyMeasurable ?_
    filter_upwards [hle] with s hs
    rw [Real.norm_of_nonneg hs.1]
    exact hs.2
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hi (energy_int a b)
    (hle.mono fun _ ht => ht.2)) two_pos.le

theorem hardy_flow (a : Ladder A) (b : Ladder B) :
    Integrable (fun s => fall s * prefixH (weighted A B) s) (seg 1) ∧
    (∫ s, fall s * prefixH (weighted A B) s ∂seg 1) ≤ 2 * energy A B := by
  let F := fun s t => if t ≤ s then fall s * weighted A B t else 0
  have hf : Measurable fall := (measurable_id.mul measurable_id.sqrt).inv
  have hw : Measurable (weighted A B) := measurable_id.sqrt.mul (cost_meas a b)
  have hm : Measurable (uncurry F) := Measurable.ite
    (measurableSet_le measurable_snd measurable_fst)
    ((hf.comp measurable_fst).mul (hw.comp measurable_snd)) measurable_const
  have nn (s t : ℝ) (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) : 0 ≤ F s t := by
    have hn : 0 ≤ fall s := inv_nonneg.mpr (mul_nonneg hs.1.le (Real.sqrt_nonneg _))
    unfold F
    split
    · exact mul_nonneg hn (weighted_nn a b ht)
    · exact le_rfl
  have row : ∀ᵐ s ∂seg 1, Integrable (F s) (seg 1) ∧ (∀ᵐ t ∂seg 1, 0 ≤ F s t) ∧
      (∫ t, F s t ∂seg 1) = fall s * prefixH (weighted A B) s := by
    filter_upwards [on_seg] with s hs
    have he : F s = (Iic s).indicator (fun t => fall s * weighted A B t) := rfl
    refine ⟨he.symm ▸ ((weighted_int a b).const_mul _).indicator measurableSet_Iic,
      on_seg.mono fun _ ht => nn _ _ hs ht,?_⟩
    rw [he,integral_indicator measurableSet_Iic,integral_const_mul]
    rfl
  have col : ∀ᵐ t ∂seg 1, Integrable (fun s => F s t) (seg 1) ∧
      (∀ᵐ s ∂seg 1, 0 ≤ F s t) ∧
      (∫ s, F s t ∂seg 1) = 2 * ((1-Real.sqrt t)*cost A B t) := by
    filter_upwards [on_seg] with t ht
    have he : (fun s => F s t) = (Ici t).indicator (fun s => fall s * weighted A B t) := rfl
    refine ⟨?_,on_seg.mono fun _ hs => nn _ _ hs ht,?_⟩
    · rw [he,integrable_indicator_iff measurableSet_Ici]
      exact (fall_spec ht).1.mul_const _
    · rw [he,integral_indicator measurableSet_Ici,integral_mul_const,(fall_spec ht).2,weighted]
      have h := Real.sqrt_pos_of_pos ht.1
      field_simp
  obtain ⟨h₁,h₂⟩ := nn_fubini hm row col
  have hro := h₁.mpr (reverse_int a b).1
  exact ⟨hro,(h₂ hro).trans_le (reverse_int a b).2⟩

theorem shock_nn (a : Ladder A) (b : Ladder B) (hs : s ∈ Ioo 0 1) :
    0 ≤ shock A B s :=
  div_nonneg (sq_nonneg _) (mul_pos hs.1 (add_pos (a.pre_pos hs) (b.pre_pos hs))).le

theorem hardy (a : Ladder A) (b : Ladder B) :
    Integrable (shock A B) (seg 1) ∧ (∫ s, shock A B s ∂seg 1) ≤ 4 * energy A B := by
  obtain ⟨hf,hu⟩ := hardy_flow a b
  have hm : Measurable (shock A B) := ((a.pre_cont.measurable.sub b.pre_cont.measurable).pow_const _).div
    (measurable_id.mul (a.pre_cont.measurable.add b.pre_cont.measurable))
  have hi : Integrable (shock A B) (seg 1) := by
    refine (hf.const_mul 2).mono' hm.aestronglyMeasurable ?_
    filter_upwards [on_seg] with s hs
    rw [Real.norm_of_nonneg (shock_nn a b hs)]
    exact cauchy_row a b hs
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi (hf.const_mul 2) (on_seg.mono fun _ hs => cauchy_row a b hs)
  rw [integral_const_mul] at h
  linarith only [hu,h]

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {x y z T C : ℝ} {A B : ℝ → ℝ} {m : ℝ}

theorem scalar_dual (hy : 0 < y) (h : x^2 ≤ z * y) (u : ℝ) :
    2*u*x ≤ z + u^2*y := by
  apply le_of_mul_le_mul_right _ hy
  nlinarith only [h,sq_nonneg (x-u*y)]

theorem scalar_recover (hy : 0 < y) (h : ∀ u : ℝ, 2*u*x ≤ z + u^2*y) : x^2 ≤ z*y := by
  have hh := h (x/y)
  field_simp at hh
  linarith only [hh]

theorem log_upper (hx : 0 < x) (hy : 0 < y) : Real.log y - Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne',sub_div,div_self hx.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hy hx)

theorem scalar_log_loss (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hC : 0 < C) (hx' : 1/C ≤ x) (hy' : 1/C ≤ y)
    (ht : 0 ≤ T) (h₁ : z - (x+y)/2 ≤ T/2) (h₂ : (x-y)^2 ≤ T*(x+y)) :
    Real.log z - (Real.log x+Real.log y)/2 ≤ C*T := by
  have hh : (x+y)/(2*x*y) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC] at hx' hy'
    nlinarith only [mul_le_mul_of_nonneg_right hx' hy.le,mul_le_mul_of_nonneg_right hy' hx.le]
  refine (le_trans (b := ((z-x)/x+(z-y)/y)/2)
    (by linarith only [log_upper hx hz,log_upper hy hz]) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh ht)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h₁ (add_pos hx hy).le,h₂]

theorem point_loss (a : Ladder A) (b : Ladder B) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (ha : Envelope m C A) (hb : Envelope m C B) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    weight m (blend A B) s - (weight m A s+weight m B s)/2 ≤ (m-1)*C/2 * shock A B s ∧
    (weight m A s-weight m B s)^2 ≤ (m-1)*C * shock A B s * (weight m A s+weight m B s) := by
  unfold weight shock
  rw [a.pre_mid b]
  exact loss_all (sub_nonneg.mpr hm) (by linarith) (a.pre_pos hs) (b.pre_pos hs) hs.1
    (by rw [show m-1-1 = m-2 by ring];exact ha s hs)
    (by rw [show m-1-1 = m-2 by ring];exact hb s hs)

def total (m : ℝ) (A : ℝ → ℝ) := ∫ s, weight m A s ∂seg 1

theorem value_error (a : Ladder A) (b : Ladder B) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (ha : Envelope m C A) (hb : Envelope m C B)
    (hi : Integrable (weight m A) (seg 1)) (hj : Integrable (weight m B) (seg 1)) :
    Integrable (weight m (blend A B)) (seg 1) ∧
    total m (blend A B) - (total m A+total m B)/2 ≤ (m-1)*C/2 * ∫ s, shock A B s ∂seg 1 := by
  let L := (m-1)*C/2
  have hu : Integrable (fun s => weight m A s + weight m B s) (seg 1) := hi.add hj
  have hv := hu.div_const 2
  have hr := (hardy a b).1.const_mul L
  have hle : weight m (blend A B) ≤ᵐ[seg 1]
      (fun s => L * shock A B s + (weight m A s+weight m B s)/2) :=
    on_seg.mono fun _ hs => sub_le_iff_le_add.mp (point_loss a b hm hm' ha hb hs).1
  have hh : Integrable (weight m (blend A B)) (seg 1) := by
    refine (hr.add hv).mono' (((a.mid b).pre_cont.measurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [on_seg,hle] with s hs hs'
    rw [Real.norm_of_nonneg (show 0 ≤ weight m (blend A B) s from
      (Real.rpow_pos_of_pos ((a.mid b).pre_pos hs) _).le)]
    exact hs'
  refine ⟨hh,?_⟩
  have h := integral_mono_ae hh (hr.add hv) hle
  simp only [Pi.add_apply] at h
  rw [integral_add hr hv,integral_const_mul,integral_div,integral_add hi hj] at h
  exact sub_le_iff_le_add.mpr h

theorem variance_error (a : Ladder A) (b : Ladder B) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (ha : Envelope m C A) (hb : Envelope m C B)
    (hi : Integrable (weight m A) (seg 1)) (hj : Integrable (weight m B) (seg 1)) :
    (total m A-total m B)^2 ≤ ((m-1)*C * ∫ s, shock A B s ∂seg 1) * (total m A+total m B) := by
  apply scalar_recover (add_pos (a.weight_pos _ hi) (b.weight_pos _ hj))
  intro u
  have h₀ : ∀ᵐ s ∂seg 1, 2*u*(weight m A s - weight m B s) ≤
      (m-1)*C * shock A B s + u^2*(weight m A s + weight m B s) := by
    filter_upwards [on_seg] with s hs
    exact scalar_dual (add_pos (Real.rpow_pos_of_pos (a.pre_pos hs) _)
      (Real.rpow_pos_of_pos (b.pre_pos hs) _)) (point_loss a b hm hm' ha hb hs).2 u
  have hl : Integrable (fun s => weight m A s - weight m B s) (seg 1) := hi.sub hj
  have hu : Integrable (fun s => weight m A s + weight m B s) (seg 1) := hi.add hj
  have hr := (hardy a b).1.const_mul ((m-1)*C)
  have h := integral_mono_ae (hl.const_mul (2*u)) (hr.add (hu.const_mul (u^2))) h₀
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_sub hi hj,integral_add hr (hu.const_mul _),
    integral_const_mul,integral_const_mul,integral_add hi hj] at h
  exact h

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {A B : ℝ → ℝ} {m C : ℝ}

theorem log_weight (a : Ladder A) (b : Ladder B) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hC : 0 < C) (ha : Envelope m C A) (hb : Envelope m C B)
    (hi : Integrable (weight m A) (seg 1)) (hj : Integrable (weight m B) (seg 1))
    (hl : 1/C ≤ m * total m A) (hr : 1/C ≤ m * total m B) :
    Integrable (weight m (blend A B)) (seg 1) ∧
    Real.log (total m (blend A B)) - (Real.log (total m A)+Real.log (total m B))/2 ≤
      8*C^2*(m-1)*energy A B := by
  have hl' : 1/(2*C) ≤ total m A := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC] at hl
    have hp : 0 < total m A := a.weight_pos _ hi
    linarith only [hl,mul_le_mul_of_nonneg_right hm' (mul_pos hp hC).le]
  have hr' : 1/(2*C) ≤ total m B := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hC] at hr
    have hp : 0 < total m B := b.weight_pos _ hj
    linarith only [hr,mul_le_mul_of_nonneg_right hm' (mul_pos hp hC).le]
  obtain ⟨hk,h₁⟩ := value_error a b hm hm' ha hb hi hj
  have h₂ := variance_error a b hm hm' ha hb hi hj
  refine ⟨hk,?_⟩
  have hd : 0 ≤ ∫ s, shock A B s ∂seg 1 :=
    integral_nonneg_of_ae (on_seg.mono fun _ hs => shock_nn a b hs)
  have hδ := sub_nonneg.mpr hm
  have h₃ := scalar_log_loss (a.weight_pos m hi) (b.weight_pos m hj)
    ((a.mid b).weight_pos m hk) (mul_pos two_pos hC) hl' hr'
    (mul_nonneg (mul_nonneg hδ hC.le) hd) (by simpa only [total,div_mul_eq_mul_div] using h₁) h₂
  refine h₃.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (hardy a b).2 (mul_nonneg (sq_nonneg C) hδ)]

theorem log_moment (a : Ladder A) (b : Ladder B) (hN : 1 ≤ N) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hC : 0 < C) (ha : Envelope m C A) (hb : Envelope m C B)
    (hi : Integrable (fun x => |layer N A x|^m) volume)
    (hj : Integrable (fun x => |layer N B x|^m) volume)
    (hl : 1/C ≤ localLq m (layer N A)) (hr : 1/C ≤ localLq m (layer N B)) :
    Integrable (fun x => |layer N (blend A B) x|^m) volume ∧
    Real.log (localLq m (layer N (blend A B))) -
      (Real.log (localLq m (layer N A)) + Real.log (localLq m (layer N B)))/2 ≤
      8*C^2*(m-1)*energy A B := by
  have hm₀ := zero_lt_one.trans_le hm
  have h₁ := (a.moments hN hm₀).1.mp hi
  have h₂ := (b.moments hN hm₀).1.mp hj
  rw [(a.moments hN hm₀).2 h₁] at hl
  rw [(b.moments hN hm₀).2 h₂] at hr
  obtain ⟨h₃,hloss⟩ := log_weight a b hm hm' hC ha hb h₁ h₂ hl hr
  refine ⟨((a.mid b).moments hN hm₀).1.mpr h₃,?_⟩
  rw [((a.mid b).moments hN hm₀).2 h₃,(a.moments hN hm₀).2 h₁,(b.moments hN hm₀).2 h₂,
    Real.log_mul hm₀.ne' ((a.mid b).weight_pos m h₃).ne',Real.log_mul hm₀.ne' (a.weight_pos m h₁).ne',
    Real.log_mul hm₀.ne' (b.weight_pos m h₂).ne']
  unfold total at hloss
  linarith only [hloss]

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

variable {N : ℕ} {p m C K : ℝ} {f g : Profile N}

def Gain (N : ℕ) (K : ℝ) : Prop := ∀ {A B : ℝ → ℝ}, Ladder A → Ladder B →
    FiniteNearForm (layer N A) → FiniteNearForm (layer N B) →
    FiniteNearForm (layer N (blend A B)) ∧
    (criticalForm (layer N A)+criticalForm (layer N B))/2 + K * energy A B ≤
      criticalForm (layer N (blend A B))

def Tempered (m C : ℝ) (f : Profile N) : Prop :=
  1/C ≤ localLq m f ∧ Distribution m C f

theorem Tempered.congr (h : Tempered m C f) (he : f =ᵐ[volume] g) : Tempered m C g := by
  have hm : localLq m f = localLq m g := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [absPow,hx]
  refine ⟨h.1.trans_eq hm,fun t ht => ?_⟩
  have hq : breadth f t = breadth g t := by
    unfold breadth superlevelDistribution
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [he] with x hx
    exact (show t < f x ↔ t < g x from by rw [hx])
  rw [← hq]
  exact h.2 _ ht

theorem unit_coefficient (hN : 1 ≤ N) (hp : 1 < p) (hm : 2/p ≤ 3/2) :
    0 < p/((N:ℝ)*(p-1)) ∧ p/((N:ℝ)*(p-1)) ≤ 4 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn' := zero_lt_one.trans_le hn
  have hp' := zero_lt_one.trans hp
  rw [div_le_iff₀ hp'] at hm
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by
    linarith only [hm,mul_le_mul_of_nonneg_right hn (sub_pos.mpr hp).le])⟩

theorem unique_bright (hN : 1 ≤ N) (hp : 1 < p) (hm : 1 ≤ 2/p) (hm' : 2/p ≤ 3/2)
    (hC : 0 < C) (hG : Gain N K) (habs : 512*C^2*(2/p-1) < K)
    (hf : Bright p f) (hg : Bright p g) (ht : Tempered (2/p) C f)
    (hu : Tempered (2/p) C g) : f =ᵐ[volume] g := by
  obtain ⟨A,hA,ha⟩ := hf.represent hN
  obtain ⟨B,hB,hb⟩ := hg.represent hN
  have h₁ := hf.congr ha
  have h₂ := hg.congr hb
  have hta := ht.congr ha
  have htb := hu.congr hb
  suffices h : A =ᵐ[seg 1] B by
    refine ha.trans (EventuallyEq.trans ?_ hb.symm)
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards [h] with s hs
    rw [hs]
  by_contra hne
  have hm0 := zero_lt_one.trans_le hm
  have hm2 : 2/p ≤ 2 := by linarith
  have hs : 1/(4*C) ≤ 1/C := one_div_le_one_div_of_le hC (by linarith)
  obtain ⟨hi,hlog⟩ := log_moment hA hB hN hm hm2 (mul_pos (by norm_num) hC)
    (from_distribution hA hN hm' hC hta.2) (from_distribution hB hN hm' hC htb.2)
    (h₁.power hm0) (h₂.power hm0) (hs.trans hta.1) (hs.trans htb.1)
  obtain ⟨hj,hq⟩ := hG hA hB h₁.near h₂.near
  have h₃ := hA.mid hB
  obtain ⟨hint,hone⟩ := h₃.mass hN
  have hmid : Height033.Field p (layer N (blend A B)) := by
    refine ⟨.of_forall h₃.nonneg,?_,h₃.l2 hN,hint,hone,?_,hj⟩
    · apply (integrable_norm_rpow_iff hint.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hm0).ne' ENNReal.ofReal_ne_top).mp
      simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hm0.le] using hi
    · rw [hA.quadratic_mid hB hN,h₁.unit,h₂.unit]
      norm_num
  have hl := h₁.win _ hmid
  have hr := h₂.win _ hmid
  unfold profit at hl hr
  obtain ⟨hk,hk'⟩ := unit_coefficient hN hp hm'
  have he := energy_pos hA hB hne
  have hn : 0 ≤ 8*(4*C)^2*(2/p-1)*energy A B :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hm)) he.le
  have hloss := (mul_le_mul_of_nonneg_left hlog hk.le).trans
    (mul_le_mul_of_nonneg_right hk' hn)
  linarith only [hl,hr,hq,hloss,mul_lt_mul_of_pos_right habs he]

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

open Selection033

def UniqueAt (N : ℕ) (p : ℝ) : Prop := ∀ {f g : Profile N},
  IsGlobalMaximizer N (2/p) f → IsGlobalMaximizer N (2/p) g →
  centered f → centered g → f =ᵐ[volume] g

def Prepared (N : ℕ) (p C : ℝ) : Prop :=
  ∀ {f g : Profile N}, IsGlobalMaximizer N (2/p) f → IsGlobalMaximizer N (2/p) g →
    centered f → centered g →
      ∃ a b : Profile N, Bright p a ∧ Bright p b ∧ Tempered (2/p) C a ∧ Tempered (2/p) C b ∧
        (a =ᵐ[volume] b → f =ᵐ[volume] g)

def Strip (N : ℕ) : Prop :=
  ∃ (C d : ℝ), 0 < C ∧ 0 < d ∧
    ∀ p : ℝ, 1 < p → 1 ≤ 2/p → 2/p ≤ 1+d → Prepared N p C

def Edge (N : ℕ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ e < 1/3 ∧
    ∀ p : ℝ, 1 < p → 1 ≤ 2/p → 2/p < 1+e → UniqueAt N p

theorem edge_of_strip {N : ℕ} (hN : 1 ≤ N) (hG : ∃ K : ℝ, 0 < K ∧ Gain N K)
    (h : Strip N) : Edge N := by
  obtain ⟨C,d,hC,hd,hprep⟩ := h
  obtain ⟨K,hK,hg⟩ := hG
  let e := min (1/4:ℝ) (min d (K/(512*C^2)))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1/4 := min_le_left _ _
  refine ⟨e,he,by linarith,?_⟩
  intro p hp hm hm' u v hu hv hcu hcv
  have he₁ : e ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have he₂ : e ≤ K/(512*C^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hm₁ : 2/p ≤ 1+d := by linarith only [hm',he₁]
  have hm₂ : 2/p ≤ 3/2 := by linarith only [hm',he']
  have hsmall : 512*C^2*(2/p-1) < K := by
    rw [mul_comm,← lt_div_iff₀ (by positivity)]
    linarith only [hm',he₂]
  obtain ⟨a,b,ha,hb,ht,hs,hinj⟩ := hprep p hp hm hm₁ hu hv hcu hcv
  exact hinj (unique_bright hN hp hm hm₂ hC hg hsmall ha hb ht hs)

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033 Selection033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {p : ℝ} {f : Profile N}
variable {a : ℕ → ℝ} {v : ℕ → Profile N} {z : ℕ → Space N}

theorem subsequence_at (huniq : UniqueAt N p) (hN : 1 ≤ N) (hp : 1 < p)
    (hf : IsGlobalMaximizer N (2/p) f) (hc : centered f)
    (ha : Tendsto a atTop (𝓝 0)) (hd : Data p a v z) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Four p (v ∘ j) (z ∘ j) f := by
  have hp1 : 1 < p := hp
  have hm : 0 < 2/p := div_pos two_pos (zero_lt_one.trans hp1)
  have hadom (j : ℕ) : 0 < a j ∧ a j < min (N : ℝ) ((N:ℝ)*(p-1)) :=
    ⟨(hd j).1,(hd j).2.1⟩
  have hu (j : ℕ) : IsGroundState (zeroParameters N p (2*p) (a j)) (v j) :=
    ground_from_target (criticalParameters_isAdmissible hN hp1 (hd j).1
      (lt_min_iff.mp (hd j).2.1).1 (lt_min_iff.mp (hd j).2.1).2) (hd j).2.2.1
  obtain ⟨j,hj,g,hr,hg,hpow,h₂,hR₂,hRq,_⟩ :=
    every_original_ground_sequence_critical_profile hN hp1 hadom ha hu
  have he : f =ᵐ[lebesgue N] g := huniq hf hg hc (bounded_global hN hp1 hg hr)
  have her : densityRoot p f =ᵐ[lebesgue N] densityRoot p g := by
    filter_upwards [he] with x hx
    simp only [densityRoot,absPow,hx]
  let D := fun n => centeredNormalizedDensity N p (a (j n)) (v (j n))
  let R := fun n => centeredNormalizedRoot N p (a (j n)) (v (j n))
  have heD (n : ℕ) : profile p ((v ∘ j) n) ((z ∘ j) n) =ᵐ[lebesgue N] D n :=
    literal_density (hu (j n)) (hd (j n)).2.2.2
  have heR (n : ℕ) : rootProfile p ((v ∘ j) n) ((z ∘ j) n) =ᵐ[lebesgue N] R n :=
    literal_root (hu (j n)) (hd (j n)).2.2.2
  have hdif : ∀ᶠ n in atTop, MemLp (D n-g) (ENNReal.ofReal (2/p)) (lebesgue N) :=
    .of_forall fun n => (every_original_centered_density_class (hu (j n))).memLp_m.sub hg.1.memLp_m
  have hD : strong (2/p) D g := eLpNorm_tendsto_zero_of_power_error hm hdif hpow
  have hD₂ : strong 2 D g := by
    unfold strong
    rw [ENNReal.ofReal_ofNat]
    exact h₂
  have hR : strong 2 R (densityRoot p g) := by
    unfold strong
    rw [ENNReal.ofReal_ofNat]
    exact hR₂
  exact ⟨j,hj,strong_congr heD he hD,strong_congr heD he hD₂,strong_congr heR her hR,
    strong_congr heR her hRq⟩

theorem whole_at (huniq : UniqueAt N p) (hN : 1 ≤ N) (hp : 1 < p)
    (hf : IsGlobalMaximizer N (2/p) f) (hc : centered f)
    (ha : Tendsto a atTop (𝓝 0)) (hd : Data p a v z) : Four p v z f := by
  have hx (τ : ℕ → ℕ) (hτ : Tendsto τ atTop atTop) :
      ∃ j : ℕ → ℕ, StrictMono j ∧ Four p ((v ∘ τ) ∘ j) ((z ∘ τ) ∘ j) f :=
    subsequence_at huniq hN hp hf hc (ha.comp hτ) (fun n => hd (τ n))
  refine ⟨?_,?_,?_,?_⟩
  · apply tendsto_via_extractions
    intro τ hτ
    obtain ⟨j,_,hj⟩ := hx τ hτ
    exact ⟨j,hj.1⟩
  · apply tendsto_via_extractions
    intro τ hτ
    obtain ⟨j,_,hj⟩ := hx τ hτ
    exact ⟨j,hj.2.1⟩
  · apply tendsto_via_extractions
    intro τ hτ
    obtain ⟨j,_,hj⟩ := hx τ hτ
    exact ⟨j,hj.2.2.1⟩
  · apply tendsto_via_extractions
    intro τ hτ
    obtain ⟨j,_,hj⟩ := hx τ hτ
    exact ⟨j,hj.2.2.2⟩

end Height041
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal

namespace Height041
open Height033.Energy Height033.Pair

def triCost (A B : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ p.2 then cost A B p.1 else 0

theorem triCost_int {A B : ℝ → ℝ} (h : Ladder A) (g : Ladder B) :
    Integrable (triCost A B) sqSeg := by
  have hh := (cost_int h g).mul_prod (integrable_const (1:ℝ) : Integrable (fun _ : ℝ => (1:ℝ)) (seg 1))
  apply hh.mono'
  · refine Measurable.aestronglyMeasurable ?_
    unfold triCost
    exact ((cost_meas h g).comp measurable_fst).ite
      (measurableSet_le measurable_fst measurable_snd) measurable_const
  · filter_upwards [on_sq] with p hp
    change ‖triCost A B p‖ ≤ _
    rcases le_or_gt p.1 p.2 with he | he
    · simp [triCost, he, Real.norm_of_nonneg (cost_bounds h g hp.1).1]
    · simp [triCost, he.not_ge, (cost_bounds h g hp.1).1]

theorem triCost_integral {A B : ℝ → ℝ} (h : Ladder A) (g : Ladder B) :
    (∫ p, triCost A B p ∂sqSeg) = energy A B := by
  rw [integral_prod _ (triCost_int h g)]
  apply integral_congr_ae
  filter_upwards [on_seg] with s hs
  change (∫ y, (if s ≤ y then cost A B s else 0) ∂seg 1) = (1-s)*cost A B s
  calc
    _ = ∫ y, (Ici s).indicator (fun _ => cost A B s) y ∂seg 1 := by
      congr 1
    _ = (1-s)*cost A B s := by
      rw [integral_indicator measurableSet_Ici, integral_const, smul_eq_mul]
      have hr := hi_length hs
      simpa only [hi, measureReal_def, Measure.restrict_apply_univ] using
        congrArg (fun q => q * cost A B s) hr

theorem gain_half (N : ℕ) (hN : 1 ≤ N) : Gain N (1/(8*(N:ℝ))) := by
  intro A B h g ha hb
  have hm := finite_mid h g hN ha hb
  refine ⟨hm,?_⟩
  obtain ⟨hi,he⟩ := net_spec h hN ha
  obtain ⟨hj,hf⟩ := net_spec g hN hb
  obtain ⟨hk,hk'⟩ := net_spec (h.mid g) hN hm
  let C := (sphereCoefficient N / 2) * deg N / 8
  have hC : C / sphereCoefficient N = 1/(8*(N:ℝ)) := by
    have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold C deg
    field_simp [(sphereCoefficient_pos hN).ne',hn]
  have hp : ∀ᵐ p ∂sqSeg,
      (net N A p + net N B p)/2 + C*triCost A B p ≤ net N (blend A B) p := by
    filter_upwards [on_sq, net_mid h g hN] with p hp hle
    by_cases ht : p.1 ≤ p.2
    · have z := bal_mid_gap N hN (h.pos _ hp.1) (g.pos _ hp.1)
        (h.mono hp.1 hp.2 ht) (g.mono hp.1 hp.2 ht)
      have hC' : C * triCost A B p =
          (sphereCoefficient N / 2) * deg N * ((A p.1-B p.1)^2/(8*(A p.1+B p.1))) := by
        simp only [C, triCost, ite_eq_left ht, cost]
        field_simp [(add_pos (h.pos _ hp.1) (g.pos _ hp.1)).ne']
      rw [hC']
      exact z
    · simpa only [triCost, ite_eq_right ht, mul_zero, add_zero] using hle
  have hcost := (triCost_int h g).const_mul C
  have hInt := integral_mono_ae (((hi.add hj).div_const 2).add hcost) hk hp
  have hI :
      (∫ p, ((net N A p + net N B p)/2 + C*triCost A B p) ∂sqSeg) =
        ((∫ p, net N A p ∂sqSeg) + (∫ p, net N B p ∂sqSeg))/2 + C*energy A B := by
    have hA : (∫ p, (net N A p + net N B p)/2 ∂sqSeg) =
        ((∫ p, net N A p ∂sqSeg) + (∫ p, net N B p ∂sqSeg))/2 := by
      rw [integral_div, integral_add hi hj]
    have hspl := integral_add ((hi.add hj).div_const (2:ℝ)) hcost
    simp only [Pi.add_apply] at hspl
    rw [hspl, hA, integral_const_mul, triCost_integral h g]
  simp only [Pi.add_apply] at hInt
  rw [hI] at hInt
  have hs := div_le_div_of_nonneg_right hInt (sphereCoefficient_pos hN).le
  have hD (x y E : ℝ) : ((x+y)/2+C*E)/sphereCoefficient N =
      (x/sphereCoefficient N + y/sphereCoefficient N)/2 + (C/sphereCoefficient N)*E := by
    ring
  rw [hD, hC] at hs
  rw [he, hf, hk', h.quadratic_mid g hN]
  nlinarith only [hs]

end Height041
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
noncomputable section
namespace Height041

variable {N : ℕ} {f : Profile N} {p c t m : ℝ}

theorem near_scale_general (ht : 0 < t) (hf : FiniteNearForm f)
    (hm : MemLp f 2 volume) : FiniteNearForm (P2Mass.amplitude c (dilate t f)) := by
  let r := min t 1
  let g := P2Mass.amplitude c (dilate t f)
  let S := Metric.ball (0 : Space N) 1 \ Metric.ball 0 r
  let K := Metric.closedBall (0 : Space N) 1 \ Metric.ball 0 r
  let F := fun z => ‖z‖ ^ ((0:ℝ) - (N:ℝ)) * translationError g z
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hn : ∀ z ∈ K, z ≠ (0 : Space N) := by
    intro z hz h0
    exact hz.2 (h0 ▸ mem_ball_self (lt_min ht zero_lt_one))
  have hm' : MemLp g 2 (lebesgue N) := (memLp_dilate hm ht).const_mul c
  have hcont : ContinuousOn F K := by
    apply ContinuousOn.mul _ (continuous_translationError hm').continuousOn
    exact continuous_norm.continuousOn.rpow_const
      (fun z hz => Or.inl (norm_ne_zero_iff.mpr (hn z hz)))
  have hi : Integrable (S.indicator F) volume := by
    rw [integrable_indicator_iff (measurableSet_ball.diff measurableSet_ball)]
    exact (hcont.integrableOn_compact hk).mono_set
      (fun _ hx => ⟨ball_subset_closedBall hx.1,hx.2⟩)
  have he : nearIntegrand g = (Metric.ball (0 : Space N) r).indicator
      (fun z => c^2 * nearIntegrand f (t⁻¹ • z)) + S.indicator F := by
    funext z
    rw [Pi.add_apply]
    by_cases hz : z ∈ Metric.ball (0 : Space N) r
    · have hb : z ∈ Metric.ball (0 : Space N) 1 := ball_subset_ball (min_le_right _ _) hz
      have hus : z ∉ S := fun hz' => hz'.2 hz
      have hs : ‖t⁻¹ • z‖ = t⁻¹ * ‖z‖ := by
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le]
      have hz' : t⁻¹ • z ∈ Metric.ball (0 : Space N) 1 := by
        rw [Metric.mem_ball,dist_zero_right,hs,← div_eq_inv_mul,div_lt_one ht]
        rw [Metric.mem_ball,dist_zero_right] at hz
        exact hz.trans_le (min_le_left _ _)
      change nearIntegrand (P2Mass.amplitude c (dilate t f)) z = _
      rw [indicator_of_mem hz,indicator_of_notMem hus,add_zero,nearIntegrand,nearIntegrand,
        translationError_amplitude,translationError_dilate ht,criticalNearKernel,
        indicator_of_mem hb,indicator_of_mem hz',hs,zero_sub,
        Real.mul_rpow (inv_pos.mpr ht).le (norm_nonneg _),
        Real.rpow_neg (inv_pos.mpr ht).le,Real.rpow_natCast,inv_pow,inv_inv]
      ring
    · rw [indicator_of_notMem hz,zero_add,nearIntegrand,criticalNearKernel]
      by_cases hb : z ∈ Metric.ball (0 : Space N) 1
      · rw [indicator_of_mem hb,indicator_of_mem (show z ∈ S from ⟨hb,hz⟩)]
      · rw [indicator_of_notMem hb,indicator_of_notMem (show z ∉ S from fun h => hb h.1),zero_mul]
  have hi' : Integrable (nearIntegrand f) volume := hf
  change Integrable (nearIntegrand g) volume
  rw [he]
  exact (((hi'.comp_smul (inv_pos.mpr ht).ne').const_mul _).indicator measurableSet_ball).add hi

theorem point_gauge {x : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ m) (hm' : m < 2) :
    x^m ≤ (2-m)*x + (m-1)*x^2 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (zero_lt_one.trans_le hm).ne']
    ring_nf
    exact le_rfl
  have hg := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hm'.le)
    (sub_nonneg.mpr hm) hx (sq_nonneg x) (by ring : 2-m+(m-1)=1)
  rw [← Real.rpow_natCast_mul hx, ← Real.rpow_add h,show 2-m+(↑(2:ℕ):ℝ)*(m-1)=m by
    push_cast;ring] at hg
  exact hg

theorem l1_ge_one (hm : 1 ≤ m) (hm' : m < 2) (hf : DensityClass N m f)
    (hi : Integrable f volume) : 1 ≤ ∫ x, f x := by
  have hp := zero_lt_one.trans_le hm
  have hmi : Integrable (fun x => |f x|^m) volume := by
    change Integrable (fun x => |f x|^m) (lebesgue N)
    simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using
      hf.memLp_m.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  have hsi : Integrable (fun x => |f x|^2) volume := by
    change Integrable (fun x => |f x|^2) (lebesgue N)
    simpa only [Real.norm_eq_abs] using hf.memLp_two.integrable_norm_pow (p:=2) (by decide)
  have hle : ∀ᵐ x ∂volume, |f x|^m ≤ (2-m)*f x+(m-1)*|f x|^2 := by
    filter_upwards [hf.nonnegative] with x hx
    rw [abs_of_nonneg hx]
    exact point_gauge hx hm hm'
  have hh := integral_mono_ae hmi ((hi.const_mul (2-m)).add (hsi.const_mul (m-1))) hle
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi.const_mul _) (hsi.const_mul _),integral_const_mul,integral_const_mul] at hh
  change localLq m f ≤ (2-m)*(∫ x,f x)+(m-1)*massL2 f at hh
  rw [hf.moment_m,hf.moment_two] at hh
  exact le_of_mul_le_mul_left (by linarith only [hh]) (sub_pos.mpr hm')

end Height041
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal
namespace Height041

theorem toBrightGeneral {N : ℕ} {p : ℝ} (hN : 1 ≤ N) (hp1 : 1 < p) {f : Profile N}
    (hf : IsGlobalMaximizer N (2/p) f)
    (hi : Integrable f volume) (hbpos : 0 < (∫ x, f x))
    (hfc : ∃ F : ℝ → ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, f x = F ‖x‖) :
    Bright p (hscale (∫ x, f x) f) := by
  let b := ∫ x, f x
  let v := hscale b f
  have hb : 0 < b := hbpos
  have hv_nn : NonnegativeAE v := hscale_nn hb hf.1.nonnegative
  have hv2 : MemLp v 2 volume := hscale_Lp hb hf.1.memLp_two
  have hv1 : Integrable v volume :=
    memLp_one_iff_integrable.mp (hscale_Lp hb (memLp_one_iff_integrable.mpr hi))
  have hv_b : (∫ x, v x) = 1 := by
    rw [integral_eq_localOne hv_nn]
    change localLq 1 (hscale b f) = 1
    rw [hscale_local hN hb, ← integral_eq_localOne hf.1.nonnegative,
      show (1:ℝ)-2 = -1 by norm_num, Real.rpow_neg_one]
    change b⁻¹ * b = 1
    exact inv_mul_cancel₀ hb.ne'
  have hv : Field p v :=
    ⟨hv_nn,hscale_Lp hb hf.1.memLp_m,hv2,hv1,hv_b,
      (hscale_two hN hb f).trans hf.1.moment_two,
      near_scale_general (heightScale_pos hb) hf.2.1 hf.1.memLp_two⟩
  have he := (hv.raw hp1).gauge hN hp1
  have hEq : profit p v = criticalForm f := by
    rw [hv.profit_eq, ← he.2.2]
    exact criticalForm_congr_ae (densityGauge_hscale hN hp1 hb hf.1)
  refine ⟨hv,hscale_rad hb hfc,?_⟩
  intro w hw
  rw [hEq, hw.profit_eq]
  exact (hw.raw hp1).compare hN hp1 hf

theorem hscale_injective_general {N : ℕ} {p b c : ℝ} (hN : 1 ≤ N) (hp : 1 < p)
    (hb : 0 < b) (hc : 0 < c) {f g : Profile N}
    (hf : DensityClass N (2/p) f) (hg : DensityClass N (2/p) g)
    (he : hscale b f =ᵐ[volume] hscale c g) :
    f =ᵐ[volume] g := by
  have hml := localLq_congr_ae he (2/p)
  rw [hscale_local hN hb, hscale_local hN hc, hf.moment_m, hg.moment_m, mul_one, mul_one] at hml
  have hne : 2/p - 2 ≠ 0 := by
    have hp0 : 0 < p := by linarith
    have hh : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
    linarith
  have hbc : b = c := Real.rpow_left_injOn hne hb.le hc.le hml
  subst c
  have hS : 0 < heightScale N b := heightScale_pos hb
  have hpull := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) hS.ne').ae_eq_comp he
  filter_upwards [hpull] with x hx
  change b*f ((heightScale N b)⁻¹ • ((heightScale N b) • x)) =
    b*g ((heightScale N b)⁻¹ • ((heightScale N b) • x)) at hx
  simp only [smul_smul, inv_mul_cancel₀ hS.ne',one_smul] at hx
  exact mul_left_cancel₀ hb.ne' hx

theorem breadth_eq_ae {N : ℕ} {f g : Profile N} (h : f =ᵐ[volume] g) (t : ℝ) :
    breadth f t = breadth g t := by
  unfold breadth superlevelDistribution
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h] with x hx
  exact show t < f x ↔ t < g x by rw [hx]

theorem hscale_breadth_meas {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b)
    {f : Profile N} (hf : Measurable f) (t : ℝ) :
    breadth (hscale b f) t = (b^2)⁻¹ * breadth f (t/b) := by
  let s := heightScale N b
  have hs : 0 < s := heightScale_pos hb
  let Q : Set (Space N) := {x | t/b < f x}
  have hQ : MeasurableSet Q := measurableSet_lt measurable_const hf
  have he : {x : Space N | t < hscale b f x} = (fun x : Space N => s⁻¹ • x) ⁻¹' Q := by
    ext x
    change t < b * f (s⁻¹ • x) ↔ t/b < f (s⁻¹ • x)
    rw [div_lt_iff₀ hb, mul_comm]
  unfold breadth superlevelDistribution
  change (volume {x : Space N | t < hscale b f x}).toReal = (b^2)⁻¹ * (volume Q).toReal
  rw [he, ← Measure.map_apply (measurable_const_smul _) hQ,
    Measure.map_addHaar_smul _ (inv_ne_zero hs.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hs _), show s^N = (b^2)⁻¹ from heightScale_pow hN hb]
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem hscale_breadth {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b)
    {f : Profile N} (hf : AEMeasurable f volume) (t : ℝ) :
    breadth (hscale b f) t = (b^2)⁻¹ * breadth f (t/b) := by
  let g := hf.mk f
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  have hs : 0 < heightScale N b := heightScale_pos hb
  have hcomp : hscale b f =ᵐ[volume] hscale b g := by
    have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N))
      (inv_ne_zero hs.ne')).ae_eq_comp hfg
    filter_upwards [hh] with x hx
    exact congrArg (fun q : ℝ => b*q) hx
  rw [breadth_eq_ae hcomp, hscale_breadth_meas hN hb hf.measurable_mk, ← breadth_eq_ae hfg]

theorem height_tempered {N : ℕ} {p C : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ 2/p) (hm' : 2/p < 2)
    (hC : 1 ≤ C) {f : Profile N} (hf : DensityClass N (2/p) f)
    (hf1 : Integrable f volume) (hfC : (∫ x, f x) ≤ C) (hfD : Distribution (2/p) C f) :
    Tempered (2/p) C (hscale (∫ x, f x) f) := by
  let b := ∫ x, f x
  let m := 2/p
  have hb1 : 1 ≤ b := l1_ge_one hm hm' hf hf1
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hbC : b ≤ C := hfC
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨?_,?_⟩
  · change 1/C ≤ localLq m (hscale b f)
    rw [hscale_local hN hb, hf.moment_m, mul_one]
    have h₁ : C ^ (-1:ℝ) = 1/C := by rw [Real.rpow_neg_one,one_div]
    rw [← h₁]
    calc
      _ ≤ C ^ (m-2) := Real.rpow_le_rpow_of_exponent_le hC (by dsimp [m]; linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hb hbC (by dsimp [m]; linarith)
  · intro u hu
    change u ^ (m-1) * breadth (hscale b f) u ≤ C
    rw [hscale_breadth hN hb hf.memLp_two.aemeasurable]
    have hfactor : u ^ (m-1) * (b^2)⁻¹ =
        b ^ (m-3) * (u/b) ^ (m-1) := by
      rw [Real.div_rpow hu.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le]
      have hpow : b ^ (m-3) * b ^ (-(m-1)) = b^(-2:ℝ) := by
        rw [← Real.rpow_add hb]
        congr 1
        ring
      calc
        _ = u ^ (m-1) * b ^ (-2:ℝ) := by rw [Real.rpow_neg hb.le, Real.rpow_two]
        _ = _ := by rw [← hpow]; ring
    have hCoeff : b ^ (m-3) ≤ 1 := by
      rw [← Real.one_rpow (m-3)]
      exact Real.rpow_le_rpow_of_nonpos zero_lt_one hb1 (by dsimp [m]; linarith)
    rw [← mul_assoc, hfactor, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (div_nonneg hu.le hb.le) _) ENNReal.toReal_nonneg) hCoeff).trans
      (hfD (u/b) (div_pos hu hb))

theorem prepared_of_tail {N : ℕ} {p C : ℝ} (hN : 1 ≤ N) (hp : 1 < p) (hm : 1 ≤ 2/p)
    (hm' : 2/p < 2) (hC : 1 ≤ C)
    (hTail : ∀ {f : Profile N}, IsGlobalMaximizer N (2/p) f → Selection033.centered f →
      Integrable f volume ∧ (∫ x, f x) ≤ C ∧ Distribution (2/p) C f) :
    Prepared N p C := by
  intro f g hf hg hfc hgc
  obtain ⟨hfI,hfB,hfD⟩ := hTail hf hfc
  obtain ⟨hgI,hgB,hgD⟩ := hTail hg hgc
  have hfP := zero_lt_one.trans_le (l1_ge_one hm hm' hf.1 hfI)
  have hgP := zero_lt_one.trans_le (l1_ge_one hm hm' hg.1 hgI)
  exact ⟨hscale (∫ x, f x) f, hscale (∫ x, g x) g,
    toBrightGeneral hN hp hf hfI hfP hfc, toBrightGeneral hN hp hg hgI hgP hgc,
    height_tempered hN hm hm' hC hf.1 hfI hfB hfD,
    height_tempered hN hm hm' hC hg.1 hgI hgB hgD,
    hscale_injective_general hN hp hfP hgP hf.1 hg.1⟩

end Height041
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Height033
open scoped ENNReal

namespace Height041

def UniformTail (N : ℕ) (d C : ℝ) : Prop :=
  ∀ {p : ℝ} (_hp : 1 < p) (_hm : 1 ≤ 2/p) (_hm' : 2/p ≤ 1+d) {f : Profile N},
    IsGlobalMaximizer N (2/p) f → Selection033.centered f →
      Integrable f volume ∧ (∫ x, f x) ≤ C ∧ Distribution (2/p) C f

theorem strip_of_uniform_tail {N : ℕ} {d C : ℝ} (hN : 1 ≤ N) (hd : 0 < d)
    (hC : 1 ≤ C) (hTail : UniformTail N d C) : Strip N := by
  refine ⟨C,d,zero_lt_one.trans_le hC,hd,?_⟩
  intro p hp hm hm'
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlt : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  intro f g hf hg hfc hgc
  exact prepared_of_tail hN hp hm hlt hC (fun hf' hc => hTail hp hm hm' hf' hc) hf hg hfc hgc

theorem edge_of_uniform_tail {N : ℕ} {d C : ℝ} (hN : 1 ≤ N) (hd : 0 < d) (hC : 1 ≤ C)
    (hTail : UniformTail N d C) : Edge N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  exact edge_of_strip hN ⟨_,by positivity, gain_half N hN⟩ (strip_of_uniform_tail hN hd hC hTail)

theorem edge_of_tail (N : ℕ) (hN : 1 ≤ N)
    (h : ∃ C : ℝ, 1 ≤ C ∧ UniformTail N (1/16) C) : Edge N := by
  obtain ⟨C, hC, hT⟩ := h
  exact edge_of_uniform_tail hN (by norm_num) hC hT

end Height041
end
end

end Tf55Prior041

-- Adapted from lean/Conjectures/Tfc/Tf041/Midpoint.lean by @kamyururi (bc30d7a98, Apache-2.0).
-- Relocated the module and namespace to keep the proof package self-contained.

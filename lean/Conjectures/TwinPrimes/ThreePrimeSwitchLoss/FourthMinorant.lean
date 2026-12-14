import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveMarginal
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerEvents
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageDefinition

section PartPriceFourthMinor

namespace Tri.Price
open MeasureTheory Set intervalIntegral
noncomputable section

private theorem product_integrable {f M : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : Measurable M) (hb : ∀ v, M v ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun v => f v*M v) volume a b := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  refine hi.mono_fun (hi.def'.integrable.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro v
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hb v).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb v).2

/-- Split a minorizing fourth-level weight into the exact linear and
constant pieces, including the cases where one or both intervals vanish. -/
private theorem split_minor {a b : ℝ} (ha : a ≤ 1/5) (hab : a ≤ b)
    (M : ℝ → ℝ) (hm : Measurable M) (hb : ∀ v, M v ∈ Icc (0:ℝ) 1) :
    (∫ v in a..b, fourthMinor v * M v) =
      ((27/2)*max 0 (b-1/4)) * (∫ t in (0:ℝ)..1, M (1/4+(b-1/4)*t)) +
      135*(max 0 (min (1/4) b-1/5))^2 *
        (∫ t in (0:ℝ)..1, (2*t)*M (1/5+(min (1/4) b-1/5)*t)) := by
  have hi {x y : ℝ} (h : x ≤ y) :=
    product_integrable h fourthMinor_continuous.continuousOn hm hb
  have low {c : ℝ} (hc : a ≤ c) (hc' : c ≤ 1/5) :
      (∫ v in a..c, fourthMinor v*M v) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := c) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hc] at hv
    dsimp only [fourthMinor]
    rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (hv.2.trans hc')))]
    ring
  rcases le_total b (1/5) with h|h
  · rw [low hab h,max_eq_left (by linarith),max_eq_left
      (sub_nonpos.mpr ((min_le_right _ _).trans h))]
    ring
  let m := min (1/4:ℝ) b
  have hm₁ : 1/5 ≤ m := le_min (by norm_num) h
  have hm₂ : m ≤ b := min_le_right _ _
  have hm₃ : m ≤ 1/4 := min_le_left _ _
  have hlin : (∫ v in (1/5:ℝ)..m, fourthMinor v*M v) =
      135*(m-1/5)^2*(∫ t in (0:ℝ)..1, (2*t)*M (1/5+(m-1/5)*t)) := by
    rw [← fourthLevel_low_affine]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hm₁] at hv
    dsimp only [fourthMinor]
    rw [min_eq_left (hv.2.trans hm₃),max_eq_right (sub_nonneg.mpr hv.1)]
  have hconst : (∫ v in m..b, fourthMinor v*M v) =
      ((27/2)*max 0 (b-1/4)) * (∫ t in (0:ℝ)..1, M (1/4+(b-1/4)*t)) := by
    rcases le_total b (1/4) with h'|h'
    · rw [show m=b from min_eq_right h',integral_same,max_eq_left (sub_nonpos.mpr h')]
      ring
    rw [show m=1/4 from min_eq_left h',max_eq_right (sub_nonneg.mpr h'),← fourthLevel_high_affine]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le h'] at hv
    dsimp only [fourthMinor]
    rw [min_eq_right hv.1]
    norm_num
  rw [← integral_add_adjacent_intervals (hi ha) (hi h),low ha le_rfl,zero_add,
    ← integral_add_adjacent_intervals (hi hm₁) (hi hm₂),hlin,hconst,
    max_eq_right (sub_nonneg.mpr hm₁),add_comm]

theorem fourth_minor_discount {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5) (hab : a ≤ b)
    (hb' : b ≤ 1/2) (M : ℝ → ℝ) (hm : Measurable M) (hb : ∀ v, M v ∈ Icc (0:ℝ) 1) :
    ((27/2)*max 0 (b-1/4)) * (∫ t in (0:ℝ)..1, M (1/4+(b-1/4)*t)) +
      135*(max 0 (min (1/4) b-1/5))^2 *
        (∫ t in (0:ℝ)..1, (2*t)*M (1/5+(min (1/4) b-1/5)*t)) ≤
        (∫ v in a..b, fourthSlope v * M v) := by
  rw [← split_minor ha' hab M hm hb]
  refine intervalIntegral.integral_mono_on hab
    (product_integrable hab fourthMinor_continuous.continuousOn hm hb)
    (product_integrable hab (fourthSlope_continuousOn ha hb') hm hb) ?_
  exact fun v hv => mul_le_mul_of_nonneg_right
    (fourthMinor_le_slope (ha.trans_le hv.1) (hv.2.trans hb')) (hb v).1

end
end Tri.Price

end PartPriceFourthMinor

section PartPriceFourth

namespace Tri.Price
open MeasureTheory Set LayerBox
noncomputable section

private theorem affine_windows {k p u A b : ℝ}
    (he : A = 5/8-k-p-u*(5/8-k-p)) (hA : 0 < A)
    (hb : A*b = u*(5/8-k-p)) (v : ℝ) :
    A*(1/4+(b-1/4)*v) = stageW 1 ⟨k,p,u,v⟩ ∧
    A*(1/5+(min (1/4) b-1/5)*v) = stageW 2 ⟨k,p,u,v⟩ := by
  norm_num [stageW,level,third,edge]
  rw [← he,← hb,show min (A*b) (A/4) = A*min (1/4) b by
    rw [mul_min_of_nonneg _ _ hA.le,min_comm]
    ring_nf]
  constructor <;> ring

private theorem combine_fourth {u A d : ℝ} (hd : 0 < d) (hu : 0 < u)
    (hu' : u ≤ 1/3) (he : A = d*(1-u)) (x y : ℝ) :
    (fourthJHigh u*x+fourthJLow u*y)/d^2 =
    d/(u*d)*(1/A^2*(((27/2)*max 0 (u/(1-u)-1/4))*x+
      135*(max 0 (min (1/4) (u/(1-u))-1/5))^2*y)) := by
  have h : 0 < 1-u := by linarith
  rw [fourthJHigh,fourthJLow,he]
  field_simp

/-- The low piece has triangular density, the high piece uniform density.
The discarded lower tail lies entirely where the minorant vanishes. -/
theorem fourth_discount {k p u : ℝ} (hk : k ∈ Icc (0:ℝ) (3/56))
    (hp : p ∈ Icc (0:ℝ) (5/12)) (hu : u ∈ Icc (1/1000:ℝ) (1/3))
    (hz : 1/1000 ≤ u*(5/8-k-p)) (M : ℝ → ℝ) (hm : Measurable M)
    (hb : ∀ w, M w ∈ Icc (0:ℝ) 1) :
    let L:=5/8-k
    let z:=u*(L-p)
    (fourthJHigh u*(∫ v in Icc (0:ℝ) 1, M (stageW 1 ⟨k,p,u,v⟩)) +
      fourthJLow u*(∫ v in Icc (0:ℝ) 1, 2*v*M (stageW 2 ⟨k,p,u,v⟩)))/(L-p)^2 ≤
    (L-p)/z * (∫ w in Icc (1/1000:ℝ) z, fourthLevelKernel (p+z) w L * M w) := by
  intro L z
  let A := L-(p+z)
  let a := (1/1000:ℝ)/A
  let b := u/(1-u)
  have hl : 4/7 ≤ L := by unfold L; linarith [hk.2]
  have hd : 0 < L-p := by linarith [hp.2]
  have hu₀ : 0 < u := by linarith [hu.1]
  have hu₁ : 0 < 1-u := by linarith [hu.2]
  have he : A = (L-p)*(1-u) := by unfold A z; ring
  have hA : 0 < A := he.symm ▸ mul_pos hd hu₁
  have hA₁ : A = 5/8-k-p-u*(5/8-k-p) := by unfold A z L; ring
  have hleft : A*a=1/1000 := by unfold a; field_simp
  have hright : A*b=z := by rw [he]; unfold b z; field_simp
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/5 := by
    have hw := fourthLevel_w_lower hl hp.2 hu.2 (le_refl (1/5:ℝ))
    rw [← he] at hw
    exact (mul_le_mul_iff_right₀ hA).mp (by linarith)
  have hab : a ≤ b := (mul_le_mul_iff_right₀ hA).mp (by rw [hleft,hright]; exact hz)
  have hb' : b ≤ 1/2 := (div_le_iff₀ hu₁).mpr (by linarith [hu.2])
  have h := fourth_minor_discount ha ha' hab hb' (fun v => M (A*v))
    (hm.comp (measurable_const.mul measurable_id)) (fun t => hb (A*t))
  have hw (v : ℝ) := affine_windows hA₁ hA hright v
  simp_rw [fun v => (hw v).1,fun v => (hw v).2] at h
  have hC := fourthLevel_change_w (P := p+z) (L := L) (sub_pos.mp hA) ha hab M
  rw [show L-(p+z)=A from rfl,hleft,hright] at hC
  have hz' : 1/1000 ≤ z := hz
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hz',hC,
    combine_fourth hd hu₀ hu.2 he]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

end
end Tri.Price

end PartPriceFourth

section PartPriceFourthPaid

namespace Tri.Price

open MeasureTheory Set LayerPolicy
open scoped Classical

noncomputable section

def passFourth (L x y z a b c w : ℝ) : ℝ :=
  if FourthTest L x y z w a b c then 1 else 0

theorem passFourth_measurable (L x y z a b c : ℝ) : Measurable (passFourth L x y z a b c) :=
  Measurable.ite
    (fourthTest_measurableSet (measurable_const (a := L))
      (measurable_const (a := x)) (measurable_const (a := y)) (measurable_const (a := z))
      measurable_id (measurable_const (a := a)) (measurable_const (a := b))
      (measurable_const (a := c))) measurable_const measurable_const

theorem passFourth_bounds (L x y z a b c w : ℝ) :
    passFourth L x y z a b c w ∈ Icc (0:ℝ) 1 := by
  unfold passFourth
  split <;> norm_num

/-- On the safe part of the third layer, the fourth deduction is precisely
the accepted fourth test up to w=z. The other conditions are constant. -/
private theorem continuousFourth_pass {L x y z p a b c : ℝ} (hp : x+y=p)
    (hyx : y ≤ x) (hzy : z ≤ y) (hL : L ≤ 5/8) (hl : 4/7 < L)
    (hs : p+3*z ≤ rectThird x y z a b c) (hf : rectThird x y z a b c < L) :
    continuousFourthDensity a b c L x y z =
      (Iic z).indicator (fun w =>
        (fourthLevelKernel (p+z) w L * passFourth L x y z a b c w)/(x*y*z)) := by
  have h₀ : p+3*z ≤ L := hs.trans hf.le
  have h₁ : p+3*z ≤ 4/7 ∨ LayerRect (p+3*z) x y z a b c := by
    rcases le_or_gt (p+3*z) (4/7) with h|h
    · exact Or.inl h
    exact Or.inr ((rectThird_level_iff h (h₀.trans hL)).mp hs)
  have h₂ : ¬ LayerRect L x y z a b c :=
    fun h => hf.not_ge ((rectThird_level_iff hl hL).mpr h)
  funext w
  by_cases hw : w ≤ z
  · rw [indicator_of_mem (mem_Iic.mpr hw)]
    simp only [continuousFourthDensity,hw,hzy,hyx,hp,h₀,h₁,h₂,true_and,passFourth]
    by_cases h : FourthTest L x y z w a b c <;> simp [h]
  simp [continuousFourthDensity,hw]

private theorem continuousFourth_full {L x y z p a b c : ℝ} (hp : x+y=p)
    (hyx : y ≤ x) (hzy : z ≤ y) (hx : x ≤ 5/24) (hL : L ≤ 5/8) (hl : 4/7 < L)
    (hs : p+3*z ≤ rectThird x y z a b c) (hf : rectThird x y z a b c < L) :
    (∫ w in Icc (1/1000:ℝ) (5/24), continuousFourthDensity a b c L x y z w) =
      (∫ w in Icc (1/1000:ℝ) z,
        fourthLevelKernel (p+z) w L * passFourth L x y z a b c w)/(x*y*z) := by
  have he : Icc (1/1000:ℝ) (5/24) ∩ Iic z = Icc (1/1000:ℝ) z := by
    ext w
    simp only [mem_inter_iff,mem_Icc,mem_Iic]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (hzy.trans (hyx.trans hx))⟩,h.2⟩⟩
  rw [continuousFourth_pass hp hyx hzy hL hl hs hf,setIntegral_indicator measurableSet_Iic,he,
    integral_div]

private theorem pay_strip {x y z p d A s v : ℝ} (hx : x=p/2+d) (hy : y=p/2-d)
    (hxy : 0 < x*y) (h : s/A^2 ≤ A/z * v) :
    stripKernel p d/A^2*s ≤ A*(v/(x*y*z)) := by
  have he : stripKernel p d = 1/(x*y) := by rw [stripKernel,hx,hy]; ring_nf
  rw [he]
  calc
    _ = (1/(x*y)) * (s/A^2) := by ring
    _ ≤ (1/(x*y)) * (A/z*v) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem fourth_paid {k p u d a b c : ℝ} (hk : k ∈ Icc (0:ℝ) (3/56))
    (hp : p ∈ Icc (0:ℝ) (5/12)) (hu : u ∈ Icc (1/1000:ℝ) (1/3))
    (hd : d ∈ Icc (0:ℝ) (5/24))
    (hz : 1/1000 ≤ u*(5/8-k-p)) (hzy : u*(5/8-k-p) ≤ p/2-d) (hx : p/2+d ≤ 5/24)
    (hl : 4/7 < 5/8-k)
    (hs : p+3*(u*(5/8-k-p)) ≤ rectThird (p/2+d) (p/2-d) (u*(5/8-k-p)) a b c)
    (hf : rectThird (p/2+d) (p/2-d) (u*(5/8-k-p)) a b c < 5/8-k) :
    let L := 5/8-k
    let z := u*(L-p)
    let x := p/2+d
    let y := p/2-d
    let M := passFourth L x y z a b c
    (stripKernel p d/(L-p)^2) *
      (fourthJHigh u*(∫ v in Icc (0:ℝ) 1, M (stageW 1 ⟨k,p,u,v⟩)) +
        fourthJLow u*(∫ v in Icc (0:ℝ) 1, 2*v*M (stageW 2 ⟨k,p,u,v⟩))) ≤
      (L-p) * (∫ w in Icc (1/1000:ℝ) (5/24), continuousFourthDensity a b c L x y z w) := by
  intro L z x y M
  have hsum : x+y=p := by unfold x y; ring
  have hyx : y ≤ x := by unfold x y; linarith [hd.1]
  have hy₀ : 0 < y := by unfold y; linarith
  have hL : L ≤ 5/8 := by unfold L; linarith [hk.1]
  rw [continuousFourth_full hsum hyx hzy hx hL hl hs hf]
  exact pay_strip rfl rfl (mul_pos (hy₀.trans_le hyx) hy₀)
    (fourth_discount hk hp hu hz M (passFourth_measurable _ _ _ _ _ _ _)
      (passFourth_bounds _ _ _ _ _ _ _))

end
end Tri.Price

end PartPriceFourthPaid

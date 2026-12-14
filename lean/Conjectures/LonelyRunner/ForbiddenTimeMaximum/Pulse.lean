import Mathlib

/- Problem and phase-window argument: lXiaoSel1, ForbiddenTimeMaximum.
Survey background: https://arxiv.org/abs/2409.20160v3.
We use monotonicity of interval integrals for the two bounds on the last arc. -/

open MeasureTheory Set intervalIntegral
namespace Forbidden
noncomputable section

def rho (x : ℝ) := min (Int.fract x) (1 - Int.fract x)
def pulse (d : ℝ) : ℝ → ℝ := {x : ℝ | rho (x-d) < d}.indicator (fun _ => 1)

theorem rho_meas : Measurable rho :=
  measurable_id.fract.min (measurable_const.sub measurable_id.fract)

theorem pulse_period (d : ℝ) : Function.Periodic (pulse d) 1 := by
  intro x
  simp only [pulse,Set.indicator,mem_ofPred_eq,rho,show x+1-d=x-d+1 by ring, Int.fract_add_one]
  rfl

theorem pulse_int (d a b : ℝ) : IntervalIntegrable (pulse d) volume a b := by
  have hm : MeasurableSet {x : ℝ | rho (x-d) < d} :=
    measurableSet_lt (rho_meas.comp (measurable_id.sub measurable_const)) measurable_const
  have h : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  exact ⟨h.1.indicator hm,h.2.indicator hm⟩

theorem arc_mem {x d : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    rho (x-d) < d ↔ x ∈ Ioo (0:ℝ) (2*d) := by
  obtain ⟨hx0,hx1⟩ := hx
  unfold rho
  rw [min_lt_iff,mem_Ioo]
  by_cases h : d ≤ x
  · rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    constructor
    · rintro (h₁|h₁) <;> constructor <;> linarith
    · intro h₁
      left
      linarith
  · have hs : Int.fract (x-d) = x-d+1 := by
      rw [← Int.fract_add_one (x-d)]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    rw [hs]
    exact iff_of_true (Or.inr (by linarith)) ⟨hx0,by linarith⟩

theorem left_arc {d y : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (∫ x in (0:ℝ)..y, pulse d x) = min y (2*d) := by
  calc
    _ = ∫ x in (0:ℝ)..y, (Ioo (0:ℝ) (2*d)).indicator (fun _ => (1:ℝ)) x := by
      apply integral_congr_Ioo_of_le hy
      intro x hx
      simp only [pulse,Set.indicator,mem_ofPred_eq,arc_mem hd hb
        (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,hx.2.trans_le hy'⟩)]
    _ = _ := by
      rw [integral_of_le hy,integral_Ioc_eq_integral_Ioo,setIntegral_indicator measurableSet_Ioo,
        Ioo_inter_Ioo,max_self,setIntegral_const,smul_eq_mul,mul_one,
        Real.volume_real_Ioo,sub_zero,max_eq_left (le_min hy (by linarith))]

theorem turn {d : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (u : ℝ) :
    (∫ x in u..u+1, pulse d x) = 2*d := by
  rw [(pulse_period d).intervalIntegral_add_eq u 0,zero_add,left_arc hd hb
    (by norm_num) le_rfl, min_eq_right hb]

theorem arc_le {d y : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (u : ℝ) : (∫ x in u..u+y, pulse d x) ≤ min y (2*d) := by
  have hu : u ≤ u+y := by linarith
  apply le_min
  · have hle : pulse d ≤ fun _ => (1:ℝ) := by
      intro x
      simp only [pulse,Set.indicator]
      split <;> norm_num
    refine (intervalIntegral.integral_mono hu (pulse_int d _ _) intervalIntegrable_const hle).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,add_sub_cancel_left]
  · rw [← turn hd hb u]
    apply integral_mono_interval le_rfl hu (by linarith) _ (pulse_int d _ _)
    exact .of_forall fun x => by
      simp only [Pi.zero_apply,pulse,Set.indicator]
      split <;> norm_num

theorem cover {d : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (u T : ℝ) :
    (∫ x in u..u+T, pulse d x) = 2*d*(⌊T⌋:ℤ) +
      ∫ x in u..u+Int.fract T, pulse d x := by
  let v := u + Int.fract T
  have hf := (pulse_period d).intervalIntegral_add_zsmul_eq ⌊T⌋ v (pulse_int d)
  have he : v + ⌊T⌋ • (1:ℝ) = u + T := by
    rw [zsmul_eq_mul,mul_one]
    unfold v
    linarith only [Int.floor_add_fract T]
  rw [he,turn hd hb v,zsmul_eq_mul] at hf
  rw [← integral_add_adjacent_intervals (pulse_int d u v) (pulse_int d v (u+T)),hf]
  unfold v
  ring

theorem maximum_bound {d : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (u T : ℝ) :
    (∫ x in u..u+T, pulse d x) ≤ 2*d*(⌊T⌋:ℤ) + min (Int.fract T) (2*d) := by
  rw [cover hd hb]
  exact add_le_add_right (arc_le hd hb (Int.fract_nonneg T) (Int.fract_lt_one T).le u) _

theorem maximum_left {d : ℝ} (hd : 0 < d) (hb : 2*d ≤ 1) (T : ℝ) :
    (∫ x in (0:ℝ)..0+T, pulse d x) = 2*d*(⌊T⌋:ℤ) + min (Int.fract T) (2*d) := by
  rw [cover hd hb,zero_add,left_arc hd hb (Int.fract_nonneg T) (Int.fract_lt_one T).le]

def duration (s L w d a : ℝ) : ℝ :=
  volume.real {t : ℝ | t ∈ Icc s (s + L) ∧ rho (w*t+a) < d}

theorem rescale {L w : ℝ} (hL : 0 < L) (hw : 0 < w) (s d a : ℝ) :
    duration s L w d a =
      (∫ x in (w*s+a+d)..(w*s+a+d+w*L), pulse d x) / w := by
  let S := {t : ℝ | rho (w*t+a) < d}
  have hs : MeasurableSet S :=
    measurableSet_lt (rho_meas.comp ((measurable_const.mul measurable_id).add measurable_const))
      measurable_const
  have he : S.indicator (fun _ => (1:ℝ)) = fun t => pulse d (w*t+(a+d)) := by
    funext t
    simp only [S,pulse,Set.indicator,mem_ofPred_eq,show w*t+(a+d)-d=w*t+a by ring]
  calc
    _ = ∫ t in s..s+L, S.indicator (fun _ => (1:ℝ)) t := by
      rw [integral_of_le (by linarith : s ≤ s+L),setIntegral_congr_set Ioc_ae_eq_Icc,
        setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
      rfl
    _ = _ := by
      rw [he,integral_comp_mul_left (fun x => pulse d (x+(a+d))) hw.ne',
        integral_comp_add_right,smul_eq_mul,← div_eq_inv_mul,
        show w*s+(a+d) = w*s+a+d by ring,
        show w*(s+L)+(a+d) = w*s+a+d+w*L by ring]

end
end Forbidden

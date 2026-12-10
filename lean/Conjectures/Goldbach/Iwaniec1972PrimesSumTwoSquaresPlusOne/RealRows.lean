import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.ContinuousMass

open Finset Filter MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace IwaniecShift.ContinuousMass

/-- A continuous row extended below its active interval and zero above its support. -/
structure Row where
  f : ℝ → ℝ
  R : ℝ
  R_one : 1 ≤ R
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  anti : Antitone f
  vanish : ∀ x, R ≤ x → f x = 0

def Row.density (h : Row) (v : ℝ) := h.f v / radius v

theorem Row.cont_density (h : Row) : Continuous h.density :=
  h.cont.div (by unfold radius; fun_prop) (fun v => (sqrt_pos.mpr (by positivity)).ne')

theorem Row.nonneg_density (h : Row) (v : ℝ) : 0 ≤ h.density v :=
  div_nonneg (h.nonneg _) (sqrt_nonneg _)

def rowStart (a x : ℝ) := max a (sqrt ((max 0 x)^2-1))

private theorem start_mono (a : ℝ) : Monotone (rowStart a) := by
  intro x y hxy
  apply max_le_max_left
  apply sqrt_le_sqrt
  exact sub_le_sub_right (pow_le_pow_left₀ (le_max_left ..) (max_le_max_left _ hxy) _) _

def Row.next (h : Row) (a : ℝ) : Row where
  f x := ∫ v in min h.R (rowStart a x)..h.R, h.density v
  R := sqrt (1+h.R^2)
  R_one := le_sqrt_of_sq_le (by nlinarith [sq_nonneg h.R])
  cont := by
    have hc : Continuous (fun t : ℝ => ∫ v in h.R..t, h.density v) :=
      intervalIntegral.continuous_primitive (fun s t => h.cont_density.intervalIntegrable s t) h.R
    have hF : Continuous (fun x => min h.R (rowStart a x)) := by unfold rowStart; fun_prop
    exact (hc.comp hF).neg.congr (fun x => by simp only [Function.comp_apply,Pi.neg_apply]; exact (intervalIntegral.integral_symm _ _).symm)
  nonneg x := intervalIntegral.integral_nonneg (min_le_left ..) (fun v _ => h.nonneg_density v)
  anti := by
    intro x y hxy
    apply intervalIntegral.integral_mono_interval (min_le_min_left _ (start_mono a hxy))
      (min_le_left ..) le_rfl (Eventually.of_forall h.nonneg_density)
      (h.cont_density.intervalIntegrable _ _)
  vanish x hx := by
    have hx0 := (sqrt_nonneg _).trans hx
    have hr : h.R ≤ sqrt ((max 0 x)^2-1) := by
      rw [max_eq_right hx0]
      apply le_sqrt_of_sq_le
      nlinarith only [sq_sqrt (by positivity : (0:ℝ)≤1+h.R^2),
        pow_le_pow_left₀ (sqrt_nonneg _) hx 2]
    unfold rowStart
    rw [min_eq_left (hr.trans (le_max_right a _)),intervalIntegral.integral_same]

def triangle : Row where
  f x := max 0 (sqrt 2-max 0 x)
  R := sqrt 2
  R_one := le_sqrt_of_sq_le (by norm_num)
  cont := by fun_prop
  nonneg x := le_max_left .. 
  anti := by intro x y h; exact max_le_max_left _ (sub_le_sub_left (max_le_max_left _ h) _)
  vanish x hx := max_eq_left (sub_nonpos.mpr (hx.trans (le_max_right ..)))

def embedRow (a : ℝ) (h : Row) (x : ℝ) : ℝ≥0∞ :=
  if a ≤ x then ENNReal.ofReal (h.f x) else 0

theorem first_eq_triangle : first = embedRow 0 triangle := by
  funext x
  by_cases hx : 0 ≤ x
  · by_cases hr : x ≤ sqrt 2
    · simp [first,embedRow,triangle,hx,hr]
    · simp [first,embedRow,triangle,hx,hr,max_eq_left (sub_nonpos.mpr (le_of_not_ge hr))]
  · simp [first,embedRow,hx]

theorem step_eq_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Row) :
    step b (embedRow a h) = embedRow b (h.next a) := by
  funext x
  by_cases hx : b ≤ x
  · let l := min h.R (rowStart a x)
    have hl : l ≤ h.R := min_le_left ..
    have hx0 := hb.trans hx
    have hcol (v : ℝ) : column b (embedRow a h) x v =
        (Icc l h.R).indicator (fun u => ENNReal.ofReal (h.density u)) v := by
      by_cases hvR : h.R ≤ v
      · have hh := h.vanish v hvR
        simp [column,embedRow,Row.density,hh,Set.indicator,ite_self]
      · have hvr := le_of_not_ge hvR
        have cond : v ∈ Icc l h.R ↔ a ≤ v ∧ x ≤ radius v := by
          have hv : v < h.R := lt_of_not_ge hvR
          simp only [Set.mem_Icc,l,min_le_iff,not_le.mpr hv,false_or,hvr,and_true,rowStart,max_eq_right hx0,max_le_iff]
          by_cases hav : a ≤ v
          · have hv0 := ha.trans hav
            simp only [hav,true_and,radius,Real.sqrt_le_iff,Real.le_sqrt hx0 (by positivity : (0:ℝ)≤1+v^2),hv0]
            constructor <;> intro H <;> nlinarith
          · simp [hav]
        have hid : ENNReal.ofReal (h.density v) =
            ENNReal.ofReal (h.f v) / ENNReal.ofReal (radius v) :=
          ENNReal.ofReal_div_of_pos (sqrt_pos.mpr (by positivity))
        by_cases hav : a ≤ v <;> by_cases hxr : x ≤ radius v <;>
          simp [column,embedRow,Set.indicator,cond,hx,hav,hxr,hid]
    change (∫⁻ v, column b (embedRow a h) x v) = _
    simp_rw [hcol]
    rw [lintegral_indicator measurableSet_Icc,←ofReal_integral_eq_lintegral_ofReal
      h.cont_density.integrableOn_Icc (Eventually.of_forall (fun v => h.nonneg_density v)),
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hl]
    simp [embedRow,hx,Row.next,l]
  · simp [step,column,embedRow,hx]

theorem kernel_le_next (h : Row) {a x u v : ℝ} (hu : rowStart a x ≤ u) (hv : u ≤ v) :
    (∫ t in u..v, h.density t) ≤ (h.next a).f x := by
  let l := min h.R (rowStart a x)
  let r := max h.R v
  have hl : l ≤ u := (min_le_right ..).trans hu
  have hvr : v ≤ r := le_max_right ..
  have hr : h.R ≤ r := le_max_left ..
  have he : ∫ t in h.R..r, h.density t = 0 := by
    calc
      _ = ∫ _t in h.R..r, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hr] at ht
        simp [Row.density,h.vanish _ ht.1]
      _ = _ := intervalIntegral.integral_zero
  have H := intervalIntegral.integral_mono_interval hl hv hvr
    (Eventually.of_forall h.nonneg_density) (h.cont_density.intervalIntegrable (μ:=volume) l r)
  have HH := intervalIntegral.integral_add_adjacent_intervals (h.cont_density.intervalIntegrable (μ:=volume) l h.R)
    (h.cont_density.intervalIntegrable h.R r)
  rw [he,add_zero] at HH
  exact H.trans_eq HH.symm

end IwaniecShift.ContinuousMass

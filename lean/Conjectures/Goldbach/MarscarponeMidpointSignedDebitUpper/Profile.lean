import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedRows.MidpointRows

namespace SignedDebit
open MidpointRows MidpointWindow
open scoped Interval
noncomputable section

def head := ∫ v in u..z, Real.log ((1-v-u)/u)/(v*(1-v))
def tail := ∫ v in u..(1/3 : ℝ), Real.log ((1-2*v)/v)/(v*(1-v))
def basic (x : ℝ) := 2/(c-x)
def side (x : ℝ) := 1/4 + (c-x)*(1-3*z)/2 - (c-x)*u
def area (x : ℝ) := (c-x)*u*side x
def bonus (x : ℝ) := G/(c-x) - Real.log (z/u)^3/(12*area x)
def sharp (x : ℝ) := basic x - bonus x

theorem sides {x : ℝ} (hl : x₀ ≤ x) (hu : x ≤ c/2) :
    1/20 ≤ (c-x)*u ∧ 1/20 ≤ side x := by
  unfold x₀ at hl
  unfold c at hu
  unfold side c u z
  constructor <;> linarith

theorem area_lower {x : ℝ} (hl : x₀ ≤ x) (hu : x ≤ c/2) :
    1/400 ≤ area x := by
  obtain ⟨h₁,h₂⟩ := sides hl hu
  exact le_trans (by norm_num : (1:ℝ)/400 ≤ 1/20*(1/20))
    (mul_le_mul h₁ h₂ (by norm_num) (by linarith))

theorem basic_cont {a b : ℝ} (hb : b < c) : ContinuousOn basic (Set.Icc a b) := by
  exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    (fun x hx => sub_ne_zero.mpr (hx.2.trans_lt hb).ne')

theorem bonus_cont : ContinuousOn bonus (Set.Icc x₀ (c/2)) := by
  unfold bonus
  refine ContinuousOn.sub (f := fun x => G / (c-x)) (g := fun x => Real.log (z/u)^3 / (12*area x)) ?_ ?_
  · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun x hx => sub_ne_zero.mpr (hx.2.trans_lt (by norm_num [c] : c/2 < c)).ne')
  · refine ContinuousOn.div (g := fun x => 12*area x) continuousOn_const ?_ ?_
    · unfold area side
      fun_prop
    · intro x hx
      have ha := area_lower hx.1 hx.2
      exact ne_of_gt (mul_pos (by norm_num) (by linarith))

theorem sharp_cont : ContinuousOn sharp (Set.Icc x₀ (c/2)) :=
  (basic_cont (by norm_num [c])).sub bonus_cont

theorem basic_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < c) :
    (∫ x in a..b, basic x / x) = direct a - direct b := by
  have hi : ContinuousOn (fun x => basic x / x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (basic_cont hb).div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t => -direct t) (basic x / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx₀ := ha.trans_le hx.1
    have hcx := sub_pos.mpr (hx.2.trans_lt hb)
    have hc : 0 < c := by norm_num [c]
    have h := (((((hasDerivAt_id' x).const_sub c).div (hasDerivAt_id' x) hx₀.ne').log
      (div_pos hcx hx₀).ne').const_mul (2/c)).neg
    unfold direct basic
    convert h using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable)]
  ring

theorem sharp_integral :
    (∫ x in x₀..(c/2), sharp x / x) + (∫ x in (c/2)..yStar, basic x / x) =
      direct x₀ - direct yStar - correction := by
  have hx : 0 < x₀ := by norm_num [x₀]
  have hle : x₀ ≤ c/2 := by norm_num [x₀,c]
  have hc : c/2 < c := by norm_num [c]
  have h₁ : IntervalIntegrable (fun x => basic x/x) MeasureTheory.volume x₀ (c/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact (basic_cont hc).div continuousOn_id (fun x h => (hx.trans_le h.1).ne')
  have h₂ : IntervalIntegrable (fun x => bonus x/x) MeasureTheory.volume x₀ (c/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact bonus_cont.div continuousOn_id (fun x h => (hx.trans_le h.1).ne')
  have hc' : (∫ x in x₀..(c/2), bonus x/x) = correction := by
    unfold correction x₀ bonus area side
    apply intervalIntegral.integral_congr
    intro x _
    dsimp
    ring_nf
  simp only [sharp,sub_div]
  rw [intervalIntegral.integral_sub h₁ h₂, hc', basic_integral hx hle hc,
    basic_integral (hx.trans_le hle) (by norm_num [c,yStar]) (by norm_num [c,yStar])]
  ring

end
end SignedDebit

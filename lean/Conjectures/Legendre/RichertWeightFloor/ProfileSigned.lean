import Conjectures.Legendre.RichertWeightFloor.Leaf
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

section ProfileDickmanPart

open Set Filter MeasureTheory
open scoped Topology
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve

noncomputable section

private theorem profile_gap_eq {s : ℝ} (hs : 0 < s) :
    profileGap s = delayDifference jr1965DelayConstant s / jr1965DelayConstant := by
  unfold profileGap leafUpperProfile leafLowerProfile jr1965F jr1965f delayFunction delayDifference
  field_simp [hs.ne', profileConstant_pos.ne']

theorem profile_gap_initial {s : ℝ} (hs : 0 < s) (hs₂ : s ≤ 2) : profileGap s = 1 := by
  rw [profile_gap_eq hs, delayDifference_initial _ hs₂, div_self profileConstant_pos.ne']

theorem profile_gap_pos {s : ℝ} (hs : 0 < s) : 0 < profileGap s := by
  rw [profile_gap_eq hs]
  exact div_pos (delayDifference_pos profileConstant_pos _) profileConstant_pos

theorem continuousOn_profileGap : ContinuousOn profileGap (Ioi 0) := by
  refine ((continuous_delayDifference jr1965DelayConstant).div_const
    jr1965DelayConstant).continuousOn.congr ?_
  exact fun _ hs => profile_gap_eq hs

theorem antitoneOn_profileGap : AntitoneOn profileGap (Ioi 0) := by
  intro s hs t ht hst
  rw [profile_gap_eq hs, profile_gap_eq ht]
  exact div_le_div_of_nonneg_right (antitone_delayDifference profileConstant_pos hst)
    profileConstant_pos.le

theorem profile_gap_renewal {s : ℝ} (hs : 2 ≤ s) :
    (s - 1) * profileGap s = ∫ t in (s - 1)..s, profileGap t := by
  have h₀ : 0 < s := by linarith only [hs]
  have hle : s - 1 ≤ s := by linarith
  have hint : (∫ t in (s - 1)..s, profileGap t) =
      ∫ t in (s - 1)..s, delayDifference jr1965DelayConstant t / jr1965DelayConstant := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact profile_gap_eq (by linarith only [ht.1, hs])
  rw [profile_gap_eq h₀, hint, intervalIntegral.integral_div, ← mul_div_assoc,
    delayDifference_renewal jr1965DelayConstant hs]

theorem hasDerivAt_profileGap {s : ℝ} (hs : 2 < s) :
    HasDerivAt profileGap (-profileGap (s - 1) / (s - 1)) s := by
  have hh : 0 < s - 1 := by linarith only [hs]
  have h := (hasDerivAt_delayDifference jr1965DelayConstant hs).div_const jr1965DelayConstant
  have he : -delayDifference jr1965DelayConstant (s - 1) / (s - 1) / jr1965DelayConstant =
      -profileGap (s - 1) / (s - 1) := by
    rw [profile_gap_eq hh, neg_div, neg_div, neg_div, div_right_comm]
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show 0 < s by linarith only [hs])] with t ht
  exact profile_gap_eq ht

theorem convexOn_profileGap : ConvexOn ℝ (Ici 2) profileGap := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 2)
    (continuousOn_profileGap.mono (fun t ht => show 0 < t by linarith only [mem_Ici.mp ht]))
  · intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    exact (hasDerivAt_profileGap ht).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici, mem_Ioi] at hx hy
    rw [(hasDerivAt_profileGap hx).deriv, (hasDerivAt_profileGap hy).deriv, neg_div, neg_div]
    apply neg_le_neg
    have hx₀ : 0 < x - 1 := by linarith only [hx]
    have hy₀ : 0 < y - 1 := by linarith only [hy]
    have hxy₁ : x - 1 ≤ y - 1 := sub_le_sub_right hxy 1
    calc
      profileGap (y - 1) / (y - 1) ≤ profileGap (y - 1) / (x - 1) :=
        div_le_div_of_nonneg_left (profile_gap_pos hy₀).le hx₀ hxy₁
      _ ≤ profileGap (x - 1) / (x - 1) :=
        div_le_div_of_nonneg_right (antitoneOn_profileGap hx₀ hy₀ hxy₁) hx₀.le

theorem profile_gap_step {s : ℝ} (hs : 3 ≤ s) :
    (2 * s - 3) * profileGap s ≤ profileGap (s - 1) := by
  have hle : s - 1 ≤ s := by linarith
  have ha : s - 1 ∈ Ici (2 : ℝ) := by change 2 ≤ s - 1; linarith only [hs]
  have hb : s ∈ Ici (2 : ℝ) := by change 2 ≤ s; linarith only [hs]
  let chord := fun t => (s - t) * profileGap (s - 1) + (t - (s - 1)) * profileGap s
  have hchord (t : ℝ) (ht : t ∈ Icc (s - 1) s) : profileGap t ≤ chord t := by
    have hc : profileGap ((s - t) • (s - 1) + (t - (s - 1)) • s) ≤
        (s - t) • profileGap (s - 1) + (t - (s - 1)) • profileGap s :=
      convexOn_profileGap.2 ha hb (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1) (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (s - t) * (s - 1) + (t - (s - 1)) * s = t by ring] at hc
    exact hc
  have hci : IntervalIntegrable chord volume (s - 1) s := by
    have h : Continuous chord := by dsimp [chord]; fun_prop
    exact h.intervalIntegrable _ _
  have hpi : IntervalIntegrable profileGap volume (s - 1) s := by
    apply (continuousOn_profileGap.mono ?_).intervalIntegrable
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact show 0 < t from by linarith only [ht.1, hs]
  have hid : IntervalIntegrable (fun t : ℝ => t) volume (s - 1) s :=
    continuous_id.intervalIntegrable _ _
  have hlin₁ : (∫ t in (s - 1)..s, s - t) = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hid,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hlin₂ : (∫ t in (s - 1)..s, t - (s - 1)) = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_sub hid (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hc₁ : Continuous (fun t => (s - t) * profileGap (s - 1)) := by fun_prop
  have hc₂ : Continuous (fun t => (t - (s - 1)) * profileGap s) := by fun_prop
  have hchordIntegral : (∫ t in (s - 1)..s, chord t) =
      (profileGap (s - 1) + profileGap s) / 2 := by
    unfold chord
    rw [intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hlin₁, hlin₂]
    ring
  have h := intervalIntegral.integral_mono_on hle hpi hci hchord
  rw [← profile_gap_renewal (by linarith only [hs]), hchordIntegral] at h
  linarith only [h]

end

end LegendreFloor.Sieve

end ProfileDickmanPart

section ProfileSmoothPart

open Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve
noncomputable section


private theorem leaf_increment {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t)
    {F f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hn : ∀ {x : ℝ}, 0 < x → 0 ≤ f x)
    (hu : ∀ {x : ℝ}, 1 ≤ x → f x ≤ jr1965DelayConstant)
    (hrec : t * F t = s * F s + ∫ x in s..t, f (x - 1)) :
    0 ≤ t * F t / jr1965DelayConstant - s * F s / jr1965DelayConstant ∧
    t * F t / jr1965DelayConstant - s * F s / jr1965DelayConstant ≤ t - s := by
  have hi : IntervalIntegrable (fun x => f (x - 1)) volume s t := by
    apply (hf.comp (continuous_id.sub continuous_const).continuousOn ?_).intervalIntegrable
    intro x hx
    rw [uIcc_of_le hst] at hx
    exact show 0 < x - 1 by linarith [hx.1]
  rw [← sub_div, hrec, add_sub_cancel_left]
  constructor
  · apply div_nonneg _ profileConstant_pos.le
    exact intervalIntegral.integral_nonneg hst (fun x hx => hn (by linarith [hx.1]))
  · rw [div_le_iff₀ profileConstant_pos]
    have h := intervalIntegral.integral_mono_on hst hi
      (intervalIntegrable_const (c := jr1965DelayConstant))
      (fun x hx => hu (x := x-1) (by linarith [hx.1]))
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h

private theorem cutoff_change {D a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : 2*z ≤ D)
    {w : ℝ → ℝ} (hw : ∀ {s t : ℝ}, 2 ≤ s → s ≤ t → 0 ≤ w t - w s ∧ w t - w s ≤ t - s) :
    0 ≤ 2 / D * w (D/a) - 2 / D * w (D/z) ∧
    2 / D * w (D/a) - 2 / D * w (D/z) ≤ 2 / a - 2 / z := by
  have hD : 0 < D := by linarith
  have hz₀ : 0 < z := ha.trans_le haz
  have h := hw ((le_div_iff₀ hz₀).mpr hz) (div_le_div_of_nonneg_left hD.le ha haz)
  rw [← mul_sub]
  refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
  calc
    _ ≤ 2 / D * (D/a - D/z) := mul_le_mul_of_nonneg_left h.2 (by positivity)
    _ = _ := by field_simp

private theorem level_change {D E z : ℝ} (hz : 0 < z) (hD : 2*z ≤ D) (hDE : D ≤ E)
    {w : ℝ → ℝ} (hw : ∀ {s t : ℝ}, 2 ≤ s → s ≤ t → 0 ≤ w t - w s ∧ w t - w s ≤ t - s)
    (hn : 0 ≤ 2 / D * w (D/z)) (hu : 2 / D * w (D/z) ≤ 2 / z) :
    |2 / E * w (E/z) - 2 / D * w (D/z)| ≤ 2 * (E-D) / (E*z) := by
  have hD₀ : 0 < D := by linarith
  have hE₀ : 0 < E := hD₀.trans_le hDE
  have h := hw ((le_div_iff₀ hz).mpr hD) (div_le_div_of_nonneg_right hDE hz.le)
  have heq :
      E * (2 / E * w (E/z) - 2 / D * w (D/z)) =
      2 * (w (E/z) - w (D/z)) - (E-D) * (2 / D * w (D/z)) := by
    field_simp
    ring
  have heq₂ : E * (2 * (E-D) / (E*z)) = 2 * (E/z - D/z) := by field_simp
  have h₀ := mul_nonneg (sub_nonneg.mpr hDE) hn
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hDE)
  have heq₃ : (E-D) * (2 / z) = 2 * (E/z-D/z) := by ring
  rw [heq₃] at h₁
  apply (mul_le_mul_iff_right₀ hE₀).mp
  rw [← abs_of_pos hE₀, ← abs_mul, abs_of_pos hE₀, heq, heq₂]
  exact abs_le.mpr ⟨by linarith only [h.1, h₁], by linarith only [h.2, h₀]⟩

theorem leafUpperProfile_increment {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    0 ≤ leafUpperProfile t - leafUpperProfile s ∧
    leafUpperProfile t - leafUpperProfile s ≤ t - s :=
  leaf_increment hs hst (F := jr1965F) continuousOn_jr1965f
    (fun h => jr1965f_nonneg h) (fun h => jr1965f_le_delayConstant h)
    (jr1965F_integral_recurrence hs hst)

theorem upperMain_nonneg {D z : ℝ} (hD : 0 < D) (hz : 0 < z) : 0 ≤ upperMain D z := by
  rw [upperMain_eq hD hz]
  exact mul_nonneg (by positivity)
    (div_nonneg (jr1965F_pos (div_pos hD hz)).le profileConstant_pos.le)

theorem upperMain_le {D z : ℝ} (hz : 0 < z) (hD : z ≤ D) :
    upperMain D z ≤ 2 / z := by
  rw [upperMain_eq (hz.trans_le hD) hz]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one profileConstant_pos).mpr (jr1965F_le_delayConstant ((one_le_div hz).mpr hD)))

theorem upperMain_cutoff {D a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : 2*z ≤ D) :
    0 ≤ upperMain D a - upperMain D z ∧ upperMain D a - upperMain D z ≤ 2 / a - 2 / z :=
  cutoff_change ha haz hz (w := leafUpperProfile) (fun h h' => leafUpperProfile_increment h h')

theorem upperMain_level {D E z : ℝ} (hz : 0 < z) (hD : 2*z ≤ D) (hDE : D ≤ E) :
    |upperMain E z - upperMain D z| ≤ 2 * (E-D) / (E*z) :=
  level_change hz hD hDE (w := leafUpperProfile) (fun h h' => leafUpperProfile_increment h h')
    (upperMain_nonneg (by linarith) hz) (upperMain_le hz (by linarith))

theorem leafLowerProfile_increment {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    0 ≤ leafLowerProfile t - leafLowerProfile s ∧
    leafLowerProfile t - leafLowerProfile s ≤ t - s :=
  leaf_increment hs hst (F := jr1965f) continuousOn_jr1965F
    (fun h => (jr1965F_pos h).le) (fun h => jr1965F_le_delayConstant h)
    (jr1965f_integral_recurrence hs hst)

theorem lowerMain_nonneg {D z : ℝ} (hD : 0 < D) (hz : 0 < z) : 0 ≤ lowerMain D z := by
  rw [lowerMain_eq hD hz]
  exact mul_nonneg (by positivity)
    (div_nonneg (jr1965f_nonneg (div_pos hD hz)) profileConstant_pos.le)

theorem lowerMain_le {D z : ℝ} (hz : 0 < z) (hD : z ≤ D) :
    lowerMain D z ≤ 2 / z := by
  rw [lowerMain_eq (hz.trans_le hD) hz]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one profileConstant_pos).mpr (jr1965f_le_delayConstant ((one_le_div hz).mpr hD)))

theorem lowerMain_cutoff {D a z : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : 2*z ≤ D) :
    0 ≤ lowerMain D a - lowerMain D z ∧ lowerMain D a - lowerMain D z ≤ 2 / a - 2 / z :=
  cutoff_change ha haz hz (w := leafLowerProfile) (fun h h' => leafLowerProfile_increment h h')

theorem lowerMain_level {D E z : ℝ} (hz : 0 < z) (hD : 2*z ≤ D) (hDE : D ≤ E) :
    |lowerMain E z - lowerMain D z| ≤ 2 * (E-D) / (E*z) :=
  level_change hz hD hDE (w := leafLowerProfile) (fun h h' => leafLowerProfile_increment h h')
    (lowerMain_nonneg (by linarith) hz) (lowerMain_le hz (by linarith))

theorem upperMain_level_anti {D E z : ℝ} (hz : 0 < z) (hD : 0 < D) (hDE : D ≤ E) :
    upperMain E z ≤ upperMain D z := by
  rw [upperMain_eq (hD.trans_le hDE) hz, upperMain_eq hD hz]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (antitoneOn_jr1965F (div_pos hD hz) (div_pos (hD.trans_le hDE) hz)
        (div_le_div_of_nonneg_right hDE hz.le)) profileConstant_pos.le) (by positivity)

theorem lowerMain_level_mono {D E z : ℝ} (hz : 0 < z) (hD : 0 < D) (hDE : D ≤ E) :
    lowerMain D z ≤ lowerMain E z := by
  rw [lowerMain_eq (hD.trans_le hDE) hz, lowerMain_eq hD hz]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (monotoneOn_jr1965f (div_pos hD hz) (div_pos (hD.trans_le hDE) hz)
        (div_le_div_of_nonneg_right hDE hz.le)) profileConstant_pos.le) (by positivity)

theorem upperMain_initial {D z : ℝ} (hz : 0 < z) (hD : 0 < D) (h : D ≤ 3*z) :
    upperMain D z = 2 / D := by
  rw [upperMain, leafUpperProfile_initial (div_pos hD hz) ((div_le_iff₀ hz).mpr h), mul_one]

theorem lowerMain_initial {D z : ℝ} (hz : 0 < z) (h : D ≤ 2*z) :
    lowerMain D z = 0 := by
  simp [lowerMain, leafLowerProfile, jr1965f_initial ((div_le_iff₀ hz).mpr h)]

end
end LegendreFloor.Sieve

end ProfileSmoothPart

section ProfileTailPart

open Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve
noncomputable section

/-- Iterating the convex renewal bound gives a double factorial at integer thresholds. -/
theorem profile_gap_double_factorial (k : ℕ) {s : ℝ} (hs : (k : ℝ) + 2 ≤ s) :
    profileGap s ≤ 1 / (Nat.doubleFactorial (2*k+1) : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  induction k generalizing s with
  | zero =>
      norm_num at hs ⊢
      exact (antitoneOn_profileGap (show (2:ℝ) ∈ Ioi 0 by norm_num)
        (show s ∈ Ioi 0 from by change 0 < s; linarith) hs).trans_eq
        (profile_gap_initial (by norm_num) le_rfl)
  | succ k ih =>
      push_cast at hs
      have hk := Nat.cast_nonneg (α := ℝ) k
      have hs₃ : 3 ≤ s := by linarith
      have hf : (2*(k:ℝ)+3) * profileGap s ≤ profileGap (s-1) := by
        refine le_trans ?_ (profile_gap_step hs₃)
        exact mul_le_mul_of_nonneg_right (by linarith) (profile_gap_pos (by linarith)).le
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega, Nat.doubleFactorial_add_two, Nat.cast_mul]
      have heq : ((2*k+1+2 : ℕ) : ℝ) = 2*(k:ℝ)+3 := by push_cast; ring
      rw [heq, ← mul_assoc, mul_comm (profileGap s)]
      exact le_trans (mul_le_mul_of_nonneg_right hf (by positivity))
        (ih (s := s-1) (by linarith))

theorem main_gap_eq (D z : ℝ) :
    upperMain D z - lowerMain D z = 2 / D * profileGap (D/z) := by
  rw [upperMain, lowerMain, profileGap, mul_sub]

theorem lowerMain_le_upperMain {D z : ℝ} (hD : 0 < D) (hz : 0 < z) :
    lowerMain D z ≤ upperMain D z := by
  rw [← sub_nonneg, main_gap_eq]
  exact mul_nonneg (by positivity) (profile_gap_pos (div_pos hD hz)).le

theorem main_gap_le {D z : ℝ} (hz : 0 < z) (k : ℕ) (hD : ((k:ℝ)+2)*z ≤ D) :
    upperMain D z - lowerMain D z ≤
      2 / (D * (Nat.doubleFactorial (2*k+1) : ℝ)) := by
  have hD₀ : 0 < D := lt_of_lt_of_le (by positivity) hD
  rw [main_gap_eq]
  refine (mul_le_mul_of_nonneg_left (profile_gap_double_factorial k ((le_div_iff₀ hz).mpr hD))
    (show 0 ≤ (2:ℝ)/D by positivity)).trans_eq ?_
  ring

/-- A local sieve with level A can replace a deeper terminal main term of
either sign at cost bounded by the same gap. -/
theorem terminal_main_le {A D z : ℝ} (hz : 0 < z) (hAD : A ≤ D) (k : ℕ)
    (hA : ((k:ℝ)+2)*z ≤ A) :
    upperMain A z - upperMain D z ≤ 2 / (A * (Nat.doubleFactorial (2*k+1) : ℝ)) ∧
    lowerMain D z - lowerMain A z ≤ 2 / (A * (Nat.doubleFactorial (2*k+1) : ℝ)) := by
  have hA₀ : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hgap := main_gap_le hz k hA
  have hcross := lowerMain_le_upperMain (hA₀.trans_le hAD) hz
  have hu := upperMain_level_anti hz hA₀ hAD
  have hl := lowerMain_level_mono hz hA₀ hAD
  exact ⟨by linarith only [hgap, hcross, hl], by linarith only [hgap, hcross, hu]⟩

/-- The total price when terminal weights have total mass at most W Z / z. -/
theorem weighted_main_gap_le {A z W Z : ℝ} (hz : 0 < z) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (k : ℕ) (hA : ((k:ℝ)+2)*z ≤ A) :
    (W * Z / z) * (upperMain A z - lowerMain A z) ≤
      2 * W * Z / (z * A * (Nat.doubleFactorial (2*k+1) : ℝ)) := by
  refine (mul_le_mul_of_nonneg_left (main_gap_le hz k hA) (div_nonneg (mul_nonneg hW hZ) hz.le)).trans_eq ?_
  ring

theorem weighted_main_gap_12 :
    ((13/20) * (1/8) / (3/4000)) *
      (upperMain (9/1000) (3/4000) - lowerMain (9/1000) (3/4000)) ≤
        18/10000000 := by
  refine (weighted_main_gap_le (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num)).trans ?_
  norm_num [Nat.doubleFactorial]

end
end LegendreFloor.Sieve

end ProfileTailPart

section ProfileSignedPart

open Set MeasureTheory
namespace LegendreFloor.Sieve
noncomputable section

/-- The main term with the sign convention of the one-sided sieve bounds. -/
def signedMain (σ D z : ℝ) : ℝ :=
  if σ = 1 then upperMain D z else -lowerMain D z

theorem signedMain_upper (D z : ℝ) : signedMain 1 D z = upperMain D z := ite_eq_left rfl

theorem signedMain_lower (D z : ℝ) : signedMain (-1) D z = -lowerMain D z :=
  ite_eq_right (by norm_num)

theorem signedMain_buchstab {σ D a z : ℝ} (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (haz : a ≤ z) (hz : 2*z ≤ D) :
    signedMain σ D z = signedMain σ D a + ∫ t in a..z, signedMain (-σ) (D-t) t / t := by
  rcases hs with rfl | rfl
  · simp only [signedMain_upper, signedMain_lower, neg_div, intervalIntegral.integral_neg]
    rw [upperMain_buchstab ha haz hz, sub_eq_add_neg]
  · simp only [signedMain_lower, neg_neg, signedMain_upper]
    rw [lowerMain_buchstab ha haz hz]
    ring

theorem signedMain_integrand_continuousOn {σ D a z : ℝ}
    (ha : 0 < a) (hz : z < D) :
    ContinuousOn (fun t => signedMain σ (D-t) t / t) (Icc a z) := by
  by_cases hs : σ = 1
  · simpa only [hs, signedMain_upper] using upperMain_integrand_continuousOn ha hz
  · simp only [signedMain, ite_eq_right hs, neg_div]
    exact (lowerMain_integrand_continuousOn ha hz).neg

/-- A signed main term increases by at most the upper/lower gap when the
available level falls from D to A. -/
theorem signedMain_le_gap {σ A D z : ℝ} (hz : 0 < z) (hA : 0 < A) (hAD : A ≤ D) :
    signedMain σ A z ≤ signedMain σ D z + 2 / A * profileGap (A/z) := by
  rw [← main_gap_eq]
  have hcross := lowerMain_le_upperMain (hA.trans_le hAD) hz
  have hu := upperMain_level_anti hz hA hAD
  have hl := lowerMain_level_mono hz hA hAD
  unfold signedMain
  split <;> linarith only [hu, hl, hcross]

/-- Explicit decay at a small cutoff. In particular the error in starting
at a fixed positive local level vanishes with the cutoff. -/
theorem signedMain_small_cutoff {σ A D z : ℝ} (hz : 0 < z) (hA : 3*z ≤ A) (hAD : A ≤ D) :
    signedMain σ A z ≤ signedMain σ D z + 2 * z / A ^ 2 := by
  have hA₀ : 0 < A := by linarith
  have hs : 3 ≤ A/z := (le_div_iff₀ hz).mpr hA
  have hgap : profileGap (A/z) ≤ z/A := by
    have hprev : profileGap (A/z-1) ≤ 1 :=
      (antitoneOn_profileGap (show (2:ℝ) ∈ Ioi 0 by norm_num)
        (show A/z-1 ∈ Ioi 0 from by change 0 < A/z-1; linarith) (by linarith)).trans_eq
        (profile_gap_initial (by norm_num) le_rfl)
    have hmul : A/z * profileGap (A/z) ≤ 1 := by
      refine le_trans ?_ ((profile_gap_step hs).trans hprev)
      exact mul_le_mul_of_nonneg_right (by linarith)
        (profile_gap_pos (div_pos hA₀ hz)).le
    rw [div_mul_eq_mul_div, div_le_iff₀ hz] at hmul
    rw [le_div_iff₀ hA₀]
    linarith only [hmul]
  refine (signedMain_le_gap hz hA₀ hAD).trans (add_le_add le_rfl ?_)
  calc
    2 / A * profileGap (A/z) ≤ 2 / A * (z/A) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = 2 * z / A ^ 2 := by ring

end
end LegendreFloor.Sieve

end ProfileSignedPart

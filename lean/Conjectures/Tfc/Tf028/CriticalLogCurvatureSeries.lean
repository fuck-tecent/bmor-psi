import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.RingTheory.Polynomial.Pochhammer

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The actual positive probability density in the angular log calculation

F045 / TF028, original Section 5. This pays the literal density p_h for
every h>0, including its possible singularity at the zero endpoint. The
nonnegative-derivative improper FTC derives integrability and
mass, rather than assuming either. It does not identify angular curvature.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.CriticalLog

def curvaturePrimitive (h s : ℝ) : ℝ :=
  (1 - Real.exp (-2 * s)) ^ h

def curvatureDensity (h : ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator
    (fun s => 2 * h * Real.exp (-2 * s) *
      (1 - Real.exp (-2 * s)) ^ (h - 1))

private theorem curvatureBase_pos {s : ℝ} (hs : 0 < s) :
    0 < 1 - Real.exp (-2 * s) := by
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  linarith

private theorem curvatureDensity_eq_of_pos {h s : ℝ} (hs : 0 < s) :
    curvatureDensity h s = 2 * h * Real.exp (-2 * s) *
      (1 - Real.exp (-2 * s)) ^ (h - 1) := by
  unfold curvatureDensity
  exact Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs) _

theorem curvaturePrimitive_hasDerivAt {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s) :
    HasDerivAt (curvaturePrimitive h) (curvatureDensity h s) s := by
  have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-2)
  have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * t))
      (Real.exp (-2 * s) * (-2)) s := hlin.exp
  have hp := (he.const_sub 1).rpow_const (p := h)
    (Or.inl (curvatureBase_pos hs).ne')
  change HasDerivAt (curvaturePrimitive h)
    (-(Real.exp (-2 * s) * (-2)) * h *
      (1 - Real.exp (-2 * s)) ^ (h - 1)) s at hp
  refine hp.congr_deriv ?_
  rw [curvatureDensity_eq_of_pos hs]
  ring

theorem curvatureDensity_continuousOn (h : ℝ) :
    ContinuousOn (curvatureDensity h) (Ioi (0 : ℝ)) := by
  have hb : ContinuousOn (fun s : ℝ => 1 - Real.exp (-2 * s)) (Ioi (0 : ℝ)) := by
    fun_prop
  have hp := hb.rpow_const (p := h - 1)
    (fun s hs => Or.inl (curvatureBase_pos hs).ne')
  have hc : Continuous (fun s : ℝ => 2 * h * Real.exp (-2 * s)) := by
    fun_prop
  have hr : ContinuousOn (fun s : ℝ => 2 * h * Real.exp (-2 * s) *
      (1 - Real.exp (-2 * s)) ^ (h - 1)) (Ioi (0 : ℝ)) := hc.continuousOn.mul hp
  exact hr.congr (fun s hs => curvatureDensity_eq_of_pos hs)

private theorem curvaturePrimitive_continuous {h : ℝ} (hh : 0 < h) :
    Continuous (curvaturePrimitive h) := by
  have hb : Continuous (fun s : ℝ => 1 - Real.exp (-2 * s)) := by
    fun_prop
  exact hb.rpow_const (fun _ => Or.inr hh.le)

private theorem curvaturePrimitive_tendsto {h : ℝ} (hh : 0 < h) :
    Tendsto (curvaturePrimitive h) atTop (𝓝 1) := by
  have hlin : Tendsto (fun s : ℝ => 2 * s) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have he : Tendsto (fun s : ℝ => Real.exp (-2 * s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hb : Tendsto (fun s : ℝ => 1 - Real.exp (-2 * s)) atTop (𝓝 1) := by
    simpa only [sub_zero] using he.const_sub 1
  change Tendsto (fun s : ℝ => (1 - Real.exp (-2 * s)) ^ h) atTop (𝓝 (1 : ℝ))
  simpa only [Real.one_rpow] using hb.rpow_const (Or.inr hh.le)

theorem curvatureDensity_probability {h : ℝ} (hh : 0 < h) :
    Integrable (curvatureDensity h) volume ∧
    (∀ s : ℝ, 0 ≤ curvatureDensity h s) ∧
    (∀ s : ℝ, 0 < s → 0 < curvatureDensity h s) ∧
    (∫ s : ℝ, curvatureDensity h s) = 1 := by
  let raw : ℝ → ℝ := fun s => 2 * h * Real.exp (-2 * s) *
    (1 - Real.exp (-2 * s)) ^ (h - 1)
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < raw s := by
    intro s hs
    change 0 < 2 * h * Real.exp (-2 * s) *
      (1 - Real.exp (-2 * s)) ^ (h - 1)
    exact mul_pos (mul_pos (mul_pos (by norm_num) hh) (Real.exp_pos _))
      (Real.rpow_pos_of_pos (curvatureBase_pos hs) _)
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (curvaturePrimitive h) (raw s) s := by
    intro s hs
    simpa only [curvatureDensity_eq_of_pos hs, raw] using
      curvaturePrimitive_hasDerivAt hh hs
  have hcont : ContinuousWithinAt (curvaturePrimitive h) (Ici (0 : ℝ)) 0 :=
    (curvaturePrimitive_continuous hh).continuousAt.continuousWithinAt
  have ht : Tendsto (curvaturePrimitive h) atTop (𝓝 1) :=
    curvaturePrimitive_tendsto hh
  have hi : IntegrableOn raw (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun s hs => (hpos s hs).le) ht
  have hm : (∫ s : ℝ in Ioi (0 : ℝ), raw s) = 1 := by
    simpa only [curvaturePrimitive, mul_zero, Real.exp_zero, sub_self,
      Real.zero_rpow hh.ne', sub_zero] using
      integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun s hs => (hpos s hs).le) ht
  refine ⟨hi.integrable_indicator measurableSet_Ioi, ?_, ?_, ?_⟩
  · intro s
    by_cases hs : 0 < s
    · have hspos : 0 < curvatureDensity h s := by
        simpa only [curvatureDensity_eq_of_pos hs, raw] using hpos s hs
      exact hspos.le
    · have hz : curvatureDensity h s = 0 :=
        Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs) _
      rw [hz]
  · intro s hs
    simpa only [curvatureDensity_eq_of_pos hs, raw] using hpos s hs
  · change (∫ s : ℝ, (Ioi (0 : ℝ)).indicator raw s) = 1
    rw [integral_indicator measurableSet_Ioi]
    exact hm

end TfcTf000.CriticalLog
end
end


section

/-!
# Actual weighted moments of the source angular-curvature density

F045 / TF028, original Section 5, equation (5.3). The true p_h rows
are dominated by its already proved probability density. A genuine
weighted primitive and signed improper FTC pay their recurrence and
factorial/Pochhammer evaluation for every h>0, including h<1. No
probability-law, moment-law or angular-curvature identity is an input.
-/

noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped Topology

namespace TfcTf000.CriticalLog

def curvatureLaplace (h : ℝ) (m : ℕ) : ℝ :=
  ∫ s : ℝ, Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s

theorem curvatureLaplace_row_integrable {h : ℝ} (hh : 0 < h) (m : ℕ) :
    Integrable (fun s : ℝ =>
      Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s) volume := by
  obtain ⟨hp, hnn, _hpos, _hmass⟩ := curvatureDensity_probability hh
  have hc : Continuous (fun s : ℝ => Real.exp (-2 * (m : ℝ) * s)) := by
    fun_prop
  refine hp.mono' (hc.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun s => by
    change ‖Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s‖ ≤ curvatureDensity h s
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (hnn s))]
    by_cases hs : 0 < s
    · have he : Real.exp (-2 * (m : ℝ) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      exact (mul_le_mul_of_nonneg_right he (hnn s)).trans_eq (one_mul _)
    · have hz : curvatureDensity h s = 0 :=
        Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs) _
      rw [hz, mul_zero]

theorem curvatureLaplace_zero {h : ℝ} (hh : 0 < h) :
    curvatureLaplace h 0 = 1 := by
  simpa only [curvatureLaplace, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul]
    using (curvatureDensity_probability hh).2.2.2

private def curvatureLaplacePrimitive (h : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-2 * ((m : ℝ) + 1) * s) * curvaturePrimitive h s

private theorem curvatureLaplacePrimitive_continuous {h : ℝ}
    (hh : 0 < h) (m : ℕ) : Continuous (curvatureLaplacePrimitive h m) := by
  have hb : Continuous (fun s : ℝ => 1 - Real.exp (-2 * s)) := by
    fun_prop
  have hp : Continuous (curvaturePrimitive h) :=
    hb.rpow_const (fun _ => Or.inr hh.le)
  have he : Continuous (fun s : ℝ => Real.exp (-2 * ((m : ℝ) + 1) * s)) := by
    fun_prop
  exact he.mul hp

private theorem curvatureLaplacePrimitive_tendsto {h : ℝ}
    (hh : 0 < h) (m : ℕ) :
    Tendsto (curvatureLaplacePrimitive h m) atTop (𝓝 0) := by
  have hlin : Tendsto (fun s : ℝ => 2 * ((m : ℝ) + 1) * s) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have he : Tendsto (fun s : ℝ => Real.exp (-2 * ((m : ℝ) + 1) * s))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hlin2 : Tendsto (fun s : ℝ => 2 * s) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have he2 : Tendsto (fun s : ℝ => Real.exp (-2 * s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin2
  have hb : Tendsto (fun s : ℝ => 1 - Real.exp (-2 * s)) atTop (𝓝 1) := by
    simpa only [sub_zero] using he2.const_sub 1
  have hp : Tendsto (curvaturePrimitive h) atTop (𝓝 1) := by
    change Tendsto (fun s : ℝ => (1 - Real.exp (-2 * s)) ^ h) atTop (𝓝 (1 : ℝ))
    simpa only [Real.one_rpow] using hb.rpow_const (Or.inr hh.le)
  change Tendsto (fun s : ℝ =>
    Real.exp (-2 * ((m : ℝ) + 1) * s) * curvaturePrimitive h s) atTop (𝓝 (0 : ℝ))
  simpa only [zero_mul] using he.mul hp

private theorem curvatureLaplacePrimitive_hasDerivAt {h s : ℝ}
    (hh : 0 < h) (hs : 0 < s) (m : ℕ) :
    HasDerivAt (curvatureLaplacePrimitive h m)
      ((-((m : ℝ) + 1) *
          (Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s) +
        (h + (m : ℝ) + 1) *
          (Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)) / h) s := by
  have hlin : HasDerivAt (fun t : ℝ => -2 * ((m : ℝ) + 1) * t)
      (-2 * ((m : ℝ) + 1)) s := by
    simpa only [id_eq, mul_one] using
      (hasDerivAt_id s).const_mul (-2 * ((m : ℝ) + 1))
  have he := hlin.exp
  have hp := curvaturePrimitive_hasDerivAt hh hs
  have hd := he.mul hp
  change HasDerivAt (curvatureLaplacePrimitive h m)
    ((Real.exp (-2 * ((m : ℝ) + 1) * s) * (-2 * ((m : ℝ) + 1))) *
      curvaturePrimitive h s +
      Real.exp (-2 * ((m : ℝ) + 1) * s) * curvatureDensity h s) s at hd
  have hbase : 0 < 1 - Real.exp (-2 * s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hprim : curvaturePrimitive h s =
      (1 - Real.exp (-2 * s)) ^ (h - 1) * (1 - Real.exp (-2 * s)) := by
    change (1 - Real.exp (-2 * s)) ^ h = _
    calc
      (1 - Real.exp (-2 * s)) ^ h =
          (1 - Real.exp (-2 * s)) ^ ((h - 1) + 1) := by congr 1 <;> ring
      _ = _ := Real.rpow_add_one hbase.ne' (h - 1)
  have hden : curvatureDensity h s = 2 * h * Real.exp (-2 * s) *
      (1 - Real.exp (-2 * s)) ^ (h - 1) :=
    Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs) _
  have hsplit : Real.exp (-2 * ((m : ℝ) + 1) * s) =
      Real.exp (-2 * (m : ℝ) * s) * Real.exp (-2 * s) := by
    rw [show -2 * ((m : ℝ) + 1) * s = -2 * (m : ℝ) * s + -2 * s by ring,
      Real.exp_add]
  refine hd.congr_deriv ?_
  rw [hprim, hden]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [hsplit]
  field_simp [hh.ne'] <;> ring

theorem curvatureLaplace_recurrence {h : ℝ} (hh : 0 < h) (m : ℕ) :
    (h + (m : ℝ) + 1) * curvatureLaplace h (m + 1) =
      ((m : ℝ) + 1) * curvatureLaplace h m := by
  let D : ℝ → ℝ := fun s =>
    (-((m : ℝ) + 1) * (Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s) +
      (h + (m : ℝ) + 1) *
        (Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)) / h
  have hI0 := curvatureLaplace_row_integrable hh m
  have hI1 := curvatureLaplace_row_integrable hh (m + 1)
  have hI : Integrable D volume := by
    simpa only [D, Pi.add_apply] using
      ((hI0.const_mul (-((m : ℝ) + 1))).add
        (hI1.const_mul (h + (m : ℝ) + 1))).div_const h
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (curvatureLaplacePrimitive h m) (D s) s :=
    fun s hs => curvatureLaplacePrimitive_hasDerivAt hh hs m
  have hFzero : curvatureLaplacePrimitive h m 0 = 0 := by
    simp only [curvatureLaplacePrimitive, curvaturePrimitive, mul_zero,
      Real.exp_zero, sub_self, Real.zero_rpow hh.ne', mul_zero]
  have hFTC : (∫ s : ℝ in Ioi (0 : ℝ), D s) = 0 := by
    simpa only [hFzero, sub_zero] using
      integral_Ioi_of_hasDerivAt_of_tendsto
        (curvatureLaplacePrimitive_continuous hh m).continuousAt.continuousWithinAt
        hderiv hI.integrableOn (curvatureLaplacePrimitive_tendsto hh m)
  have hfull : (∫ s : ℝ in Ioi (0 : ℝ), D s) = ∫ s : ℝ, D s := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hz : curvatureDensity h s = 0 := Set.indicator_of_notMem hs _
    change (-((m : ℝ) + 1) * (Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s) +
      (h + (m : ℝ) + 1) *
        (Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)) / h = 0
    rw [hz, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, zero_div]
  rw [hfull] at hFTC
  change (∫ s : ℝ,
    (-((m : ℝ) + 1) * (Real.exp (-2 * (m : ℝ) * s) * curvatureDensity h s) +
      (h + (m : ℝ) + 1) *
        (Real.exp (-2 * ((m + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)) / h) = 0 at hFTC
  rw [integral_div,
    integral_add (hI0.const_mul (-((m : ℝ) + 1))) (hI1.const_mul (h + (m : ℝ) + 1)),
    integral_const_mul, integral_const_mul] at hFTC
  change (-((m : ℝ) + 1) * curvatureLaplace h m +
    (h + (m : ℝ) + 1) * curvatureLaplace h (m + 1)) / h = 0 at hFTC
  have hnum : -((m : ℝ) + 1) * curvatureLaplace h m +
      (h + (m : ℝ) + 1) * curvatureLaplace h (m + 1) = 0 :=
    (div_eq_zero_iff.mp hFTC).resolve_right hh.ne'
  linarith only [hnum]

theorem curvatureLaplace_pochhammer {h : ℝ} (hh : 0 < h) (m : ℕ) :
    curvatureLaplace h m =
      (m.factorial : ℝ) / (ascPochhammer ℝ m).eval (h + 1) := by
  induction m with
  | zero => simpa only [Nat.factorial_zero, Nat.cast_one,
      ascPochhammer_zero, Polynomial.eval_one, div_one] using curvatureLaplace_zero hh
  | succ m ih =>
    have hD : 0 < (ascPochhammer ℝ m).eval (h + 1) :=
      ascPochhammer_pos m (h + 1) (by linarith)
    have hf : 0 < h + (m : ℝ) + 1 := by positivity
    have hfactor : 0 < h + 1 + (m : ℝ) := by positivity
    have hrec := curvatureLaplace_recurrence hh m
    rw [ih] at hrec
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ascPochhammer_succ_eval]
    apply (mul_left_cancel₀ hf.ne')
    calc
      (h + (m : ℝ) + 1) * curvatureLaplace h (m + 1) =
          ((m : ℝ) + 1) * ((m.factorial : ℝ) /
            (ascPochhammer ℝ m).eval (h + 1)) := hrec
      _ = (h + (m : ℝ) + 1) *
          (((m : ℝ) + 1) * (m.factorial : ℝ) /
            ((ascPochhammer ℝ m).eval (h + 1) * (h + 1 + (m : ℝ)))) := by
        field_simp [hD.ne', hf.ne', hfactor.ne'] <;> ring

end TfcTf000.CriticalLog
end
end


section

/-!
# The actual positive off-diagonal autocorrelation and probability mass

F045 / TF028, original Section 5. The concrete p_h tail bound pays
off-diagonal row integrability and strict positivity. Native product
Haar shear and Fubini pay whole-line integrability and mass one;
translation and reflection pay evenness and half mass. No angular
curvature identity is assumed or concluded. The totalized diagonal may
differ from the source's infinite diagonal value at its null singleton.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.CriticalLog

def curvatureCorrelation (h t : ℝ) : ℝ :=
  ∫ s : ℝ, curvatureDensity h (s + t) * curvatureDensity h s

private theorem curvatureDensity_bounded_after {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, t ≤ s → curvatureDensity h s ≤ C := by
  let b : ℝ := 1 - Real.exp (-2 * t)
  have hb : 0 < b := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    linarith
  let C : ℝ := 2 * h * (1 + b ^ (h - 1))
  have hpowpos : 0 < b ^ (h - 1) := Real.rpow_pos_of_pos hb _
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) hh) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro s hts
  have hs : 0 < s := ht.trans_le hts
  have he : Real.exp (-2 * s) ≤ Real.exp (-2 * t) :=
    Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp (-2 * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hbase : b ≤ 1 - Real.exp (-2 * s) := by
    dsimp only [b]
    linarith only [he]
  have hbasepos : 0 < 1 - Real.exp (-2 * s) := hb.trans_le hbase
  have hbase1 : 1 - Real.exp (-2 * s) ≤ 1 := by
    linarith only [Real.exp_pos (-2 * s)]
  have hpower : (1 - Real.exp (-2 * s)) ^ (h - 1) ≤ 1 + b ^ (h - 1) := by
    by_cases hsign : 0 ≤ h - 1
    · have hle := Real.rpow_le_one hbasepos.le hbase1 hsign
      linarith only [hle, hpowpos]
    · have hle := Real.rpow_le_rpow_of_nonpos hb hbase (le_of_not_ge hsign)
      linarith only [hle]
  calc
    curvatureDensity h s = 2 * h * Real.exp (-2 * s) *
        (1 - Real.exp (-2 * s)) ^ (h - 1) := by
      unfold curvatureDensity
      exact Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs) _
    _ ≤ 2 * h * 1 * (1 - Real.exp (-2 * s)) ^ (h - 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he1 (mul_pos (by norm_num) hh).le)
        (Real.rpow_pos_of_pos hbasepos _).le
    _ = 2 * h * (1 - Real.exp (-2 * s)) ^ (h - 1) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_left hpower (mul_pos (by norm_num) hh).le

theorem curvatureCorrelation_positive_row {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    Integrable (fun s : ℝ => curvatureDensity h (s + t) * curvatureDensity h s) volume ∧
    0 < curvatureCorrelation h t := by
  obtain ⟨hp, hnn, hpos, _hm⟩ := curvatureDensity_probability hh
  obtain ⟨C, _hC, hbound⟩ := curvatureDensity_bounded_after hh ht
  let F : ℝ → ℝ := fun s => curvatureDensity h (s + t) * curvatureDensity h s
  have hmeas : AEStronglyMeasurable F volume :=
    (hp.comp_add_right t).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hFI : Integrable F volume := by
    refine (hp.const_mul C).mono' hmeas ?_
    exact Eventually.of_forall fun s => by
      change ‖curvatureDensity h (s + t) * curvatureDensity h s‖ ≤ C * curvatureDensity h s
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn _) (hnn _))]
      by_cases hs : 0 < s
      · exact mul_le_mul_of_nonneg_right (hbound (s + t) (by linarith)) (hnn _)
      · have hz : curvatureDensity h s = 0 :=
          Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs) _
        rw [hz, mul_zero, mul_zero]
  have hFnn : ∀ s : ℝ, 0 ≤ F s := fun s => mul_nonneg (hnn _) (hnn _)
  have hFpos : ∀ s : ℝ, 0 < s → 0 < F s := fun s hs =>
    mul_pos (hpos (s + t) (by linarith)) (hpos s hs)
  have hmeasure : 0 < (volume : Measure ℝ) (Ioi (0 : ℝ)) :=
    isOpen_Ioi.measure_pos volume ⟨1, by norm_num⟩
  have hsupport : Ioi (0 : ℝ) ⊆ Function.support F := by
    intro s hs
    change F s ≠ 0
    exact (hFpos s hs).ne'
  have hIntegral : 0 < ∫ s : ℝ, F s :=
    (integral_pos_iff_support_of_nonneg hFnn hFI).mpr
      (hmeasure.trans_le (measure_mono hsupport))
  exact ⟨hFI, hIntegral⟩

theorem curvatureCorrelation_mass {h : ℝ} (hh : 0 < h) :
    Integrable (curvatureCorrelation h) volume ∧
    (∀ t : ℝ, curvatureCorrelation h (-t) = curvatureCorrelation h t) ∧
    (∀ t : ℝ, 0 ≤ curvatureCorrelation h t) ∧
    (∫ t : ℝ, curvatureCorrelation h t) = 1 ∧
    (∫ t : ℝ in Ioi (0 : ℝ), curvatureCorrelation h t) = 1 / 2 := by
  obtain ⟨hp, hnn, _hpos, hm⟩ := curvatureDensity_probability hh
  have hcomp := (measurePreserving_add_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (hp.mul_prod hp)
  have hQ : Integrable (fun z : ℝ × ℝ =>
      curvatureDensity h (z.2 + z.1) * curvatureDensity h z.2) (volume.prod volume) := by
    simpa only [Function.comp_def, add_comm] using hcomp
  have hI : Integrable (curvatureCorrelation h) volume := hQ.integral_prod_left
  have heven (t : ℝ) : curvatureCorrelation h (-t) = curvatureCorrelation h t := by
    calc
      curvatureCorrelation h (-t) =
          ∫ s : ℝ, curvatureDensity h (s - t) * curvatureDensity h s := by
        simp only [curvatureCorrelation, sub_eq_add_neg]
      _ = ∫ s : ℝ, curvatureDensity h ((s + t) - t) * curvatureDensity h (s + t) :=
        (integral_add_right_eq_self
          (fun s : ℝ => curvatureDensity h (s - t) * curvatureDensity h s) t).symm
      _ = curvatureCorrelation h t := by
        apply integral_congr_ae
        exact Eventually.of_forall fun s => by
          simp only [add_sub_cancel_right, mul_comm]
  have hnonnegative (t : ℝ) : 0 ≤ curvatureCorrelation h t :=
    MeasureTheory.integral_nonneg (fun s => mul_nonneg (hnn _) (hnn _))
  have hmass : (∫ t : ℝ, curvatureCorrelation h t) = 1 := by
    calc
      (∫ t : ℝ, curvatureCorrelation h t) =
          ∫ z : ℝ × ℝ, curvatureDensity h (z.2 + z.1) * curvatureDensity h z.2 :=
        (integral_prod _ hQ).symm
      _ = ∫ s : ℝ, ∫ t : ℝ, curvatureDensity h (s + t) * curvatureDensity h s :=
        integral_prod_symm _ hQ
      _ = ∫ s : ℝ, curvatureDensity h s := by
        apply integral_congr_ae
        exact Eventually.of_forall fun s => by
          change (∫ t : ℝ, curvatureDensity h (s + t) * curvatureDensity h s) =
            curvatureDensity h s
          rw [integral_mul_const, integral_add_left_eq_self (curvatureDensity h) s, hm, one_mul]
      _ = 1 := hm
  have hhalves : (∫ t : ℝ in Iic (0 : ℝ), curvatureCorrelation h t) =
      ∫ t : ℝ in Ioi (0 : ℝ), curvatureCorrelation h t := by
    calc
      _ = ∫ t : ℝ in Iic (0 : ℝ), curvatureCorrelation h (-t) := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t _ht
        exact (heven t).symm
      _ = ∫ t : ℝ in Ioi (-(0 : ℝ)), curvatureCorrelation h t :=
        integral_comp_neg_Iic 0 (curvatureCorrelation h)
      _ = ∫ t : ℝ in Ioi (0 : ℝ), curvatureCorrelation h t := by rw [neg_zero]
  have hleft : IntegrableOn (curvatureCorrelation h) (Iic (0 : ℝ)) := hI.integrableOn
  have hright : IntegrableOn (curvatureCorrelation h) (Ioi (0 : ℝ)) := hI.integrableOn
  have hsum := intervalIntegral.integral_Iic_add_Ioi hleft hright
  rw [hhalves, hmass] at hsum
  exact ⟨hI, heven, hnonnegative, hmass, by linarith only [hsum]⟩

end TfcTf000.CriticalLog
end
end


section

/-!
# The actual binomial series of the source positive angular curvature

F045 / TF028, original Section 5, (5.1)/(5.3). Native binomial radius
bounds give genuine absolute coefficient summability. The actual
integrable p_h dominates each true row, so the series-integral
interchange identifies its autocorrelation. Actual Laplace moments and
finite signed Pochhammer algebra give the precise source coefficient.
Angular differentiation and the diagonal remain distinct consumers.
-/

noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped Topology NNReal

namespace TfcTf000.CriticalLog

def curvatureCoefficient (h : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (-h) /
    (ascPochhammer ℝ n).eval (h + 1)

private theorem curvatureCoefficient_succ (h : ℝ) (n : ℕ) :
    curvatureCoefficient h (n + 1) =
      curvatureCoefficient h n * (((n : ℝ) - h) / (h + 1 + (n : ℝ))) := by
  unfold curvatureCoefficient
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem curvatureCoefficient_norm_le_one {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ‖curvatureCoefficient h n‖ ≤ 1 := by
  induction n with
  | zero => simp only [curvatureCoefficient, ascPochhammer_zero,
      Polynomial.eval_one, div_one, norm_one, le_refl]
  | succ n ih =>
    have hD : 0 < h + 1 + (n : ℝ) := by positivity
    have hfac : ‖((n : ℝ) - h) / (h + 1 + (n : ℝ))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hD]
      apply (div_le_one hD).mpr
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [curvatureCoefficient_succ, norm_mul]
    exact (mul_le_mul ih hfac (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq
      (one_mul _)

private theorem curvature_weight_eq_pow (s : ℝ) (m : ℕ) :
    Real.exp (-2 * (m : ℝ) * s) = (Real.exp (-2 * s)) ^ m := by
  rw [show -2 * (m : ℝ) * s = (m : ℝ) * (-2 * s) by ring,
    Real.exp_nat_mul]

private theorem real_binomial_hasSum (a : ℝ) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * x ^ n) ((1 + x) ^ a) := by
  have hxball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hxball
  simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, zero_add] using hs

private theorem real_binomial_norm_summable (a : ℝ) {z : ℝ}
    (hz : 0 < z) (hz1 : z < 1) :
    Summable (fun n : ℕ => ‖Ring.choose a n‖ * z ^ n) := by
  let r : NNReal := ⟨z, hz.le⟩
  have hr : (r : ENNReal) < (binomialSeries ℝ a).radius := by
    apply lt_of_lt_of_le _ binomialSeries_radius_ge_one
    exact_mod_cast hz1
  have hs := (binomialSeries ℝ a).summable_norm_mul_pow (r := r) hr
  have htyped : Summable (fun n : ℕ => ‖Ring.choose a n‖ * (r : ℝ) ^ n) := by
    simpa only [binomialSeries, FormalMultilinearSeries.ofScalars_norm] using hs
  have hreal : (r : ℝ) = z := rfl
  exact htyped.congr (fun n => congrArg (fun x : ℝ => ‖Ring.choose a n‖ * x ^ n) hreal)

private theorem curvature_binomial_row_hasSum {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) (s : ℝ) :
    HasSum (fun n : ℕ =>
      2 * h * Real.exp (-2 * t) * Ring.choose (h - 1) n *
        (-Real.exp (-2 * t)) ^ n *
        (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s) * curvatureDensity h s))
      (curvatureDensity h (s + t) * curvatureDensity h s) := by
  let z : ℝ := Real.exp (-2 * t)
  let w : ℝ := Real.exp (-2 * s)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  by_cases hs : 0 < s
  · have hw : 0 < w := Real.exp_pos _
    have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx : ‖-z * w‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hz, abs_of_pos hw]
      exact (mul_le_mul_of_nonneg_left hw1 hz.le).trans_lt (by simpa only [mul_one] using hz1)
    have hb := real_binomial_hasSum (h - 1) hx
    have hraw := hb.mul_left (2 * h * z * w * curvatureDensity h s)
    have he : Real.exp (-2 * (s + t)) = z * w := by
      dsimp only [z, w]
      rw [show -2 * (s + t) = -2 * t + -2 * s by ring, Real.exp_add]
    have hp : curvatureDensity h (s + t) =
        2 * h * Real.exp (-2 * (s + t)) *
          (1 - Real.exp (-2 * (s + t))) ^ (h - 1) :=
      Set.indicator_of_mem (show s + t ∈ Ioi (0 : ℝ) by change 0 < s + t; linarith) _
    have hvalue : (2 * h * z * w * curvatureDensity h s) *
        (1 + -z * w) ^ (h - 1) = curvatureDensity h (s + t) * curvatureDensity h s := by
      rw [hp, he]
      rw [show 1 + -z * w = 1 - z * w by ring]
      ring
    rw [hvalue] at hraw
    refine hraw.congr_fun (fun n => ?_)
    rw [curvature_weight_eq_pow, pow_succ, mul_pow]
    change 2 * h * z * Ring.choose (h - 1) n * (-z) ^ n *
      (w ^ n * w * curvatureDensity h s) =
      (2 * h * z * w * curvatureDensity h s) *
        (Ring.choose (h - 1) n * ((-z) ^ n * w ^ n))
    ring
  · have hp : curvatureDensity h s = 0 :=
      Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs) _
    have hzero (n : ℕ) :
        2 * h * Real.exp (-2 * t) * Ring.choose (h - 1) n *
          (-Real.exp (-2 * t)) ^ n *
          (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s) * curvatureDensity h s) = 0 := by
      rw [hp, mul_zero, mul_zero]
    have hsum := (hasSum_zero : HasSum (fun _n : ℕ => (0 : ℝ)) 0).congr_fun hzero
    simpa only [hp, mul_zero] using hsum

theorem curvatureCorrelation_binomial_hasSum {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    HasSum (fun n : ℕ =>
      2 * h * Real.exp (-2 * t) * Ring.choose (h - 1) n *
        (-Real.exp (-2 * t)) ^ n * curvatureLaplace h (n + 1))
      (curvatureCorrelation h t) := by
  let z : ℝ := Real.exp (-2 * t)
  let A : ℕ → ℝ := fun n => 2 * h * z * Ring.choose (h - 1) n * (-z) ^ n
  let F : ℕ → ℝ → ℝ := fun n s =>
    A n * (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)
  obtain ⟨hp, hnn, _hpos, hmass⟩ := curvatureDensity_probability hh
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hFI (n : ℕ) : Integrable (F n) volume :=
    (curvatureLaplace_row_integrable hh (n + 1)).const_mul (A n)
  have hA : Summable (fun n : ℕ => ‖A n‖) := by
    have hsum := (real_binomial_norm_summable (h - 1) hz hz1).mul_left (2 * h * z)
    apply hsum.congr
    intro n
    simp only [A, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh, abs_of_pos hz, mul_assoc]
  have hbound (n : ℕ) (s : ℝ) : ‖F n s‖ ≤ ‖A n‖ * curvatureDensity h s := by
    change ‖A n * (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (hnn s))]
    by_cases hs : 0 < s
    · have he : Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
      exact (mul_le_mul_of_nonneg_right he (hnn s)).trans_eq (one_mul _)
    · have hzero : curvatureDensity h s = 0 :=
        Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs) _
      rw [hzero, mul_zero]
  have hnorm (n : ℕ) : (∫ s : ℝ, ‖F n s‖) ≤ ‖A n‖ := by
    have hi := integral_mono (hFI n).norm (hp.const_mul ‖A n‖) (hbound n)
    simpa only [integral_const_mul, hmass, mul_one] using hi
  have hnormsum : Summable (fun n : ℕ => ∫ s : ℝ, ‖F n s‖) :=
    Summable.of_nonneg_of_le
      (fun n => MeasureTheory.integral_nonneg (fun s => norm_nonneg (F n s))) hnorm hA
  have hsum := hasSum_integral_of_summable_integral_norm hFI hnormsum
  have hvalue : (∫ s : ℝ, ∑' n : ℕ, F n s) = curvatureCorrelation h t := by
    apply integral_congr_ae
    exact Eventually.of_forall fun s => (curvature_binomial_row_hasSum hh ht s).tsum_eq
  have hcoef (n : ℕ) : (∫ s : ℝ, F n s) = A n * curvatureLaplace h (n + 1) := by
    change (∫ s : ℝ, A n *
      (Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * s) * curvatureDensity h s)) = _
    rw [integral_const_mul]
    rfl
  rw [hvalue] at hsum
  exact hsum.congr_fun (fun n => (hcoef n).symm)

private theorem signed_choose_pochhammer (h : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 - h) =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * Ring.choose (h - 1) n := by
  have hm := Polynomial.ascPochhammer_smeval_neg_eq_descPochhammer (h - 1) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval,
    Ring.descPochhammer_eq_factorial_smul_choose] at hm
  simpa only [neg_sub, Units.smul_def, zsmul_eq_mul, nsmul_eq_mul,
    Int.cast_negOnePow_natCast, mul_assoc] using hm

private theorem curvature_binomial_coefficient {h : ℝ} (hh : 0 < h)
    (z : ℝ) (n : ℕ) :
    2 * h * z * Ring.choose (h - 1) n * (-z) ^ n * curvatureLaplace h (n + 1) =
      -2 * ((n : ℝ) + 1) * curvatureCoefficient h (n + 1) * z ^ (n + 1) := by
  have hD : 0 < (ascPochhammer ℝ (n + 1)).eval (h + 1) :=
    ascPochhammer_pos (n + 1) (h + 1) (by linarith)
  have hneg := signed_choose_pochhammer h n
  have hC : curvatureCoefficient h (n + 1) =
      -h * (ascPochhammer ℝ n).eval (1 - h) /
        (ascPochhammer ℝ (n + 1)).eval (h + 1) := by
    unfold curvatureCoefficient
    rw [ascPochhammer_succ_left]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_one]
    rw [show -h + 1 = 1 - h by ring]
  rw [curvatureLaplace_pochhammer hh (n + 1), hC, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, neg_pow, pow_succ]
  rw [hneg]
  field_simp [hD.ne'] <;> ring

theorem curvatureCorrelation_hasSum {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    HasSum (fun n : ℕ =>
      -2 * ((n : ℝ) + 1) * curvatureCoefficient h (n + 1) *
        Real.exp (-2 * ((n : ℝ) + 1) * t))
      (curvatureCorrelation h t) := by
  have hs := curvatureCorrelation_binomial_hasSum hh ht
  refine hs.congr_fun (fun n => ?_)
  rw [curvature_binomial_coefficient hh]
  rw [show -2 * ((n : ℝ) + 1) * t = -2 * ((n + 1 : ℕ) : ℝ) * t by
    simp only [Nat.cast_add, Nat.cast_one], curvature_weight_eq_pow]

end TfcTf000.CriticalLog
end
end

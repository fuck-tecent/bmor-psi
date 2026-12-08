import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaHadamardProduct
import Mathlib.NumberTheory.ZetaValues
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaLogMeanDerivative
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
-- Ported from AnalyticNumberTheory.RiemannZeta.IntegratedArgument in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Real Complex Set Filter MeasureTheory
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.RiemannZeta

theorem norm_LSeries_two_le {a : ℕ→ℂ} {M : ℝ} (hM : 0≤M) (ha : ∀ n,‖a n‖≤M)
    {s : ℂ} (hs : s.re=2) : ‖LSeries a s‖≤M*(π^2/6) := by
  have H (n : ℕ) : ‖LSeries.term a s n‖≤M*(1/(n:ℝ)^2) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne',norm_div,Complex.norm_natCast_cpow_of_pos hn,hs,Real.rpow_two,mul_one_div]
      exact div_le_div_of_nonneg_right (ha n) (sq_nonneg _)
  have hb := hasSum_zeta_two.summable.mul_left M
  have hsum := hb.of_nonneg_of_le (fun n => norm_nonneg _) H
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum H hb).trans_eq
  rw [tsum_mul_left,hasSum_zeta_two.tsum_eq]

theorem logZeta_im_two {s : ℂ} (hs : s.re=2) : (logZeta s).im=(riemannZeta s).arg := by
  have hσ : 1<s.re := by linarith
  have h := norm_LSeries_two_le zero_le_one norm_logZetaCoeff_le_one hs
  rw [←logZeta_eq_LSeries hσ,one_mul] at h
  have hpi := mul_le_mul_of_nonneg_left Real.pi_le_four Real.pi_pos.le
  have hp : π^2/6<π := by nlinarith only [Real.pi_pos,hpi]
  have him := (Complex.abs_im_le_norm (logZeta s)).trans_lt (h.trans_lt hp)
  have hz := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
  rw [exp_logZeta hσ] at hz
  simpa only [Complex.log_im] using (congrArg Complex.im hz).symm

private noncomputable def primitiveCoeff (n : ℕ) : ℂ := -logZetaCoeff n/(Real.log n:ℂ)

private theorem norm_primitiveCoeff_le (n : ℕ) : ‖primitiveCoeff n‖≤1/Real.log 2 := by
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt n 1 with hn|hn
  · interval_cases n <;> simp [primitiveCoeff,h₂.le]
  · have hlog : Real.log 2≤Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [primitiveCoeff,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (h₂.trans_le hlog).le]
    exact div_le_div₀ zero_le_one (norm_logZetaCoeff_le_one n) h₂ hlog

noncomputable def logZetaPrimitive (s : ℂ) := LSeries primitiveCoeff s

theorem hasDerivAt_logZetaPrimitive {s : ℂ} (hs : 1<s.re) :
    HasDerivAt logZetaPrimitive (logZeta s) s := by
  have hab : LSeries.abscissaOfAbsConv primitiveCoeff≤(1:EReal) := by
    have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f:=primitiveCoeff) (x:=0)
      ⟨1/Real.log 2,fun n _ => by simpa using norm_primitiveCoeff_le n⟩
    simpa using h
  have H := hasDerivAt_LSeries (f:=primitiveCoeff) (s:=s) (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  apply H.congr_deriv
  rw [logZeta_eq_LSeries hs]
  apply LSeries_congr _ s
  intro n hn
  by_cases h : n=1
  · simp [h,primitiveCoeff,logZetaCoeff]
  · have hnat : 2≤n := by omega
    have hL : 0<Real.log n := Real.log_pos (by exact_mod_cast hnat)
    have he : Complex.log (n:ℂ)=(Real.log n:ℂ) := by rw [←Complex.ofReal_natCast,Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [primitiveCoeff,he]
    have hn₀ := Complex.ofReal_ne_zero.mpr hL.ne'
    calc _ = ((Real.log n:ℂ)*logZetaCoeff n)/(Real.log n:ℂ) := by ring
         _ = _ := mul_div_cancel_left₀ _ hn₀

noncomputable def argZetaPrimitive (t : ℝ) := -(logZetaPrimitive (2+t*I)).re

theorem hasDerivAt_argZetaPrimitive (t : ℝ) :
    HasDerivAt argZetaPrimitive (riemannZeta (2+t*I)).arg t := by
  let s := (2:ℂ)+t*I
  have hs : s.re=2 := by simp [s]
  have hh := hasDerivAt_logZetaPrimitive (by linarith : 1<s.re)
  have hlin : HasDerivAt (fun w : ℂ => (2:ℂ)+w*I) I (t:ℂ) := by
    simpa using (((hasDerivAt_id (t:ℂ)).mul_const I).const_add (2:ℂ))
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hh.comp (t:ℂ) hlin).comp_ofReal)
  apply H.neg.congr_deriv
  simp only [Complex.reCLM_apply,Complex.mul_I_re,neg_neg]; exact logZeta_im_two hs

theorem abs_argZetaPrimitive_le (t : ℝ) : |argZetaPrimitive t|≤π^2/(6*Real.log 2) := by
  have hh := norm_LSeries_two_le (one_div_nonneg.mpr (Real.log_nonneg (by norm_num))) norm_primitiveCoeff_le
    (s:=(2:ℂ)+t*I) (by simp)
  rw [argZetaPrimitive,abs_neg]
  exact (Complex.abs_re_le_norm _).trans (hh.trans_eq (by ring))

theorem continuous_arg_riemannZeta_two : Continuous (fun t : ℝ => (riemannZeta (2+t*I)).arg) := by
  have he (t : ℝ) : (riemannZeta (2+t*I)).arg=(logZeta (2+t*I)).im := (logZeta_im_two (by simp)).symm
  simp_rw [he]; apply Complex.continuous_im.comp
  apply continuous_iff_continuousAt.mpr; intro t
  exact ContinuousAt.comp (f:=fun t : ℝ => (2:ℂ)+t*I)
    (hasDerivAt_logZeta (by simp : 1<((2:ℂ)+t*I).re)).continuousAt (by fun_prop)

theorem integral_arg_riemannZeta_two (a b : ℝ) :
    (∫ t in a..b,(riemannZeta (2+t*I)).arg)=argZetaPrimitive b-argZetaPrimitive a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_argZetaPrimitive t)
    (continuous_arg_riemannZeta_two.intervalIntegrable a b)

theorem abs_integral_arg_riemannZeta_two_le (a b : ℝ) :
    |∫ t in a..b,(riemannZeta (2+t*I)).arg|≤π^2/(3*Real.log 2) := by
  rw [integral_arg_riemannZeta_two]
  exact (abs_sub ..).trans ((add_le_add (abs_argZetaPrimitive_le b) (abs_argZetaPrimitive_le a)).trans_eq (by ring))

end AnalyticNumberTheory.RiemannZeta


end

section


noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology Interval
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
namespace AnalyticNumberTheory.RiemannZeta

theorem intervalIntegrable_argumentS {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable argumentS volume a b := by
  have hN : Monotone (fun t => (zeroCountUpTo t:ℝ)) := fun i j hij => by
    change (zeroCountUpTo i : ℝ) ≤ (zeroCountUpTo j : ℝ)
    exact_mod_cast zeroCountUpTo_mono hij
  let A (t : ℝ) := ((-1/2:ℂ)+(t:ℂ)*I).arg
  let G (t : ℝ) := stirlingLogGamma ((5/4:ℂ)+((t/2:ℝ):ℂ)*I)
  have hA : IntervalIntegrable A volume a b := by
    rw [intervalIntegrable_iff,uIoc_of_le hab]
    apply Integrable.of_bound (C:=Real.pi)
    · exact (Complex.measurable_arg.comp (by fun_prop : Measurable (fun t : ℝ => (-1/2:ℂ)+(t:ℂ)*I))).aestronglyMeasurable
    · exact ae_of_all _ (fun t => (Complex.abs_arg_le_pi _))
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp (f:=fun t : ℝ => (5/4:ℂ)+((t/2:ℝ):ℂ)*I)
      (hasDerivAt_stirlingLogGamma (Or.inl (by simp) : (5/4:ℂ)+((t/2:ℝ):ℂ)*I ∈ Complex.slitPlane)).continuousAt
    fun_prop
  have hlin : Continuous (fun t : ℝ => (t/(2*Real.pi))*Real.log Real.pi) := by fun_prop
  have H := (hN.intervalIntegrable (a:=a) (b:=b) (μ:=volume)).sub
    (((hA.const_mul (1/Real.pi)).add (((Complex.continuous_im.comp hG).intervalIntegrable a b).const_mul (1/Real.pi))).sub
      (hlin.intervalIntegrable a b))
  apply H.congr_uIoo
  intro t ht
  rw [uIoo_of_le hab] at ht
  have hz := zeroCountUpTo_eq_stirling_add_argumentS (ha.trans_lt ht.1)
  change (zeroCountUpTo t:ℝ)-_ = argumentS t
  dsimp [A,G] at *
  linarith only [hz]

def integratedArgument (T : ℝ) : ℝ := ∫ t in (0:ℝ)..T, argumentS t

theorem integratedArgument_increment {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    Real.pi*(integratedArgument b-integratedArgument a) =
      (horizontalLogMean riemannZeta b + argZetaPrimitive b) -
      (horizontalLogMean riemannZeta a + argZetaPrimitive a) := by
  let E := Complex.im '' {ρ ∈ CriticalStripZeros | ρ.im ∈ Icc a b}
  have hfin : E.Finite := (criticalStripZeros_strip_finite a b).image _
  have hI := intervalIntegrable_argumentS (by linarith : 0 ≤ a) hab
  have H := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => horizontalLogMean riemannZeta t + argZetaPrimitive t)
    (fun t => Real.pi*argumentS t) hab hfin.countable
    (fun t ht => ((continuousAt_zeta_horizontalLogMean (ha.trans ht.1)).add
      (hasDerivAt_argZetaPrimitive t).continuousAt).continuousWithinAt)
    (by
      intro t ht
      have hn : ¬ IsZeroOrdinate t := by
        rintro ⟨ρ,hρ,he⟩
        exact ht.2 ⟨ρ,⟨hρ,he ▸ ⟨ht.1.1.le,ht.1.2.le⟩⟩,he⟩
      exact ((hasDerivAt_zeta_horizontalLogMean (by linarith [ht.1.1]) hn).add
        (hasDerivAt_argZetaPrimitive t)).congr_deriv (by ring))
    (hI.const_mul _)
  rw [intervalIntegral.integral_const_mul] at H
  unfold integratedArgument
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_argumentS le_rfl (by linarith : 0≤a)) hI, add_sub_cancel_left]
  exact H

theorem integratedArgument_abs_le_log :
    ∃ C : ℝ, 0<C ∧ ∀ {T : ℝ}, 8≤T → |integratedArgument T| ≤ C*Real.log T := by
  obtain ⟨D,hD,HD⟩ := zeta_horizontalLogMean_bound
  let B := |Real.pi * integratedArgument 8| + |horizontalLogMean riemannZeta 8| +
    Real.pi^2/(3*Real.log 2)
  have hB : 0≤B := by dsimp [B]; positivity
  have hp := Real.pi_pos
  refine ⟨(B+3*D)/Real.pi, by positivity, ?_⟩
  intro T hT
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlog : Real.log (T+4) ≤ 2*Real.log T := by
    rw [show (2:ℝ)*Real.log T=Real.log (T^2) by simpa using (Real.log_pow T 2).symm]
    apply Real.log_le_log (by linarith)
    nlinarith
  have H := integratedArgument_increment (a:=8) le_rfl hT
  have he : Real.pi*integratedArgument T =
      (Real.pi*integratedArgument 8-horizontalLogMean riemannZeta 8)+
      horizontalLogMean riemannZeta T + (argZetaPrimitive T-argZetaPrimitive 8) := by linarith
  have he' := abs_add_le ((Real.pi*integratedArgument 8-horizontalLogMean riemannZeta 8)+
      horizontalLogMean riemannZeta T) (argZetaPrimitive T-argZetaPrimitive 8)
  have hi := abs_integral_arg_riemannZeta_two_le 8 T
  rw [integral_arg_riemannZeta_two] at hi
  have hbound : |Real.pi*integratedArgument T| ≤ B + D*(1+Real.log (T+4)) := by
    rw [he]
    dsimp [B]
    linarith only [he', abs_add_le (Real.pi*integratedArgument 8-horizontalLogMean riemannZeta 8)
      (horizontalLogMean riemannZeta T), abs_sub (Real.pi*integratedArgument 8) (horizontalLogMean riemannZeta 8), HD hT, hi]
  rw [abs_mul, abs_of_pos hp] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ Real.pi]
  nlinarith only [hbound, mul_le_mul_of_nonneg_left hlog hD.le,
    mul_le_mul_of_nonneg_left hl hB, mul_le_mul_of_nonneg_left hl hD.le]

theorem integratedArgument_isBigO_log :
    Asymptotics.IsBigO atTop integratedArgument Real.log := by
  obtain ⟨C,_,H⟩ := integratedArgument_abs_le_log
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (8:ℝ)] with t ht
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith : 1≤t))] using H ht

end AnalyticNumberTheory.RiemannZeta

end

end

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.R105 : (∀ (M0 μ : ℝ) (Q : ℝ → ℂ),
  0 < μ → μ ≤ M0 →
  ContinuousOn Q (Set.Icc 0 (2 * Real.pi)) →
  (∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖Q φ‖ ≤ M0) →
  μ ≤ ‖(1 / (2 * (Real.pi : ℂ))) *
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Q φ * Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ)))‖ →
  (∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), μ / 2 ≤ ‖Q φ‖) ∧
  (μ / (2 * M0) ≤
    (MeasureTheory.volume {φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | μ / 2 ≤ ‖Q φ‖}).toReal / (2 * Real.pi))) := by
  intro M u Q up le cq bd low
  let p := 2*Real.pi
  have pp : 0 < p := by unfold p;positivity
  have mp := up.trans_le le
  let I := Icc 0 p
  let S := {t ∈ I | u/2 ≤ ‖Q t‖}
  have ms : MeasurableSet S :=
    (isClosed_Icc.isClosed_le (continuousOn_const (c:=u/2)) cq.norm).measurableSet
  have ss : S ⊆ I := fun _ h => h.1
  let F (t : ℝ) := Q t * Complex.exp (-Complex.I * ((2*t:ℝ):ℂ))
  have nf (t) : ‖F t‖ = ‖Q t‖ := by
    unfold F
    rw [norm_mul,neg_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re]
    simp
  have avg : u*p ≤ ∫ t in I, ‖Q t‖ := by
    change u ≤ ‖(1/(2*(Real.pi:ℂ))) * (∫ t in (0:ℝ)..p,F t)‖ at low
    rw [intervalIntegral.integral_of_le pp.le,setIntegral_congr_set Ioc_ae_eq_Icc,
      norm_mul,norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,Complex.norm_ofNat,one_div,inv_mul_eq_div] at low
    apply ((le_div_iff₀ pp).mp low).trans
    simpa only [nf] using (norm_integral_le_integral_norm (μ:=volume.restrict I) F)
  have ic : IntegrableOn (fun _ => u/2) I volume := integrableOn_const (by simp [I])
  have im : IntegrableOn (fun _ => M) I volume := integrableOn_const (by simp [I])
  have is : IntegrableOn (S.indicator (fun _ => M)) I volume := im.indicator ms
  have pt (t) (ht : t ∈ I) : ‖Q t‖ ≤ u/2 + S.indicator (fun _ => M) t := by
    by_cases h : u/2 ≤ ‖Q t‖
    · rw [indicator_of_mem (show t ∈ S from ⟨ht,h⟩)]
      linarith [bd t ht]
    · rw [indicator_of_notMem (show t ∉ S from fun e => h e.2)]
      linarith
  have hi := setIntegral_mono_on cq.norm.integrableOn_Icc
    (show IntegrableOn (fun t => u/2 + S.indicator (fun _ => M) t) I volume from ic.add is)
    measurableSet_Icc pt
  rw [integral_add ic is,setIntegral_indicator ms,inter_eq_self_of_subset_right ss,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    show volume.real I = p by unfold I;rw [Real.volume_real_Icc_of_le pp.le,sub_zero]] at hi
  have z : u*p ≤ volume.real S*(2*M) := by linarith only [avg,hi]
  constructor
  · have h : S.Nonempty := by
      by_contra e
      rw [Set.not_nonempty_iff_eq_empty.mp e] at z
      simp at z
      exact (not_le_of_gt (mul_pos up pp)) z
    obtain ⟨t,ht,h⟩ := h
    exact ⟨t,ht,h⟩
  · exact (div_le_div_iff₀ (by positivity : 0 < 2*M) pp).mpr z

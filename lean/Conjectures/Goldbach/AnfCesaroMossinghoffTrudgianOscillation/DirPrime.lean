import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.DirTail
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Generate

/-! Mellin transform of the Laplace series of the von Mangoldt function. -/

noncomputable section
open Set MeasureTheory ArithmeticFunction
namespace CesOsc

private lemma laplace_P (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => vonMangoldt n * Real.exp (-(n : ℝ) * t)) (P t) :=
  (summable_P ht).hasSum

theorem analyticAt_mellTail_P (z : ℂ) : AnalyticAt ℂ (mellTail P) z :=
  (LaplaceDirichlet.tail (by simp : vonMangoldt 0 = 0) laplace_P continuousOn_P z).2

theorem mell_P {z : ℂ} (hz : 1 < z.re) :
    good01 P z ∧ mell01 P z + mellTail P z =
      Complex.Gamma z * dir (fun n => ArithmeticFunction.vonMangoldt n) z := by
  have hz' := zero_lt_one.trans hz
  have hs : Summable (fun n : ℕ => vonMangoldt n / (n : ℝ) ^ z.re) := by
    have hm := LSeriesSummable_vonMangoldt hz
    rw [LSeriesSummable, ← summable_norm_iff] at hm
    apply hm.congr
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [ite_eq_right hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  have h0 : vonMangoldt 0 = 0 := by simp
  have hr := (LaplaceDirichlet.integrable_iff h0 (fun _ => vonMangoldt_nonneg)
    laplace_P hz').mpr hs
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * (P t : ℂ)) (Ioi 0) := by
    refine (mellin_convergent_iff_norm (s := z) (f := fun t => (P t : ℂ))
      Subset.rfl measurableSet_Ioi
      ((Complex.continuous_ofReal.comp_continuousOn continuousOn_P).aestronglyMeasurable
        measurableSet_Ioi)).mpr ?_
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P_nonneg _)] using hr
  exact ⟨hi.mono_set Ioc_subset_Ioi_self,
    LaplaceDirichlet.mell_eq h0 laplace_P hz'
      (by simpa only [abs_of_nonneg vonMangoldt_nonneg] using hs) hi⟩

end CesOsc

import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportVerifiedMinor
import Conjectures.Goldbach.Davenport1939WaringFourthPowersExactSixteen.DavenportWaringDissection

open MeasureTheory
namespace DavenportWaringMinor
open DavenportLowFrequencies DavenportMinorEndpoint DavenportVerifiedMinor
open DavenportShiftedAssembly (trueMinor)
open DavenportWaringDissection
open DavenportWideArcs (cut)
open AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

theorem moment16_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ P : ℕ, 2 ≤ P →
      (∫ θ in trueMinor P, ‖univariateWave P θ‖^16) ≤ K*(P:ℝ)^(12-1/12:ℝ) := by
  obtain ⟨K,hK,H⟩ := minor16_quartic
  refine ⟨K,hK,fun P hP => ?_⟩
  let f (θ : ℝ) := univariateWave P θ ^16
  let w (θ : ℝ) := if f θ = 0 then (1:ℂ) else Complex.ofReal ‖f θ‖ / f θ
  have hw (θ : ℝ) : ‖w θ‖ = 1 := by
    by_cases hn : f θ = 0
    · simp [w,hn]
    · simp [w,hn]
  have E (θ : ℝ) : f θ*w θ = Complex.ofReal (‖univariateWave P θ‖^16) := by
    by_cases hn : f θ = 0
    · have h := congrArg norm hn
      have h0 : ‖univariateWave P θ‖^16 = 0 := by simpa [f,norm_pow] using h
      simp [w,hn,h0]
    · simp only [w,hn,ite_false]
      rw [mul_div_left_comm,div_self hn,mul_one]
      simp [f,norm_pow]
  have hh := H P hP w (.of_forall hw)
  change ‖∫ θ in trueMinor P, f θ*w θ‖ ≤ _ at hh
  simp_rw [E] at hh
  rw [integral_complex_ofReal (f:=fun θ => ‖univariateWave P θ‖^16),
    Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _)] at hh
  exact hh

theorem exactW (P : ℕ) (θ : ℝ) :
    waringSum 4 P θ = 1+univariateWave P θ := by
  rw [waringSum_eq_one_add (by omega), wave_eq]
  apply congrArg (fun z : ℂ => 1+z)
  apply Finset.sum_congr rfl
  intro n _
  unfold e
  push_cast
  rfl

private theorem unit_integral_le (P : ℕ) : (∫ _θ in trueMinor P, (1:ℝ)) ≤ 1 := by
  have H : trueMinor P ⊆ Set.Ioc (0:ℝ) 1 := fun _ h => h.1
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc 0 1) := integrableOn_const (by simp)
  calc
    _ ≤ ∫ _θ in Set.Ioc (0:ℝ) 1, (1:ℝ) :=
      integral_mono_measure (Measure.restrict_mono H le_rfl) (.of_forall fun _ => zero_le_one) hi
    _ = 1 := by simp

theorem minor_actual_waring_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ P n : ℕ, 2 ≤ P →
      ‖minorArcIntegral (fun θ => waringSum 4 P θ ^16 * e (-θ*n)) (cut P:ℝ) (recipSpan P)‖ ≤
        K*(P:ℝ)^(12-1/12:ℝ) := by
  obtain ⟨K,hK,H⟩ := moment16_bound
  refine ⟨2^15*(1+K),by positivity,fun P n hP => ?_⟩
  have hM : IsFiniteMeasure (volume.restrict (trueMinor P)) := by
    rw [← minor_restrict]
    let : IsFiniteMeasure DavenportShiftedAssembly.unitMeasure := by unfold DavenportShiftedAssembly.unitMeasure; infer_instance
    infer_instance
  let F := fun θ => waringSum 4 P θ^16 * e (-θ*n)
  let form := fun θ => 2^15*(1+‖univariateWave P θ‖^16)
  have hi : Integrable (fun θ => ‖univariateWave P θ‖^16) (volume.restrict (trueMinor P)) := by
    apply Integrable.mono' (integrable_const ((P:ℝ)^16))
      ((continuous_wave P).norm.pow 16).aestronglyMeasurable
    refine .of_forall (fun θ => ?_)
    change ‖‖univariateWave P θ‖^16‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_wave_le _ _) _
  have hc : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (trueMinor P)) := integrable_const 1
  have hF1 (θ : ℝ) : ‖F θ‖ = ‖waringSum 4 P θ‖^16 := by simp [F,norm_pow,norm_e]
  have hcomp (θ : ℝ) : ‖F θ‖ ≤ form θ := by
    rw [hF1,exactW]
    calc
      _ ≤ (1+‖univariateWave P θ‖)^16 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa using (norm_add_le (1:ℂ) (univariateWave P θ))
      _ ≤ _ := by
        simpa [form] using (add_pow_le (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg (univariateWave P θ)) 16)
  have hinF : Integrable (fun θ => ‖F θ‖) (volume.restrict (trueMinor P)) := by
    refine ((hc.add hi).const_mul (2^15:ℝ)).mono' ?_ (.of_forall fun θ => ?_)
    · exact (((continuous_genExpSum _ _ _).pow 16).mul
        (continuous_e.comp (continuous_id.neg.mul continuous_const))).norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hcomp θ
  unfold minorArcIntegral
  rw [minor_integral_eq hP]
  change ‖∫ θ in trueMinor P, F θ‖ ≤ _
  refine (norm_integral_le_integral_norm F).trans <| (integral_mono hinF ((hc.add hi).const_mul _) hcomp).trans ?_
  change (∫ θ in trueMinor P, (2^15:ℝ)*(1+‖univariateWave P θ‖^16)) ≤ _
  rw [integral_const_mul, integral_add hc hi]
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hR := Real.one_le_rpow hP1 (show (0:ℝ) ≤ 12-1/12 by norm_num)
  calc
    _ ≤ (2^15:ℝ)*(1+K*(P:ℝ)^(12-1/12:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (unit_integral_le P) (H P hP)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,add_mul,one_mul]
      gcongr

end
end DavenportWaringMinor

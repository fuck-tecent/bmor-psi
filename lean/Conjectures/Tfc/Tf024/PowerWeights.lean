import Conjectures.Tfc.Tf000.RieszSplitLp
namespace HardCap
open TfcTf000 MeasureTheory Set Filter
noncomputable def innerWeight {N : ℕ} (d R : ℝ) : Profile N :=
  (Metric.ball (0:Space N) R).indicator (fun x => ‖x‖^(-d))
noncomputable def outerWeight {N : ℕ} (d : ℝ) : Profile N :=
  fun x => (Ici (1:ℝ)).indicator (fun y => y^(-d)) ‖x‖
theorem inner_weight_integrable {N : ℕ} (hn : 1≤N) {d : ℝ} (hd : d<N) (R : ℝ) :
    Integrable (innerWeight (N := N) d R) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (by simpa [Space] using hn)
    (by simpa [Space] using hd) (C := 1) _ (measurable_norm.pow measurable_const).aestronglyMeasurable
  filter_upwards [] with x
  simp [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
theorem outer_weight_integrable {N : ℕ} (hn : 1≤N) {d : ℝ} (hd : (N:ℝ)<d) :
    Integrable (outerWeight (N := N) d) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let f := (Ici (1:ℝ)).indicator (fun y => y^(-d))
  have htail : IntegrableOn (fun y : ℝ => y^((N:ℝ)-1+(-d))) (Ici 1) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
  have hi := htail.integrable_indicator measurableSet_Ici
  have hweighted : IntegrableOn (fun y : ℝ => y^(N-1)*f y) (Ioi 0) volume := by
    apply hi.integrableOn.congr_fun _ measurableSet_Ioi
    intro y hy
    by_cases hy1 : y ∈ Ici (1:ℝ)
    · simp only [f,indicator_of_mem hy1]
      rw [← Real.rpow_natCast y (N-1),Nat.cast_sub hn,Nat.cast_one,Real.rpow_add (mem_Ioi.mp hy)]
    · simp [f,indicator_of_notMem hy1]
  exact (integrable_fun_norm_addHaar (lebesgue N)).2 (by simpa [Space,smul_eq_mul] using hweighted)
end HardCap

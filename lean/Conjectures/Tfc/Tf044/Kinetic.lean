import Conjectures.Tfc.Tf044.KineticKernel
import Conjectures.Tfc.Tf044.Translate

noncomputable section
open MeasureTheory Filter Set Real
namespace TF44

variable {v : ℝ → ℝ} {ν : ℝ}

private theorem onShifts (hv : MemLp v 2 volume) (ν : ℝ) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (kinK ν (p.1-p.2)*(v p.1-v p.2)^2)
      ∂volume.prod volume) =
    ∫⁻ z, ENNReal.ofReal (kinK ν z)*ENNReal.ofReal (∫ x,(v x-v (x-z))^2) := by
  have hm : AEMeasurable (fun p : ℝ × ℝ => v p.1) (volume.prod volume) :=
    hv.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm' : AEMeasurable (fun p : ℝ × ℝ => v p.2) (volume.prod volume) :=
    hv.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm'' : AEMeasurable (fun p : ℝ × ℝ => v (p.1-p.2)) (volume.prod volume) :=
    hm.comp_quasiMeasurePreserving (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hk : Measurable (kinK ν) := by unfold kinK; fun_prop
  rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (kinK ν (p.1-p.2)*(v p.1-v p.2)^2)) (((hk.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
    ((hm.sub hm').pow_const (2:ℕ))).ennreal_ofReal)]
  calc
    _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (kinK ν z*(v x-v (x-z))^2) := by
      apply lintegral_congr
      intro x
      simpa only [sub_sub_cancel] using
        (lintegral_sub_left_eq_self (μ:=volume)
          (fun z => ENNReal.ofReal (kinK ν z*(v x-v (x-z))^2)) x)
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (kinK ν z*(v x-v (x-z))^2) :=
      by
        apply lintegral_lintegral_swap
        exact ((hk.comp measurable_snd).aemeasurable.mul
          ((hm.sub hm'').pow_const (2:ℕ))).ennreal_ofReal
    _ = _ := by
      apply lintegral_congr
      intro z
      have hw : MemLp (fun x => v x-v (x-z)) 2 volume :=
        hv.sub (hv.comp_measurePreserving (measurePreserving_sub_right volume z))
      rw [ofReal_integral_eq_lintegral_ofReal hw.integrable_sq (.of_forall fun _ => sq_nonneg _)]
      simp_rw [ENNReal.ofReal_mul (kinK_nn ν z)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem onFrequency (hv : MemLp v 2 volume) (ν : ℝ) :
    (∫⁻ z, ENNReal.ofReal (kinK ν z)*ENNReal.ofReal (∫ ξ,osc ξ z*‖ft v ξ‖^2)) =
    ∫⁻ ξ, (∫⁻ z, ENNReal.ofReal (kinK ν z * osc ξ z))*ENNReal.ofReal (‖ft v ξ‖^2) := by
  let F := fun z ξ => ENNReal.ofReal (kinK ν z * osc ξ z)*ENNReal.ofReal (‖ft v ξ‖^2)
  have hm : AEMeasurable (fun p : ℝ × ℝ => ft v p.2) (volume.prod volume) :=
    (ft_l2 hv).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hk : Measurable (fun p : ℝ × ℝ => kinK ν p.1 * osc p.2 p.1) := by
    unfold kinK osc
    fun_prop
  calc
    _ = ∫⁻ z, ∫⁻ ξ, F z ξ := by
      apply lintegral_congr
      intro z
      have hi : Integrable (fun ξ => osc ξ z*‖ft v ξ‖^2) volume := by
        have hm' : Measurable (fun ξ => osc ξ z) := by unfold osc; fun_prop
        refine ((ft_l2 hv).norm.integrable_sq.const_mul 4).mono'
          (hm'.aestronglyMeasurable.mul (ft_l2 hv).norm.integrable_sq.aestronglyMeasurable) ?_
        filter_upwards with ξ
        rw [Real.norm_of_nonneg (mul_nonneg (osc_nn _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by unfold osc; linarith [neg_one_le_cos (ξ*z)]) (sq_nonneg _)
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
        mul_nonneg (osc_nn _ _) (sq_nonneg _)),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ξ
      unfold F
      rw [ENNReal.ofReal_mul (kinK_nn _ _),ENNReal.ofReal_mul (osc_nn _ _),mul_assoc]
    _ = ∫⁻ ξ, ∫⁻ z, F z ξ := lintegral_lintegral_swap
      (hk.aemeasurable.ennreal_ofReal.mul (hm.norm.pow_const (2:ℕ)).ennreal_ofReal)
    _ = _ := lintegral_congr fun _ => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

theorem kinetic_eq (hn : 0 < ν) {v : ℝ → ℝ} (hv : MemLp v 2 volume) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (exp (-ν*|p.1-p.2|)/(1-exp (-2*|p.1-p.2|))*
      (v p.1-v p.2)^2) ∂volume.prod volume) =
    ∫⁻ ξ : ℝ, ENNReal.ofReal (mult ν ξ*‖ft v ξ‖^2) := by
  refine (onShifts hv ν).trans ?_
  simp_rw [ft_shift hv]
  refine (onFrequency hv ν).trans ?_
  apply lintegral_congr
  intro ξ
  rw [kinK_transform hn,ENNReal.ofReal_mul (mult_nonneg hn _)]

end TF44

import Conjectures.Tfc.Tf052.Prior45CompactTail

open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem retain {γ C : ℝ} {α : ℕ → ℝ} {h : ℕ → Profile N}
    (hn : 1 ≤ N) (hg : 0 < γ) (hc : 0 < C) (ha : Tendsto α atTop (𝓝 0))
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, massL2 (h i) = 1)
    (hi : ∀ i, Integrable (fun x => (1+‖x‖)^γ*(h i x)^2) volume)
    (hw : ∀ i, (∫ x,(1+‖x‖)^γ*(h i x)^2) ≤ C)
    (he : ∀ i, (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α i-(N:ℝ)) * (∫ x, |h i (x-z) - h i x|^2)) else 0) ≤ ENNReal.ofReal C)
    {f : Profile N} (hf : MemLp f 2 volume)
    (ht : ∀ R δ : ℝ, 0 < δ →
      let E := fun v : Profile N => pairEnergy (cutoffNearKernel N δ)
        ((ball 0 R).indicator v) ((ball 0 R).indicator v)
      Tendsto (fun i => E (h i)) atTop (𝓝 (E f))) :
    1 ≤ massL2 f := by
  by_contra! hlt
  let ε := (1 - massL2 f)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
  obtain ⟨R,hR⟩ := truncateUniform (N:=N) hg hc hε
  have hs := sphereCoefficient_pos hn
  let T := C / (ε*sphereCoefficient N) + 1
  have ht0 : 0 < T := by unfold T; positivity
  let δ := exp (-T)
  have hd : 0 < δ := exp_pos _
  have hd1 : δ < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0)
  let I := ∫ z, cutoffNearKernel N δ z ∂lebesgue N
  have hi' : I = sphereCoefficient N * T := by
    unfold I
    rw [cutoffNearKernel_integral hn hd hd1,one_div,log_inv,log_exp,neg_neg]
  have hI : 0 < I := hi'.symm ▸ mul_pos hs ht0
  have hC : C < ε*I := by
    have hT : C / (ε*sphereCoefficient N) < T := lt_add_one _
    rw [div_lt_iff₀ (by positivity)] at hT
    rw [hi']
    linarith only [hT]
  let S : Set (Space N) := ball 0 R
  have hs' : MeasurableSet S := measurableSet_ball
  have hm' i := (hm i).indicator hs'.nullMeasurableSet
  have hpow : Tendsto (fun i => δ^|α i|) atTop (𝓝 1) := by
    simpa only [Function.comp_def,rpow_zero] using
      ((continuousAt_const_rpow (a:=δ) (b:=(0:ℝ)) hd.ne').tendsto.comp
        (show Tendsto (fun i => |α i|) atTop (𝓝 0) by simpa using ha.abs))
  have hmin : I - C - I*ε ≤ pairEnergy (cutoffNearKernel N δ) (S.indicator f) (S.indicator f) := by
    apply ge_of_tendsto (ht R δ hd)
    filter_upwards [hpow.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with i hpow'
    have hl := pairLower hd hc hpow' (hm i) (hu i) (he i)
    have hr := pairTrunc hd (hm i) (hm' i) (hR (h i) (hm i) (hu i) (hi i) (hw i))
    unfold I
    linarith only [hl,hr]
  have hm2 := hmin.trans ((pairCeil hd (hf.indicator hs'.nullMeasurableSet)).trans
    (mul_le_mul_of_nonneg_left (massL2_indicator_le hf hs') hI.le))
  unfold ε at hm2 hC
  linarith only [hm2,hC]
end TF45

import Conjectures.Tfc.Tf039.CriticalProfileAttainment

-- Adapted from Goldbach Proofs Tf045.CompactLoss (Apache-2.0).
section Prior45CompactLoss
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem kernelNN (δ : ℝ) (z : Space N) : 0 ≤ cutoffNearKernel N δ z := by
  unfold cutoffNearKernel criticalNearKernel
  simp only [Set.indicator]
  split_ifs <;> positivity

theorem pairLower {δ α C : ℝ} (hd : 0 < δ) (hc : 0 < C) (ha : 1/2 ≤ δ^|α|)
    {f : Profile N} (hf : MemLp f 2 volume) (hu : massL2 f = 1)
    (he : (∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖^(α-(N:ℝ)) * (∫ x, |f (x-z) - f x|^2)) else 0) ≤ ENNReal.ofReal C) :
    (∫ z, cutoffNearKernel N δ z ∂lebesgue N) - pairEnergy (cutoffNearKernel N δ) f f ≤ C := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  have hi := weighted_correlation_integrable hp
  have hle (z : Space N) : correlation f z ≤ 1 :=
    (le_abs_self _).trans ((correlation_abs_le hf z).trans_eq hu)
  rw [pairEnergy_eq_correlation hp, ← integral_sub hk hi]
  apply (ENNReal.ofReal_le_ofReal_iff hc.le).mp
  erw [ofReal_integral_eq_lintegral_ofReal (hk.sub hi) (Eventually.of_forall fun z =>
    sub_nonneg.mpr (mul_le_of_le_one_right (kernelNN δ z) (hle z)))]
  refine le_trans (lintegral_mono ?_) he
  intro z
  simp only [Pi.sub_apply]
  by_cases h : δ < ‖z‖ ∧ ‖z‖ < 1
  · have hz := hd.trans h.1
    simp only [hz, h.2, and_self, ↓reduceIte]
    apply ENNReal.ofReal_le_ofReal
    have hK : cutoffNearKernel N δ z = ‖z‖^(-(N:ℝ)) := by
      simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,h.1,h.2]
    have hE : (∫ x, |f (x-z) - f x|^2) = 2*1 - 2*correlation f z := by
      rw [← hu, ← translationError_eq hf]
      exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (abs_sub_comm _ _))
    have hpow := ha.trans ((rpow_le_rpow hd.le h.1.le (abs_nonneg α)).trans
      (rpow_le_rpow_of_exponent_ge hz h.2.le (le_abs_self _)))
    rw [hE,hK,sub_eq_add_neg α,rpow_add hz]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow)
      (mul_nonneg (rpow_nonneg (norm_nonneg z) (-(N:ℝ))) (sub_nonneg.mpr (hle z)))]
  · have hK : cutoffNearKernel N δ z = 0 := by
      by_cases hz : δ < ‖z‖
      · simp [cutoffNearKernel,criticalNearKernel,Metric.mem_ball,hz,show ¬ ‖z‖ < 1 from fun hh => h ⟨hz,hh⟩]
      · simp [cutoffNearKernel,hz]
    simp [hK]
end TF45
end
end Prior45CompactLoss

-- Adapted from Goldbach Proofs Tf045.CompactTail (Apache-2.0).
section Prior45CompactTail
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
noncomputable section
namespace TF45
variable {N : ℕ}

theorem truncateUniform {γ C ε : ℝ} (hg : 0 < γ) (hc : 0 < C) (he : 0 < ε) :
    ∃ R : ℝ, ∀ f : Profile N, MemLp f 2 volume → massL2 f = 1 →
      Integrable (fun x => (1+‖x‖)^γ*(f x)^2) volume →
      (∫ x, (1+‖x‖)^γ*(f x)^2) ≤ C →
      ∀ z, correlation f z ≤ ε + correlation ((ball 0 R).indicator f) z := by
  let R := (C / (ε/2)^2)^(γ⁻¹)
  have hr : 0 < R := by unfold R; positivity
  have hR : R^γ * (ε/2)^2 = C := by
    unfold R
    rw [Real.rpow_inv_rpow (by positivity) hg.ne', div_mul_cancel₀ _ (by positivity)]
  refine ⟨R, ?_⟩
  intro f hf hu hi hw z
  let g := (ball 0 R).indicator f
  have hg' : MemLp g 2 volume := hf.indicator measurableSet_ball.nullMeasurableSet
  have htail : massL2 (f-g) ≤ (ε/2)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < R^γ)
    rw [hR, massL2, ← integral_const_mul]
    have hfg : Integrable (fun x => |(f-g) x| ^ 2) (lebesgue N) := by
      simpa only [Real.norm_eq_abs,lebesgue] using (hf.sub hg').integrable_norm_pow (p := 2) (by decide)
    refine le_trans (integral_mono (hfg.const_mul _) hi ?_) hw
    intro x
    simp only [Pi.sub_apply, g]
    by_cases hx : x ∈ ball (0 : Space N) R
    · rw [indicator_of_mem hx,sub_self,abs_zero]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
      positivity
    · rw [indicator_of_notMem hx, sub_zero, sq_abs]
      simp only [Metric.mem_ball,dist_zero_right,not_lt] at hx
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow hr.le (by linarith) hg.le) (sq_nonneg _)
  have hc' := (massL2_indicator_le hf (show MeasurableSet (ball (0:Space N) R) from measurableSet_ball)).trans_eq hu
  have h := correlation_difference_bound hf hg' z
  simp only [← Real.sqrt_eq_rpow,hu,Real.sqrt_one] at h
  have h1 : √(massL2 (f-g)) ≤ ε/2 := (Real.sqrt_le_iff).mpr ⟨by positivity,htail⟩
  have h2 : √(massL2 g) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hc'⟩
  have h3 := mul_le_mul h1 (add_le_add_right h2 1) (by positivity) (by positivity)
  linarith [le_abs_self (correlation f z - correlation g z)]

theorem pairTrunc {f g : Profile N} {δ ε : ℝ} (hd : 0 < δ) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (hb : ∀ z, correlation f z ≤ ε + correlation g z) :
    pairEnergy (cutoffNearKernel N δ) f f ≤
      (∫ z, cutoffNearKernel N δ z ∂lebesgue N) * ε + pairEnergy (cutoffNearKernel N δ) g g := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  have hq := pairIntegrable_L2_L1 hg hk
  rw [pairEnergy_eq_correlation hp,pairEnergy_eq_correlation hq,← integral_mul_const,
    ← integral_add (hk.mul_const ε) (weighted_correlation_integrable hq)]
  refine integral_mono (weighted_correlation_integrable hp)
    ((hk.mul_const ε).add (weighted_correlation_integrable hq)) ?_
  intro z
  simp only [←mul_add]
  exact mul_le_mul_of_nonneg_left (hb z) (kernelNN δ z)

theorem pairCeil {f : Profile N} {δ : ℝ} (hd : 0 < δ) (hf : MemLp f 2 volume) :
    pairEnergy (cutoffNearKernel N δ) f f ≤
      (∫ z, cutoffNearKernel N δ z ∂lebesgue N) * massL2 f := by
  have hk := cutoffNearKernel_integrable (N:=N) hd
  have hp := pairIntegrable_L2_L1 hf hk
  rw [pairEnergy_eq_correlation hp,← integral_mul_const]
  exact integral_mono (weighted_correlation_integrable hp) (hk.mul_const _) fun z =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (correlation_abs_le hf z)) (kernelNN δ z)

end TF45
end
end Prior45CompactTail

-- Adapted from Goldbach Proofs Tf045.CompactMass (Apache-2.0).
section Prior45CompactMass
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
end
end Prior45CompactMass

-- Adapted from Goldbach Proofs Tf045.CompactStrong (Apache-2.0).
section Prior45CompactStrong
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology Metric
open scoped ENNReal
noncomputable section
namespace TF45
variable {N : ℕ}

theorem normLimit {h : ℕ → Profile N} {f : Profile N} (hf : MemLp f 2 volume)
    (hm : ∀ i, MemLp (h i) 2 volume) (hu : ∀ i, (∫ x,(h i x)^2) = 1)
    (hle : 1 ≤ massL2 f)
    (hw : Tendsto (fun n => ∫ x, f x * h n x) atTop (𝓝 (∫ x, f x * f x))) :
    Tendsto (fun j => eLpNorm (h j - f) 2 volume) atTop (𝓝 0) := by
  let F := hf.toLp f
  let H := fun i => (hm i).toLp (h i)
  have hs (g : Profile N) (hg : MemLp g 2 volume) :
      ‖hg.toLp g‖^2 = ∫ x, (g x)^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,sq]
  have he (i : ℕ) : ‖F - H i‖^2 ≤ 2 * (∫ x, f x*f x) - 2 * (∫ x, f x*h i x) := by
    have hi : inner ℝ F (H i) = ∫ x, f x * h i x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, (hm i).coeFn_toLp] with x hx hy
      rw [Real.inner_apply,show F x = f x from hx,show H i x = h i x from hy]
    rw [norm_sub_sq_real,hi,show ‖F‖^2 = _ from hs f hf,show ‖H i‖^2 = _ from hs _ (hm i),hu]
    have hle0 : 1 ≤ ∫ x, (f x)^2 := by simpa only [massL2,sq_abs,lebesgue] using hle
    simp only [sq] at hle0 ⊢
    linarith
  have ht : Tendsto (fun n => ‖F - H n‖^2) atTop (𝓝 0) := by
    have hzero := tendsto_const_nhds (x:=2 * (∫ x, f x * f x)) |>.sub (hw.const_mul 2)
    rw [sub_self] at hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun i => sq_nonneg _) he
  have ht' := ENNReal.tendsto_ofReal ht.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,ENNReal.ofReal_zero] at ht'
  apply ht'.congr'
  refine Eventually.of_forall fun i => ?_
  change ENNReal.ofReal ‖F - H i‖ = eLpNorm (h i - f) 2 volume
  rw [eLpNorm_sub_comm,← Lp.eNorm_toLp (hf.sub (hm i)),MemLp.toLp_sub]
  exact ofReal_norm _
end TF45
end
end Prior45CompactStrong

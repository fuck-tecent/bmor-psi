import Conjectures.Tfc.Tf044.Ground

-- Gamma differentiation and secant comparison adapted from
-- Conjectures.Tfc.Tf042.CriticalValue and Tf051.Fourier (Goldbach Proofs).
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 Real
namespace TF44
variable {N : ℕ}

private theorem kappaDeriv (hn : 1 ≤ N) :
    HasDerivAt (kappa N) (-(log 2 + deriv Gamma ((N:ℝ)/4)/Gamma ((N:ℝ)/4))) 0 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hh : (N:ℝ)/2/2 = (N:ℝ)/4 := by ring
  have hp := Gamma_pos_of_pos (show 0 < (N:ℝ)/4 by positivity)
  have h₁ := ((hasDerivAt_id' (0:ℝ)).const_sub ((N:ℝ)/2)).div_const 2
  have h₂ := ((hasDerivAt_id' (0:ℝ)).const_add ((N:ℝ)/2)).div_const 2
  have hg₁ := (Dot042.gamma_at (show 0 < ((N:ℝ)/2-0)/2 by linarith)).comp
    (h := fun x : ℝ => ((N:ℝ)/2-x)/2) 0 h₁
  have hg₂ := (Dot042.gamma_at (show 0 < ((N:ℝ)/2+0)/2 by positivity)).comp
    (h := fun x : ℝ => ((N:ℝ)/2+x)/2) 0 h₂
  have ht := HasDerivAt.const_rpow two_pos (hasDerivAt_id' (0:ℝ)).neg
  have hx := (ht.mul hg₁).div hg₂ (by
    simpa only [Function.comp_apply,add_zero,hh] using hp.ne')
  convert hx using 1
  · rfl
  simp only [Pi.mul_apply,Function.comp_apply,sub_zero,add_zero,hh,Pi.neg_apply,neg_zero,Real.rpow_zero]
  field_simp
  ring

private def sec (r a : ℝ) := (r^a-1)/a

private theorem secBound {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hab : a < b) :
    log r ≤ sec r a ∧ sec r a ≤ r^b/b := by
  have hb := ha.trans hab
  constructor
  · rw [sec, le_div_iff₀ ha,Real.rpow_def_of_pos hr]
    linarith only [Real.add_one_le_exp (log r*a)]
  · let l : ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ (log r)
    have hc : ConvexOn ℝ univ (fun s : ℝ => Real.exp (s*log r)) := by
      simpa [Function.comp_def,l,mul_comm] using convexOn_exp.comp_linearMap l
    have hh := hc.secant_mono (mem_univ (0:ℝ)) (mem_univ a) (mem_univ b)
      ha.ne' hb.ne' hab.le
    apply le_trans (b := sec r b)
    · simpa [sec,Real.rpow_def_of_pos hr,mul_comm] using hh
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hb.le

private theorem secLim {r : ℝ} (hr : 0 < r) : Tendsto (sec r) (𝓝[>] 0) (𝓝 (log r)) := by
  have hh : HasDerivAt (fun a : ℝ => r^a) (log r) 0 := by
    simpa using HasDerivAt.const_rpow hr (hasDerivAt_id' (0:ℝ))
  convert hh.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0) using 1
  ext a
  simp only [sec,slope_def_field,sub_zero,Real.rpow_zero]

theorem massSlope (hn : 1 ≤ N) {h : Profile N} (hh : MemLp h 2 volume)
    (hi : Integrable (fun x => Real.log ‖x‖*h x^2) volume)
    {ε : ℝ} (hp : 0 < ε) (he : Integrable (fun x => ‖x‖^ε*h x^2) volume) :
    (∀ᶠ a : ℝ in 𝓝[>] 0, Integrable (fun x => ‖x‖^a*h x^2) volume) ∧
    Tendsto (fun a : ℝ => (kappa N a*(∫ x, ‖x‖^a*h x^2)-massL2 h)/a) (𝓝[>] 0)
      (𝓝 ((∫ x,Real.log ‖x‖*h x^2) -
        (Real.log 2+deriv Real.Gamma ((N:ℝ)/4)/Real.Gamma ((N:ℝ)/4))*massL2 h)) := by
  let _ : NeZero N := ⟨by omega⟩
  let F (a : ℝ) (x : Space N) := sec ‖x‖ a*h x^2
  let B (x : Space N) := |Real.log ‖x‖*h x^2| + (‖x‖^ε*h x^2)/ε
  have ib : Integrable B volume := hi.abs.add (he.div_const ε)
  have me (a) : AEStronglyMeasurable (F a) volume :=
    (((measurable_norm.pow_const a).sub measurable_const).div_const a).aestronglyMeasurable.mul
      hh.integrable_sq.aestronglyMeasurable
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hb : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume, ‖F a x‖ ≤ B x := by
    filter_upwards [ha,(gt_mem_nhds hp).filter_mono nhdsWithin_le_nhds] with a ha' hb'
    filter_upwards [volume.ae_ne (0:Space N)] with x hx
    obtain ⟨hl,hu⟩ := secBound (norm_pos_iff.mpr hx) ha' hb'
    have he' := mul_le_mul_of_nonneg_right hu (sq_nonneg (h x))
    rw [div_mul_eq_mul_div] at he'
    unfold F B
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_right hl (sq_nonneg (h x)))
      exact (neg_le_neg (le_add_of_nonneg_right (by positivity))).trans (neg_abs_le _)
    exact he'.trans (le_add_of_nonneg_left (abs_nonneg _))
  have hw : ∀ᶠ a : ℝ in 𝓝[>] 0, Integrable (fun x => ‖x‖^a*h x^2) volume := by
    filter_upwards [ha,hb] with a ha' hb'
    apply (((ib.mono' (me a) hb').const_mul a).add hh.integrable_sq).congr
    filter_upwards with x
    change a*((‖x‖^a-1)/a*h x^2)+h x^2 = ‖x‖^a*h x^2
    field_simp
    ring
  refine ⟨hw,?_⟩
  have hl : ∀ᵐ x ∂volume, Tendsto (fun a => F a x) (𝓝[>] 0) (𝓝 (Real.log ‖x‖*h x^2)) := by
    filter_upwards [volume.ae_ne (0:Space N)] with x hx
    exact (secLim (norm_pos_iff.mpr hx)).mul_const _
  have ht := tendsto_integral_filter_of_dominated_convergence B (.of_forall me) hb ib hl
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hk : kappa N 0 = 1 := by
    simp [kappa,(Real.Gamma_pos_of_pos (show 0 < (N:ℝ)/2/2 by positivity)).ne']
  have hd := kappaDeriv hn
  have hs := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have ht' := ((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul ht).add
    (hs.mul_const (massL2 h))
  rw [hk,one_mul,neg_mul,← sub_eq_add_neg] at ht'
  refine ht'.congr' ?_
  filter_upwards [hw] with a ia
  have hmass : massL2 h = ∫ x,h x^2 := by simp only [massL2,lebesgue,sq_abs]
  have eq : (∫ x,F a x) = ((∫ x, ‖x‖^a*h x^2)-massL2 h)/a := by
    rw [hmass,← integral_sub ia hh.integrable_sq,← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    unfold F sec
    ring
  simp only [eq,slope_def_field,hk,sub_zero]
  ring

end TF44

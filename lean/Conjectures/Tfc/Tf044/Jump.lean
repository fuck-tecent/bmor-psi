import Conjectures.Tfc.Tf044.GroundPair
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}

lemma jumpLim (N : ℕ) (v : ℝ→ℝ) (p : Space N × Space N) :
    Tendsto (fun a => jump N a v p) (𝓝[>] 0) (𝓝 (jump N 0 v p)) := by
  by_cases hx : p.1 = p.2
  · simp only [jump,hx,sub_self,sq,mul_zero]
    exact tendsto_const_nhds
  have ht : Tendsto (fun a:ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha := Real.continuousAt_const_rpow (b := 0-(N:ℝ)) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  exact (((ha.tendsto.comp (ht.sub_const (N:ℝ))).mul_const _).mul_const _).mul_const _

lemma jumpConv (hv : Measurable v) (hi : Integrable (jump N 0 v) (dv N))
    (he : ∀ᶠ a:ℝ in 𝓝[>] 0, Integrable (jump N a v) (dv N)) :
    Tendsto (fun a=>∫ p,jump N a v p ∂dv N) (𝓝[>] 0) (𝓝 (∫ p,jump N 0 v p ∂dv N)) := by
  obtain ⟨b,hb,hb'⟩ := (he.and self_mem_nhdsWithin).exists
  have bp : (0:ℝ) < b := hb'
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun a => (jumpMeas hv).aestronglyMeasurable) ?_ (hi.add hb)
    (.of_forall (jumpLim N v))
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds bp).filter_mono nhdsWithin_le_nhds]
    with a ha hab
  have ap : 0<a := ha
  refine .of_forall fun p => ?_
  rw [Real.norm_of_nonneg (jumpNN p), Pi.add_apply]
  by_cases hx : p.1=p.2
  · simp [jump,hx]
  have hx' := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have mono {r s : ℝ} (h : ‖p.1-p.2‖^(r-(N:ℝ)) ≤ ‖p.1-p.2‖^(s-(N:ℝ))) :
      jump N r v p ≤ jump N s v p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (potNN _)) (potNN _)) (sq_nonneg _)
  rcases le_total ‖p.1-p.2‖ 1 with h|h
  · apply le_trans _ (le_add_of_nonneg_right (jumpNN _))
    exact mono (Real.rpow_le_rpow_of_exponent_ge hx' h (by linarith))
  apply le_trans _ (le_add_of_nonneg_left (jumpNN _))
  exact mono (Real.rpow_le_rpow_of_exponent_le h (by linarith))

lemma jumpFinite (hv : Measurable v)
    (he : ∀ᶠ a:ℝ in 𝓝[>] 0, Integrable (jump N a v) (dv N)) {L : ℝ}
    (ht : Tendsto (fun a=>∫ p,jump N a v p ∂dv N) (𝓝[>] 0) (𝓝 L)) :
    Integrable (jump N 0 v) (dv N) := by
  obtain ⟨a,_,ha,ta⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have ta' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ta,.of_forall ha⟩
  let F (i : ℕ) (p : Space N × Space N) := ENNReal.ofReal (jump N (a i) v p)
  have hm i : AEMeasurable (F i) (dv N) := (jumpMeas hv).aemeasurable.ennreal_ofReal
  refine ⟨(jumpMeas hv).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (.of_forall fun p => jumpNN p)).mpr ?_⟩
  have e : (∫⁻ p, ENNReal.ofReal (jump N 0 v p) ∂dv N) =
      ∫⁻ p, liminf (fun i=>F i p) atTop ∂dv N := by
    apply lintegral_congr_ae
    exact .of_forall fun p => (ENNReal.tendsto_ofReal ((jumpLim N v p).comp ta')).liminf_eq.symm
  rw [e]
  apply (lintegral_liminf_le' (u:=atTop) hm).trans_lt
  have tl : Tendsto (fun i => ∫⁻ p,F i p ∂dv N) atTop (𝓝 (ENNReal.ofReal L)) := by
    apply (ENNReal.tendsto_ofReal (ht.comp ta')).congr'
    filter_upwards [ta'.eventually he] with i hi
    exact ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p => jumpNN p)
  rw [tl.liminf_eq]
  exact ENNReal.ofReal_lt_top
end TF44

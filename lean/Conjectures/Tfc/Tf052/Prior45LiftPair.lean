import Conjectures.Tfc.Tf052.Prior45LiftPairEvent
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology

lemma liftMoment {N : ℕ} {m : ℝ} (hm : 0 < m) {f : Profile N} {g : ℕ → Profile N}
    (hf : DensityClass N m f) (hg : ∀ i, MemLp (g i) (ENNReal.ofReal m) (lebesgue N))
    (hle : ∀ i, localLq m (g i) ≤ 1)
    (ha : ∀ᵐ x ∂lebesgue N, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    Tendsto (fun i => localLq m (g i)) atTop (𝓝 1) := by
  have hI {u : Profile N} (hu : MemLp u (ENNReal.ofReal m) (lebesgue N)) :
      Integrable (fun x => |u x|^m) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hm.le] using
      hu.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  let F i x := min (|g i x|^m) (|f x|^m)
  have hf' := hI hf.memLp_m
  have hi (i) : Integrable (F i) (lebesgue N) := (hI (hg i)).inf hf'
  have ht : Tendsto (fun i => ∫ x, F i x ∂lebesgue N) atTop (𝓝 (localLq m f)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |f x|^m)
      (fun i => (hi i).aestronglyMeasurable) hf'
    · intro i
      filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ F i x by unfold F; positivity)]
      exact min_le_right _ _
    · filter_upwards [ha] with x hx
      simpa only [min_self] using! (hx.abs.rpow (tendsto_const_nhds (x:=m))
        (Or.inr hm)).min (tendsto_const_nhds (x:=|f x|^m))
  rw [hf.moment_m] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun i => integral_mono (hi i) (hI (hg i)) (fun x => min_le_left _ _)) hle

lemma liftMassNonneg {N : ℕ} (f : Profile N) : 0 ≤ massL2 f :=
  integral_nonneg fun _ => sq_nonneg _

theorem gaugeNear {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) (_hp2 : p < 2)
    {f : Profile N} (hf : DensityClass N (2 / p) f) (hr : CenteredRadial f) {r : ℝ} (hr0 : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : ℝ), 0 < α → α < (N : ℝ) → α < (N : ℝ) * (p-1) →
      ∀ g : Profile N, NonnegativeAE g → MemLp g (ENNReal.ofReal (2/p)) (lebesgue N) →
      MemLp g 2 (lebesgue N) → 0 < rieszDensityEnergy N α g → localLq (2/p) g ≤ 1 →
      massL2 g ≤ 1 → 1 - δ ≤ l2Pairing g f → 1 - r < l2Pairing (densityGauge p α g) f := by
  by_contra! hn
  let e i := 1 / ((i:ℕ) + 1 : ℝ)
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a _ _ _ g hg hm hg2 _ hmq hmq2 hpair hbad using fun i => hn (e i) (by unfold e; positivity)
  have h1 (i) := liftSub hf.memLp_two (hg2 i)
  have hc (i) := liftMassNonneg (g i-f)
  have t2 : Tendsto (fun i=>massL2 (g i)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (te.const_mul 2)
    rw [mul_zero,sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun i => by dsimp; linarith only [h1 i,hc i,hf.moment_two,hpair i]) hmq2
  have t0 : Tendsto (fun i=>massL2 (g i - f)) atTop (𝓝 0) := by
    have h := te.const_mul 2
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hc
      (fun i => by dsimp; linarith only [h1 i,hmq2 i,hf.moment_two,hpair i])
  have ht := ENNReal.tendsto_ofReal t0.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at ht
  have tt : Tendsto (fun i => eLpNorm (g i - f) 2 (lebesgue N)) atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    let H := (hg2 i).sub hf.memLp_two
    have eq : massL2 (g i - f) = ‖H.toLp _‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [H.coeFn_toLp] with x hx
      rw [Real.inner_apply,hx,sq_abs,sq]
    dsimp only
    rw [eq,Real.sqrt_sq (norm_nonneg _),← Lp.eNorm_toLp H]
    exact ofReal_norm _
  obtain ⟨σ,hs,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ENNReal) ≠ 0) tt).exists_seq_tendsto_ae
  have tm := liftMoment (g:=g ∘ σ) (by positivity : 0 < 2/p) hf (fun i=>hm (σ i)) (fun i=>hmq (σ i)) ha
  have hd := gaugeEventual hN hp hf hr (a:=a ∘ σ) (B:=1-r/2) (b:=1-r) (by linarith)
    tm (t2.comp hs.tendsto_atTop) (by
      filter_upwards [(te.comp hs.tendsto_atTop).eventually (gt_mem_nhds (show 0 < r/2 by linarith))] with i hi
      exact ⟨hg _,hg2 _,sub_le_sub_left hi.le _ |>.trans (hpair _)⟩)
  obtain ⟨i,hi⟩ := hd.exists
  exact (hbad (σ i)).not_gt hi
end TF45

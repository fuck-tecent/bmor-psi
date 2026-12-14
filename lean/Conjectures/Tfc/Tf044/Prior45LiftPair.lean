import Conjectures.Tfc.Tf039.CriticalProfileDensityGauge
import Conjectures.Tfc.Tf039.CriticalProfileConcentration

-- Adapted from Goldbach Proofs Tf045.LiftPairBasic (Apache-2.0).
section Prior45LiftPairBasic
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology
variable {N : ℕ} {p α : ℝ} {f g : Profile N}

lemma liftSub (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (g-f) = massL2 g + massL2 f - 2*l2Pairing g f := by
  rw [massL2_sub_eq_error_pairing hg hf]
  have hgf : Integrable (fun x => g x * f x) (lebesgue N) := hg.integrable_mul hf
  have hff : Integrable (fun x => f x * f x) (lebesgue N) := hf.integrable_mul hf
  have e : l2Pairing (g-f) f = l2Pairing g f - massL2 f := by
    simp only [l2Pairing,Pi.sub_apply,sub_mul,integral_sub hgf hff,massL2,pow_two,abs_mul_abs_self]
  rw [e]; ring

lemma liftPairCS (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    |l2Pairing g f| ≤ Real.sqrt (massL2 g)*Real.sqrt (massL2 f) := by
  simpa only [Real.sqrt_eq_rpow,l2Pairing,crossCorrelation,sub_zero] using
    crossCorrelation_abs_le hg hf (0:Space N)

lemma liftDilate (hN : 1 ≤ N) (hf : MemLp f 2 (lebesgue N)) (hr : CenteredRadial f)
    (hm : massL2 f = 1) {d : ℝ} (hd : 0<d) :
    massL2 (dilate d f - f) ≤ |d^N - 1| := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨u,hu,hn,he⟩ := hr
  have hm' := memLp_dilate hf hd
  rw [liftSub hf hm',massL2_dilate f hd,hm,mul_one]
  have hz : ∀ᵐ x ∂lebesgue N, 0 ≤ f x ∧ 0 ≤ dilate d f x ∧
      (1 ≤ d → f x ≤ dilate d f x) ∧ (d ≤ 1 → dilate d f x ≤ f x) := by
    have he' := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (inv_ne_zero hd.ne')).ae he
    filter_upwards [he,he',(volume : Measure (Space N)).ae_ne 0] with x hx hy h0
    have h1 := norm_pos_iff.mpr h0
    have h2 := smul_ne_zero (inv_ne_zero hd.ne') h0
    change f (d⁻¹ • x) = OriginalRearrangement.radialRepresentative u (d⁻¹ • x) at hy
    simp only [dilate,hx,hy,OriginalRearrangement.radialRepresentative,ite_eq_right h0,
      ite_eq_right h2,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    have h3 := mul_pos (inv_pos.mpr hd) h1
    exact ⟨hn _ h1,hn _ h3,fun h=>hu h3 h1 (mul_le_of_le_one_left h1.le (inv_le_one_of_one_le₀ h)),
      fun h=>hu h1 h3 (le_mul_of_one_le_left h1.le ((one_le_inv₀ hd).mpr h))⟩
  have hgf : Integrable (fun x=>dilate d f x * f x) (lebesgue N) := hm'.integrable_mul hf
  rcases le_total 1 d with h|h
  · have hl : massL2 f ≤ l2Pairing (dilate d f) f := by
      simp only [massL2,pow_two,abs_mul_abs_self]
      apply integral_mono_ae (hf.integrable_mul hf) hgf
      filter_upwards [hz] with x e using mul_le_mul_of_nonneg_right (e.2.2.1 h) e.1
    linarith only [hl,hm, le_abs_self (d^N-1)]
  · have hl : massL2 (dilate d f) ≤ l2Pairing (dilate d f) f := by
      simp only [massL2,pow_two,abs_mul_abs_self]
      apply integral_mono_ae (hm'.integrable_mul hm') hgf
      filter_upwards [hz] with x e using mul_le_mul_of_nonneg_left (e.2.2.2 h) e.2.1
    rw [massL2_dilate f hd,hm,mul_one] at hl
    linarith only [hl,neg_le_abs (d^N-1)]

lemma liftFormula (hp : 0<p) (hg : NonnegativeAE g) {A d : ℝ}
    (hA : A=normalizingAmplitude (zeroParameters N p (2*p) α) (densityRoot p g))
    (hd : d=normalizingRadius (zeroParameters N p (2*p) α) (densityRoot p g))
    (hd' : 0<d) (hA' : 0<A) :
    l2Pairing (densityGauge p α g) f = A^p * ((d⁻¹)^N * l2Pairing g (dilate d f)) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hd'.ne').ae
    (densityRoot_density_ae hp hg)
  have he : (d⁻¹)^N * l2Pairing g (dilate d f) =
      ∫ x, g (d • x) * f x ∂lebesgue N := by
    simpa only [inv_inv,finrank_euclideanSpace_fin,l2Pairing,lebesgue,dilate,inv_smul_smul₀ hd'.ne',smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
        (fun x => g x * dilate d f x) (inv_pos.mpr hd').le).symm
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  change |normalizingAmplitude (zeroParameters N p (2*p) α) (densityRoot p g) *
    densityRoot p g ((normalizingRadius (zeroParameters N p (2*p) α) (densityRoot p g))⁻¹⁻¹ • x)|^p *
    f x = A^p*(g (d • x)*f x)
  change |densityRoot p g (d • x)|^p = g (d • x) at hx
  rw [←hA,←hd,inv_inv,abs_mul,abs_of_pos hA',Real.mul_rpow hA'.le (abs_nonneg _),hx,mul_assoc]
end TF45
end
end Prior45LiftPairBasic

-- Adapted from Goldbach Proofs Tf045.LiftPairEvent (Apache-2.0).
section Prior45LiftPairEvent
noncomputable section
namespace TF45
open MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology

theorem gaugeEventual {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) {f : Profile N}
    (hf : DensityClass N (2 / p) f) (hr : CenteredRadial f) {b B : ℝ} (hb : b<B)
    {a : ℕ→ℝ} {g : ℕ→Profile N}
    (tg : Tendsto (fun i => localLq (2/p) (g i)) atTop (𝓝 1))
    (tg' : Tendsto (fun i=>massL2 (g i)) atTop (𝓝 1))
    (he : ∀ᶠ i in atTop, NonnegativeAE (g i) ∧ MemLp (g i) 2 (lebesgue N) ∧ B ≤ l2Pairing (g i) f) :
    ∀ᶠ i in atTop, b < l2Pairing (densityGauge p (a i) (g i)) f := by
  let A i := (localLq (2/p) (g i)/massL2 (g i))^((2*p-2)⁻¹)
  let d i := (A i^2 * localLq (2/p) (g i))^((N:ℝ)⁻¹)
  have ta : Tendsto A atTop (𝓝 1) := by
    simpa [A] using (tg.div tg' one_ne_zero).rpow
      (tendsto_const_nhds (x:=(2*p-2)⁻¹)) (Or.inl (by norm_num))
  have td : Tendsto d atTop (𝓝 1) := by
    simpa [d] using ((ta.pow 2).mul tg).rpow
      (tendsto_const_nhds (x:=(N:ℝ)⁻¹)) (Or.inl (by norm_num))
  have t1 : Tendsto (fun i => (A i)^p * (((d i)⁻¹)^N *
      (B - Real.sqrt (massL2 (g i)) * Real.sqrt |(d i)^N-1|))) atTop (𝓝 B) := by
    simpa using (ta.rpow (tendsto_const_nhds (x:=p)) (Or.inl one_ne_zero)).mul
      (((td.inv₀ one_ne_zero).pow N).mul ((tendsto_const_nhds (x:=B)).sub
        (tg'.sqrt.mul (((td.pow N).sub (tendsto_const_nhds (x:=(1:ℝ)))).abs.sqrt))))
  have hp0 : 0<p := by linarith
  filter_upwards [t1.eventually (lt_mem_nhds hb),he,ta.eventually (lt_mem_nhds zero_lt_one),
    td.eventually (lt_mem_nhds zero_lt_one)] with i hi hi' hA hd
  obtain ⟨hg,hg2,hB⟩ := hi'
  have eA : A i = normalizingAmplitude (zeroParameters N p (2*p) (a i)) (densityRoot p (g i)) := by
    change A i = (massL2 (densityRoot p (g i)) / localLq (2*p) (densityRoot p (g i)))^((2*p-2)⁻¹)
    rw [partial_root_massL2 hp0 hg,partial_root_localLq hp0 hg]
  have ed : d i = normalizingRadius (zeroParameters N p (2*p) (a i)) (densityRoot p (g i)) := by
    unfold normalizingRadius
    rw [← eA]
    change d i = (A i^2 * massL2 (densityRoot p (g i)))^((N:ℝ)⁻¹)
    rw [partial_root_massL2 hp0 hg]
  rw [liftFormula hp0 hg eA ed hd hA]
  refine lt_of_lt_of_le hi (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (inv_nonneg.mpr hd.le) N)) (Real.rpow_nonneg hA.le _))
  have hm := memLp_dilate hf.memLp_two hd
  have hu := liftPairCS (hm.sub hf.memLp_two) hg2
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (liftDilate hN hf.memLp_two hr hf.moment_two hd)) (Real.sqrt_nonneg (massL2 (g i)))
  have e : l2Pairing (g i) (dilate (d i) f-f) = l2Pairing (g i) (dilate (d i) f) - l2Pairing (g i) f := by
    simp only [l2Pairing,Pi.sub_apply,mul_sub]
    exact integral_sub (hg2.integrable_mul hm) (hg2.integrable_mul hf.memLp_two)
  rw [e] at hu
  linarith only [hB, (abs_le.mp hu).1,hh]
end TF45
end
end Prior45LiftPairEvent

-- Adapted from Goldbach Proofs Tf045.LiftPair (Apache-2.0).
section Prior45LiftPair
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
end
end Prior45LiftPair

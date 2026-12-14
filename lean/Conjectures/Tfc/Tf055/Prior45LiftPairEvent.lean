import Conjectures.Tfc.Tf039.CriticalProfileDensityGauge
import Conjectures.Tfc.Tf039.CriticalProfileConcentration
import Conjectures.Tfc.Tf039.CriticalProfileCenteredSequence
import Conjectures.Tfc.Tf039.CriticalProfileTranslationLoss

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.LiftPairBasic (Apache-2.0).
section UnitConjecturesTfcTf045LiftPairBasic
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
end UnitConjecturesTfcTf045LiftPairBasic

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.LiftPairEvent (Apache-2.0).
section UnitConjecturesTfcTf045LiftPairEvent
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
end UnitConjecturesTfcTf045LiftPairEvent

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.LiftRearrPolar (Apache-2.0).
section UnitConjecturesTfcTf045LiftRearrPolar
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open TfcTf000.HalfspacePolarization TfcTf000.OriginalRearrangement
open TfcTf000.PolarizationOrbit
open scoped Topology ENNReal InnerProductSpace

namespace TF45
variable {N : ℕ} {f g : Profile N}

set_option maxHeartbeats 1000000 in
private lemma inward_pair (hn : 1 ≤ N) (hf : MemLp f 2 (lebesgue N))
    (hr : CenteredRadial f) (hg : MemLp g 2 (lebesgue N))
    {e : Space N} (he : ‖e‖ = 1) {t : ℝ} (ht : t ≤ 0)
    (hp : MemLp (polarize e t g) 2 (lebesgue N)) :
    l2Pairing g f ≤ l2Pairing (polarize e t g) f := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let R := reflection e t
  let P := polarize e t g
  have hR := reflection_measurePreserving e t
  have hpos (u : Profile N) (hu : MemLp u 2 (lebesgue N)) :
      Integrable (fun x => u x*f x + u (R x)*f (R x)) (lebesgue N) ∧
      (∫ x, u x*f x + u (R x)*f (R x) ∂lebesgue N) = 2*l2Pairing u f := by
    have h : Integrable (fun x => u x*f x) (lebesgue N) := hu.integrable_mul hf
    have k : Integrable (fun x => u (R x)*f (R x)) (lebesgue N) :=
      by simpa only [Function.comp_def, R] using hR.integrable_comp_of_integrable (g:=fun x=>u x*f x) h
    refine ⟨h.add k,?_⟩
    have heq : (∫ x, u (R x)*f (R x) ∂lebesgue N) = l2Pairing u f :=
      hR.integral_comp (reflection_measurableEmbedding e t) (fun x => u x*f x)
    rw [integral_add h k,heq,two_mul]
    rfl
  obtain ⟨ig,eg⟩ := hpos g hg
  obtain ⟨ip,ep⟩ := hpos P hp
  suffices ∀ᵐ x ∂lebesgue N, g x*f x + g (R x)*f (R x) ≤ P x*f x + P (R x)*f (R x) by
    have hh := integral_mono_ae ig ip this
    rw [eg,ep] at hh
    exact le_of_mul_le_mul_left hh two_pos
  obtain ⟨U,hU,_,hu⟩ := hr
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0:Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hv : ∀ᵐ x ∂lebesgue N, x≠0 ∧ f x = U ‖x‖ := by
    filter_upwards [hu,hne] with x hx h
    exact ⟨h,by simpa only [radialRepresentative,ite_eq_right h] using hx⟩
  have step (x : Space N) (hx : x≠0 ∧ f x = U ‖x‖)
      (hy : R x ≠ 0 ∧ f (R x)=U ‖R x‖) (hz : t ≤ ⟪e,x⟫_ℝ) :
      g x*f x + g (R x)*f (R x) ≤ P x*f x + P (R x)*f (R x) := by
    have hxy : f (R x) ≤ f x := by
      rw [hx.2,hy.2]
      exact hU (norm_pos_iff.mpr hx.1) (norm_pos_iff.mpr hy.1)
        (inward_reflection_norm_le he ht hz)
    unfold P R
    rw [polarize_of_height_ge he hz,polarize_reflection_of_height_ge he hz]
    rcases le_total (g x) (g (reflection e t x)) with h|h
    · rw [max_eq_right h,min_eq_left h]
      unfold R at hxy
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy)]
    · rw [max_eq_left h,min_eq_right h]
  filter_upwards [hv,hR.quasiMeasurePreserving.ae hv] with x hx hy
  rcases le_total t ⟪e,x⟫_ℝ with h|h
  · exact step x hx hy h
  · have eq : R (R x) = x := reflection_involutive e t x
    have hr' : t ≤ ⟪e,R x⟫_ℝ := by unfold R; rw [reflection_height he]; linarith
    have h' := step (R x) hy (by rw [eq]; exact hx) hr'
    rw [eq,add_comm,add_comm (P (R x)*_)] at h'
    exact h'

private lemma word_pair (hn : 1 ≤ N) (hf : MemLp f 2 (lebesgue N))
    (hr : CenteredRadial f) {K : NNReal} {B R : ℝ} (hg : LipschitzWith K g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ B) (hs : ∀ x, R < ‖x‖ → g x = 0)
    {u : Profile N} (h : FiniteInwardPolarization g u) : l2Pairing g f ≤ l2Pairing u f := by
  have hmem {v : Profile N} (hv : FiniteInwardPolarization g v) : MemLp v 2 (lebesgue N) := by
    obtain ⟨hc,_,he⟩ := hv.test_class hg hb hs
    exact compact_test_memLp hc.continuous he 2
  induction h with
  | refl => exact le_rfl
  | @step u hu e t he ht ih =>
    exact ih.trans (inward_pair hn hf hr (hmem hu) he ht
      (hmem (FiniteInwardPolarization.step hu e t he ht)))

lemma pairBounded (hf : MemLp f 2 (lebesgue N)) {B R : ℝ} {v : ℕ → Profile N}
    (hc : ∀ i, AEStronglyMeasurable (v i) (lebesgue N))
    (hb : ∀ i x, 0 ≤ v i x ∧ v i x ≤ B)
    (hs : ∀ i x, R < ‖x‖ → v i x=0)
    (ht : ∀ᵐ x ∂lebesgue N, Tendsto (fun i => v i x) atTop (𝓝 (g x))) :
    Tendsto (fun i => l2Pairing (v i) f) atTop (𝓝 (l2Pairing g f)) := by
  let S := Metric.closedBall (0:Space N) R
  let u := S.indicator (fun _ => B)
  have hB := ((hb 0 0).1).trans (hb 0 0).2
  have hu : MemLp u 2 (lebesgue N) := by
    unfold lebesgue
    exact memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet B
      (Or.inr (isCompact_closedBall (0:Space N) R).measure_lt_top.ne)
  have he : Integrable (fun x => u x * f x) (lebesgue N) := hu.integrable_mul hf
  unfold l2Pairing
  refine tendsto_integral_of_dominated_convergence (fun x => ‖u x * f x‖)
    (fun i => (hc i).mul hf.aestronglyMeasurable) he.norm ?_ ?_
  · intro i
    apply Eventually.of_forall
    intro x
    rw [norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : x∈S
    · rw [show u x=B from indicator_of_mem hx _,Real.norm_of_nonneg hB,
        Real.norm_of_nonneg (hb i x).1]
      exact (hb i x).2
    · have h : R < ‖x‖ := by simpa only [S,Metric.mem_closedBall,dist_zero_right,not_le] using hx
      rw [hs i x h,norm_zero]
      exact norm_nonneg _
  · filter_upwards [ht] with x hx using hx.mul_const _

lemma testSchwarzPair (hn : 1 ≤ N) (hf : MemLp f 2 (lebesgue N))
    (hr : CenteredRadial f) {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hg : LipschitzWith K g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ B) (hs : ∀ x, R < ‖x‖ → g x = 0) :
    l2Pairing g f ≤ l2Pairing (schwarzRearrangement g) f := by
  obtain ⟨v,_,_,_,_,eq,u,hu,ht⟩ :=
    exists_schwarz_finite_inward_uniform_limit hn hR hg hb hs
  have hd i := (hu i).test_class hg hb hs
  have hl := pairBounded (g:=v) hf
    (fun i => (hd i).1.continuous.aestronglyMeasurable)
    (fun i => (hd i).2.1) (fun i => (hd i).2.2)
    (.of_forall fun x => ht.tendsto_at x)
  have hh : l2Pairing g f ≤ l2Pairing v f :=
    ge_of_tendsto hl (.of_forall fun i => word_pair hn hf hr hg hb hs (hu i))
  exact hh.trans_eq (integral_congr_ae (eq.mul EventuallyEq.rfl))

end TF45
end
end UnitConjecturesTfcTf045LiftRearrPolar

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.LiftTest (Apache-2.0).
section UnitConjecturesTfcTf045LiftTest
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open TfcTf000.HalfspacePolarization TfcTf000.OriginalRearrangement
open scoped Topology ENNReal InnerProductSpace

namespace TF45

-- Adapted from Goldbach Proofs Tf039.CriticalProfileBoundedDCT and
-- CriticalProfileFullTests (Apache-2.0), tracking a prescribed pairing as well.
theorem boundedPairTrial {N : ℕ} (hN : 1 ≤ N) {u : Profile N} (hu : MemLp u 2 (lebesgue N))
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {f : Profile N} {B R : ℝ}
    (hR : 0 ≤ R) (hB0 : 0 ≤ B) (hm : AEStronglyMeasurable f (lebesgue N))
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ B) ∧
      (∀ j x, R + 2 < ‖x‖ → g j x = 0) ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun j => localLq r (g j)) atTop (𝓝 (localLq r f))) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop (𝓝 (rieszDensityEnergy N alpha f)) ∧
      Tendsto (fun j => l2Pairing (g j) u) atTop (𝓝 (l2Pairing f u)) := by
  obtain ⟨g, hgLip, hgB, hgSupport, hgAE⟩ :=
    exists_bounded_compact_lipschitz_tests hR hB0 hm hB hsupport
  have hgMeas (j : ℕ) : AEStronglyMeasurable (g j) (lebesgue N) :=
    (hgLip j).choose_spec.continuous.aestronglyMeasurable
  have hpower (r : ℝ) (hr : 0 < r) :=
    bounded_ae_power_tendsto hr hB0 hgMeas hgB hgSupport hgAE
  have hmass : Tendsto (fun j => massL2 (g j)) atTop (𝓝 (massL2 f)) := by
    simpa only [localLq, massL2, absPow, Real.rpow_two] using hpower 2 (by norm_num)
  exact ⟨g, hgLip, hgB, hgSupport, hpower, hmass,
    bounded_ae_rieszDensityEnergy_tendsto hN ha haN hB0 hgMeas hgB hgSupport hgAE,
    pairBounded hu hgMeas hgB hgSupport hgAE⟩

theorem pairTrial {N : ℕ} (hN : 1 ≤ N) {u : Profile N} (hu : MemLp u 2 (lebesgue N))
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    ∃ g : ℕ → Profile N, (∀ j, ∃ K : NNReal, LipschitzWith K (g j)) ∧
      (∀ j x, 0 ≤ g j x ∧ g j x ≤ (j : ℝ) + 1) ∧
      (∀ (j : ℕ) (x : Space N), (j : ℝ) + 3 < ‖x‖ → g j x = 0) ∧
      Tendsto (fun j => localLq (2 / p) (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => massL2 (g j)) atTop (𝓝 (1 : ℝ)) ∧
      Tendsto (fun j => rieszDensityEnergy N alpha (g j)) atTop
        (𝓝 (rieszDensityEnergy N alpha rho)) ∧
      Tendsto (fun j => l2Pairing (g j) u) atTop (𝓝 (l2Pairing rho u)) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 0 < 2 / p := div_pos two_pos hp0
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hE : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have he (j : ℕ) : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have happrox (j : ℕ) : ∃ f : Profile N, ∃ K : NNReal,
      LipschitzWith K f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ (j : ℝ) + 1) ∧
      (∀ x, (j : ℝ) + 3 < ‖x‖ → f x = 0) ∧
      |localLq (2 / p) f - localLq (2 / p) (densityTruncation rho j)| ≤ epsilon j ∧
      |massL2 f - massL2 (densityTruncation rho j)| ≤ epsilon j ∧
      |rieszDensityEnergy N alpha f - rieszDensityEnergy N alpha (densityTruncation rho j)| ≤
        epsilon j ∧
      |l2Pairing f u - l2Pairing (densityTruncation rho j) u| ≤ epsilon j := by
    obtain ⟨g, hgLip, hgB, hgR, hpower, hmass, henergy, hpair⟩ :=
      boundedPairTrial hN hu ha haN
        (by positivity : 0 ≤ (j : ℝ) + 1) (by positivity : 0 ≤ (j : ℝ) + 1)
        (densityTruncation_measurable hrho.memLp_two.aestronglyMeasurable j)
        (densityTruncation_bounds rho j) (densityTruncation_zero_exterior rho j)
    have hA : ∀ᶠ k in atTop,
        dist (localLq (2 / p) (g k)) (localLq (2 / p) (densityTruncation rho j)) < epsilon j :=
      (hpower (2 / p) hm).eventually (Metric.ball_mem_nhds _ (he j))
    have hB : ∀ᶠ k in atTop, dist (massL2 (g k)) (massL2 (densityTruncation rho j)) < epsilon j :=
      hmass.eventually (Metric.ball_mem_nhds _ (he j))
    have hD : ∀ᶠ k in atTop,
        dist (rieszDensityEnergy N alpha (g k))
          (rieszDensityEnergy N alpha (densityTruncation rho j)) < epsilon j :=
      henergy.eventually (Metric.ball_mem_nhds _ (he j))
    have hP : ∀ᶠ k in atTop, dist (l2Pairing (g k) u) (l2Pairing (densityTruncation rho j) u) < epsilon j :=
      hpair.eventually (Metric.ball_mem_nhds _ (he j))
    obtain ⟨k, hkA, hkB, hkD,hkP⟩ := (hA.and (hB.and (hD.and hP))).exists
    obtain ⟨K, hK⟩ := hgLip k
    refine ⟨g k, K, hK, hgB k, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      apply hgR k x
      linarith
    · simpa only [Real.dist_eq] using hkA.le
    · simpa only [Real.dist_eq] using hkB.le
    · simpa only [Real.dist_eq] using hkD.le
    · simpa only [Real.dist_eq] using hkP.le
  choose g K hgLip hgB hgR hgA hgM hgD hgP using happrox
  obtain ⟨hTrA, hTrM, hTrD⟩ := hrho.densityTruncation_moments_energy hN hp ha haN hac
  have hEA : Tendsto (fun j => localLq (2 / p) (g j) -
      localLq (2 / p) (densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgA j) hE
  have hEM : Tendsto (fun j => massL2 (g j) - massL2 (densityTruncation rho j))
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgM j) hE
  have hED : Tendsto (fun j => rieszDensityEnergy N alpha (g j) -
      rieszDensityEnergy N alpha (densityTruncation rho j)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgD j) hE
  have hEP : Tendsto (fun j => l2Pairing (g j) u - l2Pairing (densityTruncation rho j) u)
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hgP j) hE
  have hTrP : Tendsto (fun j => l2Pairing (densityTruncation rho j) u)
      atTop (𝓝 (l2Pairing rho u)) := by
    have hI : Integrable (fun x => rho x*u x) (lebesgue N) := hrho.memLp_two.integrable_mul hu
    unfold l2Pairing
    refine tendsto_integral_of_dominated_convergence (fun x => ‖rho x*u x‖)
      (fun j => (densityTruncation_measurable hrho.memLp_two.aestronglyMeasurable j).mul
        hu.aestronglyMeasurable) hI.norm ?_ ?_
    · intro j
      filter_upwards [hrho.nonnegative] with x hx
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hx,Real.norm_of_nonneg (densityTruncation_bounds rho j x).1]
      exact mul_le_mul_of_nonneg_right (densityTruncation_le hx j) (norm_nonneg _)
    · filter_upwards [hrho.nonnegative] with x hx using (densityTruncation_point_tendsto hx).mul_const _
  refine ⟨g, (fun j => ⟨K j, hgLip j⟩), hgB, hgR, ?_, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using hEA.add hTrA
  · simpa only [sub_add_cancel, zero_add] using hEM.add hTrM
  · simpa only [sub_add_cancel, zero_add] using hED.add hTrD
  · simpa only [sub_add_cancel, zero_add] using hEP.add hTrP


end TF45
end
end UnitConjecturesTfcTf045LiftTest

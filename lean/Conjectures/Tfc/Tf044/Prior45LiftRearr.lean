import Conjectures.Tfc.Tf039.CriticalProfileCenteredSequence
import Conjectures.Tfc.Tf039.CriticalProfileTranslationLoss
import Conjectures.Tfc.Tf044.Prior45LiftPair

-- Adapted from Goldbach Proofs Tf045.LiftRearrPolar (Apache-2.0).
section Prior45LiftRearrPolar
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
end Prior45LiftRearrPolar

-- Adapted from Goldbach Proofs Tf045.LiftTest (Apache-2.0).
section Prior45LiftTest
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
end Prior45LiftTest

-- Adapted from Goldbach Proofs Tf045.LiftRearr (Apache-2.0).
section Prior45LiftRearr
-- Adapted from Goldbach Proofs Tf039.CriticalProfileCenteredSequence
-- (Apache-2.0), keeping the trials inside an open pairing constraint.
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45
theorem centeredImprovement {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (_hp2 : p < 2) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {f rho : Profile N} (hf : DensityClass N (2/p) f)
    (hr : CenteredRadial f)
    (hrho : DensityClass N (2 / p) rho) {b : ℝ} (hb : b < l2Pairing rho f)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ tau : Profile N, DensityClass N (2 / p) tau ∧ CenteredRadial tau ∧ b < l2Pairing tau f ∧
      rieszDensityEnergy N alpha rho - epsilon < rieszDensityEnergy N alpha tau := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm : 0 < 2 / p := div_pos two_pos hp0
  have hErho := hrho.rieszDensityEnergy_pos hN hp ha haN hac
  obtain ⟨g, hgLip, hgB, hgR, hgAm, hgMass, hgEnergy,hgPair⟩ :=
    pairTrial hN hf.memLp_two hp ha haN hac hrho
  have hgMem (j : ℕ) (e : ENNReal) : MemLp (g j) e (lebesgue N) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact compact_test_memLp hK.continuous (hgR j) e
  let r : ℕ → Profile N := fun j => OriginalRearrangement.schwarzRearrangement (N := N) (g j)
  have hrepr (j : ℕ) : OriginalRearrangement.IsSymmetricDecreasingRearrangement (g j) (r j) :=
    schwarzRearrangement_spec_of_nonnegative_memLp_two hN (hgMem j 2)
      (Eventually.of_forall fun x => (hgB j x).1)
  have hrM (j : ℕ) : MemLp (r j) (ENNReal.ofReal (2 / p)) (lebesgue N) :=
    (hrepr j).memLp hm (hgMem j _)
  have hrTwo (j : ℕ) : MemLp (r j) 2 (lebesgue N) := by
    have h := (hrepr j).memLp (by norm_num : (0 : ℝ) < 2)
      (hgMem j (ENNReal.ofReal (2 : ℝ)))
    simpa only [ENNReal.ofReal_ofNat] using h
  have hAm (j : ℕ) : localLq (2 / p) (r j) = localLq (2 / p) (g j) :=
    (hrepr j).localLq_eq hm (hgMem j _)
  have hMass (j : ℕ) : massL2 (r j) = massL2 (g j) := by
    have h := (hrepr j).localLq_eq (by norm_num : (0 : ℝ) < 2)
      (hgMem j (ENNReal.ofReal (2 : ℝ)))
    simpa only [localLq, absPow, Real.rpow_two, massL2] using h
  have hComparison (j : ℕ) : rieszDensityEnergy N alpha (g j) ≤ rieszDensityEnergy N alpha (r j) := by
    obtain ⟨K, hK⟩ := hgLip j
    exact (compact_test_schwarz_riesz_data hN ha haN
      (by positivity : 0 ≤ (j : ℝ) + 3) hK (hgB j) (hgR j)).2
  let denominator : ℕ → ℝ := fun j =>
    AlphaZero.criticalTrialDenominator N p (localLq (2 / p) (g j)) (massL2 (g j)) alpha
  have hdenominator : Tendsto denominator atTop (𝓝 (1 : ℝ)) := by
    have hA := hgAm.rpow_const (p := p * alpha / ((N : ℝ) * (p - 1))) (Or.inl one_ne_zero)
    have hB := hgMass.rpow_const (p := 1 - alpha / ((N : ℝ) * (p - 1))) (Or.inl one_ne_zero)
    simpa only [denominator, AlphaZero.criticalTrialDenominator, Real.one_rpow, one_mul] using hA.mul hB
  have hquotient : Tendsto (fun j => rieszDensityEnergy N alpha (g j) / denominator j)
      atTop (𝓝 (rieszDensityEnergy N alpha rho)) := by
    convert hgEnergy.div hdenominator one_ne_zero using 1
    simp only [div_one]
  have hpositive : ∀ᶠ j in atTop, 0 < rieszDensityEnergy N alpha (g j) :=
    hgEnergy.eventually (lt_mem_nhds hErho)
  have hclose : ∀ᶠ j in atTop, rieszDensityEnergy N alpha rho - epsilon <
      rieszDensityEnergy N alpha (g j) / denominator j :=
    hquotient.eventually (lt_mem_nhds (sub_lt_self _ hepsilon))
  obtain ⟨B,hbB,hBg⟩ := exists_between hb
  have hrA : Tendsto (fun j => localLq (2/p) (r j)) atTop (𝓝 1) :=
    hgAm.congr (fun j => (hAm j).symm)
  have hrB : Tendsto (fun j => massL2 (r j)) atTop (𝓝 1) :=
    hgMass.congr (fun j => (hMass j).symm)
  have hpairs : ∀ᶠ j in atTop, NonnegativeAE (r j) ∧ MemLp (r j) 2 (lebesgue N) ∧
      B ≤ l2Pairing (r j) f := by
    filter_upwards [hgPair.eventually (lt_mem_nhds hBg)] with j hj
    obtain ⟨K, hK⟩ := hgLip j
    exact ⟨Eventually.of_forall (hrepr j).target_nonnegative,hrTwo j,
      hj.le.trans (testSchwarzPair hN hf.memLp_two hr (by positivity : 0 ≤ (j:ℝ)+3)
        hK (hgB j) (hgR j))⟩
  have hpair := gaugeEventual hN hp hf hr hbB (a:=fun _ => alpha) hrA hrB hpairs
  obtain ⟨j, hjPositive, hjClose,hjP⟩ := (hpositive.and (hclose.and hpair)).exists
  have hrPositive : 0 < rieszDensityEnergy N alpha (r j) := hjPositive.trans_le (hComparison j)
  have hrNN : NonnegativeAE (r j) := Eventually.of_forall (hrepr j).target_nonnegative
  obtain ⟨hA, hB, hclass, henergy⟩ :=
    densityGauge_data hN hp ha haN hac hrNN (hrM j) (hrTwo j) hrPositive
  have hradial := densityGauge_centered_of_rearrangement hN hp ha haN hac
    (hrepr j) (hrM j) (hrTwo j) hrPositive
  have hdenEq : AlphaZero.criticalTrialDenominator N p
      (localLq (2 / p) (r j)) (massL2 (r j)) alpha = denominator j := by
    rw [hAm j, hMass j]
  have hdenPos := AlphaZero.criticalTrialDenominator_pos N p hA hB alpha
  rw [hdenEq] at hdenPos
  refine ⟨densityGauge p alpha (r j), hclass, hradial, hjP, ?_⟩
  rw [henergy, hdenEq]
  exact hjClose.trans_le (div_le_div_of_nonneg_right (hComparison j) hdenPos.le)

end TF45
end
end Prior45LiftRearr

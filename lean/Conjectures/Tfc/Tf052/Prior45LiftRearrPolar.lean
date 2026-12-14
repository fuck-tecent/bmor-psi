import Conjectures.Tfc.Tf039.CriticalProfileCenteredSequence
import Conjectures.Tfc.Tf039.CriticalProfileTranslationLoss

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

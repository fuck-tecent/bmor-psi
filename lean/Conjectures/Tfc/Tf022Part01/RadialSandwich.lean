import Conjectures.Tfc.Tf022Part01.CenterContinuity
import Mathlib.Analysis.Normed.Module.RCLike.Real
open TfcTf000 MeasureTheory Filter Set Topology Metric
namespace CriticalScale
theorem radial_sandwich {N : ℕ} {F G : Profile N} {R e : ℝ}
    (hm : ∀ {x y}, ‖x‖≤‖y‖ → F y≤F x) (h0 : ContinuousAt F 0)
    (hc : Continuous G) (h : ∀ᵐ y ∂lebesgue N, ‖y‖<R → F y≤G y ∧ G y≤F y+e)
    (x : Space N) (hx : ‖x‖<R) : F x≤G x ∧ G x≤F x+e := by
  let S := {y : Space N | ‖y‖<R → F y≤G y ∧ G y≤F y+e}
  have hd : Dense S := (volume : Measure (Space N)).dense_of_ae h
  have hev {u : ℕ → Space N} (hu : Tendsto u atTop (𝓝 x)) : ∀ᶠ n in atTop, ‖u n‖<R :=
    (continuous_norm.continuousAt.tendsto.comp hu).eventually_lt_const hx
  by_cases hz : x=0
  · subst x
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd 0)
    have hfu := h0.tendsto.comp ht
    have hgu := hc.continuousAt.tendsto.comp ht
    exact ⟨le_of_tendsto_of_tendsto hfu hgu ((hev ht).mono fun n hn => (hu n hn).1),
      le_of_tendsto_of_tendsto hgu (hfu.add_const e) ((hev ht).mono fun n hn => (hu n hn).2)⟩
  have hseq {U : Set (Space N)} (ho : IsOpen U) (hm : x∈closure U) :
      ∃ u : ℕ → Space N, (∀ n, u n∈U ∩ S) ∧ Tendsto u atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp (closure_minimal (hd.open_subset_closure_inter ho) isClosed_closure hm)
  constructor
  · obtain ⟨u,hu,ht⟩ := hseq (U:=ball 0 ‖x‖) isOpen_ball (by
      rw [closure_ball _ (norm_ne_zero_iff.mpr hz)]; simp)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hc.continuousAt.tendsto.comp ht)
    filter_upwards [hev ht] with n hn
    exact (hm (le_of_lt (by simpa using (hu n).1 : ‖u n‖<‖x‖))).trans ((hu n).2 hn).1
  · obtain ⟨u,hu,ht⟩ := hseq (U:=(closedBall 0 ‖x‖)ᶜ) isClosed_closedBall.isOpen_compl (by
      rw [closure_compl,interior_closedBall _ (norm_ne_zero_iff.mpr hz)]; simp)
    apply le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp ht) tendsto_const_nhds
    filter_upwards [hev ht] with n hn
    exact ((hu n).2 hn).2.trans (add_le_add_left (hm (le_of_lt (by simpa using (hu n).1 : ‖x‖<‖u n‖))) e)
end CriticalScale

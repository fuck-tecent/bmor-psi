import Conjectures.Erdos.Ms19PortraitGap.Holes

/-!
No positive mass can escape from an invariant density while the disks
about neutral poles are shrunk. The enlarging factor k may be arbitrarily
close to 1 because the radii are transported by the absolute derivative.
-/
noncomputable section
namespace Portrait.Area
open MeasureTheory Set Filter Topology Metric

variable {ι : Type} (c : ℂ) (x : ι → ℂ) (r : ι → ℝ) (s : ι → ι)

lemma preimage_cut {R k t : ℝ} (hR : ‖c‖+3 ≤ R)
    (_hk : 1 < k) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (step : ∀ i, x (s i) = quad c (x i)) (scale : ∀ i, r (s i) = ‖2*x i‖*r i)
    (thin : ∀ i, t * r i ^ 2 < (k-1) * r (s i)) :
    quad c ⁻¹' cut x r (R+2) (k*t) ⊆ cut x r R t := by
  intro z hz
  change quad c z ∈ cut x r (R+2) (k*t) at hz
  constructor
  · have h := norm_sub_le (quad c z) c
    rw [quad,add_sub_cancel_right,norm_pow] at h
    have hh := hz.1
    unfold quad at hh
    by_contra! e
    nlinarith [norm_nonneg c]
  intro i
  by_contra! e
  have pr := hr i
  have u : ‖z-x i‖ ≤ t*r i := e.le
  have h : ‖z+x i‖ ≤ t*r i + ‖2*x i‖ := by
    rw [show z+x i = z-x i+2*x i by ring]
    exact (norm_add_le _ _).trans (add_le_add_left u _)
  have he := thin i
  rw [scale] at he
  have hl := hz.2 (s i)
  rw [step,scale,quad,quad,add_sub_add_right_eq_sub,sq_sub_sq,norm_mul (z+x i)] at hl
  have hh := hl.trans (mul_le_mul h u (norm_nonneg _) (by positivity))
  nlinarith [mul_lt_mul_of_pos_left he ht]

lemma choose_margin (δ E : ℝ) (hd : 0 < δ) :
    ∃ k : ℝ, 1 < k ∧ (k^2-1)*E < δ := by
  have h : ContinuousAt (fun k : ℝ => (k^2-1)*E) 1 := by fun_prop
  have l : ∀ᶠ k : ℝ in 𝓝 1, (k^2-1)*E < δ := h.eventually (gt_mem_nhds (by simpa))
  have m : ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k := self_mem_nhdsWithin
  exact (m.and (l.filter_mono nhdsWithin_le_nhds)).exists

variable [Fintype ι]

lemma choose_radius {k : ℝ} (hk : 1 < k) (hr : ∀ i, 0 < r i) :
    ∃ t : ℝ, 0 < t ∧ k*t ≤ 1 ∧ ∀ i, t*r i^2 < (k-1) * r (s i) := by
  have u : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t*r i^2 < (k-1)*r (s i) := by
    apply eventually_all.mpr
    intro i
    have h : ContinuousAt (fun t : ℝ => t * r i^2) 0 := by fun_prop
    exact h.eventually (gt_mem_nhds (by simp [mul_pos (sub_pos.mpr hk) (hr (s i))]))
  have v : ∀ᶠ t : ℝ in 𝓝 0, k*t < 1 :=
    (show ContinuousAt (fun t : ℝ => k*t) 0 by fun_prop).eventually (gt_mem_nhds (by simp))
  have a : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,v',u'⟩ := (a.and ((v.and u).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,v'.le,u'⟩

lemma escape {Q : ℂ → ℝ} (hQ : ∀ z, 0 ≤ Q z)
    (hc : ∀ z, (∀ i, z ≠ x i) → ContinuousAt Q z)
    (hq : ∀ L : ℝ, ∃ z, L < ‖z‖ ∧ 0 < Q z)
    (hr : ∀ i, 0 < r i) :
    ∃ R : ℝ, ‖c‖+3 ≤ R ∧
      ∃ u : Set ℂ, MeasurableSet u ∧ Disjoint (closedBall (0 : ℂ) R) u ∧
        u ⊆ cut x r (R+2) 1 ∧ 0 < ∫ z in u, Q z := by
  obtain ⟨L,hL⟩ := (Set.finite_range fun i => ‖x i‖ + r i).bddAbove
  obtain ⟨w,hw,hw'⟩ := hq (max L (‖c‖+4))
  obtain ⟨hl,hm⟩ := max_lt_iff.mp hw
  let R := ‖w‖-1
  have hwx (i : ι) : r i < ‖w-x i‖ := by
    have h : ‖x i‖ + r i ≤ L := hL (Set.mem_range_self i)
    have e := norm_sub_norm_le w (x i)
    linarith
  have hwc : ContinuousAt Q w := hc w (by
    intro i he
    have := (hr i).trans (hwx i)
    simp [he] at this)
  have n : ∀ᶠ z in 𝓝 w, R < ‖z‖ ∧ ‖z‖ < R+2 ∧ (∀ i, r i < ‖z-x i‖) ∧ 0 < Q z := by
    refine (continuous_norm.continuousAt.eventually (lt_mem_nhds (by dsimp [R]; linarith))).and ?_
    refine (continuous_norm.continuousAt.eventually (gt_mem_nhds (by dsimp [R]; linarith))).and ?_
    refine Eventually.and (eventually_all.mpr fun i => ?_) (hwc.eventually (lt_mem_nhds hw'))
    exact (show ContinuousAt (fun z => ‖z-x i‖) w by fun_prop).eventually (lt_mem_nhds (hwx i))
  obtain ⟨ε,hε,e⟩ := Metric.mem_nhds_iff.mp n
  have sub : ball w ε ⊆ cut x r (R+2) 1 := by
    intro z hz
    exact ⟨(e hz).2.1.le,fun i => by simpa using ((e hz).2.2.1 i).le⟩
  refine ⟨R,by dsimp [R];linarith,ball w ε,measurableSet_ball,?_,sub,?_⟩
  · apply Set.disjoint_left.mpr
    intro z hz he
    exact (e he).1.not_ge (by simpa [mem_closedBall] using hz)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hQ)
    ((integ_cut x r hc hr _ one_pos).mono_set sub)]
  apply lt_of_lt_of_le (measure_ball_pos (μ := volume) w hε)
  exact measure_mono (fun z hz => ⟨(e hz).2.2.2.ne',hz⟩)

theorem no_density (Q : ℂ → ℝ) (hr : ∀ i, 0 < r i)
    (step : ∀ i, x (s i) = quad c (x i)) (scale : ∀ i, r (s i) = ‖2*x i‖*r i)
    (hQ : ∀ z, 0 ≤ Q z) (hc : ∀ z, (∀ i, z ≠ x i) → ContinuousAt Q z)
    (hq : ∀ L : ℝ, ∃ z, L < ‖z‖ ∧ 0 < Q z)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ z, (∀ i, t*r i ≤ ‖z-x i‖) → Q z ≤ M/t^2)
    (ineq : ∀ z, z ≠ 0 → (∀ i, quad c z ≠ x i) →
      ‖2*z‖^2 * Q (quad c z) ≤ Q z + Q (-z)) : False := by
  obtain ⟨R,hR,u,hu,dis,sub,hpos⟩ := escape c x r hQ hc hq hr
  obtain ⟨M,hM,hb⟩ := hb
  obtain ⟨k,hk,hd⟩ := choose_margin _ (weight r*M) hpos
  obtain ⟨t,ht,hu1,hthin⟩ := choose_radius r s hk hr
  have htt : t ≤ k*t := le_mul_of_one_le_left ht.le hk.le
  have hkt := ht.trans_le htt
  have small := integ_cut x r hc hr R ht
  have big := integ_cut x r hc hr (R+2) hkt
  have transfer := integral_le (compact_cut _ _ _ _).measurableSet
    (preimage_cut c x r s hR hk ht hr step scale hthin) Q hQ big small
    (fun z hz h => ineq z (fun ez => half_neg hz (by simpa [ez] using hz))
      (cut_avoids x r hr hkt h))
  have du : Disjoint (cut x r R (k*t)) u :=
    dis.mono_left (fun z hz => by simpa [mem_closedBall] using hz.1)
  have su := sub.trans (cut_mono x r hr le_rfl hu1)
  have sm : cut x r R (k*t) ∪ u ⊆ cut x r (R+2) (k*t) :=
    union_subset (cut_mono x r hr (by linarith) le_rfl) su
  have hd' := setIntegral_mono_set big (Eventually.of_forall hQ) (Eventually.of_forall fun z h => sm h)
  rw [setIntegral_union du hu (integ_cut x r hc hr R hkt) (big.mono_set su)] at hd'
  have kbound := lost_mass x r hr hk.le ht hM hQ small
    (fun z hz => hb t ht (htt.trans hu1) z hz.2)
  rw [← mul_assoc] at hd
  linarith only [transfer,hd',kbound,hd]

end Portrait.Area
end

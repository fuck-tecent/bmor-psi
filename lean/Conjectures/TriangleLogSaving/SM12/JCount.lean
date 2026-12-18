import Conjectures.TriangleLogSaving.SM12.JKernel
import Conjectures.TriangleLogSaving.SM10

open Filter Metric MeasureTheory Set Real
open scoped Topology
noncomputable section
namespace Mesh12.Jensen

private theorem count_formula {f : ℂ → ℂ} {c : ℂ} {r : ℝ} {s : Finset ℂ}
    (hs : ∀ z : ℂ, z ∈ s ↔ z ∈ closedBall c r ∧ f z = 0)
    (hb : ∀ z ∈ sphere c r, f z ≠ 0) :
    (∑ᶠ z : ℂ, if ‖z-c‖ < r then (analyticOrderNatAt f z:ℂ) * 1 else 0) =
      ((∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) : ℂ) := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨h,hz⟩ := (hs z).mp hz
    have hlt : ‖z-c‖ < r := by
      rw [mem_closedBall, dist_eq_norm] at h
      exact h.lt_of_ne (fun e => hb z (mem_sphere.mpr (by rwa [dist_eq_norm])) hz)
    simp [hlt]
  · intro z hz
    simp only [Function.mem_support] at hz
    split at hz
    next he =>
      exact (hs z).mpr ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact he.le),
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (fun e => hz (by simp [e]))⟩
    · exact False.elim (hz rfl)

/-- The constant-test case of SM10 controls the degree in each chart. -/
theorem count_same {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} {s t : Finset ℂ}
    (hr : 0 < r) (ha : ∀ z ∈ closedBall c r, AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z)
    (hb : ∀ z ∈ sphere c r, g z ≠ 0 ∧ ‖f z-g z‖ ≤ 1/2 * ‖g z‖)
    (hs : ∀ z : ℂ, z ∈ s ↔ z ∈ closedBall c r ∧ f z = 0)
    (ht : ∀ z : ℂ, z ∈ t ↔ z ∈ closedBall c r ∧ g z = 0) :
    (∑ z ∈ s, (analyticOrderNatAt f z : ℝ)) = ∑ z ∈ t, (analyticOrderNatAt g z : ℝ) := by
  have hf (z : ℂ) (hz : z ∈ sphere c r) : f z ≠ 0 := by
    intro e
    obtain ⟨hg,hl⟩ := hb z hz
    rw [e,zero_sub,norm_neg] at hl
    linarith [norm_pos_iff.mpr hg]
  have h := (Conjectures.TriangleLogSaving.SM10 g (fun z => f z-g z) (fun _ => 1) c r
    (1/2) 0 hr (by norm_num) le_rfl le_rfl (fun z hz =>
      ⟨(ha z hz).2,(ha z hz).1.sub (ha z hz).2,analyticAt_const⟩)
    (fun z hz => ⟨(hb z hz).1,(hb z hz).2,by simp⟩)).2
  have hfg : (fun z => g z + 1 * (f z - g z)) = f := by ext; simp
  have hgg : (fun z => g z + 0 * (f z - g z)) = g := by ext; simp
  dsimp only at h
  rw [hfg,hgg,count_formula hs hf,count_formula ht (fun z hz => (hb z hz).1)] at h
  apply Complex.ofReal_injective
  simpa [sub_eq_zero] using h

theorem annulus {V : Set ℂ} {f : ℂ → ℂ} {c : ℂ} (hc : c ∈ interior V)
    (ha : ∀ z ∈ V, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤) :
    ∃ r m : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < m ∧ closedBall c (2*r) ⊆ V ∧
      ∀ z : ℂ, r/2 ≤ ‖z-c‖ → ‖z-c‖ ≤ 2*r → 2*m ≤ ‖f z‖ := by
  have he := ha c (interior_subset hc)
  have hh := he.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => he.2 (analyticOrderAt_eq_top.mpr h))
  rw [eventually_nhdsWithin_iff] at hh
  obtain ⟨ε,hε,hU⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hc) hh)
  let r : ℝ := min 1 (ε/2)
  have hr : 0 < r := by unfold r; positivity
  have hsub : closedBall c (2*r) ⊆ V ∩ {z : ℂ | z ∈ ({c} : Set ℂ)ᶜ → f z ≠ 0} :=
    (closedBall_subset_closedBall (by dsimp [r]; linarith [min_le_right (1:ℝ) (ε/2)])).trans hU
  let A := closedBall c (2*r) ∩ {z : ℂ | r/2 ≤ ‖z-c‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hne : A.Nonempty := by
    refine ⟨c+(r:ℂ), ?_, ?_⟩
    · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hr]
      linarith
    · change r/2 ≤ ‖c+(r:ℂ)-c‖
      rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      linarith
  have hcon : ContinuousOn (fun z : ℂ => ‖f z‖) A := fun z hz =>
    (ha z (hsub hz.1).1).1.continuousAt.norm.continuousWithinAt
  obtain ⟨w,hw,hmin⟩ := hA.exists_isMinOn hne hcon
  have hwp : 0 < ‖f w‖ := by
    apply norm_pos_iff.mpr
    apply (hsub hw.1).2
    have hp : 0 < ‖w-c‖ := (half_pos hr).trans_le hw.2
    exact sub_ne_zero.mp (norm_pos_iff.mp hp)
  refine ⟨r,‖f w‖/2,hr,min_le_left ..,half_pos hwp,fun z hz => (hsub hz).1,?_⟩
  intro z hl hu
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hmin (show z ∈ A from ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]),hl⟩)

end Mesh12.Jensen

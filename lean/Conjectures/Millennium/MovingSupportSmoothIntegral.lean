import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
/- Adapted from OpenAI, NavierStokesAndEuler, Apache-2.0,
commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
NavierStokes/SmoothParameterIntegral.lean, ParametricRephase.lean,
SmoothPowerMomentMatrix.lean. Extracted open-domain and interval lemmas,
flattened the parameters and changed the entry point to the desk signature. -/
noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff

namespace NavierStokes.SmoothParameterIntegral

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]


def jet (F : H → α → E) (k : ℕ) (x : H) (t : α) : H [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ k (fun y => F y t) x
variable {F : H → α → E} {μ : Measure α}
section OpenDomain

variable {s : Set H}


def LocallyDominatedOn (F : H → α → E) (μ : Measure α) (s : Set H) : Prop :=
  ∀ (k : ℕ) (x : H), x ∈ s → ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ s ∧
    ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ ball x ε, ‖jet F k y t‖ ≤ bound t

theorem integrable_jetOn
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) (k : ℕ) {x : H} (hx : x ∈ s) :
    Integrable (jet F k x) μ := by
  obtain ⟨ε, hε, _, bound, hb, hbound⟩ := h_dom k x hx
  exact hb.mono' (h_meas k x hx)
    (hbound.mono fun t ht => ht x (mem_ball_self hε))

theorem hasFDerivAt_integral_jetOn (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x => F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) (k : ℕ) {x : H} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t, jet F k y t ∂μ)
      (∫ t, jet F (k + 1) x t ∂μ).curryLeft x := by
  let curry : (H [×(k + 1)]→L[ℝ] E) ≃ₗᵢ[ℝ] (H →L[ℝ] H [×k]→L[ℝ] E) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) E
  obtain ⟨ε, hε, hεs, bound, hb, hbound⟩ := h_dom (k + 1) x hx
  have hm : AEStronglyMeasurable (fun t => curry (jet F (k + 1) x t)) μ :=
    curry.continuous.comp_aestronglyMeasurable (h_meas (k + 1) x hx)
  have hd : ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      HasFDerivAt (fun z => jet F k z t) (curry (jet F (k + 1) y t)) y := by
    filter_upwards [h_smooth] with t ht
    intro y hy
    have hc : ContDiffAt ℝ ∞ (fun z => F z t) y :=
      ht.contDiffAt (hs.mem_nhds (hεs hy))
    have horder : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ∞ := by
      change (((1 : ℕ∞) + (k : ℕ∞)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have hj : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z => F z t)) y :=
      (hc.iteratedFDeriv_right (m := 1) horder).differentiableAt (by norm_num)
    simpa only [jet, fderiv_iteratedFDeriv, Function.comp_apply] using hj.hasFDerivAt
  have hnorm : ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      ‖curry (jet F (k + 1) y t)‖ ≤ bound t := by
    filter_upwards [hbound] with t ht
    intro y hy
    simpa only [LinearIsometryEquiv.norm_map] using ht y hy
  have hm_near : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (jet F k y) μ := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact h_meas k y hy
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ hε) hm_near
    (integrable_jetOn h_meas h_dom k hx) hm hnorm hb hd
  have hcomm : (∫ t, curry (jet F (k + 1) x t) ∂μ) =
      curry (∫ t, jet F (k + 1) x t ∂μ) := by
    simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
        (E := H [×(k + 1)]→L[ℝ] E) (F := H →L[ℝ] H [×k]→L[ℝ] E)
        (curry.toContinuousLinearEquiv) (fun t => jet F (k + 1) x t))
  rw [hcomm] at hi
  exact hi

theorem hasFTaylorSeriesUpToOn_integral (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x => F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) :
    HasFTaylorSeriesUpToOn ∞ (fun x => ∫ t, F x t ∂μ)
      (fun x k => ∫ t, jet F k x t ∂μ) s := by
  constructor
  · intro x _
    calc
      (∫ t, jet F 0 x t ∂μ).curry0 = ∫ t, (jet F 0 x t).curry0 ∂μ :=
        ((continuousMultilinearCurryFin0 ℝ H E).toContinuousLinearEquiv.integral_comp_comm
          (fun t => jet F 0 x t)).symm
      _ = ∫ t, F x t ∂μ := rfl
  · intro k _ x hx
    exact (hasFDerivAt_integral_jetOn hs h_smooth h_meas h_dom k hx).hasFDerivWithinAt
  · intro k _ x hx
    exact (hasFDerivAt_integral_jetOn hs h_smooth h_meas h_dom k hx).continuousAt.continuousWithinAt

theorem contDiffOn_integral (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x => F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) :
    ContDiffOn ℝ ∞ (fun x => ∫ t, F x t ∂μ) s :=
  (hasFTaylorSeriesUpToOn_integral hs h_smooth h_meas h_dom).contDiffOn

end OpenDomain

section CompactInterval

variable [ProperSpace H] {F : H → ℝ → E} {s : Set H} {a b : ℝ}


theorem contDiffOn_integral_Ioc_of_continuous_jet (hs : IsOpen s)
    (h_smooth : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun x => F x t) s)
    (h_jet : ∀ k, ContinuousOn (fun z : H × ℝ => jet F k z.1 z.2) (s ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in Ioc a b, F x t) s := by
  apply contDiffOn_integral hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h_smooth t ⟨ht.1.le, ht.2⟩
  · intro k x hx
    have hc : ContinuousOn (jet F k x) (Icc a b) :=
      (h_jet k).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hx, ht⟩)
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro k x hx
    obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
    have hcompact : IsCompact (closedBall x ε ×ˢ Icc a b) :=
      (isCompact_closedBall x ε).prod isCompact_Icc
    have hc : ContinuousOn (fun z : H × ℝ => jet F k z.1 z.2)
        (closedBall x ε ×ˢ Icc a b) :=
      (h_jet k).mono (Set.prod_mono hεs Subset.rfl)
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc
    refine ⟨ε, hε, ball_subset_closedBall.trans hεs, fun _ => C, integrable_const C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro y hy
    exact hC (y, t) ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩

theorem contDiffOn_intervalIntegral_of_continuous_jet (hs : IsOpen s) (hab : a ≤ b)
    (h_smooth : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun x => F x t) s)
    (h_jet : ∀ k, ContinuousOn (fun z : H × ℝ => jet F k z.1 z.2) (s ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, F x t) s := by
  simpa only [intervalIntegral.integral_of_le hab] using
    contDiffOn_integral_Ioc_of_continuous_jet hs h_smooth h_jet

end CompactInterval
end NavierStokes.SmoothParameterIntegral
open Function
namespace NavierStokes.ParametricRephase
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
def parameterJet (F : E × ℝ → V) (k : ℕ) (z : E × ℝ) : E [×k]→L[ℝ] V :=
  iteratedFDeriv ℝ k (fun p : E => F (p, z.2)) z.1


theorem parameterJet_contDiffOn (F : E × ℝ → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (parameterJet F k) (U ×ˢ univ) := by
  induction k with
  | zero =>
      exact hF.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 ℝ E V).symm : V →L[ℝ] E [×0]→L[ℝ] V)
  | succ k ih =>
      intro z hz
      have hjet : ContDiffAt ℝ ∞ (parameterJet F k) z :=
        ih.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz)
      have hG : ContDiffAt ℝ ∞
          (fun w : (E × ℝ) × E => parameterJet F k (w.2, w.1.2)) (z, z.1) :=
        hjet.comp (z, z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
      have hD : ContDiffAt ℝ ∞
          (fun w : E × ℝ => fderiv ℝ (fun p : E => parameterJet F k (p, w.2)) w.1) z :=
        hG.fderiv contDiffAt_fst (by simp)
      exact (hD.continuousLinearMap_comp
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm :
          (E →L[ℝ] E [×k]→L[ℝ] V) →L[ℝ] E [×(k + 1)]→L[ℝ] V)).contDiffWithinAt


theorem intervalIntegral_contDiffOn_of_joint [ProperSpace E] [CompleteSpace V]
    (F : E × ℝ → V) (U : Set E) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (a b : ℝ) (hab : a ≤ b) :
    ContDiffOn ℝ ∞ (fun p => ∫ t in a..b, F (p, t)) U := by
  apply SmoothParameterIntegral.contDiffOn_intervalIntegral_of_continuous_jet hU hab
  · intro t _
    exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp => ⟨hp, mem_univ _⟩)
  · intro k
    change ContinuousOn (parameterJet F k) (U ×ˢ Icc a b)
    exact (parameterJet_contDiffOn F U hU hF k).continuousOn.mono
      (Set.prod_mono Subset.rfl (subset_univ _))
end NavierStokes.ParametricRephase
open NavierStokes

theorem Conjectures.Millennium.MovingSupportSmoothIntegral : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E], ∀ (U : Set E) (F : E × ℝ → ℝ) (l u : E → ℝ), IsOpen U →
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) F (Set.prod U Set.univ) → ContinuousOn l U → ContinuousOn u U →
    (∀ p ∈ U, Function.support (fun t => F (p,t)) ⊆ Set.Icc (l p) (u p)) →
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun p => ∫ t, F (p,t)) U) := by
  intro E _ _ _ U F l u hU hF hl hu hs
  intro p hp
  let a := min (l p) (u p) - 1
  let b := max (l p) (u p) + 1
  have ha : a < l p := by dsimp [a]; linarith [min_le_left (l p) (u p)]
  have hb : u p < b := by dsimp [b]; linarith [le_max_right (l p) (u p)]
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [show min (l p) (u p) ≤ max (l p) (u p) from min_le_max]
  have hi := ParametricRephase.intervalIntegral_contDiffOn_of_joint F U hU hF a b hab
  have heq : (fun q => ∫ t, F (q, t)) =ᶠ[𝓝 p]
      (fun q => ∫ t in a..b, F (q, t)) := by
    filter_upwards [hU.mem_nhds hp,
      (hl.continuousAt (hU.mem_nhds hp)).eventually (lt_mem_nhds ha),
      (hu.continuousAt (hU.mem_nhds hp)).eventually (gt_mem_nhds hb)] with q hq hql hqu
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t ht
    exact ⟨lt_of_lt_of_le hql (hs q hq ht).1, (hs q hq ht).2.trans hqu.le⟩
  exact ((hi.contDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq heq).contDiffWithinAt

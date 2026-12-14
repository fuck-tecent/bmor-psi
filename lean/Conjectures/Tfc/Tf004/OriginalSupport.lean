import Conjectures.Tfc.Tf001
import Conjectures.Tfc.Tf004.SolutionPotential
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original weak radial ground-state support in the p<=2 regimes

F036 translates the positive/support inputs of Newton G1a-G1b. The full
original IsGroundState and its real own-P comparison class are retained.
The only radial input is the frozen positive-radius WeakRadialWitness.
No positivity, support, trace, cost jet, or origin bound is assumed.

The published p<2 positive-patch perturbation is composed with the already
proved actual shell insertion and exact spatial restoration. This pays the
same original-ground conclusion without assuming a quotient maximizer.
All-point potential continuity/positivity comes from frozen original
SolutionPotential consumers. Assigned point values of the raw u are not
claimed continuous or positive; the witness is unconstrained at radius zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.OriginalPositiveInverse

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.ShellAverages

/-- Supremum bookkeeping with an actually paid upper bound. -/
theorem supportRadius_pos_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) : 0 < w.supportRadius := by
  obtain ⟨r, hr, hp⟩ := w.exists_positive_radius hN hnz
  exact hr.trans_le (le_csSup hb ⟨hr, hp⟩)

theorem radial_positive_inside_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) : 0 < w.radial r := by
  obtain ⟨s, hs, hrs⟩ :=
    exists_lt_of_lt_csSup (w.positivityRadii_nonempty hN hnz) hrR
  exact hs.2.trans_le (w.antitone hr hs.1 hrs.le)

theorem radial_zero_outside_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) {r : ℝ} (hRr : w.supportRadius < r) :
    w.radial r = 0 := by
  have hr := (supportRadius_pos_of_bddAbove w hN hnz hb).trans hRr
  by_contra hz
  have hs : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hr) (fun h => hz h.symm)
  exact (not_le_of_gt hRr) (le_csSup hb ⟨hr, hs⟩)

theorem ae_zero_outside_ball_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) :
    ∀ᵐ x ∂lebesgue N, x ∉ Metric.ball (0 : Space N) w.supportRadius → u x = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hR := supportRadius_pos_of_bddAbove w hN hnz hb
  have hnull : lebesgue N (Metric.sphere (0 : Space N) w.supportRadius) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hR.ne'
  have hne : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) w.supportRadius :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [w.ae_eq, hne] with x hx hxne hxout
  have hxR : w.supportRadius ≤ ‖x‖ := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxout
  have hxneq : ‖x‖ ≠ w.supportRadius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxne
  rw [hx]
  exact radial_zero_outside_of_bddAbove w hN hnz hb (lt_of_le_of_ne hxR hxneq.symm)

/-- Positive equation-valid interior points pay the true boundary value.
For p=2 the zero trace is handled by the constant s^0=1, with no division
at the trace. For p<2 all powers extend continuously to zero. -/
theorem boundary_at_finite_support_le_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hp2 : params.p ≤ 2) (hb : BddAbove w.positivityRadii)
    {x : Space params.N} (hx : ‖x‖ = w.supportRadius) :
    potential params u x =
      boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) := by
  classical
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.2.2.1 hb
  have hhalf : 0 < w.supportRadius / 2 := half_pos hR
  have hhalfR : w.supportRadius / 2 < w.supportRadius := half_lt_self hR
  have hP : ∀ᵐ y ∂lebesgue params.N,
      u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  have hex : ∀ n : ℕ, ∃ y,
      y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∩
        innerStrip params.N w.supportRadius (w.supportRadius / 2) ∧
      (u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1)) := by
    intro n
    exact exists_mem_ball_inter_innerStrip_of_ae hR hx hhalf hhalfR
      (by positivity) hP
  choose y hy hyP using hex
  have hdist : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg)
      (fun n => (Metric.mem_ball.mp (hy n).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hyT : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnormT : Tendsto (fun n => ‖y n‖) atTop (𝓝 w.supportRadius) := by
    simpa only [hx] using hyT.norm
  have hnormL : Tendsto (fun n => ‖y n‖) atTop (𝓝[<] w.supportRadius) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hnormT, Eventually.of_forall fun n => (hy n).2.2⟩
  have hradT : Tendsto (fun n => w.radial ‖y n‖) atTop
      (𝓝 (w.innerTrace w.supportRadius)) := (w.tendsto_innerTrace hR).comp hnormL
  have huT : Tendsto (fun n => u (y n)) atTop (𝓝 (w.innerTrace w.supportRadius)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => (hyP n).1.symm) hradT
  have hVT : Tendsto (fun n => potential params u (y n)) atTop (𝓝 (potential params u x)) :=
    (hu.potential_continuous hp).continuousAt.tendsto.comp hyT
  have hupos : ∀ n, 0 < u (y n) := by
    intro n
    rw [(hyP n).1]
    have hnlow : w.supportRadius - w.supportRadius / 2 < ‖y n‖ := (hy n).2.1
    have hnpos : 0 < ‖y n‖ := by linarith
    exact radial_positive_inside_of_bddAbove w hp.1 hu.2.2.1 hnpos (hy n).2.2
  have hF : Tendsto (fun n => boundaryNonlinearity params.p params.q (u (y n))) atTop
      (𝓝 (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius))) := by
    exact (huT.rpow_const (Or.inr (sub_nonneg.mpr hp2))).add
      (huT.rpow_const (Or.inr (sub_pos.mpr hp.q_gt_p).le))
  have hW : Tendsto (fun n => potential params u (y n)) atTop
      (𝓝 (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius))) :=
    Filter.Tendsto.congr'
      (Eventually.of_forall fun n =>
        (boundaryNonlinearity_of_equation (hupos n) (hyP n).2).symm) hF
  exact tendsto_nhds_unique hVT hW

private theorem localCost_lt_boundary_product_le_two {p q lam V : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hpq : p < q) (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity p q lam) : localCost q lam < V * lam ^ p / p := by
  rw [boundary_interaction hlam hV]
  have hA : lam ^ 2 / 2 ≤ lam ^ 2 / p :=
    div_le_div_of_nonneg_left (sq_nonneg _) hp hp2
  have hB : lam ^ q / q < lam ^ q / p :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos hlam _) hp hpq
  calc
    localCost q lam = lam ^ 2 / 2 + lam ^ q / q := rfl
    _ < lam ^ 2 / p + lam ^ q / p := add_lt_add_of_le_of_lt hA hB
    _ = (lam ^ 2 + lam ^ q) / p := (add_div _ _ _).symm

/-- Full original minimality excludes a positive finite inner trace when
p<=2. The actual inserted shell family and its jets are already proved. -/
theorem ground_no_positive_finite_trace_le_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p ≤ 2)
    (hb : BddAbove w.positivityRadii) : ¬ 0 < w.innerTrace w.supportRadius := by
  intro hlam
  have hp := hu.isAdmissible
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  let V := boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)
  have hface : ∀ x, ‖x‖ = w.supportRadius → potential params u x = V :=
    fun _ hx => boundary_at_finite_support_le_two w hu.isSolution hp hp2 hb hx
  have htrace : UniformShellTrace (outerShell params.N w.supportRadius) (potential params u) V :=
    uniform_outerTrace_of_boundary_continuous hR
      (fun _ _ => (hu.isSolution.potential_continuous hp).continuousAt) hface
  have hzero := ae_zero_outside_ball_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  obtain ⟨hw, hC, hD⟩ := GroundJump.outer_shell_cost_limits hu.isSolution.1 hp
    hu.isSolution.2.1 hu.isSolution.2.2.1 hR hlam hzero htrace
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N w.supportRadius eps := by
    filter_upwards [self_mem_nhdsWithin] with eps he
    exact outerVolume_pos hp.1 hR he
  have hineq := hu.normalized_first_variation_nonnegative (Eventually.of_forall hw)
    hmpos (outerVolume_tendsto_zero hR) hC hD
  have hcalc : (2 * V * (w.innerTrace w.supportRadius) ^ params.p) / (2 * params.p) =
      V * (w.innerTrace w.supportRadius) ^ params.p / params.p := by
    field_simp [hp.p_pos.ne']
  rw [hcalc] at hineq
  have hlt := localCost_lt_boundary_product_le_two hp.p_pos hp2 hp.q_gt_p hlam (V := V) rfl
  exact (not_lt_of_ge hineq) (sub_neg.mpr hlt)

/-- Every positive-radius value of the actual weak radial ground representative
is positive for p<2. The arbitrary raw representative is treated only a.e. -/
theorem ground_radial_positive_p_lt_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p < 2) :
    ∀ r > 0, 0 < w.radial r := by
  intro r hr
  have hp := hu.isAdmissible
  by_contra hpos
  have hz : w.radial r = 0 := le_antisymm (le_of_not_gt hpos) (w.nonnegative r hr)
  have hb : BddAbove w.positivityRadii := by
    refine ⟨r, ?_⟩
    intro s hs
    by_contra hsr
    have hrs : r < s := lt_of_not_ge hsr
    have hle := w.antitone hr hs.1 hrs.le
    rw [hz] at hle
    exact (not_le_of_gt hs.2) hle
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (Space params.N) hR.le
  have hV := boundary_at_finite_support_le_two w hu.isSolution hp hp2.le hb hx
  have hlam : 0 < w.innerTrace w.supportRadius := by
    by_contra h
    have hztrace : w.innerTrace w.supportRadius = 0 :=
      le_antisymm (le_of_not_gt h) (w.innerTrace_nonnegative hR)
    rw [hztrace, boundaryNonlinearity, Real.zero_rpow (sub_pos.mpr hp2).ne',
      Real.zero_rpow (sub_pos.mpr hp.q_gt_p).ne', zero_add] at hV
    exact (hu.isSolution.potential_pos hp x).ne' hV
  exact ground_no_positive_finite_trace_le_two w hu hp2.le hb hlam

theorem ground_positiveAE_p_lt_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p < 2) :
    ∀ᵐ x ∂lebesgue params.N, 0 < u x := by
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hu.isAdmissible.1⟩⟩
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  filter_upwards [w.ae_eq, hne] with x hx hxne
  rw [hx]
  exact ground_radial_positive_p_lt_two w hu hp2 ‖x‖ (norm_pos_iff.mpr hxne)

/-- The p=2 finite support implication is already a true solution consequence;
zero boundary trace and continuity require the original ground hypothesis. -/
theorem exists_outer_zero_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hp2 : params.p = 2) :
    ∃ A > 0, ∀ r > A, w.radial r = 0 := by
  have hdecay := hu.potential_tendsto_zero_of_weakRadial hp w
  have hsmall : ∀ᶠ x in cocompact (Space params.N), potential params u x < 1 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hsmall (0 : Space params.N)
  let A : ℝ := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro r hr
  have hrpos : 0 < r := hA.trans hr
  by_contra hz
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hrpos) (fun h => hz h.symm)
  let delta : ℝ := (r - A) / 2
  have hd : 0 < delta := by dsimp [delta]; linarith
  have hdr : delta < r := by dsimp [delta]; linarith
  have hP : ∀ᵐ x ∂lebesgue params.N,
      u x = w.radial ‖x‖ ∧
        u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  obtain ⟨x, hxstrip, hxP⟩ := exists_mem_innerStrip_of_ae hp.1 hrpos hd hdr hP
  have hxlow : r - delta < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxA : A < ‖x‖ := by dsimp [delta] at hxlow; linarith
  have hxpos : 0 < ‖x‖ := hA.trans hxA
  have hup : 0 < u x := by
    rw [hxP.1]
    exact hpositive.trans_le (w.antitone hxpos hrpos hxhigh.le)
  have hxout : x ∈ (Metric.closedBall (0 : Space params.N) B)ᶜ := by
    have hBX : B < ‖x‖ := (le_max_left B 1).trans_lt hxA
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hBX
  have hVlt : potential params u x < 1 := hB hxout
  have hVeq := boundaryNonlinearity_of_equation hup hxP.2
  have hVge : 1 ≤ potential params u x := by
    rw [hVeq, hp2, boundaryNonlinearity]
    simpa only [sub_self, Real.rpow_zero, le_add_iff_nonneg_right] using
      Real.rpow_nonneg hup.le (params.q - 2)
  linarith

theorem positivityRadii_bddAbove_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hp2 : params.p = 2) :
    BddAbove w.positivityRadii := by
  obtain ⟨A, _, hzero⟩ := exists_outer_zero_p_eq_two w hu hp hp2
  refine ⟨A, ?_⟩
  intro r hr
  by_contra h
  exact hr.2.ne' (hzero r (lt_of_not_ge h))

/-- Actual p=2 support and zero trace, with the true potential value one on
EVERY boundary sphere point. No boundary equation or zero trace is assumed. -/
theorem ground_support_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < w.supportRadius ∧
    (∀ r > 0, r < w.supportRadius → 0 < w.radial r) ∧
    (∀ r > w.supportRadius, w.radial r = 0) ∧
    (∀ᵐ x ∂lebesgue params.N,
      x ∉ Metric.ball (0 : Space params.N) w.supportRadius → u x = 0) ∧
    w.innerTrace w.supportRadius = 0 ∧
    (∀ x, ‖x‖ = w.supportRadius → potential params u x = 1) := by
  have hp := hu.isAdmissible
  have hb := positivityRadii_bddAbove_p_eq_two w hu.isSolution hp hp2
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  have htrace : w.innerTrace w.supportRadius = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (ground_no_positive_finite_trace_le_two w hu hp2.le hb)
    · exact w.innerTrace_nonnegative hR
  refine ⟨hR, fun _ hr hrR => radial_positive_inside_of_bddAbove w hp.1
    hu.isSolution.2.2.1 hr hrR,
    fun _ hr => radial_zero_outside_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb hr,
    ae_zero_outside_ball_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb, htrace, ?_⟩
  intro x hx
  have heq := boundary_at_finite_support_le_two w hu.isSolution hp hp2.le hb hx
  simpa only [hp2, htrace, boundaryNonlinearity, sub_self, Real.rpow_zero,
    Real.zero_rpow (sub_pos.mpr hp.q_gt_two).ne', add_zero] using heq

end TfcTf000.OriginalPositiveInverse

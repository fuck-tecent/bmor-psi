import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.BoundaryVariation
import Conjectures.Tfc.Tf001.InnerShell
import Conjectures.Tfc.Tf001.OuterShell
import Conjectures.Tfc.Tf001.ShellAverages

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Actual inner and outer shell variations for an original ground state

F026 composes the source S1-S5 under explicit S0 boundary data. Actual shell
volumes, admissible comparison functions, integrals and self-interaction costs
are used below; no normalized energy jet is postulated. Existence and production
of the stated S0 traces from a weak radial original ground state is a separate
RadialBoundary consumer, not an assumption silently removed by this module.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace TfcTf000.GroundJump

open ShellAverages

private theorem eventually_positive_thickness :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < eps := self_mem_nhdsWithin

private theorem eventually_thickness_lt {d : ℝ} (hd : 0 < d) :
    ∀ᶠ eps : ℝ in 𝓝[>] 0, eps < d :=
  (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds

private theorem zero_of_normalized_limit
    {ι : Type*} {L : Filter ι} {F m : ι → ℝ} {a : ℝ}
    (hm : Tendsto m L (𝓝 0)) (hmne : ∀ᶠ i in L, m i ≠ 0)
    (hF : Tendsto (fun i => F i / m i) L (𝓝 a)) : Tendsto F L (𝓝 0) := by
  have ht : Tendsto (fun i => F i / m i * m i) L (𝓝 0) := by
    simpa only [mul_zero] using hF.mul hm
  apply ht.congr'
  filter_upwards [hmne] with i hi
  exact div_mul_cancel₀ _ hi

/-- Uniform genuine shell traces pay the self-interaction remainder for the
actual indicator density. The trace predicate contains no integral conclusions. -/
theorem trace_indicator_selfInteraction_isLittleO
    {params : Parameters} (hp : params.IsAdmissible)
    {S : ℝ → Set (Space params.N)} {f : Profile params.N} {a : ℝ}
    (hf : AEStronglyMeasurable f (lebesgue params.N))
    (htrace : UniformShellTrace S f a)
    (hS : ∀ eps, MeasurableSet (S eps))
    (hSf : ∀ eps, lebesgue params.N (S eps) < ∞)
    (hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < (lebesgue params.N).real (S eps))
    (hm : Tendsto (fun eps => (lebesgue params.N).real (S eps)) (𝓝[>] 0) (𝓝 0)) :
    (fun eps => SmallSetInteraction.densitySelfInteraction params.N params.alpha
      ((S eps).indicator f)) =o[𝓝[>] 0] (fun eps => (lebesgue params.N).real (S eps)) := by
  obtain ⟨delta, hd, hb⟩ := htrace.eventually_bounded
  apply SmallSetInteraction.densitySelfInteraction_isLittleO hp.1 hp.alpha_pos
    hp.alpha_lt_N (K := 1 + |a|) (by positivity) ?_ hm
  filter_upwards [eventually_positive_thickness, eventually_thickness_lt hd, hmpos]
    with eps he hed hme
  refine ⟨hS eps, (hSf eps).ne, hme, hf.indicator (hS eps), ?_, ?_⟩
  · exact Eventually.of_forall fun x hx => Set.indicator_of_notMem hx f
  · filter_upwards [hb eps he hed] with x hx
    by_cases hxs : x ∈ S eps
    · simpa only [Set.indicator_of_mem hxs] using hx hxs
    · simp only [Set.indicator_of_notMem hxs, norm_zero]
      positivity

/-- Actual S3b local and interaction jets, and eventual legality of the
removed original profile, under genuine inner traces. -/
theorem inner_shell_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (hnz : NonzeroAE u)
    {R lam V : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hut : UniformShellTrace (innerShell params.N R) u lam)
    (hVt : UniformShellTrace (innerShell params.N R) (potential params u) V) :
    (∀ᶠ eps : ℝ in 𝓝[>] 0,
      AdmissibleFunction params ((innerShell params.N R eps)ᶜ.indicator u) ∧
      NonzeroAE ((innerShell params.N R eps)ᶜ.indicator u)) ∧
    Tendsto (fun eps =>
      (localEnergy params ((innerShell params.N R eps)ᶜ.indicator u) - localEnergy params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-BoundaryScalar.localCost params.q lam)) ∧
    Tendsto (fun eps =>
      (interaction params ((innerShell params.N R eps)ᶜ.indicator u) - interaction params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-2 * V * lam ^ params.p)) := by
  have humeas := hu.1.aestronglyMeasurable
  have hrhomeas := absPow_aestronglyMeasurable humeas params.p
  have hVmeas : AEStronglyMeasurable (potential params u) (lebesgue params.N) :=
    SmallSetInteraction.densityPotential_aestronglyMeasurable hrhomeas
  have hmt : Tendsto (innerVolume params.N R) (𝓝[>] 0) (𝓝 0) := innerVolume_tendsto_zero hR
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < innerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness, eventually_thickness_lt hR] with eps he her
    exact innerVolume_pos hp.1 hR he her
  have hmne := hmpos.mono (fun _ h => h.ne')
  have hmassavg : Tendsto
      (fun eps => (∫ x in innerShell params.N R eps, |u x| ^ 2 ∂lebesgue params.N) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (lam ^ 2)) := by
    simpa only [shellAverage, innerVolume, absPow, abs_of_pos hlam, Real.rpow_two] using
      inner_absPow_average_tendsto hp.1 hR humeas hut 2 (Or.inl hlam.ne')
  have hmasszero := zero_of_normalized_limit hmt hmne hmassavg
  have hw := InnerShell.eventually_remove_admissible_nonzero hu hnz
    (Eventually.of_forall (innerShell_measurable params.N R)) hmasszero
  let cfun : ℝ → ℝ := fun t => |t| ^ 2 / 2 + |t| ^ params.q / params.q
  have hccont : Continuous cfun :=
    ((continuous_abs.pow 2).div_const 2).add
      (((Real.continuous_rpow_const hp.q_pos.le).comp continuous_abs).div_const params.q)
  have hctrace : UniformShellTrace (innerShell params.N R)
      (fun x => |u x| ^ 2 / 2 + absPow params.q u x / params.q)
      (BoundaryScalar.localCost params.q lam) := by
    simpa only [cfun, absPow, BoundaryScalar.localCost, abs_of_pos hlam] using
      hut.comp hccont.continuousAt
  have hcavg := inner_average_tendsto hp.1 hR
    (hu.localEnergy_integrable hp).aestronglyMeasurable hctrace
  have hClimit : Tendsto (fun eps =>
      (localEnergy params ((innerShell params.N R eps)ᶜ.indicator u) - localEnergy params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-BoundaryScalar.localCost params.q lam)) := by
    apply hcavg.neg.congr
    intro eps
    rw [InnerShell.localEnergy_remove hu hp (innerShell_measurable params.N R eps)]
    simp only [shellAverage, innerVolume, neg_div]
  have hrhot : UniformShellTrace (innerShell params.N R) (absPow params.p u)
      (lam ^ params.p) := by
    simpa only [abs_of_pos hlam] using hut.absPow params.p (Or.inl hlam.ne')
  have hcross := inner_product_average_tendsto hp.1 hR hVmeas hrhomeas hVt hrhot
  have hsmall := trace_indicator_selfInteraction_isLittleO hp hrhomeas hrhot
    (innerShell_measurable params.N R) (innerShell_volume_finite params.N R) hmpos hmt
  have hself := hsmall.tendsto_div_nhds_zero
  have hDcalc (eps : ℝ) :
      interaction params ((innerShell params.N R eps)ᶜ.indicator u) - interaction params u =
      -2 * (∫ x in innerShell params.N R eps,
        potential params u x * absPow params.p u x ∂lebesgue params.N) +
      SmallSetInteraction.densitySelfInteraction params.N params.alpha
        ((innerShell params.N R eps).indicator (absPow params.p u)) := by
    have hcalc := hu.interaction_remove_set hp (innerShell_measurable params.N R eps)
    rw [← OuterShell.densitySelfInteraction_eq_coulombPair
      (hu.shell_coulomb_integrable hp (innerShell_measurable params.N R eps)).2] at hcalc
    exact hcalc
  have hDlimit := (hcross.const_mul (-2)).add hself
  have hleq : -2 * (V * lam ^ params.p) + 0 = -2 * V * lam ^ params.p := by ring
  rw [hleq] at hDlimit
  have hresult : Tendsto (fun eps =>
      (interaction params ((innerShell params.N R eps)ᶜ.indicator u) - interaction params u) /
        innerVolume params.N R eps) (𝓝[>] 0) (𝓝 (-2 * V * lam ^ params.p)) := by
    apply hDlimit.congr
    intro eps
    rw [hDcalc]
    dsimp only [shellAverage, innerVolume]
    ring
  exact ⟨hw, hClimit, hresult⟩

/-- Actual S4a local and interaction jets, with original admissibility and
nontriviality of the independently inserted shell family. -/
theorem outer_shell_cost_limits
    {params : Parameters} {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (hnonneg : NonnegativeAE u) (hnz : NonzeroAE u)
    {R lam V : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0)
    (hVt : UniformShellTrace (outerShell params.N R) (potential params u) V) :
    (∀ eps : ℝ, AdmissibleFunction params (OuterShell.insert u lam (outerShell params.N R eps)) ∧
      NonzeroAE (OuterShell.insert u lam (outerShell params.N R eps))) ∧
    Tendsto (fun eps =>
      (localEnergy params (OuterShell.insert u lam (outerShell params.N R eps)) - localEnergy params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (BoundaryScalar.localCost params.q lam)) ∧
    Tendsto (fun eps =>
      (interaction params (OuterShell.insert u lam (outerShell params.N R eps)) - interaction params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (2 * V * lam ^ params.p)) := by
  have hdata (eps : ℝ) := OuterShell.insert_ball_shell_data hu hp hnonneg hnz hlam R eps hzero
  have hmt : Tendsto (outerVolume params.N R) (𝓝[>] 0) (𝓝 0) := outerVolume_tendsto_zero hR
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness] with eps he
    exact outerVolume_pos hp.1 hR he
  have hClimit : Tendsto (fun eps =>
      (localEnergy params (OuterShell.insert u lam (outerShell params.N R eps)) - localEnergy params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (BoundaryScalar.localCost params.q lam)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hmpos] with eps he
    dsimp only [outerShell]
    rw [(hdata eps).2.2.2.1]
    change BoundaryScalar.localCost params.q lam =
      (outerVolume params.N R eps * BoundaryScalar.localCost params.q lam) / outerVolume params.N R eps
    exact (mul_div_cancel_left₀ _ he.ne').symm
  have hVmeas : AEStronglyMeasurable (potential params u) (lebesgue params.N) :=
    SmallSetInteraction.densityPotential_aestronglyMeasurable
      (absPow_aestronglyMeasurable hu.1.aestronglyMeasurable params.p)
  have hcross := outer_average_tendsto hp.1 hR hVmeas hVt
  have hconstant : UniformShellTrace (outerShell params.N R)
      (fun _ : Space params.N => lam ^ params.p) (lam ^ params.p) := by
    intro eta heta
    refine ⟨1, zero_lt_one, fun _ _ _ => Eventually.of_forall (fun _ _ => ?_)⟩
    simpa only [sub_self, abs_zero] using heta.le
  have hsmall := trace_indicator_selfInteraction_isLittleO hp
    aestronglyMeasurable_const hconstant (outerShell_measurable params.N R)
    (outerShell_volume_finite params.N R) hmpos hmt
  have hlimit := (hcross.const_mul (2 * lam ^ params.p)).add hsmall.tendsto_div_nhds_zero
  have hleq : 2 * lam ^ params.p * V + 0 = 2 * V * lam ^ params.p := by ring
  rw [hleq] at hlimit
  have hDlimit : Tendsto (fun eps =>
      (interaction params (OuterShell.insert u lam (outerShell params.N R eps)) - interaction params u) /
        outerVolume params.N R eps) (𝓝[>] 0) (𝓝 (2 * V * lam ^ params.p)) := by
    apply hlimit.congr
    intro eps
    dsimp only [outerShell]
    rw [(hdata eps).2.2.2.2]
    dsimp only [OuterShell.constantPatch, shellAverage, outerVolume, outerShell]
    ring
  exact ⟨fun eps => ⟨(hdata eps).1, (hdata eps).2.2.1⟩, hClimit, hDlimit⟩

/-- S1-S5 composed for the actual physical shells. Only genuine S0 trace,
support and boundary-equation data remain explicit, with no cost-jet oracle. -/
theorem jump_law_of_boundary_traces
    {params : Parameters} {u : Profile params.N} (hu : IsGroundState params u)
    (hp2 : 2 < params.p) {R lam V : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hzero : ∀ᵐ x ∂lebesgue params.N, x ∉ Metric.ball (0 : Space params.N) R → u x = 0)
    (hut : UniformShellTrace (innerShell params.N R) u lam)
    (hVinner : UniformShellTrace (innerShell params.N R) (potential params u) V)
    (hVouter : UniformShellTrace (outerShell params.N R) (potential params u) V)
    (hV : V = BoundaryScalar.boundaryNonlinearity params.p params.q lam) :
    lam ^ (params.q - 2) = params.q * (params.p - 2) / (2 * (params.q - params.p)) ∧
    lam = BoundaryScalar.jumpValue params.p params.q ∧
    lam = (params.q / 2) ^ (1 / (params.q - 2)) *
      BoundaryScalar.lambdaStar params.p params.q ∧
    BoundaryScalar.lambdaStar params.p params.q < lam ∧
    0 < deriv (BoundaryScalar.boundaryNonlinearity params.p params.q) lam := by
  obtain ⟨hwminus, hCminus, hDminus⟩ := inner_shell_cost_limits hu.isSolution.1 hu.isAdmissible
    hu.isSolution.2.2.1 hR hlam hut hVinner
  obtain ⟨hwplus, hCplus, hDplus⟩ := outer_shell_cost_limits hu.isSolution.1 hu.isAdmissible
    hu.isSolution.2.1 hu.isSolution.2.2.1 hR hlam hzero hVouter
  have hminpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < innerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness, eventually_thickness_lt hR] with eps he her
    exact innerVolume_pos hu.isAdmissible.1 hR he her
  have hpluspos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N R eps := by
    filter_upwards [eventually_positive_thickness] with eps he
    exact outerVolume_pos hu.isAdmissible.1 hR he
  exact hu.boundary_law_of_original_family_cost_limits hp2 hlam hV hwminus
    (Eventually.of_forall hwplus) hminpos hpluspos
    (innerVolume_tendsto_zero hR) (outerVolume_tendsto_zero hR)
    hCminus hCplus hDminus hDplus

end TfcTf000.GroundJump

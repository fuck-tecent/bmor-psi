import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Conjectures.Tfc.Tf008.Pack11
import Conjectures.Tfc.Tf008.Pack12

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual nonnegative near Fatou bound without logarithmic regularity

F040, original shape-proof (5.2). The near energy at alpha=0 is first
treated as its genuine extended nonnegative integral, possibly infinite.
Actual L2 distance, translation isometry and the paid correlation estimate
give pointwise convergence. Fatou supplies the lower bound without a rate
or uniform near seminorm. The original-state consumer pays all positive
alpha integrability and unit moments; it does not assume a liminf bound.
Finiteness of the ball's zero-alpha near integral and the NEGATIVE-coefficient
energy consequence remain separate consumers.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def extendedNearTranslationIntegral {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (criticalNearKernel N alpha z * translationError rho z) ∂lebesgue N

theorem criticalNearIntegrand_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N) (z : Space N) :
    0 ≤ criticalNearKernel N alpha z * translationError rho z := by
  have hK : 0 ≤ criticalNearKernel N alpha z := by
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simpa only [criticalNearKernel, indicator_of_mem hz] using Real.rpow_nonneg (norm_nonneg z) _
    · simp only [criticalNearKernel, indicator_of_notMem hz, le_refl]
  exact mul_nonneg hK (massL2_nonneg _)

theorem nearTranslationIntegral_ofReal_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    ENNReal.ofReal (nearTranslationIntegral alpha rho) = extendedNearTranslationIntegral alpha rho :=
  ofReal_integral_eq_lintegral_ofReal (nearTranslation_integrable hN ha haN hrho)
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg alpha rho z)

theorem criticalNearKernel_tendsto {alpha : ℕ → ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) {N : ℕ} {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => criticalNearKernel N (alpha n) z) atTop (𝓝 (criticalNearKernel N 0 z)) := by
  by_cases hzin : z ∈ Metric.ball (0 : Space N) 1
  · have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
    have hpow := (Real.continuousAt_const_rpow hn).tendsto.comp (ha.sub_const (N : ℝ))
    simpa only [criticalNearKernel, indicator_of_mem hzin, Function.comp_def] using hpow
  · simp only [criticalNearKernel, indicator_of_notMem hzin]
    exact tendsto_const_nhds

/-- This is extended-valued Fatou: even an infinite near liminf is allowed.
Only the alleged actual unit-density L2 limit is a conditional antecedent. -/
theorem critical_near_fatou_of_unit_density_limit {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {rho : ℕ → Profile N} {g : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hapos : ∀ n, 0 < alpha n) (haN : ∀ n, alpha n < (N : ℝ))
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun n => massL2 (rho n - g)) atTop (𝓝 (0 : ℝ))) :
    extendedNearTranslationIntegral 0 g ≤
      liminf (fun n => extendedNearTranslationIntegral (alpha n) (rho n)) atTop := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℕ → Space N → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (criticalNearKernel N (alpha n) z * translationError (rho n) z)
  have hF : ∀ n, AEMeasurable (F n) (lebesgue N) := fun n =>
    (nearTranslation_integrable hN (hapos n) (haN n) (hrho n).1).aemeasurable.ennreal_ofReal
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto (fun n => F n z) atTop
      (𝓝 (ENNReal.ofReal (criticalNearKernel N 0 z * translationError g z))) := by
    filter_upwards [hne] with z hz
    have hK := criticalNearKernel_tendsto ha hz
    have hE := translationError_tendsto_of_unit_density_limit (Eventually.of_forall hrho) hg hMg hlimit z
    exact ENNReal.tendsto_ofReal (hK.mul hE)
  have heq : (∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N) =
      extendedNearTranslationIntegral 0 g := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with z hz
    exact hz.liminf_eq
  calc
    _ = ∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N := heq.symm
    _ ≤ _ := lintegral_liminf_le' hF

/-- Every original critical sequence supplies all finite-integral/unit-mass
inputs. No logarithmic regularity or desired near liminf is assumed. -/
theorem original_ground_critical_near_fatou_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    extendedNearTranslationIntegral 0 (ballTrial N) ≤
      liminf (fun n => ENNReal.ofReal (nearTranslationIntegral (alpha n)
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))))) atTop := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  have hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1 := by
    intro n
    exact ⟨(ground_normalized_density_data (hu n) (by rfl)).1,
      (ground_critical_density_moments (hu n) rfl).2⟩
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have haN : ∀ n, alpha n < (N : ℝ) := fun n => (hu n).isAdmissible.alpha_lt_N
  have hfatou := critical_near_fatou_of_unit_density_limit hN ha hpos haN hrho
    (ballTrial_memLp N 2) (ballTrial_massL2 hN) hlimit
  have heq : (fun n => extendedNearTranslationIntegral (alpha n) (rho n)) =
      (fun n => ENNReal.ofReal (nearTranslationIntegral (alpha n) (rho n))) := by
    funext n
    exact (nearTranslationIntegral_ofReal_eq hN (hpos n) (haN n) (hrho n).1).symm
  rw [heq] at hfatou
  exact hfatou

end TfcTf000.AlphaZero
end S01

section S02
/-!
# Every-original-ground threshold error tends to zero

F040, strict shape-proof Section 2. Nonnegativity of the actual normalized
profile is transported through its genuine positive spatial scale. The
scalar constant is chosen before any alpha/state is selected. The literal
source deficit, already captured for every original ground, then forces
both actual integral errors to zero along an arbitrary filter. No error
limit, compactness, measurable representative or fixed branch is an input.
This is the threshold-error consumer, not yet its centered-ball geometry.
-/

open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.AlphaZero

theorem ground_normalizedProfile_nonnegativeAE {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    NonnegativeAE (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hc := normalizingAmplitude_pos hp had hnz
  have hell := normalizingRadius_pos hp had hnz
  have hnonnegative : NonnegativeAE u := hu.isSolution.2.1
  have hscaled := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space params.N)) hell.ne').ae hnonnegative
  filter_upwards [hscaled] with x hx
  rw [normalizedProfile_apply]
  exact mul_nonneg hc.le hx

theorem ground_normalized_phase_error_integrable {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hq : 2 * params.p < params.q) :
    Integrable (fun x => |(normalizedProfile params u - phaseProfile (normalizedProfile params u)) x| ^ 2)
      (lebesgue params.N) ∧
    Integrable (absPow params.q
      (normalizedProfile params u - phaseProfile (normalizedProfile params u))) (lebesgue params.N) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hs : (2 : ℝ) < 2 * params.p := by linarith [hp.p_gt_one]
  obtain ⟨C, hC, hi2, hiq, hbound⟩ := normalized_phase_error_bound hp
    (normalizedProfile_admissible hp had hnz) (ground_normalizedProfile_nonnegativeAE hu)
    hs hq (normalizedProfile_massL2 hp had hnz)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨hi2, hiq⟩

/-- The same constant controls every alpha and every original ground in
this arbitrary family; both error integrals are literal original quantities. -/
theorem ground_normalized_phase_error_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
      localLq q (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  have hs : (2 : ℝ) < 2 * p := by linarith
  have hPhi := ground_normalized_scalarDeficit_tendsto hN hp hq.le ha hpos hu
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun i => hb.trans_le
      (add_nonneg (massL2_nonneg _) (localLq_nonneg _ _))
  · intro b hb
    let delta : ℝ := min (1 / 4) (b / 32)
    have hd : 0 < delta := lt_min (by norm_num) (by positivity)
    have hdfour : delta ≤ (1 / 4 : ℝ) := min_le_left _ _
    have hdb : delta ≤ b / 32 := min_le_right _ _
    have hdhalf : delta < (1 / 2 : ℝ) := hdfour.trans_lt (by norm_num)
    have hnear : 8 * delta ^ 2 < b / 2 := by
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hdfour)]
    obtain ⟨C, hC, hbound⟩ := normalized_phase_error_bound_uniform hs hq hd hdhalf
    have hsmall : ∀ᶠ i in l, (∫ x, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < (b / 2) / C :=
      hPhi.eventually (eventually_lt_nhds (div_pos (half_pos hb) hC))
    filter_upwards [hu, hsmall] with i hui hi
    have hparams := hui.isAdmissible
    have had := hui.isPohozaevCompetitor.1
    have hnz := hui.isPohozaevCompetitor.2.1
    have hI := (hbound (zeroParameters N p q (alpha i)) rfl hparams
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))
      (normalizedProfile_admissible hparams had hnz) (ground_normalizedProfile_nonnegativeAE hui)
      (normalizedProfile_massL2 hparams had hnz)).2.2
    have htail : C * (∫ x, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < b / 2 := by
      simpa only [mul_comm] using (lt_div_iff₀ hC).mp hi
    have hmargin : 8 * delta ^ 2 + C * (∫ x : Space N, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < b := by
      linarith
    exact hI.trans_lt hmargin

theorem ground_normalized_phase_massL2_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ground_normalized_phase_error_tendsto hN hp hq ha hpos hu) ?_ ?_
  · exact Eventually.of_forall fun _ => massL2_nonneg _
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_right (localLq_nonneg q _)

theorem ground_normalized_phase_localLq_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => localLq q (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ground_normalized_phase_error_tendsto hN hp hq ha hpos hu) ?_ ?_
  · exact Eventually.of_forall fun _ => localLq_nonneg q _
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (massL2_nonneg _)

end TfcTf000.AlphaZero
end S02

section S03
/-!
# G1.2 for the actual original Gamma convolution

The complete angular shell law, actual polar pullback, and integrability of
the actual convolution row give the Newton split. The original radial mass
integrability is proved from L1 density, not an extra assumed moment. The
source-ground proof of L1 density remains distinct for the unpaid p sectors.
The derivative consumer uses interior density continuity; no C2 claim at a
compact-support jump or ODE/BVP uniqueness is made.
-/



open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonConvolution

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonShellBoundary TfcTf000.SmallSetInteraction

/-- The radial mass moment is derived from actual whole-space L1 density. -/
theorem radialDensity_mass_integrable {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N)) :
    IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)) := by
  have hp := polar_average_integrable (by omega : 1 ≤ N) hrho
  have hs : IntegrableOn (fun s => (angularFactor N)⁻¹ * (s ^ (N - 1) *
      ∫ η : UnitSphere N, rho ‖s • η.1‖ ∂angularMeasure N)) (Ioi (0 : ℝ)) :=
    hp.const_mul (angularFactor N)⁻¹
  apply IntegrableOn.congr_fun hs _ measurableSet_Ioi
  intro s hsmem
  have hs0 : 0 < s := mem_Ioi.mp hsmem
  have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
    fun η => norm_positive_smul_sphere η hs0
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  simp only [hn, integral_const, smul_eq_mul, angularMeasure_mass hN]
  rw [← Real.rpow_natCast, hcast]
  field_simp [(angularFactor_pos hN).ne'] <;> ring

/-- The actual nonzero-radius convolution equals G1.2's explicit radial formula.
Only the actual L1 density and local bound at the observation point are inputs. -/
theorem densityPotential_eq_radialPotential {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hrho : Integrable (fun y : Space N => rho ‖y‖) (lebesgue N))
    {x : Space N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    densityPotential N 2 (fun y => rho ‖y‖) x = radialPotential N rho ‖x‖ := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let g : ℝ → ℝ := fun s => s ^ (N - 1) * (kernelShell N x s * rho s)
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have hrow := TfcTf000.PotentialRegularity.densityPotential_row_integrable
    (by omega : 1 ≤ N) (by norm_num : (0 : ℝ) < 2) hNr hrho hlocal
  have hgp := polar_average_integrable (by omega : 1 ≤ N) hrow
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply hgp.congr_fun _ measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hn : ∀ η : UnitSphere N, ‖s • η.1‖ = s :=
      fun η => norm_positive_smul_sphere η hs0
    simp only [hn, integral_mul_const, g, kernelShell]
  have hunion : Ioc (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact lt_trans hr hs
    · intro hs
      by_cases hsr : s ≤ r
      · exact Or.inl ⟨hs, hsr⟩
      · exact Or.inr (lt_of_not_ge hsr)
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro s hs ht
    exact (not_lt_of_ge hs.2) ht
  have hfarSub : Ioi r ⊆ Ioi (0 : ℝ) := fun s hs => lt_trans hr hs
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set hfarSub)
  rw [hunion] at hsplit
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hnear : (∫ s in Ioc (0 : ℝ) r, g s) =
      (r ^ (2 - (N : ℝ)) * radialMass N rho r) / ((N : ℝ) - 2) := by
    rw [radialMass, intervalIntegral.integral_of_le hr.le, ← integral_const_mul, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [g]
    rw [kernelShell_eq_max hN hs.1 x, max_eq_left hs.2, ← Real.rpow_natCast, hcast]
    ring
  have hfar : (∫ s in Ioi r, g s) = radialTail rho r / ((N : ℝ) - 2) := by
    rw [radialTail, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs0 : 0 < s := lt_trans hr hs
    dsimp only [g]
    rw [kernelShell_eq_max hN hs0 x, max_eq_right hs.le]
    have he : ((N - 1 : ℕ) : ℝ) + (2 - (N : ℝ)) = 1 := by rw [hcast]; ring
    have hpow : s ^ (N - 1) * s ^ (2 - (N : ℝ)) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, he, Real.rpow_one]
    calc
      _ = (s ^ (N - 1) * s ^ (2 - (N : ℝ))) *
          (rho s / ((N : ℝ) - 2)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [densityPotential_eq_polar hN hrho hlocal]
  change (∫ s in Ioi (0 : ℝ), g s) = radialPotential N rho r
  rw [hsplit, hnear, hfar, radialPotential]
  ring

/-- The original profile potential is bridged using its a.e. radial density.
The equality to a Newton formula is proved, rather than inserted as a premise. -/
theorem potential_eq_radialPotential_of_ae_radial {params : Parameters} {u : Profile params.N}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) {rho : ℝ → ℝ}
    (hrep : absPow params.p u =ᵐ[lebesgue params.N] fun y => rho ‖y‖)
    (hrho : Integrable (fun y : Space params.N => rho ‖y‖) (lebesgue params.N))
    {x : Space params.N} (hx : x ≠ 0)
    (hlocal : ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖rho ‖y‖‖ ≤ K) :
    potential params u x = radialPotential params.N rho ‖x‖ := by
  calc
    potential params u x = ∫ s in Ioi (0 : ℝ), s ^ (params.N - 1) *
        (kernelShell params.N x s * rho s) :=
      potential_eq_polar_of_ae_radial hN ha hrep hrho hlocal
    _ = densityPotential params.N 2 (fun y => rho ‖y‖) x :=
      (densityPotential_eq_polar hN hrho hlocal).symm
    _ = _ := densityPotential_eq_radialPotential hN hrho hx hlocal

end TfcTf000.NewtonConvolution
end S03

section S04
/-!
# Endpoint continuity and the genuine height primitive

The inverse of the actual clipped mass is continuous on the closed unit
interval.  Its positive derivative is integrable even if unbounded near
s=1, and its integral equals the actual maximum height.  Geometric
level-nullness is explicit and remains to be discharged for original
radial representatives; it is not a premise of a uniqueness theorem.
-/

open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

def NullPositiveLevels {N : ℕ} (sigma : Profile N) : Prop :=
  ∀ h ∈ Ioo 0 (sigma 0), lebesgue N {x | sigma x = h} = 0

def heightSlope {N : ℕ} (sigma : Profile N) (s : ℝ) : ℝ :=
  ((lebesgue N).real {x | height sigma s < sigma x})⁻¹

theorem heightSlope_nonnegative {N : ℕ} (sigma : Profile N) (s : ℝ) :
    0 ≤ heightSlope sigma s := inv_nonneg.mpr ENNReal.toReal_nonneg

theorem height_continuousOn {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0) :
    ContinuousOn (height sigma) (Icc 0 1) := by
  letI : CompactSpace (Icc (0 : ℝ) (sigma 0)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) (sigma 0) ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun h => ⟨heightMass sigma h,
        ⟨heightMass_nonnegative hsigma h.2.1, heightMass_le_one hsigma h.2.1⟩⟩
      invFun := fun s => ⟨height sigma s, height_mem hsigma hcont hzero hmax s.2⟩
      left_inv := fun h => by
        apply Subtype.ext
        exact height_heightMass hsigma hcont h.2
      right_inv := fun s => by
        apply Subtype.ext
        exact heightMass_height hsigma hcont hzero hmax s.2 }
  have hc : Continuous e := by
    have hcI : ContinuousOn (heightMass sigma) (Icc 0 (sigma 0)) :=
      (heightMass_continuousOn hsigma.2.1).mono (fun _ hx => hx.1)
    have hcraw := hcI.restrict
    exact hcraw.subtype_mk _
  have hi : Continuous e.symm := hc.continuous_symm_of_equiv_compact_to_t2
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_subtype_val.comp hi

theorem height_hasDerivAt_slope {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (height sigma) (heightSlope sigma s) s :=
  height_hasDerivAt hsigma hcont hzero hmax hs
    (hlevels _ (height_mem_open hsigma hcont hzero hmax hs))

theorem heightSlope_intervalIntegrable {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    IntervalIntegrable (heightSlope sigma) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
  · simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      height_continuousOn hsigma hcont hzero hmax
  · intro s hs
    simp only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at hs
    exact height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs
  · intro s _
    exact heightSlope_nonnegative sigma s

/-- This also pays the total height mass; no bounded derivative near s=1
is required or silently introduced. -/
theorem heightSlope_integral {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) :
    (∫ s in (0 : ℝ)..1, heightSlope sigma s) = sigma 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (height_continuousOn hsigma hcont hzero hmax)
    (fun s hs => height_hasDerivAt_slope hsigma hcont hzero hmax hlevels hs)
    (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels),
    height_at_one hsigma hcont hzero hmax, height_at_zero hsigma hcont hzero, sub_zero]

theorem heightSlope_primitive {params : Parameters} {sigma : Profile params.N}
    (hsigma : DensityDomain params sigma) (hcont : Continuous sigma)
    (hzero : 0 ≤ sigma 0) (hmax : ∀ x, sigma x ≤ sigma 0)
    (hlevels : NullPositiveLevels sigma) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ s in (0 : ℝ)..t, heightSlope sigma s) = height sigma t := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  have hint : IntervalIntegrable (heightSlope sigma) volume 0 t :=
    (heightSlope_intervalIntegrable hsigma hcont hzero hmax hlevels).mono_set (by
      simpa only [uIcc_of_le ht.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsub)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((height_continuousOn hsigma hcont hzero hmax).mono hsub)
    (fun s hs => height_hasDerivAt_slope hsigma hcont hzero hmax hlevels
      ⟨hs.1, hs.2.trans_le ht.2⟩) hint,
    height_at_zero hsigma hcont hzero, sub_zero]

end TfcTf000.P2Mass
end S04

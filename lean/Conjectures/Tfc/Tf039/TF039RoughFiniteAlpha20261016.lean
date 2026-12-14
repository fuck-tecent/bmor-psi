import Conjectures.Tfc.Tf039.CriticalProfileDensityEuler
import Conjectures.Tfc.Tf039.CriticalProfileFiniteAlpha
import Conjectures.Tfc.Tf039.P2MassInteractionConcavity
import Conjectures.Tfc.Tf039.TF039RoughReconstruction20261016

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
TF039 rough full-M1 positive-alpha excess, diagnostic source only.

This uncompiled diagnostic draft attempts the complete load-bearing exact
excess identity. It must not enter a production package or earn proof credit
until the guarded trust-zero command and independent reviews pass. The frozen
public contract is proposed-heads-v2.md.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.TF039RoughFiniteAlpha20261016

open CriticalAlphaZeroFullM1FinitePart20261013
open TF039RoughReconstruction20261016

/-- The literal ball-distance chord defect in source (4.4). -/
def roughChordDefect (N : ℕ) (rho0 rho1 : Profile N)
    (theta d : ℝ) (st : ℝ × ℝ) : ℝ :=
  let a0 := roughSlope rho0 st.1
  let a1 := roughSlope rho1 st.1
  let b0 := roughSlope rho0 st.2
  let b1 := roughSlope rho1 st.2
  (1 - theta) * P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N a0 / d) (P2Mass.ballRadius N b0 / d) +
    theta * P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N a1 / d) (P2Mass.ballRadius N b1 / d) -
    P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N ((1 - theta) * a0 + theta * a1) / d)
      (P2Mass.ballRadius N ((1 - theta) * b0 + theta * b1) / d)

/-- Full M1 pays the original p=2,q=4 density domain for every 0<alpha<N. -/
theorem fullM1_densityDomain {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho : Profile N} (hrho : FullUnitDensity rho) :
    P2Mass.DensityDomain (AlphaZero.zeroParameters N 2 4 alpha) rho := by
  have _ : 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) := ⟨hN, ha, haN⟩
  refine ⟨hrho.nonnegative, memLp_one_iff_integrable.mp hrho.memLp_one,
    hrho.mass, ?_⟩
  have hexp : ENNReal.ofReal
      (P2Mass.entropyExponent (AlphaZero.zeroParameters N 2 4 alpha)) = 2 := by
    norm_num [P2Mass.entropyExponent, AlphaZero.zeroParameters]
  rw [hexp]
  exact hrho.memLp_two

/-- The literal Gamma pair interaction, not a substitute probability energy. -/
theorem densityInteraction_eq_rieszDensityEnergy {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho : Profile N} (hrho : FullUnitDensity rho) :
    P2Mass.densityInteraction (AlphaZero.zeroParameters N 2 4 alpha) rho =
      CriticalProfile.rieszDensityEnergy N alpha rho := by
  have hparams : (AlphaZero.zeroParameters N 2 4 alpha).IsAdmissible := by
    have hac : alpha < (N : ℝ) * ((2 : ℝ) - 1) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using haN
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      (CriticalProfile.criticalParameters_isAdmissible hN
        (by norm_num : (1 : ℝ) < 2) ha haN hac)
  rw [P2Mass.densityInteraction_eq_double hparams rfl
    (fullM1_densityDomain hN ha haN hrho) (A := 1) zero_lt_one]
  unfold CriticalProfile.rieszDensityEnergy AlphaZero.pairEnergy AlphaZero.pairIntegrand
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by
    dsimp only [AlphaZero.zeroParameters]
    exact (mul_assoc (rho z.1)
      (rieszKernel N alpha (z.1 - z.2)) (rho z.2)).symm)

/-- All-dimensional convexity gives a nonnegative height-pair defect. -/
theorem roughChordDefect_nonnegative {N : ℕ} (hN : 1 ≤ N)
    {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1)
    {d : ℝ} (hd : 0 < d) {st : ℝ × ℝ}
    (hs : st.1 ∈ Set.Ioo (0 : ℝ) 1)
    (ht : st.2 ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ roughChordDefect N rho0 rho1 theta d st := by
  have h0s := (roughSlope_data h0).2.2 st.1 hs
  have h1s := (roughSlope_data h1).2.2 st.1 hs
  have h0t := (roughSlope_data h0).2.2 st.2 ht
  have h1t := (roughSlope_data h1).2.2 st.2 ht
  have hc := P2Mass.scaled_ball_pair_time_convex hN h0s h1s h0t h1t htheta hd
  unfold roughChordDefect
  dsimp only
  linarith only [hc]

/-- Exact finite-alpha excess: the common mass term is canceled only inside
    the already finite distance integral. -/
theorem roughCurve_finiteAlpha_excess_identity {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1)
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    CriticalProfile.rieszDensityEnergy N alpha (roughCurve rho0 rho1 theta) -
        ((1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
          theta * CriticalProfile.rieszDensityEnergy N alpha rho1) =
      ∫ d in Set.Ioi (0 : ℝ),
        P2Mass.rieszDistanceWeight N alpha d *
          (∫ st : ℝ × ℝ, roughChordDefect N rho0 rho1 theta d st
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
              (volume.restrict (Set.Ioo (0 : ℝ) 1)))) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 4 alpha
  let k0 : ℝ → ℝ := roughSlope rho0
  let k1 : ℝ → ℝ := roughSlope rho1
  let kt : ℝ → ℝ := fun s => (1 - theta) * k0 s + theta * k1 s
  let tau : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let mu : Measure (ℝ × ℝ) := tau.prod tau
  let W : ℝ → ℝ := P2Mass.rieszDistanceWeight N alpha
  let c0 : Profile N := roughCurve rho0 rho1 0
  let c1 : Profile N := roughCurve rho0 rho1 1
  let ct : Profile N := roughCurve rho0 rho1 theta
  let F0 : ℝ → ℝ := fun d => W d * P2Mass.densityNearDistance params c0 d
  let F1 : ℝ → ℝ := fun d => W d * P2Mass.densityNearDistance params c1 d
  let Ft : ℝ → ℝ := fun d => W d * P2Mass.densityNearDistance params ct d
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have ht1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hparams : params.IsAdmissible := by
    dsimp only [params]
    have hac : alpha < (N : ℝ) * ((2 : ℝ) - 1) := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using haN
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      (CriticalProfile.criticalParameters_isAdmissible hN
        (by norm_num : (1 : ℝ) < 2) ha haN hac)
  have hc0M1 : FullUnitDensity c0 := (roughCurve_fullM1 hN h0 h1 ht0).1
  have hc1M1 : FullUnitDensity c1 := (roughCurve_fullM1 hN h0 h1 ht1).1
  have hctM1 : FullUnitDensity ct := (roughCurve_fullM1 hN h0 h1 htheta).1
  have hd0 : P2Mass.DensityDomain params c0 := fullM1_densityDomain hN ha haN hc0M1
  have hd1 : P2Mass.DensityDomain params c1 := fullM1_densityDomain hN ha haN hc1M1
  have hdt : P2Mass.DensityDomain params ct := fullM1_densityDomain hN ha haN hctM1
  have hrow0 : IntegrableOn F0 (Set.Ioi (0 : ℝ)) :=
    P2Mass.densityDistanceLayer_outer_integrable hparams rfl hd0
  have hrow1 : IntegrableOn F1 (Set.Ioi (0 : ℝ)) :=
    P2Mass.densityDistanceLayer_outer_integrable hparams rfl hd1
  have hrowt : IntegrableOn Ft (Set.Ioi (0 : ℝ)) :=
    P2Mass.densityDistanceLayer_outer_integrable hparams rfl hdt
  have he0 : CriticalProfile.rieszDensityEnergy N alpha rho0 =
      CriticalProfile.rieszDensityEnergy N alpha c0 :=
    (CriticalProfile.rieszDensityEnergy_congr_ae
      (roughCurve_endpoints hN h0 h1 hc0 hc1).1 alpha).symm
  have he1 : CriticalProfile.rieszDensityEnergy N alpha rho1 =
      CriticalProfile.rieszDensityEnergy N alpha c1 :=
    (CriticalProfile.rieszDensityEnergy_congr_ae
      (roughCurve_endpoints hN h0 h1 hc0 hc1).2 alpha).symm
  have hD0 : CriticalProfile.rieszDensityEnergy N alpha c0 =
      ∫ d in Set.Ioi (0 : ℝ), F0 d := by
    calc
      _ = P2Mass.densityInteraction params c0 :=
        (densityInteraction_eq_rieszDensityEnergy hN ha haN hc0M1).symm
      _ = _ := P2Mass.densityInteraction_eq_distance_layers hparams rfl hd0
  have hD1 : CriticalProfile.rieszDensityEnergy N alpha c1 =
      ∫ d in Set.Ioi (0 : ℝ), F1 d := by
    calc
      _ = P2Mass.densityInteraction params c1 :=
        (densityInteraction_eq_rieszDensityEnergy hN ha haN hc1M1).symm
      _ = _ := P2Mass.densityInteraction_eq_distance_layers hparams rfl hd1
  have hDt : CriticalProfile.rieszDensityEnergy N alpha ct =
      ∫ d in Set.Ioi (0 : ℝ), Ft d := by
    calc
      _ = P2Mass.densityInteraction params ct :=
        (densityInteraction_eq_rieszDensityEnergy hN ha haN hctM1).symm
      _ = _ := P2Mass.densityInteraction_eq_distance_layers hparams rfl hdt
  have hk0 : Measurable k0 := (roughSlope_data h0).1
  have hk1 : Measurable k1 := (roughSlope_data h1).1
  have hk0pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < k0 s := (roughSlope_data h0).2.2
  have hk1pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < k1 s := (roughSlope_data h1).2.2
  have hkt : Measurable kt := (measurable_const.mul hk0).add (measurable_const.mul hk1)
  have hktpos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < kt s := by
    intro s hs
    exact P2Mass.positive_affine_input (hk0pos s hs) (hk1pos s hs) htheta
  have hcurve0 : c0 = P2Mass.layerCurve N k0 := by
    dsimp only [c0, roughCurve]
    congr 1
    funext s
    dsimp only [k0]
    ring
  have hcurve1 : c1 = P2Mass.layerCurve N k1 := by
    dsimp only [c1, roughCurve]
    congr 1
    funext s
    dsimp only [k1]
    ring
  have hcurvet : ct = P2Mass.layerCurve N kt := rfl
  have hnear (d : ℝ) (hd : 0 < d) :
      P2Mass.densityNearDistance params ct d -
        ((1 - theta) * P2Mass.densityNearDistance params c0 d +
          theta * P2Mass.densityNearDistance params c1 d) =
        ∫ st : ℝ × ℝ, roughChordDefect N rho0 rho1 theta d st ∂mu := by
    have hnear0 := P2Mass.densityNearDistance_layerCurve_eq_height_average
      (params := params) hN hk0 hk0pos hd
    have hnear1 := P2Mass.densityNearDistance_layerCurve_eq_height_average
      (params := params) hN hk1 hk1pos hd
    have hneart := P2Mass.densityNearDistance_layerCurve_eq_height_average
      (params := params) hN hkt hktpos hd
    have hnear0' : P2Mass.densityNearDistance params c0 d =
        ∫ st : ℝ × ℝ,
          1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (k0 st.1) / d)
            (P2Mass.ballRadius N (k0 st.2) / d) ∂mu := by
      simpa [c0, roughCurve, k0, params, AlphaZero.zeroParameters, mu, tau] using hnear0
    have hnear1' : P2Mass.densityNearDistance params c1 d =
        ∫ st : ℝ × ℝ,
          1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (k1 st.1) / d)
            (P2Mass.ballRadius N (k1 st.2) / d) ∂mu := by
      simpa [c1, roughCurve, k1, params, AlphaZero.zeroParameters, mu, tau] using hnear1
    have hneart' : P2Mass.densityNearDistance params ct d =
        ∫ st : ℝ × ℝ,
          1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (kt st.1) / d)
            (P2Mass.ballRadius N (kt st.2) / d) ∂mu := by
      simpa [ct, roughCurve, kt, params, AlphaZero.zeroParameters, mu, tau] using hneart
    rw [hnear0', hnear1', hneart']
    have hi0 := P2Mass.height_scaled_near_integrable hN hk0 hk0 hk0pos hk0pos hd
    have hi1 := P2Mass.height_scaled_near_integrable hN hk1 hk1 hk1pos hk1pos hd
    have hit := P2Mass.height_scaled_near_integrable hN hkt hkt hktpos hktpos hd
    let g0 : ℝ × ℝ → ℝ := fun st =>
      1 - P2Mass.ballPairInteraction N
        (P2Mass.ballRadius N (k0 st.1) / d) (P2Mass.ballRadius N (k0 st.2) / d)
    let g1 : ℝ × ℝ → ℝ := fun st =>
      1 - P2Mass.ballPairInteraction N
        (P2Mass.ballRadius N (k1 st.1) / d) (P2Mass.ballRadius N (k1 st.2) / d)
    let gt : ℝ × ℝ → ℝ := fun st =>
      1 - P2Mass.ballPairInteraction N
        (P2Mass.ballRadius N (kt st.1) / d) (P2Mass.ballRadius N (kt st.2) / d)
    have hg0 : Integrable g0 mu := by simpa only [g0, mu, tau] using hi0
    have hg1 : Integrable g1 mu := by simpa only [g1, mu, tau] using hi1
    have hgt : Integrable gt mu := by simpa only [gt, mu, tau] using hit
    have hsum : (∫ st : ℝ × ℝ, (1 - theta) * g0 st + theta * g1 st ∂mu) =
        (1 - theta) * (∫ st : ℝ × ℝ, g0 st ∂mu) +
          theta * (∫ st : ℝ × ℝ, g1 st ∂mu) := by
      calc
        _ = (∫ st : ℝ × ℝ, (1 - theta) * g0 st ∂mu) +
              (∫ st : ℝ × ℝ, theta * g1 st ∂mu) := by
          simpa only [Pi.add_apply] using
            (integral_add (hg0.const_mul (1 - theta)) (hg1.const_mul theta))
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    have hsub : (∫ st : ℝ × ℝ,
        gt st - ((1 - theta) * g0 st + theta * g1 st) ∂mu) =
          (∫ st : ℝ × ℝ, gt st ∂mu) -
            (∫ st : ℝ × ℝ, (1 - theta) * g0 st + theta * g1 st ∂mu) := by
      simpa only [Pi.sub_apply, Pi.add_apply] using
        (integral_sub hgt ((hg0.const_mul (1 - theta)).add (hg1.const_mul theta)))
    have hlin : (∫ st : ℝ × ℝ, gt st ∂mu) -
        ((1 - theta) * (∫ st : ℝ × ℝ, g0 st ∂mu) +
          theta * (∫ st : ℝ × ℝ, g1 st ∂mu)) =
          ∫ st : ℝ × ℝ, gt st - ((1 - theta) * g0 st + theta * g1 st) ∂mu := by
      calc
        _ = (∫ st : ℝ × ℝ, gt st ∂mu) -
              (∫ st : ℝ × ℝ, (1 - theta) * g0 st + theta * g1 st ∂mu) := by
          rw [hsum]
        _ = _ := hsub.symm
    calc
      _ = ∫ st : ℝ × ℝ,
          (1 - P2Mass.ballPairInteraction N
              (P2Mass.ballRadius N (kt st.1) / d)
              (P2Mass.ballRadius N (kt st.2) / d)) -
            ((1 - theta) * (1 - P2Mass.ballPairInteraction N
              (P2Mass.ballRadius N (k0 st.1) / d)
              (P2Mass.ballRadius N (k0 st.2) / d)) +
              theta * (1 - P2Mass.ballPairInteraction N
              (P2Mass.ballRadius N (k1 st.1) / d)
              (P2Mass.ballRadius N (k1 st.2) / d))) ∂mu := by
        simpa only [g0, g1, gt] using hlin
      _ = ∫ st : ℝ × ℝ, roughChordDefect N rho0 rho1 theta d st ∂mu := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun st => by
          dsimp only [roughChordDefect, k0, k1, kt]
          ring)
  have houter :
      (∫ d in Set.Ioi (0 : ℝ), Ft d) -
          ((1 - theta) * (∫ d in Set.Ioi (0 : ℝ), F0 d) +
            theta * (∫ d in Set.Ioi (0 : ℝ), F1 d)) =
        ∫ d in Set.Ioi (0 : ℝ), Ft d - ((1 - theta) * F0 d + theta * F1 d) := by
    have hsum : (∫ d in Set.Ioi (0 : ℝ), (1 - theta) * F0 d + theta * F1 d) =
        (1 - theta) * (∫ d in Set.Ioi (0 : ℝ), F0 d) +
          theta * (∫ d in Set.Ioi (0 : ℝ), F1 d) := by
      calc
        _ = (∫ d in Set.Ioi (0 : ℝ), (1 - theta) * F0 d) +
              (∫ d in Set.Ioi (0 : ℝ), theta * F1 d) := by
          simpa only [Pi.add_apply] using
            (integral_add (hrow0.const_mul (1 - theta)) (hrow1.const_mul theta))
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    have hsub : (∫ d in Set.Ioi (0 : ℝ),
        Ft d - ((1 - theta) * F0 d + theta * F1 d)) =
          (∫ d in Set.Ioi (0 : ℝ), Ft d) -
            (∫ d in Set.Ioi (0 : ℝ), (1 - theta) * F0 d + theta * F1 d) := by
      simpa only [Pi.sub_apply, Pi.add_apply] using
        (integral_sub hrowt ((hrow0.const_mul (1 - theta)).add (hrow1.const_mul theta)))
    calc
      _ = (∫ d in Set.Ioi (0 : ℝ), Ft d) -
            (∫ d in Set.Ioi (0 : ℝ), (1 - theta) * F0 d + theta * F1 d) := by
        rw [hsum]
      _ = _ := hsub.symm
  calc
    CriticalProfile.rieszDensityEnergy N alpha ct -
        ((1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
          theta * CriticalProfile.rieszDensityEnergy N alpha rho1) =
        (∫ d in Set.Ioi (0 : ℝ), Ft d) -
          ((1 - theta) * (∫ d in Set.Ioi (0 : ℝ), F0 d) +
            theta * (∫ d in Set.Ioi (0 : ℝ), F1 d)) := by
      rw [he0, he1, hD0, hD1, hDt]
    _ = ∫ d in Set.Ioi (0 : ℝ), Ft d - ((1 - theta) * F0 d + theta * F1 d) :=
      houter
    _ = ∫ d in Set.Ioi (0 : ℝ),
          P2Mass.rieszDistanceWeight N alpha d *
            (∫ st : ℝ × ℝ, roughChordDefect N rho0 rho1 theta d st ∂mu) := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_mem measurableSet_Ioi :
        ∀ᵐ d : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), d ∈ Set.Ioi (0 : ℝ))]
        with d hd
      dsimp only [Ft, F0, F1, W]
      calc
        _ = P2Mass.rieszDistanceWeight N alpha d *
              (P2Mass.densityNearDistance params ct d -
                ((1 - theta) * P2Mass.densityNearDistance params c0 d +
                  theta * P2Mass.densityNearDistance params c1 d)) := by ring
        _ = _ := by rw [hnear d hd]

/-- Source Section 4 chord, derived from the nonnegative exact excess. -/
theorem roughCurve_finiteAlpha_chord {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1)
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    (1 - theta) * CriticalProfile.rieszDensityEnergy N alpha rho0 +
        theta * CriticalProfile.rieszDensityEnergy N alpha rho1 ≤
      CriticalProfile.rieszDensityEnergy N alpha (roughCurve rho0 rho1 theta) := by
  have hex := roughCurve_finiteAlpha_excess_identity hN ha haN h0 h1 hc0 hc1 htheta
  have hweight : 0 ≤ ∫ d in Set.Ioi (0 : ℝ),
      P2Mass.rieszDistanceWeight N alpha d *
        (∫ st : ℝ × ℝ, roughChordDefect N rho0 rho1 theta d st
          ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
            (volume.restrict (Set.Ioo (0 : ℝ) 1)))) := by
    apply integral_nonneg_of_ae
    filter_upwards [(ae_restrict_mem measurableSet_Ioi :
      ∀ᵐ d : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), d ∈ Set.Ioi (0 : ℝ))]
      with d hd
    have hw : 0 ≤ P2Mass.rieszDistanceWeight N alpha d :=
      (P2Mass.rieszDistanceWeight_pos ha haN hd).le
    apply mul_nonneg hw
    let tau : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    have hmem : ∀ᵐ s ∂tau, s ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := tau) (ν := tau)).ae hmem
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := tau) (ν := tau)).ae hmem
    apply integral_nonneg_of_ae
    filter_upwards [hfst, hsnd] with st hs ht
    exact roughChordDefect_nonnegative hN h0 h1 htheta hd hs ht
  linarith only [hex, hweight]

/-- Source Section 5.6 quotient chord; its midpoint near form is still open. -/
theorem roughCurve_alpha_quotient_chord {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho0 rho1 : Profile N}
    (h0 : FullUnitDensity rho0) (h1 : FullUnitDensity rho1)
    (hc0 : CriticalProfile.CenteredRadial rho0)
    (hc1 : CriticalProfile.CenteredRadial rho1)
    {theta : ℝ} (htheta : theta ∈ Set.Icc (0 : ℝ) 1) :
    (1 - CriticalProfile.rieszDensityEnergy N alpha
        (roughCurve rho0 rho1 theta)) / alpha ≤
      (1 - theta) * ((1 - CriticalProfile.rieszDensityEnergy N alpha rho0) / alpha) +
        theta * ((1 - CriticalProfile.rieszDensityEnergy N alpha rho1) / alpha) := by
  have h := roughCurve_finiteAlpha_chord hN ha haN h0 h1 hc0 hc1 htheta
  have hnum : 1 - CriticalProfile.rieszDensityEnergy N alpha
      (roughCurve rho0 rho1 theta) ≤
        (1 - theta) * (1 - CriticalProfile.rieszDensityEnergy N alpha rho0) +
          theta * (1 - CriticalProfile.rieszDensityEnergy N alpha rho1) := by
    nlinarith only [h]
  calc
    _ ≤ ((1 - theta) * (1 - CriticalProfile.rieszDensityEnergy N alpha rho0) +
          theta * (1 - CriticalProfile.rieszDensityEnergy N alpha rho1)) / alpha :=
      div_le_div_of_nonneg_right hnum ha.le
    _ = _ := by ring

end TfcTf000.TF039RoughFiniteAlpha20261016

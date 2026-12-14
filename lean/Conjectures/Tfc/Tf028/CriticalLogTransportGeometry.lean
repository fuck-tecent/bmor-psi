import Conjectures.Tfc.Tf028.CriticalLogRadialEndpointJets
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Piecewise

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace TfcTf000.CriticalLog

/-- The actual origin assignment, rather than an off-range inverse value. -/
def radialTransportRatio (a0 : ℝ) (tau : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then a0 else tau r / r

/-- Both true endpoint slopes are assigned to the actual interior derivative. -/
def radialTransportSlope (R a0 aR : ℝ) (tau : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then a0 else if r = R then aR else deriv tau r

def radialTransportJacobian (N : ℕ) (R a0 aR : ℝ)
    (tau : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialTransportRatio a0 tau r) ^ (N - 1) *
    radialTransportSlope R a0 aR tau r

def radialLogDivergencePrimitive (N : ℕ) (phi : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else
    (∫ s : ℝ in (0 : ℝ)..r, Real.log (phi s) * s ^ (N - 1)) / r ^ (N - 1)

private theorem continuousOn_Icc_of_interior_limits {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo (0 : ℝ) R))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hRlim : Tendsto f (𝓝[<] R) (𝓝 (f R))) :
    ContinuousOn f (Icc (0 : ℝ) R) := by
  have hc : ContinuousOn (extendFrom (Ioo (0 : ℝ) R) f) (Icc (0 : ℝ) R) :=
    continuousOn_Icc_extendFrom_Ioo hf h0 hRlim
  apply hc.congr
  intro r hr
  have hcl : r ∈ closure (Ioo (0 : ℝ) R) := by
    rw [closure_Ioo hR.ne]
    exact hr
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with (rfl | rfl | hi)
  · exact (extendFrom_eq hcl
      (h0.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self))).symm
  · exact (extendFrom_eq hcl
      (hRlim.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self))).symm
  · exact (extendFrom_extends hf r hi).symm

private theorem log_tangent_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a ≤ Real.log b + (a - b) / b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have hid : a / b - 1 = (a - b) / b := by
    field_simp [hb.ne']
    <;> ring
  rw [hid] at h
  linarith only [h]

/-- Source closed-support geometry, with true endpoint derivatives and a
derived tau-power integral. No prescribed Jacobian identity is an input. -/
theorem radialTransport_closed_geometry {N : ℕ} (hN : 1 ≤ N)
    {R R2 a0 aR : ℝ} (hR : 0 < R) (hR2 : 0 < R2)
    (ha0 : 0 < a0) (haR : 0 < aR) {tau : ℝ → ℝ}
    (ht0 : tau 0 = 0) (htR : tau R = R2)
    (hct : ContinuousOn tau (Icc (0 : ℝ) R))
    (hmt : StrictMonoOn tau (Icc (0 : ℝ) R))
    (hdt : DifferentiableOn ℝ tau (Ioo (0 : ℝ) R))
    (hcd : ContinuousOn (deriv tau) (Ioo (0 : ℝ) R))
    (hpd : ∀ r ∈ Ioo (0 : ℝ) R, 0 < deriv tau r)
    (hq0 : Tendsto (fun r : ℝ => tau r / r) (𝓝[>] 0) (𝓝 a0))
    (hd0 : Tendsto (deriv tau) (𝓝[>] 0) (𝓝 a0))
    (hdR : Tendsto (deriv tau) (𝓝[<] R) (𝓝 aR)) :
    let Q := radialTransportRatio a0 tau
    let D := radialTransportSlope R a0 aR tau
    let phi := radialTransportJacobian N R a0 aR tau
    ContinuousOn Q (Icc (0 : ℝ) R) ∧
    ContinuousOn D (Icc (0 : ℝ) R) ∧
    ContinuousOn phi (Icc (0 : ℝ) R) ∧
    (∀ r ∈ Icc (0 : ℝ) R, HasDerivWithinAt tau (D r) (Icc (0 : ℝ) R) r) ∧
    (∀ r ∈ Icc (0 : ℝ) R, 0 < Q r ∧ 0 < D r ∧ 0 < phi r) ∧
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ r ∈ Icc (0 : ℝ) R,
      lo ≤ Q r ∧ Q r ≤ hi ∧ lo ≤ D r ∧ D r ≤ hi ∧
      lo ≤ phi r ∧ phi r ≤ hi) ∧
    (∀ r ∈ Icc (0 : ℝ) R,
      (tau r) ^ N = (N : ℝ) *
        ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1)) := by
  let Q : ℝ → ℝ := radialTransportRatio a0 tau
  let D : ℝ → ℝ := radialTransportSlope R a0 aR tau
  let phi : ℝ → ℝ := radialTransportJacobian N R a0 aR tau
  have hQ0 : Q 0 = a0 := by simp only [Q, radialTransportRatio, if_pos rfl, if_true]
  have hD0 : D 0 = a0 := by simp only [D, radialTransportSlope, if_pos rfl, if_true]
  have hDR : D R = aR := by
    simp only [D, radialTransportSlope, hR.ne', if_false, if_pos rfl, if_true]
  have hQR : Q R = R2 / R := by
    simp only [Q, radialTransportRatio, hR.ne', if_false, htR]
  have hQi (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) : Q r = tau r / r := by
    simp only [Q, radialTransportRatio, hr.1.ne', if_false]
  have hDi (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) : D r = deriv tau r := by
    simp only [D, radialTransportSlope, hr.1.ne', hr.2.ne, if_false]
  have hQci : ContinuousOn Q (Ioo (0 : ℝ) R) := by
    have hc : ContinuousOn (fun r : ℝ => tau r / r) (Ioo (0 : ℝ) R) :=
      (hct.mono Ioo_subset_Icc_self).div continuousOn_id (fun r hr => hr.1.ne')
    exact hc.congr hQi
  have hDci : ContinuousOn D (Ioo (0 : ℝ) R) :=
    hcd.congr hDi
  have hQlim0 : Tendsto Q (𝓝[>] 0) (𝓝 (Q 0)) := by
    rw [hQ0]
    apply hq0.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact (hQi r hr).symm
  have hDlim0 : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) := by
    rw [hD0]
    apply hd0.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact (hDi r hr).symm
  have htlimR : Tendsto tau (𝓝[<] R) (𝓝 R2) := by
    have hc := (hct R ⟨hR.le, le_rfl⟩).mono Ioo_subset_Icc_self
    simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hR, htR] using hc
  have hQlimR : Tendsto Q (𝓝[<] R) (𝓝 (Q R)) := by
    rw [hQR]
    have hlim : Tendsto (fun r : ℝ => tau r / r) (𝓝[<] R) (𝓝 (R2 / R)) :=
      htlimR.div (tendsto_id.mono_left nhdsWithin_le_nhds) hR.ne'
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact (hQi r hr).symm
  have hDlimR : Tendsto D (𝓝[<] R) (𝓝 (D R)) := by
    rw [hDR]
    apply hdR.congr'
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact (hDi r hr).symm
  have hQc : ContinuousOn Q (Icc (0 : ℝ) R) :=
    continuousOn_Icc_of_interior_limits hR hQci hQlim0 hQlimR
  have hDc : ContinuousOn D (Icc (0 : ℝ) R) :=
    continuousOn_Icc_of_interior_limits hR hDci hDlim0 hDlimR
  have hpc : ContinuousOn phi (Icc (0 : ℝ) R) :=
    (hQc.pow (N - 1)).mul hDc
  have hDwithin : ∀ r ∈ Icc (0 : ℝ) R,
      HasDerivWithinAt tau (D r) (Icc (0 : ℝ) R) r := by
    intro r hr
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with (hr0 | hrR | hi)
    · rw [hr0, hD0]
      have hc : ContinuousWithinAt tau (Ioo (0 : ℝ) R) 0 :=
        (hct 0 ⟨le_rfl, hR.le⟩).mono Ioo_subset_Icc_self
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdt hc
        (Ioo_mem_nhdsGT hR) hd0).mono Icc_subset_Ici_self
    · rw [hrR, hDR]
      have hc : ContinuousWithinAt tau (Ioo (0 : ℝ) R) R :=
        (hct R ⟨hR.le, le_rfl⟩).mono Ioo_subset_Icc_self
      exact (hasDerivWithinAt_Iic_of_tendsto_deriv hdt hc
        (Ioo_mem_nhdsLT hR) hdR).mono Icc_subset_Iic_self
    · rw [hDi r hi]
      exact ((hdt r hi).differentiableAt
        (isOpen_Ioo.mem_nhds hi)).hasDerivAt.hasDerivWithinAt
  have hpos : ∀ r ∈ Icc (0 : ℝ) R, 0 < Q r ∧ 0 < D r ∧ 0 < phi r := by
    intro r hr
    have hq : 0 < Q r := by
      by_cases hz : r = 0
      · simpa only [hz, hQ0] using ha0
      · have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hz)
        have htp : 0 < tau r := by
          simpa only [ht0] using
            hmt (show (0 : ℝ) ∈ Icc 0 R from ⟨le_rfl, hR.le⟩) hr hrp
        simp only [Q, radialTransportRatio, hz, if_false]
        exact div_pos htp hrp
    have hd : 0 < D r := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with (rfl | rfl | hi)
      · simpa only [hD0] using ha0
      · simpa only [hDR] using haR
      · rw [hDi r hi]
        exact hpd r hi
    exact ⟨hq, hd, mul_pos (pow_pos hq (N - 1)) hd⟩
  have hne : (Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR.le⟩
  obtain ⟨qmin, hqmin, hqlo⟩ := isCompact_Icc.exists_isMinOn hne hQc
  obtain ⟨dmin, hdmin, hdlo⟩ := isCompact_Icc.exists_isMinOn hne hDc
  obtain ⟨pmin, hpmin, hplo⟩ := isCompact_Icc.exists_isMinOn hne hpc
  obtain ⟨qmax, hqmax, hqhi⟩ := isCompact_Icc.exists_isMaxOn hne hQc
  obtain ⟨dmax, hdmax, hdhi⟩ := isCompact_Icc.exists_isMaxOn hne hDc
  obtain ⟨pmax, hpmax, hphi⟩ := isCompact_Icc.exists_isMaxOn hne hpc
  have hbds : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ r ∈ Icc (0 : ℝ) R,
      lo ≤ Q r ∧ Q r ≤ hi ∧ lo ≤ D r ∧ D r ≤ hi ∧
      lo ≤ phi r ∧ phi r ≤ hi := by
    let lo : ℝ := min (Q qmin) (min (D dmin) (phi pmin))
    let hi : ℝ := max (Q qmax) (max (D dmax) (phi pmax))
    refine ⟨lo, hi, ?_, ?_, ?_⟩
    · exact lt_min (hpos qmin hqmin).1
        (lt_min (hpos dmin hdmin).2.1 (hpos pmin hpmin).2.2)
    · exact lt_of_lt_of_le (hpos qmax hqmax).1 (le_max_left _ _)
    · intro r hr
      refine ⟨(min_le_left _ _).trans (hqlo hr), (hqhi hr).trans (le_max_left _ _),
        ?_, ?_, ?_, ?_⟩
      · exact (le_trans (min_le_right _ _) (min_le_left _ _)).trans (hdlo hr)
      · exact (hdhi hr).trans (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact (le_trans (min_le_right _ _) (min_le_right _ _)).trans (hplo hr)
      · exact (hphi hr).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hnz : N ≠ 0 := by omega
  have hpower : ∀ r ∈ Icc (0 : ℝ) R,
      (tau r) ^ N = (N : ℝ) *
        ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1) := by
    intro r hr
    let F : ℝ → ℝ := fun s => (tau s) ^ N
    let F' : ℝ → ℝ := fun s => (N : ℝ) * phi s * s ^ (N - 1)
    have hFc : ContinuousOn F (Icc (0 : ℝ) r) :=
      (hct.pow N).mono (Icc_subset_Icc_right hr.2)
    have hF'c : ContinuousOn F' (Icc (0 : ℝ) r) :=
      ((hpc.const_mul (N : ℝ)).mul (continuousOn_id.pow (N - 1))).mono
        (Icc_subset_Icc_right hr.2)
    have hF'd : ∀ s ∈ Ioo (0 : ℝ) r, HasDerivAt F (F' s) s := by
      intro s hs
      have hsi : s ∈ Ioo (0 : ℝ) R := ⟨hs.1, hs.2.trans_le hr.2⟩
      have hd : HasDerivAt tau (deriv tau s) s :=
        ((hdt s hsi).differentiableAt (isOpen_Ioo.mem_nhds hsi)).hasDerivAt
      have hdp : HasDerivAt F ((N : ℝ) * (tau s) ^ (N - 1) * deriv tau s) s := by
        have hraw := hd.fun_pow N
        change HasFDerivAt F (ContinuousLinearMap.toSpanSingleton ℝ
          ((N : ℝ) * (tau s) ^ (N - 1) * deriv tau s)) s
        apply HasFDerivAt.of_isLittleOTVS
        simpa only [F, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          using hraw.hasFDerivAt.isLittleOTVS
      have hvalue : F' s = (N : ℝ) * (tau s) ^ (N - 1) * deriv tau s := by
        dsimp only [F']
        change (N : ℝ) * ((Q s) ^ (N - 1) * D s) * s ^ (N - 1) =
          (N : ℝ) * (tau s) ^ (N - 1) * deriv tau s
        rw [hQi s hsi, hDi s hsi, div_pow]
        field_simp [hs.1.ne']
        <;> ring
      exact hdp.congr_deriv hvalue.symm
    have hIi : IntervalIntegrable F' volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hr.1] using hF'c
    have hFTC : (∫ s : ℝ in (0 : ℝ)..r, F' s) = F r - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hFc hF'd hIi
    have hFzero : F 0 = 0 := by simp only [F, ht0, zero_pow hnz]
    rw [hFzero, sub_zero] at hFTC
    have hF'eq : F' = fun s : ℝ => (N : ℝ) * (phi s * s ^ (N - 1)) := by
      funext s
      dsimp only [F']
      ring
    calc
      (tau r) ^ N = ∫ s : ℝ in (0 : ℝ)..r, F' s := hFTC.symm
      _ = (N : ℝ) * ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1) := by
        rw [hF'eq]
        exact intervalIntegral.integral_const_mul (N : ℝ)
          (fun s : ℝ => phi s * s ^ (N - 1))
  exact ⟨hQc, hDc, hpc, hDwithin, hpos, hbds, hpower⟩

/-- The source radial divergence primitive, including its true center jet.
All logarithmic inputs are continuous and positive on the actual closed ball. -/
theorem radialLogDivergencePrimitive_data {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) {phi : ℝ → ℝ}
    (hc : ContinuousOn phi (Icc (0 : ℝ) R))
    (hp : ∀ r ∈ Icc (0 : ℝ) R, 0 < phi r) :
    let xi := radialLogDivergencePrimitive N phi
    let q : ℝ := Real.log (phi 0) / (N : ℝ)
    let delta : ℝ → ℝ := fun r =>
      if r = 0 then q else Real.log (phi r) - ((N - 1 : ℕ) : ℝ) * xi r / r
    xi 0 = 0 ∧ ContinuousOn xi (Icc (0 : ℝ) R) ∧
    ContinuousOn delta (Icc (0 : ℝ) R) ∧
    (∀ r ∈ Icc (0 : ℝ) R,
      HasDerivWithinAt xi (delta r) (Icc (0 : ℝ) R) r) ∧
    Tendsto (fun r : ℝ => xi r / r) (𝓝[>] 0) (𝓝 q) ∧
    Tendsto (deriv xi) (𝓝[>] 0) (𝓝 q) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) R,
      |xi r / r| ≤ C ∧ |delta r| ≤ C) := by
  let xi : ℝ → ℝ := radialLogDivergencePrimitive N phi
  let q : ℝ := Real.log (phi 0) / (N : ℝ)
  let delta : ℝ → ℝ := fun r =>
    if r = 0 then q else Real.log (phi r) - ((N - 1 : ℕ) : ℝ) * xi r / r
  let J : ℝ → ℝ := fun r =>
    ∫ s : ℝ in (0 : ℝ)..r, Real.log (phi s) * s ^ (N - 1)
  let H : ℝ → ℝ := fun r => if r = 0 then q else xi r / r
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hnEq : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hln : ContinuousOn (fun s : ℝ => Real.log (phi s)) (Icc (0 : ℝ) R) :=
    hc.log (fun s hs => (hp s hs).ne')
  have hg : ContinuousOn (fun s : ℝ => Real.log (phi s) * s ^ (N - 1))
      (Icc (0 : ℝ) R) := hln.mul (continuousOn_id.pow (N - 1))
  have hgi : IntegrableOn (fun s : ℝ => Real.log (phi s) * s ^ (N - 1))
      (Icc (0 : ℝ) R) volume := hg.integrableOn_Icc
  have hS : 0 < AlphaZero.sphereCoefficient N := AlphaZero.sphereCoefficient_pos hN
  have hJc : ContinuousOn J (Icc (0 : ℝ) R) := by
    have hM := radialMass_continuousOn (N := N) hln
    apply (hM.div_const (AlphaZero.sphereCoefficient N)).congr
    intro r hr
    change J r = radialMass N (fun s : ℝ => Real.log (phi s)) r /
      AlphaZero.sphereCoefficient N
    dsimp only [J, radialMass]
    field_simp [hS.ne']
  have hxiEq : xi = fun r : ℝ => J r / r ^ (N - 1) := by
    funext r
    by_cases hr : r = 0
    · simp only [hr, xi, radialLogDivergencePrimitive, if_pos rfl, if_true, J,
        intervalIntegral.integral_same, zero_div]
    · simp only [xi, radialLogDivergencePrimitive, hr, if_false, J]
  have hxi0 : xi 0 = 0 := by
    simp only [xi, radialLogDivergencePrimitive, if_pos rfl, if_true]
  have hdelta0 : delta 0 = q := by simp only [delta, if_pos rfl]
  have hH0 : H 0 = q := by simp only [H, if_pos rfl]
  let V : ℝ → ℝ := (Icc (0 : ℝ) R).indicator (fun s : ℝ => Real.log (phi s))
  have hwi : Integrable (fun s : ℝ => s ^ ((N : ℝ) - 1) * V s) volume := by
    have hi : Integrable ((Icc (0 : ℝ) R).indicator
        (fun s : ℝ => Real.log (phi s) * s ^ (N - 1))) volume :=
      (integrable_indicator_iff measurableSet_Icc).2 hgi
    apply hi.congr
    exact Eventually.of_forall (fun s => by
      by_cases hs : s ∈ Icc (0 : ℝ) R
      · simp only [V,
          Set.indicator_of_mem hs (fun s : ℝ => Real.log (phi s) * s ^ (N - 1)),
          Set.indicator_of_mem hs (fun s : ℝ => Real.log (phi s)),
          ← hcast, Real.rpow_natCast]
        ring
      · simp only [V,
          Set.indicator_of_notMem hs (fun s : ℝ => Real.log (phi s) * s ^ (N - 1)),
          Set.indicator_of_notMem hs (fun s : ℝ => Real.log (phi s)), mul_zero])
  have hV0 : Tendsto V (𝓝[>] 0) (𝓝 (Real.log (phi 0))) := by
    have ht := (hln 0 ⟨le_rfl, hR.le⟩).mono Ioo_subset_Icc_self
    have ht' : Tendsto (fun s : ℝ => Real.log (phi s)) (𝓝[>] 0)
        (𝓝 (Real.log (phi 0))) := by
      simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hR] using ht
    apply ht'.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    exact (Set.indicator_of_mem
      (show s ∈ Icc (0 : ℝ) R from ⟨hs.1.le, hs.2.le⟩)
      (fun s : ℝ => Real.log (phi s))).symm
  have hNewton := NewtonCenterSecond.radialMass_scaled_tendsto_origin hN
    hwi.integrableOn hV0
  have hJorigin : Tendsto (fun r : ℝ => J r / r ^ N) (𝓝[>] 0) (𝓝 q) := by
    apply hNewton.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have heq : NewtonRadial.radialMass N V r = J r := by
      dsimp only [NewtonRadial.radialMass, J]
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) r := by
        simpa only [uIcc_of_le hr.1.le] using hs
      have hsR : s ∈ Icc (0 : ℝ) R := ⟨hs'.1, hs'.2.trans hr.2.le⟩
      simp only [V, Set.indicator_of_mem hsR (fun s : ℝ => Real.log (phi s)),
        ← hcast, Real.rpow_natCast]
      ring
    exact congrArg (fun a : ℝ => a / r ^ N) heq
  have hxiRatio (r : ℝ) (hr : 0 < r) : xi r / r = J r / r ^ N := by
    have hpow : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun k : ℕ => r ^ k) hnEq.symm).trans (pow_succ r (N - 1))
    rw [hxiEq, hpow]
    exact div_div (J r) (r ^ (N - 1)) r
  have hratio0 : Tendsto (fun r : ℝ => xi r / r) (𝓝[>] 0) (𝓝 q) := by
    apply hJorigin.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hxiRatio r hr).symm
  have hxiLim0 : Tendsto xi (𝓝[>] 0) (𝓝 (xi 0)) := by
    rw [hxi0]
    have hm := hratio0.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_mul_cancel₀ (xi r) hr.ne'
  have hxiIoc : ContinuousOn xi (Ioc (0 : ℝ) R) := by
    rw [hxiEq]
    exact (hJc.mono Ioc_subset_Icc_self).div
      (continuousOn_id.pow (N - 1)) (fun r hr => pow_ne_zero _ hr.1.ne')
  have hxiLimR : Tendsto xi (𝓝[<] R) (𝓝 (xi R)) := by
    have ht := (hxiIoc R ⟨hR, le_rfl⟩).mono Ioo_subset_Ioc_self
    simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hR] using ht
  have hxic : ContinuousOn xi (Icc (0 : ℝ) R) :=
    continuousOn_Icc_of_interior_limits hR (hxiIoc.mono Ioo_subset_Ioc_self)
      hxiLim0 hxiLimR
  have hHIoc : ContinuousOn H (Ioc (0 : ℝ) R) := by
    have hc' : ContinuousOn (fun r : ℝ => xi r / r) (Ioc (0 : ℝ) R) :=
      hxiIoc.div continuousOn_id (fun r hr => hr.1.ne')
    apply hc'.congr
    intro r hr
    simp only [H, hr.1.ne', if_false]
  have hHlim0 : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) := by
    rw [hH0]
    apply hratio0.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrp : 0 < r := hr
    simp only [H, hrp.ne', if_false]
  have hHlimR : Tendsto H (𝓝[<] R) (𝓝 (H R)) := by
    have ht := (hHIoc R ⟨hR, le_rfl⟩).mono Ioo_subset_Ioc_self
    simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hR] using ht
  have hHc : ContinuousOn H (Icc (0 : ℝ) R) :=
    continuousOn_Icc_of_interior_limits hR (hHIoc.mono Ioo_subset_Ioc_self) hHlim0 hHlimR
  have hcenter : Real.log (phi 0) - ((N - 1 : ℕ) : ℝ) * q = q := by
    dsimp only [q]
    rw [hcast]
    field_simp [hNr.ne']
    <;> ring
  have hdeltac : ContinuousOn delta (Icc (0 : ℝ) R) := by
    have hc' : ContinuousOn (fun r : ℝ =>
        Real.log (phi r) - ((N - 1 : ℕ) : ℝ) * H r) (Icc (0 : ℝ) R) :=
      hln.sub (hHc.const_mul ((N - 1 : ℕ) : ℝ))
    apply hc'.congr
    intro r hr
    by_cases hz : r = 0
    · simp only [hz, hdelta0, hH0, hcenter]
    · simp only [delta, H, hz, if_false, mul_div_assoc]
  have hposD : ∀ r ∈ Ioc (0 : ℝ) R,
      HasDerivWithinAt xi (delta r) (Icc (0 : ℝ) R) r := by
    intro r hr
    have hrcc : r ∈ Icc (0 : ℝ) R := ⟨hr.1.le, hr.2⟩
    letI : Fact (r ∈ Icc (0 : ℝ) R) := ⟨hrcc⟩
    have hi : IntervalIntegrable (fun s : ℝ => Real.log (phi s) * s ^ (N - 1))
        volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc hr.1.le
        (hg.mono (Icc_subset_Icc_right hr.2))
    have hm : StronglyMeasurableAtFilter
        (fun s : ℝ => Real.log (phi s) * s ^ (N - 1))
        (𝓝[Icc (0 : ℝ) R] r) volume :=
      hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
    have hJd : HasDerivWithinAt J (Real.log (phi r) * r ^ (N - 1))
        (Icc (0 : ℝ) R) r :=
      intervalIntegral.integral_hasDerivWithinAt_right hi hm (hg r hrcc)
    have hden : HasDerivWithinAt (fun s : ℝ => s ^ (N - 1))
        (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) (Icc (0 : ℝ) R) r := by
      have hraw := (hasDerivWithinAt_id r (Icc (0 : ℝ) R)).fun_pow (N - 1)
      change HasFDerivWithinAt (fun s : ℝ => s ^ (N - 1))
        (ContinuousLinearMap.toSpanSingleton ℝ
          (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1))) (Icc (0 : ℝ) R) r
      apply HasFDerivWithinAt.of_isLittleOTVS
      simpa only [id_eq, mul_one, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        using hraw.hasFDerivWithinAt.isLittleOTVS
    have hquot := hJd.fun_div hden (pow_ne_zero (N - 1) hr.1.ne')
    have hvalue :
        ((Real.log (phi r) * r ^ (N - 1)) * r ^ (N - 1) -
          J r * (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1))) /
          (r ^ (N - 1)) ^ 2 = delta r := by
      simp only [delta, hr.1.ne', if_false, hxiEq]
      by_cases hn : N - 1 = 0
      · simp only [hn, Nat.cast_zero, pow_zero, one_pow, mul_one, zero_mul, mul_zero,
          sub_zero, div_one, zero_div]
      · have hpow : r ^ (N - 1) = r ^ (N - 1 - 1) * r :=
          (congrArg (fun k : ℕ => r ^ k)
            (Nat.sub_add_cancel (by omega : 1 ≤ N - 1)).symm).trans
              (pow_succ r (N - 1 - 1))
        field_simp [hr.1.ne']
        rw [hpow]
        ring
    have hquot' := hquot.congr_deriv hvalue
    change HasFDerivWithinAt xi (ContinuousLinearMap.toSpanSingleton ℝ (delta r))
      (Icc (0 : ℝ) R) r
    apply HasFDerivWithinAt.of_isLittleOTVS
    simpa only [hxiEq, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
      hquot'.hasFDerivWithinAt.isLittleOTVS
  have hOrdinary : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt xi (delta r) r := by
    intro r hr
    exact (hposD r ⟨hr.1, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hDeriv0 : Tendsto (deriv xi) (𝓝[>] 0) (𝓝 q) := by
    have ht := (hdeltac 0 ⟨le_rfl, hR.le⟩).mono Ioo_subset_Icc_self
    have ht' : Tendsto delta (𝓝[>] 0) (𝓝 q) := by
      simpa only [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hR, hdelta0] using ht
    apply ht'.congr'
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact (hOrdinary r hr).deriv.symm
  have hAllD : ∀ r ∈ Icc (0 : ℝ) R,
      HasDerivWithinAt xi (delta r) (Icc (0 : ℝ) R) r := by
    intro r hr
    by_cases hz : r = 0
    · subst r
      rw [hdelta0]
      have hd : DifferentiableOn ℝ xi (Ioo (0 : ℝ) R) :=
        fun r hr => (hOrdinary r hr).differentiableAt.differentiableWithinAt
      have ht : ContinuousWithinAt xi (Ioo (0 : ℝ) R) 0 :=
        (hxic 0 ⟨le_rfl, hR.le⟩).mono Ioo_subset_Icc_self
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv hd ht
        (Ioo_mem_nhdsGT hR) hDeriv0).mono Icc_subset_Ici_self
    · exact hposD r ⟨lt_of_le_of_ne hr.1 (Ne.symm hz), hr.2⟩
  have hne : (Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR.le⟩
  obtain ⟨a, ha, hA⟩ := isCompact_Icc.exists_isMaxOn hne hHc.abs
  obtain ⟨b, hb, hB⟩ := isCompact_Icc.exists_isMaxOn hne hdeltac.abs
  have hbd : ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc (0 : ℝ) R,
      |xi r / r| ≤ C ∧ |delta r| ≤ C := by
    let C : ℝ := max |H a| |delta b| + 1
    refine ⟨C, ?_, ?_⟩
    · have hm : 0 ≤ max |H a| |delta b| := (abs_nonneg _).trans (le_max_left _ _)
      dsimp only [C]
      linarith only [hm]
    · intro r hr
      have hrc : r ∈ Icc (0 : ℝ) R := ⟨hr.1.le, hr.2⟩
      have hCE : max |H a| |delta b| ≤ C := by dsimp only [C]; linarith
      have hHr : H r = xi r / r := by simp only [H, hr.1.ne', if_false]
      constructor
      · rw [← hHr]
        exact (hA hrc).trans ((le_max_left _ _).trans hCE)
      · exact (hB hrc).trans ((le_max_right _ _).trans hCE)
  exact ⟨hxi0, hxic, hdeltac, hAllD, hratio0, hDeriv0, hbd⟩

/-- The source weighted logarithmic Jensen inequality, allowing either sign
of log(tau/r). The actual weighted mean is computed by the tau-power identity. -/
theorem radialTransport_log_jensen {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) {tau phi : ℝ → ℝ}
    (hc : ContinuousOn phi (Icc (0 : ℝ) R))
    (hp : ∀ r ∈ Icc (0 : ℝ) R, 0 < phi r)
    (ht : ∀ r ∈ Ioc (0 : ℝ) R, 0 < tau r)
    (hmass : ∀ r ∈ Icc (0 : ℝ) R,
      (tau r) ^ N = (N : ℝ) *
        ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1)) :
    ∀ r ∈ Ioc (0 : ℝ) R,
      radialLogDivergencePrimitive N phi r / r ≤ Real.log (tau r / r) := by
  intro r hr
  have hrcc : r ∈ Icc (0 : ℝ) R := ⟨hr.1.le, hr.2⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnz : N ≠ 0 := by omega
  have hnEq : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hnEq
  let w : ℝ → ℝ := fun s => s ^ (N - 1)
  let b : ℝ := (tau r / r) ^ N
  let W : ℝ := ∫ s : ℝ in (0 : ℝ)..r, w s
  let I : ℝ := ∫ s : ℝ in (0 : ℝ)..r, phi s * w s
  let L : ℝ := ∫ s : ℝ in (0 : ℝ)..r, Real.log (phi s) * w s
  have hb : 0 < b := pow_pos (div_pos (ht r hr) hr.1) N
  have hci : ContinuousOn phi (Icc (0 : ℝ) r) :=
    hc.mono (Icc_subset_Icc_right hr.2)
  have hlogci : ContinuousOn (fun s : ℝ => Real.log (phi s)) (Icc (0 : ℝ) r) :=
    hci.log (fun s hs => (hp s ⟨hs.1, hs.2.trans hr.2⟩).ne')
  have hwci : ContinuousOn w (Icc (0 : ℝ) r) := continuousOn_id.pow (N - 1)
  have hw : IntervalIntegrable w volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hr.1.le] using hwci
  have hIw : IntervalIntegrable (fun s : ℝ => phi s * w s) volume 0 r := by
    have hfun : phi * w = (fun s : ℝ => phi s * w s) :=
      funext (fun s => Pi.mul_apply phi w s)
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hr.1.le, hfun] using hci.mul hwci
  have hLw : IntervalIntegrable (fun s : ℝ => Real.log (phi s) * w s) volume 0 r := by
    have hfun : (fun s : ℝ => Real.log (phi s)) * w =
        (fun s : ℝ => Real.log (phi s) * w s) :=
      funext (fun s => Pi.mul_apply (fun s : ℝ => Real.log (phi s)) w s)
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hr.1.le, hfun] using hlogci.mul hwci
  have hW : W = r ^ N / (N : ℝ) := by
    dsimp only [W, w]
    simpa only [hnEq, hden, zero_pow hnz, sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  have hmassr : (tau r) ^ N = (N : ℝ) * I := hmass r hrcc
  have hbw : b * W = I := by
    dsimp only [b]
    rw [div_pow, hW]
    field_simp [hNr.ne', hr.1.ne']
    nlinarith only [hmassr]
  have hlogb : Real.log b = (N : ℝ) * Real.log (tau r / r) :=
    Real.log_pow (tau r / r) N
  have hmain :
      L ≤ Real.log b * W + (I - b * W) / b := by
    let corr : ℝ → ℝ := fun s => (phi s * w s - b * w s) / b
    let upper : ℝ → ℝ := fun s => Real.log b * w s + corr s
    have hcorr : IntervalIntegrable corr volume 0 r :=
      (hIw.sub (hw.const_mul b)).div_const b
    have hu : IntervalIntegrable upper volume 0 r :=
      (hw.const_mul (Real.log b)).add hcorr
    have hi : (∫ s : ℝ in (0 : ℝ)..r, Real.log (phi s) * w s) ≤
        ∫ s : ℝ in (0 : ℝ)..r, upper s :=
      intervalIntegral.integral_mono_on hr.1.le hLw hu (by
        intro s hs
        have hsR : s ∈ Icc (0 : ℝ) R := ⟨hs.1, hs.2.trans hr.2⟩
        have htan := mul_le_mul_of_nonneg_right
          (log_tangent_le (hp s hsR) hb) (pow_nonneg hs.1 (N - 1))
        have hidentity :
            (Real.log b + (phi s - b) / b) * w s = upper s := by
          dsimp only [upper, corr]
          field_simp [hb.ne']
          <;> ring
        exact htan.trans_eq hidentity)
    have hupper : (∫ s : ℝ in (0 : ℝ)..r, upper s) =
        Real.log b * W + (I - b * W) / b := by
      change (∫ s : ℝ in (0 : ℝ)..r,
        (fun s : ℝ => Real.log b * w s) s + corr s) = _
      rw [intervalIntegral.integral_add (hw.const_mul (Real.log b)) hcorr,
        intervalIntegral.integral_const_mul]
      change Real.log b * W +
        (∫ s : ℝ in (0 : ℝ)..r, (phi s * w s - b * w s) / b) = _
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub hIw (hw.const_mul b),
        intervalIntegral.integral_const_mul]
    exact hi.trans_eq hupper
  have hcoef : Real.log b * W = Real.log (tau r / r) * r ^ N := by
    rw [hlogb, hW]
    field_simp [hNr.ne']
    <;> ring
  rw [hbw, sub_self, zero_div, add_zero, hcoef] at hmain
  have hxi : radialLogDivergencePrimitive N phi r / r = L / r ^ N := by
    simp only [radialLogDivergencePrimitive, hr.1.ne', if_false]
    change (L / r ^ (N - 1)) / r = L / r ^ N
    have hpow : r ^ N = r ^ (N - 1) * r :=
      (congrArg (fun k : ℕ => r ^ k) hnEq.symm).trans (pow_succ r (N - 1))
    rw [hpow]
    exact div_div L (r ^ (N - 1)) r
  rw [hxi]
  exact (div_le_iff₀ (pow_pos hr.1 N)).2 hmain

/-- ANY TWO original centered global maximizers pay every closed geometric
input and both endpoint density identities, at their separate true radii. -/
theorem IsGlobalMaximizer.logRadialTransport_geometry
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {rho1 rho2 : Profile N}
    (hmax1 : IsGlobalMaximizer N beta rho1) (hrad1 : CenteredRadial rho1)
    (hmax2 : IsGlobalMaximizer N beta rho2) (hrad2 : CenteredRadial rho2) :
    let eta1 := logContinuousRepresentative N beta rho1
    let eta2 := logContinuousRepresentative N beta rho2
    ∃ R1 : ℝ, 0 < R1 ∧ ∃ R2 : ℝ, 0 < R2 ∧
      ∃ U1 U2 : ℝ → ℝ, ∃ a0 aR : ℝ, 0 < a0 ∧ 0 < aR ∧
      let tau := radialMassTransport N R2 U1 U2
      let Q := radialTransportRatio a0 tau
      let D := radialTransportSlope R1 a0 aR tau
      let phi := radialTransportJacobian N R1 a0 aR tau
      let xi := radialLogDivergencePrimitive N phi
      (∀ x : Space N, eta1 x = U1 ‖x‖) ∧
      (∀ x : Space N, eta2 x = U2 ‖x‖) ∧
      ContinuousOn U1 (Icc (0 : ℝ) R1) ∧
      ContinuousOn U2 (Icc (0 : ℝ) R2) ∧
      (∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r) ∧
      (∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r) ∧
      (∀ r : ℝ, R1 ≤ r → U1 r = 0) ∧
      (∀ r : ℝ, R2 ≤ r → U2 r = 0) ∧
      radialMass N U1 R1 = 1 ∧ radialMass N U2 R2 = 1 ∧
      tau 0 = 0 ∧ tau R1 = R2 ∧
      ContinuousOn tau (Icc (0 : ℝ) R1) ∧
      StrictMonoOn tau (Icc (0 : ℝ) R1) ∧
      BijOn tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) ∧
      ContinuousOn Q (Icc (0 : ℝ) R1) ∧
      ContinuousOn D (Icc (0 : ℝ) R1) ∧
      ContinuousOn phi (Icc (0 : ℝ) R1) ∧
      (∀ r ∈ Icc (0 : ℝ) R1,
        HasDerivWithinAt tau (D r) (Icc (0 : ℝ) R1) r) ∧
      (∀ r ∈ Icc (0 : ℝ) R1, 0 < Q r ∧ 0 < D r ∧ 0 < phi r) ∧
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ r ∈ Icc (0 : ℝ) R1,
        lo ≤ Q r ∧ Q r ≤ hi ∧ lo ≤ D r ∧ D r ≤ hi ∧
        lo ≤ phi r ∧ phi r ≤ hi) ∧
      (∀ r ∈ Icc (0 : ℝ) R1, U2 (tau r) * phi r = U1 r) ∧
      (∀ r ∈ Icc (0 : ℝ) R1,
        (tau r) ^ N = (N : ℝ) *
          ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1)) ∧
      xi 0 = 0 ∧ ContinuousOn xi (Icc (0 : ℝ) R1) ∧
      (∀ r ∈ Ioc (0 : ℝ) R1, xi r / r ≤ Real.log (tau r / r)) := by
  let eta1 : Profile N := logContinuousRepresentative N beta rho1
  let eta2 : Profile N := logContinuousRepresentative N beta rho2
  obtain ⟨e1, _he1, e2, _he2, R1, hR1, R2, hR2, d1, _hd1, d2, _hd2,
      hrepr1, hrepr2, hU1, hU2, hp1, hp2, hz1, hz2, hm1, hm2,
      ht0, htR, hct, hmt, hbij, _hmass, hjets, ha0, haR, _hb1, _hb2,
      hr0, hd0, _hrR, hdR⟩ :=
    hmax1.logRadialTransport_endpoint_data hN hb hrad1 hmax2 hrad2
  let U1 : ℝ → ℝ := fun r => eta1 (r • e1)
  let U2 : ℝ → ℝ := fun r => eta2 (r • e2)
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  let k : ℝ := 1 / (beta - 1)
  let a0 : ℝ := (U1 0 / U2 0) ^ (1 / (N : ℝ))
  let aR : ℝ := (R1 ^ (N - 1) * d1 / (R2 ^ (N - 1) * d2)) ^ (1 / (k + 1))
  have hU1' : ContinuousOn U1 (Icc (0 : ℝ) R1) := hU1
  have hU2' : ContinuousOn U2 (Icc (0 : ℝ) R2) := hU2
  have hp1' : ∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r := hp1
  have hp2' : ∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r := hp2
  have hz1' : ∀ r : ℝ, R1 ≤ r → U1 r = 0 := hz1
  have hz2' : ∀ r : ℝ, R2 ≤ r → U2 r = 0 := hz2
  have ht0' : tau 0 = 0 := ht0
  have htR' : tau R1 = R2 := htR
  have hct' : ContinuousOn tau (Icc (0 : ℝ) R1) := hct
  have hmt' : StrictMonoOn tau (Icc (0 : ℝ) R1) := hmt
  have hbij' : BijOn tau (Icc (0 : ℝ) R1) (Icc (0 : ℝ) R2) := hbij
  have ha0' : 0 < a0 := ha0
  have haR' : 0 < aR := haR
  have hr0' : Tendsto (fun r : ℝ => tau r / r) (𝓝[>] 0) (𝓝 a0) := hr0
  have hd0' : Tendsto (deriv tau) (𝓝[>] 0) (𝓝 a0) := hd0
  have hdR' : Tendsto (deriv tau) (𝓝[<] R1) (𝓝 aR) := hdR
  have hjets' : ∀ r ∈ Ioo (0 : ℝ) R1,
      tau r ∈ Ioo (0 : ℝ) R2 ∧
      HasDerivAt tau (r ^ (N - 1) * U1 r /
        ((tau r) ^ (N - 1) * U2 (tau r))) r ∧
      0 < r ^ (N - 1) * U1 r /
        ((tau r) ^ (N - 1) * U2 (tau r)) := hjets
  have hderiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R1) :
      deriv tau r = r ^ (N - 1) * U1 r /
        ((tau r) ^ (N - 1) * U2 (tau r)) :=
    (hjets' r hr).2.1.deriv
  have hdt : DifferentiableOn ℝ tau (Ioo (0 : ℝ) R1) :=
    fun r hr => (hjets' r hr).2.1.differentiableAt.differentiableWithinAt
  have hmaps : MapsTo tau (Ioo (0 : ℝ) R1) (Icc (0 : ℝ) R2) := by
    intro r hr
    exact ⟨(hjets' r hr).1.1.le, (hjets' r hr).1.2.le⟩
  have hcti : ContinuousOn tau (Ioo (0 : ℝ) R1) :=
    hct'.mono Ioo_subset_Icc_self
  have hU2tau : ContinuousOn (fun r : ℝ => U2 (tau r)) (Ioo (0 : ℝ) R1) :=
    hU2'.comp' hcti hmaps
  have hcd : ContinuousOn (deriv tau) (Ioo (0 : ℝ) R1) := by
    have hc : ContinuousOn (fun r : ℝ =>
        r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r)))
        (Ioo (0 : ℝ) R1) :=
      ((continuousOn_id.pow (N - 1)).mul (hU1'.mono Ioo_subset_Icc_self)).div
        ((hcti.pow (N - 1)).mul hU2tau) (by
          intro r hr
          have htr := (hjets' r hr).1
          exact mul_ne_zero (pow_pos htr.1 (N - 1)).ne'
            (hp2' (tau r) ⟨htr.1.le, htr.2⟩).ne')
    exact hc.congr hderiv
  have hpd : ∀ r ∈ Ioo (0 : ℝ) R1, 0 < deriv tau r := by
    intro r hr
    rw [hderiv r hr]
    exact (hjets' r hr).2.2
  let Q : ℝ → ℝ := radialTransportRatio a0 tau
  let D : ℝ → ℝ := radialTransportSlope R1 a0 aR tau
  let phi : ℝ → ℝ := radialTransportJacobian N R1 a0 aR tau
  let xi : ℝ → ℝ := radialLogDivergencePrimitive N phi
  obtain ⟨hQc, hDc, hpc, hDwithin, hpositive, hbds, hpower⟩ :=
    radialTransport_closed_geometry hN hR1 hR2 ha0' haR'
      ht0' htR' hct' hmt' hdt hcd hpd hr0' hd0' hdR'
  have hpc' : ContinuousOn phi (Icc (0 : ℝ) R1) := hpc
  have hpp : ∀ r ∈ Icc (0 : ℝ) R1, 0 < phi r :=
    fun r hr => (hpositive r hr).2.2
  have hrelation : ∀ r ∈ Icc (0 : ℝ) R1, U2 (tau r) * phi r = U1 r := by
    intro r hr
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with (hr0 | hrR | hi)
    · rw [hr0]
      have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have h10 : 0 < U1 0 := hp1' 0 ⟨le_rfl, hR1⟩
      have h20 : 0 < U2 0 := hp2' 0 ⟨le_rfl, hR2⟩
      have hB : 0 < U1 0 / U2 0 := div_pos h10 h20
      have hroot : a0 ^ N = U1 0 / U2 0 := by
        dsimp only [a0]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le,
          one_div_mul_cancel hNr.ne', Real.rpow_one]
      change U2 (tau 0) *
        ((radialTransportRatio a0 tau 0) ^ (N - 1) *
          radialTransportSlope R1 a0 aR tau 0) = U1 0
      rw [ht0']
      simp only [radialTransportRatio, radialTransportSlope, if_pos rfl, if_true]
      rw [← pow_succ, Nat.sub_add_cancel hN, hroot]
      field_simp [h20.ne']
    · rw [hrR]
      have hzero1 : U1 R1 = 0 := hz1' R1 le_rfl
      have hzero2 : U2 R2 = 0 := hz2' R2 le_rfl
      rw [htR', hzero1, hzero2, zero_mul]
    · have htr := (hjets' r hi).1
      change U2 (tau r) *
        ((radialTransportRatio a0 tau r) ^ (N - 1) *
          radialTransportSlope R1 a0 aR tau r) = U1 r
      simp only [radialTransportRatio, radialTransportSlope, hi.1.ne', hi.2.ne, if_false]
      rw [hderiv r hi, div_pow]
      field_simp [hi.1.ne', htr.1.ne', (hp2' (tau r) ⟨htr.1.le, htr.2⟩).ne']
      <;> ring
  have htpos : ∀ r ∈ Ioc (0 : ℝ) R1, 0 < tau r := by
    intro r hr
    have hh := hmt' (show (0 : ℝ) ∈ Icc 0 R1 from ⟨le_rfl, hR1.le⟩)
      (show r ∈ Icc (0 : ℝ) R1 from ⟨hr.1.le, hr.2⟩) hr.1
    simpa only [ht0'] using hh
  have hpower' : ∀ r ∈ Icc (0 : ℝ) R1,
      (tau r) ^ N = (N : ℝ) *
        ∫ s : ℝ in (0 : ℝ)..r, phi s * s ^ (N - 1) := hpower
  obtain ⟨hxi0, hxic, _hdeltac, _hxid, _hxiratio, _hxideriv, _hxibound⟩ :=
    radialLogDivergencePrimitive_data hN hR1 hpc' hpp
  have hjensen : ∀ r ∈ Ioc (0 : ℝ) R1, xi r / r ≤ Real.log (tau r / r) :=
    radialTransport_log_jensen hN hR1 hpc' hpp htpos hpower'
  exact ⟨R1, hR1, R2, hR2, U1, U2, a0, aR, ha0', haR', hrepr1, hrepr2,
    hU1', hU2', hp1', hp2', hz1', hz2', hm1, hm2, ht0', htR', hct', hmt', hbij',
    hQc, hDc, hpc', hDwithin, hpositive, hbds, hrelation, hpower', hxi0, hxic, hjensen⟩

end TfcTf000.CriticalLog

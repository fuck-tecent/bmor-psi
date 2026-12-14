import Conjectures.Tfc.Tf028.CriticalLogRadialInverse
import Conjectures.Tfc.Tf028.NewtonCenterSecond
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
F045 / TF028, original Section 6. The genuine compact cumulative mass
and the actual density boundary power law pay both endpoint ratio and
derivative limits of the actual compact inverse. Every original pair is
composed at the end. Off-range inverse defaults have no derivative meaning.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.CriticalLog

private theorem compact_radial_weight_integrable {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) {U : ℝ → ℝ}
    (hU : ContinuousOn U (Icc (0 : ℝ) R))
    (hz : ∀ r : ℝ, R ≤ r → U r = 0) :
    IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1) * U r) (Ioi (0 : ℝ)) := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  let g : ℝ → ℝ := fun r => r ^ (N - 1) * U r
  have hi : IntegrableOn g (Icc (0 : ℝ) R) :=
    ((continuousOn_id.pow (N - 1)).mul hU).integrableOn_Icc
  have hind : Integrable ((Icc (0 : ℝ) R).indicator g) :=
    hi.integrable_indicator measurableSet_Icc
  apply hind.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr0 : 0 < r := hr
  by_cases hrR : r ≤ R
  · rw [indicator_of_mem (show r ∈ Icc (0 : ℝ) R from ⟨hr0.le, hrR⟩)]
    change r ^ (N - 1) * U r = r ^ ((N : ℝ) - 1) * U r
    rw [← hcast, Real.rpow_natCast]
  · rw [indicator_of_notMem (show r ∉ Icc (0 : ℝ) R from fun h => hrR h.2)]
    change 0 = r ^ ((N : ℝ) - 1) * U r
    rw [hz r (le_of_lt (lt_of_not_ge hrR)), mul_zero]

/-- Reuse the proved generic all-N scalar origin producer with the exact
original sphere factor; compact continuity pays its integrability input. -/
theorem radialMass_origin_limit {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 < R) {U : ℝ → ℝ}
    (hU : ContinuousOn U (Icc (0 : ℝ) R))
    (hz : ∀ r : ℝ, R ≤ r → U r = 0) :
    Tendsto (fun r : ℝ => radialMass N U r / r ^ N)
      (𝓝[>] 0) (𝓝 (AlphaZero.sphereCoefficient N * (U 0 / (N : ℝ)))) := by
  have hlim : Tendsto U (𝓝[>] 0) (𝓝 (U 0)) :=
    (hU 0 ⟨le_rfl, hR.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hR)
  have hraw := NewtonCenterSecond.radialMass_scaled_tendsto_origin hN
    (compact_radial_weight_integrable hN hR hU hz) hlim
  have hscaled := hraw.const_mul (AlphaZero.sphereCoefficient N)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hfun : (fun s : ℝ => U s * s ^ (N - 1)) =
      (fun s : ℝ => s ^ ((N : ℝ) - 1) * U s) := by
    funext s
    rw [← hcast, Real.rpow_natCast]
    ring
  apply hscaled.congr'
  exact Eventually.of_forall fun r => by
    change AlphaZero.sphereCoefficient N * (NewtonRadial.radialMass N U r / r ^ N) =
      radialMass N U r / r ^ N
    unfold radialMass NewtonRadial.radialMass
    rw [hfun]
    ring

/-- The original outer mass deficit follows from the true mass derivative
and the genuine boundary density law, using one-sided L'Hopital. -/
theorem radialMass_deficit_limit {N : ℕ} (hN : 1 ≤ N)
    {R k d : ℝ} (hR : 0 < R) (hk : 0 < k) (hd : 0 < d)
    {U : ℝ → ℝ} (hU : ContinuousOn U (Icc (0 : ℝ) R))
    (hboundary : Tendsto (fun r : ℝ => U r / (R - r) ^ k)
      (𝓝[<] R) (𝓝 d)) :
    Tendsto (fun r : ℝ =>
      (radialMass N U R - radialMass N U r) / (R - r) ^ (k + 1))
      (𝓝[<] R)
      (𝓝 (AlphaZero.sphereCoefficient N * R ^ (N - 1) * d / (k + 1))) := by
  let f : ℝ → ℝ := fun r => radialMass N U R - radialMass N U r
  let fp : ℝ → ℝ := fun r => -(AlphaZero.sphereCoefficient N * U r * r ^ (N - 1))
  let g : ℝ → ℝ := fun r => (R - r) ^ (k + 1)
  let gp : ℝ → ℝ := fun r => -(k + 1) * (R - r) ^ k
  have hkp : 0 < k + 1 := by linarith
  have hff : ∀ᶠ r : ℝ in 𝓝[<] R, HasDerivAt f (fp r) r := by
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    have hh := (radialMass_hasDerivAt (N := N) hU hr).const_sub (radialMass N U R)
    change HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (fp r)) r
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [f, fp, zero_sub, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      using hh.hasFDerivAt.isLittleOTVS
  have hgg : ∀ᶠ r : ℝ in 𝓝[<] R, HasDerivAt g (gp r) r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hdist : 0 < R - r := sub_pos.mpr (mem_Iio.mp hr)
    have hh := ((hasDerivAt_id r).const_sub R).rpow_const
      (p := k + 1) (Or.inl hdist.ne')
    have he : (-1 : ℝ) * (k + 1) * (R - r) ^ (k + 1 - 1) = gp r := by
      rw [show k + 1 - 1 = k by ring]
      dsimp only [gp]
      ring
    have hh' := hh.congr_deriv he
    change HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ (gp r)) r
    apply HasFDerivAt.of_isLittleOTVS
    simpa only [g, zero_sub, id_eq, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      using hh'.hasFDerivAt.isLittleOTVS
  have hgnz : ∀ᶠ r : ℝ in 𝓝[<] R, gp r ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (neg_ne_zero.mpr hkp.ne')
      (Real.rpow_pos_of_pos (sub_pos.mpr (mem_Iio.mp hr)) k).ne'
  have hm : Tendsto (radialMass N U) (𝓝[<] R) (𝓝 (radialMass N U R)) :=
    ((radialMass_continuousOn hU) R ⟨hR.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT hR)
  have hf0 : Tendsto f (𝓝[<] R) (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun _ : ℝ => radialMass N U R) (𝓝[<] R)
        (𝓝 (radialMass N U R)) := tendsto_const_nhds
    simpa only [f, sub_self] using hc.sub hm
  have hdist0 : Tendsto (fun r : ℝ => R - r) (𝓝[<] R) (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun _ : ℝ => R) (𝓝[<] R) (𝓝 R) := tendsto_const_nhds
    have hid : Tendsto (fun r : ℝ => r) (𝓝[<] R) (𝓝 R) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hc.sub hid
  have hg0 : Tendsto g (𝓝[<] R) (𝓝 (0 : ℝ)) :=
    hdist0.rpow_const_nhds_zero hkp
  have hpow : Tendsto (fun r : ℝ => r ^ (N - 1)) (𝓝[<] R)
      (𝓝 (R ^ (N - 1))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow (N - 1)
  have hdiv : Tendsto (fun r : ℝ => fp r / gp r) (𝓝[<] R)
      (𝓝 (AlphaZero.sphereCoefficient N * R ^ (N - 1) * d / (k + 1))) := by
    have hh : Tendsto
        (fun r : ℝ => AlphaZero.sphereCoefficient N * r ^ (N - 1) *
          (U r / (R - r) ^ k) / (k + 1)) (𝓝[<] R)
        (𝓝 (AlphaZero.sphereCoefficient N * R ^ (N - 1) * d / (k + 1))) :=
      ((hpow.const_mul _).mul hboundary).div_const _
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    dsimp only [fp, gp]
    field_simp [hkp.ne', (Real.rpow_pos_of_pos (sub_pos.mpr (mem_Iio.mp hr)) k).ne'] <;> ring
  exact HasDerivAt.lhopital_zero_nhdsLT hff hgg hgnz hf0 hg0 hdiv

private theorem radialMassTransport_tendsto_endpoints {N : ℕ} (hN : 1 ≤ N)
    {R1 R2 : ℝ} (hR1 : 0 < R1) (hR2 : 0 < R2)
    {U1 U2 : ℝ → ℝ}
    (hU1 : ContinuousOn U1 (Icc (0 : ℝ) R1))
    (hU2 : ContinuousOn U2 (Icc (0 : ℝ) R2))
    (hp1 : ∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r)
    (hp2 : ∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r)
    (hm1 : radialMass N U1 R1 = 1) (hm2 : radialMass N U2 R2 = 1) :
    let tau := radialMassTransport N R2 U1 U2
    Tendsto tau (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto tau (𝓝[<] R1) (𝓝[<] R2) := by
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  obtain ⟨ht0, htR, hct, _hmt, _hbij, _hmass, hjets⟩ :=
    radialMassTransport_data hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2
  have ht0' : tau 0 = 0 := ht0
  have htR' : tau R1 = R2 := htR
  have hct' : ContinuousOn tau (Icc (0 : ℝ) R1) := hct
  have h0 : Tendsto tau (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousWithinAt, ht0'] using
      (hct' 0 ⟨le_rfl, hR1.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hR1)
  have hR : Tendsto tau (𝓝[<] R1) (𝓝 R2) := by
    simpa only [ContinuousWithinAt, htR'] using
      (hct' R1 ⟨hR1.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hR1)
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR1] with r hr
    exact (hjets r hr).1.1
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hR, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hR1] with r hr
    exact (hjets r hr).1.2

private theorem positive_rpow_root_limit {l : Filter ℝ} {f : ℝ → ℝ}
    {q B : ℝ} (hq : 0 < q) (hB : 0 < B)
    (hpos : ∀ᶠ r in l, 0 < f r)
    (hlim : Tendsto (fun r : ℝ => f r ^ q) l (𝓝 B)) :
    Tendsto f l (𝓝 (B ^ (1 / q))) := by
  have hh := hlim.rpow_const (p := 1 / q) (Or.inl hB.ne')
  apply hh.congr'
  filter_upwards [hpos] with r hr
  change (f r ^ q) ^ (1 / q) = f r
  rw [← Real.rpow_mul hr.le, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Both center jets are limits of the actual inverse and its actual
interior derivative, with the source's explicit positive root constant. -/
theorem radialMassTransport_center_jets {N : ℕ} (hN : 1 ≤ N)
    {R1 R2 : ℝ} (hR1 : 0 < R1) (hR2 : 0 < R2)
    {U1 U2 : ℝ → ℝ}
    (hU1 : ContinuousOn U1 (Icc (0 : ℝ) R1))
    (hU2 : ContinuousOn U2 (Icc (0 : ℝ) R2))
    (hp1 : ∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r)
    (hp2 : ∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r)
    (hz1 : ∀ r : ℝ, R1 ≤ r → U1 r = 0)
    (hz2 : ∀ r : ℝ, R2 ≤ r → U2 r = 0)
    (hm1 : radialMass N U1 R1 = 1)
    (hm2 : radialMass N U2 R2 = 1) :
    let tau := radialMassTransport N R2 U1 U2
    let a0 : ℝ := (U1 0 / U2 0) ^ (1 / (N : ℝ))
    0 < a0 ∧
    Tendsto (fun r : ℝ => tau r / r) (𝓝[>] 0) (𝓝 a0) ∧
    Tendsto (deriv tau) (𝓝[>] 0) (𝓝 a0) := by
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  let B : ℝ := U1 0 / U2 0
  let a0 : ℝ := B ^ (1 / (N : ℝ))
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hS : 0 < AlphaZero.sphereCoefficient N := AlphaZero.sphereCoefficient_pos hN
  have h10 : 0 < U1 0 := hp1 0 ⟨le_rfl, hR1⟩
  have h20 : 0 < U2 0 := hp2 0 ⟨le_rfl, hR2⟩
  have hB : 0 < B := div_pos h10 h20
  have ha0 : 0 < a0 := Real.rpow_pos_of_pos hB _
  obtain ⟨_ht0, _htR, _hct, _hmt, _hbij, hmass, hjets⟩ :=
    radialMassTransport_data hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2
  have htau := (radialMassTransport_tendsto_endpoints hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2).1
  have h1 := radialMass_origin_limit hN hR1 hU1 hz1
  have h2 : Tendsto (fun r : ℝ => radialMass N U2 (tau r) / (tau r) ^ N)
      (𝓝[>] 0) (𝓝 (AlphaZero.sphereCoefficient N * (U2 0 / (N : ℝ)))) := by
    simpa only [Function.comp_def] using
      (radialMass_origin_limit hN hR2 hU2 hz2).comp htau
  have hc2 : AlphaZero.sphereCoefficient N * (U2 0 / (N : ℝ)) ≠ 0 :=
    (mul_pos hS (div_pos h20 hNr)).ne'
  have hc : (AlphaZero.sphereCoefficient N * (U1 0 / (N : ℝ))) /
      (AlphaZero.sphereCoefficient N * (U2 0 / (N : ℝ))) = B := by
    dsimp only [B]
    field_simp [hS.ne', hNr.ne', h20.ne'] <;> ring
  have hpower : Tendsto (fun r : ℝ => (tau r / r) ^ (N : ℝ))
      (𝓝[>] 0) (𝓝 B) := by
    have hh := h1.div h2 hc2
    rw [hc] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT hR1] with r hr
    have htr : tau r ∈ Ioo (0 : ℝ) R2 := (hjets r hr).1
    have hmpos : 0 < radialMass N U2 (tau r) := by
      have hmmono := radialMass_strictMonoOn hN hR2 hU2 hp2
      have hh := hmmono (show (0 : ℝ) ∈ Icc 0 R2 from ⟨le_rfl, hR2.le⟩)
        (show tau r ∈ Icc (0 : ℝ) R2 from ⟨htr.1.le, htr.2.le⟩) htr.1
      simpa only [radialMass_zero] using hh
    change (radialMass N U1 r / r ^ N) /
      (radialMass N U2 (tau r) / (tau r) ^ N) = (tau r / r) ^ (N : ℝ)
    have hmassr : radialMass N U2 (tau r) = radialMass N U1 r :=
      hmass r ⟨hr.1.le, hr.2.le⟩
    rw [Real.rpow_natCast, div_pow, ← hmassr]
    field_simp [hr.1.ne', htr.1.ne', hmpos.ne'] <;> ring
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < tau r / r := by
    filter_upwards [Ioo_mem_nhdsGT hR1] with r hr
    exact div_pos (hjets r hr).1.1 hr.1
  have hratio : Tendsto (fun r : ℝ => tau r / r) (𝓝[>] 0) (𝓝 a0) :=
    positive_rpow_root_limit hNr hB hpos hpower
  have hU10 : Tendsto U1 (𝓝[>] 0) (𝓝 (U1 0)) :=
    (hU1 0 ⟨le_rfl, hR1.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hR1)
  have hU20 : Tendsto U2 (𝓝[>] 0) (𝓝 (U2 0)) :=
    (hU2 0 ⟨le_rfl, hR2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hR2)
  have hU2tau : Tendsto (fun r : ℝ => U2 (tau r)) (𝓝[>] 0) (𝓝 (U2 0)) := by
    simpa only [Function.comp_def] using hU20.comp htau
  have haN : a0 ^ N = B := by
    change (B ^ (1 / (N : ℝ))) ^ N = B
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le,
      one_div_mul_cancel hNr.ne', Real.rpow_one]
  have hvalue : B / a0 ^ (N - 1) = a0 := by
    apply (div_eq_iff (pow_pos ha0 (N - 1)).ne').mpr
    calc
      B = a0 ^ N := haN.symm
      _ = a0 ^ (N - 1 + 1) :=
        congrArg (fun j : ℕ => a0 ^ j) (Nat.sub_add_cancel hN).symm
      _ = a0 * a0 ^ (N - 1) := by rw [pow_succ]; ring
  have hD : Tendsto (fun r : ℝ => (U1 r / U2 (tau r)) / (tau r / r) ^ (N - 1))
      (𝓝[>] 0) (𝓝 a0) := by
    have hh := (hU10.div hU2tau h20.ne').div
      (hratio.pow (N - 1)) (pow_pos ha0 (N - 1)).ne'
    change Tendsto (fun r : ℝ => (U1 r / U2 (tau r)) / (tau r / r) ^ (N - 1))
      (𝓝[>] 0) (𝓝 (B / a0 ^ (N - 1))) at hh
    rw [hvalue] at hh
    exact hh
  refine ⟨ha0, hratio, hD.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR1] with r hr
  have htr : tau r ∈ Ioo (0 : ℝ) R2 := (hjets r hr).1
  have hderiv : deriv tau r =
      r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r)) :=
    (hjets r hr).2.1.deriv
  rw [hderiv, div_pow]
  field_simp [hr.1.ne', htr.1.ne', (hp2 (tau r) ⟨htr.1.le, htr.2⟩).ne'] <;> ring

/-- Both outer jets follow from the actual deficit mass identity and the
actual interior derivative, at separately preserved true radii. -/
theorem radialMassTransport_boundary_jets {N : ℕ} (hN : 1 ≤ N)
    {R1 R2 k d1 d2 : ℝ} (hR1 : 0 < R1) (hR2 : 0 < R2)
    (hk : 0 < k) (hd1 : 0 < d1) (hd2 : 0 < d2)
    {U1 U2 : ℝ → ℝ}
    (hU1 : ContinuousOn U1 (Icc (0 : ℝ) R1))
    (hU2 : ContinuousOn U2 (Icc (0 : ℝ) R2))
    (hp1 : ∀ r ∈ Ico (0 : ℝ) R1, 0 < U1 r)
    (hp2 : ∀ r ∈ Ico (0 : ℝ) R2, 0 < U2 r)
    (hm1 : radialMass N U1 R1 = 1)
    (hm2 : radialMass N U2 R2 = 1)
    (hb1 : Tendsto (fun r : ℝ => U1 r / (R1 - r) ^ k)
      (𝓝[<] R1) (𝓝 d1))
    (hb2 : Tendsto (fun r : ℝ => U2 r / (R2 - r) ^ k)
      (𝓝[<] R2) (𝓝 d2)) :
    let tau := radialMassTransport N R2 U1 U2
    let aR : ℝ := (R1 ^ (N - 1) * d1 / (R2 ^ (N - 1) * d2)) ^ (1 / (k + 1))
    0 < aR ∧
    Tendsto (fun r : ℝ => (R2 - tau r) / (R1 - r)) (𝓝[<] R1) (𝓝 aR) ∧
    Tendsto (deriv tau) (𝓝[<] R1) (𝓝 aR) := by
  let tau : ℝ → ℝ := radialMassTransport N R2 U1 U2
  let B : ℝ := R1 ^ (N - 1) * d1 / (R2 ^ (N - 1) * d2)
  let aR : ℝ := B ^ (1 / (k + 1))
  have hS : 0 < AlphaZero.sphereCoefficient N := AlphaZero.sphereCoefficient_pos hN
  have hkp : 0 < k + 1 := by linarith
  have hB : 0 < B :=
    div_pos (mul_pos (pow_pos hR1 _) hd1) (mul_pos (pow_pos hR2 _) hd2)
  have haR : 0 < aR := Real.rpow_pos_of_pos hB _
  obtain ⟨_ht0, _htR, _hct, _hmt, _hbij, hmass, hjets⟩ :=
    radialMassTransport_data hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2
  have htau := (radialMassTransport_tendsto_endpoints hN hR1 hR2 hU1 hU2 hp1 hp2 hm1 hm2).2
  have h1 := radialMass_deficit_limit hN hR1 hk hd1 hU1 hb1
  have h2 : Tendsto
      (fun r : ℝ => (radialMass N U2 R2 - radialMass N U2 (tau r)) /
        (R2 - tau r) ^ (k + 1)) (𝓝[<] R1)
      (𝓝 (AlphaZero.sphereCoefficient N * R2 ^ (N - 1) * d2 / (k + 1))) := by
    simpa only [Function.comp_def] using
      (radialMass_deficit_limit hN hR2 hk hd2 hU2 hb2).comp htau
  have hc2 : AlphaZero.sphereCoefficient N * R2 ^ (N - 1) * d2 / (k + 1) ≠ 0 :=
    (div_pos (mul_pos (mul_pos hS (pow_pos hR2 _)) hd2) hkp).ne'
  have hc : (AlphaZero.sphereCoefficient N * R1 ^ (N - 1) * d1 / (k + 1)) /
      (AlphaZero.sphereCoefficient N * R2 ^ (N - 1) * d2 / (k + 1)) = B := by
    dsimp only [B]
    field_simp [hS.ne', hkp.ne', hd2.ne', (pow_pos hR2 (N - 1)).ne'] <;> ring
  have hpower : Tendsto (fun r : ℝ => ((R2 - tau r) / (R1 - r)) ^ (k + 1))
      (𝓝[<] R1) (𝓝 B) := by
    have hh := h1.div h2 hc2
    rw [hc] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsLT hR1] with r hr
    have htr : tau r ∈ Ioo (0 : ℝ) R2 := (hjets r hr).1
    have hs1 : 0 < R1 - r := sub_pos.mpr hr.2
    have hs2 : 0 < R2 - tau r := sub_pos.mpr htr.2
    have hmpos : 0 < radialMass N U2 R2 - radialMass N U2 (tau r) := by
      exact sub_pos.mpr ((radialMass_strictMonoOn hN hR2 hU2 hp2)
        ⟨htr.1.le, htr.2.le⟩ ⟨hR2.le, le_rfl⟩ htr.2)
    have hdef : radialMass N U1 R1 - radialMass N U1 r =
        radialMass N U2 R2 - radialMass N U2 (tau r) := by
      rw [hm1, hm2, hmass r ⟨hr.1.le, hr.2.le⟩]
    change ((radialMass N U1 R1 - radialMass N U1 r) / (R1 - r) ^ (k + 1)) /
      ((radialMass N U2 R2 - radialMass N U2 (tau r)) / (R2 - tau r) ^ (k + 1)) =
        ((R2 - tau r) / (R1 - r)) ^ (k + 1)
    rw [hdef, Real.div_rpow hs2.le hs1.le (k + 1)]
    field_simp [hmpos.ne', (Real.rpow_pos_of_pos hs1 (k + 1)).ne',
      (Real.rpow_pos_of_pos hs2 (k + 1)).ne'] <;> ring
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] R1, 0 < (R2 - tau r) / (R1 - r) := by
    filter_upwards [Ioo_mem_nhdsLT hR1] with r hr
    exact div_pos (sub_pos.mpr (hjets r hr).1.2) (sub_pos.mpr hr.2)
  have hratio : Tendsto (fun r : ℝ => (R2 - tau r) / (R1 - r)) (𝓝[<] R1) (𝓝 aR) :=
    positive_rpow_root_limit hkp hB hpos hpower
  have haPower : aR ^ (k + 1) = B := by
    change (B ^ (1 / (k + 1))) ^ (k + 1) = B
    rw [← Real.rpow_mul hB.le, one_div_mul_cancel hkp.ne', Real.rpow_one]
  have hvalue : B / aR ^ k = aR := by
    apply (div_eq_iff (Real.rpow_pos_of_pos haR k).ne').mpr
    calc
      B = aR ^ (k + 1) := haPower.symm
      _ = aR * aR ^ k := by rw [Real.rpow_add_one haR.ne']; ring
  have hp1lim : Tendsto (fun r : ℝ => r ^ (N - 1)) (𝓝[<] R1)
      (𝓝 (R1 ^ (N - 1))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow (N - 1)
  have hp2lim : Tendsto (fun r : ℝ => (tau r) ^ (N - 1)) (𝓝[<] R1)
      (𝓝 (R2 ^ (N - 1))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin htau).pow (N - 1)
  have hb2tau : Tendsto (fun r : ℝ => U2 (tau r) / (R2 - tau r) ^ k)
      (𝓝[<] R1) (𝓝 d2) := by
    simpa only [Function.comp_def] using hb2.comp htau
  have hD : Tendsto (fun r : ℝ =>
      (r ^ (N - 1) * (U1 r / (R1 - r) ^ k)) /
        ((tau r) ^ (N - 1) * (U2 (tau r) / (R2 - tau r) ^ k)) /
          ((R2 - tau r) / (R1 - r)) ^ k) (𝓝[<] R1) (𝓝 aR) := by
    have hh := ((hp1lim.mul hb1).div (hp2lim.mul hb2tau)
      (mul_pos (pow_pos hR2 (N - 1)) hd2).ne').div
        (hratio.rpow_const (p := k) (Or.inl haR.ne'))
        (Real.rpow_pos_of_pos haR k).ne'
    change Tendsto (fun r : ℝ =>
      (r ^ (N - 1) * (U1 r / (R1 - r) ^ k)) /
        ((tau r) ^ (N - 1) * (U2 (tau r) / (R2 - tau r) ^ k)) /
          ((R2 - tau r) / (R1 - r)) ^ k) (𝓝[<] R1) (𝓝 (B / aR ^ k)) at hh
    rw [hvalue] at hh
    exact hh
  refine ⟨haR, hratio, hD.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hR1] with r hr
  have htr : tau r ∈ Ioo (0 : ℝ) R2 := (hjets r hr).1
  have hs1 : 0 < R1 - r := sub_pos.mpr hr.2
  have hs2 : 0 < R2 - tau r := sub_pos.mpr htr.2
  have hderiv : deriv tau r =
      r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r)) :=
    (hjets r hr).2.1.deriv
  rw [hderiv, Real.div_rpow hs2.le hs1.le k]
  field_simp [(Real.rpow_pos_of_pos hs1 k).ne', (Real.rpow_pos_of_pos hs2 k).ne',
    (pow_pos htr.1 (N - 1)).ne', (hp2 (tau r) ⟨htr.1.le, htr.2⟩).ne'] <;> ring

/-- Every original pair supplies all scalar assumptions and both genuine
endpoint jets. Different radii are not identified before classification. -/
theorem IsGlobalMaximizer.logRadialTransport_endpoint_data
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta)
    {rho1 rho2 : Profile N}
    (hmax1 : IsGlobalMaximizer N beta rho1) (hrad1 : CenteredRadial rho1)
    (hmax2 : IsGlobalMaximizer N beta rho2) (hrad2 : CenteredRadial rho2) :
    let eta1 := logContinuousRepresentative N beta rho1
    let eta2 := logContinuousRepresentative N beta rho2
    ∃ e1 : Space N, ‖e1‖ = 1 ∧ ∃ e2 : Space N, ‖e2‖ = 1 ∧
      ∃ R1 : ℝ, 0 < R1 ∧ ∃ R2 : ℝ, 0 < R2 ∧
      ∃ d1 : ℝ, 0 < d1 ∧ ∃ d2 : ℝ, 0 < d2 ∧
      let U1 : ℝ → ℝ := fun r => eta1 (r • e1)
      let U2 : ℝ → ℝ := fun r => eta2 (r • e2)
      let tau := radialMassTransport N R2 U1 U2
      let k : ℝ := 1 / (beta - 1)
      let a0 : ℝ := (U1 0 / U2 0) ^ (1 / (N : ℝ))
      let aR : ℝ := (R1 ^ (N - 1) * d1 / (R2 ^ (N - 1) * d2)) ^ (1 / (k + 1))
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
      (∀ r ∈ Icc (0 : ℝ) R1, radialMass N U2 (tau r) = radialMass N U1 r) ∧
      (∀ r ∈ Ioo (0 : ℝ) R1, tau r ∈ Ioo (0 : ℝ) R2 ∧
        HasDerivAt tau
          (r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) r ∧
        0 < r ^ (N - 1) * U1 r / ((tau r) ^ (N - 1) * U2 (tau r))) ∧
      0 < a0 ∧ 0 < aR ∧
      Tendsto (fun r : ℝ => U1 r / (R1 - r) ^ k) (𝓝[<] R1) (𝓝 d1) ∧
      Tendsto (fun r : ℝ => U2 r / (R2 - r) ^ k) (𝓝[<] R2) (𝓝 d2) ∧
      Tendsto (fun r : ℝ => tau r / r) (𝓝[>] 0) (𝓝 a0) ∧
      Tendsto (deriv tau) (𝓝[>] 0) (𝓝 a0) ∧
      Tendsto (fun r : ℝ => (R2 - tau r) / (R1 - r)) (𝓝[<] R1) (𝓝 aR) ∧
      Tendsto (deriv tau) (𝓝[<] R1) (𝓝 aR) := by
  let eta1 : Profile N := logContinuousRepresentative N beta rho1
  let eta2 : Profile N := logContinuousRepresentative N beta rho2
  obtain ⟨e1, he1, e2, he2, R1, hR1, R2, hR2, hrepr1, hrepr2, hU1, hU2,
      hp1, hp2, hz1, hz2, hm1, hm2, ht0, htR, hct, hmt, hbij, hmass, hjets⟩ :=
    hmax1.logRadialTransport_data hN hb hrad1 hmax2 hrad2
  let U1 : ℝ → ℝ := fun r => eta1 (r • e1)
  let U2 : ℝ → ℝ := fun r => eta2 (r • e2)
  let k : ℝ := 1 / (beta - 1)
  have hk : 0 < k := one_div_pos.mpr (sub_pos.mpr hb)
  obtain ⟨Rb1, hRb1, hinside1, houtside1, _hstrict1, _ell1, _hell1, _hder1,
      d1, hd1, hpower1⟩ := hmax1.logContinuousRepresentative_boundary_regular hN hb hrad1
  obtain ⟨Rb2, hRb2, hinside2, houtside2, _hstrict2, _ell2, _hell2, _hder2,
      d2, hd2, hpower2⟩ := hmax2.logContinuousRepresentative_boundary_regular hN hb hrad2
  have hnorm1 (r : ℝ) (hr : 0 ≤ r) : ‖r • e1‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he1, mul_one]
  have hnorm2 (r : ℝ) (hr : 0 ≤ r) : ‖r • e2‖ = r := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he2, mul_one]
  have hReq1 : Rb1 = R1 := by
    apply le_antisymm
    · by_contra hn
      have hlt : R1 < Rb1 := lt_of_not_ge hn
      have hpos : 0 < U1 R1 := hinside1 (R1 • e1) (by rw [hnorm1 R1 hR1.le]; exact hlt)
      have hzero : U1 R1 = 0 := hz1 R1 le_rfl
      rw [hzero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    · by_contra hn
      have hlt : Rb1 < R1 := lt_of_not_ge hn
      have hpos : 0 < U1 Rb1 := hp1 Rb1 ⟨hRb1.le, hlt⟩
      have hzero : U1 Rb1 = 0 :=
        houtside1 (Rb1 • e1) (hnorm1 Rb1 hRb1.le).ge
      rw [hzero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
  have hReq2 : Rb2 = R2 := by
    apply le_antisymm
    · by_contra hn
      have hlt : R2 < Rb2 := lt_of_not_ge hn
      have hpos : 0 < U2 R2 := hinside2 (R2 • e2) (by rw [hnorm2 R2 hR2.le]; exact hlt)
      have hzero : U2 R2 = 0 := hz2 R2 le_rfl
      rw [hzero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    · by_contra hn
      have hlt : Rb2 < R2 := lt_of_not_ge hn
      have hpos : 0 < U2 Rb2 := hp2 Rb2 ⟨hRb2.le, hlt⟩
      have hzero : U2 Rb2 = 0 :=
        houtside2 (Rb2 • e2) (hnorm2 Rb2 hRb2.le).ge
      rw [hzero] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
  have hb1 := hpower1 e1 he1
  have hb2 := hpower2 e2 he2
  change Tendsto (fun r : ℝ => U1 r / (Rb1 - r) ^ k) (𝓝[<] Rb1) (𝓝 d1) at hb1
  change Tendsto (fun r : ℝ => U2 r / (Rb2 - r) ^ k) (𝓝[<] Rb2) (𝓝 d2) at hb2
  rw [hReq1] at hb1
  rw [hReq2] at hb2
  obtain ⟨ha0, hr0, hd0⟩ :=
    radialMassTransport_center_jets hN hR1 hR2 hU1 hU2 hp1 hp2 hz1 hz2 hm1 hm2
  obtain ⟨haR, hrR, hdR⟩ :=
    radialMassTransport_boundary_jets hN hR1 hR2 hk hd1 hd2 hU1 hU2 hp1 hp2 hm1 hm2 hb1 hb2
  exact ⟨e1, he1, e2, he2, R1, hR1, R2, hR2, d1, hd1, d2, hd2, hrepr1, hrepr2,
    hU1, hU2, hp1, hp2, hz1, hz2, hm1, hm2, ht0, htR, hct, hmt, hbij, hmass, hjets,
    ha0, haR, hb1, hb2, hr0, hd0, hrR, hdR⟩

end TfcTf000.CriticalLog

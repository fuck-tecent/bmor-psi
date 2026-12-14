import Conjectures.Tfc.Tf026.N07NewtonKernelIVP
import Conjectures.Tfc.Tf026.N07NewtonKernelRepresentation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original Jacobi zero-tail contraction

F041 / D1. The signed representation is already a derived theorem. Zero
signed coefficient gives its actual Volterra tail identity. The original
weighted supremum contracts by the exact two-power Newton integral, using
the actual coefficient decay. Physical Cauchy uniqueness then extends the
zero tail through all nonnegative radii. No variation sign is assumed.

The two private Newton power-kernel proofs are literal source reuse from
frozen NewtonTailUniqueness, with no alteration to the accepted project.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelZeroTail

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonSourceAsymptotics
open TfcTf000.NewtonSubcriticalTailInputs TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelRepresentation TfcTf000.NewtonKernelIVP

private theorem tail_kernel_nonneg {n r s : ℝ} (hn : 2 < n)
    (hr : 0 < r) (hrs : r ≤ s) :
    0 ≤ r ^ (2 - n) * s ^ (n - 1) - s := by
  have hs : 0 < s := hr.trans_le hrs
  have hpow := Real.rpow_le_rpow hr.le hrs (sub_pos.mpr hn).le
  have hpi : r ^ (2 - n) * r ^ (n - 2) = 1 := by
    rw [← Real.rpow_add hr, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
  have hrat : 1 ≤ r ^ (2 - n) * s ^ (n - 2) := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr.le _)
  have hsrow : s ^ (n - 1) = s ^ (n - 2) * s := by
    calc
      _ = s ^ ((n - 2) + 1) := by congr 1; ring
      _ = s ^ (n - 2) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hsrow]
  nlinarith

/-- Exact integration of the same nonnegative power kernel as G4.1.
This is proved from the two ordinary convergent improper power integrals. -/
private theorem tail_kernel_power {n a r : ℝ} (hn : 2 < n)
    (ha : n < a) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) ∧
      r ^ (n - 2) / (n - 2) *
        (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
          r ^ (n - a) / ((a - n) * (a - 2)) := by
  have hna : n - 1 - a < -1 := by linarith
  have h2a : 1 - a < -1 := by linarith
  have hI1 := integrableOn_Ioi_rpow_of_lt hna hr
  have hI2 := integrableOn_Ioi_rpow_of_lt h2a hr
  have heq : EqOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a))
      (fun s : ℝ => r ^ (2 - n) * s ^ (n - 1 - a) - s ^ (1 - a)) (Ioi r) := by
    intro s hs
    have hs0 := hr.trans (mem_Ioi.mp hs)
    calc
      _ = r ^ (2 - n) * (s ^ (n - 1) * s ^ (-a)) - s ^ (1 : ℝ) * s ^ (-a) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hs0, ← Real.rpow_add hs0,
          show n - 1 + -a = n - 1 - a by ring, show (1 : ℝ) + -a = 1 - a by ring]
  have hI : IntegrableOn (fun s : ℝ => (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) (Ioi r) :=
    IntegrableOn.congr_fun ((hI1.const_mul (r ^ (2 - n))).sub hI2) heq.symm measurableSet_Ioi
  refine ⟨hI, ?_⟩
  have hInt : (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-a)) =
      r ^ (2 - n) * (-r ^ (n - a) / (n - a)) - (-r ^ (2 - a) / (2 - a)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => heq hs),
      integral_sub (hI1.const_mul _) hI2, integral_const_mul,
      integral_Ioi_rpow_of_lt hna hr, integral_Ioi_rpow_of_lt h2a hr,
      show n - 1 - a + 1 = n - a by ring, show (1 : ℝ) - a + 1 = 2 - a by ring]
  have hpi : r ^ (n - 2) * r ^ (2 - n) = 1 := by
    rw [← Real.rpow_add hr, show n - 2 + (2 - n) = 0 by ring, Real.rpow_zero]
  have hpa : r ^ (n - 2) * r ^ (2 - a) = r ^ (n - a) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [hInt]
  calc
    _ = (-(r ^ (n - 2) * r ^ (2 - n)) * r ^ (n - a) / (n - a) +
        (r ^ (n - 2) * r ^ (2 - a)) / (2 - a)) / (n - 2) := by ring
    _ = (-r ^ (n - a) / (n - a) + r ^ (n - a) / (2 - a)) / (n - 2) := by
      rw [hpi, hpa]
      ring
    _ = _ := by
      field_simp [(sub_pos.mpr hn).ne', (sub_pos.mpr ha).ne',
        (sub_neg.mpr ha).ne, (sub_neg.mpr (hn.trans ha)).ne,
        (sub_pos.mpr (hn.trans ha)).ne'] <;> ring

/-- The signed zero-mass Newton potential has exactly the source's
Volterra kernel; absolute convergence follows from the paid scalar moments. -/
theorem radialPotential_zeroMass_volterra {N : ℕ} {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ)))
    (hzero : (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) = 0)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) (Ioi r) ∧
      radialPotential N rho r =
        -(∫ s in Ioi r, (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) / ((N : ℝ) - 2) := by
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := fun _ hs => hr.trans hs
  have hM := hmass.mono_set hsub
  have hT := htail.mono_set hsub
  have hK : IntegrableOn (fun s : ℝ => (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) (Ioi r) :=
    IntegrableOn.congr_fun ((hM.const_mul (r ^ (2 - (N : ℝ)))).sub hT)
      (fun _ _ => by dsimp; ring) measurableSet_Ioi
  refine ⟨hK, ?_⟩
  have hrest : (∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s) = -radialMass N rho r := by
    have h := setIntegral_sdiff measurableSet_Ioc hmass
      (show Ioc (0 : ℝ) r ⊆ Ioi (0 : ℝ) from fun _ hs => hs.1)
    rw [Ioi_sdiff_Ioc, max_eq_right hr.le, hzero] at h
    simpa only [radialMass, intervalIntegral.integral_of_le hr.le, zero_sub] using h
  have hkernel : (∫ s in Ioi r, (r ^ (2 - (N : ℝ)) * s ^ ((N : ℝ) - 1) - s) * rho s) =
      -(r ^ (2 - (N : ℝ)) * radialMass N rho r) - radialTail rho r := by
    calc
      _ = ∫ s in Ioi r, r ^ (2 - (N : ℝ)) * (s ^ ((N : ℝ) - 1) * rho s) - s * rho s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        ring
      _ = r ^ (2 - (N : ℝ)) * (∫ s in Ioi r, s ^ ((N : ℝ) - 1) * rho s) - radialTail rho r := by
        rw [integral_sub (hM.const_mul _) hT, integral_const_mul]
        rfl
      _ = _ := by rw [hrest]; ring
  rw [hkernel, radialPotential]
  ring

/-- Actual weighted-supremum contraction for the linear physical equation.
The signed total-mass condition is precisely the zero-tail case, rather than
an extra condition in the final kernel theorem. -/
theorem jacobi_eqOn_zero_tail_of_zeroMass {N : ℕ} (hN : 3 ≤ N) {a z : ℝ → ℝ}
    (hz : WeightedC2Variation ((N : ℝ) - 2) z)
    (hrep : ∀ r > 0, z r = radialPotential N (fun s => a s * z s) r)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * (a s * z s)) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * (a s * z s)) (Ioi (0 : ℝ)))
    (hzero : (∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * (a s * z s)) = 0)
    {gamma : ℝ} (hgamma : (N : ℝ) < gamma)
    (hcoeff : ∃ C R0 : ℝ, 0 < C ∧ 0 < R0 ∧ ∀ r ≥ R0,
      ‖a r‖ ≤ C * r ^ (-gamma + ((N : ℝ) - 2))) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, z r = 0 := by
  let n : ℝ := N
  have hn : 2 < n := by dsimp only [n]; exact_mod_cast (by omega : 2 < N)
  have hng : n < gamma := hgamma
  have hden : 0 < (gamma - n) * (gamma - 2) :=
    mul_pos (sub_pos.mpr hng) (sub_pos.mpr (hn.trans hng))
  obtain ⟨C, R0, hC, hR0, hb⟩ := hcoeff
  have ht : Tendsto (fun r : ℝ => C * r ^ (n - gamma) / ((gamma - n) * (gamma - 2)))
      atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hng)).const_mul C |>.div_const ((gamma - n) * (gamma - 2))
    simpa only [neg_sub, mul_zero, zero_div] using h
  have he : ∀ᶠ r : ℝ in atTop, R0 ≤ r ∧ C * r ^ (n - gamma) / ((gamma - n) * (gamma - 2)) < 1 := by
    filter_upwards [eventually_ge_atTop R0, ht.eventually (eventually_lt_nhds zero_lt_one)] with r hR hc
    exact ⟨hR, hc⟩
  obtain ⟨R, hRR, hcon⟩ := he.exists
  have hR : 0 < R := hR0.trans_le hRR
  let S : Set ℝ := (fun r : ℝ => r ^ (n - 2) * ‖z r‖) '' Ici R
  have hS : S.Nonempty := ⟨_, ⟨R, mem_Ici.mpr le_rfl, rfl⟩⟩
  obtain ⟨Cz, hCz, hzb⟩ := hz.bounded
  have hSb : BddAbove S := by
    refine ⟨Cz, ?_⟩
    rintro v ⟨r, hr, rfl⟩
    have hr0 : 0 < r := hR.trans_le hr
    have hpw : r ^ (n - 2) ≤ (1 + r) ^ (n - 2) :=
      Real.rpow_le_rpow hr0.le (by linarith) (sub_pos.mpr hn).le
    exact (mul_le_mul_of_nonneg_right hpw (norm_nonneg _)).trans
      (by simpa only [Real.norm_eq_abs] using (hzb r hr0.le).1)
  let M : ℝ := sSup S
  have hMb : ∀ r ≥ R, r ^ (n - 2) * ‖z r‖ ≤ M :=
    fun r hr => le_csSup hSb ⟨r, hr, rfl⟩
  have hM : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg hR.le _) (norm_nonneg _)).trans (hMb R le_rfl)
  have hSource : ∀ s ≥ R, ‖a s * z s‖ ≤ C * M * s ^ (-gamma) := by
    intro s hs
    have hs0 := hR.trans_le hs
    have hpi : s ^ (2 - n) * s ^ (n - 2) = 1 := by
      rw [← Real.rpow_add hs0, show 2 - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hD := mul_le_mul_of_nonneg_left (hMb s hs) (Real.rpow_nonneg hs0.le (2 - n))
    rw [← mul_assoc, hpi, one_mul] at hD
    have hzBound : ‖z s‖ ≤ M * s ^ (2 - n) := by simpa only [mul_comm] using hD
    calc
      _ = ‖a s‖ * ‖z s‖ := norm_mul _ _
      _ ≤ (C * s ^ (-gamma + (n - 2))) * (M * s ^ (2 - n)) :=
        mul_le_mul (hb s (hRR.trans hs)) hzBound (norm_nonneg _)
          (mul_nonneg hC.le (Real.rpow_nonneg hs0.le _))
      _ = C * M * s ^ (-gamma) := by
        have hpowers : s ^ (-gamma + (n - 2)) * s ^ (2 - n) = s ^ (-gamma) := by
          rw [← Real.rpow_add hs0]
          congr 1
          ring
        calc
          _ = C * M * (s ^ (-gamma + (n - 2)) * s ^ (2 - n)) := by ring
          _ = _ := by rw [hpowers]
  have hcontract : ∀ r ≥ R, r ^ (n - 2) * ‖z r‖ ≤
      (C * R ^ (n - gamma) / ((gamma - n) * (gamma - 2))) * M := by
    intro r hr
    have hr0 := hR.trans_le hr
    have hVolterra := radialPotential_zeroMass_volterra hmass htail hzero hr0
    have hpower := tail_kernel_power hn hng hr0
    have hzEq : z r = -(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * (a s * z s)) / (n - 2) :=
      (hrep r hr0).trans hVolterra.2
    have hmajor : IntegrableOn (fun s : ℝ => C * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma))) (Ioi r) :=
      hpower.1.const_mul (C * M)
    have hJ : ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * (a s * z s))‖ ≤
        ∫ s in Ioi r, C * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma)) := by
      apply norm_integral_le_of_norm_le hmajor
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      apply Eventually.of_forall
      intro s hs
      have hsr := mem_Ioi.mp hs
      have hker := tail_kernel_nonneg hn hr0 hsr.le
      calc
        _ = (r ^ (2 - n) * s ^ (n - 1) - s) * ‖a s * z s‖ := by
          rw [norm_mul, Real.norm_of_nonneg hker]
        _ ≤ (r ^ (2 - n) * s ^ (n - 1) - s) * (C * M * s ^ (-gamma)) :=
          mul_le_mul_of_nonneg_left (hSource s (hr.trans hsr.le)) hker
        _ = _ := by ring
    have hpowR : r ^ (n - gamma) ≤ R ^ (n - gamma) :=
      Real.rpow_le_rpow_of_nonpos hR hr (sub_neg.mpr hng).le
    calc
      _ = (r ^ (n - 2) / (n - 2)) * ‖(∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * (a s * z s))‖ := by
        rw [hzEq, norm_div, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hn).le]
        ring
      _ ≤ (r ^ (n - 2) / (n - 2)) * (∫ s in Ioi r, C * M * ((r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma))) :=
        mul_le_mul_of_nonneg_left hJ (div_nonneg (Real.rpow_nonneg hr0.le _) (sub_pos.mpr hn).le)
      _ = C * M * ((r ^ (n - 2) / (n - 2)) * (∫ s in Ioi r, (r ^ (2 - n) * s ^ (n - 1) - s) * s ^ (-gamma))) := by
        rw [integral_const_mul]
        ring
      _ = C * M * (r ^ (n - gamma) / ((gamma - n) * (gamma - 2))) := by rw [hpower.2]
      _ ≤ C * M * (R ^ (n - gamma) / ((gamma - n) * (gamma - 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpowR hden.le) (mul_nonneg hC.le hM)
      _ = _ := by ring
  have hMc : M ≤ (C * R ^ (n - gamma) / ((gamma - n) * (gamma - 2))) * M := by
    apply csSup_le hS
    rintro v ⟨r, hr, rfl⟩
    exact hcontract r hr
  have hMz : M = 0 := by nlinarith
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hp := Real.rpow_pos_of_pos (hR.trans_le hr) (n - 2)
  have hnorm : ‖z r‖ = 0 := by
    have h := hMb r hr
    rw [hMz] at h
    nlinarith [norm_nonneg (z r)]
  exact norm_eq_zero.mp hnorm

/-- The original D1 zero-coefficient implication, with every representation,
moment and coefficient-rate input paid from the actual ground and variation. -/
theorem ground_jacobi_eq_zero_of_tailCoefficient_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hzero : variationTailCoefficient params u theta z = 0) : ∀ r ≥ 0, z r = 0 := by
  have hn : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
  have hm : (params.N : ℝ) - 2 ≠ 0 := by linarith
  have htotal : (∫ r in Ioi (0 : ℝ), r ^ ((params.N : ℝ) - 1) *
      signedRadialDensity params u theta z r) = 0 := by
    exact (div_eq_zero_iff.mp hzero).resolve_right hm
  obtain ⟨hmass, htail⟩ := ground_jacobi_moments_integrable hu hN ha w hp2 theta hz
  have hg : (params.N : ℝ) < ((params.N : ℝ) - 2) * sourceDensityExponent params := by
    have h := (sourceDensityExponent_subcritical_bounds hu.isAdmissible hN ha hp2).2
    linarith
  obtain ⟨R, hR, hzeroTail⟩ := jacobi_eqOn_zero_tail_of_zeroMass hN hz
    (ground_jacobi_eq_radialPotential hu hN ha w hp2 theta hz hODE) hmass htail htotal hg (by
      obtain ⟨C, R0, hC, hR0, hb⟩ := ground_radialJacobiCoefficient_tail_bound hu hN ha w hp2 theta
      refine ⟨C, R0, hC, hR0, ?_⟩
      intro r hr
      convert hb r hr using 1 <;> congr 1 <;> ring)
  have hevent : z =ᶠ[𝓝 (R + 1)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : R < R + 1)] with r hr
    exact hzeroTail r (mem_Ioi.mp hr).le
  have hd : deriv z (R + 1) = 0 := by simpa only [deriv_const] using hevent.deriv_eq
  exact jacobi_eq_zero_of_cauchy_zero hN (radialJacobiCoefficient_continuous hu hp2 theta)
    hz.regular hODE (by linarith : 0 < R + 1) (hzeroTail (R + 1) (by linarith)) hd

/-- The derived signed tail coefficient of a nonzero original variation
cannot vanish. No nonzero-coefficient premise is inserted later. -/
theorem ground_jacobi_tailCoefficient_ne_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hnonzero : ∃ r ≥ 0, z r ≠ 0) : variationTailCoefficient params u theta z ≠ 0 := by
  intro hzero
  obtain ⟨r, hr, hzr⟩ := hnonzero
  exact hzr (ground_jacobi_eq_zero_of_tailCoefficient_zero hu hN ha w hp2 theta hz hODE hzero r hr)

end TfcTf000.NewtonKernelZeroTail

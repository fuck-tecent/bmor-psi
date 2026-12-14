import Conjectures.Tfc.Tf026.N07NewtonCenter
import Conjectures.Tfc.Tf026.N07OriginalCore
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The actual original Newton center second derivative

F027 / G1.2. A genuine right limit of the density gives the weighted local
mass limit by integration between constant density bounds. OriginalCore pays
that limit for every original weak-radial ground state at all admissible p.
The actual Newton derivative on both sides of a ray then has derivative
-L/N at zero. The raw radial witness value at zero is not prescribed and no
second derivative is assumed. A spatial Hessian extension is separate.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonCenterSecond

open TfcTf000.NewtonRadial TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal
open TfcTf000.NewtonDifferentiation TfcTf000.NewtonCenter

private theorem radialMass_between {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {a b r : ℝ} (hr : 0 < r)
    (hb : ∀ s ∈ Ioc (0 : ℝ) r, a ≤ rho s ∧ rho s ≤ b) :
    a * (r ^ N / (N : ℝ)) ≤ radialMass N rho r ∧
      radialMass N rho r ≤ b * (r ^ N / (N : ℝ)) := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hI : IntervalIntegrable (fun s : ℝ => s ^ ((N : ℝ) - 1)) volume 0 r := by
    have hnat : Continuous (fun s : ℝ => s ^ (N - 1)) := by fun_prop
    have hnati : IntervalIntegrable (fun s : ℝ => s ^ (N - 1)) volume 0 r :=
      hnat.intervalIntegrable 0 r
    simpa only [← hcast, Real.rpow_natCast] using
      hnati
  have hIp : IntegrableOn (fun s : ℝ => s ^ ((N : ℝ) - 1)) (Ioc (0 : ℝ) r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 hI
  have hpow : (∫ s in (0 : ℝ)..r, s ^ ((N : ℝ) - 1)) = r ^ N / (N : ℝ) := by
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
    calc
      _ = ∫ s in (0 : ℝ)..r, s ^ (N - 1) := by
        simp only [← hcast, Real.rpow_natCast]
      _ = _ := by
        simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
          (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))
  constructor
  · calc
      _ = ∫ s in (0 : ℝ)..r, a * s ^ ((N : ℝ) - 1) := by
        rw [intervalIntegral.integral_const_mul, hpow]
      _ ≤ radialMass N rho r := by
        simp only [radialMass, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (hIp.const_mul a)
          (hmass.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro s hs
        calc
          _ = s ^ ((N : ℝ) - 1) * a := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hb s hs).1
            (Real.rpow_nonneg hs.1.le _)
  · calc
      radialMass N rho r ≤ ∫ s in (0 : ℝ)..r, b * s ^ ((N : ℝ) - 1) := by
        simp only [radialMass, intervalIntegral.integral_of_le hr.le]
        apply setIntegral_mono_on (hmass.mono_set Ioc_subset_Ioi_self)
          (hIp.const_mul b) measurableSet_Ioc
        intro s hs
        calc
          _ ≤ s ^ ((N : ℝ) - 1) * b := mul_le_mul_of_nonneg_left (hb s hs).2
            (Real.rpow_nonneg hs.1.le _)
          _ = _ := mul_comm _ _
      _ = _ := by rw [intervalIntegral.integral_const_mul, hpow]

/-- The source local mass expansion follows from the genuine density right
limit; no Taylor or mass asymptotic is assumed. -/
theorem radialMass_scaled_tendsto_origin {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {L : ℝ} (hlim : Tendsto rho (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => radialMass N rho r / r ^ N) (𝓝[>] 0) (𝓝 (L / (N : ℝ))) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro eps heps
  let eta : ℝ := eps * (N : ℝ) / 2
  have heta : 0 < eta := div_pos (mul_pos heps hNr) (by norm_num)
  obtain ⟨delta, hd, hdelta⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim eta heta
  refine ⟨delta, hd, ?_⟩
  intro r hr hdist
  have hr0 : 0 < r := hr
  have hrdelta : r < delta := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hr0] using hdist
  have hb : ∀ s ∈ Ioc (0 : ℝ) r, L - eta ≤ rho s ∧ rho s ≤ L + eta := by
    intro s hs
    have hsd : dist s (0 : ℝ) < delta := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt hrdelta
    have hc := hdelta hs.1 hsd
    rw [Real.dist_eq] at hc
    have hh := abs_lt.mp hc
    constructor <;> linarith
  have hi := radialMass_between hN hmass hr0 hb
  have hpr : 0 < r ^ N := pow_pos hr0 _
  have hlo : (L - eta) / (N : ℝ) ≤ radialMass N rho r / r ^ N := by
    apply (le_div_iff₀ hpr).mpr
    calc
      _ = (L - eta) * (r ^ N / (N : ℝ)) := by ring
      _ ≤ _ := hi.1
  have hhi : radialMass N rho r / r ^ N ≤ (L + eta) / (N : ℝ) := by
    apply (div_le_iff₀ hpr).mpr
    calc
      _ ≤ (L + eta) * (r ^ N / (N : ℝ)) := hi.2
      _ = _ := by ring
  have hetaval : eta / (N : ℝ) = eps / 2 := by
    dsimp only [eta]
    field_simp [hNr.ne']
  rw [sub_div, hetaval] at hlo
  rw [add_div, hetaval] at hhi
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

private theorem radialSlope_div_eq {N : ℕ} {rho : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    radialSlope N rho r / r = -(radialMass N rho r / r ^ N) := by
  have hpow : r ^ ((N : ℝ) - 1) * r = r ^ N := by
    have he : ((N : ℝ) - 1) + 1 = (N : ℝ) := by ring
    calc
      _ = r ^ ((N : ℝ) - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (N : ℝ) := by rw [← Real.rpow_add hr, he]
      _ = _ := Real.rpow_natCast r N
  rw [radialSlope_eq_quotient hr, div_div, hpow, neg_div]

/-- The first-order source expansion of the actual integrated slope at zero. -/
theorem radialSlope_div_tendsto_origin {N : ℕ} (hN : 1 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    {L : ℝ} (hlim : Tendsto rho (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => radialSlope N rho r / r) (𝓝[>] 0) (𝓝 (-L / (N : ℝ))) := by
  have ht : Tendsto (fun r => -(radialMass N rho r / r ^ N))
      (𝓝[>] 0) (𝓝 (-L / (N : ℝ))) := by
    simpa only [neg_div] using (radialMass_scaled_tendsto_origin hN hmass hlim).neg
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (radialSlope_div_eq (mem_Ioi.mp hr)).symm

private theorem solution_potential_hasDerivAt_neg {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    {r : ℝ} (hr : r < 0) :
    HasDerivAt (fun t : ℝ => potential params u (t • theta.1))
      (-radialSlope params.N (fun s => |w.radial s| ^ params.p) (-r)) r := by
  have hd : HasDerivAt
      (fun t : ℝ => radialPotential params.N (fun s => |w.radial s| ^ params.p) (-t))
      (-radialSlope params.N (fun s => |w.radial s| ^ params.p) (-r)) r := by
    simpa only [Function.comp_def, id_eq, mul_neg_one] using
      (radialPotential_hasDerivAt_of_mass hN (solution_radialMass_integrable hu hp hN w)
        (neg_pos.mpr hr)).comp r (hasDerivAt_id' r).neg
  apply hd.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hr] with t ht
  have ht0 : t < 0 := mem_Iio.mp ht
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hnorm : ‖t • theta.1‖ = -t := by
    rw [norm_smul, Real.norm_eq_abs, htheta, abs_of_neg ht0, mul_one]
  have hx : t • theta.1 ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact neg_pos.mpr ht0)
  rw [solution_potential_eq_newton hu hp hN ha w hx, hnorm]

/-- OriginalCore supplies the genuine positive origin density limit. The
actual potential derivative then has second derivative -L/N at zero on every
unit ray, without an assumed center derivative or raw radial value. -/
theorem ground_potential_hasDerivAt_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) ∧
      HasDerivAt (deriv (fun t : ℝ => potential params u (t • theta.1)))
        (-L / (params.N : ℝ)) 0 := by
  obtain ⟨L, hL, hlim⟩ := TfcTf000.OriginalPositiveInverse.ground_radial_density_origin w hu
  have ht := radialSlope_div_tendsto_origin (by omega : 1 ≤ params.N)
    (solution_radialMass_integrable hu.isSolution hu.isAdmissible hN w) hlim
  have htfull := ht.comp tendsto_abs_nhdsNE_zero
  change Tendsto (fun r : ℝ =>
    radialSlope params.N (fun s => |w.radial s| ^ params.p) |r| / |r|)
    (𝓝[≠] 0) (𝓝 (-L / (params.N : ℝ))) at htfull
  refine ⟨L, hL, hlim, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field,
    solution_potential_deriv_zero hu.isSolution hu.isAdmissible hN ha w theta.1]
  simp only [sub_zero]
  apply htfull.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrne : r ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using hr
  rcases lt_or_gt_of_ne hrne with hrneg | hrpos
  · rw [(solution_potential_hasDerivAt_neg hu.isSolution hu.isAdmissible hN ha w theta hrneg).deriv,
      abs_of_neg hrneg, div_neg, neg_div]
  · rw [(solution_potential_hasDerivAt hu.isSolution hu.isAdmissible hN ha w theta hrpos).deriv,
      abs_of_pos hrpos]

/-- The literal second derivative at zero equals the negative actual origin
density limit divided by N in every original admissible p sector. -/
theorem ground_potential_second_deriv_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun r : ℝ => |w.radial r| ^ params.p) (𝓝[>] 0) (𝓝 L) ∧
      deriv (deriv (fun t : ℝ => potential params u (t • theta.1))) 0 =
        -L / (params.N : ℝ) := by
  obtain ⟨L, hL, hlim, hd⟩ := ground_potential_hasDerivAt_deriv_zero hu hN ha w theta
  exact ⟨L, hL, hlim, hd.deriv⟩

end TfcTf000.NewtonCenterSecond

import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf039.CriticalProfileDensityEuler

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original critical root Euler law from the actual density optimizer

F042 / TF029, original Section 1 (1.4). The full-class density Euler law
is converted to the original root equation on its positive set. On the
zero set, p>1 makes both original root powers vanish; no derivative of
rho^m at zero is asserted when m<1. The bare original potential rows are
genuinely integrable a.e., including that zero set. A nonempty sharp root
optimizer and its Euler law are constructed for EVERY original finite
alpha. Physical unit coefficients and the full-real own-P minimum remain
separate obligations; no original ground is claimed in this module.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Re-powering the actual density root identifies the literal Gamma
potential at every x. The separate row-finiteness theorem below pays its
analytic meaning rather than inferring it from this integral identity. -/
theorem densityRoot_potential_eq {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hnn : NonnegativeAE rho) (alpha : ℝ) (x : Space N) :
    potential (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho) x =
      SmallSetInteraction.densityPotential N alpha rho x := by
  change (∫ y : Space N, rieszKernel N alpha (x - y) *
    absPow (N := N) p (densityRoot (N := N) p rho) y ∂lebesgue N) =
      ∫ y : Space N, rieszKernel N alpha (x - y) * rho y ∂lebesgue N
  apply integral_congr_ae
  filter_upwards [densityRoot_density_ae hp hnn] with y hy
  rw [hy]

/-- Actual potential-row finiteness for every unit density root, on the
whole space and hence also where that root is zero. -/
theorem DensityClass.root_potential_integrable_ae {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) :
    ∀ᵐ x ∂lebesgue N,
      Integrable (fun y : Space N => rieszKernel N alpha (x - y) *
        absPow (N := N) p (densityRoot (N := N) p rho) y) (lebesgue N) := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hroot := hrho.root_admissible (zero_lt_one.trans hp) alpha
  exact hroot.potential_integrable_ae hparams

/-- The two positive-set power identities used to convert (1.4), including
all 1<p<2 and p>2. No identity involving a negative power at zero is used. -/
theorem positive_density_root_power_identities {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    r ^ (2 / p - 1) * (r ^ (1 / p)) ^ (p - 1) = r ^ (1 / p) ∧
      r * (r ^ (1 / p)) ^ (p - 1) = (r ^ (1 / p)) ^ (2 * p - 1) := by
  have hroot : (r ^ (1 / p)) ^ p = r := by
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  have hexp : (2 / p - 1) + (1 / p) * (p - 1) = 1 / p := by
    field_simp [hp.ne'] <;> ring
  have hw : 0 < r ^ (1 / p) := Real.rpow_pos_of_pos hr _
  constructor
  · rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, hexp]
  · calc
      r * (r ^ (1 / p)) ^ (p - 1) =
          (r ^ (1 / p)) ^ p * (r ^ (1 / p)) ^ (p - 1) := by rw [hroot]
      _ = (r ^ (1 / p)) ^ (p + (p - 1)) := (Real.rpow_add hw _ _).symm
      _ = (r ^ (1 / p)) ^ (2 * p - 1) := by congr 1 <;> ring

/-- The actual original ROOT Euler equation on the entire space, derived
from the density variation and positive-level exhaustion. The coefficients
are the existing arbitrary-p quotient exponents at the literal critical
tuple, and the interaction is that of this actual original root. -/
theorem DensityClass.root_euler {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hrho : DensityClass N (2 / p) rho) (hmeas : Measurable rho)
    (hmax : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    ∀ᵐ x ∂lebesgue N,
      potential (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot (N := N) p rho) x * (densityRoot (N := N) p rho x) ^ (p - 1) =
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
        (densityRoot (N := N) p rho) *
        (AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) / p *
          densityRoot (N := N) p rho x +
        AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
          (densityRoot (N := N) p rho x) ^ (2 * p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hD : interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
      (densityRoot (N := N) p rho) = rieszDensityEnergy N alpha rho :=
    hrho.root_interaction_eq_pair hparams
  have hpos := hrho.densityEuler_on_positive_set hN hp ha haN hac hmeas hmax
  rw [AlphaZero.critical_massExponent hN hp alpha,
    AlphaZero.critical_localExponent hN hp alpha]
  filter_upwards [hrho.nonnegative, hpos] with x hxnn hxEuler
  change 0 ≤ rho x at hxnn
  have hw : densityRoot (N := N) p rho x = rho x ^ (1 / p) := by
    simp only [densityRoot, absPow, abs_of_nonneg hxnn]
  by_cases hx : rho x = 0
  · have hwzero : densityRoot (N := N) p rho x = 0 := by
      rw [hw, hx, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    rw [hwzero, Real.zero_rpow (sub_pos.mpr hp).ne',
      Real.zero_rpow (show 2 * p - 1 ≠ 0 by linarith)]
    ring
  · have hxpos : 0 < rho x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hid := positive_density_root_power_identities hp0 hxpos
    have hfirst : rho x ^ (2 / p - 1) *
        (densityRoot (N := N) p rho x) ^ (p - 1) = densityRoot (N := N) p rho x := by
      simpa only [hw] using hid.1
    have hsecond : rho x * (densityRoot (N := N) p rho x) ^ (p - 1) =
        (densityRoot (N := N) p rho x) ^ (2 * p - 1) := by
      simpa only [hw] using hid.2
    calc
      _ = rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p * rho x ^ (2 / p - 1) +
            (1 - alpha / ((N : ℝ) * (p - 1))) * rho x) *
          (densityRoot (N := N) p rho x) ^ (p - 1) := by
        rw [densityRoot_potential_eq hp0 hrho.nonnegative alpha x, hxEuler hxpos]
      _ = rieszDensityEnergy N alpha rho *
          ((p * alpha / ((N : ℝ) * (p - 1))) / p *
            (rho x ^ (2 / p - 1) * (densityRoot (N := N) p rho x) ^ (p - 1)) +
          (1 - alpha / ((N : ℝ) * (p - 1))) *
            (rho x * (densityRoot (N := N) p rho x) ^ (p - 1))) := by ring
      _ = _ := by rw [hfirst, hsecond, ← hD]

/-- NONVACUOUS actual sharp root optimizer and its original coefficient
Euler law for EVERY original finite alpha. The whole real-domain bound
and the genuinely integrable bare rows are paid conclusions. Neither a
root, optimizer, Euler law nor ground is a premise of this producer. -/
theorem exists_sharp_root_euler {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ w : Profile N,
      AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) w ∧
      (∀ x, 0 ≤ w x) ∧ NonzeroAE w ∧ massL2 w = 1 ∧ localLq (N := N) (2 * p) w = 1 ∧
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w =
        unitDensitySupremum N p alpha ∧
      (∀ᵐ x ∂lebesgue N, Integrable (fun y : Space N =>
        rieszKernel N alpha (x - y) * absPow (N := N) p w y) (lebesgue N)) ∧
      (∀ᵐ x ∂lebesgue N,
        potential (AlphaZero.zeroParameters N p (2 * p) alpha) w x * (w x) ^ (p - 1) =
          interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w *
            (AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) / p * w x +
              AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
                (w x) ^ (2 * p - 1))) ∧
      (∀ v : Profile N, AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) v →
        interaction (AlphaZero.zeroParameters N p (2 * p) alpha) v ≤
          interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w *
            AlphaZero.momentProduct (AlphaZero.zeroParameters N p (2 * p) alpha) v) := by
  obtain ⟨rho, hmeas, hnn, hcenter, hrho, hmax, heuler⟩ :=
    exists_centered_measurable_density_euler hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  refine ⟨densityRoot (N := N) p rho, hrho.root_admissible hp0 alpha,
    densityRoot_nonnegative p rho, hrho.root_nonzero hp0,
    hrho.root_massL2 hp0, hrho.root_localLq hp0, ?_,
    hrho.root_potential_integrable_ae hN hp ha haN hac,
    hrho.root_euler hN hp ha haN hac hmeas hmax, ?_⟩
  · exact (hrho.root_interaction_eq_pair hparams).trans hmax
  · exact (hrho.root_sharp_quotient_data hN hp ha haN hac hmax).2

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Original critical physical normalization, with its own constraint

F042 / TF029, original Section 1 (1.5)-(1.6). The amplitude is the source
ratio at q=2p. The spatial scale is the EXISTING actual own-P restoration,
not an asserted equivalence of original solutions. Frozen amplitude and
integral covariance supply the unit coefficients, admissibility and own-P
legality. The actual sharp root producer pays every input for the final
nonvacuous physical solution. Full-real global minimum remains separate.
See optimizer-ground-reuse-v2.md: no generic scaling/restoration or existing
given-ground quotient/minimum body is duplicated here.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- Exactly Amp^(q-2)=q eB/(2eA) at q=2p. -/
def criticalPhysicalAmplitude (N : ℕ) (p alpha : ℝ) : ℝ :=
  (p * AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) /
    AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha)) ^
      (2 * p - 2)⁻¹

/-- The actual original function at the existing unique own-P scale. -/
def criticalPhysicalProfile (N : ℕ) (p alpha : ℝ) (w : Profile N) : Profile N :=
  let params := AlphaZero.zeroParameters N p (2 * p) alpha
  let z := P2Mass.amplitude (criticalPhysicalAmplitude N p alpha) w
  dilate (originalRestoringScale params z) z

theorem criticalPhysicalAmplitude_data {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    0 < criticalPhysicalAmplitude N p alpha ∧
      (criticalPhysicalAmplitude N p alpha) ^ (2 * p - 2) =
        p * AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) /
          AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hbase : 0 < p * AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) /
      AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) :=
    div_pos (mul_pos (zero_lt_one.trans hp) (AlphaZero.localExponent_pos hparams))
      (AlphaZero.massExponent_pos hparams)
  constructor
  · exact Real.rpow_pos_of_pos hbase _
  · exact Real.rpow_inv_rpow hbase.le (show 2 * p - 2 ≠ 0 by linarith)

private theorem critical_high_powers {c p : ℝ} (hc : 0 < c) :
    c ^ (2 * p) = c ^ 2 * c ^ (2 * p - 2) ∧
      c ^ (2 * p - 1) = c * c ^ (2 * p - 2) := by
  constructor
  · calc
      _ = c ^ ((2 : ℝ) + (2 * p - 2)) := by congr 1 <;> ring
      _ = c ^ (2 : ℝ) * c ^ (2 * p - 2) := Real.rpow_add hc _ _
      _ = _ := by rw [Real.rpow_two]
  · calc
      _ = c ^ ((1 : ℝ) + (2 * p - 2)) := by congr 1 <;> ring
      _ = c ^ (1 : ℝ) * c ^ (2 * p - 2) := Real.rpow_add hc _ _
      _ = _ := by rw [Real.rpow_one]

/-- Only the missing source critical coefficient algebra is new. The
actual restoration theorem itself is reused below. At q=2p the source
physical ratio simplifies to 1/(D eB), without changing its scale. -/
theorem critical_amplitude_restoring_ratio {n alpha p a b c D : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (hp : 0 < p) (hea : 0 < a)
    (heb : 0 < b) (hc : 0 < c) (hD : 0 < D)
    (hdegree : n * (a + b) = n + alpha)
    (hamp : c ^ (2 * p - 2) = p * b / a) :
    Restoration.restoringRatio n alpha p
      (c ^ 2 / 2 + c ^ (2 * p) / (2 * p)) (c ^ (2 * p) * D) = 1 / (D * b) := by
  have hcq : c ^ (2 * p) = c ^ 2 * (p * b / a) :=
    (critical_high_powers hc).1.trans (congrArg (fun r : ℝ => c ^ 2 * r) hamp)
  have hcost : c ^ 2 / 2 + c ^ 2 * (p * b / a) / (2 * p) =
      c ^ 2 * (a + b) / (2 * a) := by
    field_simp [hp.ne', hea.ne'] <;> ring
  calc
    _ = n * (a + b) / ((n + alpha) * D * b) := by
      unfold Restoration.restoringRatio
      rw [hcq, hcost]
      field_simp [hp.ne', hea.ne', hc.ne', pow_ne_zero 2 hc.ne',
        hD.ne', heb.ne', (add_pos hn ha).ne'] <;> ring
    _ = 1 / (D * b) := by
      rw [hdegree]
      field_simp [hD.ne', heb.ne', (add_pos hn ha).ne'] <;> ring

/-- The ACTUAL source physical function solves the unit-coefficient
original equation and lies on its own P. This intermediate consumer uses
the true weighted root Euler law, not a ground/minimum premise. -/
theorem criticalPhysicalProfile_data {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {w : Profile N}
    (hw : AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) w)
    (hwnn : ∀ x, 0 ≤ w x) (hwnz : NonzeroAE w)
    (hA : massL2 w = 1) (hB : localLq (N := N) (2 * p) w = 1)
    (hEuler : ∀ᵐ x ∂lebesgue N,
      potential (AlphaZero.zeroParameters N p (2 * p) alpha) w x * (w x) ^ (p - 1) =
        interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w *
          (AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) / p * w x +
            AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
              (w x) ^ (2 * p - 1))) :
    IsSolution (AlphaZero.zeroParameters N p (2 * p) alpha)
      (criticalPhysicalProfile N p alpha w) ∧
    IsPohozaevCompetitor (AlphaZero.zeroParameters N p (2 * p) alpha)
      (criticalPhysicalProfile N p alpha w) ∧
    AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha)
      (criticalPhysicalProfile N p alpha w) =
        AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha) w ∧
    p * AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
        massL2 (criticalPhysicalProfile N p alpha w) =
      AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
        localLq (N := N) (2 * p) (criticalPhysicalProfile N p alpha w) := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  let a : ℝ := AlphaZero.massExponent params
  let b : ℝ := AlphaZero.localExponent params
  let c : ℝ := criticalPhysicalAmplitude N p alpha
  let D : ℝ := interaction params w
  let z : Profile N := P2Mass.amplitude c w
  let t : ℝ := originalRestoringScale params z
  let u : Profile N := dilate t z
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hapos : 0 < a := AlphaZero.massExponent_pos hparams
  have hbpos : 0 < b := AlphaZero.localExponent_pos hparams
  have hc : 0 < c := (criticalPhysicalAmplitude_data hN hp ha haN hac).1
  have hcamp : c ^ (2 * p - 2) = p * b / a :=
    (criticalPhysicalAmplitude_data hN hp ha haN hac).2
  have hD : 0 < D := hw.interaction_pos hparams hwnz
  have hz : AdmissibleFunction params z := P2Mass.amplitude_admissible hw c
  have hznz : NonzeroAE z := P2Mass.amplitude_nonzero hwnz hc.ne'
  have ht : 0 < t := hz.restoringScale_pos hparams hznz
  have huP : IsPohozaevCompetitor params u := hz.restoration_competitor hparams hznz
  have hCz : localEnergy params z = c ^ 2 / 2 + c ^ (2 * p) / (2 * p) := by
    change massL2 (P2Mass.amplitude c w) / 2 +
      localLq (2 * p) (P2Mass.amplitude c w) / (2 * p) = _
    rw [P2Mass.massL2_amplitude c w, P2Mass.localLq_amplitude (2 * p) w hc.le, hA, hB]
    simp only [mul_one]
  have hDz : interaction params z = c ^ (2 * p) * D :=
    AlphaZero.interaction_amplitude params w hc
  have htPower : t ^ alpha = 1 / (D * b) := by
    have hraw := Restoration.restoringScale_rpow hparams.N_pos_real ha hp0
      (hz.localEnergy_pos hparams hznz) (hz.interaction_pos hparams hznz)
    change t ^ alpha = Restoration.restoringRatio (N : ℝ) alpha p
      (localEnergy params z) (interaction params z) at hraw
    rw [hCz, hDz] at hraw
    exact hraw.trans (critical_amplitude_restoring_ratio hparams.N_pos_real ha hp0
      hapos hbpos hc hD (AlphaZero.exponents_dilation hparams) hcamp)
  have hcHigh : c ^ (2 * p - 1) = c * c ^ (2 * p - 2) := (critical_high_powers hc).2
  have hcProduct : c ^ p * c ^ (p - 1) = c ^ (2 * p - 1) := by
    rw [← Real.rpow_add hc]
    congr 1 <;> ring
  have hcoefA : t ^ alpha * c ^ (2 * p - 1) * D * a / p = c := by
    rw [hcHigh, htPower, hcamp]
    field_simp [hD.ne', hbpos.ne', hapos.ne', hp0.ne'] <;> ring
  have hcoefB : t ^ alpha * c ^ (2 * p - 1) * D * b = c ^ (2 * p - 1) := by
    rw [htPower]
    field_simp [hD.ne', hbpos.ne'] <;> ring
  have hEqVolume : ∀ᵐ y ∂(volume : Measure (Space N)),
      potential params w y * (w y) ^ (p - 1) = D * (a / p * w y + b * (w y) ^ (2 * p - 1)) := hEuler
  have hEqScaled := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) (inv_ne_zero ht.ne')).ae hEqVolume
  have huEq : SatisfiesEquation params u := by
    change ∀ᵐ x ∂(volume : Measure (Space N)),
      u x + (u x) ^ (2 * p - 1) = potential params u x * (u x) ^ (p - 1)
    filter_upwards [hEqScaled] with x hxEuler
    let y : Space N := t⁻¹ • x
    change potential params w y * (w y) ^ (p - 1) =
      D * (a / p * w y + b * (w y) ^ (2 * p - 1)) at hxEuler
    have huval : u x = c * w y := rfl
    have hpot : potential params u x = t ^ alpha * (c ^ p * potential params w y) := by
      calc
        _ = t ^ alpha * potential params z y := potential_dilate params z ht x
        _ = _ := congrArg (fun r : ℝ => t ^ alpha * r)
          (P2Mass.potential_amplitude params w hc.le y)
    symm
    calc
      _ = t ^ alpha * (c ^ p * potential params w y) *
          (c ^ (p - 1) * (w y) ^ (p - 1)) := by
        rw [hpot, huval, Real.mul_rpow hc.le (hwnn y)]
      _ = t ^ alpha * (c ^ p * c ^ (p - 1)) *
          (potential params w y * (w y) ^ (p - 1)) := by ring
      _ = t ^ alpha * c ^ (2 * p - 1) *
          (D * (a / p * w y + b * (w y) ^ (2 * p - 1))) := by rw [hcProduct, hxEuler]
      _ = (t ^ alpha * c ^ (2 * p - 1) * D * a / p) * w y +
          (t ^ alpha * c ^ (2 * p - 1) * D * b) * (w y) ^ (2 * p - 1) := by ring
      _ = c * w y + c ^ (2 * p - 1) * (w y) ^ (2 * p - 1) := by rw [hcoefA, hcoefB]
      _ = _ := by rw [huval, Real.mul_rpow hc.le (hwnn y)]
  have huNN : NonnegativeAE u := Eventually.of_forall fun x =>
    show 0 ≤ c * w (t⁻¹ • x) from mul_nonneg hc.le (hwnn _)
  have huSol : IsSolution params u := ⟨huP.1, huNN, huP.2.1, huEq⟩
  have huQ : AlphaZero.quotient params u = AlphaZero.quotient params w := by
    change AlphaZero.quotient params (P2Mass.amplitude c (dilate t w)) = _
    exact AlphaZero.quotient_amplitude_dilate hparams hw hwnz hc ht
  have huA : massL2 u = t ^ N * c ^ 2 := by
    change massL2 (dilate t (P2Mass.amplitude c w)) = _
    rw [massL2_dilate _ ht, P2Mass.massL2_amplitude c w, hA, mul_one]
  have huB : localLq (N := N) (2 * p) u = t ^ N * c ^ (2 * p) := by
    change localLq (2 * p) (dilate t (P2Mass.amplitude c w)) = _
    rw [localLq_dilate (2 * p) _ ht, P2Mass.localLq_amplitude (2 * p) w hc.le, hB, mul_one]
  have huMoments : p * b * massL2 u = a * localLq (N := N) (2 * p) u := by
    rw [huA, huB, (critical_high_powers hc).1, hcamp]
    field_simp [hapos.ne'] <;> ring
  exact ⟨huSol, huP, huQ, huMoments⟩

/-- NONVACUOUS original unit-coefficient solution on its own P, retaining
the sharp quotient and the source optimal moment ratio. The full-real
minimum and resulting ground existence are not asserted here. -/
theorem exists_sharp_physical_solution {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    ∃ u : Profile N, IsSolution (AlphaZero.zeroParameters N p (2 * p) alpha) u ∧
      IsPohozaevCompetitor (AlphaZero.zeroParameters N p (2 * p) alpha) u ∧
      AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha) u =
        unitDensitySupremum N p alpha ∧
      p * AlphaZero.localExponent (AlphaZero.zeroParameters N p (2 * p) alpha) * massL2 u =
        AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) * localLq (N := N) (2 * p) u := by
  obtain ⟨w, hw, hwnn, hwnz, hA, hB, hD, hrows, hEuler, hsharp⟩ :=
    exists_sharp_root_euler hN hp ha haN hac
  have hQ : AlphaZero.quotient (AlphaZero.zeroParameters N p (2 * p) alpha) w =
      unitDensitySupremum N p alpha := by
    unfold AlphaZero.quotient AlphaZero.momentProduct
    change interaction (AlphaZero.zeroParameters N p (2 * p) alpha) w /
      (massL2 w ^ AlphaZero.massExponent (AlphaZero.zeroParameters N p (2 * p) alpha) *
        localLq (N := N) (2 * p) w ^ AlphaZero.localExponent
          (AlphaZero.zeroParameters N p (2 * p) alpha)) = _
    rw [hA, hB, hD]
    simp only [Real.one_rpow, one_mul, div_one]
  have hdata := criticalPhysicalProfile_data hN hp ha haN hac hw hwnn hwnz hA hB hEuler
  exact ⟨criticalPhysicalProfile N p alpha w, hdata.1, hdata.2.1,
    hdata.2.2.1.trans hQ, hdata.2.2.2⟩

end TfcTf000.CriticalProfile
end
end

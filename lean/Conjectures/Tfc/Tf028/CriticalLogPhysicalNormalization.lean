import Conjectures.Tfc.Tf000.InteractionPositivity
import Conjectures.Tfc.Tf028.CriticalLogDensityEuler
import Conjectures.Tfc.Tf028.CriticalLogSharpQuotient
import Conjectures.Tfc.Tf028.CriticalProfileRootEuler

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Genuine original p2 arbitrary-q root Euler producer

F045 / TF028, original Section 1 equation (1.3). The true changed-beta
density Euler law is converted to the actual original L2/Lq square root.
The frozen generic p2 potential re-powering identity and global original
bare-row integrability are reused. The changed high power is 2beta-1;
on the zero set both root powers vanish. No zero-set density equation
or complementarity is inferred. The final actual sharp root is produced
internally without an optimizer, equation, compactness or ground premise.
All beta>1 including beta<2 and every N>=1 are retained.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- q is absent from the actual potential definition; the physical q is arbitrary. -/
theorem densityRoot_potential_eq {N : ℕ} {rho : Profile N}
    (hnn : NonnegativeAE rho) (q alpha : ℝ) (x : Space N) :
    potential (AlphaZero.zeroParameters N 2 q alpha) (densityRoot rho) x =
      SmallSetInteraction.densityPotential N alpha rho x := by
  exact CriticalProfile.densityRoot_potential_eq (by norm_num : (0 : ℝ) < 2) hnn alpha x

/-- Original universal row finiteness applies also where the square root vanishes. -/
theorem DensityClass.root_potential_integrable_ae {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) :
    ∀ᵐ x ∂lebesgue N,
      Integrable (fun y : Space N => rieszKernel N ((N : ℝ) - epsilon) (x - y) *
        absPow (N := N) 2 (densityRoot rho) y) (lebesgue N) := by
  have hparams := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hroot := partial_p2_root_admissible hrho.memLp_one hrho.memLp_beta ((N : ℝ) - epsilon)
  exact hroot.potential_integrable_ae hparams

/-- Only positive densities are used in this changed-q scalar power identity. -/
theorem positive_density_squareRoot_power {beta r : ℝ} (hr : 0 < r) :
    r ^ (beta - 1) * r ^ (1 / 2 : ℝ) = (r ^ (1 / 2 : ℝ)) ^ (2 * beta - 1) := by
  rw [← Real.rpow_add hr, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- The actual whole-space ROOT equation follows from positive-set variation;
on rho=0 both original root terms vanish because beta>1. -/
theorem DensityClass.root_euler {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {rho : Profile N}
    (hrho : DensityClass N beta rho) (hmeas : Measurable rho)
    (hmax : rawDensityEnergy epsilon rho = unitDensitySupremum N beta epsilon) :
    ∀ᵐ x ∂lebesgue N,
      potential (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
        (densityRoot rho) x * densityRoot rho x =
        interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
          (densityRoot rho) *
          (AlphaZero.massExponent
            (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) / 2 * densityRoot rho x +
            beta * AlphaZero.localExponent
              (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) / 2 *
              (densityRoot rho x) ^ (2 * beta - 1)) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  have hparams : params.IsAdmissible :=
    p2_parameters_admissible hN hb he (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hD : interaction params (densityRoot rho) =
      CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho :=
    (partial_p2_root_interaction_eq_gamma_raw hparams hrho.nonnegative
      hrho.memLp_one hrho.memLp_beta).trans (rieszDensityEnergy_eq_gamma_raw epsilon rho).symm
  have hpos := hrho.densityEuler_on_positive_set hN hb he hedual hmeas hmax
  rw [original_massExponent_eq hN hb, original_localExponent_eq hN hb]
  filter_upwards [hrho.nonnegative, hpos] with x hxnn hxEuler
  change 0 ≤ rho x at hxnn
  have hw : densityRoot rho x = rho x ^ (1 / 2 : ℝ) := by
    simp only [densityRoot, TfcTf000.absPow, abs_of_nonneg hxnn]
  by_cases hx : rho x = 0
  · have hwzero : densityRoot rho x = 0 := by
      rw [hw, hx, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [hwzero, Real.zero_rpow (show 2 * beta - 1 ≠ 0 by linarith)]
    ring
  · have hxpos : 0 < rho x := lt_of_le_of_ne hxnn (Ne.symm hx)
    have hsecond : rho x ^ (beta - 1) * densityRoot rho x =
        (densityRoot rho x) ^ (2 * beta - 1) := by
      simpa only [hw] using positive_density_squareRoot_power (beta := beta) hxpos
    calc
      _ = CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
          (densityMassExponent N beta epsilon / 2 +
            beta * densityLocalExponent N beta epsilon / 2 * rho x ^ (beta - 1)) *
            densityRoot rho x := by
        rw [densityRoot_potential_eq hrho.nonnegative (2 * beta) ((N : ℝ) - epsilon) x,
          hxEuler hxpos]
      _ = CriticalProfile.rieszDensityEnergy N ((N : ℝ) - epsilon) rho *
          (densityMassExponent N beta epsilon / 2 * densityRoot rho x +
            beta * densityLocalExponent N beta epsilon / 2 *
              (rho x ^ (beta - 1) * densityRoot rho x)) := by ring
      _ = _ := by rw [hsecond, ← hD]

/-- NONVACUOUS sharp root, actual bare rows and original coefficient equation.
The density optimizer, its Euler law and every real bound are supplied internally. -/
theorem exists_sharp_root_euler {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ w : Profile N,
      AdmissibleFunction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w ∧
      (∀ x, 0 ≤ w x) ∧ NonzeroAE w ∧ massL2 w = 1 ∧ localLq (N := N) (2 * beta) w = 1 ∧
      interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w =
        rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon ∧
      (∀ᵐ x ∂lebesgue N, Integrable (fun y : Space N =>
        rieszKernel N ((N : ℝ) - epsilon) (x - y) * absPow (N := N) 2 w y) (lebesgue N)) ∧
      (∀ᵐ x ∂lebesgue N,
        potential (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w x * w x =
          interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w *
            (AlphaZero.massExponent
              (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) / 2 * w x +
              beta * AlphaZero.localExponent
                (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) / 2 *
                (w x) ^ (2 * beta - 1))) ∧
      (∀ v : Profile N, AdmissibleFunction
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) v →
        interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) v ≤
          interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w *
            AlphaZero.momentProduct
              (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) v) := by
  obtain ⟨rho, hmeas, _hnn, _hcenter, hrho, hmax, _heuler⟩ :=
    exists_centered_measurable_density_euler hN hb he hedual
  have hparams := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hB : localLq (N := N) (2 * beta) (densityRoot rho) = 1 :=
    (partial_p2_root_localLq beta rho).trans hrho.beta_moment
  have hD : interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (densityRoot rho) = rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon :=
    (partial_p2_root_interaction_eq_gamma_raw hparams hrho.nonnegative
      hrho.memLp_one hrho.memLp_beta).trans
        (congrArg (fun e : ℝ => rieszConstant N ((N : ℝ) - epsilon) * e) hmax)
  exact ⟨densityRoot rho,
    partial_p2_root_admissible hrho.memLp_one hrho.memLp_beta ((N : ℝ) - epsilon),
    densityRoot_nonnegative rho, hrho.root_nonzero, hrho.root_massL2, hB, hD,
    hrho.root_potential_integrable_ae hN hb he hedual,
    hrho.root_euler hN hb he hedual hmeas hmax,
    (hrho.root_sharp_quotient_data hN hb he hedual hmax).2⟩

end TfcTf000.CriticalLog
end
end


section

/-!
# Original p2 arbitrary-q physical normalization

F045 / TF028, source Section 1. Physical p remains 2 and q=2beta is
arbitrary with beta>1. The actual amplitude has c^(2beta-2)=beta*b/a;
the original interaction scales by c^4, not c^(2beta). The existing
spatial restoration therefore has t^alpha=2/(c^2*D*a). Frozen original
integral covariance and restoration supply admissibility and own-P.
The paid actual root producer supplies the weighted equation and sharp
quotient internally. Full-real global minimum and the density zero-set
law remain separate consumers. See the complete prebody reuse map.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- The original source amplitude at physical p=2, q=2beta. -/
def physicalAmplitude (N : ℕ) (beta epsilon : ℝ) : ℝ :=
  (beta * AlphaZero.localExponent
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) /
    AlphaZero.massExponent
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))) ^
        (2 * beta - 2)⁻¹

/-- An actual original profile at the already proved own-P restoring scale. -/
def physicalProfile (N : ℕ) (beta epsilon : ℝ) (w : Profile N) : Profile N :=
  let params := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let z := P2Mass.amplitude (physicalAmplitude N beta epsilon) w
  dilate (originalRestoringScale params z) z

theorem physicalAmplitude_data {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    0 < physicalAmplitude N beta epsilon ∧
      (physicalAmplitude N beta epsilon) ^ (2 * beta - 2) =
        beta * AlphaZero.localExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) /
          AlphaZero.massExponent
            (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) := by
  have hparams := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have hbase : 0 < beta * AlphaZero.localExponent
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) /
      AlphaZero.massExponent
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) :=
    div_pos (mul_pos (zero_lt_one.trans hb) (AlphaZero.localExponent_pos hparams))
      (AlphaZero.massExponent_pos hparams)
  constructor
  · exact Real.rpow_pos_of_pos hbase _
  · exact Real.rpow_inv_rpow hbase.le (show 2 * beta - 2 ≠ 0 by linarith)

private theorem physical_high_powers {c beta : ℝ} (hc : 0 < c) :
    c ^ (2 * beta) = c ^ 2 * c ^ (2 * beta - 2) ∧
      c ^ (2 * beta - 1) = c * c ^ (2 * beta - 2) := by
  constructor
  · calc
      _ = c ^ ((2 : ℝ) + (2 * beta - 2)) := by congr 1 <;> ring
      _ = c ^ (2 : ℝ) * c ^ (2 * beta - 2) := Real.rpow_add hc _ _
      _ = _ := by rw [Real.rpow_two]
  · calc
      _ = c ^ ((1 : ℝ) + (2 * beta - 2)) := by congr 1 <;> ring
      _ = c ^ (1 : ℝ) * c ^ (2 * beta - 2) := Real.rpow_add hc _ _
      _ = _ := by rw [Real.rpow_one]

/-- The source-specific scalar ratio at physical p=2. Its original
interaction uses c^4 even when beta is below two. -/
theorem p2_amplitude_restoring_ratio {n alpha beta a b c D : ℝ}
    (hn : 0 < n) (ha : 0 < alpha) (hb : 0 < beta) (hea : 0 < a)
    (heb : 0 < b) (hc : 0 < c) (hD : 0 < D)
    (hdegree : n * (a + b) = n + alpha)
    (hamp : c ^ (2 * beta - 2) = beta * b / a) :
    Restoration.restoringRatio n alpha 2
      (c ^ 2 / 2 + c ^ (2 * beta) / (2 * beta)) (c ^ 4 * D) =
      2 / (c ^ 2 * D * a) := by
  have hcq : c ^ (2 * beta) = c ^ 2 * (beta * b / a) :=
    (physical_high_powers hc).1.trans (congrArg (fun r : ℝ => c ^ 2 * r) hamp)
  have hcost : c ^ 2 / 2 + c ^ 2 * (beta * b / a) / (2 * beta) =
      c ^ 2 * (a + b) / (2 * a) := by
    field_simp [hb.ne', hea.ne'] <;> ring
  calc
    _ = 2 * (n * (a + b)) / ((n + alpha) * c ^ 2 * D * a) := by
      unfold Restoration.restoringRatio
      rw [hcq, hcost]
      field_simp [hea.ne', hc.ne', pow_ne_zero 2 hc.ne', pow_ne_zero 4 hc.ne',
        hD.ne', (add_pos hn ha).ne'] <;> ring
    _ = _ := by
      rw [hdegree]
      field_simp [hea.ne', pow_ne_zero 2 hc.ne', hD.ne', (add_pos hn ha).ne'] <;> ring

/-- The actual restored original function has unit equation coefficients,
own-P legality, the same sharp quotient, and the source optimal moments. -/
theorem physicalProfile_data {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) {w : Profile N}
    (hw : AdmissibleFunction
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w)
    (hwnn : ∀ x, 0 ≤ w x) (hwnz : NonzeroAE w)
    (hA : massL2 w = 1) (hB : localLq (N := N) (2 * beta) w = 1)
    (hEuler : ∀ᵐ x ∂lebesgue N,
      potential (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w x * w x =
        interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w *
          (AlphaZero.massExponent
            (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) / 2 * w x +
            beta * AlphaZero.localExponent
              (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) / 2 *
              (w x) ^ (2 * beta - 1))) :
    IsSolution (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (physicalProfile N beta epsilon w) ∧
    IsPohozaevCompetitor (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (physicalProfile N beta epsilon w) ∧
    AlphaZero.quotient (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))
      (physicalProfile N beta epsilon w) =
        AlphaZero.quotient (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w ∧
    beta * AlphaZero.localExponent
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) *
        massL2 (physicalProfile N beta epsilon w) =
      AlphaZero.massExponent
        (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) *
        localLq (N := N) (2 * beta) (physicalProfile N beta epsilon w) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)
  let alpha : ℝ := (N : ℝ) - epsilon
  let a : ℝ := AlphaZero.massExponent params
  let b : ℝ := AlphaZero.localExponent params
  let c : ℝ := physicalAmplitude N beta epsilon
  let D : ℝ := interaction params w
  let z : Profile N := P2Mass.amplitude c w
  let t : ℝ := originalRestoringScale params z
  let u : Profile N := dilate t z
  have hparams : params.IsAdmissible := p2_parameters_admissible hN hb he
    (epsilon_lt_dimension_of_dual hb he hedual) hedual
  have ha : 0 < alpha := hparams.alpha_pos
  have hb0 : 0 < beta := zero_lt_one.trans hb
  have hapos : 0 < a := AlphaZero.massExponent_pos hparams
  have hbpos : 0 < b := AlphaZero.localExponent_pos hparams
  have hc : 0 < c := (physicalAmplitude_data hN hb he hedual).1
  have hcamp : c ^ (2 * beta - 2) = beta * b / a :=
    (physicalAmplitude_data hN hb he hedual).2
  have hD : 0 < D := hw.interaction_pos hparams hwnz
  have hz : AdmissibleFunction params z := P2Mass.amplitude_admissible hw c
  have hznz : NonzeroAE z := P2Mass.amplitude_nonzero hwnz hc.ne'
  have ht : 0 < t := hz.restoringScale_pos hparams hznz
  have huP : IsPohozaevCompetitor params u := hz.restoration_competitor hparams hznz
  have hCz : localEnergy params z = c ^ 2 / 2 + c ^ (2 * beta) / (2 * beta) := by
    change massL2 (P2Mass.amplitude c w) / 2 +
      localLq (2 * beta) (P2Mass.amplitude c w) / (2 * beta) = _
    rw [P2Mass.massL2_amplitude c w, P2Mass.localLq_amplitude (2 * beta) w hc.le, hA, hB]
    simp only [mul_one]
  have hDz : interaction params z = c ^ 4 * D :=
    P2Mass.interaction_amplitude_quadratic (params := params) (by rfl) w hc.le
  have htPower : t ^ alpha = 2 / (c ^ 2 * D * a) := by
    have hraw := Restoration.restoringScale_rpow hparams.N_pos_real ha (by norm_num : (0 : ℝ) < 2)
      (hz.localEnergy_pos hparams hznz) (hz.interaction_pos hparams hznz)
    change t ^ alpha = Restoration.restoringRatio (N : ℝ) alpha 2
      (localEnergy params z) (interaction params z) at hraw
    rw [hCz, hDz] at hraw
    exact hraw.trans (p2_amplitude_restoring_ratio hparams.N_pos_real ha hb0
      hapos hbpos hc hD (AlphaZero.exponents_dilation hparams) hcamp)
  have hcHigh : c ^ (2 * beta - 1) = c * c ^ (2 * beta - 2) := (physical_high_powers hc).2
  have hcoefA : t ^ alpha * c ^ 3 * D * a / 2 = c := by
    rw [htPower]
    field_simp [hD.ne', hapos.ne', pow_ne_zero 2 hc.ne'] <;> ring
  have hcoefB : t ^ alpha * c ^ 3 * D * (beta * b / 2) = c ^ (2 * beta - 1) := by
    rw [hcHigh, htPower, hcamp]
    field_simp [hD.ne', hapos.ne', pow_ne_zero 2 hc.ne'] <;> ring
  have hEqVolume : ∀ᵐ y ∂(volume : Measure (Space N)),
      potential params w y * w y = D * (a / 2 * w y + beta * b / 2 * (w y) ^ (2 * beta - 1)) := hEuler
  have hEqScaled := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) (inv_ne_zero ht.ne')).ae hEqVolume
  have huEq : SatisfiesEquation params u := by
    change ∀ᵐ x ∂(volume : Measure (Space N)),
      u x + (u x) ^ (2 * beta - 1) = potential params u x * (u x) ^ ((2 : ℝ) - 1)
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    filter_upwards [hEqScaled] with x hxEuler
    let y : Space N := t⁻¹ • x
    change potential params w y * w y = D * (a / 2 * w y + beta * b / 2 * (w y) ^ (2 * beta - 1)) at hxEuler
    have huval : u x = c * w y := rfl
    have hpot : potential params u x = t ^ alpha * (c ^ 2 * potential params w y) := by
      have hampPot := P2Mass.potential_amplitude params w hc.le y
      change potential params z y = c ^ (2 : ℝ) * potential params w y at hampPot
      rw [Real.rpow_two] at hampPot
      calc
        _ = t ^ alpha * potential params z y := potential_dilate params z ht x
        _ = _ := congrArg (fun r : ℝ => t ^ alpha * r) hampPot
    symm
    calc
      _ = t ^ alpha * (c ^ 2 * potential params w y) * (c * w y) := by rw [hpot, huval]
      _ = t ^ alpha * c ^ 3 * (potential params w y * w y) := by ring
      _ = t ^ alpha * c ^ 3 * (D * (a / 2 * w y + beta * b / 2 * (w y) ^ (2 * beta - 1))) := by rw [hxEuler]
      _ = (t ^ alpha * c ^ 3 * D * a / 2) * w y +
          (t ^ alpha * c ^ 3 * D * (beta * b / 2)) * (w y) ^ (2 * beta - 1) := by ring
      _ = c * w y + c ^ (2 * beta - 1) * (w y) ^ (2 * beta - 1) := by rw [hcoefA, hcoefB]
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
  have huB : localLq (N := N) (2 * beta) u = t ^ N * c ^ (2 * beta) := by
    change localLq (2 * beta) (dilate t (P2Mass.amplitude c w)) = _
    rw [localLq_dilate (2 * beta) _ ht, P2Mass.localLq_amplitude (2 * beta) w hc.le, hB, mul_one]
  have huMoments : beta * b * massL2 u = a * localLq (N := N) (2 * beta) u := by
    rw [huA, huB, (physical_high_powers hc).1, hcamp]
    field_simp [hapos.ne'] <;> ring
  exact ⟨huSol, huP, huQ, huMoments⟩

/-- NONVACUOUS original unit-coefficient solution on its own P at every
source finite-alpha parameter in the open admissible range. The Gamma
factor is retained in the actual original sharp quotient. -/
theorem exists_sharp_physical_solution {N : ℕ} (hN : 1 ≤ N)
    {beta epsilon : ℝ} (hb : 1 < beta) (he : 0 < epsilon)
    (hedual : epsilon * dualExponent beta < (N : ℝ)) :
    ∃ u : Profile N,
      IsSolution (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u ∧
      IsPohozaevCompetitor (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u ∧
      AlphaZero.quotient (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) u =
        rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon ∧
      beta * AlphaZero.localExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) * massL2 u =
        AlphaZero.massExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) *
          localLq (N := N) (2 * beta) u := by
  obtain ⟨w, hw, hwnn, hwnz, hA, hB, hD, _hrows, hEuler, _hsharp⟩ :=
    exists_sharp_root_euler hN hb he hedual
  have hQ : AlphaZero.quotient
      (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w =
      rieszConstant N ((N : ℝ) - epsilon) * unitDensitySupremum N beta epsilon := by
    unfold AlphaZero.quotient AlphaZero.momentProduct
    change interaction (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) w /
      (massL2 w ^ AlphaZero.massExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) *
        localLq (N := N) (2 * beta) w ^ AlphaZero.localExponent
          (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon))) = _
    rw [hA, hB, hD]
    simp only [Real.one_rpow, one_mul, div_one]
  have hdata := physicalProfile_data hN hb he hedual hw hwnn hwnz hA hB hEuler
  exact ⟨physicalProfile N beta epsilon w, hdata.1, hdata.2.1,
    hdata.2.2.1.trans hQ, hdata.2.2.2⟩

end TfcTf000.CriticalLog
end
end

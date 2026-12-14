import Conjectures.Tfc.Tf028.AlphaZeroPhaseCapture
import Conjectures.Tfc.Tf028.CriticalLogSupremum
import Conjectures.Tfc.Tf028.CriticalProfileRadialEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Every actual original ground pays the true critical logarithmic density gauge

F045 / TF028, original Sections 1--2. The already proved GENERIC canonical
rearranged radial normalization is reused at its exact arbitrary-q scope.
The changed density L1/Lbeta class is paid from the actual original L2/Lq
root and its two unit moments. No density L2, q>=4, support, height,
regularity or radial original-ground premise is added.

Every supplied original ground attains the literal full-class raw supremum
by the unchanged all-real own-P variational comparison and actual positive
Gamma/raw integral identity. This proves no original existence; genuine
unconditional existence and every-ground endpoint compactness remain
separate source obligations.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Changed-beta class legality follows from actual root moments; no q=2p restriction. -/
theorem normalized_p2_density_class {params : Parameters}
    (hparams : params.IsAdmissible) (hp : params.p = 2)
    {v : Profile params.N} (hv : AdmissibleFunction params v) (hvz : NonzeroAE v) :
    DensityClass params.N (params.q / 2)
      (absPow (N := params.N) 2 (AlphaZero.normalizedProfile params v)) := by
  have hw := AlphaZero.normalizedProfile_admissible hparams hv hvz
  have hb : 0 < params.q / 2 := div_pos hparams.q_pos two_pos
  have hprod : params.p * (params.q / 2) = params.q := by rw [hp]; ring
  have hD1 := hw.density_memLp hparams (by norm_num : (0 : ℝ) < 1)
    (show 2 ≤ params.p * 1 by rw [hp, mul_one])
    (show params.p * 1 ≤ params.q by rw [hp, mul_one]; exact hparams.q_gt_two.le)
  have hDb := hw.density_memLp hparams hb
    (show 2 ≤ params.p * (params.q / 2) by rw [hprod]; exact hparams.q_gt_two.le)
    (show params.p * (params.q / 2) ≤ params.q by rw [hprod])
  refine ⟨Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _),
    ?_, ?_, ?_, ?_⟩
  · simpa only [hp, ENNReal.ofReal_one] using hD1
  · simpa only [hp] using hDb
  · simpa only [massL2, absPow, Real.rpow_two] using
      AlphaZero.normalizedProfile_massL2 hparams hv hvz
  · calc
      _ = localLq params.q (AlphaZero.normalizedProfile params v) := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change (abs (abs (AlphaZero.normalizedProfile params v x) ^ (2 : ℝ))) ^ (params.q / 2) =
          |AlphaZero.normalizedProfile params v x| ^ params.q
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg (AlphaZero.normalizedProfile params v x))]
        congr 1
        ring
      _ = 1 := AlphaZero.normalizedProfile_localLq hparams hv hvz

/-- Every original ground choice, centered by the actual canonical rearrangement. -/
theorem every_original_normalized_density_class {N : ℕ} {q alpha : ℝ}
    {u : Profile N} (hu : IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u) :
    DensityClass N (q / 2) (normalizedDensity N q alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hclass := normalized_p2_density_class hv.isAdmissible (by rfl)
    hv.isPohozaevCompetitor.1 hv.isPohozaevCompetitor.2.1
  exact Eq.mp (by rfl) hclass

/-- Frozen generic radial normalization supplies this conclusion without a new radial proof. -/
theorem every_original_normalized_density_radial {N : ℕ} {q alpha : ℝ}
    {u : Profile N} (hu : IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u) :
    CenteredRadial (normalizedDensity N q alpha u) := by
  have hrepr := OriginalRearrangement.original_ground_rearrangement hu
  have hrad := CriticalProfile.normalized_rearranged_density_centered hrepr.1.isAdmissible
    hrepr.1.isPohozaevCompetitor.1 hrepr.1.isPohozaevCompetitor.2.1 hrepr.2.1
  exact Eq.mp (by rfl) hrad

/-- Generic actual positive-scale AE transport pays the sign of every normalized root. -/
theorem every_original_normalized_root_nonnegative {N : ℕ} {q alpha : ℝ}
    {u : Profile N} (hu : IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u) :
    NonnegativeAE (normalizedRoot N q alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  exact Eq.mp (by rfl) (AlphaZero.ground_normalizedProfile_nonnegativeAE hv)

/-- The source root gauge is the actual square root of its true density AE class. -/
theorem every_original_densityRoot_eq_normalizedRoot {N : ℕ} {q alpha : ℝ}
    {u : Profile N} (hu : IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u) :
    densityRoot (normalizedDensity N q alpha u) =ᵐ[lebesgue N] normalizedRoot N q alpha u := by
  filter_upwards [every_original_normalized_root_nonnegative hu] with x hx
  have hxnn : 0 ≤ normalizedRoot N q alpha u x := hx
  change (abs (abs (normalizedRoot N q alpha u x) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) =
    normalizedRoot N q alpha u x
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (normalizedRoot N q alpha u x))]
  have he : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [he, Real.rpow_one, abs_of_nonneg hxnn]

/-- Exact original Gamma-normalized interaction of the actual every-ground gauge. -/
theorem every_original_normalized_gamma_raw_energy {N : ℕ} {q epsilon : ℝ}
    {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon)) u) :
    interaction (AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon))
      (normalizedRoot N q ((N : ℝ) - epsilon) u) =
      rieszConstant N ((N : ℝ) - epsilon) *
        rawDensityEnergy epsilon (normalizedDensity N q ((N : ℝ) - epsilon) u) := by
  have hclass := every_original_normalized_density_class hu
  have hroot := every_original_densityRoot_eq_normalizedRoot hu
  calc
    _ = interaction (AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon))
        (densityRoot (normalizedDensity N q ((N : ℝ) - epsilon) u)) :=
      interaction_congr_ae hroot.symm
    _ = _ := hclass.root_interaction_eq_gamma_raw hu.isAdmissible

/-- Every supplied original ground attains the literal FULL-class raw supremum. -/
theorem every_original_raw_density_supremum {N : ℕ} {q epsilon : ℝ}
    {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon)) u)
    (hedual : epsilon * dualExponent (q / 2) < (N : ℝ)) :
    rawDensityEnergy epsilon (normalizedDensity N q ((N : ℝ) - epsilon) u) =
      unitDensitySupremum N (q / 2) epsilon := by
  let params := AlphaZero.zeroParameters N 2 q ((N : ℝ) - epsilon)
  let v : Profile N := OriginalRearrangement.schwarzRearrangement (N := N) u
  have hv : IsGroundState params v := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hN : 1 ≤ N := hu.isAdmissible.1
  have hq : 2 < q := hu.isAdmissible.q_gt_two
  have hb : 1 < q / 2 := (lt_div_iff₀ two_pos).2 (by simpa only [one_mul] using hq)
  have he : 0 < epsilon := by
    have h : (N : ℝ) - epsilon < (N : ℝ) := hu.isAdmissible.alpha_lt_N
    linarith only [h]
  have hGamma : 0 < rieszConstant N ((N : ℝ) - epsilon) :=
    rieszConstant_pos hu.isAdmissible.alpha_pos hu.isAdmissible.alpha_lt_N
  have hclass := every_original_normalized_density_class hu
  apply le_antisymm (hclass.rawDensityEnergy_le_unitDensitySupremum hN hb he hedual)
  apply csSup_le (unitDensityValueSet_nonempty hN (zero_lt_one.trans hb))
  rintro d ⟨rho, hrho, rfl⟩
  have hcomp := ground_pairEnergy_ge_every_density hv hrho
  have hleft : AlphaZero.pairEnergy (rieszKernel N ((N : ℝ) - epsilon)) rho rho =
      rieszConstant N ((N : ℝ) - epsilon) * rawDensityEnergy epsilon rho := by
    calc
      _ = interaction params (densityRoot rho) :=
        (hrho.root_interaction_eq_pair hv.isAdmissible).symm
      _ = _ := hrho.root_interaction_eq_gamma_raw hv.isAdmissible
  have hright : interaction params (AlphaZero.normalizedProfile params v) =
      rieszConstant N ((N : ℝ) - epsilon) *
        rawDensityEnergy epsilon (normalizedDensity N q ((N : ℝ) - epsilon) u) :=
    every_original_normalized_gamma_raw_energy hu
  rw [hleft, hright] at hcomp
  exact le_of_mul_le_mul_left hcomp hGamma

end TfcTf000.CriticalLog

import Conjectures.Tfc.Tf000.OriginalRearrangement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.LeftRight
import Conjectures.Tfc.Tf008.Pack03
import Conjectures.Tfc.Tf008.Pack05
import Conjectures.Tfc.Tf008.Pack07
import Conjectures.Tfc.Tf008.Pack09
import Conjectures.Tfc.Tf008.Pack10
import Conjectures.Tfc.Tf008.Pack25

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Every original ground supplies the literal centered two-moment density

F042 / TF029, Sections 1 and 3. The source gauge is unchanged. The existing
all-original-state rearrangement theorem is consumed at its actual scope,
then scalar positivity and the literal dilation formula produce a centered
radial nonincreasing density. No near-origin bound, support radius, branch
choice, continuity or equation condition is added to that radial witness.
This module does not assert original existence or subsequential compactness.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact critical density class follows from actual normalized root
moments for every nonzero real original-domain root. -/
theorem normalized_critical_density_class {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u)
    (hq : params.q = 2 * params.p) :
    DensityClass params.N (2 / params.p) (absPow params.p (AlphaZero.normalizedProfile params u)) := by
  have hw := AlphaZero.normalizedProfile_admissible hparams hu hnz
  have he : params.p * (2 / params.p) = 2 := by field_simp [hparams.p_pos.ne']
  have hr : 0 < 2 / params.p := div_pos two_pos hparams.p_pos
  refine ⟨Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _),
    hw.density_memLp hparams hr (by rw [he]) (by rw [he]; exact hparams.q_gt_two.le),
    AlphaZero.density_memLp_two hparams hw hq.ge, ?_, ?_⟩
  · rw [AlphaZero.density_m_moment hparams.p_pos, AlphaZero.normalizedProfile_massL2 hparams hu hnz]
  · rw [AlphaZero.density_massL2, ← hq, AlphaZero.normalizedProfile_localLq hparams hu hnz]

/-- Original canonical rearrangement plus the actual positive gauge yields
an AE centered radial witness; the null origin gets the harmless value zero. -/
theorem normalized_rearranged_density_centered {params : Parameters}
    (hparams : params.IsAdmissible) {u v : Profile params.N}
    (hv : AdmissibleFunction params v) (hvz : NonzeroAE v)
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement u v) :
    CenteredRadial (absPow params.p (AlphaZero.normalizedProfile params v)) := by
  classical
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hparams.1⟩⟩
  obtain ⟨f, hf, hfnn, hvf⟩ := hrepr.target_radial
  let c := AlphaZero.normalizingAmplitude params v
  let ell := AlphaZero.normalizingRadius params v
  have hc : 0 < c := AlphaZero.normalizingAmplitude_pos hparams hv hvz
  have hell : 0 < ell := AlphaZero.normalizingRadius_pos hparams hv hvz
  let U : ℝ → ℝ := fun r => c ^ params.p * f (ell * r) ^ params.p
  have hUnn (r : ℝ) (hr : 0 < r) : 0 ≤ U r :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hfnn _ (mul_pos hell hr)) _)
  have hU : AntitoneOn U (Ioi 0) := by
    intro a ha b hb hab
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le params.p)
    exact Real.rpow_le_rpow (hfnn _ (mul_pos hell hb))
      (hf (mul_pos hell ha) (mul_pos hell hb) (mul_le_mul_of_nonneg_left hab hell.le)) hparams.p_pos.le
  have hpoint (x : Space params.N) (hx : x ≠ 0) :
      absPow params.p (AlphaZero.normalizedProfile params v) x = U ‖x‖ := by
    rw [absPow, AlphaZero.normalizedProfile_apply]
    change |c * v (ell • x)| ^ params.p = U ‖x‖
    rw [hvf (ell • x) (smul_ne_zero hell.ne' hx), norm_smul, Real.norm_eq_abs, abs_of_pos hell]
    have hfx : 0 ≤ f (ell * ‖x‖) := hfnn _ (mul_pos hell (norm_pos_iff.mpr hx))
    rw [abs_of_nonneg (mul_nonneg hc.le hfx), Real.mul_rpow hc.le hfx]
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ (0 : Space params.N) := by
    simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨U, hU, hUnn, ?_⟩
  filter_upwards [hne] with x hx
  simpa only [OriginalRearrangement.radialRepresentative, if_neg hx] using hpoint x hx

/-- BOTH original unit-density integrals are paid for EVERY ground choice. -/
theorem every_original_centered_density_class {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    DensityClass N (2 / p) (centeredNormalizedDensity N p alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hclass := normalized_critical_density_class hv.isAdmissible
    hv.isPohozaevCompetitor.1 hv.isPohozaevCompetitor.2.1 rfl
  exact Eq.mp (by rfl) hclass

/-- Every actual original ground is centered by the paid canonical AE class,
not by a barycenter or a chosen radial ground branch. -/
theorem every_original_centered_density_radial {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    CenteredRadial (centeredNormalizedDensity N p alpha u) := by
  have hrepr := OriginalRearrangement.original_ground_rearrangement hu
  have hrad := normalized_rearranged_density_centered hrepr.1.isAdmissible
    hrepr.1.isPohozaevCompetitor.1 hrepr.1.isPohozaevCompetitor.2.1 hrepr.2.1
  exact Eq.mp (by rfl) hrad

end TfcTf000.CriticalProfile
end S01

section S02
/-!
# Full-class density roots and the original variational comparison

F042 / TF029, Sections 1 and 7. Every member of the ENTIRE nonradial
critical density class, including every m=2/p<1, gives a genuine nonnegative
L2/intersection-L2p root with BOTH unit moments. No normed space at m<1 is
used. The original all-real own-P comparison then applies to every such
competitor. Original ground existence and compactness are NOT assumed or
concluded here. Actual AE pair integrability is transported before the
integral identification; no target integral equality is supplied.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- Finite-power membership under an actual absolute real power. -/
theorem memLp_absPow {N : ℕ} {rho : Profile N} {r s : ℝ}
    (hs : 0 < s) (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    MemLp (absPow s rho) (ENNReal.ofReal (r / s)) (lebesgue N) := by
  change MemLp (fun x : Space N => |rho x| ^ s)
    (ENNReal.ofReal (r / s)) (lebesgue N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le,
    ← ENNReal.ofReal_div_of_pos hs] using hrho.norm_rpow_div (ENNReal.ofReal s)

theorem densityRoot_nonnegative {N : ℕ} (p : ℝ) (rho : Profile N) (x : Space N) :
    0 ≤ densityRoot p rho x := Real.rpow_nonneg (abs_nonneg _) _

/-- Re-powering is exactly the original density AE class, not a selected
pointwise sign-changing representative. -/
theorem densityRoot_density_ae {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : NonnegativeAE rho) :
    absPow p (densityRoot p rho) =ᵐ[lebesgue N] rho := by
  filter_upwards [hrho] with x hx
  simp only [absPow, densityRoot,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (rho x)) (1 / p))]
  rw [← Real.rpow_mul (abs_nonneg (rho x)), one_div_mul_cancel hp.ne',
    Real.rpow_one, abs_of_nonneg hx]

theorem DensityClass.root_memLp_two {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    MemLp (densityRoot p rho) 2 (lebesgue N) := by
  have he : (2 / p) / (1 / p) = (2 : ℝ) := by field_simp [hp.ne']
  have h := memLp_absPow (one_div_pos.mpr hp) hrho.memLp_m
  simpa only [he, ENNReal.ofReal_ofNat, densityRoot] using h

theorem DensityClass.root_memLp_2p {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N) := by
  have he : (2 : ℝ) / (1 / p) = 2 * p := by field_simp [hp.ne']
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho.memLp_two
  have h := memLp_absPow (N := N) (rho := rho) (r := 2) (s := 1 / p)
    (one_div_pos.mpr hp) htwo
  simpa only [he, densityRoot] using h

theorem DensityClass.root_massL2 {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    massL2 (densityRoot p rho) = 1 := by
  rw [← AlphaZero.density_m_moment hp]
  exact (localLq_congr_ae (densityRoot_density_ae hp hrho.nonnegative) (2 / p)).trans
    hrho.moment_m

theorem DensityClass.root_localLq {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    localLq (2 * p) (densityRoot p rho) = 1 := by
  rw [← AlphaZero.density_massL2]
  exact (massL2_congr_ae (densityRoot_density_ae hp hrho.nonnegative)).trans hrho.moment_two

theorem DensityClass.root_nonzero {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    NonzeroAE (densityRoot p rho) := by
  intro hz
  have hA := massL2_congr_ae hz
  rw [hrho.root_massL2 hp] at hA
  simp only [massL2, Pi.zero_apply, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    integral_zero] at hA
  norm_num at hA

/-- Actual original L2/L2p legality of every full-class density root. -/
theorem DensityClass.root_admissible {N : ℕ} {p : ℝ} (hp : 0 < p)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) (alpha : ℝ) :
    AdmissibleFunction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) := by
  change MemLp (densityRoot p rho) 2 (lebesgue N) ∧
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N)
  exact ⟨hrho.root_memLp_two hp, hrho.root_memLp_2p hp⟩

/-- Actual generic AE transport for the frozen signed pair integrand. -/
theorem pairIntegrand_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (K : Profile N) :
    AlphaZero.pairIntegrand K rho rho =ᵐ[(lebesgue N).prod (lebesgue N)]
      AlphaZero.pairIntegrand K eta eta := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hf := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae h
  have hs := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae h
  filter_upwards [hf, hs] with z hzf hzs
  simp only [AlphaZero.pairIntegrand, hzf, hzs]

/-- Full-class densities have finite actual finite-alpha Riesz interaction;
this is paid by their root and the universal original-domain theorem. -/
theorem DensityClass.riesz_pair_integrable {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hp : 0 < p := hparams.p_pos
  have hroot := hrho.root_admissible hp alpha
  have hraw : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)))
      ((lebesgue N).prod (lebesgue N)) := by
    exact (hroot.coulomb_integrable hparams).congr (Eventually.of_forall fun z => by
      change absPow p (densityRoot p rho) z.1 *
        (rieszKernel N alpha (z.1 - z.2) * absPow p (densityRoot p rho) z.2) =
        absPow p (densityRoot p rho) z.1 * rieszKernel N alpha (z.1 - z.2) *
          absPow p (densityRoot p rho) z.2
      ring)
  exact hraw.congr (pairIntegrand_congr_ae
    (densityRoot_density_ae hp hrho.nonnegative) (rieszKernel N alpha))

theorem DensityClass.root_interaction_eq_pair {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    interaction (AlphaZero.zeroParameters N p (2 * p) alpha) (densityRoot p rho) =
      AlphaZero.pairEnergy (rieszKernel N alpha) rho rho := by
  have hp : 0 < p := hparams.p_pos
  calc
    _ = AlphaZero.pairEnergy (rieszKernel N alpha)
        (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)) :=
      AlphaZero.interaction_eq_pairEnergy hparams (hrho.root_admissible hp alpha)
    _ = _ := integral_congr_ae (pairIntegrand_congr_ae
      (densityRoot_density_ae hp hrho.nonnegative) (rieszKernel N alpha))

/-- Every existing original ground compares to EVERY full nonradial M_m
member, including infinite-near-form competitors. No original existence is
assumed by the final F042 target; it must be proved separately. -/
theorem ground_pairEnergy_ge_every_density {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u)
    {rho : Profile N} (hrho : DensityClass N (2 / p) rho) :
    AlphaZero.pairEnergy (rieszKernel N alpha) rho rho ≤
      interaction (AlphaZero.zeroParameters N p (2 * p) alpha)
        (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N p (2 * p) alpha) u) := by
  have hp : 0 < p := hu.isAdmissible.p_pos
  rw [← hrho.root_interaction_eq_pair hu.isAdmissible]
  exact AlphaZero.ground_normalized_interaction_ge hu (hrho.root_admissible hp alpha)
    (hrho.root_massL2 hp) (hrho.root_localLq hp)

end TfcTf000.CriticalProfile
end S02

section S03
/-!
# One uniform original interaction window near the Newton parameter

F043 / TF008, all-ground-state compactness Section 2. The already checked
strict-margin Gamma parameter bound is integrated against the original
endpoint near/far kernels. Their MemLp inputs and the actual mixed Young
estimate give uniform continuity on every normalized original L2/Lq profile.
The final window depends only on N,p,q and precedes all parameter/profile
choices. No norm of an HLS operator, quotient constant, ground-state bound,
compactness or branch-entry conclusion is supplied as a premise.
-/


open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.NearNewtonInteraction

open TfcTf000.AlphaZero TfcTf000.NearNewtonParameters

def momentNorm {N : ℕ} (r : ℝ) (f : Profile N) : ℝ :=
  (∫ x, |f x| ^ r ∂lebesgue N) ^ (1 / r)

def nearEnvelope (N : ℕ) (a b : ℝ) : Profile N :=
  rieszNearKernel N a + rieszNearKernel N b

def farEnvelope (N : ℕ) (a b : ℝ) : Profile N :=
  rieszFarKernel N a + rieszFarKernel N b

def splitPairCost {N : ℕ} (rn rf tn tf a b : ℝ) (f g : Profile N) : ℝ :=
  momentNorm rn f * momentNorm rn g * momentNorm tn (nearEnvelope N a b) +
    momentNorm rf f * momentNorm rf g * momentNorm tf (farEnvelope N a b)

theorem momentNorm_nonneg {N : ℕ} (r : ℝ) (f : Profile N) :
    0 ≤ momentNorm r f :=
  Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (f x)) r) _

/-- The actual original domain holds between its two admitted endpoint tuples. -/
theorem nearParameters_admissible_between {N : ℕ} {p q a b alpha : ℝ}
    (hpa : (nearParameters N p q a).IsAdmissible)
    (hpb : (nearParameters N p q b).IsAdmissible)
    (ha : a ≤ alpha) (hb : alpha ≤ b) :
    (nearParameters N p q alpha).IsAdmissible := by
  have hN0 : 0 < (N : ℝ) := hpa.N_pos_real
  have ha0 : 0 < alpha := hpa.alpha_pos.trans_le ha
  have haN : alpha < (N : ℝ) := hb.trans_lt hpb.alpha_lt_N
  have hpbound : (N : ℝ) + b < p * (N : ℝ) :=
    (div_lt_iff₀ hN0).1 hpb.2.2.2.1
  have hqbound : 2 * (N : ℝ) * p < q * ((N : ℝ) + a) :=
    (div_lt_iff₀ hpa.N_add_alpha_pos).1 hpa.2.2.2.2
  have hq0 : 0 < q := hpa.q_pos
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + alpha) < q
  refine ⟨hpa.1, ha0, haN, ?_, ?_⟩
  · exact (div_lt_iff₀ hN0).2 (by linarith)
  · apply (div_lt_iff₀ (by linarith : 0 < (N : ℝ) + alpha)).2
    nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr ha)]

/-- The unit Lr density norm is paid by the original two unit moments. -/
theorem normalized_density_momentNorm_le_one {params : Parameters}
    (hp : params.IsAdmissible) {u : Profile params.N}
    (hu : AdmissibleFunction params u) {r : ℝ} (hr : 0 < r)
    (hlo : 2 ≤ params.p * r) (hhi : params.p * r ≤ params.q)
    (hA : massL2 u = 1) (hB : localLq params.q u = 1) :
    momentNorm r (absPow params.p u) ≤ 1 := by
  have hI : (∫ x, |absPow params.p u x| ^ r ∂lebesgue params.N) =
      localLq (params.p * r) u := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change |(|u x| ^ params.p)| ^ r = |u x| ^ (params.p * r)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) params.p),
        ← Real.rpow_mul (abs_nonneg (u x))]
  have hunit : localLq (params.p * r) u ≤ 1 :=
    normalized_power_moment_le_one hp hu hlo hhi hA hB
  unfold momentNorm
  rw [hI]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow
    (localLq_nonneg (params.p * r) u) hunit (one_div_nonneg.mpr hr.le)

/-- Both endpoint envelopes are actual finite Lp functions on the full space. -/
theorem endpoint_envelopes_memLp {N : ℕ} (hN : 1 ≤ N)
    {a b tn tf : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbN : b < (N : ℝ))
    (htn : 0 < tn) (htf : 0 < tf)
    (hn : ((N : ℝ) - a) * tn < (N : ℝ))
    (hf : (N : ℝ) < ((N : ℝ) - b) * tf) :
    MemLp (nearEnvelope N a b) (ENNReal.ofReal tn) (lebesgue N) ∧
      MemLp (farEnvelope N a b) (ENNReal.ofReal tf) (lebesgue N) := by
  have haN : a < (N : ℝ) := hab.trans_lt hbN
  have hb : 0 < b := ha.trans_le hab
  have hnb : ((N : ℝ) - b) * tn < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hab _) htn.le).trans_lt hn
  have hfa : (N : ℝ) < ((N : ℝ) - a) * tf :=
    hf.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hab _) htf.le)
  exact ⟨(rieszNearKernel_memLp hN ha haN htn hn).add
      (rieszNearKernel_memLp hN hb hbN htn hnb),
    (rieszFarKernel_memLp hN ha haN htf hfa).add
      (rieszFarKernel_memLp hN hb hbN htf hf)⟩

/-- A genuine mixed finite-moment estimate, with one coefficient before every
parameter/density choice and product integrability proved before integration. -/
theorem riesz_pairEnergy_parameter_lipschitz {N : ℕ} (hN : 1 ≤ N)
    {a c e b rn rf tn tf : ℝ} (ha : 0 < a) (hac : a < c)
    (hce : c ≤ e) (heb : e < b) (hbN : b < (N : ℝ))
    (hrn : 0 < rn) (htn : 1 < tn) (hbn : 2 / rn + 1 / tn = 2)
    (hn : ((N : ℝ) - a) * tn < (N : ℝ))
    (hrf : 0 < rf) (htf : 1 < tf) (hbf : 2 / rf + 1 / tf = 2)
    (hf : (N : ℝ) < ((N : ℝ) - b) * tf) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ∀ f g : Profile N,
      MemLp f (ENNReal.ofReal rn) (lebesgue N) →
      MemLp g (ENNReal.ofReal rn) (lebesgue N) →
      MemLp f (ENNReal.ofReal rf) (lebesgue N) →
      MemLp g (ENNReal.ofReal rf) (lebesgue N) →
      Integrable (pairIntegrand (rieszKernel N alpha) f g)
        ((lebesgue N).prod (lebesgue N)) ∧
      Integrable (pairIntegrand (rieszKernel N beta) f g)
        ((lebesgue N).prod (lebesgue N)) ∧
      |pairEnergy (rieszKernel N alpha) f g - pairEnergy (rieszKernel N beta) f g| ≤
        A * |alpha - beta| * splitPairCost rn rf tn tf a b f g := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hab : a ≤ b := ((hac.trans_le hce).trans heb).le
  obtain ⟨hnear, hfar⟩ := endpoint_envelopes_memLp hN ha hab hbN
    (zero_lt_one.trans htn) (zero_lt_one.trans htf) hn hf
  obtain ⟨A, hA, hkernel⟩ :=
    NearNewtonRieszParameter.rieszKernel_parameter_lipschitz ha hac hce heb hbN
  refine ⟨A, hA, ?_⟩
  intro alpha halpha beta hbeta f g hfn hgn hff hgf
  have hiNear : Integrable (pairIntegrand (nearEnvelope N a b) f g)
      ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hrn htn hbn hfn hgn hnear
  have hiFar : Integrable (pairIntegrand (farEnvelope N a b) f g)
      ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hrf htf hbf hff hgf hfar
  have hiKernel : ∀ gamma ∈ Icc c e,
      Integrable (pairIntegrand (rieszKernel N gamma) f g)
        ((lebesgue N).prod (lebesgue N)) := by
    intro gamma hgamma
    have hag : a ≤ gamma := hac.le.trans hgamma.1
    have hgb : gamma ≤ b := hgamma.2.trans heb.le
    have hg0 : 0 < gamma := ha.trans_le hag
    have hgN : gamma < (N : ℝ) := hgb.trans_lt hbN
    have hng : ((N : ℝ) - gamma) * tn < (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hag _)
        (zero_lt_one.trans htn).le).trans_lt hn
    have hfg : (N : ℝ) < ((N : ℝ) - gamma) * tf :=
      hf.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hgb _)
        (zero_lt_one.trans htf).le)
    have hiN := YoungEnergy.trilinear_integrable_of_one_lt_t hrn htn hbn hfn hgn
      (rieszNearKernel_memLp hN hg0 hgN (zero_lt_one.trans htn) hng)
    have hiF := YoungEnergy.trilinear_integrable_of_one_lt_t hrf htf hbf hff hgf
      (rieszFarKernel_memLp hN hg0 hgN (zero_lt_one.trans htf) hfg)
    apply (hiN.add hiF).congr
    exact Filter.Eventually.of_forall fun z => by
      simp only [Pi.add_apply, pairIntegrand]
      rw [congrFun (rieszKernel_eq_near_add_far N gamma) (z.1 - z.2)]
      ring
  have hiAlpha := hiKernel alpha halpha
  have hiBeta := hiKernel beta hbeta
  refine ⟨hiAlpha, hiBeta, ?_⟩
  let B : ℝ := A * |alpha - beta|
  have hB : 0 ≤ B := mul_nonneg hA (abs_nonneg _)
  have hbound : ∀ z : Space N × Space N,
      ‖pairIntegrand (rieszKernel N alpha) f g z -
          pairIntegrand (rieszKernel N beta) f g z‖ ≤
        B * (‖pairIntegrand (nearEnvelope N a b) f g z‖ +
          ‖pairIntegrand (farEnvelope N a b) f g z‖) := by
    intro z
    have henv : rieszKernel N a (z.1 - z.2) + rieszKernel N b (z.1 - z.2) ≤
        |nearEnvelope N a b (z.1 - z.2)| + |farEnvelope N a b (z.1 - z.2)| := by
      have heq : rieszKernel N a (z.1 - z.2) + rieszKernel N b (z.1 - z.2) =
          nearEnvelope N a b (z.1 - z.2) + farEnvelope N a b (z.1 - z.2) := by
        simp only [nearEnvelope, farEnvelope, Pi.add_apply]
        rw [congrFun (rieszKernel_eq_near_add_far N a) (z.1 - z.2),
          congrFun (rieszKernel_eq_near_add_far N b) (z.1 - z.2)]
        ring
      rw [heq]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    have hk : |rieszKernel N alpha (z.1 - z.2) - rieszKernel N beta (z.1 - z.2)| ≤
        B * (|nearEnvelope N a b (z.1 - z.2)| + |farEnvelope N a b (z.1 - z.2)|) :=
      (hkernel alpha halpha beta hbeta (z.1 - z.2)).trans
        (mul_le_mul_of_nonneg_left henv hB)
    have heq : pairIntegrand (rieszKernel N alpha) f g z -
        pairIntegrand (rieszKernel N beta) f g z =
        f z.1 * (rieszKernel N alpha (z.1 - z.2) -
          rieszKernel N beta (z.1 - z.2)) * g z.2 := by
      simp only [pairIntegrand]
      ring
    calc
      _ = |f z.1| * |rieszKernel N alpha (z.1 - z.2) -
          rieszKernel N beta (z.1 - z.2)| * |g z.2| := by
        rw [heq, Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ |f z.1| * (B * (|nearEnvelope N a b (z.1 - z.2)| +
          |farEnvelope N a b (z.1 - z.2)|)) * |g z.2| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
          (abs_nonneg _)
      _ = _ := by simp only [pairIntegrand, Real.norm_eq_abs, abs_mul]; ring
  have hYoungN := NearNewtonYoung.mixed_pair_norm_integral_bound hrn htn hbn hfn hgn hnear
  have hYoungF := NearNewtonYoung.mixed_pair_norm_integral_bound hrf htf hbf hff hgf hfar
  calc
    _ = ‖∫ z, pairIntegrand (rieszKernel N alpha) f g z -
        pairIntegrand (rieszKernel N beta) f g z
        ∂((lebesgue N).prod (lebesgue N))‖ := by
      rw [integral_sub hiAlpha hiBeta]
      rfl
    _ ≤ ∫ z, ‖pairIntegrand (rieszKernel N alpha) f g z -
        pairIntegrand (rieszKernel N beta) f g z‖
        ∂((lebesgue N).prod (lebesgue N)) := norm_integral_le_integral_norm _
    _ ≤ ∫ z, B * (‖pairIntegrand (nearEnvelope N a b) f g z‖ +
        ‖pairIntegrand (farEnvelope N a b) f g z‖)
        ∂((lebesgue N).prod (lebesgue N)) :=
      integral_mono_ae (hiAlpha.sub hiBeta).norm
        ((hiNear.norm.add hiFar.norm).const_mul B) (Filter.Eventually.of_forall hbound)
    _ = B * ((∫ z, ‖pairIntegrand (nearEnvelope N a b) f g z‖
        ∂((lebesgue N).prod (lebesgue N))) +
        (∫ z, ‖pairIntegrand (farEnvelope N a b) f g z‖
        ∂((lebesgue N).prod (lebesgue N)))) := by
      rw [integral_const_mul, integral_add hiNear.norm hiFar.norm]
    _ ≤ B * splitPairCost rn rf tn tf a b f g :=
      mul_le_mul_of_nonneg_left (add_le_add hYoungN hYoungF) hB
    _ = _ := rfl

/-- Source (2.7), uniformly over the full original normalized profile class. -/
theorem normalized_interaction_parameter_lipschitz {N : ℕ} {p q a c e b : ℝ}
    (hpa : (nearParameters N p q a).IsAdmissible)
    (hpb : (nearParameters N p q b).IsAdmissible)
    (hac : a < c) (hce : c ≤ e) (heb : e < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ∀ u : Profile N, AdmissibleFunction (nearParameters N p q a) u →
      massL2 u = 1 → localLq q u = 1 →
      |interaction (nearParameters N p q alpha) u -
          interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| := by
  obtain ⟨rn, rfa, tn, tfa, hn, hfa⟩ := hpa.exists_split_exponents
  obtain ⟨rnb, rf, tnb, tf, hnb, hf⟩ := hpb.exists_split_exponents
  rcases hn with ⟨hrn1, hrn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hrf1, hrf2, htf, hbf, hflo, hfhi, hfker⟩
  obtain ⟨A, hA, hpair⟩ := riesz_pairEnergy_parameter_lipschitz hpa.1
    hpa.alpha_pos hac hce heb hpb.alpha_lt_N (zero_lt_one.trans hrn1) htn hbn hnker
    (zero_lt_one.trans hrf1) htf hbf hfker
  let Cn : ℝ := momentNorm tn (nearEnvelope N a b)
  let Cf : ℝ := momentNorm tf (farEnvelope N a b)
  have hCn : 0 ≤ Cn := momentNorm_nonneg _ _
  have hCf : 0 ≤ Cf := momentNorm_nonneg _ _
  let L : ℝ := A * (Cn + Cf)
  refine ⟨L, mul_nonneg hA (add_nonneg hCn hCf), ?_⟩
  intro alpha halpha beta hbeta u hu hU2 hUq
  have hpal : (nearParameters N p q alpha).IsAdmissible :=
    nearParameters_admissible_between hpa hpb (hac.le.trans halpha.1) (halpha.2.trans heb.le)
  have hpbe : (nearParameters N p q beta).IsAdmissible :=
    nearParameters_admissible_between hpa hpb (hac.le.trans hbeta.1) (hbeta.2.trans heb.le)
  have hun : MemLp (absPow p u) (ENNReal.ofReal rn) (lebesgue N) :=
    hu.density_memLp hpa (zero_lt_one.trans hrn1) hnlo hnhi
  have huf : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
    hu.density_memLp hpa (zero_lt_one.trans hrf1) hflo hfhi
  have hmn : momentNorm rn (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hpa hu (zero_lt_one.trans hrn1) hnlo hnhi hU2 hUq
  have hmf : momentNorm rf (absPow p u) ≤ 1 :=
    normalized_density_momentNorm_le_one hpa hu (zero_lt_one.trans hrf1) hflo hfhi hU2 hUq
  have hmn2 : momentNorm rn (absPow p u) * momentNorm rn (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmn hmn (momentNorm_nonneg _ _) zero_le_one
  have hmf2 : momentNorm rf (absPow p u) * momentNorm rf (absPow p u) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hmf hmf (momentNorm_nonneg _ _) zero_le_one
  have hcost : splitPairCost rn rf tn tf a b (absPow p u) (absPow p u) ≤ Cn + Cf := by
    exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmn2 hCn)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmf2 hCf)
  obtain ⟨hiAlpha, hiBeta, hbound⟩ :=
    hpair alpha halpha beta hbeta (absPow p u) (absPow p u) hun hun huf huf
  rw [interaction_eq_pairEnergy hpal (show AdmissibleFunction (nearParameters N p q alpha) u from hu),
    interaction_eq_pairEnergy hpbe (show AdmissibleFunction (nearParameters N p q beta) u from hu)]
  calc
    _ ≤ A * |alpha - beta| * splitPairCost rn rf tn tf a b (absPow p u) (absPow p u) := hbound
    _ ≤ A * |alpha - beta| * (Cn + Cf) :=
      mul_le_mul_of_nonneg_left hcost (mul_nonneg hA (abs_nonneg _))
    _ = L * |alpha - beta| := by dsimp only [L]; ring

/-- One two-sided N,p,q-only window, before every alpha and every original
normalized profile. Both endpoint admissibility and all analytic inputs are derived. -/
theorem exists_normalized_interaction_lipschitz_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha - 2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha - 2| < epsilon → |beta - 2| < epsilon →
      ∀ u : Profile N, AdmissibleFunction (nearParameters N p q 2) u →
      massL2 u = 1 → localLq q u = 1 →
      |interaction (nearParameters N p q alpha) u -
          interaction (nearParameters N p q beta) u| ≤ L * |alpha - beta| := by
  obtain ⟨eta, heta, hadm⟩ := exists_admissible_window hN hpLower hq
  let d : ℝ := eta / 4
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdeta : d < eta := by dsimp only [d]; linarith
  have h3deta : 3 * d < eta := by dsimp only [d]; linarith
  have hpa : (nearParameters N p q (2 - 3 * d)).IsAdmissible := by
    apply hadm
    have heq : |(2 - 3 * d) - 2| = 3 * d := by
      rw [abs_of_nonpos (by linarith : (2 - 3 * d) - 2 ≤ 0)]
      ring
    rw [heq]
    exact h3deta
  have hpb : (nearParameters N p q (2 + 3 * d)).IsAdmissible := by
    apply hadm
    have heq : |(2 + 3 * d) - 2| = 3 * d := by
      rw [abs_of_nonneg (by linarith : 0 ≤ (2 + 3 * d) - 2)]
      ring
    rw [heq]
    exact h3deta
  obtain ⟨L, hL, hbound⟩ := normalized_interaction_parameter_lipschitz hpa hpb
    (by linarith : 2 - 3 * d < 2 - d)
    (by linarith : 2 - d ≤ 2 + d) (by linarith : 2 + d < 2 + 3 * d)
  refine ⟨d, L, hd, hL, fun alpha halpha => hadm alpha (halpha.trans hdeta), ?_⟩
  intro alpha beta halpha hbeta u hu hA hB
  have hmem : ∀ z : ℝ, |z - 2| < d → z ∈ Icc (2 - d) (2 + d) := by
    intro z hz
    have hab := abs_lt.mp hz
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  exact hbound alpha (hmem alpha halpha) beta (hmem beta hbeta) u
    (show AdmissibleFunction (nearParameters N p q (2 - 3 * d)) u from hu) hA hB

end TfcTf000.NearNewtonInteraction
end S03

section S04
/-!
# The original signed positive-part scalar reaction is C1

F043 / TF008, weighted-map Sections 1 and 3. The inverse branch's unused
classical defaults at negative levels are deliberately not interpreted as
F. The source's actual extension is zero there. The positive reaction and
both endpoint limits are reused from frozen original consumers; derivative
zero, continuity across zero and the continuous endpoint factor are proved.
No positivity-open-cone assumption or Nemytskii C1 oracle is introduced.
-/


open Set Filter
open scoped Topology

namespace TfcTf000.NearNewtonScalar

open TfcTf000.NewtonReaction TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelCoefficient

private def positiveExtension (f : ℝ → ℝ) (L : ℝ) (t : ℝ) : ℝ :=
  if 0 < t then f t else L

private theorem continuous_positiveExtension {f : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousOn f (Ioi (0 : ℝ)))
    (hzero : Tendsto f (𝓝[>] 0) (𝓝 L)) : Continuous (positiveExtension f L) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => L) t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [positiveExtension, if_neg (not_lt.mpr hs.le)]
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto (positiveExtension f L) (𝓝[<] 0) (𝓝 (positiveExtension f L 0))
      simp only [positiveExtension, lt_self_iff_false, if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [positiveExtension, if_neg (not_lt.mpr (mem_Iio.mp hs).le)]
    · change Tendsto (positiveExtension f L) (𝓝[>] 0) (𝓝 (positiveExtension f L 0))
      simp only [positiveExtension, lt_self_iff_false, if_false]
      apply hzero.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [positiveExtension, if_pos (mem_Ioi.mp hs)]
  · apply ((hc t ht).continuousAt (isOpen_Ioi.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [positiveExtension, if_pos hs]

/-- The exact source F: actual inverse density for positive arguments and
zero for all nonpositive arguments. -/
def signedReaction (params : Parameters) : ℝ → ℝ :=
  positiveExtension (sourceReaction params) 0

/-- The actual all-real derivative candidate, including its value at zero. -/
def signedReactionDerivative (params : Parameters) : ℝ → ℝ :=
  positiveExtension (deriv (sourceReaction params)) 0

/-- The continuous endpoint factor A with A(0)=k; negative arguments have
the same harmless constant value and are killed by the positive part. -/
def derivativeFactor (params : Parameters) : ℝ → ℝ :=
  positiveExtension (fun t => deriv (sourceReaction params) t /
    t ^ (sourceDensityExponent params - 1)) (sourceDensityExponent params)

theorem signedReaction_of_nonpos (params : Parameters) {t : ℝ} (ht : t ≤ 0) :
    signedReaction params t = 0 := by
  simp only [signedReaction, positiveExtension, if_neg (not_lt.mpr ht)]

theorem signedReaction_of_pos (params : Parameters) {t : ℝ} (ht : 0 < t) :
    signedReaction params t = sourceReaction params t := by
  simp only [signedReaction, positiveExtension, if_pos ht]

theorem signedReactionDerivative_of_nonpos (params : Parameters)
    {t : ℝ} (ht : t ≤ 0) : signedReactionDerivative params t = 0 := by
  simp only [signedReactionDerivative, positiveExtension, if_neg (not_lt.mpr ht)]

theorem signedReactionDerivative_of_pos (params : Parameters)
    {t : ℝ} (ht : 0 < t) :
    signedReactionDerivative params t = deriv (sourceReaction params) t := by
  simp only [signedReactionDerivative, positiveExtension, if_pos ht]

/-- The source exponent is genuinely above one in every original low-p
admissible regime, so the extension has derivative zero at the endpoint. -/
theorem densityExponent_gt_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : 1 < sourceDensityExponent params := by
  unfold sourceDensityExponent
  apply (lt_div_iff₀ (sub_pos.mpr hp2)).mpr
  linarith [hp.p_gt_one]

private theorem reaction_slope_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (fun t : ℝ => sourceReaction params t / t) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow := hid.rpow_const_nhds_zero hk
  have h := (sourceReaction_scaled_tendsto_zero hp hp2).mul hpow
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have he : t ^ sourceDensityExponent params = t ^ (sourceDensityExponent params - 1) * t := by
    calc
      _ = t ^ ((sourceDensityExponent params - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add ht0, Real.rpow_one]
  rw [he]
  field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 (sourceDensityExponent params - 1)).ne'] <;> ring

/-- This endpoint derivative is obtained from the actual two one-sided slopes. -/
theorem signedReaction_hasDerivAt_zero {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : HasDerivAt (signedReaction params) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 0) (𝓝 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, signedReaction_of_nonpos params (mem_Iio.mp ht).le,
      signedReaction_of_nonpos params le_rfl, sub_self, zero_div]
  · apply (reaction_slope_tendsto_zero hp hp2).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, signedReaction_of_pos params (mem_Ioi.mp ht),
      signedReaction_of_nonpos params le_rfl, sub_zero]

/-- The stated derivative is proved at every real input, including zero. -/
theorem signedReaction_hasDerivAt {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) :
    HasDerivAt (signedReaction params) (signedReactionDerivative params t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedReactionDerivative_of_nonpos params ht.le]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    exact signedReaction_of_nonpos params hs.le
  · simpa only [signedReactionDerivative_of_nonpos params le_rfl] using
      signedReaction_hasDerivAt_zero hp hp2
  · rw [signedReactionDerivative_of_pos params ht]
    have hlevel : sourceLevel params < t := by simpa only [sourceLevel, if_pos hp2] using ht
    apply ((sourceReaction_contDiffAt hp hlevel).differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact signedReaction_of_pos params hs

private theorem source_derivative_continuousOn {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    ContinuousOn (deriv (sourceReaction params)) (Ioi (0 : ℝ)) := by
  intro t ht
  have hlevel : sourceLevel params < t := by
    simpa only [sourceLevel, if_pos hp2] using (mem_Ioi.mp ht)
  exact ((sourceReaction_contDiffAt hp hlevel).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt

private theorem source_derivative_tendsto_zero {params : Parameters}
    (hp : params.IsAdmissible) (hp2 : params.p < 2) :
    Tendsto (deriv (sourceReaction params)) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (sourceReaction_deriv_scaled_tendsto_zero hp hp2).mul (hid.rpow_const_nhds_zero hk)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne'

/-- Continuity in the derivative includes the negative half-line and zero. -/
theorem signedReactionDerivative_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (signedReactionDerivative params) :=
  continuous_positiveExtension (source_derivative_continuousOn hp hp2)
    (source_derivative_tendsto_zero hp hp2)

/-- The source signed extension is globally C1; positivity is not an open
cone in a later weighted space and is not a premise here. -/
theorem signedReaction_contDiff_one {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : ContDiff ℝ 1 (signedReaction params) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (signedReaction_hasDerivAt hp hp2 t).differentiableAt, ?_⟩
  have heq : deriv (signedReaction params) = signedReactionDerivative params := by
    funext t
    exact (signedReaction_hasDerivAt hp hp2 t).deriv
  rw [heq]
  exact signedReactionDerivative_continuous hp hp2

/-- This is the literal continuous A factor used in the weighted Nemytskii
proof, with its value at zero paid by the existing exact inverse limit. -/
theorem derivativeFactor_continuous {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Continuous (derivativeFactor params) := by
  apply continuous_positiveExtension _ (sourceReaction_deriv_scaled_tendsto_zero hp hp2)
  exact (source_derivative_continuousOn hp hp2).div
    (continuousOn_id.rpow_const (fun t ht => Or.inl (mem_Ioi.mp ht).ne'))
    (fun t ht => (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne')

theorem derivativeFactor_zero (params : Parameters) :
    derivativeFactor params 0 = sourceDensityExponent params := by
  simp only [derivativeFactor, positiveExtension, lt_self_iff_false, if_false]

/-- Exact factorization at every signed argument, including the positive-part
zero where the exponent is strictly positive. -/
theorem signedReactionDerivative_eq_factor {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) :
    signedReactionDerivative params t = (max t 0) ^ (sourceDensityExponent params - 1) *
      derivativeFactor params (max t 0) := by
  have hk : 0 < sourceDensityExponent params - 1 := sub_pos.mpr (densityExponent_gt_one hp hp2)
  by_cases ht : 0 < t
  · rw [max_eq_left ht.le]
    simp only [signedReactionDerivative, derivativeFactor, positiveExtension, if_pos ht]
    rw [mul_comm (t ^ (sourceDensityExponent params - 1)),
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  · rw [signedReactionDerivative_of_nonpos params (not_lt.mp ht), max_eq_right (not_lt.mp ht)]
    rw [Real.zero_rpow hk.ne', zero_mul]

/-- The actual signed extension is nonnegative, and strictly positive exactly
on the positive half-line in the original low-p regime. -/
theorem signedReaction_pos_iff {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) : 0 < signedReaction params t ↔ 0 < t := by
  constructor
  · intro h
    by_contra ht
    rw [signedReaction_of_nonpos params (not_lt.mp ht)] at h
    exact lt_irrefl 0 h
  · intro ht
    rw [signedReaction_of_pos params ht]
    exact sourceReaction_pos hp (by simpa only [sourceLevel, if_pos hp2] using ht)

theorem signedReaction_nonneg {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) (t : ℝ) : 0 ≤ signedReaction params t := by
  by_cases ht : 0 < t
  · exact ((signedReaction_pos_iff hp hp2 t).mpr ht).le
  · rw [signedReaction_of_nonpos params (not_lt.mp ht)]

end TfcTf000.NearNewtonScalar
end S04

section S05
/-!
# Actual interior inverse data determine the original ground function

F027 / G5. The proved interior IVP result returns to the original functions:
compact inverse limits give equal actual support radii; subcritical inverse
identities give equal full potentials and the original positive branch.
This pays the exclusion of a nontransverse interior inverse-radius zero.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonInteriorIdentity

open TfcTf000.NewtonRepresentation TfcTf000.NewtonOriginal TfcTf000.NewtonMonotonicity
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonInverseRadius
open TfcTf000.NewtonInverseEndpoint TfcTf000.NewtonInteriorIVP TfcTf000.NewtonCompactIdentity
open TfcTf000.OriginalPositiveInverse

private theorem potential_at_norm_ray {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (theta : UnitSphere params.N)
    (x : Space params.N) : potential params u x = rayPotential params u theta ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, rayPotential, zero_smul]
  · have hn := norm_pos_iff.mpr hx
    have hline : ‖x‖ • theta.1 ≠ 0 := norm_pos_iff.mp (by
      rw [norm_positive_smul_sphere theta hn]
      exact hn)
    rw [solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hx,
      rayPotential, solution_potential_eq_newton hu.isSolution hu.isAdmissible hN ha w hline,
      norm_positive_smul_sphere theta hn]

/-- Compact endpoint limits turn the actual interior Cauchy identity into
equality of the ACTUAL original support radii. -/
theorem ground_supportRadius_eq_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : 2 ≤ params.p) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    w1.supportRadius = w2.supportRadius := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hbeta : compactLevel params < min (potential params u1 0) (potential params u2 0) :=
    lt_min (ground_compact_center_gt_level hu1 hN ha w1 hp2 theta1)
      (ground_compact_center_gt_level hu2 hN ha w2 hp2 theta2)
  have hsame : inverseRadius params u1 theta1 =ᶠ[𝓝[>] compactLevel params]
      inverseRadius params u2 theta2 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with t ht htA
    apply congrArg Prod.fst (hstate (x := t) _)
    exact ⟨by simpa only [sourceLevel, if_neg (not_lt_of_ge hp2)] using mem_Ioi.mp ht, htA⟩
  exact tendsto_nhds_unique
    ((ground_inverseRadius_tendsto_compact_boundary hu1 hN ha w1 hp2 theta1).congr' hsame)
    (ground_inverseRadius_tendsto_compact_boundary hu2 hN ha w2 hp2 theta2)

private theorem ground_potential_eq_subcritical_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (hp2 : params.p < 2) (theta1 theta2 : UnitSphere params.N) {c : ℝ}
    (hc0 : sourceLevel params < c) (hc1 : c < potential params u1 0)
    (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    potential params u1 = potential params u2 := by
  have hstate := ground_inverseState_eqOn_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  have hA := ground_center_eq_of_interior_data hu1 hu2 hN ha w1 w2
    theta1 theta2 hc0 hc1 hc2 heq
  funext x
  by_cases hx : x = 0
  · simpa only [hx] using hA
  · let t := potential params u1 x
    have hn := norm_pos_iff.mpr hx
    have hfull1 := potential_at_norm_ray hu1 hN ha w1 theta1 x
    have hfull2 := potential_at_norm_ray hu2 hN ha w2 theta2 x
    have ht0 : 0 < t := hu1.isSolution.potential_pos hu1.isAdmissible x
    have ht : sourceLevel params < t := by
      simpa only [sourceLevel, if_pos hp2] using ht0
    have htA : t < potential params u1 0 := by
      change potential params u1 x < _
      rw [hfull1]
      exact ground_potential_center_gt hu1 hN ha w1 theta1 hn
    have htA2 : t < potential params u2 0 := by simpa only [hA] using htA
    have hi := congrArg Prod.fst (hstate (x := t) ⟨ht, by simpa only [hA, min_self] using htA⟩)
    change inverseRadius params u1 theta1 t = inverseRadius params u2 theta2 t at hi
    have hl : inverseRadius params u1 theta1 t = ‖x‖ := by
      change inverseRadius params u1 theta1 (potential params u1 x) = _
      rw [hfull1]
      exact ground_inverseRadius_left hu1 hN ha w1 theta1 hn.le
    have hr2 : inverseRadius params u2 theta2 t = ‖x‖ := hi.symm.trans hl
    have hv := (ground_inverseRadius_mem_and_right hu2 w2 theta2 ht0 htA2.le).2
    rw [hr2] at hv
    exact hv.symm.trans hfull2.symm

/-- In all original admissible p sectors, equal actual interior inverse
radius/slope data imply equality of the original ground functions a.e. -/
theorem ground_eq_ae_of_interior_data {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (heq : inverseState params u1 theta1 c = inverseState params u2 theta2 c) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · have hV := ground_potential_eq_subcritical_of_interior_data hu1 hu2 hN ha w1 w2 hp2
      theta1 theta2 hc0 hc1 hc2 heq
    have h1 := (ground_canonical_p_lt_two w1 hu1 hp2).1
    have h2 := (ground_canonical_p_lt_two w2 hu2 hp2).1
    have hrep : positiveGroundRepresentative params u1 = positiveGroundRepresentative params u2 := by
      funext x
      change branchInverse params.p params.q 0 (potential params u1 x) =
        branchInverse params.p params.q 0 (potential params u2 x)
      rw [hV]
    rw [hrep] at h1
    exact h1.trans h2.symm
  · exact ground_eq_ae_of_supportRadius_eq hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
      (ground_supportRadius_eq_of_interior_data hu1 hu2 hN ha w1 w2 hp2 theta1 theta2
        hc0 hc1 hc2 heq)

/-- A zero of the radius difference with zero derivative is genuine equal
interior Cauchy data, hence gives the original a.e. profile identity. -/
theorem ground_eq_ae_of_critical_inverseRadius_zero {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c)
    (hd : deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c = 0) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  have hD1 : HasDerivAt (inverseRadius params u1 theta1)
      (deriv (inverseRadius params u1 theta1) c) c :=
    (ground_inverseState_hasDerivAt hu1 hN ha w1 theta1 hc0 hc1).differentiableAt.fst.hasDerivAt
  have hD2 : HasDerivAt (inverseRadius params u2 theta2)
      (deriv (inverseRadius params u2 theta2) c) c :=
    (ground_inverseState_hasDerivAt hu2 hN ha w2 theta2 hc0 hc2).differentiableAt.fst.hasDerivAt
  have hdz : deriv (inverseRadius params u1 theta1) c - deriv (inverseRadius params u2 theta2) c = 0 := by
    rw [← (hD1.sub hD2).deriv]
    exact hd
  exact ground_eq_ae_of_interior_data hu1 hu2 hN ha w1 w2 theta1 theta2 hc0 hc1 hc2
    (Prod.ext hr (sub_eq_zero.mp hdz))

/-- Every actual interior radius zero between distinct original grounds is
transverse. No such exclusion is an input to this original consumer. -/
theorem ground_inverseRadius_zero_transverse {params : Parameters}
    {u1 u2 : Profile params.N} (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : TfcTf000.RadialBoundary.WeakRadialWitness u1) (w2 : TfcTf000.RadialBoundary.WeakRadialWitness u2)
    (theta1 theta2 : UnitSphere params.N) {c : ℝ} (hc0 : sourceLevel params < c)
    (hc1 : c < potential params u1 0) (hc2 : c < potential params u2 0)
    (hne : ¬ u1 =ᵐ[lebesgue params.N] u2)
    (hr : inverseRadius params u1 theta1 c = inverseRadius params u2 theta2 c) :
    deriv (fun t : ℝ => inverseRadius params u1 theta1 t - inverseRadius params u2 theta2 t) c ≠ 0 := by
  intro hd
  exact hne (ground_eq_ae_of_critical_inverseRadius_zero hu1 hu2 hN ha w1 w2 theta1 theta2
    hc0 hc1 hc2 hr hd)

end TfcTf000.NewtonInteriorIdentity
end S05

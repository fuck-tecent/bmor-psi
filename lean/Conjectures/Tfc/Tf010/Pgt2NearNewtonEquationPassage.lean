import Conjectures.Tfc.Tf010.NearNewtonAnchor
import Conjectures.Tfc.Tf010.NearNewtonPowerConvolution
import Conjectures.Tfc.Tf010.NearNewtonRadialExtraction
import Conjectures.Tfc.Tf010.NearNewtonRieszParameter
import Conjectures.Tfc.Tf010.NearNewtonUniformRegularity
import Conjectures.Tfc.Tf010.Pgt2NearNewtonParameters
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The original centered all-ground density and potential tails

F043 / TF008, all-ground-state-compactness Sections 6-7. Actual common
moments and the common core cap pay the first nonunit density envelope.
The literal equation pays rho <= V^k. A finite increasing exponent argument
retains the critical logarithm before absorbing a positive power loss and
stops at a common exponent strictly above N. Constants and the two-sided
parameter window precede every original own-P ground and radial witness.
No Newton ground identification, existence or weighted capture is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace TfcTf000.NearNewtonGroundDecay
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonRieszDecay
  TfcTf000.NearNewtonPowerConvolution TfcTf000.NearNewtonRadialExtraction
  TfcTf000.NearNewtonUniformRegularity TfcTf000.NearNewtonGroundMoments
  TfcTf000.NewtonSourceAsymptotics TfcTf000.RadialBoundary

def firstDensityExponent (N : ℕ) : ℝ := ((N : ℝ)+2)/2

def UniformPotentialDecay (N : ℕ) (p q epsilon nu : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha : ℝ, |alpha-2| < epsilon →
    (nearParameters N p q alpha).IsAdmissible ∧
    ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
      WeakRadialWitness u → ∀ x : Space N,
        |potential (nearParameters N p q alpha) u x| ≤ C*decay nu x

def UniformDensityDecay (N : ℕ) (p q epsilon gamma : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ alpha : ℝ, |alpha-2| < epsilon →
    (nearParameters N p q alpha).IsAdmissible ∧
    ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
      WeakRadialWitness u →
        ∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ C*decay gamma x

private theorem potential_eq_densityPotential (N : ℕ) (p q alpha : ℝ)
    (u : Profile N) (x : Space N) :
    potential (nearParameters N p q alpha) u x =
      SmallSetInteraction.densityPotential N alpha (absPow p u) x := rfl

/-- The existing divided equation is used only at positive scalar values.
The zero case follows from p>0, without a pointwise positive premise. -/
theorem solution_density_le_potential_power_ae {params : Parameters}
    {u : Profile params.N} (hp : params.IsAdmissible)
    (hu : IsSolution params u) (hp2 : params.p < 2) :
    ∀ᵐ x ∂lebesgue params.N,
      ‖absPow params.p u x‖ ≤
        potential params u x ^ sourceDensityExponent params := by
  have hk0 : 0 < sourceDensityExponent params :=
    div_pos hp.p_pos (sub_pos.mpr hp2)
  have he : (2-params.p)*sourceDensityExponent params=params.p := by
    unfold sourceDensityExponent
    exact mul_div_cancel₀ _ (sub_pos.mpr hp2).ne'
  filter_upwards [hu.2.1, hu.2.2.2] with x hxnn hxeq
  change 0 ≤ u x at hxnn
  by_cases hx0 : u x=0
  · simpa only [absPow, hx0, abs_zero, Real.zero_rpow hp.p_pos.ne', norm_zero] using
      Real.rpow_nonneg (hu.potential_pos hp x).le (sourceDensityExponent params)
  · have hux : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
    have hV := boundaryNonlinearity_of_equation hux hxeq
    have hbase : u x ^ (2-params.p) ≤ potential params u x := by
      rw [hV, BoundaryScalar.boundaryNonlinearity]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hxnn _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hxnn _) hbase hk0.le
    simpa only [absPow, Real.norm_eq_abs, abs_of_nonneg hxnn,
      abs_of_nonneg (Real.rpow_nonneg hxnn _), ← Real.rpow_mul hxnn, he] using hpow

/-- The nonunit mass scaling body is the same literal algebra used by
NearNewtonIntermediate's private envelope helper, followed by the frozen
generic radialEnvelope_rpow identity. -/
private theorem momentEnvelope_power {N : ℕ} {s p M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) :
    momentEnvelope N s M R ^ p =
      M ^ (p/s) * AlphaZero.unitVolume N ^ (-(p/s)) *
        R ^ (-(N : ℝ)*(p/s)) := by
  have hb : 0 < R ^ N * AlphaZero.unitVolume N :=
    mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)
  have he : (1/s)*p=p/s := by ring
  have hscale : momentEnvelope N s M R ^ p =
      M ^ (p/s) * CriticalProfile.radialEnvelope N s R ^ p := by
    calc
      _ = (M/(R ^ N*AlphaZero.unitVolume N)) ^ (p/s) := by
        unfold momentEnvelope
        rw [← Real.rpow_mul (div_nonneg hM hb.le), he]
      _ = (M*(1/(R ^ N*AlphaZero.unitVolume N))) ^ (p/s) := by
        congr 1
        ring
      _ = M ^ (p/s)*(1/(R ^ N*AlphaZero.unitVolume N)) ^ (p/s) :=
        Real.mul_rpow hM (one_div_pos.mpr hb).le
      _ = _ := by
        unfold CriticalProfile.radialEnvelope
        rw [← Real.rpow_mul (one_div_pos.mpr hb).le, he]
  rw [hscale, CriticalProfile.radialEnvelope_rpow hR]
  ring

private theorem core_decay_lower {N : ℕ} {gamma : ℝ} (hg : 0 ≤ gamma)
    (x : Space N) (hx : ‖x‖ ≤ 1) : 1 ≤ (2 : ℝ) ^ gamma * decay gamma x := by
  have hb : 0 < (1 : ℝ)+‖x‖ := by positivity
  have hpow : (1+‖x‖) ^ gamma ≤ (2 : ℝ) ^ gamma :=
    Real.rpow_le_rpow hb.le (by linarith) hg
  have h := mul_le_mul_of_nonneg_right hpow (decay_pos gamma x).le
  have hid : (1+‖x‖) ^ gamma * decay gamma x=1 := by
    unfold decay
    rw [← Real.rpow_add hb]
    simp only [add_neg_cancel, Real.rpow_zero]
  simpa only [hid] using h

private theorem bare_power_le_decay {N : ℕ} {gamma : ℝ} (hg : 0 ≤ gamma)
    (x : Space N) (hx : 1 ≤ ‖x‖) :
    ‖x‖ ^ (-gamma) ≤ (2 : ℝ) ^ gamma * decay gamma x := by
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have hb : 0 < (1 : ℝ)+‖x‖ := by positivity
  have hpow : (2*‖x‖) ^ (-gamma) ≤ (1+‖x‖) ^ (-gamma) :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) (neg_nonpos.mpr hg)
  have h : (2 : ℝ) ^ gamma*(2*‖x‖) ^ (-gamma) ≤
      (2 : ℝ) ^ gamma*(1+‖x‖) ^ (-gamma) :=
    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) gamma)
  have hid : (2 : ℝ) ^ gamma * (2*‖x‖) ^ (-gamma)=‖x‖ ^ (-gamma) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, ← mul_assoc,
      ← Real.rpow_add two_pos]
    simp only [add_neg_cancel, Real.rpow_zero, one_mul]
  simpa only [hid, decay] using h

/-- The fixed moment p*2N/(N+2) is strictly between 2 and q. It supplies
lambda=(N+2)/2 outside the unit ball; the paid uniform cap covers the core. -/
theorem exists_original_ground_initial_density_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 2 ∧
      2+epsilon < firstDensityExponent N ∧
      (p/(2-p)-1)*(firstDensityExponent N-(2+epsilon)) > 2+epsilon ∧
      UniformDensityDecay N p q epsilon (firstDensityExponent N) := by
  have ha2 := newton_admissible hN hpLower hq
  have hN1 : 1 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hN2 : 0 < (N : ℝ)+2 := by linarith
  have hp0 : 0 < p := ha2.p_pos
  let lam : ℝ := firstDensityExponent N
  let k : ℝ := p/(2-p)
  obtain ⟨hk, hkm⟩ := NewtonSubcriticalTailInputs.sourceDensityExponent_subcritical_bounds
    ha2 hN rfl hpUpper
  change 1 < k at hk
  change (N : ℝ)+2 < ((N : ℝ)-2)*k at hkm
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hlam2 : 2 < lam := by dsimp only [lam, firstDensityExponent]; linarith
  have hlam0 : 0 < lam := (by norm_num : (0 : ℝ) < 2).trans hlam2
  have hlamN : lam < (N : ℝ) := by dsimp only [lam, firstDensityExponent]; linarith
  let gap : ℝ := (k-1)*(lam-2)-2
  have hgap : 0 < gap := by
    dsimp only [gap, lam, firstDensityExponent]
    nlinarith
  obtain ⟨epsilonC, CV, Crho, hepsilonC, hCV, hCrho, hcap⟩ :=
    exists_original_ground_uniform_sup_window hN hpLower hpUpper hq
  obtain ⟨epsilonM, lower, U, hepsilonM, hlower, hU, hcommon⟩ :=
    exists_ground_moment_bounds_window hN hpLower hpUpper hq
  let E : ℝ := min epsilonC (min epsilonM (min 1 (min (lam-2) (gap/k))))
  have hE : 0 < E := lt_min hepsilonC
    (lt_min hepsilonM (lt_min zero_lt_one (lt_min (sub_pos.mpr hlam2) (div_pos hgap hk0))))
  let epsilon : ℝ := E/2
  have hepsilon : 0 < epsilon := half_pos hE
  have hepsE : epsilon < E := by dsimp only [epsilon]; linarith
  have hepsC : epsilon < epsilonC := hepsE.trans_le (min_le_left _ _)
  have hepsM : epsilon < epsilonM := hepsE.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have heps1 : epsilon < 1 := hepsE.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hepsLam : epsilon < lam-2 := hepsE.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hepsGap : epsilon < gap/k := hepsE.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hkgap : epsilon*k < gap := (lt_div_iff₀ hk0).1 hepsGap
  have hgrowth : (k-1)*(lam-(2+epsilon)) > 2+epsilon := by
    dsimp only [gap] at hkgap
    nlinarith
  let s : ℝ := 2*(N : ℝ)*p/((N : ℝ)+2)
  have hNp : (N : ℝ)+2 < p*(N : ℝ) := by
    simpa only [nearParameters] using (div_lt_iff₀ hN0).1 ha2.2.2.2.1
  have hs2 : 2 < s := by
    dsimp only [s]
    apply (lt_div_iff₀ hN2).2
    nlinarith
  have hs0 : 0 < s := (by norm_num : (0 : ℝ) < 2).trans hs2
  have hsq : s < q := hq
  have heNp : (N : ℝ)*(p/s)=lam := by
    dsimp only [s, lam, firstDensityExponent]
    field_simp [hN0.ne', hp0.ne', hN2.ne'] <;> ring
  let D : ℝ := (2*U) ^ (p/s)*AlphaZero.unitVolume N ^ (-(p/s))
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (AlphaZero.unitVolume_pos N).le _)
  let M : ℝ := (Crho+D)*(2 : ℝ) ^ lam
  have hM : 0 ≤ M := mul_nonneg (add_nonneg hCrho hD) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨epsilon, hepsilon, heps1.trans (by norm_num),
    by change 2+epsilon < lam; linarith, hgrowth, M, hM, ?_⟩
  intro alpha halpha
  have hsmallC : |alpha-2| < epsilonC := halpha.trans hepsC
  have hsmallM : |alpha-2| < epsilonM := halpha.trans hepsM
  have had := (hcap alpha hsmallC).1
  refine ⟨had, ?_⟩
  intro u hu w
  have huad : AdmissibleFunction (nearParameters N p q alpha) u := hu.isPohozaevCompetitor.1
  have hmass := ((hcommon alpha hsmallM).2 u hu).2.1
  have hlocal := ((hcommon alpha hsmallM).2 u hu).2.2.2.1
  have hu2 : MemLp u 2 (lebesgue N) := hu.isPohozaevCompetitor.1.1
  have huq : MemLp u (ENNReal.ofReal q) (lebesgue N) := hu.isPohozaevCompetitor.1.2
  have hmoment : localLq s u ≤ 2*U :=
    (intermediate_power_le hu2 huq hs2.le hsq.le).trans (by linarith)
  have hu2r : MemLp u (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2
  have hus : MemLp u (ENNReal.ofReal s) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hs2.le hsq.le hu2r huq
  have hcore := ((hcap alpha hsmallC).2 u hu).2
  filter_upwards [hcore, w.ae_eq] with x hxcore hxrep
  by_cases hx : ‖x‖ ≤ 1
  · have hlower := core_decay_lower hlam0.le x hx
    have h := mul_le_mul_of_nonneg_left hlower (add_nonneg hCrho hD)
    calc
      ‖absPow p u x‖ ≤ Crho := hxcore
      _ ≤ Crho+D := le_add_of_nonneg_right hD
      _ ≤ (Crho+D)*((2 : ℝ) ^ lam*decay lam x) := by simpa only [mul_one] using h
      _ = M*decay lam x := by dsimp only [M]; ring
  · have hx1 : 1 ≤ ‖x‖ := (lt_of_not_ge hx).le
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    have hrad := radial_le_momentEnvelope hN1 hs0 hxpos hus w hmoment
    have hpower := Real.rpow_le_rpow (w.nonnegative _ hxpos) hrad hp0.le
    have hEnv : momentEnvelope N s (2*U) ‖x‖ ^ p=D*‖x‖ ^ (-lam) := by
      rw [momentEnvelope_power (by positivity : (0 : ℝ) ≤ 2*U) hxpos]
      change D*‖x‖ ^ (-(N : ℝ)*(p/s))=D*‖x‖ ^ (-lam)
      have hexp : -(N : ℝ)*(p/s)=-lam := by nlinarith [heNp]
      rw [hexp]
    have htail : ‖absPow p u x‖ ≤ D*‖x‖ ^ (-lam) := by
      simpa only [absPow, hxrep, Real.norm_eq_abs,
        abs_of_nonneg (w.nonnegative _ hxpos),
        abs_of_nonneg (Real.rpow_nonneg (w.nonnegative _ hxpos) _), hEnv] using hpower
    have hcompare := mul_le_mul_of_nonneg_left (bare_power_le_decay hlam0.le x hx1) hD
    calc
      ‖absPow p u x‖ ≤ D*‖x‖ ^ (-lam) := htail
      _ ≤ D*((2 : ℝ) ^ lam*decay lam x) := hcompare
      _ ≤ (Crho+D)*((2 : ℝ) ^ lam*decay lam x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCrho)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (decay_pos lam x).le)
      _ = M*decay lam x := (mul_assoc (Crho+D) ((2 : ℝ) ^ lam) (decay lam x)).symm

theorem exists_original_ground_initial_potential_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    ∃ epsilon nu : ℝ, 0 < epsilon ∧ epsilon < 2 ∧
      2+epsilon < (N : ℝ) ∧ 0 < nu ∧
      (p/(2-p)-1)*nu > 2+epsilon ∧
      UniformPotentialDecay N p q epsilon nu := by
  obtain ⟨epsilon, hepsilon, hepsilon2, hepsLam, hmargin, M, hM, hinput⟩ :=
    exists_original_ground_initial_density_window hN hpLower hpUpper hq
  let lam : ℝ := firstDensityExponent N
  let a : ℝ := 2-epsilon
  let b : ℝ := 2+epsilon
  have ha : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlamN : lam < (N : ℝ) := by dsimp only [lam, firstDensityExponent]; linarith
  have hbLam : b < lam := hepsLam
  obtain ⟨C, hC, hrow⟩ := densityPotential_uniform_subcritical_decay (by omega : 1 ≤ N)
    ha hab hbLam hlamN
  refine ⟨epsilon, lam-b, hepsilon, hepsilon2, hbLam.trans hlamN,
    sub_pos.mpr hbLam, hmargin, M*C, mul_nonneg hM hC, ?_⟩
  intro alpha halpha
  have had := (hinput alpha halpha).1
  have haI : alpha ∈ Icc a b := by
    obtain ⟨hl, hr⟩ := abs_lt.mp halpha
    dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  refine ⟨had, ?_⟩
  intro u hu w x
  have hrho : AEStronglyMeasurable (absPow p u) (lebesgue N) :=
    (hu.isSolution.density_integrable had).aestronglyMeasurable
  have hbnd := (hrow alpha haI M hM (absPow p u) hrho ((hinput alpha halpha).2 u hu w) x).2
  have hV : |potential (nearParameters N p q alpha) u x| ≤ M*C*(1+‖x‖) ^ (alpha-lam) := by
    rw [potential_eq_densityPotential, ← Real.norm_eq_abs]
    exact hbnd
  have he : (1+‖x‖) ^ (alpha-lam) ≤ decay (lam-b) x :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (by linarith [haI.2])
  exact hV.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hM hC))

/-- The actual fixed-coefficient equation, rather than an inverse/family
premise, transports every common potential envelope to its density power. -/
theorem uniform_densityDecay_of_potentialDecay {N : ℕ} {p q epsilon nu : ℝ}
    (hp : 1 < p) (hp2 : p < 2)
    (hpot : UniformPotentialDecay N p q epsilon nu) :
    UniformDensityDecay N p q epsilon (p/(2-p)*nu) := by
  obtain ⟨C, hC, hinput⟩ := hpot
  let k : ℝ := p/(2-p)
  have hk0 : 0 < k := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp2)
  refine ⟨C ^ k, Real.rpow_nonneg hC _, ?_⟩
  intro alpha halpha
  have had := (hinput alpha halpha).1
  refine ⟨had, ?_⟩
  intro u hu w
  have heq := solution_density_le_potential_power_ae had hu.isSolution hp2
  change ∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤
    potential (nearParameters N p q alpha) u x ^ k at heq
  filter_upwards [heq] with x hx
  have hbnd : potential (nearParameters N p q alpha) u x ≤ C*decay nu x :=
    (le_abs_self _).trans ((hinput alpha halpha).2 u hu w x)
  calc
    ‖absPow p u x‖ ≤ potential (nearParameters N p q alpha) u x ^ k := hx
    _ ≤ (C*decay nu x) ^ k :=
      Real.rpow_le_rpow (hu.isSolution.potential_pos had x).le hbnd hk0.le
    _ = C ^ k*decay (k*nu) x := by
      rw [Real.mul_rpow hC (decay_pos nu x).le]
      unfold decay
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1+‖x‖)]
      congr 1
      ring

private theorem log_le_small_power {N : ℕ} {eta : ℝ} (heta : 0 < eta)
    (x : Space N) :
    Real.log (2+‖x‖) ≤ ((2 : ℝ) ^ eta/eta)*(1+‖x‖) ^ eta := by
  have hx0 : (0 : ℝ) ≤ 2+‖x‖ := by positivity
  have hpow : (2+‖x‖) ^ eta ≤ (2*(1+‖x‖)) ^ eta :=
    Real.rpow_le_rpow hx0 (by linarith [norm_nonneg x]) heta.le
  calc
    Real.log (2+‖x‖) ≤ (2+‖x‖) ^ eta/eta := Real.log_le_rpow_div hx0 heta
    _ ≤ (2*(1+‖x‖)) ^ eta/eta := div_le_div_of_nonneg_right hpow heta.le
    _ = ((2 : ℝ) ^ eta/eta)*(1+‖x‖) ^ eta := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 1+‖x‖)]
      ring

/-- Both gamma<N and gamma=N are paid by the checked literal convolution
rates. The latter retains log(2+|x|) before the positive eta loss. -/
theorem uniform_potentialDecay_step {N : ℕ} (hN : 1 ≤ N)
    {p q epsilon nu eta : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hepsilon : 0 < epsilon) (hepsilon2 : epsilon < 2)
    (hepsilonN : 2+epsilon < (N : ℝ)) (heta : 0 < eta)
    (hgamma : 2+epsilon < p/(2-p)*nu)
    (hgammaN : p/(2-p)*nu ≤ (N : ℝ))
    (hpot : UniformPotentialDecay N p q epsilon nu) :
    UniformPotentialDecay N p q epsilon (p/(2-p)*nu-(2+epsilon)-eta) := by
  let gamma : ℝ := p/(2-p)*nu
  let a : ℝ := 2-epsilon
  let b : ℝ := 2+epsilon
  have ha : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have halphaI : ∀ alpha : ℝ, |alpha-2| < epsilon → alpha ∈ Icc a b := by
    intro alpha halpha
    obtain ⟨hl, hr⟩ := abs_lt.mp halpha
    dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨M, hM, hinput⟩ := uniform_densityDecay_of_potentialDecay hp hp2 hpot
  change ∀ alpha : ℝ, |alpha-2| < epsilon →
    (nearParameters N p q alpha).IsAdmissible ∧
    ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
      WeakRadialWitness u → ∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ M*decay gamma x at hinput
  change UniformPotentialDecay N p q epsilon (gamma-b-eta)
  by_cases hgn : gamma < (N : ℝ)
  · obtain ⟨C, hC, hrow⟩ := densityPotential_uniform_subcritical_decay hN ha hab hgamma hgn
    refine ⟨M*C, mul_nonneg hM hC, ?_⟩
    intro alpha halpha
    have had := (hinput alpha halpha).1
    refine ⟨had, ?_⟩
    intro u hu w x
    have hrho : AEStronglyMeasurable (absPow p u) (lebesgue N) :=
      (hu.isSolution.density_integrable had).aestronglyMeasurable
    have hV : |potential (nearParameters N p q alpha) u x| ≤
        M*C*(1+‖x‖) ^ (alpha-gamma) := by
      rw [potential_eq_densityPotential, ← Real.norm_eq_abs]
      exact (hrow alpha (halphaI alpha halpha) M hM (absPow p u) hrho
        ((hinput alpha halpha).2 u hu w) x).2
    have hpow : (1+‖x‖) ^ (alpha-gamma) ≤ decay (gamma-b-eta) x :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x])
        (by have hx := (halphaI alpha halpha).2; linarith)
    exact hV.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hM hC))
  · have hgeq : gamma=(N : ℝ) := le_antisymm hgammaN (le_of_not_gt hgn)
    obtain ⟨C, hC, hrow⟩ := densityPotential_uniform_log_decay hN ha hepsilonN
    let H : ℝ := (2 : ℝ) ^ eta/eta
    have hH : 0 ≤ H := div_nonneg (Real.rpow_nonneg (by norm_num) _) heta.le
    refine ⟨M*C*H, mul_nonneg (mul_nonneg hM hC) hH, ?_⟩
    intro alpha halpha
    have had := (hinput alpha halpha).1
    refine ⟨had, ?_⟩
    intro u hu w x
    have hrho : AEStronglyMeasurable (absPow p u) (lebesgue N) :=
      (hu.isSolution.density_integrable had).aestronglyMeasurable
    have hb : ∀ᵐ y ∂lebesgue N, ‖absPow p u y‖ ≤ M*decay (N : ℝ) y := by
      simpa only [hgeq] using (hinput alpha halpha).2 u hu w
    have hV : |potential (nearParameters N p q alpha) u x| ≤
        M*C*(1+‖x‖) ^ (alpha-(N : ℝ))*Real.log (2+‖x‖) := by
      rw [potential_eq_densityPotential, ← Real.norm_eq_abs]
      exact (hrow alpha (halphaI alpha halpha) M hM (absPow p u) hrho hb x).2
    have hprod : M*C*(1+‖x‖) ^ (alpha-(N : ℝ))*Real.log (2+‖x‖) ≤
        M*C*(1+‖x‖) ^ (alpha-(N : ℝ))*(H*(1+‖x‖) ^ eta) :=
      mul_le_mul_of_nonneg_left (log_le_small_power heta x)
        (mul_nonneg (mul_nonneg hM hC)
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1+‖x‖) (alpha-(N : ℝ))))
    have hjoin : M*C*(1+‖x‖) ^ (alpha-(N : ℝ))*(H*(1+‖x‖) ^ eta) =
        M*C*H*(1+‖x‖) ^ (alpha-(N : ℝ)+eta) := by
      rw [Real.rpow_add (by positivity : (0 : ℝ) < 1+‖x‖)]
      ring
    have hpow : (1+‖x‖) ^ (alpha-(N : ℝ)+eta) ≤ decay (gamma-b-eta) x :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x])
        (by have hx := (halphaI alpha halpha).2; rw [hgeq]; linarith)
    calc
      |potential (nearParameters N p q alpha) u x| ≤
          M*C*(1+‖x‖) ^ (alpha-(N : ℝ))*Real.log (2+‖x‖) := hV
      _ ≤ M*C*(1+‖x‖) ^ (alpha-(N : ℝ))*(H*(1+‖x‖) ^ eta) := hprod
      _ = M*C*H*(1+‖x‖) ^ (alpha-(N : ℝ)+eta) := hjoin
      _ ≤ M*C*H*decay (gamma-b-eta) x :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hM hC) hH)

/-- The fixed strict margin gives one positive increment. If the actual
common density exponents never crossed N, induction would construct
arbitrarily large common potential exponents, contradicting that bound. -/
theorem exists_uniform_supercritical_density_of_initial {N : ℕ} (hN : 1 ≤ N)
    {p q epsilon nu : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hepsilon : 0 < epsilon) (hepsilon2 : epsilon < 2)
    (hepsilonN : 2+epsilon < (N : ℝ)) (hnu : 0 < nu)
    (hmargin : (p/(2-p)-1)*nu > 2+epsilon)
    (hpot : UniformPotentialDecay N p q epsilon nu) :
    ∃ gamma : ℝ, (N : ℝ) < gamma ∧ UniformDensityDecay N p q epsilon gamma := by
  let k : ℝ := p/(2-p)
  let b : ℝ := 2+epsilon
  have hk : 1 < k := by
    dsimp only [k]
    apply (lt_div_iff₀ (sub_pos.mpr hp2)).2
    linarith
  have hk0 : 0 < k := zero_lt_one.trans hk
  let gap : ℝ := (k-1)*nu-b
  let eta : ℝ := gap/4
  let delta : ℝ := gap/2
  have hgap : 0 < gap := sub_pos.mpr hmargin
  have heta : 0 < eta := div_pos hgap (by norm_num)
  have hdelta : 0 < delta := half_pos hgap
  by_contra h
  have hbound : ∀ v : ℝ, UniformPotentialDecay N p q epsilon v → k*v ≤ (N : ℝ) := by
    intro v hPv
    by_contra hv
    exact h ⟨k*v, lt_of_not_ge hv, uniform_densityDecay_of_potentialDecay hp hp2 hPv⟩
  have hgain (v : ℝ) (hv : nu ≤ v) (hPv : UniformPotentialDecay N p q epsilon v) :
      ∃ vnew : ℝ, v+delta ≤ vnew ∧ UniformPotentialDecay N p q epsilon vnew := by
    have hmono : (k-1)*nu ≤ (k-1)*v := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hk.le)
    have hv0 : 0 < v := hnu.trans_le hv
    have hgam : b < k*v := by
      have hm : b < (k-1)*nu := hmargin
      nlinarith
    refine ⟨k*v-b-eta, ?_, ?_⟩
    · dsimp only [delta, eta, gap]
      nlinarith
    · exact uniform_potentialDecay_step hN hp hp2 hepsilon hepsilon2 hepsilonN
        heta hgam (hbound v hPv) hPv
  have hseq : ∀ n : ℕ, ∃ v : ℝ, nu+(n : ℝ)*delta ≤ v ∧
      UniformPotentialDecay N p q epsilon v := by
    intro n
    induction n with
    | zero => exact ⟨nu, by simp, hpot⟩
    | succ n ih =>
      obtain ⟨v, hv, hPv⟩ := ih
      have hnuV : nu ≤ v := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      obtain ⟨vnew, hinc, hPnew⟩ := hgain v hnuV hPv
      refine ⟨vnew, ?_, hPnew⟩
      push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((N : ℝ)/k-nu)/delta)
  obtain ⟨v, hv, hPv⟩ := hseq n
  have hlarge : (N : ℝ)/k-nu < (n : ℝ)*delta := (div_lt_iff₀ hdelta).1 hn
  have hsmall : v ≤ (N : ℝ)/k := (le_div_iff₀ hk0).2 (by simpa only [mul_comm] using hbound v hPv)
  linarith

/-- This is the actual original centered all-ground Section7 output:
one common integrable density envelope, its genuine L1 bound and the
literal alpha-N potential decay for every original own-P ground. -/
theorem exists_original_ground_uniform_density_and_kernel_decay_window
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N)
    (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    ∃ epsilon Mrho MV gamma : ℝ, 0 < epsilon ∧ epsilon < 2 ∧
      2+epsilon < (N : ℝ) ∧ 0 ≤ Mrho ∧ 0 ≤ MV ∧ (N : ℝ) < gamma ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          WeakRadialWitness u →
          (∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ Mrho*decay gamma x) ∧
          Integrable (absPow p u) (lebesgue N) ∧
          (∫ x, ‖absPow p u x‖ ∂lebesgue N) ≤ Mrho*decayMass N gamma ∧
          ∀ x : Space N,
            |potential (nearParameters N p q alpha) u x| ≤
              MV*(1+‖x‖) ^ (alpha-(N : ℝ)) := by
  obtain ⟨epsilon, nu, hepsilon, hepsilon2, hepsilonN, hnu, hmargin, hpot⟩ :=
    exists_original_ground_initial_potential_window hN hpLower hpUpper hq
  have hp : 1 < p := (newton_admissible hN hpLower hq).p_gt_one
  have hN1 : 1 ≤ N := by omega
  obtain ⟨gamma, hgamma, Mrho, hMrho, hinput⟩ := exists_uniform_supercritical_density_of_initial
    hN1 hp hpUpper hepsilon hepsilon2 hepsilonN hnu hmargin hpot
  let a : ℝ := 2-epsilon
  let b : ℝ := 2+epsilon
  have ha : 0 < a := by dsimp only [a]; linarith
  obtain ⟨C, hC, hrow⟩ := densityPotential_uniform_supercritical_decay_ae hN1 ha hepsilonN hgamma
  refine ⟨epsilon, Mrho, Mrho*C, gamma, hepsilon, hepsilon2, hepsilonN,
    hMrho, mul_nonneg hMrho hC, hgamma, ?_⟩
  intro alpha halpha
  have had := (hinput alpha halpha).1
  have haI : alpha ∈ Icc a b := by
    obtain ⟨hl, hr⟩ := abs_lt.mp halpha
    dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  refine ⟨had, ?_⟩
  intro u hu w
  have hb := (hinput alpha halpha).2 u hu w
  have hi : Integrable (absPow p u) (lebesgue N) := hu.isSolution.density_integrable had
  have hL1 : (∫ x, ‖absPow p u x‖ ∂lebesgue N) ≤ Mrho*decayMass N gamma := by
    calc
      _ ≤ ∫ x, Mrho*decay gamma x ∂lebesgue N :=
        integral_mono_ae hi.norm ((decay_integrable hN1 hgamma).const_mul Mrho) hb
      _ = Mrho*decayMass N gamma := by simp only [decayMass, integral_const_mul]
  refine ⟨hb, hi, hL1, ?_⟩
  intro x
  rw [potential_eq_densityPotential, ← Real.norm_eq_abs]
  exact (hrow alpha haI Mrho hMrho (absPow p u) hi.aestronglyMeasurable hb x).2

end TfcTf000.NearNewtonGroundDecay
end
end


section

/-!
# Actual original strong-density and weighted-potential convergence

F043 / TF008, all-ground-state-compactness Section8 and the AE equation
part of (9.1). The original consumer pays both the common integrable density
envelope and the all-point potential tails. The same arbitrary-ground
subsequence works before every fixed weaker weight. Literal Gamma kernels,
null-origin representatives and the full original equation are retained.
Newton minimum, identification and final all-ground capture remain separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.NearNewtonPotentialConvergence
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments TfcTf000.RadialBoundary
  TfcTf000.NearNewtonRieszDecay TfcTf000.PotentialRegularity TfcTf000.SmallSetInteraction
  TfcTf000.AlphaZero

private theorem ae_eventually_of_eventually_ae {N : ℕ}
    {P : ℕ → Space N → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, P n x) :
    ∀ᵐ x ∂lebesgue N, ∀ᶠ n in atTop, P n x := by
  classical
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp h
  have hall : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ, n0 ≤ n → P n x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : n0 ≤ n
    · exact (hn0 n hn).mono (fun x hx _ => hx)
    · exact Eventually.of_forall (fun _ hx => (hn hx).elim)
  filter_upwards [hall] with x hx
  exact eventually_atTop.mpr ⟨n0, fun n hn => hx n hn⟩

-- Exact private-body reuse from frozen NearNewtonPowerConvolution3,
-- including its unchanged N>=1 and interval endpoint scope.
private theorem coefficient_and_mass_bounds {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) :
    ∃ G K : ℝ, 0 ≤ G ∧ 0 ≤ K ∧ ∀ alpha ∈ Icc a b,
      rieszConstant N alpha ≤ G ∧ kernelMassOne N alpha ≤ K := by
  have hcont : ContinuousOn (rieszConstant N) (Icc a b) := by
    intro alpha halpha
    exact (rieszConstant_differentiableAt (ha.trans_le halpha.1)
      (halpha.2.trans_lt hbN)).continuousAt.continuousWithinAt
  obtain ⟨G0, hG0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let G : ℝ := max G0 0
  have hG : 0 ≤ G := le_max_right _ _
  let K : ℝ := G*sphereCoefficient N/a
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hG (sphereCoefficient_pos hN).le) ha.le
  refine ⟨G, K, hG, hK, ?_⟩
  intro alpha halpha
  have halpha0 : 0 < alpha := ha.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt hbN
  have hc : rieszConstant N alpha ≤ G :=
    (le_abs_self _).trans ((show |rieszConstant N alpha| ≤ G0 from
      (by simpa only [Real.norm_eq_abs] using hG0 alpha halpha)).trans (le_max_left _ _))
  have heq : kernelMassOne N alpha = rieszConstant N alpha*sphereCoefficient N/alpha := by
    calc
      _ = ∫ z, rieszNearKernel N alpha z ∂lebesgue N := by
        rw [rieszNearKernel, integral_indicator measurableSet_ball]
        rfl
      _ = kernelMassFactor N alpha := rieszNear_integral hN halpha0 halphaN
      _ = _ := kernelMassFactor_eq_rieszConstant hN halpha0
  refine ⟨hc, ?_⟩
  rw [heq]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sphereCoefficient_pos hN).le) halpha0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hG (sphereCoefficient_pos hN).le) ha halpha.1)

private theorem clippedKernel_parameter_bound {N : ℕ} (hN : 1 ≤ N)
    {a c e b delta : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) (hdelta : 0 < delta) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ alpha ∈ Icc c e, ∀ beta ∈ Icc c e,
      ∀ z : Space N,
        ‖clippedKernel N alpha delta z - clippedKernel N beta delta z‖ ≤
          L * |alpha-beta| := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have haN : a < (N : ℝ) := (hac.trans_le hce).trans (heb.trans hbN)
  have hb : 0 < b := (ha.trans hac).trans_le (hce.trans heb.le)
  obtain ⟨A, hA, hkernel⟩ :=
    NearNewtonRieszParameter.rieszKernel_parameter_lipschitz ha hac hce heb hbN
  let B : ℝ := rieszConstant N a*delta^(a-(N : ℝ)) +
    rieszConstant N b*delta^(b-(N : ℝ))
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (rieszConstant_pos ha haN).le (Real.rpow_nonneg hdelta.le _))
    (mul_nonneg (rieszConstant_pos hb hbN).le (Real.rpow_nonneg hdelta.le _))
  refine ⟨A*B, mul_nonneg hA hB, ?_⟩
  intro alpha halpha beta hbeta z
  obtain ⟨z', hz'⟩ := exists_norm_eq (Space N)
    (hdelta.le.trans (le_max_left delta ‖z‖))
  have hz'0 : z' ≠ 0 := norm_pos_iff.mp (by rw [hz']; exact hdelta.trans_le (le_max_left _ _))
  have hrep (t : ℝ) : rieszKernel N t z' = clippedKernel N t delta z := by
    rw [rieszKernel_eq_of_ne_zero N t hz'0, hz']
    rfl
  have hnear : rieszKernel N a z' ≤ rieszConstant N a*delta^(a-(N : ℝ)) := by
    rw [rieszKernel_eq_of_ne_zero N a hz'0, hz']
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hdelta (le_max_left _ _) (sub_nonpos.mpr haN.le))
      (rieszConstant_pos ha haN).le
  have hfar : rieszKernel N b z' ≤ rieszConstant N b*delta^(b-(N : ℝ)) := by
    rw [rieszKernel_eq_of_ne_zero N b hz'0, hz']
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hdelta (le_max_left _ _) (sub_nonpos.mpr hbN.le))
      (rieszConstant_pos hb hbN).le
  rw [Real.norm_eq_abs, ← hrep alpha, ← hrep beta]
  calc
    _ ≤ A*|alpha-beta| *(rieszKernel N a z'+rieszKernel N b z') :=
      hkernel alpha halpha beta hbeta z'
    _ ≤ A*|alpha-beta| *B := mul_le_mul_of_nonneg_left (add_le_add hnear hfar)
      (mul_nonneg hA (abs_nonneg _))
    _ = (A*B)*|alpha-beta| := by ring

private theorem clippedPotential_density_error {N : ℕ} {alpha delta B : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hdelta : 0 < delta)
    {rho v : Profile N} (hrho : Integrable rho (lebesgue N))
    (hv : Integrable v (lebesgue N))
    (hB : ∀ z : Space N, ‖clippedKernel N alpha delta z‖ ≤ B)
    (x : Space N) :
    ‖clippedPotential N alpha delta rho x - clippedPotential N alpha delta v x‖ ≤
      B * ∫ y, ‖rho y-v y‖ ∂lebesgue N := by
  have hri := clippedPotential_row_integrable ha haN hdelta hrho x
  have hvi := clippedPotential_row_integrable ha haN hdelta hv x
  have hid : clippedPotential N alpha delta rho x - clippedPotential N alpha delta v x =
      ∫ y, clippedKernel N alpha delta (x-y)*(rho y-v y) ∂lebesgue N := by
    calc
      _ = ∫ y, (clippedKernel N alpha delta (x-y)*rho y -
          clippedKernel N alpha delta (x-y)*v y) ∂lebesgue N := (integral_sub hri hvi).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun y => by ring))
  rw [hid]
  calc
    _ ≤ ∫ y, B*‖rho y-v y‖ ∂lebesgue N :=
      norm_integral_le_of_norm_le ((hrho.sub hv).norm.const_mul B)
        (Eventually.of_forall (fun y => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hB (x-y)) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

private theorem clippedPotential_parameter_error {N : ℕ}
    {alpha beta delta L : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hb : 0 < beta) (hbN : beta < (N : ℝ)) (hdelta : 0 < delta)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    (hL : ∀ z : Space N,
      ‖clippedKernel N alpha delta z - clippedKernel N beta delta z‖ ≤ L)
    (x : Space N) :
    ‖clippedPotential N alpha delta rho x - clippedPotential N beta delta rho x‖ ≤
      L * ∫ y, ‖rho y‖ ∂lebesgue N := by
  have hri := clippedPotential_row_integrable ha haN hdelta hrho x
  have hvi := clippedPotential_row_integrable hb hbN hdelta hrho x
  have hid : clippedPotential N alpha delta rho x - clippedPotential N beta delta rho x =
      ∫ y, (clippedKernel N alpha delta (x-y)-clippedKernel N beta delta (x-y))*rho y
        ∂lebesgue N := by
    calc
      _ = ∫ y, (clippedKernel N alpha delta (x-y)*rho y -
          clippedKernel N beta delta (x-y)*rho y) ∂lebesgue N := (integral_sub hri hvi).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun y => by ring))
  rw [hid]
  calc
    _ ≤ ∫ y, L*‖rho y‖ ∂lebesgue N := norm_integral_le_of_norm_le (hrho.norm.const_mul L)
      (Eventually.of_forall (fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hL (x-y)) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

private theorem density_measurable {N : ℕ} (p : ℝ) {u : Profile N}
    (hu : AEStronglyMeasurable u (lebesgue N)) :
    AEStronglyMeasurable (absPow p u) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |u x| ^ p) (lebesgue N)
  simpa only [Real.norm_eq_abs] using (hu.norm.aemeasurable.pow_const p).aestronglyMeasurable

private theorem density_pointwise_limit {N : ℕ} {p : ℝ} (hp : 0 < p)
    {u : ℕ → Profile N} {v : Profile N}
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow p (u n) x) atTop (𝓝 (absPow p v x)) := by
  filter_upwards [hpoint] with x hx
  exact hx.abs.rpow_const (Or.inr hp.le)

/-- An eventual common integrable envelope pays the strong L1 error. -/
theorem l1_error_tendsto_of_common_decay {N : ℕ} (hN : 1 ≤ N)
    {gamma M : ℝ} (hgamma : (N : ℝ) < gamma) (hM : 0 ≤ M)
    {rho : ℕ → Profile N} {v : Profile N}
    (hrho : ∀ n, AEStronglyMeasurable (rho n) (lebesgue N))
    (hv : AEStronglyMeasurable v (lebesgue N))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => rho n x) atTop (𝓝 (v x)))
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖rho n x‖ ≤ M * decay gamma x) :
    (∀ᵐ x ∂lebesgue N, ‖v x‖ ≤ M * decay gamma x) ∧
      Integrable v (lebesgue N) ∧
      Tendsto (fun n => ∫ x, ‖rho n x-v x‖ ∂lebesgue N)
        atTop (𝓝 (0 : ℝ)) := by
  have hvBound : ∀ᵐ x ∂lebesgue N, ‖v x‖ ≤ M*decay gamma x := by
    filter_upwards [hpoint, ae_eventually_of_eventually_ae hbound] with x hx hb
    exact le_of_tendsto hx.norm hb
  have henv := (decay_integrable hN hgamma).const_mul M
  have hvi : Integrable v (lebesgue N) := henv.mono' hv hvBound
  refine ⟨hvBound, hvi, ?_⟩
  have heMeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun x => ‖rho n x-v x‖) (lebesgue N) :=
    Eventually.of_forall (fun n => ((hrho n).sub hv).norm)
  have heBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖‖rho n x-v x‖‖ ≤ 2*M*decay gamma x := by
    filter_upwards [hbound] with n hn
    filter_upwards [hn, hvBound] with x hx hvx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri := norm_sub_le (rho n x) (v x)
    nlinarith only [htri, hx, hvx]
  have heLim : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => ‖rho n x-v x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)))).norm
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun x => 2*M*decay gamma x)
      heMeas heBound ((decay_integrable hN hgamma).const_mul (2*M)) heLim

/-- Uniform convergence of the actual Gamma potentials on the whole space. -/
theorem densityPotential_uniform_convergence {N : ℕ} (hN : 1 ≤ N)
    {a c e b alpha0 M : ℝ} (ha : 0 < a) (hac : a < c) (hce : c ≤ e)
    (heb : e < b) (hbN : b < (N : ℝ)) (halpha0 : alpha0 ∈ Icc c e)
    (hM : 0 ≤ M) {alpha : ℕ → ℝ} {rho : ℕ → Profile N} {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 alpha0))
    (hwindow : ∀ᶠ n in atTop, alpha n ∈ Icc c e)
    (hrho : ∀ n, Integrable (rho n) (lebesgue N))
    (hv : Integrable v (lebesgue N))
    (hrhoBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N, ‖rho n x‖ ≤ M)
    (hvBound : ∀ᵐ x ∂lebesgue N, ‖v x‖ ≤ M)
    (hL1 : Tendsto (fun n => ∫ x, ‖rho n x-v x‖ ∂lebesgue N)
      atTop (𝓝 (0 : ℝ))) :
    ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      |densityPotential N (alpha n) (rho n) x - densityPotential N alpha0 v x| < eta := by
  have hc : 0 < c := ha.trans hac
  have heN : e < (N : ℝ) := heb.trans hbN
  have ha0 : 0 < alpha0 := hc.trans_le halpha0.1
  have ha0N : alpha0 < (N : ℝ) := halpha0.2.trans_lt heN
  obtain ⟨G, K, hG, hK, hcoef⟩ := coefficient_and_mass_bounds hN hc heN
  intro eta heta
  have hecont : ContinuousAt (fun delta : ℝ => 2*M*K*delta^c) 0 :=
    ((Real.continuous_rpow_const hc.le).const_mul (2*M*K)).continuousAt
  obtain ⟨d0, hd0, hed0⟩ := Metric.continuousAt_iff.mp hecont (eta/2) (by linarith)
  let delta : ℝ := min (1/4) (d0/2)
  have hd : 0 < delta := lt_min (by norm_num) (by linarith)
  have hdHalf : delta ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hd1 : delta ≤ 1 := hdHalf.trans (by norm_num)
  have hdd0 : delta < d0 := (min_le_right _ _).trans_lt (by linarith)
  have hsmall : 2*M*K*delta^c < eta/2 := by
    have hnonneg : 0 ≤ 2*M*K*delta^c :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) hK) (Real.rpow_nonneg hd.le c)
    have hdist : dist delta (0 : ℝ) < d0 := by
      simpa only [dist_zero_right, Real.norm_of_nonneg hd.le] using hdd0
    simpa only [Real.zero_rpow hc.ne', mul_zero, dist_zero_right,
      Real.norm_of_nonneg hnonneg] using hed0 hdist
  obtain ⟨L, hL, hclip⟩ := clippedKernel_parameter_bound hN ha hac hce heb hbN hd
  let B : ℝ := G*delta^(c-(N : ℝ))
  have hB : 0 ≤ B := mul_nonneg hG (Real.rpow_nonneg hd.le _)
  have hBbound (t : ℝ) (ht : t ∈ Icc c e) (z : Space N) :
      ‖clippedKernel N t delta z‖ ≤ B := by
    have ht0 : 0 < t := hc.trans_le ht.1
    have htN : t < (N : ℝ) := ht.2.trans_lt heN
    calc
      _ ≤ rieszConstant N t*delta^(t-(N : ℝ)) := clippedKernel_norm_le ht0 htN hd z
      _ ≤ G*delta^(c-(N : ℝ)) := mul_le_mul (hcoef t ht).1
        (Real.rpow_le_rpow_of_exponent_ge hd hd1 (sub_le_sub_right ht.1 _))
        (Real.rpow_nonneg hd.le _) hG
  have hnear (t : ℝ) (ht : t ∈ Icc c e) {f : Profile N}
      (hfi : Integrable f (lebesgue N))
      (hfb : ∀ᵐ y ∂lebesgue N, ‖f y‖ ≤ M) (x : Space N) :
      ‖densityPotential N t f x-clippedPotential N t delta f x‖ ≤ M*K*delta^c := by
    have ht0 : 0 < t := hc.trans_le ht.1
    have htN : t < (N : ℝ) := ht.2.trans_lt heN
    have hlocal : ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x 1 → ‖f y‖ ≤ M :=
      hfb.mono (fun _ hy _ => hy)
    have herr := (densityPotential_clipped_error hN ht0 htN hfi (by norm_num : (0 : ℝ)<1)
      hM hlocal hd hdHalf (x := x) (by simp)).2
    calc
      _ ≤ M*delta^t*kernelMassOne N t := herr
      _ ≤ M*delta^c*K := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 ht.1) hM)
        (hcoef t ht).2 (kernelMassOne_nonneg ht0 htN)
        (mul_nonneg hM (Real.rpow_nonneg hd.le _))
      _ = M*K*delta^c := by ring
  have hFarLim : Tendsto (fun n => B*(∫ y, ‖rho n y-v y‖ ∂lebesgue N) +
      L*|alpha n-alpha0| *(∫ y, ‖v y‖ ∂lebesgue N)) atTop (𝓝 (0 : ℝ)) := by
    have hPar := ((halpha.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => alpha0) atTop (𝓝 alpha0))).abs.const_mul L).mul_const
      (∫ y, ‖v y‖ ∂lebesgue N)
    simpa only [sub_self, abs_zero, mul_zero, zero_mul, add_zero] using
      (hL1.const_mul B).add hPar
  have hFarSmall := hFarLim.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<eta/2))
  filter_upwards [hwindow, hrhoBound, hFarSmall] with n hn hcap hfar
  intro x
  have hn0 : 0 < alpha n := hc.trans_le hn.1
  have hnN : alpha n < (N : ℝ) := hn.2.trans_lt heN
  have hfirst := hnear (alpha n) hn (hrho n) hcap x
  have hlast := hnear alpha0 halpha0 hv hvBound x
  have hden := clippedPotential_density_error hn0 hnN hd (hrho n) hv
    (hBbound (alpha n) hn) x
  have hpar := clippedPotential_parameter_error hn0 hnN ha0 ha0N hd hv
    (hclip (alpha n) hn alpha0 halpha0) x
  let A0 : ℝ := densityPotential N (alpha n) (rho n) x
  let A1 : ℝ := clippedPotential N (alpha n) delta (rho n) x
  let A2 : ℝ := clippedPotential N (alpha n) delta v x
  let A3 : ℝ := clippedPotential N alpha0 delta v x
  let A4 : ℝ := densityPotential N alpha0 v x
  have htri : dist A0 A4 ≤ dist A0 A1 +
      (dist A1 A2 + (dist A2 A3 + dist A3 A4)) := by
    have h14 : dist A1 A4 ≤ dist A1 A2 + (dist A2 A3 + dist A3 A4) :=
      (dist_triangle A1 A2 A4).trans (add_le_add le_rfl (dist_triangle A2 A3 A4))
    exact (dist_triangle A0 A1 A4).trans (add_le_add le_rfl h14)
  have htri' : |A0-A4| ≤ ‖A0-A1‖+(‖A1-A2‖+(‖A2-A3‖+‖A4-A3‖)) := by
    have hlastSym : dist A3 A4 = ‖A4-A3‖ := by
      rw [dist_comm, dist_eq_norm]
    rw [hlastSym] at htri
    simpa only [dist_eq_norm, Real.norm_eq_abs] using htri
  change |A0-A4| < eta
  change ‖A0-A1‖ ≤ M*K*delta^c at hfirst
  change ‖A4-A3‖ ≤ M*K*delta^c at hlast
  change ‖A1-A2‖ ≤ B*(∫ y, ‖rho n y-v y‖ ∂lebesgue N) at hden
  change ‖A2-A3‖ ≤ L*|alpha n-alpha0| *(∫ y, ‖v y‖ ∂lebesgue N) at hpar
  nlinarith only [htri', hfirst, hlast, hden, hpar, hsmall, hfar]

/-- Common vanishing tails upgrade all-point uniform convergence. -/
theorem weighted_uniform_convergence_of_power_tails {N : ℕ}
    {sigma d M : ℝ} (hsigma : 0 ≤ sigma) (hsd : sigma < d) (hM : 0 ≤ M)
    {V : ℕ → Profile N} {W : Profile N}
    (hV : ∀ᶠ n in atTop, ∀ x : Space N, |V n x| ≤ M * decay d x)
    (hW : ∀ x : Space N, |W x| ≤ M * decay d x)
    (hlim : ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N, |V n x-W x| < eta) :
    ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      NearNewtonSpace.weight sigma x * |V n x-W x| < eta := by
  intro eta heta
  have hpower : Tendsto (fun r : ℝ => r^(sigma-d)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hsd))
  have hshift : Tendsto (fun r : ℝ => 1+r) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have htail : Tendsto (fun r : ℝ => 2*M*(1+r)^(sigma-d)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, mul_zero] using (hpower.comp hshift).const_mul (2*M)
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp
    (htail.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<eta/2)))
  let R : ℝ := max R0 1
  have hR : 1 ≤ R := le_max_right _ _
  have htailR : 2*M*(1+R)^(sigma-d) < eta/2 := hR0 R (le_max_left _ _)
  let B : ℝ := (1+R)^sigma
  have hBp : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hsmall : 0 < eta/(2*B) := div_pos heta (by positivity)
  filter_upwards [hV, hlim (eta/(2*B)) hsmall] with n hn hinside
  intro x
  have hbase : 0 < (1 : ℝ)+‖x‖ := by positivity
  by_cases hx : ‖x‖ ≤ R
  · have hw : NearNewtonSpace.weight sigma x ≤ B :=
      Real.rpow_le_rpow (by positivity) (by linarith) hsigma
    calc
      _ ≤ B*|V n x-W x| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      _ < B*(eta/(2*B)) := mul_lt_mul_of_pos_left (hinside x) hBp
      _ = eta/2 := by field_simp [hBp.ne'] <;> ring
      _ < eta := by linarith
  · have hRx : R ≤ ‖x‖ := le_of_not_ge hx
    have hnorm : |V n x-W x| ≤ 2*M*decay d x := by
      have ht : |V n x-W x| ≤ |V n x|+|W x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (V n x) (W x)
      nlinarith only [ht, hn x, hW x]
    calc
      _ ≤ NearNewtonSpace.weight sigma x*(2*M*decay d x) :=
        mul_le_mul_of_nonneg_left hnorm (NearNewtonSpace.weight_pos sigma x).le
      _ = 2*M*(1+‖x‖)^(sigma-d) := by
        unfold NearNewtonSpace.weight decay
        rw [mul_left_comm, ← Real.rpow_add hbase]
        ring
      _ ≤ 2*M*(1+R)^(sigma-d) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (sub_nonpos.mpr hsd.le))
        (mul_nonneg (by norm_num) hM)
      _ < eta/2 := htailR
      _ < eta := by linarith

/-- The same original subsequence pays the actual Newton solution and every weaker weight. -/
theorem original_ground_potential_convergence_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v,
        IsSolution (nearParameters N p q 2) v ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        massL2 v = commonMass N p q 2 ∧ localLq q v = commonLocal N p q 2 ∧
        interaction (nearParameters N p q 2) v = commonInteraction N p q 2 ∧
        Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => localLq q (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal q) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Integrable (absPow p v) (lebesgue N) ∧
        Tendsto (fun n => ∫ x, ‖absPow p (u (sigma n)) x-absPow p v x‖ ∂lebesgue N)
          atTop (𝓝 (0 : ℝ)) ∧
        (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
          |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
            potential (nearParameters N p q 2) v x| < eta) ∧
        (∃ MV : ℝ, 0 ≤ MV ∧ ∀ x : Space N,
          |potential (nearParameters N p q 2) v x| ≤ MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ))) ∧
        (∀ s : ℝ, 0 ≤ s → s < (N : ℝ)-2 →
          NearNewtonSpace.PhysicalClass s (potential (nearParameters N p q 2) v) ∧
          ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
            NearNewtonSpace.weight s x *
              |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
                potential (nearParameters N p q 2) v x| < eta) := by
  have hp0 := newton_admissible hN hpLower hq
  have hp : 0 < p := hp0.p_pos
  have hp1 : 1 < p := hp0.p_gt_one
  have hq1 : 1 < q := (by norm_num : (1 : ℝ)<2).trans hp0.q_gt_two
  have hN1 : 1 ≤ N := by omega
  obtain ⟨sigma, hsigma, v, wv, hvnn, hvnz, hvmeas, hpoint, hvad,
    hA, hB, hD, herr2, herrq, hLp2, hLpq⟩ :=
    NearNewtonNoLoss.original_ground_no_loss_subsequence hN hpLower hpUpper hq halpha hu w
  have haSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  have hAbs : Tendsto (fun n => |alpha (sigma n)-2|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero] using (haSub.sub (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 (2 : ℝ)))).abs
  obtain ⟨epsilon, Mrho, MV, gamma, hepsilon, hepsilon2, hepsilonN,
    hMrho, hMV, hgamma, hfamily⟩ :=
    NearNewtonGroundDecay.exists_original_ground_uniform_density_and_kernel_decay_window
      hN hpLower hpUpper hq
  have hgamma0 : 0 ≤ gamma := (by positivity : (0 : ℝ)≤N).trans hgamma.le
  have hwindow : ∀ᶠ n in atTop, |alpha (sigma n)-2| < epsilon/2 :=
    hAbs.eventually (gt_mem_nhds (half_pos hepsilon))
  have hrhoBound : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ Mrho*decay gamma x := by
    filter_upwards [hwindow] with n hn
    have hn' : |alpha (sigma n)-2| < epsilon := hn.trans (by linarith)
    exact ((hfamily (alpha (sigma n)) hn').2 (u (sigma n)) (hu (sigma n)) (w (sigma n))).1
  have htail : ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x| ≤
        MV*(1+‖x‖)^(alpha (sigma n)-(N : ℝ)) := by
    filter_upwards [hwindow] with n hn
    have hn' : |alpha (sigma n)-2| < epsilon := hn.trans (by linarith)
    exact ((hfamily (alpha (sigma n)) hn').2 (u (sigma n)) (hu (sigma n)) (w (sigma n))).2.2.2
  have hrhoMeas (n : ℕ) : AEStronglyMeasurable (absPow p (u (sigma n))) (lebesgue N) :=
    density_measurable p (hu (sigma n)).isPohozaevCompetitor.1.1.aestronglyMeasurable
  have hrhoInt (n : ℕ) : Integrable (absPow p (u (sigma n))) (lebesgue N) :=
    (hu (sigma n)).isSolution.density_integrable (hu (sigma n)).isAdmissible
  have hvRhoMeas := density_measurable p hvmeas
  have hRhoPoint := density_pointwise_limit hp hpoint
  obtain ⟨hvRhoBound, hvRhoInt, hL1⟩ := l1_error_tendsto_of_common_decay hN1 hgamma hMrho
    hrhoMeas hvRhoMeas hRhoPoint hrhoBound
  have hrhoCap : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ Mrho := by
    filter_upwards [hrhoBound] with n hn
    filter_upwards [hn] with x hx
    exact hx.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hMrho)
  have hvRhoCap : ∀ᵐ x ∂lebesgue N, ‖absPow p v x‖ ≤ Mrho := by
    filter_upwards [hvRhoBound] with x hx
    exact hx.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hMrho)
  let a : ℝ := 2-epsilon
  let c : ℝ := 2-epsilon/2
  let e : ℝ := 2+epsilon/2
  let b : ℝ := 2+epsilon
  have ha : 0 < a := by dsimp only [a]; linarith
  have hac : a < c := by dsimp only [a, c]; linarith
  have hce : c ≤ e := by dsimp only [c, e]; linarith
  have heb : e < b := by dsimp only [e, b]; linarith
  have hbN : b < (N : ℝ) := hepsilonN
  have h2I : (2 : ℝ) ∈ Icc c e := by
    constructor <;> dsimp only [c, e] <;> linarith
  have hI : ∀ᶠ n in atTop, alpha (sigma n) ∈ Icc c e := by
    filter_upwards [hwindow] with n hn
    obtain ⟨hl, hr⟩ := abs_lt.mp hn
    constructor <;> dsimp only [c, e] <;> linarith
  have hUni : ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
        potential (nearParameters N p q 2) v x| < eta :=
    densityPotential_uniform_convergence hN1 ha hac hce heb hbN h2I hMrho
      haSub hI hrhoInt hvRhoInt hrhoCap hvRhoCap hL1
  have hPotPoint (x : Space N) :
      Tendsto (fun n => potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x)
        atTop (𝓝 (potential (nearParameters N p q 2) v x)) := by
    apply Metric.tendsto_nhds.mpr
    intro eta heta
    filter_upwards [hUni eta heta] with n hn
    simpa only [Real.dist_eq] using hn x
  have hEqAll : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      u (sigma n) x + u (sigma n) x^(q-1) =
        potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x^(p-1) := by
    apply ae_all_iff.mpr
    intro n
    exact (hu (sigma n)).isSolution.2.2.2
  have hvEq : SatisfiesEquation (nearParameters N p q 2) v := by
    filter_upwards [hpoint, hEqAll] with x hx heqx
    have hleft := hx.add (hx.rpow_const (Or.inr (sub_nonneg.mpr hq1.le)))
    have hright := (hPotPoint x).mul (hx.rpow_const (Or.inr (sub_nonneg.mpr hp1.le)))
    have hid : (fun n => u (sigma n) x+u (sigma n) x^(q-1)) =ᶠ[atTop]
        (fun n => potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x^(p-1)) := Eventually.of_forall heqx
    exact tendsto_nhds_unique hleft (hright.congr' hid.symm)
  have hvSol : IsSolution (nearParameters N p q 2) v := ⟨hvad, hvnn, hvnz, hvEq⟩
  have hvTail (x : Space N) :
      |potential (nearParameters N p q 2) v x| ≤ MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ)) := by
    have hbase : Tendsto (fun _ : ℕ => (1 : ℝ)+‖x‖) atTop (𝓝 ((1 : ℝ)+‖x‖)) :=
      tendsto_const_nhds
    have hExponent : Tendsto (fun n => alpha (sigma n)-(N : ℝ))
        atTop (𝓝 ((2 : ℝ)-(N : ℝ))) :=
      haSub.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (N : ℝ)) atTop (𝓝 (N : ℝ)))
    have hPower : Tendsto (fun n => ((1 : ℝ)+‖x‖)^(alpha (sigma n)-(N : ℝ)))
        atTop (𝓝 (((1 : ℝ)+‖x‖)^((2 : ℝ)-(N : ℝ)))) :=
      hbase.rpow hExponent (Or.inl (by positivity : (1 : ℝ)+‖x‖ ≠ 0))
    exact le_of_tendsto_of_tendsto (hPotPoint x).abs (hPower.const_mul MV)
      (htail.mono (fun n hn => hn x))
  refine ⟨sigma, hsigma, v, wv, hvSol, hpoint, hA, hB, hD, herr2, herrq,
    hLp2, hLpq, hvRhoInt, hL1, hUni, ⟨MV, hMV, hvTail⟩, ?_⟩
  intro s hs hsN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  let d : ℝ := ((N : ℝ)-2+s)/2
  let bs : ℝ := (N : ℝ)-d
  have hsd : s < d := by dsimp only [d]; linarith
  have hd0 : 0 < d := hs.trans_lt hsd
  have hbs : (2 : ℝ) < bs := by dsimp only [bs, d]; linarith
  have hpow0 : (2 : ℝ)-(N : ℝ) ≤ -d := by dsimp only [d]; linarith
  have hW : ∀ x : Space N, |potential (nearParameters N p q 2) v x| ≤ MV*decay d x := by
    intro x
    exact (hvTail x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hpow0) hMV)
  have hV : ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x| ≤ MV*decay d x := by
    have hAlphaUpper : ∀ᶠ n in atTop, alpha (sigma n) < bs :=
      haSub.eventually (gt_mem_nhds hbs)
    filter_upwards [htail, hAlphaUpper] with n hn hna
    intro x
    have hexp : alpha (sigma n)-(N : ℝ) ≤ -d := by dsimp only [bs] at hna; linarith
    exact (hn x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by simp) hexp) hMV)
  have hWeight := weighted_uniform_convergence_of_power_tails hs hsd hMV hV hW hUni
  have hPhysical : NearNewtonSpace.PhysicalClass s (potential (nearParameters N p q 2) v) := by
    refine ⟨hvSol.potential_continuous hp0,
      fun x y hxy => NearNewtonAnchor.solution_potential_radial hvSol hp0 wv hxy,
      MV, hMV, ?_⟩
    intro x
    have hbase : 0 < (1 : ℝ)+‖x‖ := by positivity
    calc
      _ ≤ NearNewtonSpace.weight s x*(MV*(1+‖x‖)^((2 : ℝ)-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left (hvTail x) (NearNewtonSpace.weight_pos s x).le
      _ = MV*(1+‖x‖)^(s+2-(N : ℝ)) := by
        unfold NearNewtonSpace.weight
        rw [mul_left_comm, ← Real.rpow_add hbase]
        congr 1
        ring
      _ ≤ MV := by
        have hpow : (1+‖x‖)^(s+2-(N : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hMV
  exact ⟨hPhysical, hWeight⟩

end TfcTf000.NearNewtonPotentialConvergence
end
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewtonEquationPassage
open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonRieszDecay TfcTf000.SmallSetInteraction

/-!
# Same-sequence original p > 2 equation passage

F050 / TF010, the equation clause in source Sections 7--8. The common compact
density envelope and AE field subsequence are explicit conditional inputs.
Their derivation for all original ground states remains a separate obligation.
The limit density, its L1 convergence, the actual Gamma potential convergence,
and the full AE equation are derived here for the same supplied sigma and v.
Newton feasibility, the full-real own-P minimum and profile capture are separate.
-/

/-- A compact cap supplies an integrable decay envelope without a tail hypothesis. -/
private theorem compact_density_bound_decay {N : ℕ} {rho : Profile N}
    {R M gamma : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hgamma : 0 ≤ gamma)
    (hcompact : ∀ᵐ x ∂lebesgue N,
      ‖rho x‖ ≤ M ∧ (R < ‖x‖ → rho x = 0)) :
    ∀ᵐ x ∂lebesgue N,
      ‖rho x‖ ≤ (M * (1 + R) ^ gamma) * decay gamma x := by
  filter_upwards [hcompact] with x hx
  by_cases hinside : ‖x‖ ≤ R
  · have hbase : 0 < (1 : ℝ) + ‖x‖ := by positivity
    have hpower : (1 + ‖x‖) ^ gamma ≤ (1 + R) ^ gamma :=
      Real.rpow_le_rpow (by positivity) (by linarith) hgamma
    have hone : (1 + ‖x‖) ^ gamma * decay gamma x = 1 := by
      change (1 + ‖x‖) ^ gamma * (1 + ‖x‖) ^ (-gamma) = 1
      rw [← Real.rpow_add hbase]
      simp
    have hunit : 1 ≤ (1 + R) ^ gamma * decay gamma x := by
      calc
        1 = (1 + ‖x‖) ^ gamma * decay gamma x := hone.symm
        _ ≤ (1 + R) ^ gamma * decay gamma x :=
          mul_le_mul_of_nonneg_right hpower (decay_pos gamma x).le
    calc
      ‖rho x‖ ≤ M := hx.1
      _ = M * 1 := by ring
      _ ≤ M * ((1 + R) ^ gamma * decay gamma x) :=
        mul_le_mul_of_nonneg_left hunit hM
      _ = (M * (1 + R) ^ gamma) * decay gamma x := by ring
  · have hzero : rho x = 0 := hx.2 (lt_of_not_ge hinside)
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (by linarith) gamma))
      (decay_pos gamma x).le

/-- Conditional passage from the original ground equations to the same Newton limit. -/
theorem original_ground_equation_limit_of_compact_density_envelope
    {N : ℕ} {p q : ℝ} (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N} {sigma : ℕ → ℕ}
    (hsigma : StrictMono sigma) {v : Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x)))
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hcompact : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ M ∧
        (R < ‖x‖ → absPow p (u (sigma n)) x = 0)) :
    NonnegativeAE v ∧ Integrable (absPow p v) (lebesgue N) ∧
      Tendsto (fun n => ∫ x,
        ‖absPow p (u (sigma n)) x - absPow p v x‖ ∂lebesgue N)
        atTop (𝓝 (0 : ℝ)) ∧
      (∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
        |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
          potential (nearParameters N p q 2) v x| < eta) ∧
      SatisfiesEquation (nearParameters N p q 2) v := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hnewton : (nearParameters N p q 2).IsAdmissible :=
    TfcTf000.Pgt2NearNewton.newton_admissible hN hp hq
  have hqp : p < q := hnewton.q_gt_p
  have hp1 : 0 ≤ p - 1 := by linarith
  have hq1 : 0 ≤ q - 1 := by linarith
  have haSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop

  -- Early indices are covered by their original L2/Lq data, independently of hcompact.
  have hrhoInt (n : ℕ) :
      Integrable (absPow p (u (sigma n))) (lebesgue N) :=
    TfcTf000.RadialBoundary.density_integrable (hu (sigma n)).isAdmissible
      (hu (sigma n)).isSolution.1 hp
  have hrhoMeas (n : ℕ) :
      AEStronglyMeasurable (absPow p (u (sigma n))) (lebesgue N) :=
    (hrhoInt n).aestronglyMeasurable
  have hvMeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hu (sigma n)).isSolution.1.1.aestronglyMeasurable) hpoint
  have hvRhoMeas : AEStronglyMeasurable (absPow p v) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |v x| ^ p) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hvMeas.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hrhoPoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow p (u (sigma n)) x) atTop (𝓝 (absPow p v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr hp0.le)

  let gamma : ℝ := (N : ℝ) + 1
  let K : ℝ := M * (1 + R) ^ gamma
  have hgammaN : (N : ℝ) < gamma := by dsimp only [gamma]; linarith
  have hgamma0 : 0 ≤ gamma := by dsimp only [gamma]; positivity
  have hK : 0 ≤ K := by
    exact mul_nonneg hM (Real.rpow_nonneg (by linarith) gamma)
  have hrhoEnvelope : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ K * decay gamma x := by
    filter_upwards [hcompact] with n hn
    exact compact_density_bound_decay hR hM hgamma0 hn
  obtain ⟨hvEnvelope, hvRhoInt, hL1⟩ :=
    TfcTf000.NearNewtonPotentialConvergence.l1_error_tendsto_of_common_decay
      hN1 hgammaN hK hrhoMeas hvRhoMeas hrhoPoint hrhoEnvelope
  have hrhoCap : ∀ᶠ n in atTop, ∀ᵐ x ∂lebesgue N,
      ‖absPow p (u (sigma n)) x‖ ≤ K := by
    filter_upwards [hrhoEnvelope] with n hn
    filter_upwards [hn] with x hx
    calc
      ‖absPow p (u (sigma n)) x‖ ≤ K * decay gamma x := hx
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hK
      _ = K := mul_one K
  have hvRhoCap : ∀ᵐ x ∂lebesgue N, ‖absPow p v x‖ ≤ K := by
    filter_upwards [hvEnvelope] with x hx
    calc
      ‖absPow p v x‖ ≤ K * decay gamma x := hx
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (decay_le_one hgamma0 x) hK
      _ = K := mul_one K

  have hwindow : ∀ᶠ n in atTop,
      alpha (sigma n) ∈ Icc (1 : ℝ) ((5 : ℝ) / 2) := by
    filter_upwards [haSub.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      haSub.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < (5 : ℝ) / 2))]
      with n hnlo hnhi
    exact ⟨hnlo.le, hnhi.le⟩
  have hDensityUni : ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      |densityPotential N (alpha (sigma n)) (absPow p (u (sigma n))) x -
        densityPotential N 2 (absPow p v) x| < eta := by
    exact TfcTf000.NearNewtonPotentialConvergence.densityPotential_uniform_convergence
      (a := (1 : ℝ) / 2) (c := 1) (e := (5 : ℝ) / 2) (b := (11 : ℝ) / 4)
      (alpha0 := 2) (M := K) (alpha := fun n => alpha (sigma n))
      (rho := fun n => absPow p (u (sigma n))) (v := absPow p v)
      hN1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by norm_num [Set.mem_Icc]) hK haSub hwindow
      hrhoInt hvRhoInt hrhoCap hvRhoCap hL1
  have hUni : ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : Space N,
      |potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x -
        potential (nearParameters N p q 2) v x| < eta := by
    intro eta heta
    filter_upwards [hDensityUni eta heta] with n hn
    intro x
    change |densityPotential N (alpha (sigma n)) (absPow p (u (sigma n))) x -
      densityPotential N 2 (absPow p v) x| < eta
    exact hn x
  have hPotPoint (x : Space N) :
      Tendsto (fun n => potential (nearParameters N p q (alpha (sigma n)))
        (u (sigma n)) x) atTop (𝓝 (potential (nearParameters N p q 2) v x)) := by
    apply Metric.tendsto_nhds.mpr
    intro eta heta
    filter_upwards [hUni eta heta] with n hn
    simpa only [Real.dist_eq] using hn x

  have hNonnegativeAll : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ, 0 ≤ u (sigma n) x := by
    apply ae_all_iff.mpr
    intro n
    exact (hu (sigma n)).isSolution.2.1
  have hvnn : NonnegativeAE v := by
    filter_upwards [hpoint, hNonnegativeAll] with x hx hn
    exact ge_of_tendsto' hx hn
  have hEqAll : ∀ᵐ x ∂lebesgue N, ∀ n : ℕ,
      u (sigma n) x + u (sigma n) x ^ (q - 1) =
        potential (nearParameters N p q (alpha (sigma n))) (u (sigma n)) x *
          u (sigma n) x ^ (p - 1) := by
    apply ae_all_iff.mpr
    intro n
    exact (hu (sigma n)).isSolution.2.2.2
  have hvEq : SatisfiesEquation (nearParameters N p q 2) v := by
    filter_upwards [hpoint, hEqAll] with x hx heqx
    have hleft := hx.add (hx.rpow_const (Or.inr hq1))
    have hright := (hPotPoint x).mul (hx.rpow_const (Or.inr hp1))
    have hid : (fun n => u (sigma n) x + u (sigma n) x ^ (q - 1)) =ᶠ[atTop]
        (fun n => potential (nearParameters N p q (alpha (sigma n)))
          (u (sigma n)) x * u (sigma n) x ^ (p - 1)) := Eventually.of_forall heqx
    exact tendsto_nhds_unique hleft (hright.congr' hid.symm)
  exact ⟨hvnn, hvRhoInt, hL1, hUni, hvEq⟩

end TfcTf000.Pgt2NearNewtonEquationPassage
end
end

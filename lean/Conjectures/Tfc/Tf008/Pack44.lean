import Mathlib.Tactic
import Conjectures.Tfc.Tf008.Pack33
import Conjectures.Tfc.Tf008.Pack36
import Conjectures.Tfc.Tf008.Pack43

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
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
end S01

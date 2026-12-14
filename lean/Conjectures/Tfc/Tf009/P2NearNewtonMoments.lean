import Conjectures.Tfc.Tf009.NearNewtonGroundMoments
import Conjectures.Tfc.Tf009.NearNewtonParameters
import Conjectures.Tfc.Tf009.P2FractionalParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Exact p=2 near-Newton parameter choices

F046 / TF009. The original N,q sector derives admissibility on a genuine
TWO-SIDED parameter-only alpha neighborhood, the weaker output weight and
strict-loss finite-bootstrap margins. No original ground or source cap enters
any choice. The generic admission theorem is reused; its separate low-p
fixed-weight consumer is deliberately not specialized at p=2.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.P2NearNewtonParameters

open TfcTf000.NearNewtonParameters TfcTf000.P2Fractional

/-- The original Newton lower q endpoint is strictly above2 for N>=3. -/
theorem q_gt_two {N : ℕ} {q : ℝ} (hN : 3 ≤ N)
    (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) : 2 < q := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : 0 < (N : ℝ)+2 := by linarith
  have hbase : (2 : ℝ) < 4*(N : ℝ)/((N : ℝ)+2) := by
    apply (lt_div_iff₀ hden).2
    nlinarith
  exact hbase.trans hqLower

/-- Literal strictly superlinear, strictly subcritical Newton plasma exponent. -/
theorem plasmaExponent_bounds {N : ℕ} {q : ℝ} (hN : 3 ≤ N)
    (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    1 < plasmaExponent q ∧
      plasmaExponent q < ((N : ℝ)+2)/((N : ℝ)-2) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq2 : 2 < q := q_gt_two hN hqLower
  have hd : 0 < q-2 := sub_pos.mpr hq2
  have hm : 0 < (N : ℝ)-2 := by linarith
  have hqprod : 4*(N : ℝ) < q*((N : ℝ)+2) :=
    (div_lt_iff₀ (by linarith : 0 < (N : ℝ)+2)).1 hqLower
  constructor
  · unfold plasmaExponent
    apply (lt_div_iff₀ hd).2
    linarith
  · unfold plasmaExponent
    apply (div_lt_div_iff₀ hd hm).2
    nlinarith

private theorem p_two_lower {N : ℕ} (hN : 3 ≤ N) :
    1+2/(N : ℝ) < (2 : ℝ) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hdiv : 2/(N : ℝ) < (1 : ℝ) :=
    (div_lt_iff₀ hN0).2 (by linarith)
  linarith

private theorem p_two_q_lower {N : ℕ} {q : ℝ}
    (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) :
    2*(N : ℝ)*2/((N : ℝ)+2) < q := by
  convert hqLower using 1 <;> ring

/-- Compact source encoding permits this weaker positive weight; there is
no low-p k*sigma>N condition. All actual alpha choices are admissible. -/
theorem exists_fixed_weight_window {N : ℕ} {q : ℝ} (hN : 3 ≤ N)
    (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) :
    ∃ epsilon sigma : ℝ, 0 < epsilon ∧ 0 < sigma ∧ sigma < (N : ℝ)-2 ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible ∧ sigma+alpha < (N : ℝ) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let sigma : ℝ := ((N : ℝ)-2)/2
  have hs0 : 0 < sigma := by dsimp [sigma]; linarith
  have hsN : sigma < (N : ℝ)-2 := by dsimp [sigma]; linarith
  have hs2 : sigma+(2 : ℝ) < (N : ℝ) := by dsimp [sigma]; linarith
  have hweight : ∀ᶠ alpha : ℝ in 𝓝 2, sigma+alpha < (N : ℝ) :=
    (continuousAt_const.add continuousAt_id).tendsto.eventually (gt_mem_nhds hs2)
  have hs : {alpha : ℝ | (nearParameters N 2 q alpha).IsAdmissible ∧
      sigma+alpha < (N : ℝ)} ∈ 𝓝 2 := by
    filter_upwards [eventually_admissible_near_two hN (p_two_lower hN)
      (p_two_q_lower hqLower), hweight] with alpha ha hw
    exact ⟨ha, hw⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, sigma, hepsilon, hs0, hsN, fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

/-- Source Section5 strict-loss bootstrap choices, before EVERY alpha and
original ground choice. The stopping equality still yields a strict density
exponent above N/alpha, because tau<alpha/N is paid on the whole window. -/
theorem exists_strict_loss_window {N : ℕ} {q : ℝ} (hN : 3 ≤ N)
    (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4) :
    ∃ epsilon tau : ℝ, 0 < epsilon ∧ 0 < tau ∧ tau < 2/(N : ℝ) ∧
      tau < ((N : ℝ)+2)/(2*(N : ℝ)) ∧
      (plasmaExponent q-1)*(((N : ℝ)+2)/(2*(N : ℝ))-tau) < tau ∧
      plasmaExponent q*(((N : ℝ)+2)/(2*(N : ℝ))-tau) < 1 ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible ∧
        tau < alpha/(N : ℝ) ∧ alpha < ((N : ℝ)+2)/2 := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hm : 0 < (N : ℝ)-2 := by linarith
  obtain ⟨hk1, hkSub⟩ := plasmaExponent_bounds hN hqLower hqUpper
  let k : ℝ := plasmaExponent q
  let A : ℝ := ((N : ℝ)+2)/(2*(N : ℝ))
  have hk0 : 0 < k := by dsimp only [k]; linarith
  have hk1' : 1 < k := hk1
  have hkprod : k*((N : ℝ)-2) < (N : ℝ)+2 :=
    (lt_div_iff₀ hm).1 hkSub
  have hA0 : 0 < A := div_pos (by linarith) (mul_pos (by norm_num) hN0)
  have hA1 : A < (1 : ℝ) := (div_lt_iff₀ (mul_pos (by norm_num) hN0)).2 (by linarith)
  have h2A : 2/(N : ℝ) < A := by
    dsimp only [A]
    apply (div_lt_div_iff₀ hN0 (mul_pos (by norm_num) hN0)).2
    nlinarith
  have hlowPos : 0 < A*(k-1)/k := div_pos (mul_pos hA0 (by linarith)) hk0
  have hsmall : A*(k-1) < (2/(N : ℝ))*k := by
    apply (mul_lt_mul_iff_right₀ hN0).1
    calc
      (N : ℝ)*(A*(k-1)) = ((N : ℝ)+2)*(k-1)/2 := by
        dsimp only [A]
        field_simp [hN0.ne'] <;> ring
      _ < 2*k := by nlinarith
      _ = (N : ℝ)*((2/(N : ℝ))*k) := by field_simp [hN0.ne'] <;> ring
  have hbetween : A*(k-1)/k < 2/(N : ℝ) :=
    (div_lt_iff₀ hk0).2 (by simpa only [mul_comm] using hsmall)
  obtain ⟨tau, htaulo, htauhi⟩ := exists_between hbetween
  have htau0 : 0 < tau := hlowPos.trans htaulo
  have htauA : tau < A := htauhi.trans h2A
  have htaumul : A*(k-1) < tau*k := (div_lt_iff₀ hk0).1 htaulo
  have hstep : (k-1)*(A-tau) < tau := by nlinarith
  have hstep1 : k*(A-tau) < 1 := by nlinarith
  have hmargin : ∀ᶠ alpha : ℝ in 𝓝 2, tau < alpha/(N : ℝ) :=
    (continuousAt_id.div_const (N : ℝ)).tendsto.eventually (lt_mem_nhds htauhi)
  have hupper2 : (2 : ℝ) < ((N : ℝ)+2)/2 := by linarith
  have hupper : ∀ᶠ alpha : ℝ in 𝓝 2, alpha < ((N : ℝ)+2)/2 :=
    gt_mem_nhds hupper2
  have hs : {alpha : ℝ | (nearParameters N 2 q alpha).IsAdmissible ∧
      tau < alpha/(N : ℝ) ∧ alpha < ((N : ℝ)+2)/2} ∈ 𝓝 2 := by
    filter_upwards [eventually_admissible_near_two hN (p_two_lower hN)
      (p_two_q_lower hqLower), hmargin, hupper] with alpha ha hmarg hupp
    exact ⟨ha, hmarg, hupp⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨epsilon, tau, hepsilon, htau0, htauhi, htauA, hstep, hstep1,
    fun alpha halpha => hball ?_⟩
  exact Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha)

end TfcTf000.P2NearNewtonParameters
end
end


section

/-!
# The original p2 common moments on a two-sided Newton window

F046 / TF009, all-ground-state compactness Sections2-3. Fixed-alpha
full-real sharp constants, every-own-P attainment and exact common moments
are reused directly at their proved all-p scope. Only the near2 parameter
continuity consumers are adapted to p2. No selected ground, fixed mass,
radiality, cap, compactness or original neighborhood entry is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TfcTf000.P2NearNewtonMoments

open TfcTf000.NearNewtonParameters TfcTf000.NearNewtonInteraction
open TfcTf000.NearNewtonSharpConstant TfcTf000.NearNewtonGroundMoments

variable {N : ℕ} {q : ℝ} (hN : 3 ≤ N)
variable (hqLower : 4*(N : ℝ)/((N : ℝ)+2) < q) (hqUpper : q < 4)

include hN hqLower hqUpper

/-- Exact generic endpoint interaction continuity supplies the p2 window. -/
theorem exists_normalized_interaction_lipschitz_window :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha-2| < epsilon → |beta-2| < epsilon →
      ∀ u : Profile N, AdmissibleFunction (nearParameters N 2 q 2) u →
      massL2 u = 1 → localLq q u = 1 →
      |interaction (nearParameters N 2 q alpha) u -
        interaction (nearParameters N 2 q beta) u| ≤ L*|alpha-beta| := by
  obtain ⟨eta, sigma, heta, hs, hsN, hadmFull⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have hadm : ∀ alpha : ℝ, |alpha-2| < eta →
      (nearParameters N 2 q alpha).IsAdmissible := fun alpha halpha => (hadmFull alpha halpha).1
  let d : ℝ := eta/4
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdeta : d < eta := by dsimp only [d]; linarith
  have h3deta : 3*d < eta := by dsimp only [d]; linarith
  have hpa : (nearParameters N 2 q (2-3*d)).IsAdmissible := by
    apply hadm
    have heq : |(2-3*d)-2| = 3*d := by
      rw [abs_of_nonpos (by linarith : (2-3*d)-2 ≤ 0)]
      ring
    rw [heq]
    exact h3deta
  have hpb : (nearParameters N 2 q (2+3*d)).IsAdmissible := by
    apply hadm
    have heq : |(2+3*d)-2| = 3*d := by
      rw [abs_of_nonneg (by linarith : 0 ≤ (2+3*d)-2)]
      ring
    rw [heq]
    exact h3deta
  obtain ⟨L, hL, hbound⟩ := normalized_interaction_parameter_lipschitz hpa hpb
    (by linarith : 2-3*d < 2-d) (by linarith : 2-d ≤ 2+d)
    (by linarith : 2+d < 2+3*d)
  refine ⟨d, L, hd, hL, fun alpha halpha => hadm alpha (halpha.trans hdeta), ?_⟩
  intro alpha beta halpha hbeta u hu hA hB
  have hmem : ∀ z : ℝ, |z-2| < d → z ∈ Icc (2-d) (2+d) := by
    intro z hz
    have hab := abs_lt.mp hz
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  exact hbound alpha (hmem alpha halpha) beta (hmem beta hbeta) u
    (show AdmissibleFunction (nearParameters N 2 q (2-3*d)) u from hu) hA hB

/-- The same full-real sup has a genuine parameter-only Lipschitz window. -/
theorem exists_sharpConstant_lipschitz_window :
    ∃ epsilon L : ℝ, 0 < epsilon ∧ 0 ≤ L ∧
      (∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible) ∧
      ∀ alpha beta : ℝ, |alpha-2| < epsilon → |beta-2| < epsilon →
        |sharpConstant N 2 q alpha-sharpConstant N 2 q beta| ≤ L*|alpha-beta| := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_normalized_interaction_lipschitz_window hN hqLower hqUpper
  have htwo : |(2 : ℝ)-2| < epsilon := by
    simpa only [sub_self, abs_zero] using hepsilon
  have hp2 := hadm 2 htwo
  have hclassNonempty := normalizedClass_nonempty hp2.1 hp2.q_pos
  refine ⟨epsilon, L, hepsilon, hL, hadm, ?_⟩
  have hSup : ∀ alpha beta : ℝ, |alpha-2| < epsilon → |beta-2| < epsilon →
      sharpConstant N 2 q alpha ≤ sharpConstant N 2 q beta+L*|alpha-beta| := by
    intro alpha beta halpha hbeta
    obtain ⟨B, hB, hBbound⟩ := normalized_interactions_bounded (hadm beta hbeta)
    have hb : BddAbove (normalizedInteractionValues N 2 q beta) := by
      refine ⟨B, ?_⟩
      rintro d ⟨u, hU, rfl⟩
      exact (le_abs_self _).trans (hBbound u hU)
    apply csSup_le (hclassNonempty.image _)
    rintro d ⟨u, hU, rfl⟩
    have hD := hbound alpha beta halpha hbeta u
      (show AdmissibleFunction (nearParameters N 2 q 2) u from ⟨hU.1, hU.2.1⟩)
      hU.2.2.1 hU.2.2.2
    have hUbeta : interaction (nearParameters N 2 q beta) u ≤ sharpConstant N 2 q beta :=
      le_csSup hb ⟨u, hU, rfl⟩
    have hdiff := (abs_le.mp hD).2
    linarith
  intro alpha beta halpha hbeta
  have hAB := hSup alpha beta halpha hbeta
  have hBA := hSup beta alpha hbeta halpha
  rw [abs_sub_comm beta alpha] at hBA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sharpConstant_continuousAt_two :
    ContinuousAt (fun alpha : ℝ => sharpConstant N 2 q alpha) 2 := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_sharpConstant_lipschitz_window hN hqLower hqUpper
  apply Metric.continuousAt_iff.mpr
  intro eta heta
  have hL1 : 0 < L+1 := by linarith
  refine ⟨min epsilon (eta/(L+1)), lt_min hepsilon (div_pos heta hL1), ?_⟩
  intro alpha halpha
  have halphaAbs : |alpha-2| < min epsilon (eta/(L+1)) := by
    simpa only [Real.dist_eq] using halpha
  have hnear : |alpha-2| < epsilon := halphaAbs.trans_le (min_le_left _ _)
  have hsmall : |alpha-2| < eta/(L+1) := halphaAbs.trans_le (min_le_right _ _)
  have htwo : |(2 : ℝ)-2| < epsilon := by simpa only [sub_self, abs_zero] using hepsilon
  have hC := hbound alpha 2 hnear htwo
  have hLeta : L*|alpha-2| < eta := by
    calc
      _ ≤ (L+1)*|alpha-2| :=
        mul_le_mul_of_nonneg_right (by linarith : L ≤ L+1) (abs_nonneg _)
      _ < eta := by simpa only [mul_comm] using (lt_div_iff₀ hL1).mp hsmall
  simpa only [Real.dist_eq] using hC.trans_lt hLeta

/-- Only continuity changes; the literal all-p common values stay unchanged. -/
theorem common_moments_continuousAt_two :
    ContinuousAt (fun alpha : ℝ => commonMass N 2 q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonLocal N 2 q alpha) 2 ∧
      ContinuousAt (fun alpha : ℝ => commonInteraction N 2 q alpha) 2 := by
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    exists_normalized_interaction_lipschitz_window hN hqLower hqUpper
  have hp2 := hadm 2 (by simpa only [sub_self, abs_zero] using hepsilon)
  have hk2 : 0 < kappa N 2 q 2 := kappa_pos hp2
  have hC2 : 0 < sharpConstant N 2 q 2 := sharpConstant_pos hp2
  have hden : q*((N : ℝ)+2)-2*(N : ℝ)*2 ≠ 0 := by
    have h : 2*(N : ℝ)*2 < q*((N : ℝ)+2) :=
      (div_lt_iff₀ hp2.N_add_alpha_pos).mp hp2.2.2.2.2
    exact (sub_pos.mpr h).ne'
  have hk : ContinuousAt (fun alpha : ℝ => kappa N 2 q alpha) 2 := by
    change ContinuousAt (fun alpha : ℝ => q*((N : ℝ)*2-(N : ℝ)-alpha)/
      (q*((N : ℝ)+alpha)-2*(N : ℝ)*2)) 2
    exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sub continuousAt_const) hden
  have hb : ContinuousAt (fun alpha : ℝ => TfcTf000.AlphaZero.localExponent (nearParameters N 2 q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2*((N : ℝ)*(2-1)-alpha)/((N : ℝ)*(q-2))) 2
    fun_prop
  have hC := sharpConstant_continuousAt_two hN hqLower hqUpper
  have hkb : ContinuousAt (fun alpha : ℝ =>
      kappa N 2 q alpha ^ TfcTf000.AlphaZero.localExponent (nearParameters N 2 q alpha)) 2 :=
    hk.rpow hb (Or.inl hk2.ne')
  have hprod : 0 < sharpConstant N 2 q 2 *
      kappa N 2 q 2 ^ TfcTf000.AlphaZero.localExponent (nearParameters N 2 q 2) :=
    mul_pos hC2 (Real.rpow_pos_of_pos hk2 _)
  have hbase : ContinuousAt (fun alpha : ℝ => (1+kappa N 2 q alpha)/
      (sharpConstant N 2 q alpha*kappa N 2 q alpha ^ TfcTf000.AlphaZero.localExponent (nearParameters N 2 q alpha))) 2 :=
    (continuousAt_const.add hk).div (hC.mul hkb) hprod.ne'
  have hbasePos : 0 < (1+kappa N 2 q 2)/
      (sharpConstant N 2 q 2*kappa N 2 q 2 ^ TfcTf000.AlphaZero.localExponent (nearParameters N 2 q 2)) :=
    div_pos (by linarith) hprod
  have hExponent : ContinuousAt (fun alpha : ℝ => (N : ℝ)/alpha) 2 :=
    continuousAt_const.div continuousAt_id (by norm_num)
  have hMass : ContinuousAt (fun alpha : ℝ => commonMass N 2 q alpha) 2 :=
    hbase.rpow hExponent (Or.inl hbasePos.ne')
  have hLocal : ContinuousAt (fun alpha : ℝ => commonLocal N 2 q alpha) 2 := hk.mul hMass
  exact ⟨hMass, hLocal, hMass.add hLocal⟩

/-- Constants precede every parameter and every original full-real own-P ground. -/
theorem exists_ground_moment_bounds_window :
    ∃ epsilon lower upper : ℝ, 0 < epsilon ∧ 0 < lower ∧ 0 < upper ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N 2 q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N 2 q alpha) u →
          lower ≤ massL2 u ∧ massL2 u ≤ upper ∧
          lower ≤ localLq q u ∧ localLq q u ≤ upper ∧
          lower ≤ interaction (nearParameters N 2 q alpha) u ∧
          interaction (nearParameters N 2 q alpha) u ≤ upper := by
  obtain ⟨eta, sigma, heta, hsigma, hsigmaN, hadmFull⟩ :=
    TfcTf000.P2NearNewtonParameters.exists_fixed_weight_window hN hqLower
  have hp2 := (hadmFull 2 (by simpa only [sub_self, abs_zero] using heta)).1
  obtain ⟨hA2, hB2, hD2⟩ := common_moments_pos hp2
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hqLower hqUpper
  let lower : ℝ := min (commonMass N 2 q 2/2)
    (min (commonLocal N 2 q 2/2) (commonInteraction N 2 q 2/2))
  let upper : ℝ := 2*(commonMass N 2 q 2+commonLocal N 2 q 2+commonInteraction N 2 q 2)
  have hlower : 0 < lower := lt_min (half_pos hA2) (lt_min (half_pos hB2) (half_pos hD2))
  have hupper : 0 < upper := by dsimp only [upper]; linarith
  have hlA : lower < commonMass N 2 q 2 :=
    (min_le_left _ _).trans_lt (by linarith)
  have hlB : lower < commonLocal N 2 q 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hlD : lower < commonInteraction N 2 q 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have huA : commonMass N 2 q 2 < upper := by dsimp only [upper]; linarith
  have huB : commonLocal N 2 q 2 < upper := by dsimp only [upper]; linarith
  have huD : commonInteraction N 2 q 2 < upper := by dsimp only [upper]; linarith
  have hAn : ∀ᶠ alpha : ℝ in 𝓝 2,
      lower < commonMass N 2 q alpha ∧ commonMass N 2 q alpha < upper :=
    hAc.tendsto.eventually (Ioo_mem_nhds hlA huA)
  have hBn : ∀ᶠ alpha : ℝ in 𝓝 2,
      lower < commonLocal N 2 q alpha ∧ commonLocal N 2 q alpha < upper :=
    hBc.tendsto.eventually (Ioo_mem_nhds hlB huB)
  have hDn : ∀ᶠ alpha : ℝ in 𝓝 2,
      lower < commonInteraction N 2 q alpha ∧ commonInteraction N 2 q alpha < upper :=
    hDc.tendsto.eventually (Ioo_mem_nhds hlD huD)
  have hadmEv : ∀ᶠ alpha : ℝ in 𝓝 2, (nearParameters N 2 q alpha).IsAdmissible := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℝ) heta] with alpha halpha
    exact (hadmFull alpha (by simpa only [Metric.mem_ball, Real.dist_eq] using halpha)).1
  have hset : {alpha : ℝ | (nearParameters N 2 q alpha).IsAdmissible ∧
      lower < commonMass N 2 q alpha ∧ commonMass N 2 q alpha < upper ∧
      lower < commonLocal N 2 q alpha ∧ commonLocal N 2 q alpha < upper ∧
      lower < commonInteraction N 2 q alpha ∧ commonInteraction N 2 q alpha < upper} ∈ 𝓝 2 := by
    filter_upwards [hadmEv, hAn, hBn, hDn] with alpha ha hA hB hD
    exact ⟨ha, hA.1, hA.2, hB.1, hB.2, hD.1, hD.2⟩
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hset
  refine ⟨epsilon, lower, upper, hepsilon, hlower, hupper, ?_⟩
  intro alpha halpha
  have ha := hball (Metric.mem_ball.mpr (by simpa only [Real.dist_eq] using halpha))
  refine ⟨ha.1, ?_⟩
  intro u hu
  obtain ⟨hA, hB, hD⟩ := ground_moments_eq_common hu
  rw [hA, hB, hD]
  exact ⟨ha.2.1.le, ha.2.2.1.le, ha.2.2.2.1.le, ha.2.2.2.2.1.le,
    ha.2.2.2.2.2.1.le, ha.2.2.2.2.2.2.le⟩

end TfcTf000.P2NearNewtonMoments
end
end

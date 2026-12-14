import Conjectures.Tfc.Tf153.Tf022Part01Group3
import Mathlib

/- From Conjectures.Tfc.Tf032.Radial by tommommot (52afadbb6), Apache-2.0. -/
open TF153Prior
namespace TF153Prior

/- Adapted from the public Apache-2.0 TFC library of Goldbach Proofs,
   b7a38dcd7963b0841cdf18d5c0752a1ca729963d, TF029. We use just the two
   pair definitions, a real Helly lemma and the rearrangement machinery. -/

noncomputable section
open MeasureTheory
namespace TfcTf000.AlphaZero
def window32_pairIntegrand {N : ℕ} (K f g : Profile N) (z : Space N × Space N) : ℝ :=
  f z.1 * K (z.1 - z.2) * g z.2
def window32_pairEnergy {N : ℕ} (K f g : Profile N) : ℝ :=
  ∫ z, window32_pairIntegrand K f g z ∂((lebesgue N).prod (lebesgue N))
end TfcTf000.AlphaZero
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-radius Helly extraction

F042 / TF029, original Sections 1 and 3. The classical monotone-function
selection is paid using compact countable products at positive rational
radii, a real right-supremum extension and the countable discontinuities
of antitone functions. Convergence is a CONCLUSION. Bounds and antitonicity
are the source's radial-envelope inputs, which the actual original-state
consumer must separately pay. No original ground existence, maximizing
limit, spatial compactness or analytic Helly oracle is assumed here.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace TfcTf000.Window32Profile

abbrev PositiveRat := {q : ℚ // 0 < q}

private def rightValues (g : PositiveRat → ℝ) (r : ℝ) : Set ℝ :=
  {v | ∃ q : PositiveRat, r < (q.1 : ℝ) ∧ g q = v}

private theorem rightValues_nonempty (g : PositiveRat → ℝ) {r : ℝ} (hr : 0 < r) :
    (rightValues g r).Nonempty := by
  obtain ⟨q, hrq, hqr⟩ := exists_rat_btwn (lt_add_one r)
  have hq : 0 < q := by exact_mod_cast hr.trans hrq
  exact ⟨g ⟨q, hq⟩, ⟨⟨q, hq⟩, hrq, rfl⟩⟩

private theorem rightValues_bddAbove {g : PositiveRat → ℝ} (hg : Antitone g)
    {r : ℝ} (hr : 0 < r) : BddAbove (rightValues g r) := by
  obtain ⟨q, hhalfq, hqr⟩ := exists_rat_btwn (half_lt_self hr)
  have hq : 0 < q := by exact_mod_cast (half_pos hr).trans hhalfq
  refine ⟨g ⟨q, hq⟩, ?_⟩
  rintro v ⟨s, hrs, rfl⟩
  apply hg
  change q ≤ s.1
  exact_mod_cast (hqr.trans hrs).le

/-- The common subsequence is first selected at EVERY positive rational radius. -/
theorem rational_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ g : PositiveRat → ℝ,
      Antitone g ∧ (∀ q, 0 ≤ g q) ∧
      ∀ q : PositiveRat, Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
  classical
  choose C hC using (fun q : PositiveRat => hbound (q.1 : ℝ) (by exact_mod_cast q.2))
  let seq : ℕ → PositiveRat → ℝ := fun n q => f n (q.1 : ℝ)
  let K : Set (PositiveRat → ℝ) := {v | ∀ q, v q ∈ Icc 0 (C q)}
  have hcompact : IsCompact K := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmember (n : ℕ) : seq n ∈ K := fun q =>
    ⟨hnonneg n (q.1 : ℝ) (by exact_mod_cast q.2), hC q n⟩
  obtain ⟨g, hg, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq (x := seq) hmember
  have hq (q : PositiveRat) :
      Tendsto (fun n => f (sigma n) (q.1 : ℝ)) atTop (𝓝 (g q)) := by
    simpa only [Function.comp_def, seq] using ((continuous_apply q).tendsto g).comp hlim
  have hganti : Antitone g := by
    intro a b hab
    apply le_of_tendsto_of_tendsto' (hq b) (hq a)
    intro n
    exact hanti (sigma n) (by
      change (0 : ℝ) < (a.1 : ℝ)
      exact_mod_cast a.2) (by
      change (0 : ℝ) < (b.1 : ℝ)
      exact_mod_cast b.2)
      (by
        have hrat : a.1 ≤ b.1 := hab
        exact_mod_cast hrat)
  exact ⟨sigma, hsigma, g, hganti, fun q => (hg q).1, hq⟩

/-- Genuine real-radius Helly theorem: the exceptional set is proved
countable and the SAME rationally selected subsequence converges everywhere
else. Only explicit source monotonicity/local bounds are inputs. -/
theorem positive_radius_helly_subsequence {f : ℕ → ℝ → ℝ}
    (hanti : ∀ n, AntitoneOn (f n) (Ioi 0))
    (hnonneg : ∀ n r, 0 < r → 0 ≤ f n r)
    (hbound : ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ n, f n r ≤ C) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ F : ℝ → ℝ,
      AntitoneOn F (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ F r) ∧
      Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt F (Ioi 0) r} ∧
      ∀ r : ℝ, 0 < r → ContinuousWithinAt F (Ioi 0) r →
        Tendsto (fun n => f (sigma n) r) atTop (𝓝 (F r)) := by
  obtain ⟨sigma, hsigma, g, hganti, hgnonneg, hq⟩ :=
    rational_helly_subsequence hanti hnonneg hbound
  let F : ℝ → ℝ := fun r => sSup (rightValues g r)
  have hFanti : AntitoneOn F (Ioi 0) := by
    intro a ha b hb hab
    apply csSup_le_csSup (rightValues_bddAbove hganti ha) (rightValues_nonempty g hb)
    rintro v ⟨q, hbq, heq⟩
    exact ⟨q, hab.trans_lt hbq, heq⟩
  have hFnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ F r := by
    obtain ⟨v, q, hrq, rfl⟩ := rightValues_nonempty g hr
    exact (hgnonneg q).trans (le_csSup (rightValues_bddAbove hganti hr) ⟨q, hrq, rfl⟩)
  refine ⟨sigma, hsigma, F, hFanti, hFnonneg, ?_, ?_⟩
  · simpa only [mem_Ioi] using hFanti.countable_not_continuousWithinAt
  · intro r hr hcontinuity
    have hcont : ContinuousAt F r := hcontinuity.continuousAt (isOpen_Ioi.mem_nhds hr)
    apply tendsto_order.mpr
    constructor
    · intro a har
      obtain ⟨v, ⟨q, hrq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup (rightValues_nonempty g hr) har
      have hqpos : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
      filter_upwards [(hq q).eventually (lt_mem_nhds haq)] with n hn
      exact hn.trans_le (hanti (sigma n) hr hqpos hrq.le)
    · intro b hrb
      have hnear : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s ∧ s < r ∧ F s < b := by
        have hp : ∀ᶠ s : ℝ in 𝓝[<] r, 0 < s :=
          (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
        have hf : ∀ᶠ s : ℝ in 𝓝[<] r, F s < b :=
          (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hrb)
        filter_upwards [hp, self_mem_nhdsWithin, hf] with s hs hsr hfs
        exact ⟨hs, hsr, hfs⟩
      obtain ⟨s, hs, hsr, hfs⟩ := hnear.exists
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hsr
      have hqpos : 0 < q := by exact_mod_cast hs.trans hsq
      let qp : PositiveRat := ⟨q, hqpos⟩
      have hgb : g qp < b :=
        (le_csSup (rightValues_bddAbove hganti hs) (show g qp ∈ rightValues g s from
          ⟨qp, hsq, rfl⟩)).trans_lt hfs
      filter_upwards [(hq qp).eventually (gt_mem_nhds hgb)] with n hn
      exact (hanti (sigma n) (by
        change (0 : ℝ) < (q : ℝ)
        exact_mod_cast hqpos) hr hqr.le).trans_lt hn

end TfcTf000.Window32Profile
end
end

section
-- Selected support from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Unneeded normalized-ground developments are omitted.

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

def window32_zeroParameters (N : ℕ) (p q alpha : ℝ) : Parameters := ⟨N, alpha, p, q⟩

def window32_unitVolume (N : ℕ) : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)

theorem window32_unitVolume_pos (N : ℕ) : 0 < window32_unitVolume N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos (lebesgue N) 0 zero_lt_one).ne'
    measure_ball_lt_top.ne

theorem window32_interaction_eq_window32_pairEnergy {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) :
    interaction params w = window32_pairEnergy (rieszKernel params.N params.alpha)
      (absPow params.p w) (absPow params.p w) := by
  simpa only [window32_pairEnergy, window32_pairIntegrand, mul_assoc] using hw.interaction_eq_coulomb hp

end TfcTf000.AlphaZero

namespace TfcTf000.Window32Profile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- A centered radial decreasing AE representative, with no origin bound,
continuity, support or Euler equation condition. -/
def CenteredRadial {N : ℕ} (rho : Profile N) : Prop :=
  ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧
    (∀ r : ℝ, 0 < r → 0 ≤ U r) ∧
    rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U

/-- The actual nonnegative root, insensitive to null representative changes. -/
def densityRoot {N : ℕ} (p : ℝ) (rho : Profile N) : Profile N :=
  absPow (N := N) (1 / p) rho

/-- The actual Euclidean ball volume, with the original unit-ball constant. -/
theorem ball_real_eq {N : ℕ} {R : ℝ} (hR : 0 < R) :
    (lebesgue N).real (Metric.ball (0 : Space N) R) =
      R ^ N * AlphaZero.window32_unitVolume N := by
  have h := Measure.addHaar_ball_of_pos (lebesgue N) (0 : Space N) hR
  simpa only [measureReal_def, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR.le _), AlphaZero.window32_unitVolume]
    using congrArg ENNReal.toReal h

theorem ball_real_pos {N : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  rw [ball_real_eq hR]
  exact mul_pos (pow_pos hR _) (AlphaZero.window32_unitVolume_pos N)

/-- Monotonicity pays a lower bound on the ACTUAL power integral on B_R.
Null representatives and the exceptional origin are handled explicitly. -/
theorem radial_power_integral_bound {N : ℕ} {r R : ℝ} {rho : Profile N}
    {U : ℝ → ℝ} (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hmem : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hanti : AntitoneOn U (Ioi 0)) (hnonneg : ∀ s : ℝ, 0 < s → 0 ≤ U s)
    (hrepr : rho =ᵐ[lebesgue N] OriginalRearrangement.radialRepresentative (N := N) U) :
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) ≤ localLq r rho := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hp : Integrable (absPow r rho) (lebesgue N) := by
    change Integrable (fun x : Space N => |rho x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hc : IntegrableOn (fun _ : Space N => U R ^ r)
      (Metric.ball (0 : Space N) R) (lebesgue N) :=
    integrableOn_const measure_ball_lt_top.ne
  have hi := hc.integrable_indicator measurableSet_ball
  have hpoint : (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) ≤ᵐ[lebesgue N]
      absPow r rho := by
    filter_upwards [hne, hrepr] with x hxne hxrep
    by_cases hx : x ∈ Metric.ball (0 : Space N) R
    · rw [indicator_of_mem hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [absPow, hxrep, OriginalRearrangement.radialRepresentative, if_neg hxne,
        abs_of_nonneg (hnonneg _ hxpos)]
      exact Real.rpow_le_rpow (hnonneg _ hR) (hanti hxpos hR hxR.le) hr.le
    · rw [indicator_of_notMem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
  calc
    U R ^ r * (lebesgue N).real (Metric.ball (0 : Space N) R) =
        ∫ x, (Metric.ball (0 : Space N) R).indicator (fun _ => U R ^ r) x ∂lebesgue N := by
      rw [integral_indicator_const (U R ^ r) measurableSet_ball, smul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∫ x, absPow r rho x ∂lebesgue N := integral_mono_ae hi hp hpoint
    _ = localLq r rho := rfl

/-- A countable exceptional set of radial discontinuities is genuinely null
in the original spatial Lebesgue measure, including N = 1. -/
theorem countable_radii_null {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    lebesgue N ((fun x : Space N => ‖x‖) ⁻¹' E) = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hset : ((fun x : Space N => ‖x‖) ⁻¹' E) =
      ⋃ r ∈ E, Metric.sphere (0 : Space N) r := by
    ext x
    simp only [mem_preimage, mem_iUnion, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro hx
      exact ⟨‖x‖, hx, rfl⟩
    · rintro ⟨r, hr, hx⟩
      rw [hx]
      exact hr
  rw [hset]
  exact (measure_biUnion_null_iff hE).2 (fun r _ => Measure.addHaar_sphere (lebesgue N) 0 r)

theorem ae_norm_not_mem_countable {N : ℕ} (hN : 1 ≤ N) {E : Set ℝ} (hE : E.Countable) :
    ∀ᵐ x ∂lebesgue N, ‖x‖ ∉ E :=
  measure_eq_zero_iff_ae_notMem.mp (countable_radii_null hN hE)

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

/-- Actual generic AE transport for the frozen signed pair integrand. -/
theorem window32_pairIntegrand_congr_ae {N : ℕ} {rho eta : Profile N}
    (h : rho =ᵐ[lebesgue N] eta) (K : Profile N) :
    AlphaZero.window32_pairIntegrand K rho rho =ᵐ[(lebesgue N).prod (lebesgue N)]
      AlphaZero.window32_pairIntegrand K eta eta := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hf := (MeasureTheory.Measure.quasiMeasurePreserving_fst
    (μ := lebesgue N) (ν := lebesgue N)).ae h
  have hs := (MeasureTheory.Measure.quasiMeasurePreserving_snd
    (μ := lebesgue N) (ν := lebesgue N)).ae h
  filter_upwards [hf, hs] with z hzf hzs
  simp only [AlphaZero.window32_pairIntegrand, hzf, hzs]

/-- An actual finite power is integrable for every positive exponent. -/
theorem finite_power_integrable {N : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Profile N} (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r f) (lebesgue N) := by
  change Integrable (fun x : Space N => |f x| ^ r) (lebesgue N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top

/-- The WHOLE original fixed critical parameter interval, not only the
smaller endpoint-estimate window. -/
theorem criticalParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p alpha : ℝ}
    (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) :
    (AlphaZero.window32_zeroParameters N p (2 * p) alpha).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp0 : 0 < p := zero_lt_one.trans hp
  change 1 ≤ N ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
    ((N : ℝ) + alpha) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + alpha) < 2 * p
  refine ⟨hN, ha, haN, ?_, ?_⟩
  · rw [div_lt_iff₀ hn]
    nlinarith
  · rw [div_lt_iff₀ (add_pos hn ha)]
    nlinarith [mul_pos ha hp0]

/-- Literal original Gamma-Riesz density interaction. All supporting
finiteness theorems below identify this actual real integral. -/
def rieszDensityEnergy (N : ℕ) (alpha : ℝ) (rho : Profile N) : ℝ :=
  AlphaZero.window32_pairEnergy (rieszKernel N alpha) rho rho

/-- Only finite power membership is needed at m=2/p, including m<1. -/
theorem partial_root_memLp_two {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) :
    MemLp (densityRoot p rho) 2 (lebesgue N) := by
  have he : (2 / p) / (1 / p) = (2 : ℝ) := by field_simp [hp.ne']
  have h := memLp_absPow (one_div_pos.mpr hp) hm
  simpa only [he, ENNReal.ofReal_ofNat, densityRoot] using h

theorem partial_root_memLp_2p {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (h2 : MemLp rho 2 (lebesgue N)) :
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N) := by
  have he : (2 : ℝ) / (1 / p) = 2 * p := by field_simp [hp.ne']
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using h2
  have h := memLp_absPow (N := N) (rho := rho) (r := 2) (s := 1 / p)
    (one_div_pos.mpr hp) htwo
  simpa only [he, densityRoot] using h

/-- Actual original-domain membership, without either prescribed moment. -/
theorem partial_root_admissible {N : ℕ} {p : ℝ} (hp : 0 < p) {rho : Profile N}
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (alpha : ℝ) :
    AdmissibleFunction (AlphaZero.window32_zeroParameters N p (2 * p) alpha) (densityRoot p rho) := by
  change MemLp (densityRoot p rho) 2 (lebesgue N) ∧
    MemLp (densityRoot p rho) (ENNReal.ofReal (2 * p)) (lebesgue N)
  exact ⟨partial_root_memLp_two hp hm, partial_root_memLp_2p hp h2⟩

/-- The actual finite-alpha pair, for the density before mass recovery itself, is integrable
in the full original domain; no Riesz finiteness oracle is supplied. -/
theorem partial_density_riesz_pair_integrable {N : ℕ} {p alpha : ℝ}
    (hparams : (AlphaZero.window32_zeroParameters N p (2 * p) alpha).IsAdmissible)
    {rho : Profile N} (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) :
    Integrable (AlphaZero.window32_pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hp : 0 < p := hparams.p_pos
  have hroot := partial_root_admissible hp hm h2 alpha
  have hraw : Integrable (AlphaZero.window32_pairIntegrand (rieszKernel N alpha)
      (absPow p (densityRoot p rho)) (absPow p (densityRoot p rho)))
      ((lebesgue N).prod (lebesgue N)) := by
    exact (hroot.coulomb_integrable hparams).congr (Eventually.of_forall fun z => by
      change absPow p (densityRoot p rho) z.1 *
        (rieszKernel N alpha (z.1 - z.2) * absPow p (densityRoot p rho) z.2) =
        absPow p (densityRoot p rho) z.1 * rieszKernel N alpha (z.1 - z.2) *
          absPow p (densityRoot p rho) z.2
      ring)
  exact hraw.congr (window32_pairIntegrand_congr_ae
    (densityRoot_density_ae hp hnonnegative) (rieszKernel N alpha))

end TfcTf000.Window32Profile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual positive-superlevel distribution and the standard inverse levels

F042 / TF029, the classical Schwarz habitation dependency in original
Section 1. Every needed original density has finite L2 moment. Its actual
positive superlevels are finite; integer tails vanish and continuity of
measure gives the strict inverse relation for EVERY nonnegative threshold.
No original ground, target rearrangement or equimeasurability is assumed.
Non-strict Riesz comparison remains a distinct analytic obligation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Window32Profile

/-- The literal positive-superlevel distribution, including infinite values
at nonpositive thresholds when the original whole space has infinite mass. -/
def superlevelDistribution {N : ℕ} (rho : Profile N) (t : ℝ) : ℝ≥0∞ :=
  lebesgue N {x | t < rho x}

theorem superlevelDistribution_antitone {N : ℕ} (rho : Profile N) :
    Antitone (superlevelDistribution rho) := by
  intro s t hst
  exact measure_mono (fun x hx => hst.trans_lt hx)

/-- Finite L2 moment gives actual finite positive-superlevel measure. -/
theorem superlevelDistribution_lt_top {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    superlevelDistribution rho t < ∞ := by
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho
  have hi : Integrable (fun x : Space N => |rho x| ^ (2 : ℕ)) (lebesgue N) := by
    have hpI := finite_power_integrable (by norm_num : (0 : ℝ) < 2) htwo
    change Integrable (fun x : Space N => |rho x| ^ (2 : ℝ)) (lebesgue N) at hpI
    simpa only [Real.rpow_two] using hpI
  have hs : {x : Space N | t < rho x} ⊆ {x | t ^ (2 : ℕ) < |rho x| ^ (2 : ℕ)} := by
    intro x hx
    have hxpos : 0 < rho x := ht.trans hx
    change t ^ (2 : ℕ) < |rho x| ^ (2 : ℕ)
    rw [abs_of_pos hxpos]
    exact pow_lt_pow_left₀ hx ht.le (by decide : (2 : ℕ) ≠ 0)
  exact (measure_mono hs).trans_lt (hi.measure_gt_lt_top (sq_pos_of_pos ht))

/-- Actual integer superlevel measures tend to zero; no vanishing-at-infinity
or level-set hypothesis is supplied. -/
theorem superlevelDistribution_integer_tendsto_zero {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    Tendsto (fun n : ℕ => superlevelDistribution rho ((n : ℝ) + 1))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  let s : ℕ → Set (Space N) := fun n => {x | (n : ℝ) + 1 < rho x}
  have hs (n : ℕ) : NullMeasurableSet (s n) (lebesgue N) :=
    hrho.aemeasurable.nullMeasurableSet_preimage (s := Ioi ((n : ℝ) + 1)) measurableSet_Ioi
  have hanti : Antitone s := by
    intro i j hij x hx
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    change (i : ℝ) + 1 < rho x
    change (j : ℝ) + 1 < rho x at hx
    linarith
  have hfinite : ∃ n, lebesgue N (s n) ≠ ∞ := by
    refine ⟨0, ?_⟩
    simpa only [s, superlevelDistribution, Nat.cast_zero, zero_add] using
      (superlevelDistribution_lt_top hrho (by norm_num : (0 : ℝ) < 1)).ne
  have hempty : (⋂ n, s n) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (rho x)
      have hxn : (n : ℝ) + 1 < rho x := mem_iInter.mp hx n
      exfalso
      linarith
    · intro hx
      exact False.elim hx
  have h := tendsto_measure_iInter_atTop (μ := lebesgue N) hs hanti hfinite
  rw [hempty, measure_empty] at h
  simpa only [s, superlevelDistribution, Function.comp_def] using h

/-- Continuity from below gives a STRICT upper threshold whenever an actual
superlevel volume strictly exceeds v. Infinite zero-level volume is allowed. -/
theorem superlevelDistribution_right_strict {N : ℕ} (rho : Profile N)
    {t : ℝ} {v : ℝ≥0∞} (hv : v < superlevelDistribution rho t) :
    ∃ s : ℝ, t < s ∧ v < superlevelDistribution rho s := by
  let s : ℕ → Set (Space N) := fun n => {x | t + 1 / ((n : ℝ) + 1) < rho x}
  have hmono : Monotone s := by
    intro i j hij x hx
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) hcast
    change t + 1 / ((j : ℝ) + 1) < rho x
    change t + 1 / ((i : ℝ) + 1) < rho x at hx
    linarith
  have hunion : (⋃ n, s n) = {x | t < rho x} := by
    ext x
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      change t + 1 / ((n : ℝ) + 1) < rho x at hn
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < rho x - t :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (sub_pos.mpr hx))
      obtain ⟨n, hn⟩ := hsmall.exists
      refine ⟨n, ?_⟩
      change t + 1 / ((n : ℝ) + 1) < rho x
      linarith
  have hdist : superlevelDistribution rho t =
      ⨆ n : ℕ, superlevelDistribution rho (t + 1 / ((n : ℝ) + 1)) := by
    change lebesgue N {x | t < rho x} = ⨆ n : ℕ, lebesgue N (s n)
    rw [← hunion]
    exact hmono.measure_iUnion
  rw [hdist] at hv
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hv
  refine ⟨t + 1 / ((n : ℝ) + 1), ?_, hn⟩
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The standard nonnegative inverse-level set, with zero inserted so its
real supremum has a nonempty defining set at EVERY positive volume. -/
def quantileLevels {N : ℕ} (rho : Profile N) (v : ℝ≥0∞) : Set ℝ :=
  insert 0 {t | 0 < t ∧ v < superlevelDistribution rho t}

def distributionQuantile {N : ℕ} (rho : Profile N) (v : ℝ≥0∞) : ℝ :=
  sSup (quantileLevels rho v)

theorem quantileLevels_bddAbove {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {v : ℝ≥0∞} (hv : 0 < v) :
    BddAbove (quantileLevels rho v) := by
  obtain ⟨n, hn⟩ := ((superlevelDistribution_integer_tendsto_zero hrho).eventually
    (gt_mem_nhds hv)).exists
  refine ⟨(n : ℝ) + 1, ?_⟩
  intro t ht
  rcases mem_insert_iff.mp ht with ht | ht
  · rw [ht]
    positivity
  · by_contra hle
    have hnt : (n : ℝ) + 1 < t := lt_of_not_ge hle
    have hdist := superlevelDistribution_antitone rho hnt.le
    exact lt_asymm (ht.2.trans_le hdist) hn

theorem distributionQuantile_nonnegative {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {v : ℝ≥0∞} (hv : 0 < v) :
    0 ≤ distributionQuantile rho v :=
  le_csSup (quantileLevels_bddAbove hrho hv) (mem_insert 0 _)

/-- Actual inverse distribution is decreasing on all positive volumes. -/
theorem distributionQuantile_antitoneOn {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    AntitoneOn (distributionQuantile rho) (Ioi 0) := by
  intro v hv w hw hvw
  apply csSup_le_csSup (quantileLevels_bddAbove hrho hv) (insert_nonempty 0 _)
  intro t ht
  rcases mem_insert_iff.mp ht with ht | ht
  · exact mem_insert_iff.mpr (Or.inl ht)
  · exact mem_insert_iff.mpr (Or.inr ⟨ht.1, hvw.trans_lt ht.2⟩)

/-- The EXACT strict inverse relation at every nonnegative threshold.
No continuity or rearrangement relation is assumed as an input. -/
theorem lt_distributionQuantile_iff {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {v : ℝ≥0∞} (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    t < distributionQuantile rho v ↔ v < superlevelDistribution rho t := by
  have hbd := quantileLevels_bddAbove hrho hv
  constructor
  · intro h
    obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbd (insert_nonempty 0 _)).mp h
    rcases mem_insert_iff.mp hs with hs | hs
    · subst s
      exact False.elim ((not_lt_of_ge ht) hts)
    · exact hs.2.trans_le (superlevelDistribution_antitone rho hts.le)
  · intro h
    obtain ⟨s, hts, hvs⟩ := superlevelDistribution_right_strict rho h
    exact hts.trans_le (le_csSup hbd (mem_insert_iff.mpr
      (Or.inr ⟨ht.trans_lt hts, hvs⟩)))

end TfcTf000.Window32Profile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual generic Schwarz habitation and all positive-power moment preservation

F042 / TF029, the classical rearrangement dependency of original Section 1.
Actual inverse superlevels are represented by balls of the SAME finite
Lebesgue volume, with a harmless zero-origin value. This pays the existing
F029 criterion for EVERY nonnegative AE L2 density, before any ground exists.
The canonical frozen schwarzRearrangement is reused. Layer cake preserves
EVERY positive power and the whole original DensityClass, including m<1.
Non-strict Riesz interaction comparison is NOT inferred from habitation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Window32Profile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- Radius of the genuine Euclidean ball of a finite prescribed volume. -/
def volumeRadius (N : ℕ) (v : ℝ≥0∞) : ℝ :=
  (v.toReal / AlphaZero.window32_unitVolume N) ^ ((N : ℝ)⁻¹)

theorem volumeRadius_zero {N : ℕ} (hN : 1 ≤ N) : volumeRadius N 0 = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  simp only [volumeRadius, ENNReal.toReal_zero, zero_div,
    Real.zero_rpow (inv_pos.mpr hNr).ne']

theorem volumeRadius_pos {N : ℕ} {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    0 < volumeRadius N v :=
  Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos hv hvt) (AlphaZero.window32_unitVolume_pos N)) _

theorem volumeRadius_pow {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0∞}
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    volumeRadius N v ^ N = v.toReal / AlphaZero.window32_unitVolume N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [volumeRadius, ← Real.rpow_natCast]
  exact Real.rpow_inv_rpow (div_pos (ENNReal.toReal_pos hv hvt)
    (AlphaZero.window32_unitVolume_pos N)).le hNr.ne'

/-- Every finite volume, INCLUDING ZERO, has its actual ball representative. -/
theorem volumeRadius_ball_measure {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    lebesgue N (Metric.ball (0 : Space N) (volumeRadius N v)) = v := by
  by_cases hv : v = 0
  · rw [hv, volumeRadius_zero hN, Metric.ball_zero, measure_empty]
  · have hR := volumeRadius_pos (N := N) hv hvt
    have hreal : (lebesgue N).real (Metric.ball (0 : Space N) (volumeRadius N v)) = v.toReal := by
      rw [ball_real_eq hR, volumeRadius_pow hN hv hvt]
      field_simp [(AlphaZero.window32_unitVolume_pos N).ne']
    apply (ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne hvt).mp
    exact hreal

/-- Actual volume coordinate inverts to the literal radius comparison. -/
theorem ball_volume_lt_iff_radius_lt {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    (hR : 0 < R) {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    lebesgue N (Metric.ball (0 : Space N) R) < v ↔ R < volumeRadius N v := by
  by_cases hv : v = 0
  · rw [hv, volumeRadius_zero hN]
    simp only [not_lt_zero, not_lt_of_ge hR.le]
  · have hRvol := volumeRadius_pos (N := N) hv hvt
    have hvreal : v.toReal = volumeRadius N v ^ N * AlphaZero.window32_unitVolume N := by
      rw [volumeRadius_pow hN hv hvt]
      field_simp [(AlphaZero.window32_unitVolume_pos N).ne']
    rw [← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne hvt]
    change (lebesgue N).real (Metric.ball (0 : Space N) R) < v.toReal ↔ _
    rw [ball_real_eq hR, hvreal, mul_lt_mul_iff_left₀ (AlphaZero.window32_unitVolume_pos N)]
    exact pow_lt_pow_iff_left₀ hR.le hRvol.le (by omega : N ≠ 0)

/-- A CONSTRUCTION witnessing the existing criterion; the canonical operator
continues to be frozen OriginalRearrangement.schwarzRearrangement. -/
def quantileRadialProfile {N : ℕ} (rho : Profile N) (R : ℝ) : ℝ :=
  distributionQuantile rho (lebesgue N (Metric.ball (0 : Space N) R))

def quantileRadialRepresentative {N : ℕ} (rho : Profile N) : Profile N :=
  OriginalRearrangement.radialRepresentative (quantileRadialProfile rho)

theorem quantileRadialProfile_nonnegative {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {R : ℝ} (hR : 0 < R) :
    0 ≤ quantileRadialProfile rho R :=
  distributionQuantile_nonnegative hrho (Metric.measure_ball_pos (lebesgue N) 0 hR)

theorem quantileRadialProfile_antitoneOn {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    AntitoneOn (quantileRadialProfile rho) (Ioi 0) := by
  intro R hR S hS hRS
  exact distributionQuantile_antitoneOn hrho
    (Metric.measure_ball_pos (lebesgue N) 0 hR)
    (Metric.measure_ball_pos (lebesgue N) 0 hS)
    (measure_mono (Metric.ball_subset_ball hRS))

theorem quantileRadialRepresentative_nonnegative {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) (x : Space N) :
    0 ≤ quantileRadialRepresentative rho x :=
  OriginalRearrangement.radialRepresentative_nonnegative
    (fun _ hR => quantileRadialProfile_nonnegative hrho hR) x

/-- Exact positive superlevels are centered balls minus the harmless origin. -/
theorem quantileRadialRepresentative_superlevel_eq {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    {x | t < quantileRadialRepresentative rho x} =
      Metric.ball (0 : Space N) (volumeRadius N (superlevelDistribution rho t)) \ {0} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [quantileRadialRepresentative, OriginalRearrangement.radialRepresentative,
      not_lt_of_ge ht.le]
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hvol : 0 < lebesgue N (Metric.ball (0 : Space N) ‖x‖) :=
      Metric.measure_ball_pos (lebesgue N) 0 hnorm
    simp only [mem_setOf_eq, quantileRadialRepresentative,
      OriginalRearrangement.radialRepresentative, hx, if_false, quantileRadialProfile,
      Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff,
      hx, not_false_eq_true, and_true]
    rw [lt_distributionQuantile_iff hrho hvol ht.le,
      ball_volume_lt_iff_radius_lt hN hnorm (superlevelDistribution_lt_top hrho ht).ne]

/-- Genuine measurability follows from the actual level-set construction;
zero thresholds use a COUNTABLE positive-level union. -/
theorem quantileRadialRepresentative_measurable {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) :
    Measurable (quantileRadialRepresentative rho) := by
  apply measurable_of_Ioi
  intro t
  change MeasurableSet {x | t < quantileRadialRepresentative rho x}
  by_cases ht : 0 < t
  · rw [quantileRadialRepresentative_superlevel_eq hN hrho ht]
    exact measurableSet_ball.diff (measurableSet_singleton (0 : Space N))
  · by_cases htneg : t < 0
    · have huniv : {x : Space N | t < quantileRadialRepresentative rho x} = univ := by
        ext x
        simp only [mem_setOf_eq, mem_univ, iff_true]
        exact htneg.trans_le (quantileRadialRepresentative_nonnegative hrho x)
      rw [huniv]
      exact MeasurableSet.univ
    · have htzero : t = 0 := le_antisymm (le_of_not_gt ht) (le_of_not_gt htneg)
      subst t
      have hunion : {x : Space N | 0 < quantileRadialRepresentative rho x} =
          ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) < quantileRadialRepresentative rho x} := by
        ext x
        simp only [mem_setOf_eq, mem_iUnion]
        constructor
        · intro hx
          have hsmall : ∀ᶠ n : ℕ in atTop,
              1 / ((n : ℝ) + 1) < quantileRadialRepresentative rho x :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hx)
          exact hsmall.exists
        · rintro ⟨n, hn⟩
          exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hn
      rw [hunion]
      apply MeasurableSet.iUnion
      intro n
      rw [quantileRadialRepresentative_superlevel_eq hN hrho
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      exact measurableSet_ball.diff (measurableSet_singleton (0 : Space N))

/-- Actual equimeasurability at EVERY positive real threshold. -/
theorem quantileRadialRepresentative_superlevel_measure {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    lebesgue N {x | t < quantileRadialRepresentative rho x} =
      lebesgue N {x | t < rho x} := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [quantileRadialRepresentative_superlevel_eq hN hrho ht,
    measure_sdiff_null (by simpa only [lebesgue] using
      (measure_singleton (0 : Space N) : volume {(0 : Space N)} = 0))]
  exact volumeRadius_ball_measure hN (superlevelDistribution_lt_top hrho ht).ne

/-- Generic classical Schwarz habitation BEFORE any ground or maximizer is
known. This pays the existing frozen criterion, not a weakened replacement. -/
theorem generic_schwarz_habitation {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) (hnn : NonnegativeAE rho) :
    ∃ v : Profile N, OriginalRearrangement.IsSymmetricDecreasingRearrangement rho v := by
  refine ⟨quantileRadialRepresentative rho, hrho.aemeasurable, hnn,
    fun _ ht => superlevelDistribution_lt_top hrho ht,
    (quantileRadialRepresentative_measurable hN hrho).aemeasurable,
    quantileRadialRepresentative_nonnegative hrho, ?_, ?_⟩
  · refine ⟨quantileRadialProfile rho, quantileRadialProfile_antitoneOn hrho,
      fun _ hR => quantileRadialProfile_nonnegative hrho hR, ?_⟩
    intro x hx
    simp only [quantileRadialRepresentative, OriginalRearrangement.radialRepresentative, if_neg hx]
  · intro t ht
    exact quantileRadialRepresentative_superlevel_measure hN hrho ht

/-- The EXISTING canonical choice now has its exact criterion for every
nonnegative AE L2 density, without a supplied-minimizer premise. -/
theorem schwarzRearrangement_spec_of_nonnegative_memLp_two {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) (hnn : NonnegativeAE rho) :
    OriginalRearrangement.IsSymmetricDecreasingRearrangement rho
      (OriginalRearrangement.schwarzRearrangement rho) :=
  OriginalRearrangement.schwarzRearrangement_spec (generic_schwarz_habitation hN hrho hnn)

end TfcTf000.Window32Profile

namespace TfcTf000.OriginalRearrangement

open Window32Profile

/-- Layer cake turns the exact standard criterion into preservation of
EVERY positive power, including r<1 and infinite source integrals. -/
theorem IsSymmetricDecreasingRearrangement.window32_lintegral_absPow_eq {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ENNReal.ofReal (absPow r g x) ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r f x) ∂lebesgue N := by
  have hsrc : (∫⁻ x, ENNReal.ofReal (absPow r f x) ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [h.source_nonnegative] with x hx
    simp only [absPow, abs_of_nonneg hx]
  have htgt : (∫⁻ x, ENNReal.ofReal (absPow r g x) ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (g x ^ r) ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [absPow, abs_of_nonneg (h.target_nonnegative x)]
  rw [htgt, hsrc,
    lintegral_rpow_eq_lintegral_meas_lt_mul (lebesgue N)
      (Eventually.of_forall h.target_nonnegative) h.target_measurable hr,
    lintegral_rpow_eq_lintegral_meas_lt_mul (lebesgue N)
      h.source_nonnegative h.source_measurable hr]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  rw [h.superlevel_measure t ht]

/-- Finite positive powers are ACTUALLY integrable after rearrangement. -/
theorem IsSymmetricDecreasingRearrangement.window32_integrable_absPow {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r g) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow r g) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |g x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (h.target_measurable.norm.pow_const r).aestronglyMeasurable
  have hn : ∀ᵐ x ∂lebesgue N, 0 ≤ absPow r g x :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖absPow r g x‖ ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r g x) ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  refine ⟨hmeas, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  rw [hnorm, h.window32_lintegral_absPow_eq hr,
    ← ofReal_integral_eq_lintegral_ofReal (finite_power_integrable hr hf)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

/-- Actual finite-power domain preservation at EVERY r>0. -/
theorem IsSymmetricDecreasingRearrangement.window32_memLp {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    MemLp g (ENNReal.ofReal r) (lebesgue N) := by
  have hi := h.window32_integrable_absPow hr hf
  apply (integrable_norm_rpow_iff h.target_measurable.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).mp
  change Integrable (fun x : Space N => |g x| ^ r) (lebesgue N) at hi
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using hi

/-- The exact original real moment, not merely its formal totalized expression. -/
theorem IsSymmetricDecreasingRearrangement.window32_localLq_eq {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    localLq r g = localLq r f := by
  have hi := h.window32_integrable_absPow hr hf
  have hfI := finite_power_integrable hr hf
  have hn (u : Profile N) : ∀ᵐ x ∂lebesgue N, 0 ≤ absPow r u x :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [localLq, localLq,
    integral_eq_lintegral_of_nonneg_ae (hn g) hi.1,
    integral_eq_lintegral_of_nonneg_ae (hn f) hfI.1,
    h.window32_lintegral_absPow_eq hr]

end TfcTf000.OriginalRearrangement
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual compactness of the finite inward-polarization test orbit

F042 / TF029's classical non-strict rearrangement dependency. Burchard's
bound source Lemma 2.5 and Proposition 2.13 first use continuous compact
test functions. Here their dense Lipschitz subclass has the SAME constant,
finite support ball and value bound after EVERY finite inward polarization.
Actual Arzela-Ascoli on the genuine closed ball gives a uniform subsequence
on the WHOLE original Euclidean space. No assumed orbit compactness,
rearrangement convergence, original ground or optimizer is a premise.
The general finite-power approximation and Riesz comparison remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.Window32Profile

open HalfspacePolarization PolarizationOrbit

/-- The frozen actual affine reflection is a Euclidean isometry. -/
theorem reflection_isometry {N : ℕ} (n : Space N) (t : ℝ) :
    Isometry (reflection n t) :=
  Isometry.of_dist_eq fun x y => by
    simp only [dist_eq_norm, reflection_sub_norm]

/-- The same actual reflection gives the origin-side norm comparison. -/
theorem inward_reflection_norm_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : t ≤ 0) {x : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) :
    ‖x‖ ≤ ‖reflection n t x‖ := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simp only [sub_zero, inner_zero_right] at hg
  rw [heq] at hg
  have hprod : 0 ≤ 4 * (⟪n, x⟫_ℝ - t) * (0 - t) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (sub_nonneg.mpr ht)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

/-- Cross-plane reflected distances are no larger than the original
distance. This pays the mixed-side part of the continuity-modulus proof. -/
theorem cross_plane_reflection_dist_le {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} {x y : Space N} (hx : t ≤ ⟪n, x⟫_ℝ) (hy : ⟪n, y⟫_ℝ ≤ t) :
    dist x (reflection n t y) ≤ dist x y := by
  have hyr : t ≤ ⟪n, reflection n t y⟫_ℝ := by
    rw [reflection_height hn]
    linarith
  have h := closed_same_side_distance_le hn hx hyr
  simpa only [reflection_involutive n t y, dist_eq_norm] using h

/-- Actual polarization preserves the SAME Lipschitz constant, with
mixed-side points paid by the genuine Euclidean reflected distances. -/
theorem polarize_lipschitz {N : ℕ} {K : NNReal} {f : Profile N}
    (hf : LipschitzWith K f) {n : Space N} (hn : ‖n‖ = 1) (t : ℝ) :
    LipschitzWith K (polarize n t f) := by
  have hreflection := reflection_isometry n t
  have hfr : LipschitzWith K (fun x => f (reflection n t x)) := by
    simpa only [Function.comp_def, mul_one] using hf.comp hreflection.lipschitz
  have hmax : LipschitzWith K (fun x => max (f x) (f (reflection n t x))) := by
    simpa only [max_self] using hf.max hfr
  have hmin : LipschitzWith K (fun x => min (f x) (f (reflection n t x))) := by
    simpa only [max_self] using hf.min hfr
  have hcross (x y : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) (hy : ⟪n, y⟫_ℝ ≤ t) :
      dist (polarize n t f x) (polarize n t f y) ≤ (K : ℝ) * dist x y := by
    have hxy := cross_plane_reflection_dist_le hn hx hy
    have hxy' : dist (reflection n t x) y ≤ dist x y := by
      have heq := hreflection.dist_eq x (reflection n t y)
      rw [reflection_involutive n t y] at heq
      rw [heq]
      exact hxy
    rcases polarize_eq_one_of_pair n t f x with hpx | hpx <;>
      rcases polarize_eq_one_of_pair n t f y with hpy | hpy
    · rw [hpx, hpy]
      exact hf.dist_le_mul x y
    · rw [hpx, hpy]
      exact (hf.dist_le_mul x (reflection n t y)).trans
        (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)
    · rw [hpx, hpy]
      exact (hf.dist_le_mul (reflection n t x) y).trans
        (mul_le_mul_of_nonneg_left hxy' K.coe_nonneg)
    · rw [hpx, hpy]
      simpa only [hreflection.dist_eq] using hf.dist_le_mul (reflection n t x) (reflection n t y)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ side n t
  · by_cases hy : y ∈ side n t
    · simpa only [polarize, if_pos hx, if_pos hy] using hmax.dist_le_mul x y
    · have hxt : t ≤ ⟪n, x⟫_ℝ := le_of_lt hx
      have hyt : ⟪n, y⟫_ℝ ≤ t := le_of_not_gt hy
      exact hcross x y hxt hyt
  · by_cases hy : y ∈ side n t
    · have hyt : t ≤ ⟪n, y⟫_ℝ := le_of_lt hy
      have hxt : ⟪n, x⟫_ℝ ≤ t := le_of_not_gt hx
      simpa only [dist_comm] using hcross y x hyt hxt
    · simpa only [polarize, if_neg hx, if_neg hy] using hmin.dist_le_mul x y

/-- The source's origin-preferred polarization preserves the SAME actual
support ball; no larger support bound is silently substituted. -/
theorem polarize_zero_exterior {N : ℕ} {f : Profile N} {R : ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, R < ‖x‖ → polarize n t f x = 0 := by
  intro x hx
  have hfx := hsupport x hx
  by_cases hside : x ∈ side n t
  · have hnorm := inward_reflection_norm_le hn ht (le_of_lt hside)
    have hfr := hsupport (reflection n t x) (hx.trans_le hnorm)
    simp only [polarize, if_pos hside, hfx, hfr, max_self]
  · simp only [polarize, if_neg hside, hfx, min_eq_left (hnn (reflection n t x))]

/-- Both pointwise nonnegative value bounds are ACTUALLY preserved. -/
theorem polarize_value_bounds {N : ℕ} {f : Profile N} {B : ℝ}
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (n : Space N) (t : ℝ) :
    ∀ x, 0 ≤ polarize n t f x ∧ polarize n t f x ≤ B := by
  intro x
  rcases polarize_eq_one_of_pair n t f x with h | h
  · rw [h]
    exact hf x
  · rw [h]
    exact hf (reflection n t x)

/-- Literal finite inward iterates of the frozen max/min operator. The
empty word is included and each step pays its actual unit normal. -/
inductive FiniteInwardPolarization {N : ℕ} (f : Profile N) : Profile N → Prop
  | refl : FiniteInwardPolarization f f
  | step {g : Profile N} (hg : FiniteInwardPolarization f g)
      (n : Space N) (t : ℝ) (hn : ‖n‖ = 1) (ht : t ≤ 0) :
      FiniteInwardPolarization f (polarize n t g)

/-- Every finite word preserves the same source test-class constants. -/
theorem FiniteInwardPolarization.test_class {N : ℕ} {f g : Profile N}
    (h : FiniteInwardPolarization f g) {K : NNReal} {B R : ℝ}
    (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) :
    LipschitzWith K g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      (∀ x, R < ‖x‖ → g x = 0) := by
  induction h with
  | refl => exact ⟨hf, hB, hR⟩
  | @step g hg n t hn ht ih =>
    exact ⟨polarize_lipschitz ih.1 hn t, polarize_value_bounds ih.2.1 n t,
      polarize_zero_exterior (fun x => (ih.2.1 x).1) ih.2.2 hn ht⟩

/-- Actual Arzela-Ascoli, on the literal compact closed support ball,
produces a whole-space uniform subsequence for ANY finite inward orbit
sequence. Continuity, nonnegative bounds and the zero exterior of the
limit are derived. No rearrangement or Riesz-limit oracle is supplied. -/
theorem finite_inward_orbit_uniform_subsequence {N : ℕ} {f : Profile N}
    {K : NNReal} {B R : ℝ} (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hR : ∀ x, R < ‖x‖ → f x = 0)
    {g : ℕ → Profile N} (hg : ∀ n, FiniteInwardPolarization f (g n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      TendstoUniformly (fun n => g (sigma n)) v atTop := by
  classical
  let S : Set (Space N) := Metric.closedBall (0 : Space N) R
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space N) R)
  have hdata (n : ℕ) := (hg n).test_class hf hB hR
  let u : ℕ → BoundedContinuousFunction S ℝ := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun x => g n x, (hdata n).1.continuous.comp continuous_subtype_val⟩
  let A : Set (BoundedContinuousFunction S ℝ) := {w | LipschitzWith K (w : S → ℝ) ∧ ∀ x, w x ∈ Icc (0 : ℝ) B}
  have hmod : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul (K : ℝ))
  have hequi : Equicontinuous ((↑) : A → S → ℝ) :=
    Metric.equicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r) hmod
      ((↑) : A → S → ℝ) (fun x y w => w.2.1.dist_le_mul x y)
  have hcompact : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Icc (0 : ℝ) B) isCompact_Icc A (fun w x hw => hw.2 x) hequi
  have hu (n : ℕ) : u n ∈ closure A := by
    apply subset_closure
    constructor
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      exact (hdata n).1.dist_le_mul x y
    · intro x
      exact (hdata n).2.1 x
  obtain ⟨w, hw, sigma, hsigma, hlim⟩ := hcompact.tendsto_subseq hu
  have hballUniform : TendstoUniformly (fun n => u (sigma n)) w atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  let v : Profile N := fun x => if hx : x ∈ S then w ⟨x, hx⟩ else 0
  have hwhole : TendstoUniformly (fun n => g (sigma n)) v atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro epsilon hepsilon
    filter_upwards [Metric.tendstoUniformly_iff.mp hballUniform epsilon hepsilon] with n hn
    intro x
    by_cases hx : x ∈ S
    · simpa only [v, dif_pos hx, u, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hn ⟨x, hx⟩
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [v, dif_neg hx, (hdata (sigma n)).2.2 x hxnorm, dist_self]
      exact hepsilon
  have hvLip : LipschitzWith K v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hwhole.tendsto_at x).dist (hwhole.tendsto_at y))
      (Eventually.of_forall fun n => (hdata (sigma n)).1.dist_le_mul x y)
  have hvB (x : Space N) : 0 ≤ v x ∧ v x ≤ B := by
    constructor
    · exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hwhole.tendsto_at x)
        (fun n => ((hdata (sigma n)).2.1 x).1)
    · exact le_of_tendsto (hwhole.tendsto_at x)
        (Eventually.of_forall fun n => ((hdata (sigma n)).2.1 x).2)
  have hvR (x : Space N) (hx : R < ‖x‖) : v x = 0 := by
    have hnot : x ∉ S := by
      simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    simp only [v, dif_neg hnot]
  exact ⟨sigma, hsigma, v, hvLip, hvB, hvR, hwhole⟩

end TfcTf000.Window32Profile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual weighted score for the classical inward-polarization construction

TF029 Section 1's classical rearrangement dependency, Burchard Proposition
2.13. On the SAME compact support ball, -norm(x)^2 is a genuine strictly
radially decreasing weight. Its actual integrability, quadratic orbit gain,
strict equality consumer and uniform-limit continuity are proved. This is
the temporary continuous compact test stage, not an extra hypothesis on the
original finite-power density class. No maximizing or rearrangement oracle.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.Window32Profile
open HalfspacePolarization PolarizationOrbit

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : (lebesgue N).IsOpenPosMeasure := by
  unfold lebesgue
  infer_instance

def radialScoreIntegrand {N : ℕ} (f : Profile N) (x : Space N) : ℝ :=
  -(‖x‖ ^ 2) * f x

def radialScore {N : ℕ} (f : Profile N) : ℝ :=
  ∫ x, radialScoreIntegrand f x ∂lebesgue N

def radialScoreOrbit {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)

def radialScoreGain {N : ℕ} (f : Profile N) (n : Space N) (t : ℝ)
    (x : Space N) : ℝ :=
  radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x

theorem continuous_radialScoreIntegrand {N : ℕ} {f : Profile N} (hf : Continuous f) :
    Continuous (radialScoreIntegrand f) :=
  ((continuous_norm.pow 2).neg).mul hf

/-- The actual common support ball pays score integrability. -/
theorem radialScoreIntegrand_integrable {N : ℕ} {f : Profile N} {R : ℝ}
    (hf : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) :
    Integrable (radialScoreIntegrand f) (lebesgue N) := by
  apply (continuous_radialScoreIntegrand hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space N) R)
  intro x hx
  have hxr : R < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  simp only [radialScoreIntegrand, hR x hxr, mul_zero]

theorem radialScore_nonpos {N : ℕ} {f : Profile N} (hf : ∀ x, 0 ≤ f x) :
    radialScore f ≤ 0 :=
  integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg ‖x‖)) (hf x)

theorem reflection_norm_sq_gap {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) :
    ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 = 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
  have hg := cross_distance_sq_gap hn t x (0 : Space N)
  have heq : ‖x - reflection n t (0 : Space N)‖ = ‖reflection n t x‖ := by
    have h := reflection_sub_norm n t x (reflection n t (0 : Space N))
    simpa only [reflection_involutive n t (0 : Space N), sub_zero] using h.symm
  simpa only [sub_zero, inner_zero_right, zero_sub, heq] using hg

theorem radialScoreGain_reflection {N : ℕ} (f : Profile N) (n : Space N)
    (t : ℝ) (x : Space N) :
    radialScoreGain f n t (reflection n t x) = radialScoreGain f n t x := by
  simp only [radialScoreGain, radialScoreOrbit, reflection_involutive n t x]
  ring

/-- This is the genuine weighted pair gain, not an auxiliary expression
silently substituted for the actual integral. -/
theorem radialScoreGain_of_height_ge {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} {x : Space N}
    (hx : t ≤ ⟪n, x⟫_ℝ) :
    radialScoreGain f n t x =
      (‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2) *
        (max (f x) (f (reflection n t x)) - f x) := by
  have hmin : min (f x) (f (reflection n t x)) =
      f x + f (reflection n t x) - max (f x) (f (reflection n t x)) := by
    linarith [min_add_max (f x) (f (reflection n t x))]
  unfold radialScoreGain radialScoreOrbit radialScoreIntegrand
  rw [polarize_of_height_ge hn hx, polarize_reflection_of_height_ge hn hx, hmin]
  ring

theorem radialScoreGain_nonnegative {N : ℕ} (f : Profile N)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    ∀ x, 0 ≤ radialScoreGain f n t x := by
  have hp (x : Space N) (hx : t ≤ ⟪n, x⟫_ℝ) :
      0 ≤ radialScoreGain f n t x := by
    rw [radialScoreGain_of_height_ge f hn hx, reflection_norm_sq_gap hn]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (neg_nonneg.mpr ht))
      (sub_nonneg.mpr (le_max_left _ _))
  intro x
  by_cases hx : t ≤ ⟪n, x⟫_ℝ
  · exact hp x hx
  · have hrx : t ≤ ⟪n, reflection n t x⟫_ℝ := by
      rw [reflection_height hn]
      linarith
    simpa only [radialScoreGain_reflection] using hp (reflection n t x) hrx

private theorem integrable_orbit_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (r : X → X) (hr : MeasurePreserving r μ μ) (k : X → ℝ) (hk : Integrable k μ) :
    Integrable (fun x => k x + k (r x)) μ :=
  hk.add (hr.integrable_comp_of_integrable hk)

theorem radialScoreOrbit_integrable {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    Integrable (radialScoreOrbit f n t) (lebesgue N) :=
  integrable_orbit_sum (reflection n t) (reflection_measurePreserving n t) (radialScoreIntegrand f) hf

theorem radialScoreOrbit_integral {N : ℕ} {f : Profile N}
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (n : Space N) (t : ℝ) :
    (∫ x, radialScoreOrbit f n t x ∂lebesgue N) = 2 * radialScore f := by
  have hfr : Integrable (fun x => radialScoreIntegrand f (reflection n t x)) (lebesgue N) := by
    simpa only [Function.comp_def] using
      (reflection_measurePreserving n t).integrable_comp_of_integrable hf
  change (∫ x, radialScoreIntegrand f x + radialScoreIntegrand f (reflection n t x)
    ∂lebesgue N) = _
  rw [integral_add hf hfr,
    (reflection_measurePreserving n t).integral_comp
      (reflection_measurableEmbedding n t) (radialScoreIntegrand f)]
  unfold radialScore
  ring

theorem radialScoreGain_integral {N : ℕ} {f : Profile N}
    (n : Space N) (t : ℝ)
    (hf : Integrable (radialScoreIntegrand f) (lebesgue N))
    (hp : Integrable (radialScoreIntegrand (polarize n t f)) (lebesgue N)) :
    (∫ x, radialScoreGain f n t x ∂lebesgue N) =
      2 * (radialScore (polarize n t f) - radialScore f) := by
  change (∫ x, radialScoreOrbit (polarize n t f) n t x - radialScoreOrbit f n t x
    ∂lebesgue N) = _
  rw [integral_sub (radialScoreOrbit_integrable hp n t)
    (radialScoreOrbit_integrable hf n t), radialScoreOrbit_integral hp,
    radialScoreOrbit_integral hf]
  ring

theorem radialScore_polarize_ge {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t ≤ 0) :
    radialScore f ≤ radialScore (polarize n t f) := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht)
  have hpos : 0 ≤ ∫ x, radialScoreGain f n t x ∂lebesgue N :=
    MeasureTheory.integral_nonneg (radialScoreGain_nonnegative f hn ht)
  rw [radialScoreGain_integral n t hI hP] at hpos
  linarith

/-- Strict inward offset makes actual weighted equality force pointwise
fixedness. No false strictness on a plane through the origin is used. -/
theorem polarize_eq_of_radialScore_eq {N : ℕ} {f : Profile N} {K : NNReal} {R : ℝ}
    (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0)
    {n : Space N} (hn : ‖n‖ = 1) {t : ℝ} (ht : t < 0)
    (heq : radialScore (polarize n t f) = radialScore f) :
    polarize n t f = f := by
  have hI := radialScoreIntegrand_integrable hf.continuous hR
  have hP := radialScoreIntegrand_integrable (polarize_lipschitz hf hn t).continuous
    (polarize_zero_exterior hnn hR hn ht.le)
  have hG : Integrable (radialScoreGain f n t) (lebesgue N) :=
    (radialScoreOrbit_integrable hP n t).sub (radialScoreOrbit_integrable hI n t)
  have hGcont : Continuous (radialScoreGain f n t) :=
    ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).add
      ((continuous_radialScoreIntegrand (polarize_lipschitz hf hn t).continuous).comp
        (reflection_continuous n t))).sub
      ((continuous_radialScoreIntegrand hf.continuous).add
        ((continuous_radialScoreIntegrand hf.continuous).comp (reflection_continuous n t)))
  have hGI : (∫ x, radialScoreGain f n t x ∂lebesgue N) = 0 := by
    rw [radialScoreGain_integral n t hI hP, heq, sub_self, mul_zero]
  have hGae : radialScoreGain f n t =ᵐ[lebesgue N] 0 :=
    (integral_eq_zero_iff_of_nonneg (radialScoreGain_nonnegative f hn ht.le) hG).mp hGI
  have hGzero : radialScoreGain f n t = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hGae hGcont continuous_const
  have horder (x : Space N) (hx : t < ⟪n, x⟫_ℝ) : f (reflection n t x) ≤ f x := by
    have hgap : 0 < ‖reflection n t x‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [reflection_norm_sq_gap hn]
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx)) (neg_pos.mpr ht)
    have hz : radialScoreGain f n t x = 0 := congrFun hGzero x
    rw [radialScoreGain_of_height_ge f hn hx.le] at hz
    have hmax : max (f x) (f (reflection n t x)) = f x :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hgap.ne')
    rw [← hmax]
    exact le_max_right _ _
  funext x
  by_cases hx : x ∈ side n t
  · simp only [polarize, if_pos hx, max_eq_left (horder x hx)]
  · by_cases hxe : ⟪n, x⟫_ℝ = t
    · simp only [polarize, if_neg hx, reflection_eq_self_of_height hn hxe, min_self]
    · have hrx : t < ⟪n, reflection n t x⟫_ℝ := by
        rw [reflection_height hn]
        have hxlt : ⟪n, x⟫_ℝ < t := lt_of_le_of_ne (le_of_not_gt hx) hxe
        linarith
      have hle := horder (reflection n t x) hrx
      rw [reflection_involutive n t x] at hle
      simp only [polarize, if_neg hx, min_eq_left hle]

/-- Max/min pair estimates pay actual uniform nonexpansion of the
polarization operator. No spatial regularity of the varying sequence is
assumed in this statement. -/
theorem polarize_tendstoUniformly {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    (h : TendstoUniformly f v atTop) (n : Space N) (t : ℝ) :
    TendstoUniformly (fun j => polarize n t (f j)) (polarize n t v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformly_iff.mp h epsilon hepsilon] with j hj
  intro x
  have hx : |v x - f j x| < epsilon := by simpa only [Real.dist_eq] using hj x
  have hr : |v (reflection n t x) - f j (reflection n t x)| < epsilon := by
    simpa only [Real.dist_eq] using hj (reflection n t x)
  by_cases hs : x ∈ side n t
  · simp only [polarize, if_pos hs, Real.dist_eq]
    exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt hx hr)
  · simp only [polarize, if_neg hs, Real.dist_eq]
    exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hx hr)

/-- The actual score is continuous along the genuine uniformly converging
test sequence by dominated convergence on its SAME finite ball. -/
theorem radialScore_tendsto_of_uniform {N : ℕ} {f : ℕ → Profile N} {v : Profile N}
    {B R : ℝ} (hR : 0 ≤ R) (hc : ∀ j, Continuous (f j))
    (hB : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hsupport : ∀ j x, R < ‖x‖ → f j x = 0)
    (h : TendstoUniformly f v atTop) :
    Tendsto (fun j => radialScore (f j)) atTop (𝓝 (radialScore v)) := by
  classical
  let S : Set (Space N) := Metric.closedBall 0 R
  let bound : Profile N := S.indicator (fun _ => R ^ 2 * B)
  have hbI : Integrable bound (lebesgue N) :=
    (integrableOn_const (isCompact_closedBall (0 : Space N) R).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound (j : ℕ) : ∀ᵐ x ∂lebesgue N, ‖radialScoreIntegrand (f j) x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · have hnorm : ‖x‖ ≤ R := by simpa only [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hsq := (sq_le_sq₀ (norm_nonneg x) hR).mpr hnorm
      change ‖radialScoreIntegrand (f j) x‖ ≤ S.indicator (fun _ => R ^ 2 * B) x
      rw [indicator_of_mem hx]
      simp only [radialScoreIntegrand, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sq_nonneg ‖x‖), abs_of_nonneg (hB j x).1]
      exact mul_le_mul hsq (hB j x).2 (hB j x).1 (sq_nonneg R)
    · have hxnorm : R < ‖x‖ := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [radialScoreIntegrand, hsupport j x hxnorm, mul_zero, norm_zero,
        bound, indicator_of_notMem hx, le_refl]
  exact tendsto_integral_of_dominated_convergence bound
    (fun j => (continuous_radialScoreIntegrand (hc j)).aestronglyMeasurable)
    hbI hbound (Eventually.of_forall fun x => (h.tendsto_at x).const_mul (-(‖x‖ ^ 2)))

end TfcTf000.Window32Profile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# A genuine weighted-maximizing finite-polarization sequence

The classical supporting consumer in TF029 Section 1, from Burchard
Proposition 2.13. A scalar supremum of ACTUAL finite inward words produces
an ACTUAL maximizing sequence. The proved orbit compactness and score
continuity give a uniform limit at that supremum. Appending every strict
inward polarization to the words gives the same upper bound, so actual
equality forces that limit fixed pointwise. No orbit-closure maximizer,
compactness, fixedness or rearrangement convergence is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.Window32Profile
open HalfspacePolarization

/-- Actual finite words yield a uniform limit fixed by EVERY strict
origin-containing polarization. This does not yet assert equimeasurability
or Riesz comparison; those need their actual remaining consumers. -/
theorem exists_fixed_finite_inward_uniform_limit {N : ℕ} {f : Profile N}
    {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      (∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v) ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  classical
  let S : Set ℝ := {a | ∃ g : Profile N, FiniteInwardPolarization f g ∧ radialScore g = a}
  have hne : S.Nonempty := ⟨radialScore f, f, FiniteInwardPolarization.refl, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨0, ?_⟩
    rintro a ⟨g, hg, rfl⟩
    exact radialScore_nonpos (fun x => ((hg.test_class hf hB hsupport).2.1 x).1)
  obtain ⟨a, haMono, haLimit, haMem⟩ := exists_seq_tendsto_sSup hne hbd
  have hex (j : ℕ) : ∃ g : Profile N, FiniteInwardPolarization f g ∧ radialScore g = a j :=
    haMem j
  choose g hg hscore using hex
  obtain ⟨sigma, hsigma, v, hvLip, hvB, hvSupport, hUniform⟩ :=
    finite_inward_orbit_uniform_subsequence hf hB hsupport hg
  have hdata (j : ℕ) := (hg (sigma j)).test_class hf hB hsupport
  have hScoreV : Tendsto (fun j => radialScore (g (sigma j))) atTop (𝓝 (radialScore v)) :=
    radialScore_tendsto_of_uniform hR (fun j => (hdata j).1.continuous)
      (fun j => (hdata j).2.1) (fun j => (hdata j).2.2) hUniform
  have hScoreSup : Tendsto (fun j => radialScore (g (sigma j))) atTop (𝓝 (sSup S)) := by
    simpa only [Function.comp_def, hscore] using haLimit.comp hsigma.tendsto_atTop
  have hVSup : radialScore v = sSup S := tendsto_nhds_unique hScoreV hScoreSup
  have hfixed (n : Space N) (hn : ‖n‖ = 1) (t : ℝ) (ht : t < 0) :
      polarize n t v = v := by
    have hPolUniform : TendstoUniformly (fun j => polarize n t (g (sigma j)))
        (polarize n t v) atTop := polarize_tendstoUniformly hUniform n t
    have hPolData (j : ℕ) :=
      (FiniteInwardPolarization.step (hg (sigma j)) n t hn ht.le).test_class hf hB hsupport
    have hPolScore : Tendsto (fun j => radialScore (polarize n t (g (sigma j)))) atTop
        (𝓝 (radialScore (polarize n t v))) :=
      radialScore_tendsto_of_uniform hR (fun j => (hPolData j).1.continuous)
        (fun j => (hPolData j).2.1) (fun j => (hPolData j).2.2) hPolUniform
    have hUpper : radialScore (polarize n t v) ≤ sSup S := by
      apply le_of_tendsto hPolScore
      apply Eventually.of_forall
      intro j
      exact le_csSup hbd ⟨polarize n t (g (sigma j)),
        FiniteInwardPolarization.step (hg (sigma j)) n t hn ht.le, rfl⟩
    have hLower : radialScore v ≤ radialScore (polarize n t v) :=
      radialScore_polarize_ge hvLip (fun x => (hvB x).1) hvSupport hn ht.le
    have hEqual : radialScore (polarize n t v) = radialScore v :=
      le_antisymm (hUpper.trans_eq hVSup.symm) hLower
    exact polarize_eq_of_radialScore_eq hvLip (fun x => (hvB x).1) hvSupport hn ht hEqual
  exact ⟨v, hvLip, hvB, hvSupport, hfixed, (fun j => g (sigma j)),
    (fun j => hg (sigma j)), hUniform⟩

end TfcTf000.Window32Profile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual radial geometry of the fixed inward-polarization limit

Burchard Lemma 2.11 / Proposition 2.13, the classical supporting dependency
of original TF029 Section 1. Reuse the proved actual midpoint-reflection
geometry from BallRadial. Strict unequal radii give a genuine inward plane;
continuous outward perturbations pay equal radii. No radiality, prescribed
rearrangement or origin bound is an input to the final finite-orbit consumer.
The full finite-power approximation and Riesz comparison remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.Window32Profile
open HalfspacePolarization PolarizationOrbit

theorem reflection_neg_normal {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) : reflection (-n) (-t) x = reflection n t x := by
  have hn' : ‖-n‖ = 1 := by simpa only [norm_neg] using hn
  rw [reflection_apply hn', reflection_apply hn]
  have hc : 2 * (⟪-n, x⟫_ℝ - (-t)) = -(2 * (⟪n, x⟫_ℝ - t)) := by
    simp only [inner_neg_left]
    ring
  rw [hc, neg_smul, smul_neg, neg_neg]

/-- Reuse the actual midpoint reflection, then choose its orientation
from the genuine strict norm gap. The plane strictly contains the origin
on the preferred side, and really sends the nearer point to the farther. -/
theorem exists_strict_inward_reflection_of_norm_lt {N : ℕ} {x y : Space N}
    (hxy : ‖x‖ < ‖y‖) :
    ∃ n : Space N, ‖n‖ = 1 ∧ ∃ t : ℝ, t < 0 ∧
      t < ⟪n, x⟫_ℝ ∧ reflection n t x = y := by
  let a : Space N := (1 / 2 : ℝ) • (x + y)
  have hne : x ≠ y := by intro he; simpa only [he, lt_self_iff_false] using hxy
  have hr : ‖x - a‖ = ‖y - a‖ := by
    have hv : y - a = -(x - a) := by dsimp [a]; module
    rw [hv, norm_neg]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm hne hr
  let t : ℝ := ⟪n, a⟫_ℝ
  have hswap' : reflection n t x = y := hswap
  have hgap : 0 < ‖y‖ ^ 2 - ‖x‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg x) (norm_nonneg y)).mpr hxy)
  have hprod : 0 < 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
    rw [← reflection_norm_sq_gap hn t x, hswap']
    exact hgap
  have htne : t ≠ 0 := by
    intro he
    simp only [he, neg_zero, mul_zero, lt_self_iff_false] at hprod
  have hpreferred (n' : Space N) (hn' : ‖n'‖ = 1) (t' : ℝ)
      (ht' : t' < 0) (hswap'' : reflection n' t' x = y) : t' < ⟪n', x⟫_ℝ := by
    have hp : 0 < 4 * (⟪n', x⟫_ℝ - t') * (-t') := by
      rw [← reflection_norm_sq_gap hn' t' x, hswap'']
      exact hgap
    by_contra! hle
    have hnp : 4 * (⟪n', x⟫_ℝ - t') * (-t') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hle))
        (neg_nonneg.mpr ht'.le)
    exact (not_lt_of_ge hnp) hp
  by_cases ht : t < 0
  · exact ⟨n, hn, t, ht, hpreferred n hn t ht hswap', hswap'⟩
  · have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht) htne.symm
    have hn' : ‖-n‖ = 1 := by simpa only [norm_neg] using hn
    have hswap'' : reflection (-n) (-t) x = y :=
      (reflection_neg_normal hn t x).trans hswap'
    have ht' : -t < 0 := by linarith
    exact ⟨-n, hn', -t, ht', hpreferred (-n) hn' (-t) ht' hswap'', hswap''⟩

theorem norm_strict_order_of_fixed_inward {N : ℕ} {v : Profile N}
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) : v y ≤ v x := by
  obtain ⟨n, hn, t, ht, hx, hswap⟩ := exists_strict_inward_reflection_of_norm_lt hxy
  have hp := congrFun (hfixed n hn t ht) x
  rw [polarize_of_height_ge hn hx.le, hswap] at hp
  exact (le_max_right _ _).trans_eq hp

/-- Equal radii are paid by actual outward perturbations and continuity,
not by incorrectly asserting a strict zero-offset score gain. -/
theorem norm_order_of_fixed_inward {N : ℕ} {v : Profile N} (hv : Continuous v)
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v)
    {x y : Space N} (hxy : ‖x‖ ≤ ‖y‖) : v y ≤ v x := by
  by_cases hy : y = 0
  · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hy, norm_zero] using hxy)
      (norm_nonneg x))
    simp only [hx, hy, le_refl]
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let c : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
    let z : ℕ → Space N := fun j => c j • y
    have hc : Tendsto c atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hz : Tendsto z atTop (𝓝 y) := by
      simpa only [one_smul] using hc.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
    apply le_of_tendsto (hv.tendsto y |>.comp hz)
    apply Eventually.of_forall
    intro j
    have hcpos : 0 < c j := by dsimp [c]; positivity
    have hcgt : 1 < c j := by
      dsimp [c]
      have he : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have hynorm : ‖y‖ < ‖z j‖ := by
      change ‖y‖ < ‖c j • y‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      nlinarith
    exact norm_strict_order_of_fixed_inward hfixed (hxy.trans_lt hynorm)

/-- Actual pointwise radial decreasing content of the continuous fixed
profile, on every positive radius and at every nonzero spatial point. -/
theorem radial_content_of_fixed_inward {N : ℕ} (hN : 1 ≤ N) {v : Profile N}
    (hv : Continuous v) (hnn : ∀ x, 0 ≤ v x)
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ U r) ∧
      (∀ x : Space N, x ≠ 0 → v x = U ‖x‖) := by
  let i : Fin N := ⟨0, by omega⟩
  let e : Space N := ReflectionCenter.axis i
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm i
  let U : ℝ → ℝ := fun r => v (r • e)
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  refine ⟨U, ?_, fun r _ => hnn (r • e), ?_⟩
  · intro r hr s hs hrs
    exact norm_order_of_fixed_inward hv hfixed
      (by simpa only [hnorm r hr.le, hnorm s hs.le] using hrs)
  · intro x hx
    have heq : ‖x‖ = ‖‖x‖ • e‖ := (hnorm ‖x‖ (norm_nonneg x)).symm
    exact le_antisymm (norm_order_of_fixed_inward hv hfixed heq.symm.le)
      (norm_order_of_fixed_inward hv hfixed heq.le)

/-- The actual finite inward-polarization construction now supplies the
radial content as a conclusion. Positive-superlevel distributions and the
Riesz integral comparison are still separately required. -/
theorem exists_radial_finite_inward_uniform_limit {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      (∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ U r) ∧
        ∀ x : Space N, x ≠ 0 → v x = U ‖x‖) ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  obtain ⟨v, hv, hVB, hVR, hfix, g, hg, hlim⟩ :=
    exists_fixed_finite_inward_uniform_limit hR hf hB hsupport
  exact ⟨v, hv, hVB, hVR, radial_content_of_fixed_inward hN hv.continuous
    (fun x => (hVB x).1) hfix, g, hg, hlim⟩

end TfcTf000.Window32Profile
end
end

section
-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Licensed under Apache-2.0. Imports are limited to the rearrangement argument.


/-!
# Actual superlevel preservation and identification of the constructed limit

The classical rearrangement dependency of TF029 Section 1, the remaining
equimeasurability step of Burchard Proposition 2.13. Frozen polarization's
actual integral preservation pays every finite word's positive-superlevel
volume. Genuine uniform convergence and the already-proved continuity from
below of strict superlevels pay every threshold of the actual limit,
including thresholds with level-set atoms. The standard Schwarz criterion
and its proved AE uniqueness identify the limit. No rearrangement limit or
equimeasurability is assumed by the final compact-test consumer.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.Window32Profile
open HalfspacePolarization OriginalRearrangement

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

theorem compact_test_superlevel_lt_top {N : ℕ} {f : Profile N} {R t : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) (ht : 0 < t) :
    superlevelDistribution f t < ∞ := by
  have hsub : {x : Space N | t < f x} ⊆ Metric.closedBall 0 R := by
    intro x hx
    by_contra hnot
    have hnorm : R < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    change t < f x at hx
    rw [hR x hnorm] at hx
    exact (not_lt_of_ge ht.le) hx
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : Space N) R).measure_lt_top

/-- The actual scalar indicator transform is integrable from its genuine
finite positive superlevel. The pointwise threshold can have an atom. -/
theorem compact_test_level_indicator_integrable {N : ℕ} {f : Profile N} {R t : ℝ}
    (hc : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) (ht : 0 < t) :
    Integrable (fun x => if t < f x then (1 : ℝ) else 0) (lebesgue N) := by
  classical
  have hm : MeasurableSet {x : Space N | t < f x} :=
    (isOpen_lt continuous_const hc).measurableSet
  have hi : Integrable ({x : Space N | t < f x}.indicator (fun _ => (1 : ℝ))) (lebesgue N) :=
    (integrableOn_const (compact_test_superlevel_lt_top hR ht).ne).integrable_indicator hm
  exact hi

theorem compact_test_level_indicator_integral {N : ℕ} {f : Profile N} {t : ℝ}
    (hc : Continuous f) :
    (∫ x, if t < f x then (1 : ℝ) else 0 ∂lebesgue N) =
      (superlevelDistribution f t).toReal := by
  classical
  have hm : MeasurableSet {x : Space N | t < f x} :=
    (isOpen_lt continuous_const hc).measurableSet
  change (∫ x, {x : Space N | t < f x}.indicator (fun _ => (1 : ℝ)) x ∂lebesgue N) = _
  simpa only [superlevelDistribution, measureReal_def, smul_eq_mul, mul_one] using
    (integral_indicator_const (μ := lebesgue N) (1 : ℝ) hm)

/-- One genuine inward polarization preserves each positive-superlevel
volume; finiteness and both actual indicator integrals are paid. -/
theorem compact_test_polarize_superlevel_eq {N : ℕ} {f : Profile N} {K : NNReal}
    {R : ℝ} (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0) {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : t ≤ 0) {s : ℝ} (hs : 0 < s) :
    superlevelDistribution (polarize n t f) s = superlevelDistribution f s := by
  classical
  have hpCont := (polarize_lipschitz hf hn t).continuous
  have hpSupport := polarize_zero_exterior hnn hR hn ht
  have hSource := compact_test_level_indicator_integrable hf.continuous hR hs
  have hTarget := compact_test_level_indicator_integrable hpCont hpSupport hs
  have hI := integral_polarize_eq hn t f (fun a => if s < a then (1 : ℝ) else 0)
    hSource hTarget
  rw [compact_test_level_indicator_integral hpCont,
    compact_test_level_indicator_integral hf.continuous] at hI
  exact (ENNReal.toReal_eq_toReal_iff' (compact_test_superlevel_lt_top hpSupport hs).ne
    (compact_test_superlevel_lt_top hR hs).ne).mp hI

theorem FiniteInwardPolarization.superlevel_eq {N : ℕ} {f g : Profile N}
    (h : FiniteInwardPolarization f g) {K : NNReal} {B R : ℝ}
    (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) {t : ℝ} (ht : 0 < t) :
    superlevelDistribution g t = superlevelDistribution f t := by
  induction h with
  | refl => rfl
  | @step g hg n s hn hs ih =>
    have hd := hg.test_class hf hB hR
    exact (compact_test_polarize_superlevel_eq hd.1 (fun x => (hd.2.1 x).1)
      hd.2.2 hn hs ht).trans ih

/-- True uniform convergence transports EVERY strict positive threshold
of an equimeasurable sequence. Continuity from below uses a strictly
larger threshold, so no false continuity across a level-set atom is used. -/
theorem superlevel_eq_of_uniformly {N : ℕ} {f : ℕ → Profile N} {u v : Profile N}
    (hlevels : ∀ j t, 0 < t → superlevelDistribution (f j) t = superlevelDistribution u t)
    (hlim : TendstoUniformly f v atTop) {t : ℝ} (ht : 0 < t) :
    superlevelDistribution v t = superlevelDistribution u t := by
  apply le_antisymm
  · by_contra hnot
    have hgt : superlevelDistribution u t < superlevelDistribution v t := lt_of_not_ge hnot
    obtain ⟨s, hts, hs⟩ := superlevelDistribution_right_strict v hgt
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.mp hlim ((s - t) / 2)
      (half_pos (sub_pos.mpr hts))).exists
    have hsub : {x : Space N | s < v x} ⊆ {x | t < f j x} := by
      intro x hx
      have hd : |v x - f j x| < (s - t) / 2 := by
        simpa only [Real.dist_eq] using hj x
      have hb := (abs_lt.mp hd).2
      change s < v x at hx
      change t < f j x
      linarith
    have hle : superlevelDistribution v s ≤ superlevelDistribution u t :=
      (measure_mono hsub).trans_eq (hlevels j t ht)
    exact (not_lt_of_ge hle) hs
  · by_contra hnot
    have hgt : superlevelDistribution v t < superlevelDistribution u t := lt_of_not_ge hnot
    obtain ⟨s, hts, hs⟩ := superlevelDistribution_right_strict u hgt
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.mp hlim ((s - t) / 2)
      (half_pos (sub_pos.mpr hts))).exists
    have hsub : {x : Space N | s < f j x} ⊆ {x | t < v x} := by
      intro x hx
      have hd : |v x - f j x| < (s - t) / 2 := by
        simpa only [Real.dist_eq] using hj x
      have hb := (abs_lt.mp hd).1
      change s < f j x at hx
      change t < v x
      linarith
    have hle : superlevelDistribution u s ≤ superlevelDistribution v t := by
      rw [← hlevels j s (ht.trans hts)]
      exact measure_mono hsub
    exact (not_lt_of_ge hle) hs

/-- The ACTUAL constructed uniform limit satisfies the full standard
Schwarz criterion and is its unique AE representative. The original
compact test profile supplies only its ordinary test-class data. -/
theorem exists_schwarz_finite_inward_uniform_limit {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧ IsSymmetricDecreasingRearrangement f v ∧
      v =ᵐ[lebesgue N] schwarzRearrangement f ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  obtain ⟨v, hvLip, hvB, hvSupport, hvRadial, g, hg, hUniform⟩ :=
    exists_radial_finite_inward_uniform_limit hN hR hf hB hsupport
  have hcriterion : IsSymmetricDecreasingRearrangement f v := by
    refine ⟨hf.continuous.measurable.aemeasurable,
      Eventually.of_forall (fun x => (hB x).1),
      (fun t ht => compact_test_superlevel_lt_top hsupport ht),
      hvLip.continuous.measurable.aemeasurable, (fun x => (hvB x).1), hvRadial, ?_⟩
    intro t ht
    exact superlevel_eq_of_uniformly (fun j s hs => (hg j).superlevel_eq hf hB hsupport hs)
      hUniform ht
  have hcanonical := schwarzRearrangement_spec ⟨v, hcriterion⟩
  exact ⟨v, hvLip, hvB, hvSupport, hcriterion, hcriterion.unique_ae hN hcanonical,
    g, hg, hUniform⟩

end TfcTf000.Window32Profile
end
end
end TF153Prior

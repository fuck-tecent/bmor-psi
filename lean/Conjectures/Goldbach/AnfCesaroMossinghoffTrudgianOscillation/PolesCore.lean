import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
# Logarithmic residues and reflection for the zeta function

We use Mathlib's local factorization by the analytic order.  Factoring off the
entire vanishing power allows arbitrary multiplicities, including order zero.
The connected-domain argument for finiteness of the order is the one used in
`Mathlib.NumberTheory.LSeries.ZetaZeros` to prove discreteness.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace CesOsc.Poles

theorem finite_order {w : ℂ} (hw : w ≠ 1) : analyticOrderAt riemannZeta w ≠ ⊤ := by
  intro he
  have h := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (show w ∈ ({1}ᶜ : Set ℂ) from hw) (analyticOrderAt_eq_top.mp he)
  exact riemannZeta_ne_zero_of_one_le_re (s := 2) (by norm_num)
    (h (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp))

theorem zeta_punctured {w : ℂ} (hw : w ≠ 1) :
    ∀ᶠ z in 𝓝[≠] w, riemannZeta z ≠ 0 :=
  (analyticOn_riemannZeta w hw).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => finite_order hw (analyticOrderAt_eq_top.mpr h))

theorem log_residue {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w)
    (hfin : analyticOrderAt f w ≠ ⊤) :
    Tendsto (fun z => (z - w) * logDeriv f z) (𝓝[≠] w)
      (𝓝 (analyticOrderNatAt f w : ℂ)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfin
  let n := analyticOrderNatAt f w
  have he : f =ᶠ[𝓝 w] fun z => (z - w) ^ n * g z := by
    simpa only [smul_eq_mul, n] using hfg
  have hc : ContinuousAt (fun z => (n : ℂ) + (z - w) * logDeriv g z) w :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.div hg.continuousAt hg0))
  have ht : Tendsto (fun z => (n : ℂ) + (z - w) * logDeriv g z) (𝓝[≠] w) (𝓝 (n : ℂ)) := by
    simpa only [sub_self, zero_mul, add_zero] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (a := w) (s := {w}ᶜ))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (logDeriv_congr_nhds he),
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hg0)]
    with z hz hez hgz hg0z
  have hd : DifferentiableAt ℂ (fun t => t - w) z := by fun_prop
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hz
  rw [hez, logDeriv_fun_mul (f := fun t => (t - w) ^ n) (g := g) z
    (pow_ne_zero n hzw) hg0z (hd.pow n) hgz.differentiableAt,
    logDeriv_fun_pow hd, logDeriv_apply (fun t => t - w), deriv_sub_const, deriv_id'']
  field_simp

/-- Reflect the remaining half of the strip using the completed zeta function.
The nontriviality hypothesis is used precisely to exclude the zeros of Γℝ. -/
theorem rh_of_nonzero (hne : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 → riemannZeta w ≠ 0) :
    RiemannHypothesis := by
  have hn (w : ℂ) (hw : 1 / 2 < w.re) : riemannZeta w ≠ 0 := by
    rcases le_or_gt 1 w.re with h | h
    · exact riemannZeta_ne_zero_of_one_le_re h
    · exact hne w hw h
  intro z hz hnt hz1
  rcases lt_trichotomy z.re (1 / 2) with h | h | h
  · have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num [riemannZeta_zero] at hz
    have hG : z.Gammaℝ ≠ 0 := by
      intro h0
      obtain ⟨n, hn'⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
      cases n with
      | zero => exact hz0 (by simpa using hn')
      | succ n => exact hnt ⟨n, by simpa [neg_mul] using hn'⟩
    rw [riemannZeta_def_of_ne_zero hz0] at hz
    have hc : completedRiemannZeta z = 0 := (div_eq_zero_iff.mp hz).resolve_right hG
    exfalso
    apply hn (1 - z) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hz1.symm), completedRiemannZeta_one_sub,
      hc, zero_div]
  · exact h
  · exact (hn z h hz).elim

end CesOsc.Poles

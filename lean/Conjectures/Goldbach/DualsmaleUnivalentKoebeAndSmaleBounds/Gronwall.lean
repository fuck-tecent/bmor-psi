import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Homotopy.Lifting

namespace DUKSB

open Complex Metric Set Filter MeasureTheory
open scoped Topology Interval ENNReal

/-! ## Section 0: Reusable complex-analytic and covering helpers -/

lemma deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hinj : Set.InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hdz
  let h : ℂ → ℂ := fun z => f z - f z₀
  have hh_an : AnalyticAt ℂ h z₀ := (hf z₀ hz₀).sub analyticAt_const
  have hh_not_zero : ¬ ∀ᶠ z in 𝓝 z₀, h z = 0 := by
    intro hev
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀) hev)
    have hz1 : z₀ + ((δ / 2 : ℝ) : ℂ) ∈ ball z₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hz0 : z₀ ∈ ball z₀ δ := Metric.mem_ball_self hδ
    have h1 := (hsub hz1).1
    have h2 : f (z₀ + ((δ / 2 : ℝ) : ℂ)) = f z₀ := sub_eq_zero.mp (hsub hz1).2
    have h0U := (hsub hz0).1
    have heq := hinj h1 h0U h2
    have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    apply hne
    linear_combination heq
  obtain ⟨m, k, hk_an, hk0, hhk⟩ :=
    (hh_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hh_not_zero
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le with rfl | rfl
    · have h0 := EventuallyEq.eq_of_nhds hhk
      simp only [h, sub_self, pow_zero, one_smul] at h0
      exact hk0 h0.symm
    · have hd1 : HasDerivAt (fun z => (z - z₀) ^ 1 • k z) (k z₀) z₀ := by
        have h1 : HasDerivAt (fun z => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
        have h2 := h1.mul hk_an.differentiableAt.hasDerivAt
        convert h2 using 1
        · ext z; simp
        · simp
      have hd2 : HasDerivAt h (k z₀) z₀ :=
        hd1.congr_of_eventuallyEq (hhk.mono fun z hz => by simpa only [pow_one] using hz)
      have hdh : deriv h z₀ = 0 := by
        have : deriv h z₀ = deriv f z₀ := by
          have := (hf z₀ hz₀).differentiableAt.hasDerivAt.sub_const (f z₀)
          exact this.deriv
        rw [this, hdz]
      rw [hd2.deriv] at hdh
      exact hk0 hdh
  -- Construct local m-th root of k around z₀
  have hdiv_slit : ∀ᶠ z in 𝓝 z₀, k z / k z₀ ∈ Complex.slitPlane := by
    have hc : ContinuousAt (fun z => k z / k z₀) z₀ :=
      hk_an.continuousAt.div continuousAt_const hk0
    have h1 : k z₀ / k z₀ ∈ Complex.slitPlane := by
      rw [div_self hk0]
      exact Complex.one_mem_slitPlane
    exact hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ m = k z₀ :=
    IsAlgClosed.exists_pow_nat_eq (k z₀) (by omega)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hc
    exact hk0 hc.symm
  let ψ : ℂ → ℂ := fun z => c * Complex.exp (Complex.log (k z / k z₀) / (m : ℂ))
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hψ_an : AnalyticAt ℂ ψ z₀ := by
    have hdiv_an : AnalyticAt ℂ (fun z => k z / k z₀) z₀ := hk_an.div analyticAt_const hk0
    have hlog_an : AnalyticAt ℂ (fun z => Complex.log (k z / k z₀)) z₀ := by
      have h1 : k z₀ / k z₀ ∈ Complex.slitPlane := by rw [div_self hk0]; exact Complex.one_mem_slitPlane
      exact hdiv_an.clog h1
    exact analyticAt_const.mul (hlog_an.div_const.cexp)
  have hψ_pow : ∀ᶠ z in 𝓝 z₀, (ψ z) ^ m = k z := by
    filter_upwards [hdiv_slit] with z hz
    have hne : k z / k z₀ ≠ 0 := Complex.slitPlane_ne_zero hz
    simp only [ψ, mul_pow, hc, ← Complex.exp_nat_mul]
    have hmul : (m : ℂ) * (Complex.log (k z / k z₀) / (m : ℂ)) = Complex.log (k z / k z₀) := by
      field_simp
    rw [hmul, Complex.exp_log hne, mul_div_cancel₀ _ hk0]
  let Φ : ℂ → ℂ := fun z => (z - z₀) * ψ z
  have hΦ_an : AnalyticAt ℂ Φ z₀ := (analyticAt_id.sub analyticAt_const).mul hψ_an
  have hΦ_deriv : HasDerivAt Φ c z₀ := by
    have h1 : HasDerivAt (fun z => z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
    have h2 := h1.mul hψ_an.differentiableAt.hasDerivAt
    have hψ0 : ψ z₀ = c := by simp [ψ, div_self hk0]
    convert h2 using 1
    simp [hψ0]
  have hΦ_pow : ∀ᶠ z in 𝓝 z₀, (Φ z) ^ m = h z := by
    filter_upwards [hψ_pow, hhk] with z h1 h2
    simp only [Φ, mul_pow, h1, h2, smul_eq_mul]
  have hΦ0 : Φ z₀ = 0 := by simp [Φ]
  have hU_mem : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have h_good : {z | z ∈ U ∧ (Φ z) ^ m = h z} ∈ 𝓝 z₀ := Filter.inter_mem hU_mem hΦ_pow
  have hmap : 𝓝 (0 : ℂ) ≤ map Φ (𝓝 z₀) := by
    rw [← hΦ0]
    have hΦ_sderiv : HasStrictDerivAt Φ c z₀ := by
      have hd : deriv Φ z₀ = c := hΦ_deriv.deriv
      rw [← hd]
      exact hΦ_an.hasStrictDerivAt
    exact (hΦ_sderiv.map_nhds_eq hc0).ge
  have himg : Φ '' {z | z ∈ U ∧ (Φ z) ^ m = h z} ∈ 𝓝 (0 : ℂ) := by
    have hpre : Φ ⁻¹' (Φ '' {z | z ∈ U ∧ (Φ z) ^ m = h z}) ∈ 𝓝 z₀ :=
      mem_of_superset h_good (subset_preimage_image _ _)
    exact hmap hpre
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp himg
  let w : ℂ := ((r / 2 : ℝ) : ℂ)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hw_mem : w ∈ ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ]
    have : 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hζw_mem : ζ * w ∈ ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm, one_mul]
    exact mem_ball_zero_iff.mp hw_mem
  obtain ⟨z₁, ⟨hz₁U, hz₁pow⟩, hz₁eq⟩ := hball hw_mem
  obtain ⟨z₂, ⟨hz₂U, hz₂pow⟩, hz₂eq⟩ := hball hζw_mem
  have hζ_pow : ζ ^ m = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmn : (n : ℂ) * (m : ℂ) = 1 := by
      have h0 : 2 * Real.pi * Complex.I / (m : ℂ) * (m : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) :=
        congrArg (· * (m : ℂ)) hn
      rw [div_mul_cancel₀ _ hm_ne] at h0
      have h0' : (2 * Real.pi * Complex.I) * ((n : ℂ) * (m : ℂ) - 1) = 0 := by
        linear_combination -h0
      rcases mul_eq_zero.mp h0' with hpi | hdiff
      · exact absurd hpi h2pi
      · exact sub_eq_zero.mp hdiff
    have hzint : n * (m : ℤ) = 1 := by exact_mod_cast hmn
    have hm2' : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
    rcases le_or_gt n 0 with hn0 | hn0
    · nlinarith
    · nlinarith
  have hw0 : w ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    have : w = ζ * w := calc
      w = Φ z₁ := hz₁eq.symm
      _ = Φ z₂ := congrArg Φ heq
      _ = ζ * w := hz₂eq
    apply hζ_ne
    exact mul_right_cancel₀ hw0 (by linear_combination -this)
  have hf_eq : f z₁ = f z₂ := by
    have hh_eq : f z₁ - f z₀ = f z₂ - f z₀ := by
      simpa [h] using (calc
        h z₁ = (Φ z₁) ^ m := hz₁pow.symm
        _ = w ^ m := by rw [hz₁eq]
        _ = (ζ * w) ^ m := by rw [mul_pow, hζ_pow, one_mul]
        _ = (Φ z₂) ^ m := by rw [hz₂eq]
        _ = h z₂ := hz₂pow)
    linear_combination hh_eq
  exact hz_ne (hinj hz₁U hz₂U hf_eq)

lemma analyticOnNhd_of_continuousOn_comp_eq {p F g : ℂ → ℂ} {U T : Set ℂ}
    (hUo : IsOpen U)
    (hp : AnalyticOnNhd ℂ p T) (hF : AnalyticOnNhd ℂ F U)
    (hg : ContinuousOn g U) (hgT : Set.MapsTo g U T)
    (heq : ∀ z ∈ U, p (g z) = F z) (hderiv : ∀ z ∈ U, deriv p (g z) ≠ 0) :
    AnalyticOnNhd ℂ g U := by
  intro z₀ hz₀
  have hpg := hp (g z₀) (hgT hz₀)
  have hdp := hderiv z₀ hz₀
  have hloc_an : AnalyticAt ℂ (hpg.hasStrictDerivAt.localInverse p (deriv p (g z₀)) (g z₀) hdp) (p (g z₀)) :=
    hpg.analyticAt_localInverse hdp
  rw [heq z₀ hz₀] at hloc_an
  refine (hloc_an.comp (hF z₀ hz₀)).congr ?_
  have hg_at : ContinuousAt g z₀ := hg.continuousAt (hUo.mem_nhds hz₀)
  have hev_left := hg_at.eventually (hpg.hasStrictDerivAt.eventually_left_inverse hdp)
  filter_upwards [hev_left, hUo.mem_nhds hz₀] with z hz hzU
  rw [heq z hzU] at hz
  exact hz

lemma lift_exists_convex {p F : ℂ → ℂ} {s U : Set ℂ}
    (cov : IsCoveringMapOn p s) (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hFc : ContinuousOn F U) (hFs : ∀ z ∈ U, F z ∈ s)
    {z₀ e₀ : ℂ} (hz₀ : z₀ ∈ U) (he₀ : p e₀ = F z₀) :
    ∃ g : ℂ → ℂ, ContinuousOn g U ∧ g z₀ = e₀ ∧ ∀ z ∈ U, p (g z) = F z := by
  classical
  have : ContractibleSpace U := hUc.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let f : C(U, ℂ) := ⟨U.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hFc⟩
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts f (a₀ := ⟨z₀, hz₀⟩) (e₀ := e₀) he₀ (fun a => hFs a.1 a.2)
  refine ⟨fun z => if h : z ∈ U then L ⟨z, h⟩ else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have heq : U.domRestrict (fun z => if h : z ∈ U then L ⟨z, h⟩ else 0) = L := by
      funext a; simp [Set.domRestrict, a.2]
    rw [heq]
    exact L.continuous
  · simp [hz₀, hL0]
  · intro z hz
    simp only [hz, dite_true]
    exact congrFun hLp ⟨z, hz⟩

lemma lift_unique_convex {p F : ℂ → ℂ} {s U : Set ℂ}
    (cov : IsCoveringMapOn p s) (hUc : Convex ℝ U) (hUo : IsOpen U)
    (hFc : ContinuousOn F U) (hFs : ∀ z ∈ U, F z ∈ s)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {g₁ g₂ : ℂ → ℂ}
    (h1 : ContinuousOn g₁ U) (h2 : ContinuousOn g₂ U)
    (hp1 : ∀ z ∈ U, p (g₁ z) = F z) (hp2 : ∀ z ∈ U, p (g₂ z) = F z)
    (h0 : g₁ z₀ = g₂ z₀) : ∀ z ∈ U, g₁ z = g₂ z := by
  have : ContractibleSpace U := hUc.contractibleSpace ⟨z₀, hz₀⟩
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let f : C(U, ℂ) := ⟨U.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hFc⟩
  have hu := cov.existsUnique_continuousMap_lifts f (a₀ := ⟨z₀, hz₀⟩) (e₀ := g₁ z₀)
    (hp1 z₀ hz₀) (fun a => hFs a.1 a.2)
  let G₁ : C(U, ℂ) := ⟨U.domRestrict g₁, h1.domRestrict⟩
  let G₂ : C(U, ℂ) := ⟨U.domRestrict g₂, h2.domRestrict⟩
  have hG : G₁ = G₂ := hu.unique (y₁ := G₁) (y₂ := G₂) ⟨rfl, funext fun a => hp1 a.1 a.2⟩
    ⟨h0.symm, funext fun a => hp2 a.1 a.2⟩
  intro z hz
  exact congrArg (fun G : C(U, ℂ) => G ⟨z, hz⟩) hG

/-! ## Section 1: Power series regularity and Parseval for Conjunct 1 -/

lemma pow_series_geom_bound {b : ℕ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (R₁ M : ℝ), r < R₁ ∧ R₁ < 1 ∧ 0 < M ∧
      ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) r, ‖b k * z ^ k‖ ≤ M * (r / R₁) ^ k := by
  set R₁ : ℝ := (r + 1) / 2
  have hR₁_gt : r < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < 1 := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_mem : (R₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
    exact hR₁_lt
  have hsum : Summable (fun k : ℕ => b k * (R₁ : ℂ) ^ k) := hb (R₁ : ℂ) hR₁_mem
  have htend : Tendsto (fun k : ℕ => ‖b k * (R₁ : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (hsum.tendsto_atTop_zero).norm
  have hbd : BddAbove (Set.range fun k : ℕ => ‖b k * (R₁ : ℂ) ^ k‖) :=
    htend.bddAbove_range
  obtain ⟨M₀, hM₀⟩ := hbd
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  refine ⟨R₁, M, hR₁_gt, hR₁_lt, hM_pos, fun k z hz => ?_⟩
  have hzk : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hMk : ‖b k‖ * R₁ ^ k ≤ M := by
    have hk := hM₀ ⟨k, rfl⟩
    have hnorm : ‖b k * (R₁ : ℂ) ^ k‖ = ‖b k‖ * R₁ ^ k := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]
    linarith [le_max_left M₀ 1]
  have hR1_mul : ‖b k‖ * r ^ k = (‖b k‖ * R₁ ^ k) * (r / R₁) ^ k := by
    have h1 : r = R₁ * (r / R₁) := (mul_div_cancel₀ r hR₁_pos.ne').symm
    conv_lhs => rw [h1, mul_pow]
    ring
  rw [norm_mul, norm_pow]
  calc ‖b k‖ * ‖z‖ ^ k ≤ ‖b k‖ * r ^ k := by gcongr
    _ = (‖b k‖ * R₁ ^ k) * (r / R₁) ^ k := hR1_mul
    _ ≤ M * (r / R₁) ^ k := mul_le_mul_of_nonneg_right hMk (by positivity)

lemma pow_series_analyticOnNhd {b : ℕ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k)) :
    AnalyticOnNhd ℂ (fun z => ∑' k : ℕ, b k * z ^ k) (ball (0 : ℂ) 1) := by
  have hdiff : DifferentiableOn ℂ (fun z => ∑' k : ℕ, b k * z ^ k) (ball (0 : ℂ) 1) := by
    intro z hz
    obtain ⟨r, hzr, hr1⟩ := exists_between (mem_ball_zero_iff.mp hz)
    have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
    obtain ⟨R₁, M, hR₁_gt, hR₁_lt, _, hbound⟩ := pow_series_geom_bound hb hr0.le hr1
    have h_sum_q : Summable (fun k : ℕ => M * (r / R₁) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg hr0.le (by linarith))
        ((div_lt_one (by linarith)).mpr hR₁_gt)).mul_left M
    have hdiff_r : DifferentiableOn ℂ (fun w => ∑' k : ℕ, b k * w ^ k) (ball (0 : ℂ) r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm h_sum_q ?_ isOpen_ball ?_
      · intro k; fun_prop
      · intro k w hw
        exact hbound k w (ball_subset_closedBall hw)
    exact (hdiff_r.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr))).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_ball

lemma pow_series_deriv_hasSum {b : ℕ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * b (k + 1) * z ^ k)
      (deriv (fun w => ∑' k : ℕ, b k * w ^ k) z) := by
  obtain ⟨r, hzr, hr1⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  obtain ⟨R₁, M, hR₁_gt, _, _, hbound⟩ := pow_series_geom_bound hb hr0.le hr1
  have hu : Summable (fun k : ℕ => M * (r / R₁) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le (by linarith))
      ((div_lt_one (by linarith)).mpr hR₁_gt)).mul_left M
  have hs := Complex.hasSum_deriv_of_summable_norm hu (F := fun k w => b k * w ^ k)
    (fun k => by fun_prop) isOpen_ball
    (fun k w hw => hbound k w (ball_subset_closedBall hw)) (mem_ball_zero_iff.mpr hzr)
  have hderiv_k : ∀ k : ℕ, deriv (fun w : ℂ => b k * w ^ k) z =
      if k = 0 then 0 else (k : ℂ) * b k * z ^ (k - 1) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hd : HasDerivAt (fun w : ℂ => b (k + 1) * w ^ (k + 1))
          (b (k + 1) * (((k + 1 : ℕ) : ℂ) * z ^ k)) z :=
        (hasDerivAt_pow (k + 1) z).const_mul (b (k + 1))
      rw [hd.deriv]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hs' : HasSum (fun k : ℕ => if k = 0 then (0 : ℂ) else (k : ℂ) * b k * z ^ (k - 1))
      (deriv (fun w => ∑' k : ℕ, b k * w ^ k) z) := by
    refine hs.congr_fun fun k => ?_
    exact (hderiv_k k).symm
  rw [← hasSum_nat_add_iff' 1] at hs'
  simpa using hs'

lemma integral_cexp_int_mul_zero_two_pi (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm_ne : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
        convert (ht.const_mul (m : ℂ)).mul_const Complex.I using 1
        ring
      have h2 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi) :
      IntervalIntegrable _ volume _ _)]
    have h2pi : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, sub_self]

lemma integral_cexp_int_mul_neg_pi_pi (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hm_ne : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
        convert (ht.const_mul (m : ℂ)).mul_const Complex.I using 1
        ring
      have h2 := h1.cexp.div_const ((m : ℂ) * Complex.I)
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi :
      IntervalIntegrable _ volume _ _)]
    have hdiff : (m : ℂ) * (Real.pi : ℂ) * Complex.I =
        (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

lemma parseval_finite_integral (b : ℕ → ℂ) {r : ℝ} (_hr0 : 0 < r) (N : ℕ) :
    let A : ℝ → ℂ := fun θ =>
      ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) +
        ∑ k ∈ Finset.range (N + 1), star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    let B : ℝ → ℂ := fun θ =>
      (-(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) +
        ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
          Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), A θ * B θ =
      (-(r ^ 2 : ℂ)⁻¹) +
        ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) : ℂ) := by
  intro A B
  have hc_int : ∀ (c : ℂ) (m : ℤ),
      (∫ θ in (0 : ℝ)..(2 * Real.pi), c * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
        if m = 0 then (2 * Real.pi : ℂ) * c else 0 := by
    intro c m
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_zero_two_pi m]
    split_ifs <;> ring
  have hc_int_able : ∀ (c : ℂ) (m : ℤ),
      IntervalIntegrable (fun θ : ℝ => c * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _
  have hAB_expand : ∀ θ : ℝ, A θ * B θ =
      (-(r ^ 2 : ℂ)⁻¹ * Complex.exp ((0 : ℤ) * (θ : ℂ) * Complex.I)) +
      (∑ m ∈ Finset.range N, ((r : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)) *
        Complex.exp (((m + 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) +
      (∑ k ∈ Finset.range (N + 1), (-(r : ℂ)⁻¹ * star (b k) * (r : ℂ) ^ k) *
        Complex.exp ((-(k + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) +
      (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range N,
        (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1))) *
          Complex.exp (((((m + 1 : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    intro θ
    have h0 : ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
        (-(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        -(r ^ 2 : ℂ)⁻¹ * Complex.exp ((0 : ℤ) * (θ : ℂ) * Complex.I) := by
      rw [show ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
          (-(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
          = -((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + (-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I = (0 : ℤ) * (θ : ℂ) * Complex.I by push_cast; ring]
      rw [← mul_inv, ← sq]
    have h1 : (∑ m ∈ Finset.range N, ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
          Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
        ∑ m ∈ Finset.range N, ((r : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)) *
          Complex.exp (((m + 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
          (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
          = ((r : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
    have h2 : (∑ k ∈ Finset.range (N + 1), (star (b k) * (r : ℂ) ^ k *
          Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (-(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
        ∑ k ∈ Finset.range (N + 1), (-(r : ℂ)⁻¹ * star (b k) * (r : ℂ) ^ k) *
          Complex.exp ((-(k + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
          (-(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
          = (-(r : ℂ)⁻¹ * star (b k) * (r : ℂ) ^ k) *
              (Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
    have h3 : (∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range N,
        (star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
        ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range N,
          (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1))) *
            Complex.exp (((((m + 1 : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      rw [show (star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
          (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
            Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
          = (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1))) *
              (Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) by ring]
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [A, B]
    rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [h0, h1, h2, h3]
    ring
  simp_rw [hAB_expand]
  have hi0 := hc_int_able (-(r ^ 2 : ℂ)⁻¹) 0
  have hi1 : IntervalIntegrable (fun θ => ∑ m ∈ Finset.range N,
      ((r : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)) *
        Complex.exp (((m + 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun θ => ∑ k ∈ Finset.range (N + 1),
      (-(r : ℂ)⁻¹ * star (b k) * (r : ℂ) ^ k) *
        Complex.exp ((-(k + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi3 : IntervalIntegrable (fun θ => ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range N,
      (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1))) *
        Complex.exp (((((m + 1 : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1]
  rw [hc_int (-(r ^ 2 : ℂ)⁻¹) 0]
  simp only [↓reduceIte]
  have hsum1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range N,
      ((r : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)) *
        Complex.exp (((m + 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun m _ => hc_int_able _ _]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hc_int _ ((m : ℤ) + 2)]
    split_ifs with h
    · omega
    · rfl
  have hsum2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ Finset.range (N + 1),
      (-(r : ℂ)⁻¹ * star (b k) * (r : ℂ) ^ k) *
        Complex.exp ((-(k + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-(r : ℂ)⁻¹ * star (b k) * (r : ℂ) ^ k) *
          Complex.exp (((-((k : ℤ) + 1) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
      rw [hc_int _ (-((k : ℤ) + 1))]
      split_ifs with h
      · omega
      · rfl
    convert h0 using 3 with θ
    push_cast; ring
  have hsum3 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ k ∈ Finset.range (N + 1), ∑ m ∈ Finset.range N,
        (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1))) *
          Complex.exp (((((m + 1 : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * ∑ m ∈ Finset.range N,
        (((m + 1 : ℕ) : ℝ) * ‖b (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    have heach : ∀ k ∈ Finset.range (N + 1),
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range N,
          (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1))) *
            Complex.exp (((((m + 1 : ℤ) - (k : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
        ∑ m ∈ Finset.range N,
          if (m + 1 : ℤ) - (k : ℤ) = 0 then
            (2 * Real.pi : ℂ) * (star (b k) * (r : ℂ) ^ k * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)))
          else 0 := by
      intro k _
      rw [intervalIntegral.integral_finsetSum fun m _ => hc_int_able _ _]
      exact Finset.sum_congr rfl fun m _ => hc_int _ _
    rw [Finset.sum_congr rfl heach, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < N := Finset.mem_range.mp hm
    rw [Finset.sum_eq_single (m + 1)]
    · split_ifs with h
      · have hnorm : star (b (m + 1)) * b (m + 1) = (‖b (m + 1)‖ ^ 2 : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have hrpow : (r : ℂ) ^ (m + 1) * (r : ℂ) ^ (m + 1) = ((r ^ (2 * (m + 1)) : ℝ) : ℂ) := by
          rw [← pow_add, ← two_mul]; push_cast; rfl
        calc (2 * Real.pi : ℂ) * (star (b (m + 1)) * (r : ℂ) ^ (m + 1) *
              (((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1)))
            = (2 * Real.pi : ℂ) * (((m + 1 : ℕ) : ℂ) * (star (b (m + 1)) * b (m + 1)) *
                ((r : ℂ) ^ (m + 1) * (r : ℂ) ^ (m + 1))) := by ring
          _ = (2 * Real.pi : ℂ) * (((m + 1 : ℕ) : ℝ) * ‖b (m + 1)‖ ^ 2 * r ^ (2 * (m + 1)) : ℂ) := by
              rw [hnorm, hrpow]; push_cast; ring
      · exact absurd (by push_cast; ring) h
    · intro k _ hk_ne
      split_ifs with h
      · omega
      · rfl
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum1, hsum2, hsum3, add_zero, add_zero]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

lemma parseval_area_integral {b : ℕ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let φ : ℂ → ℂ := fun z => ∑' k : ℕ, b k * z ^ k
    let g : ℂ → ℂ := fun z => z⁻¹ + φ z
    let I : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          deriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ∧
    I.re = -(r ^ 2)⁻¹ + ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
  intro φ g I
  obtain ⟨R₁, M, hR₁_gt, hR₁_lt, hM_pos, hbound⟩ := pow_series_geom_bound hb hr0.le hr1
  have hq_nonneg : 0 ≤ r / R₁ := div_nonneg hr0.le (by linarith)
  have hq_lt : r / R₁ < 1 := (div_lt_one (by linarith)).mpr hR₁_gt
  have hsum_q : Summable (fun k : ℕ => M * (r / R₁) ^ k) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left M
  have hM_pos' : 0 < M := hM_pos
  have hu_pos : 0 ≤ r / R₁ := hq_nonneg
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := pow_series_analyticOnNhd hb
  have hderiv_g : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, deriv g z = -(z ^ 2)⁻¹ + deriv φ z := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
    have h2 : HasDerivAt φ (deriv φ z) z := (hφ_an z hz.1).differentiableAt.hasDerivAt
    exact (h1.add h2).deriv
  let zθ : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hzθ_norm : ∀ θ : ℝ, ‖zθ θ‖ = r := by
    intro θ
    simp [zθ, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I]
  have hzθ_mem : ∀ θ : ℝ, zθ θ ∈ ball (0 : ℂ) 1 \ {0} := by
    intro θ
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hzθ_norm]; exact hr1
    · intro h0
      have hnz := hzθ_norm θ
      rw [Set.mem_singleton_iff.mp h0, norm_zero] at hnz
      linarith
  -- Partial sums of star(g(zθ)) and zθ * deriv g(zθ)
  let A : ℕ → ℝ → ℂ := fun N θ =>
    ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) +
      ∑ k ∈ Finset.range (N + 1), star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  let B : ℕ → ℝ → ℂ := fun N θ =>
    (-(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) +
      ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
        Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  have hA_term : ∀ (k : ℕ) (θ : ℝ),
      star (b k * (zθ θ) ^ k) =
        star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    intro k θ
    simp only [zθ, mul_pow, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_nat_mul]
    have hconj : (starRingEnd ℂ) (Complex.exp ((k : ℕ) * ((θ : ℂ) * Complex.I))) =
        Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hconj]
    ring
  have hA_lim : ∀ θ : ℝ, Tendsto (fun N => A N θ) atTop (𝓝 (star (g (zθ θ)))) := by
    intro θ
    have hs : Summable (fun k : ℕ => b k * (zθ θ) ^ k) := hb (zθ θ) (hzθ_mem θ).1
    have hs_star : HasSum (fun k : ℕ => star (b k * (zθ θ) ^ k)) (star (φ (zθ θ))) := by
      convert hs.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj using 1 <;> rfl
    have htend_sum : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1),
        star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
        atTop (𝓝 (star (φ (zθ θ)))) := by
      have hsub : Tendsto (fun N => ∑ k ∈ Finset.range N, star (b k * (zθ θ) ^ k))
          atTop (𝓝 (star (φ (zθ θ)))) := hs_star.tendsto_sum_nat
      have hshift := hsub.comp (tendsto_add_atTop_nat 1)
      refine hshift.congr fun N => ?_
      refine Finset.sum_congr rfl fun k _ => hA_term k θ
    have hinv_star : star ((zθ θ)⁻¹) = (r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
      have hexp : star (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [star_inv₀, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg, Complex.exp_neg, inv_inv]
      calc star ((zθ θ)⁻¹) = star ((r : ℂ)⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by
            simp only [zθ, mul_inv, mul_comm]
        _ = (star (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) * star ((r : ℂ)⁻¹) := star_mul _ _
        _ = (r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [hexp, star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_comm]
    simpa only [A, g, star_add, hinv_star] using tendsto_const_nhds.add htend_sum
  have hB_lim : ∀ θ : ℝ, Tendsto (fun N => B N θ) atTop (𝓝 (zθ θ * deriv g (zθ θ))) := by
    intro θ
    have hds := pow_series_deriv_hasSum hb (hzθ_mem θ).1
    have hds_mul := hds.mul_left (zθ θ)
    have hzθ_inv : zθ θ * (-(zθ θ ^ 2)⁻¹) = -(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      have hz0 := (hzθ_mem θ).2
      have hexp : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_neg]; congr 1; push_cast; ring
      calc zθ θ * (-(zθ θ ^ 2)⁻¹) = -(zθ θ)⁻¹ := by field_simp
        _ = -((r : ℂ)⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by
            simp only [zθ, mul_inv]
        _ = -(r : ℂ)⁻¹ * Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by rw [hexp]; ring
    have hterm : ∀ m : ℕ, zθ θ * (((m + 1 : ℕ) : ℂ) * b (m + 1) * (zθ θ) ^ m) =
        ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
          Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      intro m
      simp only [zθ, mul_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I)) =
          Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (((m + 1 : ℕ) : ℂ) * b (m + 1) * ((r : ℂ) ^ m * Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I))))
          = ((m + 1 : ℕ) : ℂ) * b (m + 1) * ((r : ℂ) ^ m * (r : ℂ)) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hexp, ← pow_succ]
    have htend : Tendsto (fun N => ∑ m ∈ Finset.range N,
        ((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
          Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
        atTop (𝓝 (zθ θ * deriv φ (zθ θ))) :=
      (hds_mul.tendsto_sum_nat).congr fun N => Finset.sum_congr rfl fun m _ => hterm m
    rw [hderiv_g (zθ θ) (hzθ_mem θ), mul_add, hzθ_inv]
    exact tendsto_const_nhds.add htend
  -- Uniform bound on A N θ and B N θ
  let CA : ℝ := r⁻¹ + ∑' k : ℕ, M * (r / R₁) ^ k
  have hA_bd : ∀ N θ, ‖A N θ‖ ≤ CA := by
    intro N θ
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ k : ℕ, ‖star (b k) * (r : ℂ) ^ k * Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
          M * (r / R₁) ^ k := by
        intro k
        have h1 := hbound k (r : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le])
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
        rw [norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have he1 : ‖Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
          have : (-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I = (((-(k : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [he1, mul_one]
        exact h1
      exact (Finset.sum_le_sum fun k _ => hterm_le k).trans
        (hsum_q.sum_le_tsum (Finset.range (N + 1)) (fun k _ => mul_nonneg hM_pos.le (pow_nonneg hq_nonneg k)))
  have hsum_dq : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * M * (r / R₁) ^ (m + 1)) := by
    have hs1 := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by rw [Real.norm_of_nonneg hq_nonneg]; exact hq_lt)).mul_left (M * (r / R₁))
    have hs2 := hsum_q.mul_left (r / R₁)
    refine (hs1.add hs2).congr fun m => ?_
    simp only [pow_succ]
    push_cast
    ring
  let CB : ℝ := r⁻¹ + ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * M * (r / R₁) ^ (m + 1)
  have hB_bd : ∀ N θ, ‖B N θ‖ ≤ CB := by
    intro N θ
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ?_ ?_
    · rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have he1 : ‖Complex.exp ((-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        have : (-(1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I = (((-θ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [he1, mul_one]
    · refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ m : ℕ, ‖((m + 1 : ℕ) : ℂ) * b (m + 1) * (r : ℂ) ^ (m + 1) *
          Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
          ((m + 1 : ℕ) : ℝ) * M * (r / R₁) ^ (m + 1) := by
        intro m
        have h1 := hbound (m + 1) (r : ℂ) (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le])
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]
        have he1 : ‖Complex.exp (((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
          have : ((m + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I = ((((m + 1 : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [he1, mul_one]
        calc ((m + 1 : ℕ) : ℝ) * ‖b (m + 1)‖ * r ^ (m + 1)
            = ((m + 1 : ℕ) : ℝ) * (‖b (m + 1)‖ * r ^ (m + 1)) := by ring
          _ ≤ ((m + 1 : ℕ) : ℝ) * (M * (r / R₁) ^ (m + 1)) := by gcongr
          _ = _ := by ring
      exact (Finset.sum_le_sum fun m _ => hterm_le m).trans
        (hsum_dq.sum_le_tsum (Finset.range N) (fun m _ => by positivity))
  have hint_AB : ∀ N : ℕ,
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), A N θ * B N θ =
        (-(r ^ 2 : ℂ)⁻¹) +
          ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) : ℂ) :=
    fun N => parseval_finite_integral b hr0 N
  -- Dominated convergence for N → ∞
  have hdom : Tendsto (fun N => ∫ θ in (0 : ℝ)..(2 * Real.pi), A N θ * B N θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), star (g (zθ θ)) * (zθ θ * deriv g (zθ θ)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => CA * CB)
      (Eventually.of_forall fun N => Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun N => Eventually.of_forall fun θ _ => by
        rw [norm_mul]
        exact mul_le_mul (hA_bd N θ) (hB_bd N θ) (norm_nonneg _) ((norm_nonneg (A N θ)).trans (hA_bd N θ)))
      intervalIntegrable_const
      (Eventually.of_forall fun θ _ => (hA_lim θ).mul (hB_lim θ))
  have hI_lim : Tendsto (fun N => (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), A N θ * B N θ)
      atTop (𝓝 I) :=
    (tendsto_const_nhds.mul hdom)
  have hI_re_lim : Tendsto (fun N => -(r ^ 2)⁻¹ +
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)))
      atTop (𝓝 I.re) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hI_lim
    refine hre.congr fun N => ?_
    change ((1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), A N θ * B N θ).re = _
    rw [hint_AB N]
    simp only [Complex.add_re, Complex.neg_re, Complex.inv_re]
    have hsum_re : (∑ k ∈ Finset.range N,
        (((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) : ℂ)).re =
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      norm_cast
    have hpow_re : ((r : ℂ) ^ 2).re = r ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hpow_nsq : Complex.normSq ((r : ℂ) ^ 2) = (r ^ 2) ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.normSq_ofReal]
      ring
    rw [hsum_re, hpow_re, hpow_nsq]
    field_simp [hr0.ne']
  have hpart : Tendsto (fun N => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)))
      atTop (𝓝 (I.re + (r ^ 2)⁻¹)) := by
    have hadd := hI_re_lim.add_const (r ^ 2)⁻¹
    simpa [add_assoc] using hadd
  have hhas : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)))
      (I.re + (r ^ 2)⁻¹) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).mpr hpart
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq]
  ring

/-! ## Section 2: Polar kernel, null-measure sphere image, winding bound, Fubini, Gronwall -/

lemma polar_inner_lt (a : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρa : ρ < ‖a‖) :
    (∫ φ in (-Real.pi)..Real.pi, (ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹) =
      2 * Real.pi * (ρ : ℂ) * a⁻¹ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hρ0.trans hρa)
  have hnorm_a : 0 < ‖a‖ := hρ0.trans hρa
  let q : ℝ := ρ / ‖a‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hnorm_a).mpr hρa
  have hterm : ∀ φ : ℝ,
      HasSum (fun n : ℕ => ((ρ : ℂ) * a⁻¹ * ((ρ : ℂ) / a) ^ n) *
          Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I))
        ((ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹) := by
    intro φ
    let z : ℂ := ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) / a
    have hz_norm : ‖z‖ < 1 := by
      simp only [z, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hq1
    have hgeom := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left ((ρ : ℂ) * a⁻¹)
    have hsum_eq : (ρ : ℂ) * a⁻¹ * (1 - z)⁻¹ =
        (ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹ := by
      have hexp : Real.cos φ + Real.sin φ * Complex.I = Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hexp]
      have hsub : 1 - z = (a - (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) / a := by
        simp only [z]; field_simp
      rw [hsub, inv_div]
      field_simp [ha0]
    rw [hsum_eq] at hgeom
    refine hgeom.congr_fun fun n => ?_
    simp only [z, div_pow, mul_pow, ← Complex.exp_nat_mul]
    ring
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n _ => ρ * ‖a‖⁻¹ * q ^ n)
    (fun n => Continuous.aestronglyMeasurable (by fun_prop))
    (fun n => Eventually.of_forall fun φ _ => by
      have hcexp : ‖Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)‖ = 1 := by
        rw [show (n : ℂ) * (φ : ℂ) * Complex.I = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hcexp, mul_one, norm_mul, norm_mul, norm_inv, norm_pow, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hρ0.le])
    (Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one hq0 hq1).mul_left (ρ * ‖a‖⁻¹))
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi :
      IntervalIntegrable _ volume _ _)
    (Eventually.of_forall fun φ _ => hterm φ)
  have hval : ∀ n : ℕ,
      (∫ φ in (-Real.pi)..Real.pi,
          ((ρ : ℂ) * a⁻¹ * ((ρ : ℂ) / a) ^ n) * Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) =
        if n = 0 then 2 * Real.pi * (ρ : ℂ) * a⁻¹ else 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul]
    have hcast : (∫ φ in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * (φ : ℂ) * Complex.I)) =
        if (n : ℤ) = 0 then (2 * Real.pi : ℂ) else 0 :=
      integral_cexp_int_mul_neg_pi_pi (n : ℤ)
    rw [hcast]
    cases n with
    | zero =>
      simp only [CharP.cast_eq_zero, ↓reduceIte, pow_zero, mul_one]
      ring
    | succ n =>
      split_ifs <;> (try omega) <;> simp_all
  have hsingle : HasSum (fun n : ℕ => if n = 0 then 2 * Real.pi * (ρ : ℂ) * a⁻¹ else 0)
      (2 * Real.pi * (ρ : ℂ) * a⁻¹) :=
    hasSum_single 0 fun n hn => by simp [hn]
  exact (hint_sum.congr_fun fun n => (hval n).symm).unique hsingle

lemma polar_inner_gt (a : ℂ) {ρ : ℝ} (hρ0 : 0 < ρ) (haρ : ‖a‖ < ρ) :
    (∫ φ in (-Real.pi)..Real.pi, (ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹) = 0 := by
  let q : ℝ := ‖a‖ / ρ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hρ0).mpr haρ
  have hterm : ∀ φ : ℝ,
      HasSum (fun n : ℕ => (-(a ^ n * (ρ : ℂ)⁻¹ ^ n)) *
          Complex.exp ((-(n + 1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I))
        ((ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹) := by
    intro φ
    let w : ℂ := (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
    have hz_norm : ‖a / w‖ < 1 := by
      simp only [w, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hq1
    have hgeom := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left (-(ρ : ℂ) * w⁻¹)
    have hsum_eq : -(ρ : ℂ) * w⁻¹ * (1 - a / w)⁻¹ =
        (ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹ := by
      have hexp : Real.cos φ + Real.sin φ * Complex.I = Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hexp]
      change -(ρ : ℂ) * w⁻¹ * (1 - a / w)⁻¹ = (ρ : ℂ) * (a - w)⁻¹
      have hsub : 1 - a / w = (w - a) / w := by field_simp
      rw [hsub, inv_div]
      have hneg : w - a = -(a - w) := by ring
      rw [hneg, div_neg]
      field_simp
    rw [hsum_eq] at hgeom
    refine hgeom.congr_fun fun n => ?_
    have hexp : (Complex.exp ((φ : ℂ) * Complex.I))⁻¹ ^ (n + 1) =
        Complex.exp ((-(n + 1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hw_inv : w⁻¹ = (ρ : ℂ)⁻¹ * (Complex.exp ((φ : ℂ) * Complex.I))⁻¹ := by
      simp only [w, mul_inv]
    have hrr : (ρ : ℂ) * (ρ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ0.ne')
    rw [hw_inv, div_pow, mul_pow]
    have hpow_exp : ((Complex.exp ((φ : ℂ) * Complex.I))⁻¹ * ((Complex.exp ((φ : ℂ) * Complex.I)) ^ n)⁻¹) =
        (Complex.exp ((φ : ℂ) * Complex.I))⁻¹ ^ (n + 1) := by
      rw [← inv_pow, ← pow_succ']
    calc (-(a ^ n * (ρ : ℂ)⁻¹ ^ n)) * Complex.exp ((-(n + 1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I)
        = -((ρ : ℂ) * (ρ : ℂ)⁻¹) * (a ^ n * (ρ : ℂ)⁻¹ ^ n) *
            ((Complex.exp ((φ : ℂ) * Complex.I))⁻¹ * ((Complex.exp ((φ : ℂ) * Complex.I)) ^ n)⁻¹) := by
            rw [hrr, hpow_exp, hexp]; ring
      _ = -(ρ : ℂ) * ((ρ : ℂ)⁻¹ * (Complex.exp ((φ : ℂ) * Complex.I))⁻¹) *
            (a ^ n / ((ρ : ℂ) ^ n * Complex.exp ((φ : ℂ) * Complex.I) ^ n)) := by
            rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n _ => q ^ n)
    (fun n => Continuous.aestronglyMeasurable (by fun_prop))
    (fun n => Eventually.of_forall fun φ _ => by
      rw [norm_mul, norm_neg, norm_mul, norm_pow, norm_pow, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      have hcexp : ‖Complex.exp ((-(n + 1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I)‖ = 1 := by
        have : (-(n + 1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I = (((-((n + 1 : ℝ)) * φ : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hcexp, mul_one, ← mul_pow, ← div_eq_mul_inv])
    (Eventually.of_forall fun _ _ => summable_geometric_of_lt_one hq0 hq1)
    (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi :
      IntervalIntegrable _ volume _ _)
    (Eventually.of_forall fun φ _ => hterm φ)
  have hval : ∀ n : ℕ,
      (∫ φ in (-Real.pi)..Real.pi,
          (-(a ^ n * (ρ : ℂ)⁻¹ ^ n)) * Complex.exp ((-(n + 1 : ℤ) : ℂ) * (φ : ℂ) * Complex.I)) = 0 := by
    intro n
    have hcast_eq : (-(n + 1 : ℤ) : ℂ) = ((-((n : ℤ) + 1) : ℤ) : ℂ) := by push_cast; ring
    rw [intervalIntegral.integral_const_mul, hcast_eq,
      integral_cexp_int_mul_neg_pi_pi (-((n : ℤ) + 1))]
    split_ifs with h
    · omega
    · simp
  have hzero : HasSum (fun _ : ℕ => (0 : ℂ)) 0 := hasSum_zero
  exact (hint_sum.congr_fun fun n => (hval n).symm).unique hzero

lemma lintegral_inv_sub_ball_le (a : ℂ) {M : ℝ} (hM : 0 < M) :
    (∫⁻ w in ball (0 : ℂ) M, ‖(a - w)⁻¹‖ₑ) ≤
      ENNReal.ofReal (max (‖a‖ + M) (2 * M)) * ENNReal.ofReal (2 * Real.pi) := by
  let R : ℝ := max (‖a‖ + M) (2 * M)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hsub : ∀ w ∈ ball (0 : ℂ) M, a - w ∈ ball (0 : ℂ) R := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    calc ‖a - w‖ ≤ ‖a‖ + ‖w‖ := norm_sub_le a w
      _ < ‖a‖ + M := by linarith
      _ ≤ R := le_max_left _ _
  have hle : (∫⁻ w in ball (0 : ℂ) M, ‖(a - w)⁻¹‖ₑ) ≤
      ∫⁻ w, (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) (a - w) := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ ball (0 : ℂ) M
    · simp [hw, hsub w hw]
    · simp [hw]
  have htrans : (∫⁻ w, (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) (a - w)) =
      ∫⁻ u, (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) u :=
    lintegral_sub_left_eq_self (fun u => (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) u) a
  have hpolar : (∫⁻ u, (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) u) =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) (Complex.polarCoord.symm p) :=
    (Complex.lintegral_comp_polarCoord_symm _).symm
  have heq_set : (∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator (fun u => ‖u⁻¹‖ₑ) (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) := by
    rw [Complex.polarCoord_target, ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun p => ?_
    rcases p with ⟨ρ, φ⟩
    by_cases hφ : φ ∈ Ioo (-Real.pi) Real.pi
    · by_cases hρ0 : 0 < ρ
      · have hnorm : ‖Complex.polarCoord.symm (ρ, φ)‖ = ρ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
        by_cases hρR : ρ < R
        · have hmem : Complex.polarCoord.symm (ρ, φ) ∈ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm]; exact hρR
          have hne0' : Complex.polarCoord.symm (ρ, φ) ≠ 0 :=
            norm_ne_zero_iff.mp (by rw [hnorm]; exact hρ0.ne')
          rw [Set.indicator_of_mem (Set.mk_mem_prod hρ0 hφ),
            Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Ioo.mpr ⟨hρ0, hρR⟩) hφ),
            Set.indicator_of_mem hmem, smul_eq_mul]
          dsimp only
          rw [eNorm_inv hne0', ← eNorm_norm (Complex.polarCoord.symm (ρ, φ)),
            hnorm, Real.eNorm_eq_ofReal_abs, abs_of_pos hρ0,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hρ0).ne' ENNReal.ofReal_ne_top]
        · have hmem : Complex.polarCoord.symm (ρ, φ) ∉ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm]; exact hρR
          have hnot : (ρ, φ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0, hρR]
          rw [Set.indicator_of_mem (Set.mk_mem_prod hρ0 hφ), Set.indicator_of_notMem hnot,
            Set.indicator_of_notMem hmem, smul_zero]
      · have hnot1 : (ρ, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0]
        have hnot2 : (ρ, φ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    · have hnot1 : (ρ, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by simp [hφ]
      have hnot2 : (ρ, φ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by simp [hφ]
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  have hfin : (∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) =
      ENNReal.ofReal R * ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod]
    simp only [Real.volume_Ioo, sub_zero]
    congr 2
    ring
  calc (∫⁻ w in ball (0 : ℂ) M, ‖(a - w)⁻¹‖ₑ)
      ≤ _ := hle
    _ = _ := htrans
    _ = _ := hpolar
    _ = _ := heq_set
    _ = ENNReal.ofReal R * ENNReal.ofReal (2 * Real.pi) := hfin

lemma lintegral_inv_sub_ball_lt_top (a : ℂ) {M : ℝ} (hM : 0 < M) :
    (∫⁻ w in ball (0 : ℂ) M, ‖(a - w)⁻¹‖ₑ) < ⊤ :=
  (lintegral_inv_sub_ball_le a hM).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

lemma polar_cauchy_kernel (a : ℂ) {M : ℝ} (hM : ‖a‖ < M) :
    (∫ w in ball (0 : ℂ) M, (a - w)⁻¹) = (Real.pi : ℂ) * star a := by
  have hM0 : 0 < M := (norm_nonneg a).trans_lt hM
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have heq_set : (∫ p in polarCoord.target,
      p.1 • (ball (0 : ℂ) M).indicator (fun w => (a - w)⁻¹) (Complex.polarCoord.symm p)) =
      ∫ p in Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 : ℂ) * (a - Complex.polarCoord.symm p)⁻¹ := by
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    rcases p with ⟨ρ, φ⟩
    by_cases hφ : φ ∈ Ioo (-Real.pi) Real.pi
    · by_cases hρ0 : 0 < ρ
      · have hnorm : ‖Complex.polarCoord.symm (ρ, φ)‖ = ρ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
        by_cases hρM : ρ < M
        · have hmem : Complex.polarCoord.symm (ρ, φ) ∈ ball (0 : ℂ) M := by
            rw [mem_ball_zero_iff, hnorm]; exact hρM
          rw [Set.indicator_of_mem (Set.mk_mem_prod hρ0 hφ),
            Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Ioo.mpr ⟨hρ0, hρM⟩) hφ),
            Set.indicator_of_mem hmem, Complex.real_smul]
        · have hmem : Complex.polarCoord.symm (ρ, φ) ∉ ball (0 : ℂ) M := by
            rw [mem_ball_zero_iff, hnorm]; exact hρM
          have hnot : (ρ, φ) ∉ Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi := by
            simp [hρ0, hρM]
          rw [Set.indicator_of_mem (Set.mk_mem_prod hρ0 hφ),
            Set.indicator_of_notMem hnot, Set.indicator_of_notMem hmem, smul_zero]
      · have hnot1 : (ρ, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0]
        have hnot2 : (ρ, φ) ∉ Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    · have hnot1 : (ρ, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by simp [hφ]
      have hnot2 : (ρ, φ) ∉ Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi := by simp [hφ]
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
  rw [heq_set]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * (a - Complex.polarCoord.symm p)⁻¹)
      (Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine ⟨?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      have hcont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
        simp_rw [Complex.polarCoord_symm_apply]
        fun_prop
      exact (Complex.continuous_ofReal.comp continuous_fst).measurable.mul
        ((measurable_const.sub hcont.measurable).inv)
    · rw [HasFiniteIntegral]
      have hlint : (∫⁻ p in Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi,
          ‖(p.1 : ℂ) * (a - Complex.polarCoord.symm p)⁻¹‖ₑ) =
          ∫⁻ w in ball (0 : ℂ) M, ‖(a - w)⁻¹‖ₑ := by
        rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
          show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
          ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
          ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
        refine lintegral_congr fun p => ?_
        rcases p with ⟨ρ, φ⟩
        by_cases hφ : φ ∈ Ioo (-Real.pi) Real.pi
        · by_cases hρ0 : 0 < ρ
          · have hnorm : ‖Complex.polarCoord.symm (ρ, φ)‖ = ρ := by
              rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            by_cases hρM : ρ < M
            · have hmem : Complex.polarCoord.symm (ρ, φ) ∈ ball (0 : ℂ) M := by
                rw [mem_ball_zero_iff, hnorm]; exact hρM
              rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Ioo.mpr ⟨hρ0, hρM⟩) hφ),
                Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Ioi.mpr hρ0) hφ),
                Set.indicator_of_mem hmem, smul_eq_mul]
              dsimp only
              rw [eNorm_mul, ← eNorm_norm (ρ : ℂ), Complex.norm_real, Real.norm_of_nonneg hρ0.le,
                Real.eNorm_of_nonneg hρ0.le]
            · have hmem : Complex.polarCoord.symm (ρ, φ) ∉ ball (0 : ℂ) M := by
                rw [mem_ball_zero_iff, hnorm]; exact hρM
              have hnot : (ρ, φ) ∉ Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0, hρM]
              rw [Set.indicator_of_notMem hnot,
                Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Ioi.mpr hρ0) hφ),
                Set.indicator_of_notMem hmem, smul_zero]
          · have hnot1 : (ρ, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0]
            have hnot2 : (ρ, φ) ∉ Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi := by simp [hρ0]
            rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
        · have hnot1 : (ρ, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by simp [hφ]
          have hnot2 : (ρ, φ) ∉ Ioo (0 : ℝ) M ×ˢ Ioo (-Real.pi) Real.pi := by simp [hφ]
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
      rw [hlint]
      exact lintegral_inv_sub_ball_lt_top a hM0
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  let G : ℝ → ℂ := fun ρ => ∫ φ in (-Real.pi)..Real.pi,
    (ρ : ℂ) * (a - (ρ : ℂ) * (Real.cos φ + Real.sin φ * Complex.I))⁻¹
  have hinner : ∀ ρ : ℝ,
      (∫ φ in Ioo (-Real.pi) Real.pi, (ρ : ℂ) * (a - Complex.polarCoord.symm (ρ, φ))⁻¹) = G ρ := by
    intro ρ
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp [G, Complex.polarCoord_symm_apply]
  simp_rw [hinner]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM0.le]
  by_cases ha0 : a = 0
  · subst ha0
    simp only [star_zero, mul_zero]
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards with ρ hρ
    rw [Set.uIoc_of_le hM0.le] at hρ
    exact polar_inner_gt 0 hρ.1 (by simpa using hρ.1)
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := ‖a‖) (c := M)]
    · have h1 : (∫ ρ in (0 : ℝ)..‖a‖, G ρ) = (Real.pi : ℂ) * star a := by
        have hcongr : ∫ ρ in (0 : ℝ)..‖a‖, G ρ = ∫ ρ in (0 : ℝ)..‖a‖, (2 * Real.pi * (ρ : ℂ) * a⁻¹) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ ρ ∂volume, ρ ∈ Ι (0 : ℝ) ‖a‖ → G ρ = 2 * Real.pi * (ρ : ℂ) * a⁻¹ := by
            have hlt : ∀ᵐ ρ ∂volume, ρ ≠ ‖a‖ := ae_iff.mpr (by simp)
            filter_upwards [hlt] with ρ hρneq hρmem
            rw [Set.uIoc_of_le ha_pos.le] at hρmem
            exact polar_inner_lt a hρmem.1 (lt_of_le_of_ne hρmem.2 hρneq)
          exact hne
        rw [hcongr]
        have hd : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ => (Real.pi : ℂ) * (t : ℂ) ^ 2 * a⁻¹)
            (2 * Real.pi * (ρ : ℂ) * a⁻¹) ρ := by
          intro ρ
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (ρ : ℂ)) ρ := by
            simpa using (hasDerivAt_pow 2 (ρ : ℂ)).comp_ofReal
          convert (h1.const_mul (Real.pi : ℂ)).mul_const a⁻¹ using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hd ρ)
          (Continuous.intervalIntegrable (by fun_prop) 0 ‖a‖ :
          IntervalIntegrable _ volume _ _)]
        simp only [Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, sub_zero]
        have hnorm : ((‖a‖ : ℂ) ^ 2) = a * star a := by
          rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hnorm]
        field_simp [ha0]
      have h2 : (∫ ρ in ‖a‖..M, G ρ) = 0 := by
        refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
        filter_upwards with ρ hρ
        rw [Set.uIoc_of_le hM.le] at hρ
        exact polar_inner_gt a (ha_pos.trans hρ.1) hρ.1
      rw [h1, h2, add_zero]
    · have hint1 : IntervalIntegrable G volume 0 ‖a‖ := by
        refine (Continuous.intervalIntegrable (by fun_prop : Continuous fun ρ : ℝ => 2 * Real.pi * (ρ : ℂ) * a⁻¹) 0 ‖a‖).congr_ae ?_
        have hlt : ∀ᵐ ρ ∂volume, ρ ≠ ‖a‖ := ae_iff.mpr (by simp)
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hlt] with ρ hρneq hρmem
        rw [Set.uIoc_of_le ha_pos.le] at hρmem
        exact (polar_inner_lt a hρmem.1 (lt_of_le_of_ne hρmem.2 hρneq)).symm
      exact hint1
    · have hint2 : IntervalIntegrable G volume ‖a‖ M := by
        refine (intervalIntegrable_const (c := (0 : ℂ))).congr_ae ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
        filter_upwards with ρ hρmem
        rw [Set.uIoc_of_le hM.le] at hρmem
        exact (polar_inner_gt a (ha_pos.trans hρmem.1) hρmem.1).symm
      exact hint2

lemma volume_image_circle_eq_zero {g : ℂ → ℂ} {r : ℝ}
    (hgd : ContinuousOn (fun θ : ℝ => deriv (fun t : ℝ => g ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) θ)
      (Icc (-Real.pi) Real.pi))
    (hg_diff : ∀ θ : ℝ, DifferentiableAt ℝ (fun t : ℝ => g ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) θ) :
    volume (g '' sphere (0 : ℂ) r) = 0 := by
  let γ : ℝ → ℂ := fun θ => g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have himg : g '' sphere (0 : ℂ) r ⊆ γ '' Icc (-Real.pi) Real.pi := by
    rintro w ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have hnorm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hzeq : (r : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
      rw [← hnorm]
      exact Complex.norm_mul_exp_arg_mul_I z
    simp only [γ, hzeq]
  have hcomp : IsCompact (Icc (-Real.pi) Real.pi) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hgd.norm
  let L : ℝ := max B 0
  have hL0 : 0 ≤ L := le_max_right B 0
  have hderiv_le : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖deriv γ θ‖ ≤ L := fun θ hθ =>
    (hB ⟨θ, hθ, rfl⟩).trans (le_max_left B 0)
  have hLip : ∀ θ₁ ∈ Icc (-Real.pi) Real.pi, ∀ θ₂ ∈ Icc (-Real.pi) Real.pi,
      ‖γ θ₁ - γ θ₂‖ ≤ L * |θ₁ - θ₂| := fun θ₁ h₁ θ₂ h₂ => by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-Real.pi) Real.pi).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hg_diff x) hderiv_le h₂ h₁
  have hmeas_le : ∀ N : ℕ, 1 ≤ N →
      volume (γ '' Icc (-Real.pi) Real.pi) ≤
        ENNReal.ofReal (4 * (L * Real.pi) ^ 2 / (N : ℝ)) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let wlen : ℝ := 2 * Real.pi / N
    let c : ℕ → ℝ := fun k => -Real.pi + ((k : ℝ) + 1 / 2) * wlen
    let δ : ℝ := L * Real.pi / N
    have hδ0 : 0 ≤ δ := by positivity
    let box : ℕ → Set ℂ := fun k =>
      Icc ((γ (c k)).re - δ) ((γ (c k)).re + δ) ×ℂ
        Icc ((γ (c k)).im - δ) ((γ (c k)).im + δ)
    have hcover : γ '' Icc (-Real.pi) Real.pi ⊆ ⋃ k ∈ Finset.range N, box k := by
      rintro w ⟨θ, hθ, rfl⟩
      have hθ_ge : 0 ≤ θ + Real.pi := by linarith [hθ.1]
      have hθ_le : θ + Real.pi ≤ 2 * Real.pi := by linarith [hθ.2]
      let k0 : ℕ := min (Nat.floor ((θ + Real.pi) / wlen)) (N - 1)
      have hk0_lt : k0 < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) one_pos)
      refine Set.mem_biUnion (Finset.mem_range.mpr hk0_lt) ?_
      have hk0_mem : c k0 ∈ Icc (-Real.pi) Real.pi := by
        have hk0_le : (k0 : ℝ) ≤ N - 1 := by exact_mod_cast (min_le_right _ _)
        have hw_pos : 0 < wlen := by positivity
        constructor
        · have : 0 ≤ ((k0 : ℝ) + 1 / 2) * wlen := by positivity
          dsimp [c]; linarith
        · dsimp [c]
          have h1 : ((k0 : ℝ) + 1 / 2) * wlen ≤ (N : ℝ) * wlen := by
            gcongr; linarith
          have h2 : (N : ℝ) * wlen = 2 * Real.pi := by dsimp [wlen]; field_simp
          linarith
      have hdist : |θ - c k0| ≤ Real.pi / N := by
        have hw_pos : 0 < wlen := by positivity
        have h1 : (k0 : ℝ) * wlen ≤ θ + Real.pi := by
          have hk_le_fl : (k0 : ℝ) ≤ Nat.floor ((θ + Real.pi) / wlen) := by
            exact_mod_cast min_le_left _ _
          have hfl_le : (Nat.floor ((θ + Real.pi) / wlen) : ℝ) ≤ (θ + Real.pi) / wlen :=
            Nat.floor_le (div_nonneg hθ_ge hw_pos.le)
          calc (k0 : ℝ) * wlen ≤ (Nat.floor ((θ + Real.pi) / wlen) : ℝ) * wlen := by gcongr
            _ ≤ ((θ + Real.pi) / wlen) * wlen := by gcongr
            _ = θ + Real.pi := div_mul_cancel₀ _ hw_pos.ne'
        have h2 : θ + Real.pi ≤ ((k0 : ℝ) + 1) * wlen := by
          by_cases hmin : Nat.floor ((θ + Real.pi) / wlen) ≤ N - 1
          · have hk_eq : k0 = Nat.floor ((θ + Real.pi) / wlen) := min_eq_left hmin
            rw [hk_eq]
            have hlt := Nat.lt_floor_add_one ((θ + Real.pi) / wlen)
            have hmul : (θ + Real.pi) / wlen * wlen ≤ ((Nat.floor ((θ + Real.pi) / wlen) : ℝ) + 1) * wlen := by
              gcongr
            rwa [div_mul_cancel₀ _ hw_pos.ne'] at hmul
          · have hk_eq : k0 = N - 1 := min_eq_right (le_of_not_ge hmin)
            have hcast : (k0 : ℝ) + 1 = (N : ℝ) := by
              rw [hk_eq, Nat.cast_sub hN, Nat.cast_one]
              ring
            rw [hcast]
            have hmul : (N : ℝ) * wlen = 2 * Real.pi := by dsimp [wlen]; field_simp
            linarith
        rw [abs_le]
        dsimp [c]
        have hw2 : wlen / 2 = Real.pi / N := by dsimp [wlen]; ring
        constructor
        · linarith
        · linarith
      have hnorm_diff : ‖γ θ - γ (c k0)‖ ≤ δ := by
        calc ‖γ θ - γ (c k0)‖ ≤ L * |θ - c k0| := hLip θ hθ (c k0) hk0_mem
          _ ≤ L * (Real.pi / N) := mul_le_mul_of_nonneg_left hdist hL0
          _ = δ := by dsimp [δ]; ring
      have hre := (Complex.abs_re_le_norm (γ θ - γ (c k0))).trans hnorm_diff
      have him := (Complex.abs_im_le_norm (γ θ - γ (c k0))).trans hnorm_diff
      rw [abs_le, Complex.sub_re] at hre
      rw [abs_le, Complex.sub_im] at him
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hbox_vol : ∀ k : ℕ, volume (box k) = ENNReal.ofReal (4 * δ ^ 2) := by
      intro k
      have hbox_eq : box k = Complex.measurableEquivRealProd ⁻¹'
          (Icc ((γ (c k)).re - δ) ((γ (c k)).re + δ) ×ˢ
            Icc ((γ (c k)).im - δ) ((γ (c k)).im + δ)) := by
        ext z
        simp only [box, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Complex.mem_reProdIm,
          Complex.measurableEquivRealProd_apply]
      rw [hbox_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    have hsum_vol : volume (⋃ k ∈ Finset.range N, box k) ≤
        ENNReal.ofReal (4 * (L * Real.pi) ^ 2 / (N : ℝ)) := by
      calc volume (⋃ k ∈ Finset.range N, box k)
          ≤ ∑ k ∈ Finset.range N, volume (box k) := measure_biUnion_finset_le _ _
        _ = ∑ _k ∈ Finset.range N, ENNReal.ofReal (4 * δ ^ 2) := Finset.sum_congr rfl fun k _ => hbox_vol k
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (4 * δ ^ 2) := by simp [nsmul_eq_mul]
        _ = ENNReal.ofReal ((N : ℝ) * (4 * δ ^ 2)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        _ = ENNReal.ofReal (4 * (L * Real.pi) ^ 2 / (N : ℝ)) := by
            congr 1; dsimp [δ]; field_simp
    exact (measure_mono hcover).trans hsum_vol
  have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (4 * (L * Real.pi) ^ 2 / (N : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => 4 * (L * Real.pi) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  have hzero : volume (γ '' Icc (-Real.pi) Real.pi) ≤ 0 :=
    ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun N hN => hmeas_le N hN)
  exact le_antisymm ((measure_mono himg).trans hzero) bot_le

lemma winding_H_eq (φ : ℂ → ℂ) (w z : ℂ) (hz : z ≠ 0) :
    1 + z * (φ z - w) = z * (z⁻¹ + φ z - w) := by
  calc 1 + z * (φ z - w) = z * z⁻¹ + z * (φ z - w) := by rw [mul_inv_cancel₀ hz]
    _ = z * (z⁻¹ + φ z - w) := by ring

lemma winding_H_deriv {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (w : ℂ) :
    ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      deriv (fun u : ℂ => 1 + u * (φ u - w)) z =
        ((z⁻¹ + φ z - w) + z * deriv (fun u : ℂ => u⁻¹ + φ u) z) := by
  intro z hz
  let g : ℂ → ℂ := fun u => u⁻¹ + φ u
  let H : ℂ → ℂ := fun u => 1 + u * (φ u - w)
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1 \ {0}) := fun u hu =>
    (analyticAt_id.inv hu.2).add (hφ u hu.1)
  have hd_g : HasDerivAt (fun u : ℂ => g u - w) (deriv g z) z :=
    ((hg_an z hz).differentiableAt.hasDerivAt).sub_const w
  have hd_mul : HasDerivAt (fun u : ℂ => u * (g u - w)) ((1 : ℂ) * (g z - w) + z * deriv g z) z :=
    (hasDerivAt_id z).mul hd_g
  have hev : H =ᶠ[𝓝 z] (fun u : ℂ => u * (g u - w)) :=
    Filter.Eventually.mono ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
      fun u hu => winding_H_eq φ w u hu.2
  rw [(hd_mul.congr_of_eventuallyEq hev).deriv, one_mul]

lemma winding_log_deriv_sub {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw_sphere : w ∉ (fun z : ℂ => z⁻¹ + φ z) '' sphere (0 : ℂ) r) :
    let g : ℂ → ℂ := fun z => z⁻¹ + φ z
    let H : ℂ → ℂ := fun z => 1 + z * (φ z - w)
    (∮ z in C(0, r), deriv g z / (g z - w)) =
      (∮ z in C(0, r), deriv H z / H z) - 2 * Real.pi * Complex.I := by
  intro g H
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) := fun z hz =>
    analyticAt_const.add (analyticAt_id.mul ((hφ z hz).sub analyticAt_const))
  have hsphere_sub : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) 1 \ {0} := by
    intro z hz
    have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    refine ⟨mem_ball_zero_iff.mpr (by rw [hzn]; exact hr1), ?_⟩
    intro h0
    rw [Set.mem_singleton_iff.mp h0, norm_zero] at hzn
    linarith
  have hgzw_ne : ∀ z ∈ sphere (0 : ℂ) r, g z - w ≠ 0 := by
    intro z hz h0
    exact hw_sphere ⟨z, hz, sub_eq_zero.mp h0⟩
  have hH_sphere_ne : ∀ z ∈ sphere (0 : ℂ) r, H z ≠ 0 := by
    intro z hz
    have hz_mem := hsphere_sub hz
    dsimp only [H]
    rw [winding_H_eq φ w z hz_mem.2]
    exact mul_ne_zero hz_mem.2 (hgzw_ne z hz)
  have hquot_eq : ∀ z ∈ sphere (0 : ℂ) r,
      deriv g z / (g z - w) = deriv H z / H z - (z - 0)⁻¹ := by
    intro z hz
    have hz_mem := hsphere_sub hz
    have hgzw := hgzw_ne z hz
    dsimp only [H, g]
    rw [winding_H_deriv hφ w z hz_mem, winding_H_eq φ w z hz_mem.2, sub_zero]
    have h1 : (((z⁻¹ + φ z - w) + z * deriv (fun u : ℂ => u⁻¹ + φ u) z) / (z * (z⁻¹ + φ z - w))) - z⁻¹ =
        deriv (fun u : ℂ => u⁻¹ + φ u) z / (z⁻¹ + φ z - w) := by
      have hz0 : z ≠ 0 := hz_mem.2
      have hgzw' : z⁻¹ + φ z - w ≠ 0 := hgzw
      calc ((z⁻¹ + φ z - w) + z * deriv (fun u : ℂ => u⁻¹ + φ u) z) / (z * (z⁻¹ + φ z - w)) - z⁻¹
          = (z⁻¹ + φ z - w) / (z * (z⁻¹ + φ z - w)) +
              (z * deriv (fun u : ℂ => u⁻¹ + φ u) z) / (z * (z⁻¹ + φ z - w)) - z⁻¹ := by rw [add_div]
        _ = (z⁻¹ + φ z - w) / ((z⁻¹ + φ z - w) * z) +
              (z * deriv (fun u : ℂ => u⁻¹ + φ u) z) / (z * (z⁻¹ + φ z - w)) - z⁻¹ := by
            rw [mul_comm z (z⁻¹ + φ z - w)]
        _ = z⁻¹ + deriv (fun u : ℂ => u⁻¹ + φ u) z / (z⁻¹ + φ z - w) - z⁻¹ := by
            rw [div_mul_cancel_left₀ hgzw', mul_div_mul_left _ _ hz0]
        _ = deriv (fun u : ℂ => u⁻¹ + φ u) z / (z⁻¹ + φ z - w) := by ring
    exact h1.symm
  have hci1 : CircleIntegrable (fun z => deriv H z / H z) 0 r := by
    have hHd_cont : ContinuousOn (deriv H) (sphere (0 : ℂ) r) :=
      hH_an.deriv.continuousOn.mono fun z hz => (hsphere_sub hz).1
    have hH_cont : ContinuousOn H (sphere (0 : ℂ) r) :=
      hH_an.continuousOn.mono fun z hz => (hsphere_sub hz).1
    exact (hHd_cont.div hH_cont hH_sphere_ne).circleIntegrable hr0.le
  have hci2 : CircleIntegrable (fun z : ℂ => (z - 0)⁻¹) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    intro z hz
    simpa [sub_zero] using (hsphere_sub hz).2
  rw [circleIntegral.integral_congr hr0.le hquot_eq,
    circleIntegral.integral_sub hci1 hci2,
    circleIntegral.integral_sub_center_inv 0 hr0.ne']

lemma winding_bound_out {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw_sphere : w ∉ (fun z : ℂ => z⁻¹ + φ z) '' sphere (0 : ℂ) r)
    (hw_out : w ∉ (fun z : ℂ => z⁻¹ + φ z) '' (ball (0 : ℂ) r \ {0})) :
    let g : ℂ → ℂ := fun z => z⁻¹ + φ z
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv g z / (g z - w)) = -1 := by
  intro g
  let H : ℂ → ℂ := fun z => 1 + z * (φ z - w)
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) := fun z hz =>
    analyticAt_const.add (analyticAt_id.mul ((hφ z hz).sub analyticAt_const))
  have hH_cb_ne : ∀ z ∈ closedBall (0 : ℂ) r, H z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; dsimp [H]; simp
    · have hz_norm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
      dsimp only [H]
      rw [winding_H_eq φ w z hz0]
      refine mul_ne_zero hz0 ?_
      intro h0
      have hgw : g z = w := sub_eq_zero.mp h0
      rcases eq_or_lt_of_le hz_norm with hzr | hzr
      · exact hw_sphere ⟨z, mem_sphere_zero_iff_norm.mpr hzr, hgw⟩
      · exact hw_out ⟨z, ⟨mem_ball_zero_iff.mpr hzr, hz0⟩, hgw⟩
  have hH_zero : (∮ z in C(0, r), deriv H z / H z) = 0 := by
    have hHd_cont : ContinuousOn (deriv H) (closedBall (0 : ℂ) r) :=
      hH_an.deriv.continuousOn.mono (closedBall_subset_ball hr1)
    have hH_cont : ContinuousOn H (closedBall (0 : ℂ) r) :=
      hH_an.continuousOn.mono (closedBall_subset_ball hr1)
    have hHd_diff : DifferentiableOn ℂ (deriv H) (ball (0 : ℂ) 1) := hH_an.deriv.differentiableOn
    have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := hH_an.differentiableOn
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
      (hHd_cont.div hH_cont hH_cb_ne) ?_
    intro z hz
    have hz_cb : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz.1
    have hz_b1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz_cb
    exact (hHd_diff.differentiableAt (isOpen_ball.mem_nhds hz_b1)).div
      (hH_diff.differentiableAt (isOpen_ball.mem_nhds hz_b1)) (hH_cb_ne z hz_cb)
  have hsub := winding_log_deriv_sub hφ hr0 hr1 hw_sphere
  change (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv g z / (g z - w)) = -1
  rw [hsub]
  change (2 * Real.pi * Complex.I)⁻¹ * ((∮ z in C(0, r), deriv H z / H z) - 2 * Real.pi * Complex.I) = -1
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [hH_zero, zero_sub, mul_neg, inv_mul_cancel₀ h2piI_ne]

lemma winding_bound_in {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1))
    (hg_inj : Set.InjOn (fun z : ℂ => z⁻¹ + φ z) (ball (0 : ℂ) 1 \ {0}))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw_sphere : w ∉ (fun z : ℂ => z⁻¹ + φ z) '' sphere (0 : ℂ) r)
    (hw_in : w ∈ (fun z : ℂ => z⁻¹ + φ z) '' (ball (0 : ℂ) r \ {0})) :
    let g : ℂ → ℂ := fun z => z⁻¹ + φ z
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv g z / (g z - w)) = 0 := by
  intro g
  let H : ℂ → ℂ := fun z => 1 + z * (φ z - w)
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) := fun z hz =>
    analyticAt_const.add (analyticAt_id.mul ((hφ z hz).sub analyticAt_const))
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1 \ {0}) := fun u hu =>
    (analyticAt_id.inv hu.2).add (hφ u hu.1)
  obtain ⟨z₀, hz₀, hgz₀⟩ := hw_in
  have hgz₀' : z₀⁻¹ + φ z₀ = w := hgz₀
  have hz₀_0 : z₀ ≠ 0 := hz₀.2
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) r := hz₀.1
  have hHz₀ : H z₀ = 0 := by
    dsimp only [H]
    rw [winding_H_eq φ w z₀ hz₀_0, hgz₀', sub_self, mul_zero]
  let K : ℂ → ℂ := dslope H z₀
  have hK_an : AnalyticOnNhd ℂ K (ball (0 : ℂ) 1) := hH_an.dslope z₀
  have hHK_eq : ∀ z : ℂ, H z = (z - z₀) * K z := by
    intro z
    have hs := sub_smul_dslope H z₀ z
    rw [hHz₀, sub_zero, smul_eq_mul] at hs
    exact hs.symm
  have hKz₀_ne : K z₀ ≠ 0 := by
    have hK_val : K z₀ = deriv H z₀ := dslope_same H z₀
    have hdg_ne : deriv g z₀ ≠ 0 :=
      deriv_ne_zero_of_injOn (isOpen_ball.sdiff isClosed_singleton) hg_an hg_inj
        ⟨ball_subset_ball hr1.le hz₀_ball, hz₀_0⟩
    dsimp only [H] at hK_val
    rw [hK_val, winding_H_deriv hφ w z₀ ⟨ball_subset_ball hr1.le hz₀_ball, hz₀_0⟩,
      hgz₀', sub_self, zero_add]
    exact mul_ne_zero hz₀_0 hdg_ne
  have hK_cb_ne : ∀ z ∈ closedBall (0 : ℂ) r, K z ≠ 0 := by
    intro z hz
    by_cases hzz₀ : z = z₀
    · subst hzz₀; exact hKz₀_ne
    · have hz_ball1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz
      intro hKz0
      have hHz0 : H z = 0 := by rw [hHK_eq z, hKz0, mul_zero]
      by_cases hz0 : z = 0
      · subst hz0
        dsimp [H] at hHz0
        rw [zero_mul, add_zero] at hHz0
        exact one_ne_zero hHz0
      · have hne_g : g z ≠ g z₀ :=
          hg_inj.ne ⟨hz_ball1, hz0⟩ ⟨ball_subset_ball hr1.le hz₀_ball, hz₀_0⟩ hzz₀
        dsimp only [H] at hHz0
        rw [winding_H_eq φ w z hz0] at hHz0
        rcases mul_eq_zero.mp hHz0 with rfl | hgzw
        · exact hz0 rfl
        · dsimp only [g] at hne_g
          exact hne_g (by rw [hgz₀']; exact sub_eq_zero.mp hgzw)
  have hH_deriv_K : ∀ z ∈ sphere (0 : ℂ) r,
      deriv H z / H z = (z - z₀)⁻¹ + deriv K z / K z := by
    intro z hz
    have hcb := sphere_subset_closedBall hz
    have hz_ball1 := closedBall_subset_ball hr1 hcb
    have hzz₀ : z - z₀ ≠ 0 := by
      intro h0
      have heq : z = z₀ := sub_eq_zero.mp h0
      rw [heq] at hz
      exact (mem_ball_zero_iff.mp hz₀_ball).ne (mem_sphere_zero_iff_norm.mp hz)
    have hdK : HasDerivAt (fun u : ℂ => (u - z₀) * K u)
        ((1 : ℂ) * K z + (z - z₀) * deriv K z) z :=
      ((hasDerivAt_id z).sub_const z₀).mul (hK_an z hz_ball1).differentiableAt.hasDerivAt
    have hderiv_eq : deriv H z = K z + (z - z₀) * deriv K z := by
      have heq_fun : H = fun u : ℂ => (u - z₀) * K u := funext hHK_eq
      rw [heq_fun, hdK.deriv, one_mul]
    rw [hHK_eq z, hderiv_eq]
    have hKz := hK_cb_ne z hcb
    have hmul_ne : (z - z₀) * K z ≠ 0 := mul_ne_zero hzz₀ hKz
    field_simp [hzz₀, hKz, hmul_ne]
  have hciK1 : CircleIntegrable (fun z : ℂ => (z - z₀)⁻¹) 0 r := by
    refine ContinuousOn.circleIntegrable hr0.le ?_
    refine (continuousOn_id.sub continuousOn_const).inv₀ ?_
    intro z hz h0
    have heq : z = z₀ := sub_eq_zero.mp h0
    rw [heq] at hz
    exact (mem_ball_zero_iff.mp hz₀_ball).ne (mem_sphere_zero_iff_norm.mp hz)
  have hciK2 : CircleIntegrable (fun z : ℂ => deriv K z / K z) 0 r := by
    have hKd_cont : ContinuousOn (deriv K) (sphere (0 : ℂ) r) :=
      hK_an.deriv.continuousOn.mono fun z hz => closedBall_subset_ball hr1 (sphere_subset_closedBall hz)
    have hK_cont : ContinuousOn K (sphere (0 : ℂ) r) :=
      hK_an.continuousOn.mono fun z hz => closedBall_subset_ball hr1 (sphere_subset_closedBall hz)
    exact (hKd_cont.div hK_cont fun z hz => hK_cb_ne z (sphere_subset_closedBall hz)).circleIntegrable hr0.le
  have hK_zero : (∮ z in C(0, r), deriv K z / K z) = 0 := by
    have hKd_cont : ContinuousOn (deriv K) (closedBall (0 : ℂ) r) :=
      hK_an.deriv.continuousOn.mono (closedBall_subset_ball hr1)
    have hK_cont : ContinuousOn K (closedBall (0 : ℂ) r) :=
      hK_an.continuousOn.mono (closedBall_subset_ball hr1)
    have hKd_diff : DifferentiableOn ℂ (deriv K) (ball (0 : ℂ) 1) := hK_an.deriv.differentiableOn
    have hK_diff : DifferentiableOn ℂ K (ball (0 : ℂ) 1) := hK_an.differentiableOn
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
      (hKd_cont.div hK_cont hK_cb_ne) ?_
    intro z hz
    have hz_cb : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz.1
    have hz_b1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz_cb
    exact (hKd_diff.differentiableAt (isOpen_ball.mem_nhds hz_b1)).div
      (hK_diff.differentiableAt (isOpen_ball.mem_nhds hz_b1)) (hK_cb_ne z hz_cb)
  have hci_H : (∮ z in C(0, r), deriv H z / H z) = 2 * Real.pi * Complex.I := by
    rw [circleIntegral.integral_congr hr0.le hH_deriv_K,
      circleIntegral.integral_add hciK1 hciK2,
      circleIntegral.integral_sub_inv_of_mem_ball hz₀_ball, hK_zero, add_zero]
  have hsub := winding_log_deriv_sub hφ hr0 hr1 hw_sphere
  change (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv g z / (g z - w)) = 0
  rw [hsub]
  change (2 * Real.pi * Complex.I)⁻¹ * ((∮ z in C(0, r), deriv H z / H z) - 2 * Real.pi * Complex.I) = 0
  rw [hci_H, sub_self, mul_zero]

lemma fubini_kernel_integrable {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v)
    {D M : ℝ} (_hD : 0 ≤ D) (hM : 0 < M)
    (hu_bd : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖u θ‖ ≤ D)
    (hv_bd : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖v θ‖ < M) :
    Integrable (Function.uncurry fun θ w => u θ * (v θ - w)⁻¹)
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (volume.restrict (ball (0 : ℂ) M))) := by
  let F : ℝ → ℂ → ℂ := fun θ w => u θ * (v θ - w)⁻¹
  let μ : Measure ℝ := volume.restrict (Set.uIoc 0 (2 * Real.pi))
  let ν : Measure ℂ := volume.restrict (ball (0 : ℂ) M)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable (fun p : ℝ × ℂ => u p.1) := (hu.comp continuous_fst).measurable
    have hm2 : Measurable (fun p : ℝ × ℂ => (v p.1 - p.2)⁻¹) :=
      (((hv.comp continuous_fst).sub continuous_snd).measurable).inv
    exact hm1.mul hm2
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hF_meas.eNorm.aemeasurable]
  have hlin_bd : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      (∫⁻ w, ‖F θ w‖ₑ ∂ν) ≤ ENNReal.ofReal D * (ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * Real.pi)) := by
    intro θ hθ
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    have hθ_icc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hθ
    have hF_le : ∀ w : ℂ, ‖F θ w‖ₑ ≤ ENNReal.ofReal D * ‖(v θ - w)⁻¹‖ₑ := by
      intro w
      dsimp [F]
      rw [eNorm_mul]
      gcongr
      rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hu_bd θ hθ_icc)
    calc (∫⁻ w, ‖F θ w‖ₑ ∂ν)
        ≤ ∫⁻ w, ENNReal.ofReal D * ‖(v θ - w)⁻¹‖ₑ ∂ν := lintegral_mono hF_le
      _ = ENNReal.ofReal D * ∫⁻ w in ball (0 : ℂ) M, ‖(v θ - w)⁻¹‖ₑ :=
          lintegral_const_mul _ (measurable_const.sub measurable_id).inv.eNorm
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (max (‖v θ‖ + M) (2 * M)) * ENNReal.ofReal (2 * Real.pi)) := by
          gcongr
          exact lintegral_inv_sub_ball_le (v θ) hM
      _ = ENNReal.ofReal D * (ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * Real.pi)) := by
          have hmax : max (‖v θ‖ + M) (2 * M) = 2 * M :=
            max_eq_right (by linarith [hv_bd θ hθ_icc])
          rw [hmax]
  have hle_const : (∫⁻ θ, ∫⁻ w, ‖F θ w‖ₑ ∂ν ∂μ) ≤
      ∫⁻ _θ, ENNReal.ofReal D * (ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * Real.pi)) ∂μ := by
    refine lintegral_mono_ae ?_
    exact (ae_restrict_mem measurableSet_uIoc).mono hlin_bd
  refine hle_const.trans_lt ?_
  rw [lintegral_const]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) ?_
  simp [μ, Set.uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
  exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

lemma fubini_area_le_zero_aux {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1))
    (hg_inj : Set.InjOn (fun z : ℂ => z⁻¹ + φ z) (ball (0 : ℂ) 1 \ {0}))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let g : ℂ → ℂ := fun z => z⁻¹ + φ z
    let I : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          deriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    I.re ≤ 0 := by
  intro g I
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1 \ {0}) := fun z hz =>
    (analyticAt_id.inv hz.2).add (hφ z hz.1)
  let zθ : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hzθ_cont : Continuous zθ := by dsimp [zθ]; fun_prop
  have hzθ_norm : ∀ θ : ℝ, ‖zθ θ‖ = r := by
    intro θ
    simp [zθ, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I]
  have hzθ_mem : ∀ θ : ℝ, zθ θ ∈ ball (0 : ℂ) 1 \ {0} := by
    intro θ
    refine ⟨mem_ball_zero_iff.mpr (by rw [hzθ_norm]; exact hr1), ?_⟩
    intro h0
    have hnz := hzθ_norm θ
    rw [Set.mem_singleton_iff.mp h0, norm_zero] at hnz
    linarith
  have hg_comp_cont : Continuous (fun θ : ℝ => g (zθ θ)) :=
    hg_an.continuousOn.comp_continuous hzθ_cont hzθ_mem
  have hdg_comp_cont : Continuous (fun θ : ℝ => deriv g (zθ θ)) :=
    hg_an.deriv.continuousOn.comp_continuous hzθ_cont hzθ_mem
  have hdzθ : ∀ θ : ℝ, HasDerivAt zθ (zθ θ * Complex.I) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I
    convert h1.cexp.const_mul (r : ℂ) using 1
    dsimp [zθ]; ring
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (zθ t)) (deriv g (zθ θ) * (zθ θ * Complex.I)) θ := by
    intro θ
    have hdg : HasDerivAt g (deriv g (zθ θ)) (zθ θ) := (hg_an (zθ θ) (hzθ_mem θ)).differentiableAt.hasDerivAt
    have h1 := HasDerivAt.scomp θ hdg (hdzθ θ)
    rw [smul_eq_mul, mul_comm] at h1
    exact h1
  have hγ_diff : ∀ θ : ℝ, DifferentiableAt ℝ (fun t : ℝ => g (zθ t)) θ :=
    fun θ => (hγ_deriv θ).differentiableAt
  have hγ_deriv_cont : ContinuousOn (fun θ : ℝ => deriv (fun t : ℝ => g (zθ t)) θ) (Icc (-Real.pi) Real.pi) := by
    have hfun : (fun θ : ℝ => deriv (fun t : ℝ => g (zθ t)) θ) = fun θ => deriv g (zθ θ) * (zθ θ * Complex.I) :=
      funext fun θ => (hγ_deriv θ).deriv
    rw [hfun]
    exact (hdg_comp_cont.mul (hzθ_cont.mul continuous_const)).continuousOn
  have hvol_zero : volume (g '' sphere (0 : ℂ) r) = 0 :=
    volume_image_circle_eq_zero hγ_deriv_cont hγ_diff
  have hbdd_g : BddAbove ((fun θ : ℝ => ‖g (zθ θ)‖) '' Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.bddAbove_image hg_comp_cont.norm.continuousOn
  let B : ℝ := sSup ((fun θ : ℝ => ‖g (zθ θ)‖) '' Icc 0 (2 * Real.pi))
  let M : ℝ := max B 0 + 1
  have hM0 : 0 < M := by positivity
  have hg_lt_M : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖g (zθ θ)‖ < M := by
    intro θ hθ
    have hleB : ‖g (zθ θ)‖ ≤ B := le_csSup hbdd_g ⟨θ, hθ, rfl⟩
    dsimp [M]; linarith [le_max_left B 0]
  have hbdd_D : BddAbove ((fun θ : ℝ => ‖zθ θ * deriv g (zθ θ)‖) '' Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.bddAbove_image (hzθ_cont.mul hdg_comp_cont).norm.continuousOn
  let D : ℝ := max (sSup ((fun θ : ℝ => ‖zθ θ * deriv g (zθ θ)‖) '' Icc 0 (2 * Real.pi))) 0
  have hD0 : 0 ≤ D := le_max_right _ _
  have hD_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖zθ θ * deriv g (zθ θ)‖ ≤ D := by
    intro θ hθ
    exact (le_csSup hbdd_D ⟨θ, hθ, rfl⟩).trans (le_max_left _ _)
  let u : ℝ → ℂ := fun θ => zθ θ * deriv g (zθ θ)
  let v : ℝ → ℂ := fun θ => g (zθ θ)
  let F : ℝ → ℂ → ℂ := fun θ w => u θ * (v θ - w)⁻¹
  have hF_int := fubini_kernel_integrable (hzθ_cont.mul hdg_comp_cont) hg_comp_cont hD0 hM0 hD_le hg_lt_M
  let ν : Measure ℂ := volume.restrict (ball (0 : ℂ) M)
  have hI_eq : I = (Real.pi : ℂ)⁻¹ *
      ∫ w, ((2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ w)) ∂ν := by
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (g (zθ θ)) * (zθ θ * deriv g (zθ θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Real.pi : ℂ)⁻¹ * ∫ w, F θ w ∂ν := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ
      have hpol := polar_cauchy_kernel (v θ) (hg_lt_M θ hθ)
      have hstar : star (v θ) = (Real.pi : ℂ)⁻¹ * ∫ w, (v θ - w)⁻¹ ∂ν := by
        rw [hpol, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
      change star (v θ) * u θ = (Real.pi : ℂ)⁻¹ * ∫ w, F θ w ∂ν
      rw [hstar]
      calc ((Real.pi : ℂ)⁻¹ * ∫ w, (v θ - w)⁻¹ ∂ν) * u θ
          = (Real.pi : ℂ)⁻¹ * (u θ * ∫ w, (v θ - w)⁻¹ ∂ν) := by ring
        _ = (Real.pi : ℂ)⁻¹ * ∫ w, F θ w ∂ν := by
            rw [← integral_const_mul]
    have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ w, F θ w ∂ν =
        ∫ w, (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ w) ∂ν :=
      MeasureTheory.intervalIntegral_integral_swap hF_int
    dsimp [I]
    change (1 / (2 * Real.pi : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (g (zθ θ)) * (zθ θ * deriv g (zθ θ))) = _
    rw [hcongr, intervalIntegral.integral_const_mul, hswap]
    have hpi_comm : (1 / (2 * Real.pi : ℂ)) * ((Real.pi : ℂ)⁻¹ *
        ∫ w, (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ w) ∂ν) =
        (Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℂ)⁻¹ *
          ∫ w, (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ w) ∂ν) := by
      ring
    rw [hpi_comm, ← integral_const_mul]
  let W : ℂ → ℂ := fun w => (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ w
  have hW_int : Integrable W ν := by
    have hinner_int : Integrable (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ w) ν := by
      have hp := hF_int.integral_prod_right
      refine hp.congr (Eventually.of_forall fun w => ?_)
      simp only [Function.uncurry, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        Set.uIoc_of_le Real.two_pi_pos.le]
      rfl
    exact hinner_int.const_mul (2 * Real.pi : ℂ)⁻¹
  have hW_ae : ∀ᵐ w ∂ν, (W w).re ≤ 0 := by
    have hns : ∀ᵐ w ∂ν, w ∉ g '' sphere (0 : ℂ) r := by
      rw [ae_iff]
      have hsub_null : {w : ℂ | ¬ w ∉ g '' sphere (0 : ℂ) r} = g '' sphere (0 : ℂ) r := by
        ext w; simp
      rw [hsub_null]
      exact le_antisymm ((Measure.restrict_le_self _).trans hvol_zero.le) bot_le
    refine hns.mono fun w hw_sphere => ?_
    have hci : W w = (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv g z / (g z - w)) := by
      dsimp [W, circleIntegral]
      have hfun_eq : (fun θ : ℝ => F θ w) = fun θ : ℝ =>
          (Complex.I)⁻¹ * (deriv (circleMap 0 r) θ • (deriv g (circleMap 0 r θ) / (g (circleMap 0 r θ) - w))) := by
        ext θ
        rw [deriv_circleMap, smul_eq_mul]
        have hcm : circleMap 0 r θ = zθ θ := by simp [circleMap, zθ]
        rw [hcm]
        dsimp [F, u, v]
        rw [div_eq_mul_inv]
        have hI : (Complex.I)⁻¹ * (zθ θ * Complex.I) = zθ θ := by
          rw [mul_comm (zθ θ) Complex.I, ← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
        calc zθ θ * deriv g (zθ θ) * (g (zθ θ) - w)⁻¹
            = ((Complex.I)⁻¹ * (zθ θ * Complex.I)) * (deriv g (zθ θ) * (g (zθ θ) - w)⁻¹) := by
              rw [hI, mul_assoc]
          _ = (Complex.I)⁻¹ * (zθ θ * Complex.I * (deriv g (zθ θ) * (g (zθ θ) - w)⁻¹)) := by ring
      rw [hfun_eq, intervalIntegral.integral_const_mul, ← mul_assoc,
        (show (2 * Real.pi : ℂ)⁻¹ * Complex.I⁻¹ = (2 * Real.pi * Complex.I)⁻¹ by
          rw [mul_inv]; ring)]
      simp_rw [smul_eq_mul]
    rw [hci]
    by_cases hw_in : w ∈ g '' (ball (0 : ℂ) r \ {0})
    · rw [winding_bound_in hφ hg_inj hr0 hr1 hw_sphere hw_in]; simp
    · rw [winding_bound_out hφ hr0 hr1 hw_sphere hw_in]; simp
  have hre : I.re = Real.pi⁻¹ * ∫ w, (W w).re ∂ν := by
    rw [hI_eq]
    have hpi_re : ((Real.pi : ℂ)⁻¹ * ∫ w, W w ∂ν).re = Real.pi⁻¹ * (∫ w, W w ∂ν).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hcomp : (∫ w, W w ∂ν).re = ∫ w, (W w).re ∂ν :=
      (Complex.reCLM.integral_comp_comm hW_int).symm
    rw [hpi_re, hcomp]
  rw [hre]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr Real.pi_pos.le) (integral_nonpos_of_ae hW_ae)

lemma fubini_area_le_zero {b : ℕ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k))
    (hg_inj : Set.InjOn (fun z : ℂ => z⁻¹ + ∑' k : ℕ, b k * z ^ k) (ball (0 : ℂ) 1 \ {0}))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let g : ℂ → ℂ := fun z => z⁻¹ + ∑' k : ℕ, b k * z ^ k
    let I : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      star (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
          deriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    I.re ≤ 0 :=
  fubini_area_le_zero_aux (pow_series_analyticOnNhd hb) hg_inj hr0 hr1

lemma gronwall_area_theorem (b : ℕ → ℂ)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k))
    (hg_inj : Set.InjOn (fun z : ℂ => z⁻¹ + ∑' k : ℕ, b k * z ^ k) (ball (0 : ℂ) 1 \ {0})) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2) ∧
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2) ≤ 1 := by
  have hpart_le : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2) ≤ 1 := by
    intro N
    let f : ℝ → ℝ := fun r =>
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))
    let rseq : ℕ → ℝ := fun m => 1 - 1 / ((m + 2 : ℕ) : ℝ)
    have hr_pos : ∀ m : ℕ, 0 < rseq m := by
      intro m
      dsimp [rseq]
      have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have hdiv : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) h2
      linarith
    have hr_lt : ∀ m : ℕ, rseq m < 1 := by
      intro m
      dsimp [rseq]
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      linarith [one_div_pos.mpr hpos]
    have hle_m : ∀ m : ℕ, f (rseq m) ≤ ((rseq m) ^ 2)⁻¹ := by
      intro m
      obtain ⟨hsum, hI⟩ := parseval_area_integral hb (hr_pos m) (hr_lt m)
      have hre_le := fubini_area_le_zero hb hg_inj (hr_pos m) (hr_lt m)
      have htsum_le : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 * (rseq m) ^ (2 * (k + 1))) ≤
          ((rseq m) ^ 2)⁻¹ := by
        linarith
      exact (hsum.sum_le_tsum (Finset.range N) (fun k _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (hr_pos m).le _))).trans htsum_le
    have hr_lim : Tendsto rseq atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2))
      simpa [rseq, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hf_cont : Continuous f := by dsimp [f]; fun_prop
    have hf_lim : Tendsto (fun m : ℕ => f (rseq m)) atTop (𝓝 (f 1)) :=
      (hf_cont.continuousAt.tendsto).comp hr_lim
    have hinv_lim : Tendsto (fun m : ℕ => ((rseq m) ^ 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have hsq : Tendsto (fun m : ℕ => (rseq m) ^ 2) atTop (𝓝 ((1 : ℝ) ^ 2)) := hr_lim.pow 2
      simpa using hsq.inv₀ (by norm_num)
    have hf1_le : f 1 ≤ 1 := le_of_tendsto_of_tendsto' hf_lim hinv_lim hle_m
    simpa [f] using hf1_le
  have hsum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun k => by positivity) hpart_le
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun k => by positivity) hpart_le⟩


end DUKSB

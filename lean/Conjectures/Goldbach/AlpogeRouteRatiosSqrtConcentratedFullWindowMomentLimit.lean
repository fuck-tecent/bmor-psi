import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow

/-!
# Full-window limit of the concentrated anchored spectral moment

Passes the finite-window concentrated anchored spectral moment `J` to the full zero
window as `R -> top`, establishing both integrability of `actual * K` and convergence
of `J q N χ j R η θ` to `(∫ y, actual q χ η y * K N j η θ y) / (2 * π)`.

Reuses:
- `AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion` for weighted `L1`
  integrability of `(1 + |y|) * ‖K N j η θ y‖` and the finite-window contour identity
  expressing `J` as `(∫ y, T q χ R η y * K N j η θ y) / (2 * π)` (which builds on
  `AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity` and Levent Alpoge and Claude's public
  Dirichlet GRH formalization `grh-lean`, commit `e8e5b889`,
  `DirichletCountIdentity.mem_dirZeros_iff` and `GammaSolution.digamma_eq_gaussSum`).
- `AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity` for the exact anchored Hadamard
  identity, absolute summability of the anchored zero series, and the Poisson sum identity.
- `AlpogeRouteRatiosSqrtAnchoredZeroWindow` (`WindowEuler.re_le`,
  `AnchoredWindowGamma.gamma_bound`) and `ZetaZeroCountExplicit`
  (`BacklundGammaPhase.norm_digamma_sub_le_of_re_ge`) for the uniform linear envelope in `R`.
-/

namespace ConcFullWinLimit

open Complex Real Set Filter MeasureTheory
open scoped Topology Classical

noncomputable section

private abbrev GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2

private def point (u y : ℝ) : ℂ := ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I

private def G (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

private def P (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1

private def M (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) : ℕ :=
  (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat

private def D (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  deriv χ.LFunction z / χ.LFunction z

private def Kzero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) : ℂ :=
  (M q χ γ : ℂ) * ((point u y - point 0 γ)⁻¹ - (point (5 / 2) y - point 0 γ)⁻¹)

private def Tfun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) : ℂ :=
  let a := P q χ
  let s := point η y
  let S := point (5 / 2) y
  (G ((S + a) / 2) - G ((s + a) / 2)) / 2 +
    ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
      then Kzero q χ η y γ else 0

private def actualFun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ :=
  D q χ (point η y) - D q χ (point (5 / 2) y)

private def rate (θ : ℝ) : ℂ :=
  (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I

private def X (n u : ℝ) : ℝ := Real.exp u / n

private def profile (n p θ u : ℝ) : ℂ :=
  let x := X n u
  ((x ^ p : ℝ) : ℂ) * Complex.exp (-rate θ * (x : ℂ))

private def kern (n p θ y : ℝ) : ℂ :=
  ∫ u : ℝ, profile n p θ u * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I)

private lemma point_re (u y : ℝ) : (point u y).re = 1 / 2 + u := by simp [point]

private lemma point_im (u y : ℝ) : (point u y).im = y := by simp [point]

private lemma continuous_osc_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ)
    (c : ℝ) :
    Continuous (fun y : ℝ => ∫ u : ℝ, f u * Complex.exp (((c * y * u : ℝ) : ℂ) * Complex.I) ∂μ) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun u => ‖f u‖) ?_ ?_ hf.norm ?_
  · intro y
    exact hf.aestronglyMeasurable.mul
      (by fun_prop : Continuous (fun u : ℝ =>
        Complex.exp (((c * y * u : ℝ) : ℂ) * Complex.I))).aestronglyMeasurable
  · intro y
    filter_upwards with u
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · filter_upwards with u
    exact continuous_const.mul (by fun_prop)

private lemma profile_integrable {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (θ : ℝ) :
    Integrable (profile n p θ) := by
  have hrate : 0 < (rate θ).re := by simp [rate, Complex.mul_re]
  have hk : IntegrableOn (ConcentratedKernel84.kernel (p : ℂ) (rate θ)) (Set.Ioi (0 : ℝ)) :=
    ConcentratedKernel84.kernel_integrable (by simpa using hp) hrate
  have hX_im : X n '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩
      exact div_pos (Real.exp_pos u) hn
    · intro hy
      refine ⟨Real.log (n * y), trivial, ?_⟩
      dsimp only [X]
      rw [Real.exp_log (mul_pos hn hy)]
      field_simp
  have hX_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt (X n) (X n u) Set.univ u :=
    fun u _ => ((Real.hasDerivAt_exp u).div_const n).hasDerivWithinAt
  have hX_inj : Set.univ.InjOn (X n) :=
    fun _ _ _ _ he => Real.exp_injective ((div_left_inj₀ hn.ne').mp he)
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ hX_deriv hX_inj (ConcentratedKernel84.kernel (p : ℂ) (rate θ))
  rw [hX_im, integrableOn_univ] at hiff
  have heq : (fun u : ℝ => |X n u| • ConcentratedKernel84.kernel (p : ℂ) (rate θ) (X n u)) =
      profile n p θ := by
    funext u
    set x := X n u
    have hx : 0 < x := div_pos (Real.exp_pos u) hn
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [abs_of_pos hx, Complex.real_smul]
    dsimp only [ConcentratedKernel84.kernel, profile]
    rw [Complex.cpow_sub _ _ hxC, Complex.cpow_one, Complex.ofReal_cpow hx.le]
    field_simp [hxC]
    rw [mul_comm (x : ℂ) (rate θ)]
  rw [heq] at hiff
  exact hiff.mp hk

private lemma kern_continuous {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (θ : ℝ) :
    Continuous (kern n p θ) := by
  have hc := continuous_osc_integral (profile_integrable hn hp θ) 1
  convert hc using 1
  funext y
  unfold kern
  congr 1
  funext u
  simp [one_mul]

private lemma Tfun_continuous (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hη' : η ≤ 1 / 16) :
    Continuous (Tfun q χ R η) := by
  obtain ⟨hB_int, _, hT_eq⟩ :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity
      hGRH q hq χ hχ R η hR hη hη'
  have hc := continuous_osc_integral hB_int (-1)
  refine hc.congr fun y => ?_
  symm
  refine (show Tfun q χ R η y = _ from hT_eq y).trans ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma term_bound {η y γ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (m : ℕ) :
    ‖(m : ℂ) * ((point η y - point 0 γ)⁻¹ - (point (5 / 2) y - point 0 γ)⁻¹)‖ ≤
      ((5 / 2 : ℝ) / η) * ((m : ℝ) * (5 / 2) / ((5 / 2) ^ 2 + (y - γ) ^ 2)) := by
  let a := point η y - point 0 γ
  let b := point (5 / 2) y - point 0 γ
  have hsq (v : ℝ) : ‖point v y - point 0 γ‖ ^ 2 = v ^ 2 + (y - γ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, point_re, point_im, add_zero]
    ring
  have ha : ‖a‖ ^ 2 = η ^ 2 + (y - γ) ^ 2 := hsq η
  have hb : ‖b‖ ^ 2 = (5 / 2) ^ 2 + (y - γ) ^ 2 := hsq (5 / 2)
  have hposA : 0 < ‖a‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg a)
    rw [hz] at ha
    nlinarith only [ha, sq_pos_of_pos hη, sq_nonneg (y - γ)]
  have hposB : 0 < ‖b‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg b)
    rw [hz] at hb
    nlinarith only [hb, sq_nonneg (y - γ)]
  have hcmp : η * ‖b‖ ≤ (5 / 2) * ‖a‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, ha, hb]
    have hηsq : η ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hη.le (by linarith) 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hηsq) (sq_nonneg (y - γ))]
  have hden : (η / (5 / 2)) * ((5 / 2) ^ 2 + (y - γ) ^ 2) ≤ ‖a‖ * ‖b‖ := by
    have hs : (η / (5 / 2)) * ‖b‖ ≤ ‖a‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 2)]
      simpa only [mul_comm] using hcmp
    rw [← hb]
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hs (norm_nonneg b)
  have hab : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [norm_pos_iff.mp hposA, norm_pos_iff.mp hposB]
  have hba : b - a = ((5 / 2 - η : ℝ) : ℂ) := by
    dsimp [a, b, point]
    push_cast
    ring
  change ‖(m : ℂ) * (a⁻¹ - b⁻¹)‖ ≤ _
  rw [norm_mul, Complex.norm_natCast, hab, norm_div, hba, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 5 / 2 - η), norm_mul]
  calc
    _ ≤ (m : ℝ) * ((5 / 2) / (‖a‖ * ‖b‖)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * ((5 / 2) / ((η / (5 / 2)) * ((5 / 2) ^ 2 + (y - γ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (Nat.cast_nonneg m)
    _ = _ := by
      have hR : 0 < (5 / 2 : ℝ) ^ 2 + (y - γ) ^ 2 := by positivity
      field_simp [hη.ne', hR.ne']

private lemma gamma_correction (η y : ℝ) (a : ℂ) (ha : a = 0 ∨ a = 1)
    (hη : 0 < η) (hη' : η ≤ 1 / 16) :
    ‖(G ((point (5 / 2) y + a) / 2) - G ((point η y + a) / 2)) / 2‖ ≤ 5 := by
  let zA := (point (5 / 2) y + a) / 2
  let zB := (point η y + a) / 2
  have haR : 0 ≤ a.re := by rcases ha with h | h <;> simp [h]
  have hA : 1 ≤ zA.re := by
    simp only [zA, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hB : 1 / 4 ≤ zB.re := by
    simp only [zB, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hsA : 1 ≤ (zA + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hsB : 1 ≤ (zB + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz : zA + 1 - (zB + 1) = (((5 / 2 - η) / 2 : ℝ) : ℂ) := by
    dsimp only [zA, zB, point]
    push_cast
    ring
  have hnorm : ‖zA + 1 - (zB + 1)‖ ≤ 5 / 4 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hs := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
    (N := 1) le_rfl hsA hsB
  have hshift : ‖Complex.digamma (zA + 1) - Complex.digamma (zB + 1)‖ ≤ 5 / 2 := by
    linarith only [hs, hnorm]
  have hne (z : ℂ) (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
    intro he
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv (z : ℂ) {b : ℝ} (hb : 0 < b) (hz : b ≤ z.re) : ‖z⁻¹‖ ≤ b⁻¹ := by
    have hn := hz.trans (Complex.re_le_norm z)
    rw [norm_inv]
    exact (inv_le_inv₀ (hb.trans_le hn) hb).2 hn
  have hiA : ‖zA⁻¹‖ ≤ 1 := by
    simpa only [inv_one] using hinv zA zero_lt_one hA
  have hiB : ‖zB⁻¹‖ ≤ 4 := by
    simpa only [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] using
      hinv zB (by norm_num : 0 < (1 / 4 : ℝ)) hB
  have he : Complex.digamma zA - Complex.digamma zB =
      (Complex.digamma (zA + 1) - Complex.digamma (zB + 1)) + zB⁻¹ - zA⁻¹ := by
    rw [Complex.digamma_apply_add_one _ (hne zA (by linarith)),
      Complex.digamma_apply_add_one _ (hne zB (by linarith))]
    ring
  change ‖(Complex.digamma zA - Complex.digamma zB) / 2‖ ≤ _
  rw [he, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hshift, hiA, hiB]

private lemma trunc_envelope (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R y : ℝ), ‖Tfun q χ R η y‖ ≤ C * (1 + |y|) := by
  let A : ℝ := 21 / 4 + |Real.log ((q : ℝ) / Real.pi)| / 2
  let C : ℝ := 5 + ((5 / 2 : ℝ) / η) * A
  have hA_ge : 21 / 4 ≤ A := by
    dsimp only [A]
    linarith [abs_nonneg (Real.log ((q : ℝ) / Real.pi))]
  have hC0 : 0 ≤ C := by dsimp only [C, A]; positivity
  refine ⟨C, hC0, fun R y => ?_⟩
  let a := P q χ
  let k := Kzero q χ η y
  let k' (γ : ℝ) := if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then k γ else 0
  let z (γ : ℝ) := (M q χ γ : ℝ) * (5 / 2) / ((5 / 2) ^ 2 + (y - γ) ^ 2)
  have ha : a = 0 ∨ a = 1 := by dsimp [a, P]; split <;> simp
  have hh := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ η y hη
  have hA := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ (5 / 2) y (by norm_num)
  have hk : Summable (fun γ => ‖k γ‖) := hh.1
  have hk' : Summable (fun γ => ‖k' γ‖) :=
    hk.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => by dsimp only [k']; split_ifs <;> simp)
  have hz : Summable z := hA.2.2.1
  have he :
      (∑' γ, z γ) = (D q χ (point (5 / 2) y)).re + Real.log ((q : ℝ) / Real.pi) / 2 +
        (G ((point (5 / 2) y + a) / 2)).re / 2 := hA.2.2.2
  have heuler : (D q χ (point (5 / 2) y)).re ≤ 2 :=
    WindowEuler.re_le χ _ (by rw [point_re]; norm_num)
  have hgam : (G ((point (5 / 2) y + a) / 2)).re ≤ Real.log (2 + 5 / 2 + |y|) + 3 :=
    AnchoredWindowGamma.gamma_bound (5 / 2) y a (by norm_num) ha
  have hlogy : Real.log (2 + 5 / 2 + |y|) ≤ 7 / 2 + |y| := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + 5 / 2 + |y|)
    linarith
  have hz_le : (∑' γ, z γ) ≤ A * (1 + |y|) := by
    have h1 : (∑' γ, z γ) ≤ A + |y| / 2 := by
      rw [he]
      have hlog_le : Real.log ((q : ℝ) / Real.pi) ≤ |Real.log ((q : ℝ) / Real.pi)| :=
        le_abs_self _
      dsimp only [A]
      linarith only [heuler, hgam, hlogy, hlog_le]
    nlinarith only [h1, hA_ge, abs_nonneg y]
  have hksum : ‖∑' γ, k' γ‖ ≤ ((5 / 2 : ℝ) / η) * (A * (1 + |y|)) := by
    calc
      ‖∑' γ, k' γ‖ ≤ ∑' γ, ‖k' γ‖ := norm_tsum_le_tsum_norm hk'
      _ ≤ ∑' γ, ((5 / 2 : ℝ) / η) * z γ :=
        hk'.tsum_le_tsum (fun γ => by
          dsimp only [k']
          split_ifs
          · exact term_bound hη hη' (M q χ γ)
          · rw [norm_zero]
            dsimp only [z]
            positivity) (hz.mul_left _)
      _ = ((5 / 2 : ℝ) / η) * (∑' γ, z γ) := tsum_mul_left
      _ ≤ ((5 / 2 : ℝ) / η) * (A * (1 + |y|)) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
  have hgamma := gamma_correction η y a ha hη hη'
  dsimp only [Tfun]
  refine (norm_add_le _ _).trans ((add_le_add hgamma hksum).trans ?_)
  dsimp only [C]
  nlinarith only [abs_nonneg y]

private lemma tendsto_tsum_abs_le {k : ℝ → ℂ} (hk : Summable (fun γ : ℝ => ‖k γ‖)) :
    Filter.Tendsto (fun R : ℝ => ∑' γ : ℝ, if |γ| ≤ R then k γ else 0)
      Filter.atTop (nhds (∑' γ : ℝ, k γ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas : Filter.Tendsto (fun s : Finset ℝ => ∑ γ ∈ s, ‖k γ‖)
      Filter.atTop (nhds (∑' γ : ℝ, ‖k γ‖)) := hk.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨s, hs⟩ := hhas ε hε
  refine ⟨∑ γ ∈ s, |γ|, fun R hR => ?_⟩
  rw [dist_eq_norm]
  have hpart : Summable (fun γ : ℝ => if |γ| ≤ R then k γ else 0) :=
    (hk.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => by split_ifs <;> simp)).of_norm
  have hdiff :
      (∑' γ : ℝ, if |γ| ≤ R then k γ else 0) - (∑' γ : ℝ, k γ) =
        ∑' γ : ℝ, if |γ| ≤ R then (0 : ℂ) else -k γ := by
    rw [← hpart.tsum_sub hk.of_norm]
    refine tsum_congr fun γ => ?_
    by_cases h : |γ| ≤ R <;> simp [h]
  rw [hdiff]
  have htail_norm : Summable (fun γ : ℝ => ‖if |γ| ≤ R then (0 : ℂ) else -k γ‖) :=
    hk.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => by split_ifs <;> simp)
  have hs_comp_norm : Summable (fun γ : ℝ => if γ ∈ s then (0 : ℝ) else ‖k γ‖) :=
    hk.of_nonneg_of_le (fun γ => by split_ifs <;> positivity) (fun γ => by split_ifs <;> simp)
  have hle1 : ‖∑' γ : ℝ, if |γ| ≤ R then (0 : ℂ) else -k γ‖ ≤
      ∑' γ : ℝ, if γ ∈ s then (0 : ℝ) else ‖k γ‖ := by
    refine (norm_tsum_le_tsum_norm htail_norm).trans
      (htail_norm.tsum_le_tsum (fun γ => ?_) hs_comp_norm)
    by_cases hγ : γ ∈ s
    · have hγR : |γ| ≤ R :=
        (Finset.single_le_sum (fun _ _ => abs_nonneg _) hγ).trans hR
      simp [hγ, hγR]
    · by_cases hγR : |γ| ≤ R
      · simp [hγ, hγR]
      · simp [hγ, hγR]
  have hsum_eq :
      (∑' γ : ℝ, if γ ∈ s then (0 : ℝ) else ‖k γ‖) =
        (∑' γ : ℝ, ‖k γ‖) - ∑ γ ∈ s, ‖k γ‖ := by
    have hs_ind : Summable (fun γ : ℝ => if γ ∈ s then ‖k γ‖ else (0 : ℝ)) :=
      hk.of_nonneg_of_le (fun γ => by split_ifs <;> positivity) (fun γ => by split_ifs <;> simp)
    have hsplit : (∑' γ : ℝ, ‖k γ‖) =
        (∑' γ : ℝ, if γ ∈ s then ‖k γ‖ else 0) + (∑' γ : ℝ, if γ ∈ s then 0 else ‖k γ‖) := by
      rw [← hs_ind.tsum_add hs_comp_norm]
      refine tsum_congr fun γ => ?_
      by_cases hγ : γ ∈ s <;> simp [hγ]
    have hfin : (∑' γ : ℝ, if γ ∈ s then ‖k γ‖ else 0) = ∑ γ ∈ s, ‖k γ‖ := by
      rw [tsum_eq_sum (s := s)]
      · refine Finset.sum_congr rfl fun γ hγ => by simp [hγ]
      · intro γ hγ; simp [hγ]
    linarith
  have hdist : dist (∑ γ ∈ s, ‖k γ‖) (∑' γ : ℝ, ‖k γ‖) < ε := hs s le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hdist
  linarith

private lemma tendsto_Tfun (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {η : ℝ} (hη : 0 < η) (y : ℝ) :
    Filter.Tendsto (fun R : ℝ => Tfun q χ R η y) Filter.atTop (nhds (actualFun q χ η y)) := by
  have hh := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hχ η y hη
  have hk_norm : Summable (fun γ : ℝ => ‖Kzero q χ η y γ‖) := hh.1
  have hact : actualFun q χ η y =
      (G ((point (5 / 2) y + P q χ) / 2) - G ((point η y + P q χ) / 2)) / 2 +
        ∑' γ : ℝ, Kzero q χ η y γ := by
    rw [add_comm]
    exact hh.2.1
  have hcongr : ∀ R : ℝ,
      (∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
        then Kzero q χ η y γ else 0) =
      ∑' γ : ℝ, if |γ| ≤ R then Kzero q χ η y γ else 0 := by
    intro R
    refine tsum_congr fun γ => ?_
    by_cases hz : χ.completedLFunction (point 0 γ) = 0
    · simp [hz]
    · have hM0 : M q χ γ = 0 := by
        dsimp only [M]
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hz)]
        rfl
      simp [hz, Kzero, hM0]
  rw [hact]
  have hT : (fun R : ℝ => Tfun q χ R η y) = fun R : ℝ =>
      (G ((point (5 / 2) y + P q χ) / 2) - G ((point η y + P q χ) / 2)) / 2 +
        ∑' γ : ℝ, if |γ| ≤ R then Kzero q χ η y γ else 0 := by
    funext R
    dsimp only [Tfun]
    rw [hcongr R]
  rw [hT]
  exact (tendsto_tsum_abs_le hk_norm).const_add _

end

end ConcFullWinLimit

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedFullWindowMomentLimit : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (η θ : ℝ), 0 < η → η ≤ 1/16 →
        MeasureTheory.Integrable (fun y : ℝ => actual q χ η y*K N j η θ y) ∧
        Filter.Tendsto (fun R : ℝ => J q N χ j R η θ) Filter.atTop
          (nhds ((∫ y : ℝ, actual q χ η y*K N j η θ y)/(2*(Real.pi : ℂ))))) := by
  classical
  intro GRH point G P M D K₁ m Z B T sinc w W J K₂ actual hGRH q N j _ hq hN χ hχ η θ hη hη'
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < 1 + η + (j : ℝ) := by positivity
  have hK_w : MeasureTheory.Integrable (fun y : ℝ => (1 + |y|) * ‖K₂ N j η θ y‖) :=
    (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion
      hGRH q N j hq hN χ hχ 0 η θ le_rfl hη hη').1
  have hJ_eq : ∀ R : ℝ, 0 ≤ R →
      J q N χ j R η θ = (∫ y : ℝ, T q χ R η y * K₂ N j η θ y) / (2 * (Real.pi : ℂ)) :=
    fun R hR =>
      (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion
        hGRH q N j hq hN χ hχ R η θ hR hη hη').2
  obtain ⟨C, hC0, hT_env⟩ := ConcFullWinLimit.trunc_envelope hGRH hq χ hχ hη hη'
  have hK_cont : Continuous (K₂ N j η θ) :=
    ConcFullWinLimit.kern_continuous hNR hp θ
  have hT_cont : ∀ R : ℝ, 0 ≤ R → Continuous (T q χ R η) := fun R hR =>
    ConcFullWinLimit.Tfun_continuous hGRH hq χ hχ hR hη hη'
  have hT_lim : ∀ y : ℝ,
      Filter.Tendsto (fun R : ℝ => T q χ R η y) Filter.atTop (nhds (actual q χ η y)) :=
    fun y => ConcFullWinLimit.tendsto_Tfun hGRH hq χ hχ hη y
  let bound : ℝ → ℝ := fun y => C * ((1 + |y|) * ‖K₂ N j η θ y‖)
  have hbound_int : MeasureTheory.Integrable bound := hK_w.const_mul C
  have hF_meas : ∀ᶠ R : ℝ in Filter.atTop,
      MeasureTheory.AEStronglyMeasurable (fun y : ℝ => T q χ R η y * K₂ N j η θ y)
        MeasureTheory.volume := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact ((hT_cont R hR).mul hK_cont).aestronglyMeasurable
  have hF_bound : ∀ᶠ R : ℝ in Filter.atTop,
      ∀ᵐ y : ℝ ∂MeasureTheory.volume, ‖T q χ R η y * K₂ N j η θ y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul]
    calc
      ‖T q χ R η y‖ * ‖K₂ N j η θ y‖
          ≤ (C * (1 + |y|)) * ‖K₂ N j η θ y‖ :=
        mul_le_mul_of_nonneg_right (hT_env R y) (norm_nonneg _)
      _ = bound y := by dsimp only [bound]; ring
  have hF_lim : ∀ᵐ y : ℝ ∂MeasureTheory.volume,
      Filter.Tendsto (fun R : ℝ => T q χ R η y * K₂ N j η θ y)
        Filter.atTop (nhds (actual q χ η y * K₂ N j η θ y)) :=
    Filter.Eventually.of_forall fun y => (hT_lim y).mul_const (K₂ N j η θ y)
  have hact_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : ℝ => actual q χ η y * K₂ N j η θ y) MeasureTheory.volume := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun (n : ℕ) (y : ℝ) => T q χ (n : ℝ) η y * K₂ N j η θ y)
      (fun n => ((hT_cont (n : ℝ) (Nat.cast_nonneg n)).mul hK_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y =>
        ((hT_lim y).mul_const (K₂ N j η θ y)).comp tendsto_natCast_atTop_atTop)
  have hact_int : MeasureTheory.Integrable (fun y : ℝ => actual q χ η y * K₂ N j η θ y) := by
    refine hbound_int.mono' hact_meas (Filter.Eventually.of_forall fun y => ?_)
    have hnorm_lim :
        Filter.Tendsto (fun R : ℝ => ‖T q χ R η y * K₂ N j η θ y‖)
          Filter.atTop (nhds ‖actual q χ η y * K₂ N j η θ y‖) :=
      ((hT_lim y).mul_const (K₂ N j η θ y)).norm
    exact le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun R => by
      rw [norm_mul]
      calc
        ‖T q χ R η y‖ * ‖K₂ N j η θ y‖
            ≤ (C * (1 + |y|)) * ‖K₂ N j η θ y‖ :=
          mul_le_mul_of_nonneg_right (hT_env R y) (norm_nonneg _)
        _ = bound y := by dsimp only [bound]; ring)
  have hint_lim :
      Filter.Tendsto (fun R : ℝ => ∫ y : ℝ, T q χ R η y * K₂ N j η θ y)
        Filter.atTop (nhds (∫ y : ℝ, actual q χ η y * K₂ N j η θ y)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hF_meas hF_bound hbound_int hF_lim
  refine ⟨hact_int, ?_⟩
  refine (hint_lim.div_const (2 * (Real.pi : ℂ))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  exact (hJ_eq R hR).symm

import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloProduct
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.IdealConvolution

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloZeta (Apache-2.0). -/

/- The final real interval estimate is adapted from zc635, QGold5HeckeL1 (Apache-2.0). -/

/-! Factorization of the Dedekind zeta function by logarithmic derivatives.
Both sides tend to one at positive infinity. The class number formula
identifies the value of the entire factor at one. -/

open NumberField Finset Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

section
variable (K : Type) [Field K] [NumberField K]

private lemma qRepCount_abscissa {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (fun n => (qRepCount K n : ℂ)) < (s.re : EReal) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := fun n => (qRepCount K n : ℂ)) (x := 1) fun _ hx => LSeriesSummable_qRepCount K hx
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

lemma cycloVmCoeff_conv_qRepCount :
    LSeries.convolution (cycloVmCoeff K) (fun n => (qRepCount K n : ℂ)) =
      LSeries.logMul (fun n => (qRepCount K n : ℂ)) := by
  funext n
  have h := idealLayer_conv (fun D : Ideal (𝓞 K) => (vm D : ℂ)) (fun _ => 1) n
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold cycloVmCoeff qRepCount LSeries.logMul
  rw [h]
  have he : ∀ I ∈ idealLayer K n,
      (∑ D ∈ idealDivisors I, (vm D : ℂ)) = Complex.log (n : ℂ) := by
    intro I hI
    obtain ⟨hne, hn⟩ := mem_idealLayer.mp hI
    rw [← Complex.ofReal_sum, sum_idealDivisors_vm hne, hn,
      Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma LSeries_qRepCount_atTop :
    Tendsto (fun x : ℝ => LSeries (fun n => (qRepCount K n : ℂ)) x) atTop (𝓝 1) := by
  have h := LSeries.tendsto_atTop ((qRepCount_abscissa K
    (s := 2) (by norm_num)).trans (EReal.coe_lt_top _))
  rwa [qRepCount_one, Nat.cast_one] at h

private lemma LSeries_qRepCount_im {x : ℝ} (hx : 1 < x) :
    (LSeries (fun n => (qRepCount K n : ℂ)) (x : ℂ)).im = 0 := by
  rw [LSeries, Complex.im_tsum (LSeriesSummable_qRepCount K (s := x) hx)]
  refine (tsum_congr (g := fun _ : ℕ => (0 : ℝ)) (fun n => ?_)).trans (by simp)
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_im]

variable (p : ℕ) [hp : Fact (p = 8)] [NeZero p] [hK : IsCyclotomicExtension {p} ℚ K]

private lemma LSeries_qRepCount_deriv {s : ℂ} (hs : 1 < s.re) :
    deriv (LSeries (fun n => (qRepCount K n : ℂ))) s =
      logDeriv (qZeta p) s * LSeries (fun n => (qRepCount K n : ℂ)) s := by
  rw [LSeries_deriv (qRepCount_abscissa K hs), ← cycloVmCoeff_conv_qRepCount,
    LSeries_convolution' (LSeriesSummable_cycloVmCoeff K p hs) (LSeriesSummable_qRepCount K hs),
    LSeries_cycloVmCoeff_eq_neg_logDeriv K p hs, neg_mul, neg_neg]

/-- The ratio of the ideal series and the character product is constant
on the half-plane of absolute convergence. Its limit at infinity is one. -/
theorem LSeries_qRepCount_eq_qZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (qRepCount K n : ℂ)) s = qZeta p s := by
  let G := LSeries (fun n => (qRepCount K n : ℂ))
  let U := {z : ℂ | 1 < z.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear 1).isPreconnected
  have hG : ∀ z ∈ U, DifferentiableAt ℂ G z :=
    fun _ hz => (LSeries_hasDerivAt (qRepCount_abscissa K hz)).differentiableAt
  have hF : ∀ z ∈ U, DifferentiableAt ℂ (qZeta p) z := by
    intro z hz
    apply qZeta_differentiableAt
    intro he
    exact (show (1 : ℝ) < (1 : ℂ).re from he ▸ hz).false
  have hne : ∀ z ∈ U, qZeta p z ≠ 0 := fun _ hz => qZeta_ne_zero_of_one_lt_re p hz
  have hD : DifferentiableOn ℂ (G / qZeta p) U :=
    fun z hz => ((hG z hz).div (hF z hz) (hne z hz)).differentiableWithinAt
  have hzero : Set.EqOn (deriv (G / qZeta p)) 0 U := by
    intro z hz
    rw [deriv_div (hG z hz) (hF z hz) (hne z hz), Pi.zero_apply]
    unfold G
    rw [LSeries_qRepCount_deriv K p hz, logDeriv_apply, mul_right_comm,
      div_mul_cancel₀ _ (hne z hz), mul_comm, sub_self, zero_div]
  obtain ⟨c, hc⟩ := hopen.exists_is_const_of_deriv_eq_zero hconn hD hzero
  have hlim : Tendsto (fun x : ℝ => (G / qZeta p) x) atTop (𝓝 1) := by
    have ht := (LSeries_qRepCount_atTop K).div (qZeta_tendsto_atTop p) one_ne_zero
    rw [div_one] at ht
    exact ht
  have hc1 : c = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (hc x hx).symm
  exact (div_eq_one_iff_eq (hne s hs)).mp ((hc s hs).trans hc1)

theorem dedekindZeta_eq_qZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = qZeta p s := by
  rw [← LSeries_qRepCount_eq_dedekindZeta, LSeries_qRepCount_eq_qZeta K p hs]

include hp hK in
theorem LSeries_cycloVmCoeff_eq_neg_logDeriv_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (cycloVmCoeff K) s = -logDeriv (dedekindZeta K) s := by
  have he : dedekindZeta K =ᶠ[𝓝 s] qZeta p := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hs] with z hz
    exact dedekindZeta_eq_qZeta K p hz
  rw [(logDeriv_congr_nhds he).eq_of_nhds, LSeries_cycloVmCoeff_eq_neg_logDeriv K p hs]

theorem cycloFactor_one_eq_residue :
    cycloFactor p 1 = (dedekindZeta_residue K : ℂ) := by
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x := (1 : ℝ)) (s := Set.Ioi 1)).tendsto
  have hlim' : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => (show 1 < x from hx).ne' (by exact_mod_cast (show (x : ℂ) = 1 from he))
  have h := (riemannZeta_residue_one.comp hlim').mul
    ((cycloFactor_differentiable p 1).continuousAt.tendsto.comp hlim)
  rw [one_mul] at h
  refine tendsto_nhds_unique_of_eventuallyEq h (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change ((x : ℂ) - 1) * riemannZeta x * cycloFactor p x = ((x : ℂ) - 1) * dedekindZeta K x
  rw [dedekindZeta_eq_qZeta K p (s := x) hx, qZeta, mul_assoc]

end

private lemma entire_real_of_real_right {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hr : ∀ x : ℝ, 1 < x → (f x).im = 0) (x : ℝ) : (f x).im = 0 := by
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => (f t).im) Set.univ := by
    intro t _
    have h : AnalyticAt ℝ f (Complex.ofRealCLM t) :=
      (hf.analyticAt _).restrictScalars
    exact (Complex.imCLM.analyticAt _).fun_comp (h.fun_comp (Complex.ofRealCLM.analyticAt t))
  have he : (fun t : ℝ => (f t).im) =ᶠ[𝓝 (2 : ℝ)] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
    exact hr t ht
  exact congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) x

private lemma riemannZeta_im_real {x : ℝ} (hx : x ≠ 1) : (riemannZeta (x : ℂ)).im = 0 := by
  have he : ∀ t : ℝ, t ≠ 1 →
      (DirichletCharacter.LFunctionTrivChar₁ 1 (t : ℂ)).im =
        (t - 1) * (riemannZeta (t : ℂ)).im := by
    intro t ht
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne (by exact_mod_cast ht),
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    simp [Complex.mul_im]
  have hr : ∀ t : ℝ, 1 < t → (DirichletCharacter.LFunctionTrivChar₁ 1 (t : ℂ)).im = 0 := by
    intro t ht
    rw [he t ht.ne', riemannZeta_im_eq_zero_of_one_lt ht, mul_zero]
  have h := entire_real_of_real_right (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1) hr x
  rw [he x hx] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hx)

variable (p : ℕ) [hp : Fact (p = 8)] [NeZero p]

lemma cycloFactor_one_pos : 0 < (cycloFactor p 1).re ∧ (cycloFactor p 1).im = 0 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  rw [cycloFactor_one_eq_residue (CyclotomicField p ℚ) p]
  exact ⟨dedekindZeta_residue_pos _, Complex.ofReal_im _⟩

lemma cycloFactor_im (x : ℝ) : (cycloFactor p x).im = 0 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  refine entire_real_of_real_right (cycloFactor_differentiable p) ?_ x
  intro t ht
  have h : (qZeta p t).im = 0 := by
    rw [← LSeries_qRepCount_eq_qZeta (CyclotomicField p ℚ) p (s := t) ht]
    exact LSeries_qRepCount_im _ ht
  have hn : riemannZeta (t : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (s := t) ht
  have he : cycloFactor p t = qZeta p t / riemannZeta t :=
    (eq_div_iff hn).mpr (mul_comm _ _)
  rw [he, Complex.div_im, h, riemannZeta_im_eq_zero_of_one_lt ht, zero_mul, mul_zero,
    zero_div, sub_zero]

theorem qZeta_residue_one :
    Tendsto (fun s => (s - 1) * qZeta p s) (𝓝[≠] 1) (𝓝 (cycloFactor p 1)) := by
  have h := riemannZeta_residue_one.mul
    ((cycloFactor_differentiable p 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ)))
  simpa only [qZeta, mul_assoc, one_mul] using h

/-- Real negativity just to the left of the simple pole. -/
theorem qZeta_re_neg_near_one :
    ∃ β₀ : ℝ, 99 / 100 ≤ β₀ ∧ β₀ < 1 ∧
      ∀ β : ℝ, β₀ ≤ β → β < 1 → (qZeta p (β : ℂ)).im = 0 ∧ (qZeta p (β : ℂ)).re < 0 := by
  have hc : Continuous (fun x : ℝ => (cycloFactor p (x : ℂ)).re) :=
    Complex.continuous_re.comp ((cycloFactor_differentiable p).continuous.comp Complex.continuous_ofReal)
  have hev : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < (cycloFactor p (x : ℂ)).re :=
    hc.continuousAt.tendsto.eventually (lt_mem_nhds (by simpa using (cycloFactor_one_pos p).1))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let β₀ := max (99 / 100 : ℝ) (1 - δ / 2)
  refine ⟨β₀, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ]), fun β hβ0 hβ1 => ?_⟩
  have hβ99 : 99 / 100 ≤ β := le_trans (le_max_left _ _) hβ0
  have hdist : dist β 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hβ1])]
    linarith only [le_trans (le_max_right _ _) hβ0, hδ]
  rw [qZeta, Complex.mul_im, Complex.mul_re, riemannZeta_im_real hβ1.ne, cycloFactor_im p β,
    mul_zero, zero_mul, zero_mul, zero_add, sub_zero]
  exact ⟨rfl, mul_neg_of_neg_of_pos (OAI.LargePrimeGaps.zeta_re_neg_near_one hβ99 hβ1)
    (hball hdist)⟩

end CMGold
end

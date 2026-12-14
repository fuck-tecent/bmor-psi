import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.QuarticHecke
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloProduct
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloZeta
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Siegel2
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWLine

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  CycloProduct (sha256 3ed7682cb3d6f500)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Finset Filter Topology
open scoped Classical
noncomputable section
namespace CMGold.Quartic

section
variable (p : ℕ) [hp : Four p]

def cycloFactor (s : ℂ) : ℂ :=
  ∏ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ.LFunction s

def qZeta (s : ℂ) : ℂ := riemannZeta s * cycloFactor p s

lemma cycloFactor_differentiable : Differentiable ℂ (cycloFactor p) :=
  Differentiable.fun_finsetProd fun _ hχ =>
    DirichletCharacter.differentiable_LFunction (Finset.mem_erase.mp hχ).1

lemma cycloFactor_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : cycloFactor p s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun χ hχ =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl (Finset.mem_erase.mp hχ).1) hs

lemma qZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : qZeta p s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs) (cycloFactor_ne_zero_of_one_le_re p hs.le)

lemma qZeta_differentiableAt {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ (qZeta p) s :=
  (differentiableAt_riemannZeta hs).mul (cycloFactor_differentiable p s)

lemma qZeta_meromorphic : Meromorphic (qZeta p) := by
  intro s
  by_cases hs : s = 1
  · subst s
    refine MeromorphicAt.fun_mul ?_ ((cycloFactor_differentiable p).analyticAt 1).meromorphicAt
    refine ⟨2, ?_⟩
    have he : (fun z : ℂ => (z - 1) ^ 2 • riemannZeta z) =
        fun z => (z - 1) * DirichletCharacter.LFunctionTrivChar₁ 1 z := by
      funext z
      by_cases hz : z = 1
      · simp [hz]
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
        smul_eq_mul, sq, mul_assoc]
    rw [he]
    exact ((differentiable_id.sub (differentiable_const (1 : ℂ))).mul
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)).analyticAt 1
  · have hd : DifferentiableOn ℂ (qZeta p) {z | z ≠ 1} :=
      fun _ hz => (qZeta_differentiableAt p hz).differentiableWithinAt
    exact (hd.analyticAt (isOpen_ne.mem_nhds hs)).meromorphicAt

private lemma one_factor_bound (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖χ.LFunction s‖ ≤ C * (‖s‖ + 2) ^ ε := by
  obtain ⟨C, hC, hc⟩ := OAI.LargePrimeGaps.character_line_bounds
    (by positivity : 0 < ε / 2) (by linarith only [hε1])
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C * ((p : ℝ) + 2) ^ ε, by positivity, fun s hs => ?_⟩
  have h := (hc p χ ‖s‖).1 s hs (by rw [abs_norm]; linarith [norm_nonneg s])
  rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal hχ (zero_lt_one.trans_le hs),
    abs_norm, mul_div_cancel₀ ε (by norm_num : (2 : ℝ) ≠ 0), Real.mul_rpow (by positivity)
    (by positivity), ← mul_assoc] at h
  exact h

private lemma prod_factor_bound (T : Finset (DirichletCharacter ℂ p)) (hT : 1 ∉ T)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re →
      ‖∏ χ ∈ T, χ.LFunction s‖ ≤ C * (‖s‖ + 2) ^ ε := by
  induction T using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨1, zero_lt_one, fun s _ => ?_⟩
    rw [prod_empty, norm_one, one_mul]
    exact Real.one_le_rpow (by linarith [norm_nonneg s]) hε.le
  | @insert χ T hmem ih =>
    have hn : χ ≠ 1 := fun h => hT (h ▸ mem_insert_self χ T)
    have ht : 1 ∉ T := fun h => hT (mem_insert_of_mem h)
    have he : 0 < ε / 2 := by positivity
    have he' : ε / 2 ≤ 1 := by linarith only [hε1]
    obtain ⟨C, hC, hc⟩ := one_factor_bound p χ hn he he'
    obtain ⟨D, hD, hd⟩ := ih ht he he'
    refine ⟨C * D, mul_pos hC hD, fun s hs => ?_⟩
    rw [prod_insert hmem, norm_mul]
    refine (mul_le_mul (hc s hs) (hd s hs) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), add_halves]

lemma cycloFactor_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 ≤ s.re → ‖cycloFactor p s‖ ≤ C * (‖s‖ + 2) ^ ε :=
  prod_factor_bound p _ (Finset.notMem_erase _ _) hε hε1

private lemma LFunction_atTop (χ : DirichletCharacter ℂ p) :
    Tendsto (fun x : ℝ => χ.LFunction x) atTop (𝓝 1) := by
  have h := LSeries.tendsto_atTop ((χ.LSeriesSummable_of_one_lt_re
    (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  rw [Nat.cast_one, map_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (DirichletCharacter.LFunction_eq_LSeries χ (s := x) hx).symm

lemma qZeta_tendsto_atTop :
    Tendsto (fun x : ℝ => qZeta p x) atTop (𝓝 1) := by
  have hζ : Tendsto (fun x : ℝ => riemannZeta x) atTop (𝓝 1) := by
    have h := LSeries.tendsto_atTop ((LSeriesSummable_one_iff.mpr
      (by norm_num : 1 < (2 : ℂ).re)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact LSeries_one_eq_riemannZeta (s := x) hx
  have hc : Tendsto (fun x : ℝ => cycloFactor p x) atTop (𝓝 1) := by
    simpa only [cycloFactor, Finset.prod_const_one] using tendsto_finsetProd
      (f := fun χ : DirichletCharacter ℂ p => fun x : ℝ => χ.LFunction x)
      (a := fun _ => 1) (univ.erase 1) (fun χ _ => LFunction_atTop p χ)
  simpa only [qZeta, one_mul] using hζ.mul hc

private lemma logDeriv_cycloFactor {s : ℂ} (hs : 1 < s.re) :
    logDeriv (cycloFactor p) s =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, logDeriv χ.LFunction s := by
  refine logDeriv_fun_prod ?_ ?_
  · exact fun χ hχ => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (.inl (Finset.mem_erase.mp hχ).1) hs.le
  · exact fun _ hχ => DirichletCharacter.differentiable_LFunction (Finset.mem_erase.mp hχ).1 s

private lemma LSeries_twisted_vm (χ : DirichletCharacter ℂ p) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ (n : ZMod p) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -logDeriv χ.LFunction s := by
  rw [logDeriv_apply, ← neg_div, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

end

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Four p]
  [hK : IsCyclotomicExtension {p} ℚ K]

private lemma cycloVmCoeff_eq :
    cycloVmCoeff K = (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) +
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
        fun n : ℕ => χ (n : ZMod p) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
  funext n
  rw [cycloVmCoeff, sum_idealLayer_vm_eq K p n, Pi.add_apply, Finset.sum_apply, add_mul,
    one_mul, Finset.sum_mul]

include hp hK in
lemma LSeriesSummable_cycloVmCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (cycloVmCoeff K) s := by
  rw [cycloVmCoeff_eq K p]
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).add
    (LSeriesSummable.sum fun χ _ => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)

lemma LSeries_cycloVmCoeff_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (cycloVmCoeff K) s = -logDeriv (qZeta p) s := by
  have hs' : s ≠ 1 := by intro h; simp [h] at hs
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hχ : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
      LSeriesSummable (fun n : ℕ => χ (n : ZMod p) * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    fun χ _ => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  unfold qZeta
  rw [cycloVmCoeff_eq K p, LSeries_add hΛ (LSeriesSummable.sum hχ), LSeries_sum hχ,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_fun_mul s (riemannZeta_ne_zero_of_one_lt_re hs)
      (cycloFactor_ne_zero_of_one_le_re p hs.le) (differentiableAt_riemannZeta hs')
      (cycloFactor_differentiable p s),
    logDeriv_cycloFactor p hs, neg_add, logDeriv_apply, neg_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun χ _ => LSeries_twisted_vm p χ hs

end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  CycloZeta (sha256 eab0a214b063f346)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

/- The final real interval estimate is adapted from zc635, QGold5HeckeL1 (Apache-2.0). -/

/-! Factorization of the Dedekind zeta function by logarithmic derivatives.
Both sides tend to one at positive infinity. The class number formula
identifies the value of the entire factor at one. -/

open NumberField Finset Filter Topology
open scoped Classical
noncomputable section
namespace CMGold.Quartic

section
variable (K : Type) [Field K] [NumberField K]

private lemma qRepCount_abscissa {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv (fun n => (qRepCount K n : ℂ)) < (s.re : EReal) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := fun n => (qRepCount K n : ℂ)) (x := 1) fun _ hx => LSeriesSummable_qRepCount K hx
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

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

variable (p : ℕ) [hp : Four p] [hK : IsCyclotomicExtension {p} ℚ K]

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

variable (p : ℕ) [hp : Four p]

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

end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  Siegel1 (sha256 4d09df4103a01cc0)
  Siegel2 (sha256 618991385e277b1c)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CMGold.Quartic
/-- A nonprincipal quadratic character descending to ideals gives a
nonvanishing Hecke function at one. -/
theorem qLFunction_ne_zero_at_one_of_quadratic
    (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]
    (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    (hF1 : ContinuousAt (qLFunction ξ) 1) : qLFunction ξ 1 ≠ 0 := by
  refine ideal_LSeries_ne_zero_of_quadratic hd hχ hχ2 hξ hχξ hF1
    (fun _ hs => qLFunction_eq_LSeries hξ hs) (cycloFactor_differentiable p)
    (cycloFactor_ne_zero_of_one_le_re p (by norm_num)) ?_
  intro s hs
  rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_qZeta K p hs]
  rfl
open CMGold.RealRay
variable {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
private lemma logs_absc {b : ℕ → ℂ} (hb : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) :
    LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
  have h := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) (f := b) fun _ h => hb _ h
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

private lemma exp_single (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    (r : RealRay K) (s : ℂ) (hs : 1 < s.re) :
    qZeta p s * qLFunction r.ξ s =
      Complex.exp (LSeries (qLogCoeff (idealOne K) + qLogCoeff r.ξ) s) := by
  have hξ₀ := norm_idealOne_le_one (K := K)
  rw [← LSeries_qRepCount_eq_qZeta K p hs, ← qDirCoeff_idealOne K,
    qLFunction_eq_LSeries r.norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₀ hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff r.norm_le_one hs,
    ← Complex.exp_add,
    LSeries_add (LSeriesSummable_qLogCoeff hξ₀ hs) (LSeriesSummable_qLogCoeff r.norm_le_one hs)]

private lemma exp_prod (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {r t : RealRay K} (hr : r.Primitive) (ht : t.Primitive) (h : r.size < t.size)
    (s : ℂ) (hs : 1 < s.re) :
    qZeta p s * (qLFunction r.ξ s * qLFunction t.ξ s * qLFunction (prod hr ht h).ξ s) =
      Complex.exp (LSeries (qLogCoeff (idealOne K) + qLogCoeff r.ξ + qLogCoeff t.ξ +
        qLogCoeff (prod hr ht h).ξ) s) := by
  have h₀ := LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hs
  have h₁ := LSeriesSummable_qLogCoeff r.norm_le_one hs
  have h₂ := LSeriesSummable_qLogCoeff t.norm_le_one hs
  have h₃ := LSeriesSummable_qLogCoeff (prod hr ht h).norm_le_one hs
  rw [← mul_assoc, ← mul_assoc, exp_single p r s hs,
    qLFunction_eq_LSeries t.norm_le_one hs, qLFunction_eq_LSeries (prod hr ht h).norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff t.norm_le_one hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff (prod hr ht h).norm_le_one hs,
    ← Complex.exp_add, ← Complex.exp_add,
    LSeries_add ((h₀.add h₁).add h₂) h₃, LSeries_add (h₀.add h₁) h₂]

private lemma nonneg_of_no_zero {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 1 ≤ C) (hray : RayBound K δ C M) (r : RealRay K) {β : ℝ}
    (hβ : 1 - δ < β) (hβ' : β < 1) (hnz : qLFunction r.ξ 1 ≠ 0)
    (hno : ∀ x : ℝ, β ≤ x → x < 1 → qLFunction r.ξ (x : ℂ) ≠ 0) :
    0 ≤ (qLFunction r.ξ (β : ℂ)).re := by
  by_contra! hneg
  have hcont : ContinuousOn (fun x : ℝ => (qLFunction r.ξ (x : ℂ)).re) (Set.Icc β 2) := by
    intro x hx
    have hd := qLFunction_differentiableAt hδ hδ' (r.size_pow hC) (r.dirBound hray)
      (s := (x : ℂ)) (by simpa using hβ.trans_le hx.1)
    exact (Complex.continuous_re.continuousAt.comp
      (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (qLFunction r.ξ (β : ℂ)).re
      (qLFunction r.ξ ((2 : ℝ) : ℂ)).re := ⟨hneg.le, (r.re_pos (by norm_num)).le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by linarith only [hβ']) hcont hmem
  have hx0' : qLFunction r.ξ (x : ℂ) = 0 :=
    Complex.ext (by simpa using hx0)
      (by simpa using im_zero_L hδ hδ' hC hray r (hβ.trans_le hx.1))
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · exact hno x hx.1 hlt hx0'
  · exact hnz (by simpa using hx0')
  · exact (r.re_pos hgt).ne hx0.symm

private def Comparison (p : ℕ) [Four p] (r : RealRay K) (β τ η A W : ℝ) : Prop :=
  ∃ (P : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re} ∧
    (∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * r.size ^ 2) ∧
    (∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0) ∧
    (∀ s : ℂ, 1 < s.re → qZeta p s * P s = Complex.exp (LSeries b s)) ∧
    (∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0) ∧
    LSeries.abscissaOfAbsConv b < (2 : ℝ) ∧ 0 ≤ (P (β : ℂ)).re ∧
    (P 1).re ≤ W * r.size ^ η * ‖qLFunction r.ξ 1‖

set_option maxHeartbeats 600000 in
private lemma comparison_family (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C β₀ η T τ : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hη : 0 < η) (hη' : η ≤ 1) (hT : 0 < T)
    (hτ : 0 < τ) (hτδ : 8 * τ ≤ δ) (hβ₀ : 1 - δ < β₀) (hβ₀' : β₀ < 1)
    (hbound : ∀ r : RealRay K, ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size ^ η) :
    ∃ β A W Q₀ : ℝ, β₀ ≤ β ∧ β < 1 ∧ 0 ≤ A ∧ 0 < W ∧
      ∀ r : RealRay K, r.Primitive → Q₀ ≤ r.size → Comparison p r β τ η A W := by
  have hdiff : ∀ (r : RealRay K), DifferentiableOn ℂ (qLFunction r.ξ)
      {s : ℂ | 1 - 8 * τ < s.re} := by
    intro r s hs
    exact (qLFunction_differentiableAt hδ hδ' (r.size_pow hC) (r.dirBound hray)
      ((sub_le_sub_left hτδ 1).trans_lt hs)).differentiableWithinAt
  have him : ∀ (r : RealRay K), ∀ x : ℝ, 1 - 8 * τ < x →
      (qLFunction r.ξ (x : ℂ)).im = 0 :=
    fun r _ hx => im_zero_L hδ hδ' hC hray r ((sub_le_sub_left hτδ 1).trans_lt hx)
  have hlin : ∀ (r : RealRay K), ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ),
      ‖qLFunction r.ξ s‖ ≤ T * r.size := by
    intro r s hs
    refine (hbound r s hs).trans (mul_le_mul_of_nonneg_left ?_ hT.le)
    simpa using Real.rpow_le_rpow_of_exponent_le r.one_le_size hη'
  by_cases hex : ∃ r₀ : RealRay K, r₀.Primitive ∧
      ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧ qLFunction r₀.ξ (β : ℂ) = 0
  · obtain ⟨r₀, hr₀, β, hβ, hβ', hzero⟩ := hex
    have hr₀pos := r₀.size_pos
    refine ⟨β, T ^ 3 * r₀.size ^ 2, (‖qLFunction r₀.ξ 1‖ + 1) * (T * r₀.size ^ η),
      r₀.size + 1, hβ, hβ', by positivity, by positivity, ?_⟩
    intro r hr hsize
    have h : r₀.size < r.size := by linarith only [hsize]
    let t := prod hr₀ hr h
    have hts : t.size = r₀.size * r.size := size_prod hr₀ hr h
    have hrpos := r.size_pos
    refine ⟨fun s => qLFunction r₀.ξ s * qLFunction r.ξ s * qLFunction t.ξ s,
      qLogCoeff (idealOne K) + qLogCoeff r₀.ξ + qLogCoeff r.ξ + qLogCoeff t.ξ,
      ((hdiff r₀).mul (hdiff r)).mul (hdiff t), ?_, ?_, exp_prod p hr₀ hr h,
      logs_nonneg_prod hr₀ hr h, logs_absc ?_, ?_, ?_⟩
    · intro s hs
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul (hlin r₀ s hs) (hlin r s hs)
        (norm_nonneg _) (by positivity)) (hlin t s hs) (norm_nonneg _) (by positivity)).trans ?_
      rw [hts]
      exact le_of_eq (by ring)
    · intro x hx
      simp [Complex.mul_im, him r₀ x hx, him r x hx, him t x hx]
    · intro s hs
      exact (((LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff r₀.norm_le_one hs)).add
        (LSeriesSummable_qLogCoeff r.norm_le_one hs)).add
        (LSeriesSummable_qLogCoeff t.norm_le_one hs)
    · simp [hzero]
    · have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
        rw [Metric.mem_closedBall, dist_eq_norm, show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]
        linarith only [hτ]
      have ht := hbound t 1 h1
      rw [hts, Real.mul_rpow hr₀pos.le hrpos.le] at ht
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)) ht (norm_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
  · refine ⟨β₀, T, 1, 1, le_rfl, hβ₀', hT.le, zero_lt_one, ?_⟩
    intro r hr _
    have hnz := qLFunction_ne_zero_at_one_of_quadratic K p r.hd r.nonprincipal r.quadratic
      r.norm_le_one r.eval (qLFunction_differentiableAt hδ hδ' (r.size_pow hC)
        (r.dirBound hray) (by simp; linarith only [hδ])).continuousAt
    refine ⟨qLFunction r.ξ, qLogCoeff (idealOne K) + qLogCoeff r.ξ,
      hdiff r, ?_, him r, exp_single p r, r.logs_nonneg_single, logs_absc ?_,
      nonneg_of_no_zero hδ hδ' hC hray r hβ₀ hβ₀' hnz
        (fun x hx hx' hx0 => hex ⟨r, hr, x, hx, hx', hx0⟩), ?_⟩
    · intro s hs
      exact (hlin r s hs).trans (mul_le_mul_of_nonneg_left
        (by nlinarith only [r.one_le_size]) hT.le)
    · intro s hs
      exact (LSeriesSummable_qLogCoeff norm_idealOne_le_one hs).add
        (LSeriesSummable_qLogCoeff r.norm_le_one hs)
    · rw [one_mul]
      exact (Complex.re_le_norm _).trans
        (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow r.one_le_size hη.le))

set_option maxHeartbeats 600000 in
private lemma eventual_siegel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c Q₀ : ℝ, 0 < c ∧ ∀ r : RealRay K, r.Primitive → Q₀ ≤ r.size →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  have hη' : η ≤ 1 := by unfold η; linarith only [hε']
  obtain ⟨T, τ, hT, hτ, hτ', hτδ, hbound⟩ := small_disk K hδ hδ' hC hray hη hη'
  obtain ⟨L, hf⟩ := (isCompact_closedBall (2 : ℂ) (7 / 4 : ℝ)).exists_bound_of_continuousOn
    (cycloFactor_differentiable p).continuous.continuousOn
  have hL : 0 ≤ L := (norm_nonneg _).trans (hf 2 (Metric.mem_closedBall_self (by norm_num)))
  obtain ⟨β₀, _, hβ₀, hneg⟩ := qZeta_re_neg_near_one p
  let βc := max (max (1 - 2 * τ) β₀) (1 - η / (5 / τ))
  have hβc : 1 - δ < βc :=
    lt_of_lt_of_le (by linarith only [hτ, hτδ] : 1 - δ < 1 - 2 * τ)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hβc' : βc < 1 :=
    max_lt (max_lt (by linarith only [hτ]) hβ₀) (sub_lt_self _ (by positivity))
  obtain ⟨β, A, W, Q, hβ, hβ', hA, hW, hprod⟩ :=
    comparison_family K p hδ hδ' hC hray hη hη' hT hτ hτδ hβc hβc' hbound
  have hβlo : max (1 - 2 * τ) β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβη : (5 / τ) * (1 - β) ≤ η := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    linarith only [show 1 - η / (5 / τ) ≤ β from (le_max_right _ _).trans hβ]
  let k := (1 - β) / (2 * (2 - β))
  have hk : 0 < k := div_pos (by linarith only [hβ']) (by linarith only [hβ'])
  let R := (cycloFactor p 1).re
  have hR : 0 < R := (cycloFactor_one_pos p).1
  let M₀ := 2 * (((17 * L + 2 * L / (4 * τ)) * A) / τ)
  refine ⟨k / (R * W), max Q (max 2 M₀), by positivity, ?_⟩
  intro r hr hQ
  obtain ⟨hsize, hsize'⟩ := max_le_iff.mp hQ
  obtain ⟨hsize₂, hsizeM⟩ := max_le_iff.mp hsize'
  obtain ⟨P, b, hdiff, hbnd, him, hexp, hnn, habsc, hPβ, hP1⟩ := hprod r hr hsize
  have hres : k * r.size ^ (-η) ≤ R * (P 1).re :=
    siegel_residue_lower (Z := qZeta p) (fun _ => rfl)
      (cycloFactor_differentiable p) (cycloFactor_one_pos p).2 hτ hτ' hL hf hneg
      hdiff hbnd him hexp hnn habsc hA hsize₂ hsizeM hβlo hβ' hβη hPβ
  have hsizepos := r.size_pos
  apply (mul_le_mul_iff_right₀ (show 0 < R * W * r.size ^ η by positivity)).mp
  calc R * W * r.size ^ η * (k / (R * W) * r.size ^ (-ε))
      = k * (r.size ^ η * r.size ^ (-ε)) := by field_simp
    _ = k * r.size ^ (-η) := by
      rw [← Real.rpow_add hsizepos, show η + -ε = -η by unfold η; ring]
    _ ≤ R * (P 1).re := hres
    _ ≤ R * (W * r.size ^ η * ‖qLFunction r.ξ 1‖) :=
      mul_le_mul_of_nonneg_left hP1 hR.le
    _ = R * W * r.size ^ η * ‖qLFunction r.ξ 1‖ := by ring

/-- The Estermann-Siegel lower bound for finite real Hecke characters. -/
theorem qLFunction_quadratic_siegel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : RealRay K, r.Primitive →
      c * r.size ^ (-ε) ≤ ‖qLFunction r.ξ 1‖ := by
  obtain ⟨c, Q, hc, hlarge⟩ := eventual_siegel K p hδ hδ' hC hray hε hε'
  have hnz (r : RealRay K) : qLFunction r.ξ 1 ≠ 0 :=
    qLFunction_ne_zero_at_one_of_quadratic K p r.hd r.nonprincipal r.quadratic
      r.norm_le_one r.eval (qLFunction_differentiableAt hδ hδ' (r.size_pow hC)
        (r.dirBound hray) (by simp; linarith only [hδ])).continuousAt
  obtain ⟨c', hc', hsmall⟩ := OAI.LargePrimeGaps.finite_positive_lower
    (finite_primitive K ⌈Q⌉₊).toFinset (fun r => ‖qLFunction r.ξ 1‖)
    (fun r _ => norm_pos_iff.mpr (hnz r))
  refine ⟨min c c', lt_min hc hc', ?_⟩
  intro r hr
  by_cases h : Q ≤ r.size
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg r.size_pos.le _)).trans
      (hlarge r hr h)
  have hn : nrm r.d ≤ ⌈Q⌉₊ := by
    have : (nrm r.d : ℝ) ≤ (⌈Q⌉₊ : ℝ) := (le_of_not_ge h).trans (Nat.le_ceil Q)
    exact_mod_cast this
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos r.one_le_size (neg_nonpos.mpr hε.le)
  exact (mul_le_of_le_one_right (lt_min hc hc').le hpow).trans
    ((min_le_right _ _).trans (hsmall r (((finite_primitive K ⌈Q⌉₊).mem_toFinset).mpr ⟨hr, hn⟩)))
end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  SWLine (sha256 78da2aaa292f86c5)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CMGold.Quartic
private def PoleBound (g : ℂ → ℂ) (t R : ℝ) : Prop :=
  ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
    ‖g s‖ ≤ R * (1 + 1 / ‖s - 1‖)

private structure LineBounds (f g Z : ℂ → ℂ) (t R : ℝ) : Prop where
  diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s
  deriv_le : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ R
  first : PoleBound Z t R
  second : PoleBound g t R
  product : ∀ σ : ℝ, 1 < σ →
    1 ≤ ‖Z (σ : ℂ)‖ ^ 3 * ‖f ((σ : ℂ) + I * t)‖ ^ 4 * ‖g ((σ : ℂ) + 2 * I * t)‖

private lemma PoleBound.eval {g : ℂ → ℂ} {t R u δ : ℝ} (hb : PoleBound g t R)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : |u| ≤ 2 * |t|) :
    ‖g (((1 + δ : ℝ) : ℂ) + I * u)‖ ≤ 2 * R / δ := by
  have hcast : ((1 + δ : ℝ) : ℂ) + I * u = (1 : ℂ) + δ + I * u := by push_cast; ring
  rw [hcast]
  have hs : 1 < ((1 : ℂ) + δ + I * u).re := by simp; linarith only [hδ]
  have hn : δ ≤ ‖(1 : ℂ) + δ + I * u - 1‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + δ + I * u - 1)
  have hfrac : 1 / ‖(1 : ℂ) + δ + I * u - 1‖ ≤ 1 / δ :=
    div_le_div_of_nonneg_left zero_le_one hδ hn
  have h12 : 1 + 1 / δ ≤ 2 / δ := by
    rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
  refine (hb _ hs (OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 hu)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hfrac).trans h12) hR.le).trans_eq
    (by ring)

private lemma qLine_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])


set_option maxHeartbeats 500000 in
private lemma qNonprincipal_line_lower_aux {f g Z : ℂ → ℂ} {t c K P : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hb : LineBounds f g Z t (K * P))
    (hsi : c / P ≤ ‖f 1‖ ∨
      ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖g s‖ ≤ K * P) :
    min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 ≤ ‖f (1 + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hn1 : ‖(1 : ℂ)‖ + 2 ≤ 4 * (|t| + 2) := by norm_num; linarith only [abs_nonneg t]
  by_cases hsmall : c / P ≤ ‖f 1‖ ∧ |t| ≤ c / (2 * K * P ^ 2)
  · have hdiff := qLine_lipschitz hb.diff hb.deriv_le (z := 1) (w := 1 + I * t)
      (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1 : ℂ) - (1 + I * t)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + I * t) = -(I * t) by ring, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖f 1 - f (1 + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f 1 - f (1 + I * t)‖
          ≤ K * P * |t| := hdiff
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have hval : c / (2 * P) ≤ ‖f (1 + I * t)‖ := by
      have htri := norm_add_le (f 1 - f (1 + I * t)) (f (1 + I * t))
      rw [sub_add_cancel] at htri
      have hsi' := hsmall.1
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hsi'
      linarith only [htri, hdiff', hsi']
    have hP9 : P ≤ P ^ 9 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 9 by norm_num)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (c / 2) / P ^ 9 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c / 2) / P := div_le_div_of_nonneg_left (by positivity) hP0 hP9
      _ = c / (2 * P) := by ring
      _ ≤ ‖f (1 + I * t)‖ := hval
  · have hE_ge1 : 1 ≤ (K + K ^ 2 / c) * P ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hK, div_pos (pow_pos hK0 2) hc]) (one_le_pow₀ hP)
    have hLo : 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) ≤ ‖f (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hE_ge1 fun δ hδ hδ1 => ?_
      have hrδ : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
      have hrδ2 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        simpa using hb.first.eval (u := 0) (zero_lt_one.trans_le hKP) hδ hδ1 (by simp)
      have hLχ : ‖f (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖f (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast]
        have hl := qLine_lipschitz hb.diff hb.deriv_le (z := 1 + δ + I * t) (w := 1 + I * t)
          (by rw [hrδ]; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (f (1 + δ + I * t) - f (1 + I * t))
          (f (1 + I * t))
        rw [sub_add_cancel] at ht
        linarith only [ht, hl]
      have hL2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          (K + K ^ 2 / c) * P ^ 3 := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast]
        have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
        rcases hsi with hχ2 | hsec
        · have ht : c / (2 * K * P ^ 2) < |t| := lt_of_not_ge fun ht => hsmall ⟨hχ2, ht⟩
          have ht0 : 0 < |t| := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) ht
          have h1 := hb.second (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hn : 2 * |t| ≤ ‖(1 : ℂ) + δ + 2 * I * t - 1‖ := by
            have h := Complex.abs_im_le_norm ((1 : ℂ) + δ + 2 * I * t - 1)
            simpa [abs_mul] using h
          have hfrac : 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖ ≤ K * P ^ 2 / c := by
            refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * |t|) hn).trans ?_
            rw [div_le_iff₀ (by positivity : 0 < 2 * |t|)]
            have ht' := (div_lt_iff₀ (by positivity : 0 < 2 * K * P ^ 2)).1 ht
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]
            nlinarith only [ht', hc]
          calc ‖g (1 + δ + 2 * I * t)‖
              ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖) := h1
            _ ≤ K * P * (1 + K * P ^ 2 / c) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
            _ = K * P + (K ^ 2 / c) * P ^ 3 := by ring
            _ ≤ K * P ^ 3 + (K ^ 2 / c) * P ^ 3 :=
                (add_le_add (mul_le_mul_of_nonneg_left hP3 hK0.le) le_rfl)
            _ = (K + K ^ 2 / c) * P ^ 3 := by ring
        · have h1 := hsec (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hKc_nn : 0 ≤ (K ^ 2 / c) * P ^ 3 := by positivity
          have hKP3 : K * P ≤ K * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hK0.le
          linarith only [h1, hKP3, hKc_nn]
      have hprod := hb.product (1 + δ) (by linarith only [hδ])
      exact hprod.trans (by gcongr)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) := by
            field_simp [hK0.ne', hP0.ne', hc.ne']
      _ ≤ ‖f (1 + I * t)‖ := hLo


private lemma qInterior_lower {f g Z : ℂ → ℂ} {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb : LineBounds f g Z t (K * P)) :
    δ / (2 * K * P) ≤ ‖f (1 + δ + I * t)‖ := by
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 := zero_lt_one.trans_le hKP
  have h0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, mul_assoc] using
      hb.first.eval (u := 0) hKP0 hδ hδ1 (by simp)
  have h2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
    rw [mul_assoc (2 : ℝ) K P]
    simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
      hb.second.eval (u := 2 * t) hKP0 hδ hδ1 (by rw [abs_mul]; norm_num)
  have hprod := hb.product (1 + δ) (by linarith only [hδ])
  have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
  rw [hcast] at hprod
  have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖f (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
    hprod.trans (by gcongr)
  have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖f (1 + δ + I * t)‖) ^ 4 := by
    convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
  have heq : (2 * K * P / δ) * ‖f (1 + δ + I * t)‖ =
      ‖f (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
  rw [heq] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).1 hv


private lemma qNonprincipal_strip_lower_aux {f g Z : ℂ → ℂ} {t c K P δ : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hb : LineBounds f g Z t (K * P)) (hl : c / P ≤ ‖f (1 + I * t)‖) :
    (c / (4 * K ^ 2)) / P ^ 3 ≤ ‖f (1 + δ + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith only [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
      (by linarith only [abs_nonneg t])
    have hdif := qLine_lipschitz hb.diff hb.deriv_le
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖f (1 + I * t) - f (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f (1 + I * t) - f (1 + δ + I * t)‖
          ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le (f (1 + I * t) - f (1 + δ + I * t))
      (f (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖f (1 + δ + I * t)‖ := by
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 :=
      mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    refine le_trans ?_ (qInterior_lower hK hP hδ0 hδ1 hb)
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

private lemma principal_upper (p : ℕ) [Four p] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1 < s.re →
      ‖qZeta p s‖ ≤ B * (‖s‖ + 2) ^ ε * (1 + 1 / ‖s - 1‖) := by
  obtain ⟨B, hB, hb⟩ := cycloFactor_norm_small_power p (ε := ε / 2)
    (by positivity) (by linarith only [hε'])
  obtain ⟨Z, hZ, hz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4)
    (by positivity) (by linarith only [hε'])
  have hZpos := zero_lt_one.trans_le hZ
  refine ⟨Z * B, by positivity, ?_⟩
  intro s hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hreg := (hz s (by linarith only [hs, hε])).1
  rw [show 2 * (ε / 4) = ε / 2 by ring] at hreg
  have hge : 1 ≤ Z * (‖s‖ + 2) ^ (ε / 2) :=
    one_le_mul_of_one_le_of_one_le hZ
      (Real.one_le_rpow (by linarith only [norm_nonneg s]) (by positivity))
  have hζ : ‖riemannZeta s‖ ≤ Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
    rw [show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
      have h := OAI.LargePrimeGaps.zetaRegular_eq (zero_lt_one.trans hs) hs1
      linear_combination -h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, mul_add, mul_one]
    exact add_le_add hreg (le_mul_of_one_le_left (by positivity) hge)
  rw [qZeta, norm_mul]
  refine (mul_le_mul hζ (hb s hs.le) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) * (B * (‖s‖ + 2) ^ (ε / 2))
      = Z * B * ((‖s‖ + 2) ^ (ε / 2) * (‖s‖ + 2) ^ (ε / 2)) * (1 + 1 / ‖s - 1‖) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

private lemma sample_scale {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (t : ℝ) {s : ℂ}
    (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
    (D * (‖s‖ + 2)) ^ ε ≤ (4 : ℝ) ^ ε * (D * (|t| + 2)) ^ ε := by
  have hD0 := zero_lt_one.trans_le hD
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hε.le
  exact (mul_le_mul_of_nonneg_left hn hD0.le).trans_eq (by ring)

private lemma qLine_upper_bounds (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Four p] {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ D : ℝ, 1 ≤ D → ∀ t : ℝ,
      (∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖qLFunction ξ s‖ ≤ A * (D * (|t| + 2)) ^ ε ∧
          ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε) ∧
      PoleBound (qZeta p) t (A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K hδ hδ' hε hε'
  obtain ⟨B, hB, hb⟩ := principal_upper p hε hε'
  let A := max 1 (max (U * 4 ^ ε) (B * 4 ^ ε))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro D hD t
  have hD0 := zero_lt_one.trans_le hD
  have ha {W : ℝ} (hW : 0 < W) (hW' : W * 4 ^ ε ≤ A) {s : ℂ}
      (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
      W * (D * (‖s‖ + 2)) ^ ε ≤ A * (D * (|t| + 2)) ^ ε := by
    refine (mul_le_mul_of_nonneg_left (sample_scale hD hε t hn) hW.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW' (by positivity)
  constructor
  · intro ξ hξ hd s hs hn
    have h := hu ξ hξ hD hd s (by linarith only [hs, hη])
    have h' := ha hU ((le_max_left _ _).trans (le_max_right _ _)) hn
    exact ⟨h.1.trans h', h.2.trans h'⟩
  · intro s hs hn
    refine (hb s hs).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine le_trans ?_ (ha hB ((le_max_right _ _).trans (le_max_right _ _)) hn)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hD) hε.le) hB.le

private lemma three_four_one (p : ℕ) [Four p]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hξ₂ : ∀ I, ‖ξ₂ I‖ ≤ 1)
    (hsq : ∀ I, ξ I ≠ 0 → ξ₂ I = ξ I ^ 2) (t σ : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖qZeta p (σ : ℂ)‖ ^ 3 * ‖qLFunction ξ ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff ξ₂) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [← LSeries_qRepCount_eq_qZeta K p (by simpa using hσ),
    qLFunction_eq_LSeries hξ (by simp; linarith only [hσ])]
  exact qLSeries_three_four_one hξ hξ₂ hsq hσ t

private lemma sample_one_le {D : ℝ} (hD : 1 ≤ D) (t : ℝ) : 1 ≤ D * (|t| + 2) :=
  one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])

private lemma qLine_family (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ t : ℝ,
      ∃ g : ℂ → ℂ, LineBounds (qLFunction ξ) g (qZeta p) t (A * (D * (|t| + 2)) ^ ε) ∧
      (c / (D * (|t| + 2)) ^ ε ≤ ‖qLFunction ξ 1‖ ∨
        ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖g s‖ ≤ A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨A, hA, hup⟩ := qLine_upper_bounds K p hδ hδ' hε hε'
  obtain ⟨c, hc, hl⟩ := qLFunction_quadratic_siegel K p hδ hδ' hC hray hε hε'
  refine ⟨A, c, hA, hc, ?_⟩
  intro D ξ h t
  have hD := h.one_le
  have hX := sample_one_le hD t
  have hXpos := zero_lt_one.trans_le hX
  have hApos := zero_lt_one.trans_le hA
  obtain ⟨hmode, hpr⟩ := hup D hD t
  have hdiff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction ξ) s :=
    fun _ hs => qLFunction_differentiableAt hδ hδ' hD h.bound (by linarith only [hs, hδ])
  have hderiv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε :=
    fun s hs hn => (hmode ξ h.norm_le h.bound s hs hn).2
  rcases h.square with ⟨ξ₂, hξ₂, hsq, hb₂⟩ | ⟨r, hr, hsize, rfl⟩
  · have hsec : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (qDirCoeff ξ₂) s‖ ≤ A * (D * (|t| + 2)) ^ ε := by
      intro s hs hn
      rw [← qLFunction_eq_LSeries hξ₂ hs]
      exact (hmode ξ₂ hξ₂ hb₂ s hs.le hn).1
    refine ⟨LSeries (qDirCoeff ξ₂), ⟨hdiff, hderiv, hpr, ?_,
      three_four_one p h.norm_le hξ₂ (fun I _ => hsq I) t⟩, Or.inr hsec⟩
    intro s hs hn
    exact (hsec s hs hn).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · have hsq : ∀ I, r.ξ I ≠ 0 → idealOne K I = r.ξ I ^ 2 := by
      intro I hI
      have hn : I ≠ 0 := fun he => hI (he ▸ map_zero _)
      rw [idealOne_apply hn]
      rcases r.values I with he | he | he
      · exact (hI he).elim
      · rw [he, one_pow]
      · rw [he, neg_sq, one_pow]
    refine ⟨qZeta p, ⟨hdiff, hderiv, hpr, hpr, ?_⟩, Or.inl ?_⟩
    · intro σ hσ
      have h3 := three_four_one p r.norm_le_one (norm_idealOne_le_one (K := K)) hsq t σ hσ
      rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_qZeta K p (by simp; linarith only [hσ])] at h3
      exact h3
    · have hsize' := hsize.trans (le_mul_of_one_le_right (zero_lt_one.trans_le hD).le
        (by linarith only [abs_nonneg t] : 1 ≤ |t| + 2))
      rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos r.size_pos
        hsize' (neg_nonpos.mpr hε.le)) hc.le).trans (hl r hr)

/-- Lower bound on the vertical line through one. -/
lemma qLFunction_line_lower (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ t : ℝ,
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
  obtain ⟨A, c, hA, hc, hb⟩ := qLine_family K p hδ hδ' hC hray (ε := ε / 9)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨min (c / 2) (1 / (256 * A ^ 6 * (A + A ^ 2 / c))), by positivity, ?_⟩
  intro D ξ h t
  obtain ⟨g, hg, hsi⟩ := hb D ξ h t
  have hX := sample_one_le h.one_le t
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 9) := Real.one_le_rpow hX (by positivity)
  have hl := qNonprincipal_line_lower_aux hc hA hp hg hsi
  have heq : ((D * (|t| + 2)) ^ (ε / 9)) ^ 9 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    congr 1; push_cast; ring
  rw [heq] at hl
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hl

/-- Uniform lower bound on the closed strip from one to two. -/
theorem qLFunction_strip_lower (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
  obtain ⟨A, _, hA, _, hb⟩ := qLine_family K p hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  obtain ⟨c, hc, hline⟩ := qLFunction_line_lower K p hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨c / (4 * A ^ 2), by positivity, ?_⟩
  intro D ξ h σ t hσ hσ'
  obtain ⟨g, hg, _⟩ := hb D ξ h t
  have hX := sample_one_le h.one_le t
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 3) := Real.one_le_rpow hX (by positivity)
  have hl : c / (D * (|t| + 2)) ^ (ε / 3) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
    simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hline D ξ h t
  have haux := qNonprincipal_strip_lower_aux hc hA hp (δ := σ - 1)
    (by linarith only [hσ]) (by linarith only [hσ']) hg hl
  have heq : ((D * (|t| + 2)) ^ (ε / 3)) ^ 3 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    congr 1; push_cast; ring
  have hs : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = (σ : ℂ) + I * t := by push_cast; ring
  rw [heq, hs] at haux
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using haux

end CMGold.Quartic
end

end

section

/-
Gaussian five-square project. Apache-2.0.
Adapted from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary:
  SWDerivative (sha256 d9c8ab1aa935043f)
The modulus is 4, the ramified rational prime is 2. The residue-degree
law, character identities, and primitivity at level 4 are proved separately.
-/

open NumberField Complex Real
open scoped Classical
noncomputable section
namespace CMGold.Quartic

lemma qLFunction_ne_zero_of_one_le_re (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) {D ξ} (h : LineReady (K := K) δ D ξ)
    {s : ℂ} (hs : 1 ≤ s.re) : qLFunction ξ s ≠ 0 := by
  rcases hs.eq_or_lt with hs | hs
  · obtain ⟨c, hc, hline⟩ := qLFunction_line_lower K p hδ hδ' hC hray zero_lt_one le_rfl
    have h0 := hline D ξ h s.im
    have heq : (1 : ℂ) + I * (s.im : ℂ) = s := by
      apply Complex.ext <;> simp [← hs]
    rw [heq] at h0
    have hDpos := zero_lt_one.trans_le h.one_le
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h0)
  · rw [qLFunction_eq_LSeries h.norm_le hs]
    exact LSeries_qDirCoeff_ne_zero h.norm_le hs

lemma qLogRiesz_analyticAt (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (h : LineReady δ D ξ) (s : ℂ) (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) s := by
  have hf := qLFunction_analyticAt hδ hδ' h.one_le h.bound
    (s := s) (by linarith only [hδ, hs])
  have hne := qLFunction_ne_zero_of_one_le_re K p hδ hδ' hC hray h hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s + 1 ≠ 0 := fun he => by
    have := congrArg Complex.re he; simp at this; linarith only [this, hs]
  unfold OAI.LargePrimeGaps.logRiesz
  exact ((hf.deriv.neg.div hf hne).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
    (mul_ne_zero hs0 hs1))

/-- Uniform polynomial decay for every fixed derivative of the Riesz transform. -/
theorem qLogRiesz_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Four p] [IsCyclotomicExtension {p} ℚ K]
    {δ C : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
        A * D ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith only [hn]
  obtain ⟨c, hc, hl⟩ := qLFunction_strip_lower K p hδ hδ' hC hray hε hε1
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K hδ hδ' hε hε1
  let B := U * 3 ^ ε
  have hB : 0 < B := by unfold B; positivity
  let rad := min (min (1 / 4 : ℝ) (min δ η / 4)) (c / (2 * B))
  have hrad : 0 < rad := by unfold rad; positivity
  have hrad1 : rad ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hrad' : rad ≤ min δ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hBrad : B * rad ≤ c / 2 := by
    have h : rad ≤ c / (2 * B) := min_le_right _ _
    calc B * rad ≤ B * (c / (2 * B)) := mul_le_mul_of_nonneg_left h hB.le
      _ = c / 2 := by field_simp
  let A := (n.factorial : ℝ) * (32 * B / c) / rad ^ n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro D ξ h σ t hσ hσ2
  have hD := h.one_le
  have hDpos := zero_lt_one.trans_le hD
  let X := D * (|t| + 2)
  let P := X ^ ε
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])
  have hX0 := zero_lt_one.trans_le hX1
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 hε.le
  have hlow : c * 1 / P ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
    have h' := hl D ξ h σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h'
    simpa only [P, mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h'
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      ‖deriv (qLFunction ξ) w‖ ≤ B * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    have hw_re : 1 - η ≤ w.re := by linarith only [hre, hη, min_le_right δ η]
    refine (hu ξ h.norm_le hD h.bound w hw_re).2.trans ?_
    have hbase : D * (‖w‖ + 2) ≤ 3 * X :=
      (mul_le_mul_of_nonneg_left hnorm hDpos.le).trans_eq (by unfold X; ring)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase hε.le)
      hU.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hX0.le, ← mul_assoc, mul_one]
  have han : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (rad / P ^ 2),
      AnalyticAt ℂ (qLFunction ξ) w := by
    intro w hw
    obtain ⟨hre, _⟩ := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP1 hrad.le hrad1 hrad' hw
    exact qLFunction_analyticAt hδ hδ' hD h.bound (by linarith only [hre, hδ, min_le_left δ η])
  have hh := OAI.LargePrimeGaps.logRiesz_power_bound n hP1 zero_lt_one hc hB hrad hrad1 hBrad
    (by simpa using hσ) han hbound hlow
  have he_eq : ε * ((2 * n + 2 : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp only [P]; rw [← Real.rpow_mul_natCast hX0.le, he_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (OAI.LargePrimeGaps.logRiesz (qLFunction ξ)) ((σ : ℂ) + I * t)‖ ≤
    A * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  refine hh.trans_eq ?_
  dsimp only [X]
  rw [Real.mul_rpow hDpos.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]
    norm_num
  field_simp
  rw [← ht]

end CMGold.Quartic
end

end

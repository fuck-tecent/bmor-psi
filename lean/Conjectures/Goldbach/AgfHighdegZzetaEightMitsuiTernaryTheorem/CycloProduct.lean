import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloCoeffs

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CycloProduct (Apache-2.0). -/

/-! The product of the nonprincipal Dirichlet L-functions modulo p
is entire. Multiplication by the Riemann zeta function restores the
factor at the unique prime over p. -/

open NumberField Finset Filter Topology
open scoped Classical
noncomputable section
namespace CMGold

def cycloVmCoeff (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, (vm I : ℂ)

section
variable (p : ℕ) [hp : Fact (p = 8)] [NeZero p]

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

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact (p = 8)] [NeZero p]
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

end CMGold
end

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcOmegaTargetModmV2.LogLBounds

/-!
# GRH Power-Saving Character Sums for `z^{Ω(n)} χ(n)` (`DirichletPowGrh`)

Under GRH (`Goldbach.GRH`), proves that for every `z : ℂ` with `‖z‖ ≤ 1` and every
non-principal Dirichlet character `χ ≠ 1 mod q`,
```
‖∑ n ∈ Finset.Icc 1 X, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖
  ≤ C * (X : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ)
```
uniformly in `z`, `q`, `χ ≠ 1`, and `X ≥ 2`, with an absolute constant `C > 0`.
Also provides a discrete Abel-summation corollary with `Real.log` weight.
-/

namespace KcOmegaTargetModmV2.DirichletPowGrh

open Complex Real Filter Finset Topology MeasureTheory
open KcOmegaTargetModmV2.LogLBounds
open scoped BigOperators Classical Interval

noncomputable section

/-! ### 1. Dirichlet coefficients `coeffZ z χ n` and holomorphic correction `logHz` -/

/-- Completely multiplicative coefficient `z ^ Ω(n) * χ(n)` (with `0 ↦ 0`). -/
def coeffZ (z : ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n = 0 then 0 else z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)

lemma coeffZ_zero (z : ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) : coeffZ z χ 0 = 0 := rfl

lemma norm_coeffZ_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖coeffZ z χ n‖ ≤ 1 := by
  unfold coeffZ
  split_ifs
  · simp
  · rw [norm_mul, norm_pow]
    calc ‖z‖ ^ ArithmeticFunction.cardFactors n * ‖χ (n : ZMod q)‖
        ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ (norm_nonneg z) hz) (DirichletCharacter.norm_le_one χ _)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma hasDerivAt_clog_real {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hre : 0 < (γ t).re) :
    HasDerivAt (fun x : ℝ => Complex.log (γ x)) (γ' / γ t) t := by
  have h := ((Complex.hasDerivAt_log (Or.inl hre)).hasFDerivAt.restrictScalars ℝ).comp t hγ.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.real_smul, smul_eq_mul]
  ring

/-- Second-order Taylor bound `‖-log(1 - u) - u‖ ≤ ‖u‖^2 / (1 - ‖u‖)` for `‖u‖ < 1`. -/
lemma norm_neg_log_one_sub_sub_le {u : ℂ} (hu : ‖u‖ < 1) :
    ‖-Complex.log (1 - u) - u‖ ≤ ‖u‖ ^ 2 / (1 - ‖u‖) := by
  let g : ℝ → ℂ := fun t => -Complex.log (1 - (t : ℂ) * u) - (t : ℂ) * u
  let g' : ℝ → ℂ := fun t => (t : ℂ) * u ^ 2 / (1 - (t : ℂ) * u)
  have h1sub_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - (t : ℂ) * u).re := by
    intro t ht
    have htu : ‖(t : ℂ) * u‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg u) ht.2
    have hre := (abs_le.mp (Complex.abs_re_le_norm ((t : ℂ) * u))).2
    simp only [sub_re, one_re]
    linarith
  have h1sub_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) - (t : ℂ) * u ≠ 0 := by
    intro t ht h0
    have := h1sub_pos t ht
    rw [h0, zero_re] at this
    exact lt_irrefl 0 this
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u t := by
      simpa only [one_mul] using hof.mul_const u
    have hsub : HasDerivAt (fun x : ℝ => (1 : ℂ) - (x : ℂ) * u) (-u) t := by
      have h1 := (hasDerivAt_const t (1 : ℂ)).fun_sub hlin
      simpa only [zero_sub] using h1
    have hlog := hasDerivAt_clog_real hsub (h1sub_pos t ht)
    have hg := hlog.neg.fun_sub hlin
    convert hg using 1
    dsimp only [g']
    have hne := h1sub_ne t ht
    field_simp [hne]
    ring
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (Complex.continuous_ofReal.mul continuous_const).continuousOn.div
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro t ht
    exact h1sub_ne t ht
  have hftc : (∫ t in (0 : ℝ)..1, g' t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' t‖ ≤ ‖u‖ ^ 2 / (1 - ‖u‖) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have htu : ‖(t : ℂ) * u‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg u) ht.2
    have hden : 1 - ‖u‖ ≤ ‖(1 : ℂ) - (t : ℂ) * u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * u)
      rw [norm_one] at htri
      linarith
    have hnum : ‖(t : ℂ) * u ^ 2‖ ≤ ‖u‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) ht.2
    dsimp only [g']
    rw [norm_div]
    calc ‖(t : ℂ) * u ^ 2‖ / ‖(1 : ℂ) - (t : ℂ) * u‖
        ≤ ‖u‖ ^ 2 / ‖(1 : ℂ) - (t : ℂ) * u‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ ‖u‖ ^ 2 / (1 - ‖u‖) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hden
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hftc, show (1 : ℝ) - 0 = 1 by norm_num, abs_one, mul_one] at hint
  have hg1 : g 1 = -Complex.log (1 - u) - u := by simp [g]
  have hg0 : g 0 = 0 := by simp [g]
  rwa [hg1, hg0, sub_zero] at hint

private lemma two_rpow_neg_two_thirds_le : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
  have h32 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow : ((3 / 2 : ℝ) ^ (3 : ℕ)) ≤ ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
    have h1 := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  rw [Real.rpow_neg (by norm_num)]
  calc ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h32
    _ = 2 / 3 := by norm_num

/-- Individual prime term of the holomorphic correction `logHz`. -/
def logHzTerm (z : ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (p : Nat.Primes) (s : ℂ) : ℂ :=
  -Complex.log (1 - z * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)) +
    z * Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))

/-- Holomorphic correction `log H_{z,χ}(s)` so that `exp(z * logL χ s + logHz z χ s) = L(a_z, s)`. -/
def logHz (z : ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, logHzTerm z χ p s

lemma norm_logHzTerm_le {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (p : Nat.Primes) {s : ℂ} (hs : 2 / 3 ≤ s.re) :
    ‖logHzTerm z χ p s‖ ≤ 6 * ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
  set w : ℂ := χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hw_le : ‖w‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := norm_char_prime_cpow_le χ p s
  have hw_le23 : ‖w‖ ≤ 2 / 3 := by
    calc ‖w‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := hw_le
      _ ≤ ((p : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      _ ≤ 2 / 3 := two_rpow_neg_two_thirds_le
  have hzw_le23 : ‖z * w‖ ≤ 2 / 3 := by
    rw [norm_mul]
    calc ‖z‖ * ‖w‖ ≤ 1 * (2 / 3) := mul_le_mul hz hw_le23 (norm_nonneg w) zero_le_one
      _ = 2 / 3 := one_mul _
  have hsplit : logHzTerm z χ p s = (-Complex.log (1 - z * w) - z * w) - z * (-Complex.log (1 - w) - w) := by
    dsimp only [logHzTerm, w]; ring
  rw [hsplit]
  have h1 := norm_neg_log_one_sub_sub_le (u := z * w) (by linarith)
  have h2 := norm_neg_log_one_sub_sub_le (u := w) (by linarith)
  have h1' : ‖-Complex.log (1 - z * w) - z * w‖ ≤ 3 * ‖w‖ ^ 2 := by
    have hzw_sq : ‖z * w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    calc ‖-Complex.log (1 - z * w) - z * w‖ ≤ ‖z * w‖ ^ 2 / (1 - ‖z * w‖) := h1
      _ ≤ ‖w‖ ^ 2 / (1 / 3) := by
          exact (div_le_div_of_nonneg_right hzw_sq (by linarith)).trans
            (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith))
      _ = 3 * ‖w‖ ^ 2 := by ring
  have h2' : ‖z * (-Complex.log (1 - w) - w)‖ ≤ 3 * ‖w‖ ^ 2 := by
    rw [norm_mul]
    have h2b : ‖-Complex.log (1 - w) - w‖ ≤ 3 * ‖w‖ ^ 2 := by
      calc ‖-Complex.log (1 - w) - w‖ ≤ ‖w‖ ^ 2 / (1 - ‖w‖) := h2
        _ ≤ ‖w‖ ^ 2 / (1 / 3) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
        _ = 3 * ‖w‖ ^ 2 := by ring
    calc ‖z‖ * ‖-Complex.log (1 - w) - w‖ ≤ 1 * (3 * ‖w‖ ^ 2) :=
          mul_le_mul hz h2b (norm_nonneg _) zero_le_one
      _ = 3 * ‖w‖ ^ 2 := one_mul _
  have hw_sq : ‖w‖ ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := by
    calc ‖w‖ ^ 2 ≤ (((p : ℕ) : ℝ) ^ (-s.re)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      _ = ((p : ℕ) : ℝ) ^ (-(2 * s.re)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring
      _ ≤ ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc ‖(-Complex.log (1 - z * w) - z * w) - z * (-Complex.log (1 - w) - w)‖
      ≤ ‖-Complex.log (1 - z * w) - z * w‖ + ‖z * (-Complex.log (1 - w) - w)‖ := norm_sub_le _ _
    _ ≤ 3 * ‖w‖ ^ 2 + 3 * ‖w‖ ^ 2 := add_le_add h1' h2'
    _ = 6 * ‖w‖ ^ 2 := by ring
    _ ≤ 6 * ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hw_sq (by norm_num)

private lemma summable_primes_rpow_neg_four_thirds :
    Summable (fun p : Nat.Primes => (6 : ℝ) * ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ))) := by
  have hnat : Summable (fun n : ℕ => (6 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ))) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3)).congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 6
  exact hnat.subtype Nat.Prime

lemma differentiableOn_logHz {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (logHz z χ) {s : ℂ | 2 / 3 < s.re} := by
  have hopen : IsOpen {s : ℂ | 2 / 3 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine differentiableOn_tsum_of_summable_norm summable_primes_rpow_neg_four_thirds
    (fun p => ?_) hopen (fun p s hs => norm_logHzTerm_le hz χ p (le_of_lt hs))
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hp_ne : (((p : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hpow_diff : DifferentiableOn ℂ (fun s : ℂ => ((p : ℕ) : ℂ) ^ (-s)) {s : ℂ | 2 / 3 < s.re} := by
    intro s _
    have h1 : DifferentiableAt ℂ (fun w : ℂ => ((p : ℕ) : ℂ) ^ (-w)) s := by
      simp_rw [Complex.cpow_def_of_ne_zero hp_ne]
      exact (differentiableAt_const _ |>.mul differentiableAt_id.neg).cexp
    exact h1.differentiableWithinAt
  have hslit : ∀ (c : ℂ), ‖c‖ ≤ 1 → ∀ s ∈ {w : ℂ | 2 / 3 < w.re},
      1 - c * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s) ∈ Complex.slitPlane := by
    intro c hc s hs
    have hw : ‖χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 2 / 3 := by
      calc ‖χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)‖
          ≤ ((p : ℕ) : ℝ) ^ (-s.re) := norm_char_prime_cpow_le χ p s
        _ ≤ ((p : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith [Set.mem_ofPred.mp hs])
        _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.prop.two_le) (by norm_num)
        _ ≤ 2 / 3 := two_rpow_neg_two_thirds_le
    have hcw : ‖c * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 2 / 3 := by
      rw [mul_assoc, norm_mul]
      calc ‖c‖ * ‖χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 * (2 / 3) :=
            mul_le_mul hc hw (norm_nonneg _) zero_le_one
        _ = 2 / 3 := one_mul _
    refine Or.inl ?_
    have hre := (abs_le.mp (Complex.abs_re_le_norm (c * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)))).2
    simp only [sub_re, one_re]; linarith
  have h1 : DifferentiableOn ℂ
      (fun s : ℂ => -Complex.log (1 - z * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)))
      {s : ℂ | 2 / 3 < s.re} := by
    intro s hs
    have hinner : DifferentiableAt ℂ (fun w : ℂ => 1 - z * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-w)) s :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul
        ((hpow_diff.differentiableAt (hopen.mem_nhds hs))))
    exact (hinner.clog (hslit z hz s hs)).neg.differentiableWithinAt
  have h2 : DifferentiableOn ℂ
      (fun s : ℂ => z * Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)))
      {s : ℂ | 2 / 3 < s.re} := by
    intro s hs
    have hinner : DifferentiableAt ℂ (fun w : ℂ => 1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-w)) s :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul
        ((hpow_diff.differentiableAt (hopen.mem_nhds hs))))
    have hsl : 1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s) ∈ Complex.slitPlane := by
      simpa only [one_mul] using hslit 1 (by simp) s hs
    exact ((differentiableAt_const _).mul (hinner.clog hsl)).differentiableWithinAt
  exact h1.add h2

lemma norm_logHz_le {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 / 3 ≤ s.re) :
    ‖logHz z χ s‖ ≤ 12 := by
  have hsum_norm : Summable (fun p : Nat.Primes => ‖logHzTerm z χ p s‖) :=
    summable_primes_rpow_neg_four_thirds.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => norm_logHzTerm_le hz χ p hs)
  have htsum_le : ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) ≤ Real.log 4 := by
    have h := tsum_primes_rpow_neg_le (α := 1 / 3) (by norm_num)
    norm_num at h
    exact h
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
  calc ‖logHz z χ s‖
      ≤ ∑' p : Nat.Primes, ‖logHzTerm z χ p s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' p : Nat.Primes, (6 : ℝ) * ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) :=
        hsum_norm.tsum_le_tsum (fun p => norm_logHzTerm_le hz χ p hs) summable_primes_rpow_neg_four_thirds
    _ = 6 * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(4 / 3 : ℝ)) := tsum_mul_left
    _ ≤ 6 * Real.log 4 := mul_le_mul_of_nonneg_left htsum_le (by norm_num)
    _ ≤ 12 := by linarith

/-! ### 2. Analytic continuation `analyticL` and Euler product identity -/

/-- Analytic continuation of `L(z^Ω * χ, s)` to `{Re s > 2/3}` under GRH. -/
def analyticL (z : ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  Complex.exp (z * logL χ s + logHz z χ s)

lemma differentiableOn_analyticL {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hGRH : Goldbach.GRH) :
    DifferentiableOn ℂ (analyticL z χ) {s : ℂ | 2 / 3 < s.re} := by
  have hsub : {s : ℂ | 2 / 3 < s.re} ⊆ {s : ℂ | 1 / 2 < s.re} := fun s hs => by
    change 1 / 2 < s.re; change 2 / 3 < s.re at hs; linarith
  have h1 := (differentiableOn_const z).mul ((differentiableOn_logL χ hχ hGRH).mono hsub)
  exact (h1.add (differentiableOn_logHz hz χ)).cexp

lemma analyticL_eq_LSeries {z : ℂ} (hz : ‖z‖ ≤ 1) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hGRH : Goldbach.GRH)
    {s : ℂ} (hs : 1 < s.re) :
    analyticL z χ s = LSeries (coeffZ z χ) s := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => LSeries.term (coeffZ z χ) s n
      map_zero' := by simp
      map_one' := by simp [LSeries.term, coeffZ]
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · subst ha; simp
        · by_cases hb : b = 0
          · subst hb; simp
          · have hab : a * b ≠ 0 := mul_ne_zero ha hb
            simp only [LSeries.term_of_ne_zero ha, LSeries.term_of_ne_zero hb,
              LSeries.term_of_ne_zero hab, coeffZ, ha, hb, hab, ite_false]
            rw [ArithmeticFunction.cardFactors_mul ha hb, pow_add, Nat.cast_mul, map_mul,
              Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
            ring }
  have hf_sum : Summable (fun n : ℕ => ‖f n‖) := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
        (Real.summable_nat_rpow_inv.mpr hs)
    refine hnat.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    change ‖LSeries.term (coeffZ z χ) s n‖ ≤ (n : ℝ) ^ (-s.re)
    by_cases hn : n = 0
    · subst hn; simp; exact Real.rpow_nonneg le_rfl _
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_coeffZ_le_one hz χ n)
  have heuler := EulerProduct.exp_tsum_primes_log_eq_tsum hf_sum
  have hf_prime : ∀ p : Nat.Primes, f (p : ℕ) = z * χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s) := by
    intro p
    change LSeries.term (coeffZ z χ) s (p : ℕ) = _
    rw [LSeries.term_of_ne_zero p.prop.ne_zero]
    simp only [coeffZ, p.prop.ne_zero, ite_false, ArithmeticFunction.cardFactors_apply_prime p.prop,
      pow_one, div_eq_mul_inv, ← Complex.cpow_neg]
  have hsum1 : Summable (fun p : Nat.Primes =>
      z * (-Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)))) :=
    (summable_primeLogSum χ hs).mul_left z
  have hsum2 : Summable (fun p : Nat.Primes => logHzTerm z χ p s) :=
    (summable_primes_rpow_neg_four_thirds.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => norm_logHzTerm_le hz χ p (by linarith))).of_norm
  have hlog_eq : z * logL χ s + logHz z χ s = ∑' p : Nat.Primes, -Complex.log (1 - f (p : ℕ)) := by
    rw [logL_eq_primeLogSum χ hχ hGRH hs, primeLogSum, ← tsum_mul_left, logHz,
      ← hsum1.tsum_add hsum2]
    refine tsum_congr fun p => ?_
    rw [hf_prime p]
    dsimp only [logHzTerm]
    ring
  unfold analyticL
  rw [hlog_eq, heuler]
  rfl

lemma norm_analyticL_le (hGRH : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : ℂ), ‖z‖ ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (σ t : ℝ), 3 / 4 ≤ σ → σ ≤ 2 →
        ‖analyticL z χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          K * (q : ℝ) ^ (1 / 1000 : ℝ) * (1 + |t|) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_ε, hC_ε, hLog⟩ := norm_logL_le_eps hGRH
  refine ⟨Real.exp (C_ε + 12) * (8 : ℝ) ^ (1 / 1000 : ℝ), by positivity,
    fun z hz q _ χ hχ σ t hσlo hσhi => ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast q.pos_of_neZero
  have h1 : ‖logL χ s‖ ≤ (1 / 1000 : ℝ) * Real.log (2 * (q : ℝ) * (4 + |t|)) + C_ε :=
    hLog q χ hχ σ t hσlo hσhi
  have h2 : ‖logHz z χ s‖ ≤ 12 := norm_logHz_le hz χ (by rw [hsre]; linarith)
  have hexp_re : (z * logL χ s + logHz z χ s).re ≤
      (1 / 1000 : ℝ) * Real.log (2 * (q : ℝ) * (4 + |t|)) + (C_ε + 12) := by
    calc (z * logL χ s + logHz z χ s).re
        ≤ ‖z * logL χ s + logHz z χ s‖ := Complex.re_le_norm _
      _ ≤ ‖z * logL χ s‖ + ‖logHz z χ s‖ := norm_add_le _ _
      _ = ‖z‖ * ‖logL χ s‖ + ‖logHz z χ s‖ := by rw [norm_mul]
      _ ≤ 1 * ‖logL χ s‖ + 12 := add_le_add (mul_le_mul_of_nonneg_right hz (norm_nonneg _)) h2
      _ ≤ (1 / 1000 : ℝ) * Real.log (2 * (q : ℝ) * (4 + |t|)) + (C_ε + 12) := by linarith
  have harg : 2 * (q : ℝ) * (4 + |t|) ≤ 8 * (q : ℝ) * (1 + |t|) := by
    nlinarith [abs_nonneg t]
  have harg_pos : 0 < 2 * (q : ℝ) * (4 + |t|) := by positivity
  calc ‖analyticL z χ s‖ = Real.exp (z * logL χ s + logHz z χ s).re := Complex.norm_exp _
    _ ≤ Real.exp ((1 / 1000 : ℝ) * Real.log (2 * (q : ℝ) * (4 + |t|)) + (C_ε + 12)) :=
        Real.exp_le_exp.mpr hexp_re
    _ = Real.exp (C_ε + 12) * Real.exp (Real.log (2 * (q : ℝ) * (4 + |t|)) * (1 / 1000 : ℝ)) := by
        rw [Real.exp_add]; ring_nf
    _ = Real.exp (C_ε + 12) * (2 * (q : ℝ) * (4 + |t|)) ^ (1 / 1000 : ℝ) := by
        rw [Real.rpow_def_of_pos harg_pos]
    _ ≤ Real.exp (C_ε + 12) * (8 * (q : ℝ) * (1 + |t|)) ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow harg_pos.le harg (by norm_num)) (Real.exp_pos _).le
    _ = Real.exp (C_ε + 12) * (8 : ℝ) ^ (1 / 1000 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) *
          (1 + |t|) ^ (1 / 1000 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) hq_pos.le]
        ring

/-! ### 3. Contour shift from `σ = 2` to `σ = 3/4` and main bound -/

private lemma norm_kernel_three_quarters_le {x : ℝ} (hx : 2 ≤ x) (t : ℝ) :
    ‖GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      40 * x ^ (7 / 8 : ℝ) / (1 + |t|) ^ 2 := by
  let h : ℝ := x ^ (7 / 8 : ℝ)
  let u : ℝ := 1 + |t|
  let s : ℂ := ((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hx0 _
  have hu : 0 < u := by dsimp only [u]; positivity
  have hre : s.re = 3 / 4 := by simp [s]
  have him : s.im = t := by simp [s]
  have hh_le_x : h ≤ x := by
    calc h = x ^ (7 / 8 : ℝ) := rfl
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have h2pow : (2 : ℝ) ^ (7 / 4 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (7 / 4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num [Real.rpow_two]
  have hnum : (x + h) ^ (s.re + 1) + x ^ (s.re + 1) ≤ 5 * x ^ (7 / 4 : ℝ) := by
    have hre1 : s.re + 1 = 7 / 4 := by rw [hre]; norm_num
    rw [hre1]
    have h1 : (x + h) ^ (7 / 4 : ℝ) ≤ 4 * x ^ (7 / 4 : ℝ) := by
      calc (x + h) ^ (7 / 4 : ℝ) ≤ (2 * x) ^ (7 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ (7 / 4 : ℝ) * x ^ (7 / 4 : ℝ) := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 4 * x ^ (7 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2pow (by positivity)
    linarith
  have hn1 : u / 4 ≤ ‖s‖ := by
    have hr : (3 / 4 : ℝ) ≤ ‖s‖ := hre ▸ Complex.re_le_norm s
    have hi : |t| ≤ ‖s‖ := by simpa only [him] using Complex.abs_im_le_norm s
    dsimp only [u]; linarith
  have hn2 : u / 2 ≤ ‖s + 1‖ := by
    have hr : (3 / 4 : ℝ) + 1 ≤ ‖s + 1‖ := by
      simpa only [add_re, hre, one_re] using Complex.re_le_norm (s + 1)
    have hi : |t| ≤ ‖s + 1‖ := by
      simpa only [add_im, him, one_im, add_zero] using Complex.abs_im_le_norm (s + 1)
    dsimp only [u]; linarith
  have hden : h * (u / 4) * (u / 2) ≤ h * ‖s‖ * ‖s + 1‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hn1 hh.le) hn2 (by positivity) (by positivity)
  have hdiv : x ^ (7 / 4 : ℝ) / h = x ^ (7 / 8 : ℝ) := by
    dsimp only [h]
    rw [← Real.rpow_sub hx0]; norm_num
  calc ‖GoldbachSmoothing.kernel x h s‖
      ≤ ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) :=
        GoldbachSmoothing.norm_kernel_le_tail hx0 hh
    _ ≤ (5 * x ^ (7 / 4 : ℝ)) / (h * (u / 4) * (u / 2)) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = 40 * (x ^ (7 / 4 : ℝ) / h) / u ^ 2 := by
        field_simp [hh.ne', hu.ne']; ring
    _ = 40 * x ^ (7 / 8 : ℝ) / u ^ 2 := by rw [hdiv]

private lemma norm_kernel_horizontal_le {x σ t : ℝ} (hx : 2 ≤ x)
    (hσlo : 3 / 4 ≤ σ) (hσhi : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      9 * x ^ 3 / (x ^ (7 / 8 : ℝ) * |t| ^ 2) := by
  let h : ℝ := x ^ (7 / 8 : ℝ)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hx0 _
  have ht0 : 0 < |t| := by linarith
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hh_le_x : h ≤ x := by
    calc h = x ^ (7 / 8 : ℝ) := rfl
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = x := Real.rpow_one x
  have hnum : (x + h) ^ (s.re + 1) + x ^ (s.re + 1) ≤ 9 * x ^ 3 := by
    have h1 : (x + h) ^ (s.re + 1) ≤ (2 * x) ^ (3 : ℝ) := by
      calc (x + h) ^ (s.re + 1) ≤ (2 * x) ^ (s.re + 1) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by rw [hre]; linarith)
        _ ≤ (2 * x) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hre]; linarith)
    have h2 : x ^ (s.re + 1) ≤ x ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hre]; linarith)
    have h3 : (2 * x) ^ (3 : ℝ) = 8 * x ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h4 : x ^ (3 : ℝ) = x ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h3] at h1
    rw [h4] at h2
    linarith
  have hn1 : |t| ≤ ‖s‖ := by simpa only [him] using Complex.abs_im_le_norm s
  have hn2 : |t| ≤ ‖s + 1‖ := by
    simpa only [add_im, him, one_im, add_zero] using Complex.abs_im_le_norm (s + 1)
  have hden : h * |t| ^ 2 ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn1 hh.le) hn2 ht0.le (by positivity)
  calc ‖GoldbachSmoothing.kernel x h s‖
      ≤ ((x + h) ^ (s.re + 1) + x ^ (s.re + 1)) / (h * ‖s‖ * ‖s + 1‖) :=
        GoldbachSmoothing.norm_kernel_le_tail hx0 hh
    _ ≤ (9 * x ^ 3) / (h * |t| ^ 2) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

private lemma left_vertical_integral_bound {F : ℂ → ℂ} {x B : ℝ}
    (hx2 : 2 ≤ x) (hB : 0 ≤ B)
    (hF_cont : Continuous (fun t : ℝ => F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
    (hF_bd : ∀ t : ℝ, ‖F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * (1 + |t|) ^ (1 / 1000 : ℝ))
    (T : ℝ) :
    ‖∫ t in (-T)..T, F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      40 * B * x ^ (7 / 8 : ℝ) * ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  let w : ℝ → ℝ := fun t => (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hw_int : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)
    simpa only [w, Real.norm_eq_abs] using h
  have hx0 : 0 < x := by linarith
  have hh : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
  let gL : ℝ → ℂ := fun t => F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hL_pt : ∀ t : ℝ, ‖gL t‖ ≤ 40 * B * x ^ (7 / 8 : ℝ) * w t := by
    intro t
    dsimp only [gL]
    rw [norm_mul]
    have h1 := hF_bd t
    have h2 := norm_kernel_three_quarters_le hx2 t
    set u : ℝ := 1 + |t|
    have hu1 : 1 ≤ u := by dsimp only [u]; linarith [abs_nonneg t]
    have hu0 : 0 < u := by linarith
    have hu_pow : u ^ (1 / 1000 : ℝ) / u ^ 2 ≤ w t := by
      dsimp only [w]
      have hdiv : u ^ (1 / 1000 : ℝ) / u ^ 2 = u ^ (-(1999 / 1000 : ℝ)) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu0]; norm_num
      rw [hdiv]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    calc ‖F (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (B * u ^ (1 / 1000 : ℝ)) * (40 * x ^ (7 / 8 : ℝ) / u ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 40 * B * x ^ (7 / 8 : ℝ) * (u ^ (1 / 1000 : ℝ) / u ^ 2) := by ring
      _ ≤ 40 * B * x ^ (7 / 8 : ℝ) * w t := mul_le_mul_of_nonneg_left hu_pow (by positivity)
  have hker_int : Integrable (fun t : ℝ =>
      GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    GoldbachSmoothing.kernel_verticalIntegrable hx0 hh (by norm_num)
  have hL_int : Integrable gL :=
    (hw_int.const_mul (40 * B * x ^ (7 / 8 : ℝ))).mono'
      (hF_cont.aestronglyMeasurable.mul hker_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall hL_pt)
  calc ‖∫ t in (-T)..T, gL t‖
      ≤ ∫ t in Set.uIoc (-T) T, ‖gL t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ t : ℝ, ‖gL t‖ := setIntegral_le_integral hL_int.norm (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫ t : ℝ, 40 * B * x ^ (7 / 8 : ℝ) * w t :=
        integral_mono hL_int.norm (hw_int.const_mul _) hL_pt
    _ = 40 * B * x ^ (7 / 8 : ℝ) * ∫ t : ℝ, w t := integral_const_mul _ _

private lemma horizontal_edges_tendsto_zero {F : ℂ → ℂ} {x B : ℝ}
    (hx2 : 2 ≤ x) (hB : 0 ≤ B)
    (hF_bd : ∀ (σ t : ℝ), 3 / 4 ≤ σ → σ ≤ 2 →
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * (1 + |t|) ^ (1 / 1000 : ℝ)) :
    let g : ℂ → ℂ := fun s => F s * GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) s
    Tendsto (fun T : ℝ =>
      Complex.I * ((∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * Complex.I)))) atTop (𝓝 0) := by
  intro g
  let h : ℝ := x ^ (7 / 8 : ℝ)
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hx0 _
  let M_H : ℝ := 50 * B * x ^ 3 / h
  have hzero : Tendsto (fun T : ℝ => M_H * T⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul M_H
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 < T := by linarith
  have hedge : ∀ (t₀ : ℝ), |t₀| = T →
      ‖∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤ (M_H / 2) * T⁻¹ := by
    intro t₀ ht₀
    have hpt : ∀ σ ∈ Set.uIoc (3 / 4 : ℝ) 2,
        ‖g ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤ 18 * B * x ^ 3 / h * T⁻¹ := by
      intro σ hσ
      rw [Set.uIoc_of_le (by norm_num)] at hσ
      dsimp only [g, h]
      rw [norm_mul]
      have h1 := hF_bd σ t₀ hσ.1.le hσ.2
      have h2 := norm_kernel_horizontal_le hx2 hσ.1.le hσ.2 (by linarith)
      rw [ht₀] at h1 h2
      have h1T : (1 + T) ^ (1 / 1000 : ℝ) / T ^ 2 ≤ 2 * T⁻¹ := by
        have hle2T : (1 + T) ^ (1 / 1000 : ℝ) ≤ 2 * T := by
          calc (1 + T) ^ (1 / 1000 : ℝ) ≤ (2 * T) ^ (1 / 1000 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
            _ ≤ (2 * T) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 2 * T := Real.rpow_one _
        calc (1 + T) ^ (1 / 1000 : ℝ) / T ^ 2 ≤ (2 * T) / T ^ 2 :=
              div_le_div_of_nonneg_right hle2T (sq_nonneg T)
          _ = 2 * T⁻¹ := by field_simp [hT0.ne']
      calc ‖F ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ *
            ‖GoldbachSmoothing.kernel x (x ^ (7 / 8 : ℝ)) ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖
          ≤ (B * (1 + T) ^ (1 / 1000 : ℝ)) * (9 * x ^ 3 / (x ^ (7 / 8 : ℝ) * T ^ 2)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (9 * B * x ^ 3 / x ^ (7 / 8 : ℝ)) * ((1 + T) ^ (1 / 1000 : ℝ) / T ^ 2) := by ring
        _ ≤ (9 * B * x ^ 3 / x ^ (7 / 8 : ℝ)) * (2 * T⁻¹) :=
            mul_le_mul_of_nonneg_left h1T (by positivity)
        _ = 18 * B * x ^ 3 / x ^ (7 / 8 : ℝ) * T⁻¹ := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show (2 : ℝ) - 3 / 4 = 5 / 4 by norm_num, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4)] at hint
    dsimp only [M_H]
    have hpos : 0 ≤ B * x ^ 3 / h * T⁻¹ := by positivity
    calc ‖∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖
        ≤ 18 * B * x ^ 3 / h * T⁻¹ * (5 / 4) := hint
      _ = (45 / 2) * (B * x ^ 3 / h * T⁻¹) := by ring
      _ ≤ 25 * (B * x ^ 3 / h * T⁻¹) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = (50 * B * x ^ 3 / h / 2) * T⁻¹ := by ring
  rw [norm_mul, Complex.norm_I, one_mul]
  have hbot := hedge (-T) (by rw [abs_neg, abs_of_pos hT0])
  have htop := hedge T (abs_of_pos hT0)
  calc ‖(∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
          (∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * Complex.I))‖
      ≤ ‖∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ +
          ‖∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ (M_H / 2) * T⁻¹ + (M_H / 2) * T⁻¹ := add_le_add hbot htop
    _ = M_H * T⁻¹ := by ring

/-- Main GRH power-saving character sum estimate for `z ^ Ω(n) * χ(n)` uniformly in `‖z‖ ≤ 1`,
`q`, `χ ≠ 1 mod q`, and `X ≥ 2`. -/
theorem norm_sum_cpow_cardFactors_mul_char_le (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ), ‖z‖ ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (X : ℕ), 2 ≤ X →
        ‖∑ n ∈ Finset.Icc 1 X, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C * (X : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨K, hK, hAnalytic⟩ := norm_analyticL_le hGRH
  let w : ℝ → ℝ := fun t => (1 + |t|) ^ (-(3 / 2 : ℝ))
  let I_w : ℝ := ∫ t : ℝ, w t
  have hIw_nn : 0 ≤ I_w := integral_nonneg fun t => by dsimp only [w]; positivity
  let C : ℝ := (1 / (2 * Real.pi)) * (40 * K * I_w) + 1
  refine ⟨C, by dsimp only [C]; positivity, fun z hz q _ χ hχ X hX => ?_⟩
  let x : ℝ := (X : ℝ)
  have hx2 : 2 ≤ x := by dsimp only [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  let h : ℝ := x ^ (7 / 8 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos hx0 _
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos_of_neZero
  have hq_pow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  let B : ℝ := K * (q : ℝ) ^ (1 / 1000 : ℝ)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  -- Absolute convergence of `LSeries (coeffZ z χ)` at `σ = 2`
  have hAbs : Summable (fun n : ℕ => ‖LSeries.term (coeffZ z χ) (2 : ℂ) n‖) := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))
    refine hnat.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show (2 : ℂ).re = 2 by norm_num, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (norm_coeffZ_le_one hz χ n)
  have hsmooth := GoldbachSmoothing.cutoff_tsum_eq_vertical (coeffZ z χ) (coeffZ_zero z χ)
    hx0 hh (by norm_num : (0 : ℝ) < 2) hAbs
  simp only [Complex.ofReal_ofNat] at hsmooth
  let g : ℂ → ℂ := fun s => analyticL z χ s * GoldbachSmoothing.kernel x h s
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 2 / 3 < s.re} := by
    refine (differentiableOn_analyticL hz χ hχ hGRH).mul ?_
    intro s hs
    have hpos : 0 < s.re := by change 2 / 3 < s.re at hs; linarith
    exact (GoldbachSmoothing.kernel_analytic hx0 hh s hpos).differentiableAt.differentiableWithinAt
  have hg_eq2 : ∀ t : ℝ,
      LSeries (coeffZ z χ) ((2 : ℂ) + (t : ℂ) * Complex.I) *
          GoldbachSmoothing.kernel x h ((2 : ℂ) + (t : ℂ) * Complex.I) =
        g ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    dsimp only [g]
    rw [analyticL_eq_LSeries hz χ hχ hGRH (by simp)]
  have hf_int : Integrable (fun t : ℝ => g ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have h1 := GoldbachSmoothing.integrable_LSeries_mul_kernel (coeffZ z χ) hx0 hh
      (by norm_num : (0 : ℝ) < 2) hAbs
    simp only [Complex.ofReal_ofNat] at h1
    exact h1.congr (Filter.Eventually.of_forall hg_eq2)
  let L_int : ℝ → ℂ := fun T => ∫ t in (-T)..T, g (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let H_int : ℝ → ℂ := fun T =>
    Complex.I * ((∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
      (∫ σ in (3 / 4 : ℝ)..2, g ((σ : ℂ) + (T : ℂ) * Complex.I)))
  have hrect : ∀ᶠ T : ℝ in atTop,
      (∫ t in (-T)..T, g ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        L_int T + (2 * Real.pi) • ((0 : ℂ) - (0 : ℂ)) + H_int T := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    have hsub : (Set.Icc (3 / 4 : ℝ) 2 ×ℂ Set.Icc (-T) T) ⊆ {s : ℂ | 2 / 3 < s.re} := by
      intro s hs
      have := (Complex.mem_reProdIm.mp hs).1.1
      change 2 / 3 < s.re; linarith
    have hsub_oo : (Set.Ioo (min (3 / 4 : ℝ) 2) (max (3 / 4 : ℝ) 2) ×ℂ
        Set.Ioo (min (-T) T) (max (-T) T)) \ (∅ : Set ℂ) ⊆ {s : ℂ | 2 / 3 < s.re} := by
      intro s hs
      have hre := (Complex.mem_reProdIm.mp hs.1).1.1
      rw [min_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 2)] at hre
      change 2 / 3 < s.re; linarith
    have hopen : IsOpen {s : ℂ | 2 / 3 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hzero : Goldbach.rectBoundaryIntegral g (3 / 4) 2 (-T) T = 0 := by
      simpa only [Goldbach.rectBoundaryIntegral, smul_eq_mul] using
        Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
          g (⟨3 / 4, -T⟩ : ℂ) (⟨2, T⟩ : ℂ) (∅ : Set ℂ) Set.countable_empty
          (hg_diff.continuousOn.mono (by
            rwa [Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 2),
              Set.uIcc_of_le (by linarith : -T ≤ T)]))
          (fun s hs => hg_diff.differentiableAt (hopen.mem_nhds (hsub_oo hs)))
    have hsolve := Goldbach.right_vertical_integral_of_rect (R := 0) (by simpa using hzero)
    simpa only [Complex.ofReal_ofNat, L_int, H_int, sub_self, smul_zero, mul_zero, add_zero] using hsolve
  let Lbound : ℝ := 40 * B * x ^ (7 / 8 : ℝ) * I_w
  have hF_cont : Continuous (fun t : ℝ => analyticL z χ (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    (differentiableOn_analyticL hz χ hχ hGRH).continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun t => by change 2 / 3 < (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re; simp; norm_num)
  have hL_bd : ∀ᶠ T : ℝ in atTop, ‖L_int T‖ ≤ Lbound :=
    Filter.Eventually.of_forall fun T =>
      left_vertical_integral_bound hx2 hB_nn hF_cont
        (fun t => hAnalytic z hz q χ hχ (3 / 4) t (le_refl _) (by norm_num)) T
  have hH_tendsto : Tendsto H_int atTop (𝓝 0) :=
    horizontal_edges_tendsto_zero hx2 hB_nn (fun σ t hlo hhi => hAnalytic z hz q χ hχ σ t hlo hhi)
  have hcontour := Goldbach.vertical_contour_error_le
    (l := (atTop : Filter ℝ)) hf_int tendsto_neg_atTop_atBot tendsto_id
    (L := L_int) (Z := fun _ => (0 : ℂ)) (H := H_int) (main := (0 : ℂ))
    (Lbound := Lbound) (Zbound := 0)
    hH_tendsto hrect hL_bd (Filter.Eventually.of_forall fun _ => by simp)
  rw [sub_zero, add_zero] at hcontour
  have hsmooth_norm : ‖∑' n, coeffZ z χ n * GoldbachSmoothing.cutoff x h n‖ ≤
      (1 / (2 * Real.pi)) * Lbound := by
    rw [hsmooth]
    have hint_eq : (∫ t : ℝ, LSeries (coeffZ z χ) ((2 : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, g ((2 : ℂ) + (t : ℂ) * Complex.I) := integral_congr_ae (ae_of_all _ hg_eq2)
    simpa only [hint_eq] using hcontour
  have hdiff := GoldbachSmoothing.norm_cutoff_sub_sharp (coeffZ z χ) X hh zero_le_one
    (fun n _ => norm_coeffZ_le_one hz χ n)
  rw [mul_one] at hdiff
  have hsum_eq : ∑ n ∈ Finset.range (X + 1), coeffZ z χ n =
      ∑ n ∈ Finset.Icc 1 X, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos X), coeffZ_zero, zero_add]
    have hset : Finset.Ico 1 (X + 1) = Finset.Icc 1 X := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [coeffZ, hn0]
  rw [hsum_eq] at hdiff
  calc ‖∑ n ∈ Finset.Icc 1 X, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖
      = ‖(∑' n, coeffZ z χ n * GoldbachSmoothing.cutoff x h n) -
          ((∑' n, coeffZ z χ n * GoldbachSmoothing.cutoff x h n) -
            ∑ n ∈ Finset.Icc 1 X, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q))‖ := by ring_nf
    _ ≤ ‖∑' n, coeffZ z χ n * GoldbachSmoothing.cutoff x h n‖ +
          ‖(∑' n, coeffZ z χ n * GoldbachSmoothing.cutoff x h n) -
            ∑ n ∈ Finset.Icc 1 X, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ := norm_sub_le _ _
    _ ≤ (1 / (2 * Real.pi)) * Lbound + h := add_le_add hsmooth_norm hdiff
    _ ≤ (1 / (2 * Real.pi)) * (40 * B * x ^ (7 / 8 : ℝ) * I_w) +
          x ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by
        dsimp only [Lbound, h]
        exact add_le_add le_rfl (le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hq_pow_ge1)
    _ = C * x ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by dsimp only [C, B]; ring

/-- Interval version of `norm_sum_cpow_cardFactors_mul_char_le` on `Finset.Ioc A B` (`B ≥ 2`). -/
theorem norm_sum_Ioc_cpow_cardFactors_mul_char_le (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ), ‖z‖ ≤ 1 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd⟩ := norm_sum_cpow_cardFactors_mul_char_le hGRH
  refine ⟨2 * C₁ + 1, by positivity, fun z hz q _ χ hχ A B hAB hB => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_of_lt q.pos_of_neZero) (by norm_num)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) ^ (7 / 8 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ B)) (by norm_num)
  have hsplit : ∑ n ∈ Finset.Ioc A B, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q) =
      (∑ n ∈ Finset.Icc 1 B, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)) -
      (∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)) := by
    have hunion : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [hsplit]
  have h1 := hbd z hz q χ hχ B hB
  have h2 : ‖∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
      (C₁ + 1) * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by
    by_cases hA2 : 2 ≤ A
    · have hA := hbd z hz q χ hχ A hA2
      have hAB_pow : (A : ℝ) ^ (7 / 8 : ℝ) ≤ (B : ℝ) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg A) (by exact_mod_cast hAB) (by norm_num)
      calc ‖∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖
          ≤ C₁ * (A : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := hA
        _ ≤ C₁ * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by
            gcongr
        _ ≤ (C₁ + 1) * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ (B : ℝ) ^ (7 / 8 : ℝ) by positivity)
              (show (0 : ℝ) ≤ (q : ℝ) ^ (1 / 1000 : ℝ) by positivity)]
    · have hA1 : A ≤ 1 := by omega
      have hcard : (Finset.Icc 1 A).card ≤ 1 := by simp; omega
      have htriv : ‖∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤ 1 := by
        calc ‖∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖
            ≤ ∑ n ∈ Finset.Icc 1 A, ‖z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 A, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
              simpa [coeffZ, hn0] using norm_coeffZ_le_one hz χ n
          _ = ((Finset.Icc 1 A).card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast hcard
      have hprod1 : (1 : ℝ) ≤ (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) :=
        one_le_mul_of_one_le_of_one_le hB1 hq1
      nlinarith
  calc ‖(∑ n ∈ Finset.Icc 1 B, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)) -
          (∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q))‖
      ≤ ‖∑ n ∈ Finset.Icc 1 B, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ +
          ‖∑ n ∈ Finset.Icc 1 A, z ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ := norm_sub_le _ _
    _ ≤ C₁ * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) +
          (C₁ + 1) * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := add_le_add h1 h2
    _ = (2 * C₁ + 1) * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ) := by ring

/-- Discrete Abel summation for complex-valued sequences weighted by a monotone real function `w`. -/
lemma norm_sum_Ioc_mul_monotone_le {f : ℕ → ℂ} {w : ℕ → ℝ} {A B : ℕ} {M W : ℝ}
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hAB : A ≤ B)
    (hw_nn : ∀ n ∈ Finset.Ioc A B, 0 ≤ w n)
    (hw_le : ∀ n ∈ Finset.Ioc A B, w n ≤ W)
    (hw_mono : ∀ n, A < n → n < B → w n ≤ w (n + 1))
    (hS : ∀ k, A ≤ k → k ≤ B → ‖∑ n ∈ Finset.Ioc A k, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc A B, (w n : ℂ) * f n‖ ≤ 2 * W * M := by
  by_cases hEq : A = B
  · subst hEq; simp; positivity
  have hAltB : A < B := lt_of_le_of_ne hAB hEq
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc A k, f n
  have hS_step : ∀ n ∈ Finset.Ioc A B, f n = S n - S (n - 1) := by
    intro n hn
    have hnA : A < n := (Finset.mem_Ioc.mp hn).1
    have hset : Finset.Ioc A n = insert n (Finset.Ioc A (n - 1)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Ioc A (n - 1) := by simp; omega
    dsimp only [S]
    rw [hset, Finset.sum_insert hnot]
    ring
  have hident : ∑ n ∈ Finset.Ioc A B, (w n : ℂ) * f n =
      (w B : ℂ) * S B - ∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n := by
    have hSA : S A = 0 := by simp [S]
    have hlhs : ∑ n ∈ Finset.Ioc A B, (w n : ℂ) * f n =
        (∑ n ∈ Finset.Ioc A B, (w n : ℂ) * S n) -
        ∑ n ∈ Finset.Ioc A B, (w n : ℂ) * S (n - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hS_step n hn]; ring
    have hshift : ∑ n ∈ Finset.Ioc A B, (w n : ℂ) * S (n - 1) =
        ∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) : ℂ) * S n := by
      have h1 : Finset.Ioc A B = insert (A + 1) (Finset.Ioc (A + 1) B) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : A + 1 ∉ Finset.Ioc (A + 1) B := by simp
      rw [h1, Finset.sum_insert hnot, show A + 1 - 1 = A by omega, hSA, mul_zero, zero_add]
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Ioc] at hm ⊢; omega
      · intro n hn; have := (Finset.mem_Ioc.mp hn).1; rw [show n - 1 + 1 = n by omega]
    have hsplitB : ∑ n ∈ Finset.Ioc A B, (w n : ℂ) * S n =
        (w B : ℂ) * S B + ∑ n ∈ Finset.Ioc A (B - 1), (w n : ℂ) * S n := by
      have h1 : Finset.Ioc A B = insert B (Finset.Ioc A (B - 1)) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : B ∉ Finset.Ioc A (B - 1) := by simp; omega
      rw [h1, Finset.sum_insert hnot]
    rw [hlhs, hshift, hsplitB]
    have hsub : (∑ n ∈ Finset.Ioc A (B - 1), (w n : ℂ) * S n) -
        (∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) : ℂ) * S n) =
        -(∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    linear_combination hsub
  rw [hident]
  have hBmem : B ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨hAltB, le_refl B⟩
  have hterm1 : ‖(w B : ℂ) * S B‖ ≤ W * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn B hBmem)]
    exact mul_le_mul (hw_le B hBmem) (hS B hAB (le_refl B)) (norm_nonneg _) hW
  have htel : ∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) - w n) ≤ W := by
    have hsum_gen : ∀ k : ℕ, A < k → ∑ n ∈ Finset.Ioc A (k - 1), (w (n + 1) - w n) = w k - w (A + 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hAm : A = m
        · subst hAm; rw [Nat.add_sub_cancel, Finset.Ioc_self, Finset.sum_empty, sub_self]
        · have hAm_lt : A < m := by omega
          have hset : Finset.Ioc A m = insert m (Finset.Ioc A (m - 1)) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : m ∉ Finset.Ioc A (m - 1) := by simp; omega
          rw [Nat.add_sub_cancel, hset, Finset.sum_insert hnot, ih hAm_lt]
          ring
    rw [hsum_gen B hAltB]
    have hA1mem : A + 1 ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    linarith [hw_le B hBmem, hw_nn (A + 1) hA1mem]
  have hterm2 : ‖∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖ ≤ W * M := by
    calc ‖∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖
        ≤ ∑ n ∈ Finset.Ioc A (B - 1), ‖((w (n + 1) - w n : ℝ) : ℂ) * S n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) - w n) * M := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : A < n := (Finset.mem_Ioc.mp hn).1
          have hn2 : n < B := by have := (Finset.mem_Ioc.mp hn).2; omega
          have hdiff_nn : 0 ≤ w (n + 1) - w n := sub_nonneg.mpr (hw_mono n hn1 hn2)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hS n hn1.le hn2.le) hdiff_nn
      _ = (∑ n ∈ Finset.Ioc A (B - 1), (w (n + 1) - w n)) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ W * M := mul_le_mul_of_nonneg_right htel hM
  calc ‖(w B : ℂ) * S B - ∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖
      ≤ ‖(w B : ℂ) * S B‖ + ‖∑ n ∈ Finset.Ioc A (B - 1), ((w (n + 1) - w n : ℝ) : ℂ) * S n‖ :=
        norm_sub_le _ _
    _ ≤ W * M + W * M := add_le_add hterm1 hterm2
    _ = 2 * W * M := by ring

end

end KcOmegaTargetModmV2.DirichletPowGrh

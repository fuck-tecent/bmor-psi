import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Conjectures.Goldbach.GrhProgressionError

/-!
# Logarithm of Non-Principal Dirichlet L-Functions under GRH (`LogLBounds`)

For any non-principal Dirichlet character `χ ≠ 1 mod q`, constructs a holomorphic logarithm
`logL χ s` on `{s : ℂ | 1/2 < s.re}` under GRH (`Goldbach.GRH`), proves it matches the prime
logarithm sum on `{1 < s.re}`, bounds it on `{5/8 ≤ s.re ≤ 2}` via horizontal integration of
`Goldbach.norm_logDeriv_regularizedL_le`, and applies Hadamard's three-circles theorem to obtain
the Lindelöf-type bound `‖logL χ (σ + t * I)‖ ≤ (1/1000) * log (2 * q * (4 + |t|)) + C_ε`
uniformly for `σ ∈ [3/4, 2]` and `t : ℝ`.
-/

namespace KcOmegaTargetModmV2.LogLBounds

open Complex Real Filter Finset Topology Metric MeasureTheory
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Elementary prime-sum and p-series bounds -/

lemma norm_log_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)‖ ≤ 2 * ‖w‖ := by
  have h1 : ‖-w‖ ≤ 1 / 2 := by simpa using hw
  have h := Complex.norm_log_one_add_le (z := -w) (by linarith)
  rw [show (1 : ℂ) + -w = 1 - w by ring, norm_neg] at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖w‖ := by linarith
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have hsq : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ := by
    have h2 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    nlinarith [norm_nonneg w]
  linarith

/-- Elementary MVT comparison: for `α > 0` and `k ≥ 1`,
`(k + 1)^(-(1 + α)) ≤ (k^(-α) - (k + 1)^(-α)) / α`. -/
lemma rpow_neg_one_add_le_diff {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ (((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) / α) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  let f : ℝ → ℝ := fun x => -(x ^ (-α)) / α
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt f (x ^ (-(1 + α))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have h2 : HasDerivAt f (-((-α) * x ^ (-α - 1)) / α) x := (h1.neg).div_const α
    convert h2 using 1
    have hexp : -α - 1 = -(1 + α) := by ring
    rw [hexp]
    field_simp [hα.ne']
  have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-(1 + α))) hlt hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc_pos : 0 < c := lt_of_lt_of_le hk_pos hc.1.le
  have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hsub1, div_one] at hmv
  have hmono : ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ c ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hdiff : f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) =
      ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) / α := by
    dsimp only [f]; ring
  linarith [hmv, hmono, hdiff]

/-- Bound `∑' n : ℕ, (if n = 0 then 0 else (n : ℝ)^(-(1 + α))) ≤ 1 + 1 / α` for `α > 0`. -/
lemma tsum_nat_rpow_neg_le {α : ℝ} (hα : 0 < α) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + α))
    exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs; positivity; exact le_rfl)
  refine hsum.tsum_le_of_sum_range_le ?_
  intro N
  rcases N with _ | _ | M
  · simp; positivity
  · simp; positivity
  · have hpart : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.range (m + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) ≤
          1 + (1 - (m : ℝ) ^ (-α)) / α := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
      | succ k hk ih =>
        rw [Finset.sum_range_succ]
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        rw [ite_eq_right hne]
        have hstep := rpow_neg_one_add_le_diff hα hk
        have hcomb : (1 - (k : ℝ) ^ (-α)) / α + ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) / α =
            (1 - ((k + 1 : ℕ) : ℝ) ^ (-α)) / α := by ring
        linarith
    have h1 := hpart (M + 1) (Nat.succ_pos M)
    have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-α) / α := by positivity
    have h2 : (1 - ((M + 1 : ℕ) : ℝ) ^ (-α)) / α ≤ 1 / α := by
      rw [sub_div]; linarith
    linarith

/-- Elementary prime sum bound `∑' p : Nat.Primes, (p : ℝ)^(-(1 + α)) ≤ Real.log (1 + 1 / α)`. -/
lemma tsum_primes_rpow_neg_le {α : ℝ} (hα : 0 < α) :
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(1 + α)) ≤ Real.log (1 + 1 / α) := by
  let g : ℕ →*₀ ℝ :=
    { toFun := fun n => if n = 0 then 0 else (n : ℝ) ^ (-(1 + α))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · simp [ha]
        · by_cases hb : b = 0
          · simp [hb]
          · simp only [mul_eq_zero, ha, hb, or_self, ite_false, Nat.cast_mul]
            exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b) }
  have hg_sum : Summable (fun n : ℕ => ‖g n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + α))
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    change ‖if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))‖ ≤ (n : ℝ) ^ (-(1 + α))
    split_ifs
    · rw [norm_zero]; positivity
    · rw [Real.norm_of_nonneg (by positivity)]
  have heuler : HasProd (fun p : Nat.Primes => (1 - g (p : ℕ))⁻¹) (∑' n : ℕ, g n) :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd hg_sum
  have htsum_g : ∑' n : ℕ, g n ≤ 1 + 1 / α := tsum_nat_rpow_neg_le hα
  refine Real.tsum_le_of_sum_le (fun _ => by positivity) ?_
  intro S
  have hg_eq : ∀ p : Nat.Primes, g (p : ℕ) = ((p : ℕ) : ℝ) ^ (-(1 + α)) := fun p =>
    ite_eq_right p.prop.ne_zero
  have h1 : Real.exp (∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-(1 + α))) ≤
      ∏ p ∈ S, (1 - g (p : ℕ))⁻¹ := by
    have hstep : ∀ p : Nat.Primes, Real.exp (((p : ℕ) : ℝ) ^ (-(1 + α))) ≤ (1 - g (p : ℕ))⁻¹ := by
      intro p
      rw [hg_eq p]
      set x : ℝ := ((p : ℕ) : ℝ) ^ (-(1 + α))
      have hx_lt1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast p.prop.one_lt) (by linarith)
      have hsub_pos : 0 < 1 - x := by linarith
      have hexp_ge : 1 - x ≤ Real.exp (-x) := by
        have := Real.add_one_le_exp (-x); linarith
      rw [Real.exp_neg] at hexp_ge
      exact (le_inv_comm₀ hsub_pos (Real.exp_pos x)).mp hexp_ge
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Real.exp_add, Finset.prod_insert ha]
      exact mul_le_mul (hstep a) ih (Real.exp_pos _).le (le_trans (Real.exp_pos _).le (hstep a))
  have h2 : ∏ p ∈ S, (1 - g (p : ℕ))⁻¹ ≤ ∑' n : ℕ, g n := by
    have hge1 : ∀ p : Nat.Primes, 1 ≤ (1 - g (p : ℕ))⁻¹ := by
      intro p
      rw [hg_eq p]
      have hx_pos : 0 < ((p : ℕ) : ℝ) ^ (-(1 + α)) :=
        Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _
      have hx_lt1 : ((p : ℕ) : ℝ) ^ (-(1 + α)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast p.prop.one_lt) (by linarith)
      exact (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hlim : Tendsto (fun t : Finset Nat.Primes => ∏ p ∈ t, (1 - g (p : ℕ))⁻¹)
        atTop (nhds (∑' n : ℕ, g n)) := heuler
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop S] with T hST
    rw [← Finset.prod_sdiff hST]
    have htail : 1 ≤ ∏ p ∈ T \ S, (1 - g (p : ℕ))⁻¹ := by
      induction (T \ S) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hge1 a) ih
    have hS_nn : 0 ≤ ∏ p ∈ S, (1 - g (p : ℕ))⁻¹ :=
      Finset.prod_nonneg fun p _ => le_trans zero_le_one (hge1 p)
    nlinarith
  have h3 : Real.exp (∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α :=
    h1.trans (h2.trans htsum_g)
  exact (Real.le_log_iff_exp_le (by positivity)).mpr h3

/-! ### 2. Prime logarithm sum and holomorphic `logL` for `χ ≠ 1` -/

/-- Prime logarithm sum for `χ` on `{Re s > 1}`. -/
def primeLogSum {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))

lemma norm_char_prime_cpow_le {q : ℕ} (χ : DirichletCharacter ℂ q) (p : Nat.Primes) (s : ℂ) :
    ‖χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := by
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) (χ.norm_le_one _)

lemma summable_primeLogSum {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))) := by
  have hdom : Summable (fun p : Nat.Primes => (2 : ℝ) * ((p : ℕ) : ℝ) ^ (-s.re)) := by
    have hnat : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-s.re)) :=
      ((Real.summable_nat_rpow_inv.mpr hs).congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 2
    exact hnat.subtype _
  refine Summable.of_norm_bounded hdom fun p => ?_
  rw [norm_neg]
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hle_half : ((p : ℕ) : ℝ) ^ (-s.re) ≤ 1 / 2 := by
    calc ((p : ℕ) : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have h1 := norm_char_prime_cpow_le χ p s
  exact (norm_log_one_sub_le (h1.trans hle_half)).trans (by linarith)

lemma norm_primeLogSum_le_of_one_add_le_re {q : ℕ} (χ : DirichletCharacter ℂ q)
    {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 1 + α ≤ s.re) :
    ‖primeLogSum χ s‖ ≤ 2 * Real.log (1 + 1 / α) := by
  have hs1 : 1 < s.re := by linarith
  have hsum := summable_primeLogSum χ hs1
  have hp_sum : Summable (fun p : Nat.Primes => (2 : ℝ) * ((p : ℕ) : ℝ) ^ (-(1 + α))) := by
    have hnat : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-(1 + α))) :=
      ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + α)).congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 2
    exact hnat.subtype _
  have hpt : ∀ p : Nat.Primes,
      ‖-Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))‖ ≤
        2 * ((p : ℕ) : ℝ) ^ (-(1 + α)) := by
    intro p
    rw [norm_neg]
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hle_exp : ((p : ℕ) : ℝ) ^ (-s.re) ≤ ((p : ℕ) : ℝ) ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hle_half : ((p : ℕ) : ℝ) ^ (-(1 + α)) ≤ 1 / 2 := by
      calc ((p : ℕ) : ℝ) ^ (-(1 + α)) ≤ (2 : ℝ) ^ (-(1 + α)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have h1 := norm_char_prime_cpow_le χ p s
    exact (norm_log_one_sub_le (h1.trans (hle_exp.trans hle_half))).trans (by linarith)
  calc ‖primeLogSum χ s‖
      ≤ ∑' p : Nat.Primes, ‖-Complex.log (1 - χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' p : Nat.Primes, 2 * ((p : ℕ) : ℝ) ^ (-(1 + α)) :=
        Summable.tsum_le_tsum hpt hsum.norm hp_sum
    _ = 2 * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(1 + α)) := tsum_mul_left
    _ ≤ 2 * Real.log (1 + 1 / α) := mul_le_mul_of_nonneg_left (tsum_primes_rpow_neg_le hα) (by norm_num)

lemma exp_primeLogSum_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (primeLogSum χ s) = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact DirichletCharacter.LSeries_eulerProduct_exp_log χ hs

/-- Holomorphic logarithm of `L(s, χ)` for `χ ≠ 1` on `{Re s > 1/2}` under GRH. -/
def logL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  primeLogSum χ 2 + Complex.wedgeIntegral 2 s (logDeriv (DirichletCharacter.LFunction χ))

private lemma seg2_re_gt_half {s : ℂ} (hs : 1 / 2 < s.re) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 2 < (2 + (t : ℂ) * (s - 2)).re := by
  simp only [add_re, ofReal_re, mul_re, sub_re, ofReal_im, zero_mul, sub_zero,
    show (2 : ℂ).re = 2 by norm_num]
  by_cases ht : t = 0
  · subst ht; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith [mul_pos htpos (sub_pos.mpr hs), mul_nonneg (sub_nonneg.mpr ht1) (show (0 : ℝ) ≤ 3 / 2 by norm_num)]

lemma LFunction_ne_zero_of_grh {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : Goldbach.GRH) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  have hreg : Goldbach.regularizedL χ s = 0 := by
    simpa only [Goldbach.regularizedL, hχ, ite_false] using hz
  have hre := Goldbach.regularizedL_zero_line χ hGRH (by linarith) hreg
  linarith

lemma differentiableOn_logDeriv_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : Goldbach.GRH) :
    DifferentiableOn ℂ (logDeriv (DirichletCharacter.LFunction χ)) {w : ℂ | 1 / 2 < w.re} := by
  intro w hw
  have hF : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hne : DirichletCharacter.LFunction χ w ≠ 0 := LFunction_ne_zero_of_grh χ hχ hGRH hw
  exact ((hF.analyticAt w).deriv.div (hF.analyticAt w) hne).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_comp_real {g : ℂ → ℂ} {γ : ℝ → ℂ} {g' γ' : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hg : HasDerivAt g g' (γ t)) :
    HasDerivAt (fun u : ℝ => g (γ u)) (g' * γ') t := by
  have h := (hg.hasFDerivAt.restrictScalars ℝ).comp t hγ.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.real_smul, smul_eq_mul]
  ring

private lemma hasDerivAt_wedgeIntegral_halfPlane (f : ℂ → ℂ)
    (hd_f : DifferentiableOn ℂ f {w : ℂ | 1 / 2 < w.re}) {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    HasDerivAt (fun s : ℂ => Complex.wedgeIntegral 2 s f) (f s₀) s₀ := by
  let R₀ : ℝ := max 2 s₀.re + (s₀.im ^ 2 + 1) / (s₀.re - 1 / 2)
  let c : ℂ := (R₀ : ℂ)
  let r : ℝ := R₀ - 1 / 2
  have hR₀_ge2 : 2 ≤ R₀ := by
    dsimp only [R₀]
    have h1 : (2 : ℝ) ≤ max 2 s₀.re := le_max_left _ _
    have h2 : 0 ≤ (s₀.im ^ 2 + 1) / (s₀.re - 1 / 2) := div_nonneg (by positivity) (by linarith)
    linarith
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hball_sub : Metric.ball c r ⊆ {w : ℂ | 1 / 2 < w.re} := by
    intro w hw
    have hdist : ‖w - c‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hre : c.re - w.re ≤ ‖w - c‖ := by
      calc c.re - w.re = (c - w).re := by simp
        _ ≤ ‖c - w‖ := Complex.re_le_norm _
        _ = ‖w - c‖ := norm_sub_rev c w
    have hcre : c.re = R₀ := by simp [c]
    change 1 / 2 < w.re
    dsimp only [r] at hdist
    linarith
  have hs₀_mem : s₀ ∈ Metric.ball c r := by
    rw [Metric.mem_ball, Complex.dist_eq_re_im]
    have hcre : c.re = R₀ := by simp [c]
    have hcim : c.im = 0 := by simp [c]
    rw [hcre, hcim, sub_zero]
    rw [Real.sqrt_lt' hr_pos]
    have hR₀_ge_s : s₀.re + (s₀.im ^ 2 + 1) / (s₀.re - 1 / 2) ≤ R₀ := by
      dsimp only [R₀]; linarith [le_max_right (2 : ℝ) s₀.re]
    have hprod : s₀.im ^ 2 + 1 ≤ (R₀ - s₀.re) * (s₀.re - 1 / 2) := by
      have h1 : (s₀.im ^ 2 + 1) / (s₀.re - 1 / 2) ≤ R₀ - s₀.re := by linarith
      exact (div_le_iff₀ (by linarith : 0 < s₀.re - 1 / 2)).mp h1
    have hdiff_eq : r ^ 2 - (s₀.re - R₀) ^ 2 = (2 * R₀ - s₀.re - 1 / 2) * (s₀.re - 1 / 2) := by
      dsimp only [r]; ring
    have h2R : R₀ - s₀.re ≤ 2 * R₀ - s₀.re - 1 / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2R (by linarith : 0 ≤ s₀.re - 1 / 2)]
  have hcons : Complex.IsConservativeOn f (Metric.ball c r) :=
    (hd_f.mono hball_sub).isConservativeOn
  have hd_c : HasDerivAt (fun w : ℂ => Complex.wedgeIntegral c w f) (f s₀) s₀ :=
    hcons.hasDerivAt_wedgeIntegral (hd_f.continuousOn.mono hball_sub) hs₀_mem
  -- On `Metric.ball c r`, `wedgeIntegral 2 w f` differs from `wedgeIntegral c w f` by a constant
  let C₀ : ℂ := ∫ x : ℝ in (2 : ℝ)..R₀, f ((x : ℂ) + (0 : ℝ) * Complex.I)
  have hev : (fun w : ℂ => Complex.wedgeIntegral 2 w f) =ᶠ[𝓝 s₀]
      fun w : ℂ => C₀ + Complex.wedgeIntegral c w f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hs₀_mem] with w hw
    have hwre : 1 / 2 < w.re := hball_sub hw
    have hint1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (0 : ℝ) * Complex.I)) volume 2 R₀ := by
      refine (hd_f.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn ?_).intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le hR₀_ge2] at hx
      change 1 / 2 < ((x : ℂ) + (0 : ℝ) * Complex.I).re; simp; linarith [hx.1]
    have hint2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (0 : ℝ) * Complex.I)) volume R₀ w.re := by
      refine (hd_f.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn ?_).intervalIntegrable
      intro x hx
      have hlo : min R₀ w.re ≤ x := (Set.mem_uIcc.mp hx).elim (fun h => min_le_of_left_le h.1)
        (fun h => min_le_of_right_le h.1)
      have hmin : 1 / 2 < min R₀ w.re := lt_min (by linarith) hwre
      change 1 / 2 < ((x : ℂ) + (0 : ℝ) * Complex.I).re; simp; linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    unfold Complex.wedgeIntegral
    have h2re : (2 : ℂ).re = 2 := by norm_num
    have h2im : (2 : ℂ).im = 0 := by norm_num
    have hcre : c.re = R₀ := by simp [c]
    have hcim : c.im = 0 := by simp [c]
    rw [h2re, h2im, hcre, hcim]
    dsimp only [C₀]
    rw [← hadj]
    ring
  have hadd := (hasDerivAt_const s₀ C₀).fun_add hd_c
  rw [zero_add] at hadd
  exact hadd.congr_of_eventuallyEq hev

lemma hasDerivAt_logL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : Goldbach.GRH) {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    HasDerivAt (logL χ) (logDeriv (DirichletCharacter.LFunction χ) s₀) s₀ := by
  have h1 := (hasDerivAt_const s₀ (primeLogSum χ 2)).fun_add
    (hasDerivAt_wedgeIntegral_halfPlane (logDeriv (DirichletCharacter.LFunction χ))
      (differentiableOn_logDeriv_LFunction χ hχ hGRH) hs₀)
  rw [zero_add] at h1
  exact h1

lemma differentiableOn_logL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : Goldbach.GRH) :
    DifferentiableOn ℂ (logL χ) {s : ℂ | 1 / 2 < s.re} :=
  fun _ hs => (hasDerivAt_logL χ hχ hGRH hs).differentiableAt.differentiableWithinAt

lemma exp_logL_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : Goldbach.GRH) {s : ℂ} (hs : 1 / 2 < s.re) :
    Complex.exp (logL χ s) = DirichletCharacter.LFunction χ s := by
  let g : ℝ → ℂ := fun t =>
    Complex.exp (logL χ (2 + (t : ℂ) * (s - 2))) /
      DirichletCharacter.LFunction χ (2 + (t : ℂ) * (s - 2))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    set w : ℂ := 2 + (t : ℂ) * (s - 2)
    have hw : 1 / 2 < w.re := seg2_re_gt_half hs ht.1 ht.2
    have hne : DirichletCharacter.LFunction χ w ≠ 0 := LFunction_ne_zero_of_grh χ hχ hGRH hw
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => 2 + (u : ℂ) * (s - 2)) (s - 2) t := by
      simpa only [one_mul] using (hof.mul_const (s - 2)).const_add (2 : ℂ)
    have hlog := hasDerivAt_comp_real hlin (hasDerivAt_logL χ hχ hGRH hw)
    have hL := hasDerivAt_comp_real hlin ((DirichletCharacter.differentiable_LFunction hχ) w).hasDerivAt
    have hdiv := hlog.cexp.div hL hne
    have hzero :
        (Complex.exp (logL χ w) * (logDeriv (DirichletCharacter.LFunction χ) w * (s - 2)) *
            DirichletCharacter.LFunction χ w -
          Complex.exp (logL χ w) * (deriv (DirichletCharacter.LFunction χ) w * (s - 2))) /
          (DirichletCharacter.LFunction χ w) ^ 2 = 0 := by
      simp only [logDeriv, Pi.div_apply]; field_simp [hne]; ring
    rw [hzero] at hdiv
    exact hdiv
  have hconst : g 1 = g 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, logL, Complex.wedgeIntegral,
      intervalIntegral.integral_same, smul_zero]
    rw [exp_primeLogSum_eq_LFunction χ (by norm_num)]
    exact div_self (LFunction_ne_zero_of_grh χ hχ hGRH (by norm_num))
  rw [hg0] at hconst
  dsimp only [g] at hconst
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hconst
  exact (div_eq_one_iff_eq (LFunction_ne_zero_of_grh χ hχ hGRH hs)).mp hconst

lemma logL_eq_primeLogSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH : Goldbach.GRH) {s : ℂ} (hs : 1 < s.re) :
    logL χ s = primeLogSum χ s := by
  have hcont_pr : ContinuousOn (primeLogSum χ) {w : ℂ | 1 < w.re} := by
    intro w hw
    let σ₀ : ℝ := (1 + w.re) / 2
    have hσ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hw]
    have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {z : ℂ | σ₀ < z.re} ∈ 𝓝 w :=
      hopen.mem_nhds (show σ₀ < w.re by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hw])
    have hM : Summable (fun p : Nat.Primes => (2 : ℝ) * ((p : ℕ) : ℝ) ^ (-σ₀)) := by
      have hnat : Summable (fun n : ℕ => (2 : ℝ) * (n : ℝ) ^ (-σ₀)) :=
        ((Real.summable_nat_rpow_inv.mpr hσ₀).congr fun n => by
          rw [Real.rpow_neg (Nat.cast_nonneg n), inv_eq_one_div]).mul_left 2
      exact hnat.subtype _
    have hcs : ContinuousOn (primeLogSum χ) {z : ℂ | σ₀ < z.re} := by
      refine continuousOn_tsum (fun p => ?_) hM fun p z hz => ?_
      · refine ContinuousOn.neg (ContinuousOn.clog ?_ ?_)
        · refine continuousOn_const.sub (continuousOn_const.mul
            (ContinuousOn.cpow continuousOn_const continuousOn_id.neg ?_))
          intro z _; exact Or.inl (by exact_mod_cast p.prop.pos)
        · intro z hz
          left
          have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
          have h1 := norm_char_prime_cpow_le χ p z
          have hlt : ((p : ℕ) : ℝ) ^ (-z.re) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith [Set.mem_ofPred.mp hz])
          have hre := Complex.re_le_norm (χ (p : ZMod q) * ((p : ℕ) : ℂ) ^ (-z))
          simp only [sub_re, one_re]
          linarith
      · rw [norm_neg]
        have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
        have h1 := norm_char_prime_cpow_le χ p z
        have h2 : ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-σ₀) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Set.mem_ofPred.mp hz])
        have h3 : ((p : ℕ) : ℝ) ^ (-σ₀) ≤ 1 / 2 := by
          calc ((p : ℕ) : ℝ) ^ (-σ₀) ≤ (2 : ℝ) ^ (-σ₀) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 1 / 2 := by norm_num
        exact (norm_log_one_sub_le (h1.trans (h2.trans h3))).trans (by linarith)
    exact (hcs.continuousAt hmem).continuousWithinAt
  have hcont_diff : ContinuousOn (fun w => (logL χ w - primeLogSum χ w) / (2 * Real.pi * Complex.I))
      {w : ℂ | 1 < w.re} := by
    have hlog : ContinuousOn (logL χ) {w : ℂ | 1 < w.re} :=
      (differentiableOn_logL χ hχ hGRH).continuousOn.mono fun w hw => by
        change 1 / 2 < w.re; linarith [Set.mem_ofPred.mp hw]
    exact (hlog.sub hcont_pr).div_const _
  -- Along the segment `t ↦ 2 + t * (s - 2)` in `{1 < w.re}`, the quotient is integer-valued and continuous
  let φ : ℝ → ℂ := fun t =>
    (logL χ (2 + (t : ℂ) * (s - 2)) - primeLogSum χ (2 + (t : ℂ) * (s - 2))) / (2 * Real.pi * Complex.I)
  have hseg : Set.MapsTo (fun t : ℝ => 2 + (t : ℂ) * (s - 2)) (Set.Icc 0 1) {w : ℂ | 1 < w.re} := by
    intro t ht
    change 1 < (2 + (t : ℂ) * (s - 2)).re
    simp only [add_re, ofReal_re, mul_re, sub_re, ofReal_im, zero_mul, sub_zero,
      show (2 : ℂ).re = 2 by norm_num]
    by_cases ht0 : t = 0
    · subst ht0; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [mul_pos htpos (sub_pos.mpr hs), mul_nonneg (sub_nonneg.mpr ht.2) (show (0 : ℝ) ≤ 1 by norm_num)]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    hcont_diff.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn hseg
  have hφ_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, φ t = (k : ℂ) := by
    intro t ht
    set w : ℂ := 2 + (t : ℂ) * (s - 2)
    have hw : 1 < w.re := hseg ht
    have hexp : Complex.exp (logL χ w - primeLogSum χ w) = 1 := by
      rw [Complex.exp_sub, exp_logL_eq_LFunction χ hχ hGRH (by linarith),
        exp_primeLogSum_eq_LFunction χ hw]
      exact div_self (LFunction_ne_zero_of_grh χ hχ hGRH (by linarith))
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    dsimp only [φ]
    rw [hk]
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    field_simp [h2pi]
  -- Real part of `φ` is continuous on `[0, 1]` and takes values in `ℤ`, hence constant
  have hre_cont : ContinuousOn (fun t => (φ t).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hφ_cont
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    simp [logL, Complex.wedgeIntegral]
  have hconn : IsPreconnected ((fun t => (φ t).re) '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ hre_cont
  have hre_eq : (φ 1).re = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hφ_int 1 (Set.right_mem_Icc.mpr zero_le_one)
    have hk_ne : k ≠ 0 := by
      intro h0; subst h0; simp [hk] at hne
    -- Intermediate value theorem yields a non-integer `(1/2)` or `(-1/2)` in the image
    have h0_mem : (0 : ℝ) ∈ (fun t => (φ t).re) '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [hφ0]⟩
    have h1_mem : (k : ℝ) ∈ (fun t => (φ t).re) '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [hk]⟩
    have hhalf_mem : (if 0 < k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈
        (fun t => (φ t).re) '' Set.Icc (0 : ℝ) 1 := by
      split_ifs with hpos
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        exact hconn.Icc_subset h0_mem h1_mem ⟨by norm_num, by linarith⟩
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        exact hconn.Icc_subset h1_mem h0_mem ⟨by linarith, by norm_num⟩
    rcases hhalf_mem with ⟨t, ht, hteq⟩
    obtain ⟨m, hm⟩ := hφ_int t ht
    dsimp only at hteq
    rw [hm, Complex.intCast_re] at hteq
    split_ifs at hteq
    · have : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 * (m : ℝ)) = 1 by linarith)
      omega
    · have : (2 * m : ℤ) = -1 := by exact_mod_cast (show (2 * (m : ℝ)) = -1 by linarith)
      omega
  obtain ⟨k, hk⟩ := hφ_int 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hk0 : k = 0 := by
    have : (k : ℝ) = 0 := by simpa [hk] using hre_eq
    exact_mod_cast this
  have hφ1 : φ 1 = 0 := by rw [hk, hk0, Int.cast_zero]
  dsimp only [φ] at hφ1
  simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at hφ1
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hφ1).resolve_right h2pi)

/-! ### 3. Horizontal log-bound on `5/8 ≤ σ ≤ 2` via `norm_logDeriv_regularizedL_le` -/

lemma norm_logL_le_log_of_five_eighths (hGRH : Goldbach.GRH) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (σ t : ℝ), 5 / 8 ≤ σ → σ ≤ 2 →
        ‖logL χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C₁ * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
  obtain ⟨C_ld, hC_ld, hLD⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨4 + 18 * C_ld, by linarith, fun q _ χ hχ σ t hσlo hσhi => ?_⟩
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) := Goldbach.logHeight_ge_one q t
  let g : ℝ → ℂ := fun u => logL χ ((u : ℂ) + (t : ℂ) * Complex.I)
  let g' : ℝ → ℂ := fun u => logDeriv (DirichletCharacter.LFunction χ) ((u : ℂ) + (t : ℂ) * Complex.I)
  have hderiv : ∀ u ∈ Set.uIcc σ 2, HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hσhi] at hu
    have hu_gt : 1 / 2 < ((u : ℂ) + (t : ℂ) * Complex.I).re := by simp; linarith [hu.1]
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) (1 : ℂ) u :=
      (Complex.ofRealCLM.hasDerivAt).add_const _
    simpa only [mul_one] using hasDerivAt_comp_real hlin (hasDerivAt_logL χ hχ hGRH hu_gt)
  have hcont : ContinuousOn g' (Set.uIcc σ 2) := by
    rw [Set.uIcc_of_le hσhi]
    refine (differentiableOn_logDeriv_LFunction χ hχ hGRH).continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro u hu; change 1 / 2 < ((u : ℂ) + (t : ℂ) * Complex.I).re; simp; linarith [hu.1]
  have hftc : (∫ u in σ..2, g' u) = g 2 - g σ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hbound : ∀ u ∈ Set.uIoc σ 2, ‖g' u‖ ≤ 9 * C_ld * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    intro u hu
    rw [Set.uIoc_of_le hσhi] at hu
    have hsep : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL χ ρ = 0 →
        (1 / 8 : ℝ) ≤ ‖(⟨u, t⟩ : ℂ) - ρ‖ := by
      intro ρ hρ hz
      have hre := Goldbach.regularizedL_zero_line χ hGRH hρ hz
      have h1 := Complex.re_le_norm ((⟨u, t⟩ : ℂ) - ρ)
      simp only [sub_re] at h1
      linarith [hu.1]
    have hld_u := hLD q χ t u (1 / 8) (by linarith [hu.1]) hu.2 (by norm_num) hsep
    have hcm : (⟨u, t⟩ : ℂ) = (u : ℂ) + (t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hreg : logDeriv (Goldbach.regularizedL χ) ((u : ℂ) + (t : ℂ) * Complex.I) = g' u := by
      simp only [Goldbach.regularizedL, hχ, ite_false, g']
    rw [hcm, hreg] at hld_u
    norm_num at hld_u
    linarith
  have hint_norm : ‖∫ u in σ..2, g' u‖ ≤ (2 - σ) * (9 * C_ld * Real.log (2 * (q : ℝ) * (2 + |t|))) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := 2)
      (C := 9 * C_ld * Real.log (2 * (q : ℝ) * (2 + |t|))) hbound
    rwa [abs_of_nonneg (by linarith : 0 ≤ 2 - σ), mul_comm] at h1
  have hg2_norm : ‖g 2‖ ≤ 4 := by
    dsimp only [g]
    rw [logL_eq_primeLogSum χ hχ hGRH (by simp)]
    have h1 := norm_primeLogSum_le_of_one_add_le_re χ (α := 1)
      (s := ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) zero_lt_one (by simp; norm_num)
    have hlog2 : Real.log (1 + 1 / (1 : ℝ)) ≤ 2 := by
      have : (1 + 1 / (1 : ℝ)) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    linarith
  have hgs_eq : g σ = g 2 - ∫ u in σ..2, g' u := by rw [hftc]; ring
  have h2sig : 2 - σ ≤ 2 := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) := by linarith
  calc ‖g σ‖ = ‖g 2 - ∫ u in σ..2, g' u‖ := by rw [hgs_eq]
    _ ≤ ‖g 2‖ + ‖∫ u in σ..2, g' u‖ := norm_sub_le _ _
    _ ≤ 4 + (2 - σ) * (9 * C_ld * Real.log (2 * (q : ℝ) * (2 + |t|))) := add_le_add hg2_norm hint_norm
    _ ≤ 4 * Real.log (2 * (q : ℝ) * (2 + |t|)) + 2 * (9 * C_ld * Real.log (2 * (q : ℝ) * (2 + |t|))) := by
        nlinarith [mul_nonneg hC_ld.le hlog_nn]
    _ = (4 + 18 * C_ld) * Real.log (2 * (q : ℝ) * (2 + |t|)) := by ring

/-! ### 4. Hadamard three-circles theorem (via single-valued `f(w) / w^b`) -/

/-- Hadamard three-circles theorem on concentric discs `0 < R₁ < R₂ < R₃`:
for `f` holomorphic on `closedBall 0 R₃`, bounded by `M₁` on `‖w‖ = R₁` and by `M₃` on `‖w‖ = R₃`
with `0 < M₁ ≤ M₃`, we have `‖f w‖ ≤ (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ` for all `‖w‖ ≤ R₂`,
where `θ = log (R₂ / R₁) / log (R₃ / R₁)`. -/
lemma hadamard_three_circles {f : ℂ → ℂ} {R₁ R₂ R₃ M₁ M₃ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hR₂₃ : R₂ < R₃)
    (hM₁ : 0 < M₁) (hM₁₃ : M₁ ≤ M₃)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R₃))
    (h1 : ∀ w : ℂ, ‖w‖ = R₁ → ‖f w‖ ≤ M₁)
    (h3 : ∀ w : ℂ, ‖w‖ = R₃ → ‖f w‖ ≤ M₃) :
    let θ : ℝ := Real.log (R₂ / R₁) / Real.log (R₃ / R₁)
    ∀ w : ℂ, ‖w‖ ≤ R₂ → ‖f w‖ ≤ (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ := by
  intro θ w hw
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR₁₂
  have hR₃ : 0 < R₃ := lt_trans hR₂ hR₂₃
  have hM₃ : 0 < M₃ := lt_of_lt_of_le hM₁ hM₁₃
  have hlog31_pos : 0 < Real.log (R₃ / R₁) := Real.log_pos ((one_lt_div hR₁).mpr (lt_trans hR₁₂ hR₂₃))
  have hlog21_pos : 0 < Real.log (R₂ / R₁) := Real.log_pos ((one_lt_div hR₁).mpr hR₁₂)
  have hlog32_pos : 0 < Real.log (R₃ / R₂) := Real.log_pos ((one_lt_div hR₂).mpr hR₂₃)
  have hθ_pos : 0 < θ := div_pos hlog21_pos hlog31_pos
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one hlog31_pos]
    exact Real.log_lt_log (div_pos hR₂ hR₁) (div_lt_div_of_pos_right hR₂₃ hR₁)
  have h1mθ : 1 - θ = Real.log (R₃ / R₂) / Real.log (R₃ / R₁) := by
    dsimp only [θ]
    have hadd : Real.log (R₂ / R₁) + Real.log (R₃ / R₂) = Real.log (R₃ / R₁) := by
      rw [← Real.log_mul (div_pos hR₂ hR₁).ne' (div_pos hR₃ hR₂).ne']
      congr 1; field_simp [hR₁.ne', hR₂.ne']
    field_simp [hlog31_pos.ne']
    linarith
  by_cases hle1 : ‖w‖ ≤ R₁
  · -- Inside inner disc: maximum modulus gives `‖f w‖ ≤ M₁`
    have hbd1 : ‖f w‖ ≤ M₁ := by
      have hdiff1 : DiffContOnCl ℂ f (Metric.closedBall 0 R₁) := by
        have hsub : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.closedBall 0 R₃ :=
          Metric.closedBall_subset_closedBall (le_trans hR₁₂.le hR₂₃.le)
        have h1' := hf.mono hsub
        exact ⟨h1', by rw [closure_closedBall]; exact h1'.continuousOn⟩
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall) hdiff1 ?_
        (by rwa [closure_closedBall, mem_closedBall_zero_iff])
      intro u hu
      have hfr : frontier (Metric.closedBall (0 : ℂ) R₁) = Metric.sphere 0 R₁ :=
        frontier_closedBall (0 : ℂ) hR₁.ne'
      rw [hfr, mem_sphere_zero_iff_norm] at hu
      exact h1 u hu
    have hM1_le : M₁ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := by
      calc M₁ = M₁ ^ (1 - θ) * M₁ ^ θ := by
            rw [← Real.rpow_add hM₁]; ring_nf; exact (Real.rpow_one M₁).symm
        _ ≤ M₁ ^ (1 - θ) * M₃ ^ θ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM₁.le hM₁₃ hθ_pos.le) (by positivity)
    have hratio : 1 ≤ R₃ / R₂ := (one_le_div hR₂).mpr hR₂₃.le
    calc ‖f w‖ ≤ M₁ := hbd1
      _ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := hM1_le
      _ ≤ (R₃ / R₂) * (M₁ ^ (1 - θ) * M₃ ^ θ) :=
          le_mul_of_one_le_left (by positivity) hratio
      _ = (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ := by ring
  · -- Inside the closed annulus `R₁ ≤ ‖w‖ ≤ R₃`
    push Not at hle1
    let β : ℝ := Real.log (M₃ / M₁) / Real.log (R₃ / R₁)
    have hβ_nn : 0 ≤ β := div_nonneg (Real.log_nonneg ((one_le_div hM₁).mpr hM₁₃)) hlog31_pos.le
    let b : ℕ := Nat.floor β
    have hb_le : (b : ℝ) ≤ β := Nat.floor_le hβ_nn
    have hβ_lt : β < (b : ℝ) + 1 := Nat.lt_floor_add_one β
    -- Auxiliary function `g(u) = f(u) / u^b` on the closed annulus `A`
    let A : Set ℂ := {u : ℂ | R₁ ≤ ‖u‖ ∧ ‖u‖ ≤ R₃}
    let g : ℂ → ℂ := fun u => f u / u ^ b
    have hA_closed : IsClosed A :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hA_bdd : Bornology.IsBounded A :=
      isBounded_closedBall.subset fun u hu => mem_closedBall_zero_iff.mpr hu.2
    have hA_sub : A ⊆ Metric.closedBall 0 R₃ := fun u hu => mem_closedBall_zero_iff.mpr hu.2
    have hg_diff : DifferentiableOn ℂ g A := by
      refine (hf.mono hA_sub).div (differentiableOn_id.pow b) fun u hu => ?_
      have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR₁ hu.1)
      exact pow_ne_zero b hu0
    have hg_dc : DiffContOnCl ℂ g A :=
      ⟨hg_diff, by rw [hA_closed.closure_eq]; exact hg_diff.continuousOn⟩
    have hfr_sub : ∀ u ∈ frontier A, ‖u‖ = R₁ ∨ ‖u‖ = R₃ := by
      intro u hu
      have huA : u ∈ A := by
        rw [frontier, hA_closed.closure_eq] at hu
        exact hu.1
      by_contra hnot
      push Not at hnot
      have hlt1 : R₁ < ‖u‖ := lt_of_le_of_ne huA.1 (Ne.symm hnot.1)
      have hlt3 : ‖u‖ < R₃ := lt_of_le_of_ne huA.2 hnot.2
      have hopen : IsOpen {v : ℂ | R₁ < ‖v‖ ∧ ‖v‖ < R₃} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hsub_A : {v : ℂ | R₁ < ‖v‖ ∧ ‖v‖ < R₃} ⊆ A := fun v hv => ⟨hv.1.le, hv.2.le⟩
      exact hu.2 (mem_interior.mpr ⟨_, hsub_A, hopen, ⟨hlt1, hlt3⟩⟩)
    -- Compare boundary values `M₁ / R₁^b ≤ M₃ / R₃^b`
    have hM1_le_M3 : M₁ / R₁ ^ b ≤ M₃ / R₃ ^ b := by
      rw [div_le_div_iff₀ (pow_pos hR₁ b) (pow_pos hR₃ b)]
      have hpow : (R₃ / R₁) ^ b ≤ M₃ / M₁ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hR₃ hR₁)]
        have h1' : Real.log (R₃ / R₁) * (b : ℝ) ≤ Real.log (M₃ / M₁) := by
          have := mul_le_mul_of_nonneg_left hb_le hlog31_pos.le
          rwa [mul_div_cancel₀ _ hlog31_pos.ne'] at this
        calc Real.exp (Real.log (R₃ / R₁) * (b : ℝ))
            ≤ Real.exp (Real.log (M₃ / M₁)) := Real.exp_le_exp.mpr h1'
          _ = M₃ / M₁ := Real.exp_log (div_pos hM₃ hM₁)
      rw [div_pow, div_le_div_iff₀ (pow_pos hR₁ b) hM₁] at hpow
      linarith
    have hg_bd : ∀ u ∈ frontier A, ‖g u‖ ≤ M₃ / R₃ ^ b := by
      intro u hu
      dsimp only [g]
      rw [norm_div, norm_pow]
      rcases hfr_sub u hu with hnorm1 | hnorm3
      · rw [hnorm1]
        exact (div_le_div_of_nonneg_right (h1 u hnorm1) (pow_nonneg hR₁.le b)).trans hM1_le_M3
      · rw [hnorm3]
        exact div_le_div_of_nonneg_right (h3 u hnorm3) (pow_nonneg hR₃.le b)
    have hwA : w ∈ closure A := by
      rw [hA_closed.closure_eq]; exact ⟨hle1.le, le_trans hw hR₂₃.le⟩
    have hgw := Complex.norm_le_of_forall_mem_frontier_norm_le hA_bdd hg_dc hg_bd hwA
    dsimp only [g] at hgw
    rw [norm_div, norm_pow] at hgw
    have hw_pos : 0 < ‖w‖ := lt_trans hR₁ hle1
    have hfw : ‖f w‖ ≤ M₃ * (R₂ / R₃) ^ b := by
      have h1' := (div_le_iff₀ (pow_pos hw_pos b)).mp hgw
      have h2' : ‖w‖ ^ b ≤ R₂ ^ b := pow_le_pow_left₀ hw_pos.le hw b
      calc ‖f w‖ ≤ (M₃ / R₃ ^ b) * ‖w‖ ^ b := h1'
        _ ≤ (M₃ / R₃ ^ b) * R₂ ^ b := mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = M₃ * (R₂ / R₃) ^ b := by rw [div_pow]; ring
    -- Bound `(R₂ / R₃) ^ b ≤ (R₃ / R₂) * (R₂ / R₃) ^ β = (R₃ / R₂) * (M₁ / M₃)^(1 - θ)`
    have hpow_beta : (R₂ / R₃) ^ b ≤ (R₃ / R₂) * (M₁ / M₃) ^ (1 - θ) := by
      have hR23_pos : 0 < R₂ / R₃ := div_pos hR₂ hR₃
      have hR23_le1 : R₂ / R₃ ≤ 1 := (div_le_one hR₃).mpr hR₂₃.le
      have hstep1 : (R₂ / R₃) ^ ((b : ℝ) + 1) ≤ (R₂ / R₃) ^ β :=
        Real.rpow_le_rpow_of_exponent_ge hR23_pos hR23_le1 hβ_lt.le
      have hsplit : (R₂ / R₃) ^ ((b : ℝ) + 1) = (R₂ / R₃) ^ b * (R₂ / R₃) := by
        rw [Real.rpow_add hR23_pos, Real.rpow_natCast, Real.rpow_one]
      have hstep2 : (R₂ / R₃) ^ b ≤ (R₃ / R₂) * (R₂ / R₃) ^ β := by
        have hmul := mul_le_mul_of_nonneg_left (hsplit ▸ hstep1) (div_pos hR₃ hR₂).le
        have hcancel : (R₃ / R₂) * ((R₂ / R₃) ^ b * (R₂ / R₃)) = (R₂ / R₃) ^ b := by
          field_simp [hR₂.ne', hR₃.ne']
        linarith
      have heq_rhs : (R₂ / R₃) ^ β = (M₁ / M₃) ^ (1 - θ) := by
        rw [Real.rpow_def_of_pos hR23_pos, Real.rpow_def_of_pos (div_pos hM₁ hM₃)]
        congr 1
        rw [h1mθ]
        have hlog_inv1 : Real.log (R₂ / R₃) = -Real.log (R₃ / R₂) := by
          rw [← Real.log_inv, inv_div]
        have hlog_inv2 : Real.log (M₁ / M₃) = -Real.log (M₃ / M₁) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_inv1, hlog_inv2]
        dsimp only [β]
        ring
      rwa [heq_rhs] at hstep2
    have hcomb : M₃ * ((R₃ / R₂) * (M₁ / M₃) ^ (1 - θ)) = (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ := by
      rw [Real.div_rpow hM₁.le hM₃.le]
      have hM3_pow : M₃ / M₃ ^ (1 - θ) = M₃ ^ θ := by
        conv_lhs => arg 1; rw [← Real.rpow_one M₃]
        rw [← Real.rpow_sub hM₃]; ring_nf
      calc M₃ * ((R₃ / R₂) * (M₁ ^ (1 - θ) / M₃ ^ (1 - θ)))
          = (R₃ / R₂) * M₁ ^ (1 - θ) * (M₃ / M₃ ^ (1 - θ)) := by ring
        _ = (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ := by rw [hM3_pow]
    calc ‖f w‖ ≤ M₃ * (R₂ / R₃) ^ b := hfw
      _ ≤ M₃ * ((R₃ / R₂) * (M₁ / M₃) ^ (1 - θ)) := mul_le_mul_of_nonneg_left hpow_beta hM₃.le
      _ = (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ := hcomb

/-! ### 5. Lindelöf-type bound `‖logL χ (σ + t * I)‖ ≤ (1/1000) * log (2 q (4 + |t|)) + C_ε` -/

/-- Under GRH, for every non-principal `χ ≠ 1 mod q`, uniformly for `σ ∈ [3/4, 2]` and `t : ℝ`,
`‖logL χ (σ + t * I)‖ ≤ (1/1000) * log (2 * q * (4 + |t|)) + C_ε`. -/
theorem norm_logL_le_eps (hGRH : Goldbach.GRH) :
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (σ t : ℝ), 3 / 4 ≤ σ → σ ≤ 2 →
        ‖logL χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (1 / 1000 : ℝ) * Real.log (2 * (q : ℝ) * (4 + |t|)) + C_ε := by
  obtain ⟨C₁, hC₁, hLog58⟩ := norm_logL_le_log_of_five_eighths hGRH
  -- Numerics: `Real.log (11/10) / Real.log (11/6) ≥ 1/10`
  have hlog_ratio : (1 / 10 : ℝ) ≤ Real.log (11 / 10 : ℝ) / Real.log (11 / 6 : ℝ) := by
    have hlog116_pos : 0 < Real.log (11 / 6 : ℝ) := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog116_pos]
    -- Equivalent to `(11/6)^(1/10) ≤ 11/10`, i.e. `11/6 ≤ (11/10)^10`
    have hpow : (11 / 6 : ℝ) ≤ (11 / 10 : ℝ) ^ (10 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  let A : ℝ := 24 * C₁ ^ (9 / 10 : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  let C_ε : ℝ := (1000 * A) ^ 20 + 1
  refine ⟨C_ε, by dsimp only [C_ε]; positivity, fun q _ χ hχ σ t hσlo hσhi => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt q.pos_of_neZero
  let L : ℝ := Real.log (2 * (q : ℝ) * (4 + |t|))
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h8 : Real.exp 2 ≤ 2 * (q : ℝ) * (4 + |t|) := by
      have hexp2 : Real.exp 2 < 8 := by
        have h1 : Real.exp 1 < 2.72 := by
          have := Real.exp_one_lt_d9; linarith
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      nlinarith [abs_nonneg t]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h8
  have hL_pos : 0 < L := by linarith
  -- Apply Hadamard three-circles to `f w := logL χ ((2 + t * I) + w)`
  let c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let f : ℂ → ℂ := fun w => logL χ (c + w)
  let α : ℝ := 1 / (4 * L)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ 1 / 4 := by dsimp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let R₁ : ℝ := 1 - α
  let R₂ : ℝ := 5 / 4
  let R₃ : ℝ := 11 / 8
  have hR₁_ge : 3 / 4 ≤ R₁ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁₂ : R₁ < R₂ := by dsimp only [R₁, R₂]; linarith
  have hR₂₃ : R₂ < R₃ := by norm_num [R₂, R₃]
  let M₁ : ℝ := 2 * Real.log (1 + 4 * L)
  let M₃ : ℝ := max M₁ (C₁ * L)
  have hM₁_pos : 0 < M₁ := by
    dsimp only [M₁]
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hM₁₃ : M₁ ≤ M₃ := le_max_left _ _
  have hf_diff : DifferentiableOn ℂ f (Metric.closedBall 0 R₃) := by
    refine (differentiableOn_logL χ hχ hGRH).comp (differentiableOn_const c |>.add differentiableOn_id) ?_
    intro w hw
    change 1 / 2 < (c + w).re
    have hwn : ‖w‖ ≤ R₃ := mem_closedBall_zero_iff.mp hw
    have hwre := abs_re_le_norm w
    have hcre : c.re = 2 := by simp [c]
    simp only [add_re, hcre]
    dsimp only [R₃] at hwn
    linarith [(abs_le.mp (hwre.trans hwn)).1]
  have hf1 : ∀ w : ℂ, ‖w‖ = R₁ → ‖f w‖ ≤ M₁ := by
    intro w hw
    have hre : 1 + α ≤ (c + w).re := by
      have hwre := abs_re_le_norm w
      have hcre : c.re = 2 := by simp [c]
      simp only [add_re, hcre]
      dsimp only [R₁] at hw
      linarith [(abs_le.mp (hwre.trans hw.le)).1]
    dsimp only [f]
    rw [logL_eq_primeLogSum χ hχ hGRH (by linarith)]
    have hbd := norm_primeLogSum_le_of_one_add_le_re χ hα_pos hre
    have hinv : 1 / α = 4 * L := by dsimp only [α]; field_simp [hL_pos.ne']
    rwa [hinv] at hbd
  have hf3 : ∀ w : ℂ, ‖w‖ = R₃ → ‖f w‖ ≤ M₃ := by
    intro w hw
    have hre_lo : 5 / 8 ≤ (c + w).re := by
      have hwre := abs_re_le_norm w
      have hcre : c.re = 2 := by simp [c]
      simp only [add_re, hcre]
      dsimp only [R₃] at hw
      linarith [(abs_le.mp (hwre.trans hw.le)).1]
    by_cases hre_hi : (c + w).re ≤ 2
    · have him : |(c + w).im| ≤ |t| + 2 := by
        have hwim := abs_im_le_norm w
        have hcim : c.im = t := by simp [c]
        simp only [add_im, hcim]
        calc |t + w.im| ≤ |t| + |w.im| := abs_add_le _ _
          _ ≤ |t| + R₃ := by linarith
          _ ≤ |t| + 2 := by dsimp only [R₃]; linarith
      have hcw_eq : c + w = (((c + w).re : ℂ) + ((c + w).im : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp
      dsimp only [f]
      rw [hcw_eq]
      have hbd := hLog58 q χ hχ (c + w).re (c + w).im hre_lo hre_hi
      have hlog_le : Real.log (2 * (q : ℝ) * (2 + |(c + w).im|)) ≤ L := by
        dsimp only [L]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact (hbd.trans (mul_le_mul_of_nonneg_left hlog_le (by linarith))).trans (le_max_right _ _)
    · push Not at hre_hi
      dsimp only [f]
      rw [logL_eq_primeLogSum χ hχ hGRH (by linarith)]
      have hbd := norm_primeLogSum_le_of_one_add_le_re χ hα_pos (by linarith)
      have hinv : 1 / α = 4 * L := by dsimp only [α]; field_simp [hL_pos.ne']
      rw [hinv] at hbd
      exact hbd.trans hM₁₃
  -- Evaluate at `w₀ := (σ - 2 : ℂ)` which has `‖w₀‖ = 2 - σ ≤ 5/4 = R₂`
  let w₀ : ℂ := ((σ - 2 : ℝ) : ℂ)
  have hw₀_norm : ‖w₀‖ ≤ R₂ := by
    dsimp only [w₀, R₂]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hcw₀ : c + w₀ = (σ : ℂ) + (t : ℂ) * Complex.I := by
    dsimp only [c, w₀]; push_cast; ring
  have hhad := hadamard_three_circles hR₁_pos hR₁₂ hR₂₃ hM₁_pos hM₁₃ hf_diff hf1 hf3 w₀ hw₀_norm
  dsimp only [f] at hhad
  rw [hcw₀] at hhad
  -- Simplify `(R₃ / R₂) * M₁^(1 - θ) * M₃^θ ≤ A * L^(19/20)`
  set θ : ℝ := Real.log (R₂ / R₁) / Real.log (R₃ / R₁)
  have h1mθ_ge : (1 / 10 : ℝ) ≤ 1 - θ := by
    have hlog31_pos : 0 < Real.log (R₃ / R₁) := Real.log_pos ((one_lt_div hR₁_pos).mpr (lt_trans hR₁₂ hR₂₃))
    have h1mθ : 1 - θ = Real.log (R₃ / R₂) / Real.log (R₃ / R₁) := by
      dsimp only [θ]
      have hadd : Real.log (R₂ / R₁) + Real.log (R₃ / R₂) = Real.log (R₃ / R₁) := by
        rw [← Real.log_mul (div_pos (by norm_num : (0 : ℝ) < R₂) hR₁_pos).ne'
          (div_pos (by norm_num : (0 : ℝ) < R₃) (by norm_num : (0 : ℝ) < R₂)).ne']
        congr 1; field_simp [hR₁_pos.ne', (show (R₂ : ℝ) ≠ 0 by norm_num [R₂])]
      field_simp [hlog31_pos.ne']; linarith
    rw [h1mθ]
    have hR32 : R₃ / R₂ = 11 / 10 := by norm_num [R₂, R₃]
    have hR31_le : R₃ / R₁ ≤ 11 / 6 := by
      dsimp only [R₃]; rw [div_le_iff₀ hR₁_pos]; linarith
    have hlog_le : Real.log (R₃ / R₁) ≤ Real.log (11 / 6 : ℝ) :=
      Real.log_le_log (div_pos (by norm_num [R₃]) hR₁_pos) hR31_le
    rw [hR32]
    exact hlog_ratio.trans (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hlog31_pos hlog_le)
  have hM1_le_sqrt : M₁ ≤ 12 * L ^ (1 / 2 : ℝ) := by
    dsimp only [M₁]
    have hlog_sq : Real.log (1 + 4 * L) ≤ 2 * Real.sqrt (1 + 4 * L) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 + 4 * L))
      rw [Real.log_sqrt (by linarith)] at h1
      linarith
    have hsqrt_le : Real.sqrt (1 + 4 * L) ≤ 3 * L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have : 1 + 4 * L ≤ 9 * L := by linarith
      calc Real.sqrt (1 + 4 * L) ≤ Real.sqrt (9 * L) := Real.sqrt_le_sqrt this
        _ = Real.sqrt 9 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
        _ = 3 * Real.sqrt L := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  -- Also `M₁ ≤ C₁ * L`? Even simpler: `M₃ = max M₁ (C₁ * L) ≤ 12 * C₁ * L`
  have hM1_le_CL : M₁ ≤ 12 * C₁ * L := by
    have hL12 : L ^ (1 / 2 : ℝ) ≤ L := by
      calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L := Real.rpow_one L
    nlinarith
  have hM3_le : M₃ ≤ 12 * C₁ * L := max_le hM1_le_CL (by nlinarith)
  -- Since `M₁ / M₃ ≤ 1` and `1/10 ≤ 1 - θ`: `M₁^(1 - θ) * M₃^θ = M₃ * (M₁ / M₃)^(1 - θ) ≤ M₃ * (M₁ / M₃)^(1/10) = M₁^(1/10) * M₃^(9/10)`
  have hM3_pos : 0 < M₃ := lt_of_lt_of_le hM₁_pos hM₁₃
  have hpow_mono : M₁ ^ (1 - θ) * M₃ ^ θ ≤ M₁ ^ (1 / 10 : ℝ) * M₃ ^ (9 / 10 : ℝ) := by
    have h1 : M₁ ^ (1 - θ) * M₃ ^ θ = M₃ * (M₁ / M₃) ^ (1 - θ) := by
      rw [Real.div_rpow hM₁_pos.le hM3_pos.le]
      have hM3_eq : M₃ / M₃ ^ (1 - θ) = M₃ ^ θ := by
        conv_lhs => arg 1; rw [← Real.rpow_one M₃]
        rw [← Real.rpow_sub hM3_pos]; ring_nf
      calc M₁ ^ (1 - θ) * M₃ ^ θ = M₁ ^ (1 - θ) * (M₃ / M₃ ^ (1 - θ)) := by rw [hM3_eq]
        _ = M₃ * (M₁ ^ (1 - θ) / M₃ ^ (1 - θ)) := by ring
    have h2 : M₁ ^ (1 / 10 : ℝ) * M₃ ^ (9 / 10 : ℝ) = M₃ * (M₁ / M₃) ^ (1 / 10 : ℝ) := by
      rw [Real.div_rpow hM₁_pos.le hM3_pos.le]
      have hM3_eq : M₃ / M₃ ^ (1 / 10 : ℝ) = M₃ ^ (9 / 10 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one M₃]
        rw [← Real.rpow_sub hM3_pos]; norm_num
      calc M₁ ^ (1 / 10 : ℝ) * M₃ ^ (9 / 10 : ℝ) = M₁ ^ (1 / 10 : ℝ) * (M₃ / M₃ ^ (1 / 10 : ℝ)) := by rw [hM3_eq]
        _ = M₃ * (M₁ ^ (1 / 10 : ℝ) / M₃ ^ (1 / 10 : ℝ)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hM₁_pos hM3_pos) ((div_le_one hM3_pos).mpr hM₁₃) h1mθ_ge)
      hM3_pos.le
  have h12_10 : (12 : ℝ) ^ (9 / 10 : ℝ) ≤ 12 := by
    calc (12 : ℝ) ^ (9 / 10 : ℝ) ≤ (12 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 12 := Real.rpow_one 12
  have hprod_le : (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ ≤ A * L ^ (19 / 20 : ℝ) := by
    have hR32_le : R₃ / R₂ ≤ 2 := by norm_num [R₂, R₃]
    have hA1 : M₁ ^ (1 / 10 : ℝ) ≤ (12 : ℝ) ^ (1 / 10 : ℝ) * L ^ (1 / 20 : ℝ) := by
      calc M₁ ^ (1 / 10 : ℝ) ≤ (12 * L ^ (1 / 2 : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow hM₁_pos.le hM1_le_sqrt (by norm_num)
        _ = (12 : ℝ) ^ (1 / 10 : ℝ) * (L ^ (1 / 2 : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (12 : ℝ) ^ (1 / 10 : ℝ) * L ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_mul hL_pos.le]; norm_num
    have hA2 : M₃ ^ (9 / 10 : ℝ) ≤ (12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ) * L ^ (9 / 10 : ℝ) := by
      calc M₃ ^ (9 / 10 : ℝ) ≤ (12 * C₁ * L) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow hM3_pos.le hM3_le (by norm_num)
        _ = (12 * C₁) ^ (9 / 10 : ℝ) * L ^ (9 / 10 : ℝ) :=
            Real.mul_rpow (by positivity) hL_pos.le
        _ = (12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ) * L ^ (9 / 10 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]
    have hL1920 : L ^ (1 / 20 : ℝ) * L ^ (9 / 10 : ℝ) = L ^ (19 / 20 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have h12_eq : (12 : ℝ) ^ (1 / 10 : ℝ) * (12 : ℝ) ^ (9 / 10 : ℝ) = 12 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 12)]; norm_num
    have hC12 : (R₃ / R₂) * ((12 : ℝ) ^ (1 / 10 : ℝ) * ((12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ))) ≤ A := by
      dsimp only [A]
      have hre : (12 : ℝ) ^ (1 / 10 : ℝ) * ((12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ)) =
          12 * C₁ ^ (9 / 10 : ℝ) := by
        rw [← mul_assoc, h12_eq]
      rw [hre]
      have hpos : 0 ≤ 12 * C₁ ^ (9 / 10 : ℝ) := by positivity
      calc (R₃ / R₂) * (12 * C₁ ^ (9 / 10 : ℝ))
          ≤ 2 * (12 * C₁ ^ (9 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hR32_le hpos
        _ = 24 * C₁ ^ (9 / 10 : ℝ) := by ring
    calc (R₃ / R₂) * M₁ ^ (1 - θ) * M₃ ^ θ
        = (R₃ / R₂) * (M₁ ^ (1 - θ) * M₃ ^ θ) := by ring
      _ ≤ (R₃ / R₂) * (M₁ ^ (1 / 10 : ℝ) * M₃ ^ (9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      _ ≤ (R₃ / R₂) * (((12 : ℝ) ^ (1 / 10 : ℝ) * L ^ (1 / 20 : ℝ)) *
            ((12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ) * L ^ (9 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hA1 hA2 (by positivity) (by positivity)) (by positivity)
      _ = ((R₃ / R₂) * ((12 : ℝ) ^ (1 / 10 : ℝ) * ((12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ)))) *
            (L ^ (1 / 20 : ℝ) * L ^ (9 / 10 : ℝ)) := by ring
      _ = ((R₃ / R₂) * ((12 : ℝ) ^ (1 / 10 : ℝ) * ((12 : ℝ) ^ (9 / 10 : ℝ) * C₁ ^ (9 / 10 : ℝ)))) *
            L ^ (19 / 20 : ℝ) := by rw [hL1920]
      _ ≤ A * L ^ (19 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right hC12 (by positivity)
  -- Young/case split: `A * L^(19/20) ≤ (1/1000) * L + (1000 * A)^20`
  have hyoung : A * L ^ (19 / 20 : ℝ) ≤ (1 / 1000 : ℝ) * L + C_ε := by
    by_cases hbig : (1000 * A) ^ 20 ≤ L
    · have h120 : 1000 * A ≤ L ^ (1 / 20 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hbig (show (0 : ℝ) ≤ 1 / 20 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have hmul := mul_le_mul_of_nonneg_right h120 (Real.rpow_nonneg hL_pos.le (19 / 20 : ℝ))
      rw [← Real.rpow_add hL_pos, show (1 / 20 : ℝ) + 19 / 20 = 1 by norm_num, Real.rpow_one] at hmul
      have hCe : 0 ≤ C_ε := by dsimp only [C_ε]; positivity
      linarith
    · push Not at hbig
      have hL_le : L ^ (19 / 20 : ℝ) ≤ (1000 * A) ^ 19 := by
        have h1 := Real.rpow_le_rpow hL_pos.le hbig.le (show (0 : ℝ) ≤ 19 / 20 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have h1 : A * L ^ (19 / 20 : ℝ) ≤ (1000 * A) ^ 20 := by
        calc A * L ^ (19 / 20 : ℝ) ≤ A * (1000 * A) ^ 19 :=
              mul_le_mul_of_nonneg_left hL_le hA_pos.le
          _ ≤ (1000 * A) * (1000 * A) ^ 19 := by nlinarith [pow_nonneg (by positivity : 0 ≤ 1000 * A) 19]
          _ = (1000 * A) ^ 20 := by ring
      dsimp only [C_ε]
      linarith
  exact hhad.trans (hprod_le.trans hyoung)

end

end KcOmegaTargetModmV2.LogLBounds

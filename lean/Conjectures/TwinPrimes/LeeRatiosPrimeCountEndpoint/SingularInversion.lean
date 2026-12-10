import Mathlib
import Conjectures.TwinPrimes.LeeSingularSeriesDirichletExpansion
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.PolyMellin

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! ### Singular series Dirichlet expansion, Fourier-Mellin functional equation, and contour shift -/

/-- Hardy-Littlewood twin-prime constant `C_2 = ∏_{p > 2} (1 - 1/(p - 1)²)`. -/
def twinConst : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- Hardy-Littlewood singular series factor `S(h)` (matching the frozen endpoint definition). -/
def singularSeries (h : ℕ) : ℝ :=
  2 * twinConst * ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Even-restricted singular series `S_even(k) = S(k)` if `0 < k ∧ Even k` else `0`. -/
def S_even (k : ℕ) : ℝ :=
  if 0 < k ∧ Even k then singularSeries k else 0

/-- Euler product factor `A_0(z) = ∏_p (1 - (p^{-z} - 1)² / (p - 1)²)`. -/
def A0fun (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p then 1 - ((p : ℂ) ^ (-z) - 1) ^ 2 / ((p : ℂ) - 1) ^ 2 else 1

/-- Singular-series Dirichlet function `D_S(z) = ζ(z) ζ(1 + z) A_0(z)`. -/
def DSfun (z : ℂ) : ℂ :=
  riemannZeta z * riemannZeta (1 + z) * A0fun z

/-- Ratios-conjecture factor `C_0(z) = ζ(1 + z) ζ(1 - z) A_0(z)`. -/
def C0fun (z : ℂ) : ℂ :=
  riemannZeta (1 + z) * riemannZeta (1 - z) * A0fun z

/-- Functional-equation factor `χ(1 - z) = 2 (2π)^{-z} Γ(z) cos(π z / 2)`. -/
def chiOneSub (z : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos ((Real.pi : ℂ) * z / 2)

/-- Mellin transform of `gFun h sgn`: `G_±(s) = ∫_0^∞ g_±(t) t^{s - 1} dt`. -/
def Gfun (h : ℕ) (sgn : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) * (t : ℂ) ^ (s - 1)

/-- Mellin transform of `phiFun h sgn`: `Φ_±(z) = ∫_0^∞ φ_±(v) v^{z - 1} dv`. -/
def PhiFun (h : ℕ) (sgn : ℝ) (z : ℂ) : ℂ :=
  ∫ v in Set.Ioi (0 : ℝ), (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1)

/-- Side-weight constant `K_{W,a} = ∫_0^∞ (polyW M lam u)² * aWeight h u / u du`. -/
def KWa (h M : ℕ) (lam : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (polyW M lam u) ^ 2 * aWeight h u / u

/-! #### Holomorphy and uniform boundedness of `A0fun`, `zeta(1+z)`, and `C0fun` -/

private def a0Err (p : Nat.Primes) (z : ℂ) : ℂ :=
  -(((p.val : ℂ) ^ (-z) - 1) ^ 2 / ((p.val : ℂ) - 1) ^ 2)

private lemma norm_a0Err_le (p : Nat.Primes) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖a0Err p z‖ ≤ 4 / ((p.val : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have hp1 : (1 : ℝ) ≤ (p.val : ℝ) - 1 := by linarith
  dsimp only [a0Err]
  rw [norm_neg, norm_div, norm_pow, norm_pow]
  have hpow : ‖(p.val : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hnum : ‖(p.val : ℂ) ^ (-z) - 1‖ ≤ 2 := by
    calc ‖(p.val : ℂ) ^ (-z) - 1‖ ≤ ‖(p.val : ℂ) ^ (-z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have hden : ‖(p.val : ℂ) - 1‖ = (p.val : ℝ) - 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hden]
  have hsq : ‖(p.val : ℂ) ^ (-z) - 1‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnum 2; norm_num at this; exact this
  exact div_le_div_of_nonneg_right hsq (by positivity)

private lemma summable_four_div_prime_sub_one_sq :
    Summable (fun p : Nat.Primes => (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (4 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      have := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      exact this.congr fun n => by rw [one_div]
    exact ((summable_nat_add_iff 1).mpr h1).mul_left 4 |>.congr (fun n => by ring)
  have hsub := hnat.comp_injective (i := fun p : Nat.Primes => p.val - 2) (by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    have hp := p.property.two_le
    have hq := q.property.two_le
    omega)
  refine hsub.congr fun p => ?_
  have hp := p.property.two_le
  have hcast : (((p.val - 2 + 1 : ℕ) : ℝ)) = (p.val : ℝ) - 1 := by
    have : p.val - 2 + 1 = p.val - 1 := by omega
    rw [this, Nat.cast_sub (by omega : 1 ≤ p.val), Nat.cast_one]
  dsimp only [Function.comp_def]
  rw [hcast]

private lemma A0fun_eq_tprod_primes (z : ℂ) :
    A0fun z = ∏' p : Nat.Primes, (1 + a0Err p z) := by
  unfold A0fun
  have h1 : (fun n : ℕ => if Nat.Prime n then 1 - ((n : ℂ) ^ (-z) - 1) ^ 2 / ((n : ℂ) - 1) ^ 2 else 1) =
      ({n : ℕ | Nat.Prime n} : Set ℕ).mulIndicator
        (fun n => 1 - ((n : ℂ) ^ (-z) - 1) ^ 2 / ((n : ℂ) - 1) ^ 2) := by
    ext n; by_cases h : Nat.Prime n <;> simp [Set.mulIndicator, h]
  rw [h1, ← tprod_subtype {n : ℕ | Nat.Prime n}]
  refine tprod_congr fun p => ?_
  simp only [a0Err]; ring

lemma multipliable_a0 (z : ℂ) (hz : 0 ≤ z.re) :
    Multipliable (fun p : Nat.Primes => 1 + a0Err p z) :=
  multipliable_one_add_of_summable
    (summable_four_div_prime_sub_one_sq.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => norm_a0Err_le p hz))

lemma differentiableOn_A0fun : DifferentiableOn ℂ A0fun {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hloc : HasProdLocallyUniformlyOn (fun p z => 1 + a0Err p z)
      (fun z => ∏' p, (1 + a0Err p z)) {z : ℂ | 0 < z.re} := by
    refine Summable.hasProdLocallyUniformlyOn_one_add hopen summable_four_div_prime_sub_one_sq
      (Filter.Eventually.of_forall fun p z hz => norm_a0Err_le p (le_of_lt hz)) ?_
    intro p
    refine Continuous.continuousOn ?_
    unfold a0Err
    have hpow : Continuous (fun z : ℂ => (p.val : ℂ) ^ (-z)) :=
      continuous_neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr p.property.ne_zero))
    exact (((hpow.sub continuous_const).pow 2).div_const _).neg
  have hF (p : Nat.Primes) : DifferentiableOn ℂ (fun z => 1 + a0Err p z) {z : ℂ | 0 < z.re} := by
    intro z _
    have hpow : DifferentiableAt ℂ (fun w : ℂ => (p.val : ℂ) ^ (-w)) z :=
      differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr p.property.ne_zero))
    exact (((differentiableAt_const (1 : ℂ)).add
      ((((hpow.sub_const (1 : ℂ)).pow 2).div_const _).neg))).differentiableWithinAt
  have hdiff := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hloc).differentiableOn
    (Filter.Eventually.of_forall fun s => DifferentiableOn.fun_finsetProd (fun p _ => hF p)) hopen
  exact hdiff.congr fun z _ => A0fun_eq_tprod_primes z

/-- Uniform bound for `A0fun` on the closed right half-plane `0 ≤ Re z`. -/
lemma norm_A0fun_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A0fun z‖ ≤ Real.exp (∑' p : Nat.Primes, (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := by
  rw [A0fun_eq_tprod_primes z]
  have hprod := (multipliable_a0 z hz).hasProd
  refine le_of_tendsto hprod.norm (Filter.Eventually.of_forall fun s => ?_)
  have hstep : ∀ p : Nat.Primes, ‖1 + a0Err p z‖ ≤ Real.exp ((4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := by
    intro p
    calc ‖1 + a0Err p z‖ ≤ ‖(1 : ℂ)‖ + ‖a0Err p z‖ := norm_add_le _ _
      _ ≤ 1 + (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2 := by rw [norm_one]; linarith [norm_a0Err_le p hz]
      _ ≤ Real.exp ((4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := by
          linarith [Real.add_one_le_exp ((4 : ℝ) / ((p.val : ℝ) - 1) ^ 2)]
  have hprod_le : ∏ p ∈ s, ‖1 + a0Err p z‖ ≤ ∏ p ∈ s, Real.exp ((4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hstep a) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  calc ∏ p ∈ s, ‖1 + a0Err p z‖
      ≤ ∏ p ∈ s, Real.exp ((4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := hprod_le
    _ = Real.exp (∑ p ∈ s, (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' p : Nat.Primes, (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2) := by
        apply Real.exp_le_exp.mpr
        exact summable_four_div_prime_sub_one_sq.sum_le_tsum s (fun _ _ => by positivity)

/-- Uniform bound for `riemannZeta (1 + z)` when `1/8 ≤ Re z`. -/
lemma norm_riemannZeta_one_add_le {z : ℂ} (hz : 1 / 8 ≤ z.re) :
    ‖riemannZeta (1 + z)‖ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (9 / 8 : ℂ) n‖ := by
  have hre : 1 < (1 + z).re := by simp; linarith
  rw [← LSeries_one_eq_riemannZeta hre]
  have hs1 : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (1 + z) n‖) :=
    (LSeriesSummable_one_iff.mpr hre).norm
  have hs2 : Summable (fun n : ℕ => ‖LSeries.term (1 : ℕ → ℂ) (9 / 8 : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by norm_num)).norm
  refine (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun n => ?_) hs2)
  simp only [LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hre1 : (9 / 8 : ℂ).re ≤ (1 + z).re := by simp; linarith
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    exact Real.rpow_le_rpow_of_exponent_le hn1 hre1

/-- Polynomial growth of `C0fun z` on the line `Re z = 1/8`. -/
lemma norm_C0fun_re_one_eighth :
    ∃ C > 0, ∀ z : ℂ, z.re = 1 / 8 → ‖C0fun z‖ ≤ C * (1 + |z.im|) ^ 2 := by
  set M_A0 : ℝ := Real.exp (∑' p : Nat.Primes, (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2)
  set M_Z : ℝ := ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (9 / 8 : ℂ) n‖
  have hMA0 : 0 < M_A0 := Real.exp_pos _
  have hMZ : 0 ≤ M_Z := tsum_nonneg fun _ => norm_nonneg _
  set C : ℝ := 300 * (M_Z + 1) * M_A0 + 1
  refine ⟨C, by positivity, fun z hz => ?_⟩
  unfold C0fun
  rw [norm_mul, norm_mul]
  have hz1 : ‖riemannZeta (1 + z)‖ ≤ M_Z := norm_riemannZeta_one_add_le (by linarith)
  have hA0 : ‖A0fun z‖ ≤ M_A0 := norm_A0fun_le (by linarith)
  have h1mz_ne : 1 - z ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this
  have h1mz_re : (1 / 8 : ℝ) ≤ (1 - z).re := by simp [hz]; norm_num
  have hreg := GoldbachDensityProgression.zeta_pole_removed_norm_le_on_strip (1 - z) h1mz_re
  have hznorm : (1 / 8 : ℝ) ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z; rw [hz] at this; norm_num at this; exact this
  have h1mz_norm : 1 + ‖1 - z‖ ≤ 2 * (1 + |z.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (1 - z)
    simp only [Complex.sub_re, Complex.one_re, hz, Complex.sub_im, Complex.one_im, zero_sub,
      abs_neg] at h1
    norm_num at h1
    linarith [abs_nonneg z.im]
  have hz2 : ‖riemannZeta (1 - z)‖ ≤ 288 * (1 + |z.im|) ^ 2 := by
    rw [riemannZeta_eq_inv_sub_mul h1mz_ne, norm_mul, norm_inv,
      show (1 - z) - 1 = -z by ring, norm_neg]
    have hinv : ‖z‖⁻¹ ≤ 8 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 8) hznorm
      norm_num at this; exact this
    have hsq : (1 + ‖1 - z‖) ^ 2 ≤ 4 * (1 + |z.im|) ^ 2 := by
      calc (1 + ‖1 - z‖) ^ 2 ≤ (2 * (1 + |z.im|)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1mz_norm 2
        _ = 4 * (1 + |z.im|) ^ 2 := by ring
    calc ‖z‖⁻¹ * ‖riemannZeta₁ (1 - z)‖
        ≤ 8 * (9 * (1 + ‖1 - z‖) ^ 2) := mul_le_mul hinv hreg (norm_nonneg _) (by norm_num)
      _ ≤ 8 * (9 * (4 * (1 + |z.im|) ^ 2)) := by linarith
      _ = 288 * (1 + |z.im|) ^ 2 := by ring
  calc ‖riemannZeta (1 + z)‖ * ‖riemannZeta (1 - z)‖ * ‖A0fun z‖
      ≤ M_Z * (288 * (1 + |z.im|) ^ 2) * M_A0 := by
        refine mul_le_mul (mul_le_mul hz1 hz2 (norm_nonneg _) hMZ) hA0 (norm_nonneg _) (by positivity)
    _ ≤ C * (1 + |z.im|) ^ 2 := by
        dsimp only [C]
        nlinarith [sq_nonneg (1 + |z.im|), mul_nonneg hMZ hMA0.le]

/-! #### Lemma 5.1: Dirichlet series expansion of `DSfun` and functional equation `C0fun = chi * DSfun` -/

/-- Lemma 5.1: for `1 < Re z`, `∑_{k ≥ 1} S_even(k) k^{-z} = D_S(z)`. -/
theorem hasSum_S_even_eq_DSfun {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun k : ℕ => (S_even k : ℂ) * (k : ℂ) ^ (-z)) (DSfun z) := by
  have hexp := Conjectures.TwinPrimes.LeeSingularSeriesDirichletExpansion z hz
  dsimp only at hexp
  have hfun : (fun k : ℕ => if 0 < k ∧ Even k then
      (((2 : ℝ) * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
        ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) : ℝ) : ℂ) *
        (k : ℂ) ^ (-z) else 0) =
      fun k : ℕ => (S_even k : ℂ) * (k : ℂ) ^ (-z) := by
    ext k
    unfold S_even singularSeries twinConst
    split_ifs <;> simp
  rw [hfun] at hexp
  -- Show the Euler product on the RHS of `LeeSingularSeriesDirichletExpansion` equals `DSfun z`!
  suffices hrhs : (2 : ℂ) ^ (1 - z) *
      (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then
        (1 - 1 / ((p : ℂ) - 1) ^ 2) * (1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2)) else 1) *
      riemannZeta z = DSfun z by
    rwa [hrhs] at hexp
  unfold DSfun
  have h1z : 1 < (1 + z).re := by simp; linarith
  have hz0 : 0 ≤ z.re := by linarith
  have hZ1 : HasProd (fun p : Nat.Primes => (1 - (p.val : ℂ) ^ (-(1 + z)))⁻¹) (riemannZeta (1 + z)) :=
    riemannZeta_eulerProduct_hasProd h1z
  have hA0 : HasProd (fun p : Nat.Primes => 1 + a0Err p z) (A0fun z) := by
    rw [A0fun_eq_tprod_primes z]
    exact (multipliable_a0 z hz0).hasProd
  have hprod := hZ1.mul hA0
  -- Identify each local factor at prime `p`
  let F (p : ℕ) : ℂ :=
    if Nat.Prime p ∧ 2 < p then
      (1 - 1 / ((p : ℂ) - 1) ^ 2) * (1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2))
    else if p = 2 then (2 : ℂ) ^ (1 - z)
    else 1
  have hlocal (p : Nat.Primes) :
      (1 - (p.val : ℂ) ^ (-(1 + z)))⁻¹ * (1 + a0Err p z) = F p.val := by
    have hp0 : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    have hp1 : (p.val : ℂ) - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
      have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
      linarith
    have hpow_split : (p.val : ℂ) ^ (-(1 + z)) = (p.val : ℂ) ^ (-z) / (p.val : ℂ) := by
      rw [show -(1 + z) = (-z) + (-1) by ring, Complex.cpow_add _ _ hp0,
        Complex.cpow_neg_one, div_eq_mul_inv]
    have hden_ne : 1 - (p.val : ℂ) ^ (-(1 + z)) ≠ 0 := by
      intro h
      have h1 : (p.val : ℂ) ^ (-(1 + z)) = 1 := (sub_eq_zero.mp h).symm
      have hnorm : ‖(p.val : ℂ) ^ (-(1 + z))‖ = 1 := by rw [h1, norm_one]
      have hp1R : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.neg_re, Complex.add_re, Complex.one_re] at hnorm
      have hlt : (p.val : ℝ) ^ (-(1 + z.re)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1R (by linarith)
      linarith
    by_cases hp2 : p.val = 2
    · have hnot : ¬(Nat.Prime 2 ∧ 2 < 2) := by omega
      simp only [F, hp2, hnot, ↓reduceIte, a0Err, Nat.cast_ofNat] at hpow_split hden_ne ⊢
      have h2pow : (2 : ℂ) ^ (1 - z) = (2 : ℂ) * (2 : ℂ) ^ (-z) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
      rw [inv_mul_eq_iff_eq_mul₀ hden_ne, hpow_split, h2pow]
      have h21 : ((2 : ℂ) - 1) ^ 2 = 1 := by norm_num
      rw [h21, div_one]
      ring
    · have hgt2 : 2 < p.val := by have := p.property.two_le; omega
      have hp2c : (p.val : ℂ) - 2 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        have : (2 : ℝ) < (p.val : ℝ) := by exact_mod_cast hgt2
        linarith
      simp only [F, p.property, hgt2, and_self, ↓reduceIte, a0Err]
      rw [inv_mul_eq_iff_eq_mul₀ hden_ne, hpow_split]
      field_simp [hp0, hp1, hp2c]
      ring
  have hF_nat : HasProd F (riemannZeta (1 + z) * A0fun z) := by
    have hinj : Function.Injective (Subtype.val : Nat.Primes → ℕ) := Subtype.val_injective
    refine (hinj.hasProd_iff ?_).mp (hprod.congr_fun fun p => (hlocal p).symm)
    intro n hn
    have hnp : ¬Nat.Prime n := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
    have hn2 : n ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
    simp [F, hnp, hn2]
  -- Split off factor `p = 2` from `∏' p : ℕ, F p`
  let F_odd (p : ℕ) : ℂ :=
    if Nat.Prime p ∧ 2 < p then
      (1 - 1 / ((p : ℂ) - 1) ^ 2) * (1 + (p : ℂ) ^ (-z) / ((p : ℂ) - 2))
    else 1
  have hF_split : HasProd (fun p : ℕ => if p = 2 then (2 : ℂ) ^ (1 - z) else 1) ((2 : ℂ) ^ (1 - z)) :=
    hasProd_ite_eq 2 ((2 : ℂ) ^ (1 - z))
  have hF_odd_eq (p : ℕ) : F p = (if p = 2 then (2 : ℂ) ^ (1 - z) else 1) * F_odd p := by
    dsimp only [F, F_odd]
    by_cases h2 : p = 2
    · subst h2; simp
    · simp [h2]
  have h2ne : (2 : ℂ) ^ (1 - z) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hF_odd_prod : HasProd F_odd ((riemannZeta (1 + z) * A0fun z) / (2 : ℂ) ^ (1 - z)) := by
    have hdiv := hF_nat.div₀ hF_split h2ne
    refine hdiv.congr_fun fun p => ?_
    rw [hF_odd_eq p]
    by_cases h2 : p = 2
    · subst h2; simp [F_odd]
    · simp [h2]
  have hodd_tprod : (∏' p : ℕ, F_odd p) = (riemannZeta (1 + z) * A0fun z) / (2 : ℂ) ^ (1 - z) :=
    hF_odd_prod.tprod_eq
  change (2 : ℂ) ^ (1 - z) * (∏' p : ℕ, F_odd p) * riemannZeta z = _
  rw [hodd_tprod, mul_div_cancel₀ _ h2ne]
  ring

/-- Functional equation: `C0fun z = chiOneSub z * DSfun z` for `0 < Re z`, `z ≠ 1`. -/
lemma C0fun_eq_chiOneSub_mul_DSfun {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    C0fun z = chiOneSub z * DSfun z := by
  have hne_neg : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n h; have := congrArg Complex.re h; simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := riemannZeta_one_sub hne_neg hz1
  unfold C0fun chiOneSub DSfun
  rw [hfe]
  ring

/-! #### Lemma 5.2: `PhiFun h sgn z = chiOneSub z * Gfun h sgn (1 - z)` for `0 < Re z < 1` -/

private lemma integrableOn_cexp_neg_mul_cpow {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    IntegrableOn (fun v : ℝ => Complex.exp (-w * (v : ℂ)) * (v : ℂ) ^ (z - 1)) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun v : ℝ => Complex.exp (-w * (v : ℂ)) * (v : ℂ) ^ (z - 1)) (Set.Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    · intro v hv
      have hv0 : 0 < v := hv
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simp [hv0]))).continuousWithinAt
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (z.re - 1)) (Set.Ioi 0) volume :=
    Real.GammaIntegral_convergent hz
  have hscaled : IntegrableOn (fun v : ℝ => Real.exp (-(w.re * v)) * (w.re * v) ^ (z.re - 1)) (Set.Ioi 0) volume := by
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => Real.exp (-u) * u ^ (z.re - 1))
      (c := 0) hw).mpr (by simpa [mul_zero] using hG)
    exact hcomp
  have hdom : IntegrableOn (fun v : ℝ => (w.re ^ (-(z.re - 1))) * (Real.exp (-(w.re * v)) * (w.re * v) ^ (z.re - 1)))
      (Set.Ioi 0) volume := hscaled.const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv0 : 0 < v := hv
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
  have hre1 : (-w * (v : ℂ)).re = -(w.re * v) := by simp
  have hre2 : (z - 1).re = z.re - 1 := by simp
  rw [hre1, hre2, Real.mul_rpow hw.le hv0.le]
  have hcancel : w.re ^ (-(z.re - 1)) * w.re ^ (z.re - 1) = 1 := by
    rw [← Real.rpow_add hw, neg_add_cancel, Real.rpow_zero]
  have hle : Real.exp (-(w.re * v)) * v ^ (z.re - 1) =
      w.re ^ (-(z.re - 1)) * (Real.exp (-(w.re * v)) * (w.re ^ (z.re - 1) * v ^ (z.re - 1))) := by
    linear_combination -(Real.exp (-(w.re * v)) * v ^ (z.re - 1)) * hcancel
  exact hle.le

/-- Complex Laplace-Mellin transform: `∫_0^∞ e^{-wv} v^{z - 1} dv = w^{-z} Γ(z)` for `Re w > 0, Re z > 0`. -/
lemma integral_cexp_neg_mul_cpow {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-w * (v : ℂ)) * (v : ℂ) ^ (z - 1) =
      w ^ (-z) * Complex.Gamma z := by
  let U : Set ℂ := {u : ℂ | 0 < u.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let LHS (u : ℂ) : ℂ := ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-u * (v : ℂ)) * (v : ℂ) ^ (z - 1)
  let RHS (u : ℂ) : ℂ := u ^ (-z) * Complex.Gamma z
  -- 1. Real positive `r > 0`: real scaling gives `LHS r = RHS r`
  have hreal (r : ℝ) (hr : 0 < r) : LHS (r : ℂ) = RHS (r : ℂ) := by
    dsimp only [LHS, RHS]
    rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (z - 1)) (0 : ℝ) hr
    simp only [mul_zero] at hsub
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hcongr : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(r : ℂ) * (v : ℂ)) * (v : ℂ) ^ (z - 1) =
        ∫ v in Set.Ioi (0 : ℝ), ((r : ℂ) ^ (1 - z)) *
          (((Real.exp (-(r * v)) : ℝ) : ℂ) * ((r * v : ℝ) : ℂ) ^ (z - 1)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := hv
      have h1 : Complex.exp (-(r : ℂ) * (v : ℂ)) = ((Real.exp (-(r * v)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have h2 : ((r * v : ℝ) : ℂ) ^ (z - 1) = (r : ℂ) ^ (z - 1) * (v : ℂ) ^ (z - 1) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hv0.le]
      have h3 : (r : ℂ) ^ (1 - z) * (r : ℂ) ^ (z - 1) = 1 := by
        rw [← Complex.cpow_add _ _ hrC, show (1 - z) + (z - 1) = 0 by ring, Complex.cpow_zero]
      rw [h1, h2]
      linear_combination -(((Real.exp (-(r * v)) : ℝ) : ℂ) * (v : ℂ) ^ (z - 1)) * h3
    rw [hcongr, integral_const_mul, hsub]
    have hmul : (r : ℂ) ^ (1 - z) * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ (-z) := by
      rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hrC]
      congr 1; ring
    rw [Complex.real_smul]
    calc (r : ℂ) ^ (1 - z) * (((r⁻¹ : ℝ) : ℂ) * ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1))
        = ((r : ℂ) ^ (1 - z) * ((r⁻¹ : ℝ) : ℂ)) * ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1) := by ring
      _ = (r : ℂ) ^ (-z) * ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1) := by rw [hmul]
  -- 2. Analyticity of LHS and RHS on U = {0 < Re u}
  have hRHS_an : AnalyticOnNhd ℂ RHS U := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) hU_open
    have hslit : u ∈ Complex.slitPlane := Or.inl hu
    exact ((hasDerivAt_id u).cpow_const hslit |>.differentiableAt.mul_const (Complex.Gamma z)).differentiableWithinAt
  have hLHS_an : AnalyticOnNhd ℂ LHS U := by
    refine DifferentiableOn.analyticOnNhd (fun u₀ hu₀ => ?_) hU_open
    have hrad : 0 < u₀.re / 2 := half_pos hu₀
    have hball : Metric.ball u₀ (u₀.re / 2) ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hrad
    have hdom_int : IntegrableOn (fun v : ℝ => Real.exp (-(u₀.re / 2 * v)) * v ^ z.re) (Set.Ioi 0) volume := by
      have hG := Real.GammaIntegral_convergent (show 0 < z.re + 1 by linarith)
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ => Real.exp (-u) * u ^ (z.re + 1 - 1)) (c := 0) hrad).mpr (by simpa [mul_zero] using hG)
      refine (hcomp.const_mul ((u₀.re / 2) ^ (-z.re))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      simp only [add_sub_cancel_right]
      rw [Real.mul_rpow hrad.le hv0.le]
      have hc : (u₀.re / 2) ^ (-z.re) * (u₀.re / 2) ^ z.re = 1 := by
        rw [← Real.rpow_add hrad, neg_add_cancel, Real.rpow_zero]
      linear_combination (Real.exp (-(u₀.re / 2 * v)) * v ^ z.re) * hc
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi 0))
      (s := Metric.ball u₀ (u₀.re / 2))
      (F := fun u (v : ℝ) => Complex.exp (-u * (v : ℂ)) * (v : ℂ) ^ (z - 1))
      (F' := fun u (v : ℝ) => -(v : ℂ) * Complex.exp (-u * (v : ℂ)) * (v : ℂ) ^ (z - 1))
      (bound := fun v : ℝ => Real.exp (-(u₀.re / 2 * v)) * v ^ z.re)
      (x₀ := u₀) hball
      (Filter.Eventually.of_forall fun u => by
        have hc : ContinuousOn (fun v : ℝ => Complex.exp (-u * (v : ℂ)) * (v : ℂ) ^ (z - 1)) (Set.Ioi 0) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
            (fun v hv => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
              (Or.inl (by simp [show 0 < v from hv]))).continuousWithinAt)
        exact hc.aestronglyMeasurable measurableSet_Ioi)
      (integrableOn_cexp_neg_mul_cpow hu₀ hz)
      (by
        have hc : ContinuousOn (fun v : ℝ => -(v : ℂ) * Complex.exp (-u₀ * (v : ℂ)) * (v : ℂ) ^ (z - 1)) (Set.Ioi 0) :=
          ((Complex.continuous_ofReal.neg.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousOn).mul
            (fun v hv => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
              (Or.inl (by simp [show 0 < v from hv]))).continuousWithinAt)
        exact hc.aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv u hu
        have hv0 : 0 < v := hv
        have hure : u₀.re / 2 ≤ u.re := by
          have h1 := Complex.abs_re_le_norm (u - u₀)
          rw [Complex.sub_re] at h1
          have h2 : ‖u - u₀‖ < u₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          linarith [(abs_le.mp (h1.trans h2.le)).1]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hv0.le,
          Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hv0]
        have hre1 : (-u * (v : ℂ)).re = -(u.re * v) := by simp
        have hre2 : (z - 1).re = z.re - 1 := by simp
        rw [hre1, hre2]
        have hexp : Real.exp (-(u.re * v)) ≤ Real.exp (-(u₀.re / 2 * v)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hvpow : v * v ^ (z.re - 1) = v ^ z.re := by
          nth_rw 1 [← Real.rpow_one v]
          rw [← Real.rpow_add hv0]; ring_nf
        calc v * Real.exp (-(u.re * v)) * v ^ (z.re - 1)
            = Real.exp (-(u.re * v)) * (v * v ^ (z.re - 1)) := by ring
          _ = Real.exp (-(u.re * v)) * v ^ z.re := by rw [hvpow]
          _ ≤ Real.exp (-(u₀.re / 2 * v)) * v ^ z.re :=
              mul_le_mul_of_nonneg_right hexp (by positivity))
      hdom_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ u _
        have h1 : HasDerivAt (fun s : ℂ => -s * (v : ℂ)) (-(v : ℂ)) u := by
          simpa using (hasDerivAt_id u).neg.mul_const (v : ℂ)
        have h2 := h1.cexp.mul_const ((v : ℂ) ^ (z - 1))
        exact h2.congr_deriv (by ring))
    exact hd.2.differentiableAt.differentiableWithinAt
  -- 3. Identity principle from accumulation point `1 ∈ U` along the positive real axis
  have hfreq : ∃ᶠ u in 𝓝[≠] (1 : ℂ), LHS u = RHS u := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [Metric.mem_nhdsWithin_iff] at hS
    obtain ⟨ε, hε, hsub⟩ := hS
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, hreal (1 + ε / 2) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub1 : ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro h; have := congrArg Complex.re h; simp at this; linarith
  exact hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hU_conn (by simp [U]) hfreq hw

private lemma tendsto_PhiFun_reg {h : ℕ} {sgn : ℝ}
    {z : ℂ} (hz0 : 0 < z.re) :
    Tendsto (fun a : ℝ =>
        ∫ v in Set.Ioi (0 : ℝ), ((Real.exp (-(a * v)) : ℝ) : ℂ) * (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (PhiFun h sgn z)) := by
  obtain ⟨M_phi, hMphi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (h : ℝ) + 1 / 4)).exists_bound_of_continuousOn
    (continuous_phiFun h sgn).continuousOn
  set M_p : ℝ := max M_phi 1
  have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdom_int : IntegrableOn (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1)) (Set.Ioi 0) volume := by
    have hIoc : IntegrableOn (fun v : ℝ => M_p * v ^ (z.re - 1)) (Set.Ioc 0 ((h : ℝ) + 1 / 4)) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < z.re - 1) |>.1).const_mul M_p
    have hsupp : ∀ v ∈ Set.Ioi (0 : ℝ), v ∉ Set.Ioc 0 ((h : ℝ) + 1 / 4) →
        |phiFun h sgn v| * v ^ (z.re - 1) = 0 := by
      intro v hv hnot
      have hgt : (h : ℝ) + 1 / 4 < v := by
        rw [Set.mem_Ioc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · exact False.elim (h1 hv)
        · exact not_le.mp h2
      rw [phiFun_eq_zero_of_abs_ge h sgn (by rw [abs_of_pos hv]; exact hgt.le), abs_zero, zero_mul]
    have hmeas_fun : AEStronglyMeasurable (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1))
        (volume.restrict (Set.Ioi 0)) := by
      have hc : ContinuousOn (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1)) (Set.Ioi 0) :=
        (continuous_phiFun h sgn).abs.continuousOn.mul
          (fun v hv => (Real.continuousAt_rpow_const v (z.re - 1) (Or.inl (ne_of_gt hv))).continuousWithinAt)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have hIoc_sub : IntegrableOn (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1))
        (Set.Ioc 0 ((h : ℝ) + 1 / 4)) volume := by
      refine hIoc.mono' (hmeas_fun.mono_set (fun v hv => hv.1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv.1.le _))]
      have hbd : |phiFun h sgn v| ≤ M_p := by
        have := hMphi v ⟨hv.1.le, hv.2⟩
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hv.1.le _)
    have hae : EqOn (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1))
        ((Set.Ioc 0 ((h : ℝ) + 1 / 4)).indicator (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1)))
        (Set.Ioi 0) := by
      intro v hv
      by_cases hm : v ∈ Set.Ioc 0 ((h : ℝ) + 1 / 4)
      · dsimp only; rw [Set.indicator_of_mem hm]
      · dsimp only; rw [Set.indicator_of_notMem hm, hsupp v hv hm]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr hIoc_sub).integrableOn.congr_fun
      (fun v hv => (hae hv).symm) measurableSet_Ioi
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => |phiFun h sgn v| * v ^ (z.re - 1)) ?_ ?_ hdom_int ?_
  · filter_upwards with a
    have hc : ContinuousOn (fun v : ℝ => ((Real.exp (-(a * v)) : ℝ) : ℂ) * (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1))
        (Set.Ioi 0) :=
      (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
        (Complex.continuous_ofReal.comp (continuous_phiFun h sgn))).continuousOn).mul
        (fun v hv => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Or.inl (by simp [show 0 < v from hv]))).continuousWithinAt)
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have ha0 : 0 < a := ha
    have hv0 : 0 < v := hv
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.sub_re, Complex.one_re]
    have hexp : Real.exp (-(a * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-(a * v)) * |phiFun h sgn v| * v ^ (z.re - 1)
        ≤ 1 * |phiFun h sgn v| * v ^ (z.re - 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (abs_nonneg _))
            (Real.rpow_nonneg hv0.le _)
      _ = |phiFun h sgn v| * v ^ (z.re - 1) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    have h1 : Tendsto (fun a : ℝ => ((Real.exp (-(a * v)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun a : ℝ => ((Real.exp (-(a * v)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (h1.mul_const (phiFun h sgn v : ℂ)).mul_const ((v : ℂ) ^ (z - 1))

private lemma PhiFun_reg_eq_gamma_integral {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {z : ℂ} (hz0 : 0 < z.re) {a : ℝ} (ha : 0 < a) :
    (∫ v in Set.Ioi (0 : ℝ), ((Real.exp (-(a * v)) : ℝ) : ℂ) * (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1)) =
      Complex.Gamma z * ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) *
        ((((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) + (((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z))) := by
  -- Express phiFun v = 2 ∫_0^∞ gFun t * cos(2π v t) dt
  have hphi_eq (v : ℝ) : (phiFun h sgn v : ℂ) =
      2 * ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) * (Real.cos (2 * Real.pi * v * t) : ℂ) := by
    have hcos := integral_Ioi_gFun_cos (h := h) hsgn v
    have h2 : phiFun h sgn v = 2 * ∫ t in Set.Ioi (0 : ℝ), gFun h sgn t * Real.cos (2 * Real.pi * v * t) := by
      linarith
    rw [h2, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hcast : ((∫ t in Set.Ioi (0 : ℝ), gFun h sgn t * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ((gFun h sgn t * Real.cos (2 * Real.pi * v * t) : ℝ) : ℂ) :=
      (integral_ofReal (μ := volume.restrict (Set.Ioi 0))
        (f := fun t : ℝ => gFun h sgn t * Real.cos (2 * Real.pi * v * t))).symm
    rw [hcast]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; rfl
  have hrew1 : (∫ v in Set.Ioi (0 : ℝ), ((Real.exp (-(a * v)) : ℝ) : ℂ) * (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1)) =
      2 * ∫ v in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        ((Real.exp (-(a * v)) : ℝ) : ℂ) * (v : ℂ) ^ (z - 1) *
          ((gFun h sgn t : ℂ) * (Real.cos (2 * Real.pi * v * t) : ℂ)) := by
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [hphi_eq v, mul_assoc, ← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  -- Joint integrability for Fubini on Ioi 0 × Ioi 0
  have hFub : Integrable (Function.uncurry fun v t : ℝ =>
      ((Real.exp (-(a * v)) : ℝ) : ℂ) * (v : ℂ) ^ (z - 1) *
        ((gFun h sgn t : ℂ) * (Real.cos (2 * Real.pi * v * t) : ℂ)))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    have hv_int : Integrable (fun v : ℝ => Real.exp (-(a * v)) * v ^ (z.re - 1))
        (volume.restrict (Set.Ioi 0)) := by
      have hG := Real.GammaIntegral_convergent hz0
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ => Real.exp (-u) * u ^ (z.re - 1)) (c := 0) ha).mpr (by simpa [mul_zero] using hG)
      refine (hcomp.const_mul (a ^ (-(z.re - 1)))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      rw [Real.mul_rpow ha.le hv0.le]
      have hc : a ^ (-(z.re - 1)) * a ^ (z.re - 1) = 1 := by
        rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
      linear_combination (Real.exp (-(a * v)) * v ^ (z.re - 1)) * hc
    have ht_int : Integrable (gFun h sgn) (volume.restrict (Set.Ioi 0)) :=
      (integrable_gFun (h := h) hsgn).integrableOn
    have hdom := hv_int.mul_prod ht_int
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ((Real.exp (-(a * p.1)) : ℝ) : ℂ) * (p.1 : ℂ) ^ (z - 1) *
          ((gFun h sgn p.2 : ℂ) * (Real.cos (2 * Real.pi * p.1 * p.2) : ℂ)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
      · exact (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg)).continuousOn
      · intro p hp
        have hp0 : 0 < p.1 := hp.1
        exact ((Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt).cpow
          continuousAt_const (Or.inl (by simp [hp0]))).continuousWithinAt
      · exact (Complex.continuous_ofReal.comp ((continuous_gFun h sgn).comp continuous_snd)).continuousOn
      · exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
          ((continuous_const.mul continuous_fst).mul continuous_snd))).continuousOn
    have hs : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    have hmeas_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
        (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      MeasureTheory.Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
    refine hdom.mono' ?_ ?_
    · rw [hmeas_eq]
      exact hcont.aestronglyMeasurable (μ := volume.prod volume) hs
    · rw [hmeas_eq]
      filter_upwards [ae_restrict_mem hs] with p hp
      have hv0 : 0 < p.1 := hp.1
      change ‖((Real.exp (-(a * p.1)) : ℝ) : ℂ) * (p.1 : ℂ) ^ (z - 1) *
        ((gFun h sgn p.2 : ℂ) * (Real.cos (2 * Real.pi * p.1 * p.2) : ℂ))‖ ≤
        (Real.exp (-(a * p.1)) * p.1 ^ (z.re - 1)) * gFun h sgn p.2
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.sub_re, Complex.one_re,
        Real.norm_of_nonneg (gFun_nonneg hsgn _), Real.norm_eq_abs]
      have hcos : |Real.cos (2 * Real.pi * p.1 * p.2)| ≤ 1 := Real.abs_cos_le_one _
      calc Real.exp (-(a * p.1)) * p.1 ^ (z.re - 1) * (gFun h sgn p.2 * |Real.cos (2 * Real.pi * p.1 * p.2)|)
          ≤ Real.exp (-(a * p.1)) * p.1 ^ (z.re - 1) * (gFun h sgn p.2 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (gFun_nonneg hsgn _)) (by positivity)
        _ = (Real.exp (-(a * p.1)) * p.1 ^ (z.re - 1)) * gFun h sgn p.2 := by ring
  rw [hrew1, MeasureTheory.integral_integral_swap hFub, ← integral_const_mul, ← integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  let w₁ : ℂ := (a : ℂ) - 2 * Real.pi * (t : ℂ) * I
  let w₂ : ℂ := (a : ℂ) + 2 * Real.pi * (t : ℂ) * I
  have hw₁ : 0 < w₁.re := by simp [w₁, ha]
  have hw₂ : 0 < w₂.re := by simp [w₂, ha]
  have hsplit_v : (fun v : ℝ => ((Real.exp (-(a * v)) : ℝ) : ℂ) * (v : ℂ) ^ (z - 1) *
        ((gFun h sgn t : ℂ) * (Real.cos (2 * Real.pi * v * t) : ℂ))) =
      fun v : ℝ => ((gFun h sgn t : ℂ) / 2) *
        (Complex.exp (-w₁ * (v : ℂ)) * (v : ℂ) ^ (z - 1) +
          Complex.exp (-w₂ * (v : ℂ)) * (v : ℂ) ^ (z - 1)) := by
    ext v
    have hcos : (Real.cos (2 * Real.pi * v * t) : ℂ) =
        (Complex.exp (2 * Real.pi * (v : ℂ) * (t : ℂ) * I) +
          Complex.exp (-2 * Real.pi * (v : ℂ) * (t : ℂ) * I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      have ha1 : ((2 * Real.pi * v * t : ℝ) : ℂ) * I = 2 * Real.pi * (v : ℂ) * (t : ℂ) * I := by
        push_cast; ring
      have ha2 : -((2 * Real.pi * v * t : ℝ) : ℂ) * I = -2 * Real.pi * (v : ℂ) * (t : ℂ) * I := by
        push_cast; ring
      rw [ha1, ha2]
    have hexp1 : ((Real.exp (-(a * v)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * (v : ℂ) * (t : ℂ) * I) =
        Complex.exp (-w₁ * (v : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [w₁]; push_cast; ring
    have hexp2 : ((Real.exp (-(a * v)) : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * (v : ℂ) * (t : ℂ) * I) =
        Complex.exp (-w₂ * (v : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [w₂]; push_cast; ring
    rw [hcos]
    linear_combination ((gFun h sgn t : ℂ) * (v : ℂ) ^ (z - 1) / 2) * (hexp1 + hexp2)
  rw [hsplit_v, integral_const_mul,
    integral_add (integrableOn_cexp_neg_mul_cpow hw₁ hz0) (integrableOn_cexp_neg_mul_cpow hw₂ hz0),
    integral_cexp_neg_mul_cpow hw₁ hz0, integral_cexp_neg_mul_cpow hw₂ hz0]
  ring

private lemma cpow_imag_add_conj {t : ℝ} (ht0 : 0 < t) (z : ℂ) :
    (-(2 * (Real.pi : ℂ) * (t : ℂ) * I)) ^ (-z) + (2 * (Real.pi : ℂ) * (t : ℂ) * I) ^ (-z) =
      2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.cos ((Real.pi : ℂ) * z / 2) * (t : ℂ) ^ (-z) := by
  have h2pit : 0 < 2 * Real.pi * t := by positivity
  have hpos_val : (2 * (Real.pi : ℂ) * (t : ℂ) * I) ^ (-z) =
      ((2 * Real.pi * t : ℝ) : ℂ) ^ (-z) * Complex.exp (-((Real.pi : ℂ) * z / 2) * I) := by
    have heq : (2 * (Real.pi : ℂ) * (t : ℂ) * I) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
    have hne1 : ((2 * Real.pi * t : ℝ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr h2pit.ne') I_ne_zero
    have hne2 : ((2 * Real.pi * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pit.ne'
    have hexp : Complex.exp (Complex.log I * -z) = Complex.exp (-((Real.pi : ℂ) * z / 2) * I) := by
      rw [Complex.log_I]; congr 1; push_cast; ring
    rw [heq, Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2,
      Complex.log_ofReal_mul h2pit I_ne_zero, Complex.ofReal_log h2pit.le, add_mul,
      Complex.exp_add, hexp]
  have hneg_val : (-(2 * (Real.pi : ℂ) * (t : ℂ) * I)) ^ (-z) =
      ((2 * Real.pi * t : ℝ) : ℂ) ^ (-z) * Complex.exp (((Real.pi : ℂ) * z / 2) * I) := by
    have heq : -(2 * (Real.pi : ℂ) * (t : ℂ) * I) = ((2 * Real.pi * t : ℝ) : ℂ) * (-I) := by push_cast; ring
    have hne1 : ((2 * Real.pi * t : ℝ) : ℂ) * (-I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr h2pit.ne') (neg_ne_zero.mpr I_ne_zero)
    have hne2 : ((2 * Real.pi * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pit.ne'
    have hexp : Complex.exp (Complex.log (-I) * -z) = Complex.exp (((Real.pi : ℂ) * z / 2) * I) := by
      rw [Complex.log_neg_I]; congr 1; push_cast; ring
    rw [heq, Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2,
      Complex.log_ofReal_mul h2pit (neg_ne_zero.mpr I_ne_zero), Complex.ofReal_log h2pit.le, add_mul,
      Complex.exp_add, hexp]
  have hsplit : ((2 * Real.pi * t : ℝ) : ℂ) ^ (-z) = (2 * (Real.pi : ℂ)) ^ (-z) * (t : ℂ) ^ (-z) := by
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) ht0.le, h2pi]
  rw [hpos_val, hneg_val, hsplit, Complex.cos]
  ring

private lemma tendsto_gamma_integral_chiOneSub {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    Tendsto (fun a : ℝ => Complex.Gamma z *
        ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) *
          ((((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) + (((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z))))
      (𝓝[>] (0 : ℝ)) (𝓝 (chiOneSub z * Gfun h sgn (1 - z))) := by
  set B_z : ℝ := 2 * (2 * Real.pi) ^ (-z.re) * Real.exp (|z.im| * (Real.pi / 2))
  have hBz_pos : 0 < B_z := by positivity
  have hdom_t : IntegrableOn (fun t : ℝ => B_z * (gFun h sgn t * t ^ (-z.re))) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => gFun h sgn t * t ^ (-z.re)) (Set.Ioi 0) volume := by
      have hcont : ContinuousOn (fun t : ℝ => gFun h sgn t * t ^ (-z.re)) (Set.Ioi 0) :=
        (continuous_gFun h sgn).continuousOn.mul
          (fun t ht => (Real.continuousAt_rpow_const t (-z.re) (Or.inl (ne_of_gt ht))).continuousWithinAt)
      refine ((integrable_inv_one_add_sq.const_mul 200).integrableOn).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn t) (Real.rpow_nonneg ht0.le _))]
      by_cases ht1 : t ≤ 1
      · have hpow : t ^ (2 : ℝ) * t ^ (-z.re) ≤ 1 := by
          rw [← Real.rpow_add ht0]
          exact Real.rpow_le_one ht0.le ht1 (by linarith)
        have hg := gFun_le_sq (h := h) hsgn t
        have hsq : 1 + t ^ 2 ≤ 2 := by nlinarith
        have hinv : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
        calc gFun h sgn t * t ^ (-z.re) ≤ (2 * t ^ 2) * t ^ (-z.re) :=
              mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg ht0.le _)
          _ = 2 * (t ^ (2 : ℝ) * t ^ (-z.re)) := by norm_cast; ring
          _ ≤ 2 * 1 := by linarith
          _ ≤ 200 * (1 + t ^ 2)⁻¹ := by linarith
      · push Not at ht1
        have hpow : t ^ (-z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
        have hg := gFun_le_quartic (h := h) hsgn t
        have hge1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
        have hsq : (1 + t ^ 2)⁻¹ ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
          have := inv_le_one_of_one_le₀ hge1
          nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)]
        calc gFun h sgn t * t ^ (-z.re) ≤ (200 / (1 + t ^ 2) ^ 2) * 1 :=
              mul_le_mul hg hpow (Real.rpow_nonneg ht0.le _) (by positivity)
          _ = 200 * (1 + t ^ 2)⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow, mul_one]
          _ ≤ 200 * (1 + t ^ 2)⁻¹ := by linarith
    exact h1.const_mul B_z
  have hcpow_bd (a t : ℝ) (ha : 0 < a) (ht : 0 < t) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ‖((a : ℂ) + s * (2 * Real.pi * (t : ℂ) * I)) ^ (-z)‖ ≤
        (2 * Real.pi) ^ (-z.re) * Real.exp (|z.im| * (Real.pi / 2)) * t ^ (-z.re) := by
    let w : ℂ := (a : ℂ) + s * (2 * Real.pi * (t : ℂ) * I)
    have hwre : w.re = a := by simp [w]
    have hwim : w.im = s * (2 * Real.pi * t) := by simp [w]
    have hwne : w ≠ 0 := by intro h; have := congrArg Complex.re h; simp [hwre] at this; linarith
    rw [Complex.norm_cpow_of_ne_zero hwne, Complex.neg_re, Complex.neg_im, mul_neg,
      Real.exp_neg, div_inv_eq_mul, mul_comm w.arg z.im]
    have hnorm_lb : 2 * Real.pi * t ≤ ‖w‖ := by
      have h1 := Complex.abs_im_le_norm w
      rw [hwim, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * t)] at h1
      rcases hs with rfl | rfl <;> simpa using h1
    have harg : |w.arg| ≤ Real.pi / 2 := by
      have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hwre]; exact ha))
      exact h.le
    have hpow_le : ‖w‖ ^ (-z.re) ≤ (2 * Real.pi * t) ^ (-z.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_lb (by linarith)
    have hexp_le : Real.exp (z.im * w.arg) ≤ Real.exp (|z.im| * (Real.pi / 2)) := by
      apply Real.exp_le_exp.mpr
      calc z.im * w.arg ≤ |z.im * w.arg| := le_abs_self _
        _ = |z.im| * |w.arg| := abs_mul _ _
        _ ≤ |z.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
    rw [Real.mul_rpow (by positivity) ht.le] at hpow_le
    calc ‖w‖ ^ (-z.re) * Real.exp (z.im * w.arg)
        ≤ ((2 * Real.pi) ^ (-z.re) * t ^ (-z.re)) * Real.exp (|z.im| * (Real.pi / 2)) :=
          mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 * Real.pi) ^ (-z.re) * Real.exp (|z.im| * (Real.pi / 2)) * t ^ (-z.re) := by ring
  have hlim_int : Tendsto (fun a : ℝ => ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) *
        ((((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) + (((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z))))
      (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) *
        (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.cos ((Real.pi : ℂ) * z / 2) * (t : ℂ) ^ (-z)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => B_z * (gFun h sgn t * t ^ (-z.re))) ?_ ?_ hdom_t ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha0 : 0 < a := ha
      have hc : ContinuousOn (fun t : ℝ => (gFun h sgn t : ℂ) *
          ((((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) + (((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z))))
          (Set.Ioi 0) := by
        refine (Complex.continuous_ofReal.comp (continuous_gFun h sgn)).continuousOn.mul (ContinuousOn.add ?_ ?_)
        · intro t _
          have h1 : ContinuousAt (fun x : ℝ => (a : ℂ) - 2 * Real.pi * (x : ℂ) * I) t :=
            (continuous_const.sub ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousAt
          exact (h1.cpow continuousAt_const (Or.inl (by simp [ha0]))).continuousWithinAt
        · intro t _
          have h1 : ContinuousAt (fun x : ℝ => (a : ℂ) + 2 * Real.pi * (x : ℂ) * I) t :=
            (continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousAt
          exact (h1.cpow continuousAt_const (Or.inl (by simp [ha0]))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with a ha
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ha0 : 0 < a := ha
      have ht0 : 0 < t := ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gFun_nonneg hsgn t)]
      have hb1 := hcpow_bd a t ha0 ht0 (-1) (Or.inr rfl)
      have hb2 := hcpow_bd a t ha0 ht0 1 (Or.inl rfl)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul, ← sub_eq_add_neg] at hb1 hb2
      have hsum : ‖((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z) + ((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z)‖ ≤
          B_z * t ^ (-z.re) := by
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (2 * Real.pi) ^ (-z.re) * Real.exp (|z.im| * (Real.pi / 2)) * t ^ (-z.re) +
              (2 * Real.pi) ^ (-z.re) * Real.exp (|z.im| * (Real.pi / 2)) * t ^ (-z.re) :=
              (add_le_add hb1 hb2)
          _ = B_z * t ^ (-z.re) := by dsimp only [B_z]; ring
      calc gFun h sgn t * ‖_‖ ≤ gFun h sgn t * (B_z * t ^ (-z.re)) :=
            mul_le_mul_of_nonneg_left hsum (gFun_nonneg hsgn t)
        _ = B_z * (gFun h sgn t * t ^ (-z.re)) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have h2pit : 0 < 2 * Real.pi * t := by positivity
      have hpos_slit : (2 * (Real.pi : ℂ) * (t : ℂ) * I) ∈ Complex.slitPlane :=
        Or.inr (by simp; linarith)
      have hneg_slit : -(2 * (Real.pi : ℂ) * (t : ℂ) * I) ∈ Complex.slitPlane :=
        Or.inr (by simp; linarith)
      have hlim1 : Tendsto (fun a : ℝ => ((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) (𝓝[>] 0)
          (𝓝 ((-(2 * (Real.pi : ℂ) * (t : ℂ) * I)) ^ (-z))) := by
        have hc : ContinuousAt (fun a : ℝ => ((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) 0 :=
          (Complex.continuous_ofReal.sub continuous_const).continuousAt.cpow continuousAt_const
            (by simpa using hneg_slit)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun a : ℝ => ((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z)) (𝓝[>] 0)
          (𝓝 ((2 * (Real.pi : ℂ) * (t : ℂ) * I) ^ (-z))) := by
        have hc : ContinuousAt (fun a : ℝ => ((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z)) 0 :=
          (Complex.continuous_ofReal.add continuous_const).continuousAt.cpow continuousAt_const
            (by simpa using hpos_slit)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [← cpow_imag_add_conj ht0 z]
      exact (hlim1.add hlim2).const_mul (gFun h sgn t : ℂ)
  have hmul_lim := hlim_int.const_mul (Complex.Gamma z)
  have htarget : Complex.Gamma z * ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) *
        (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.cos ((Real.pi : ℂ) * z / 2) * (t : ℂ) ^ (-z)) =
      chiOneSub z * Gfun h sgn (1 - z) := by
    unfold chiOneSub Gfun
    have hrearr : (fun t : ℝ => (gFun h sgn t : ℂ) *
          (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.cos ((Real.pi : ℂ) * z / 2) * (t : ℂ) ^ (-z))) =
        fun t : ℝ => (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.cos ((Real.pi : ℂ) * z / 2)) *
          ((gFun h sgn t : ℂ) * (t : ℂ) ^ ((1 - z) - 1)) := by
      ext t
      have hexp : (-z : ℂ) = (1 - z) - 1 := by ring
      rw [hexp]; ring
    rw [hrearr, integral_const_mul]
    ring
  rwa [htarget] at hmul_lim

/-- Lemma 5.2 (on `0 < Re z < 1`): `PhiFun h sgn z = chiOneSub z * Gfun h sgn (1 - z)`. -/
theorem PhiFun_eq_chiOneSub_mul_Gfun {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    PhiFun h sgn z = chiOneSub z * Gfun h sgn (1 - z) := by
  have hlim_LHS := tendsto_PhiFun_reg (h := h) (sgn := sgn) hz0
  have hcongr : (fun a : ℝ => ∫ v in Set.Ioi (0 : ℝ),
        ((Real.exp (-(a * v)) : ℝ) : ℂ) * (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun a : ℝ => Complex.Gamma z * ∫ t in Set.Ioi (0 : ℝ), (gFun h sgn t : ℂ) *
        ((((a : ℂ) - 2 * Real.pi * (t : ℂ) * I) ^ (-z)) + (((a : ℂ) + 2 * Real.pi * (t : ℂ) * I) ^ (-z))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact PhiFun_reg_eq_gamma_integral hsgn hz0 ha
  have hlim_RHS := (tendsto_gamma_integral_chiOneSub hsgn hz0 hz1).congr' hcongr.symm
  exact tendsto_nhds_unique hlim_LHS hlim_RHS

/-! #### Holomorphy and uniform boundedness of `PhiFun` and contour shift (Proposition 5.3) -/

lemma PhiFun_eq_intervalIntegral (h : ℕ) (sgn : ℝ) (z : ℂ) :
    PhiFun h sgn z = ∫ v in (0 : ℝ)..((h : ℝ) + 1 / 4), (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1) := by
  unfold PhiFun
  have hlen : (0 : ℝ) ≤ (h : ℝ) + 1 / 4 := by positivity
  rw [intervalIntegral.integral_of_le hlen]
  have hsub : Set.Ioc (0 : ℝ) ((h : ℝ) + 1 / 4) ⊆ Set.Ioi 0 := fun _ hv => hv.1
  refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (f := fun v : ℝ => (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1))
    measurableSet_Ioi.nullMeasurableSet hsub (Filter.Eventually.of_forall fun v hv => ?_)
  have hv0 : 0 < v := hv.1
  have hgt : (h : ℝ) + 1 / 4 < v := by
    have hnot := hv.2
    rw [Set.mem_Ioc, not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact False.elim (h1 hv0)
    · exact not_le.mp h2
  rw [phiFun_eq_zero_of_abs_ge h sgn (by rw [abs_of_pos hv0]; exact hgt.le), Complex.ofReal_zero, zero_mul]

lemma PhiFun_one_eq_zero {h : ℕ} {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    PhiFun h sgn 1 = 0 := by
  unfold PhiFun
  have heq : (fun v : ℝ => (phiFun h sgn v : ℂ) * (v : ℂ) ^ ((1 : ℂ) - 1)) =
      fun v => (phiFun h sgn v : ℂ) := by
    ext v; simp
  rw [heq]
  have hcast : ∫ v in Set.Ioi (0 : ℝ), (phiFun h sgn v : ℂ) =
      ((∫ v in Set.Ioi (0 : ℝ), phiFun h sgn v : ℝ) : ℂ) :=
    integral_ofReal (μ := volume.restrict (Set.Ioi 0)) (f := phiFun h sgn)
  rw [hcast, integral_Ioi_phiFun_eq_zero hsgn, Complex.ofReal_zero]

lemma differentiableOn_PhiFun (h : ℕ) (sgn : ℝ) :
    DifferentiableOn ℂ (PhiFun h sgn) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hre0 : 0 < z₀.re := hz₀
  have hrad : 0 < z₀.re / 2 := half_pos hre0
  have hball : Metric.ball z₀ (z₀.re / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hrad
  set R : ℝ := (h : ℝ) + 1 / 4
  have hR_pos : 0 < R := by positivity
  obtain ⟨M_phi, hMphi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (continuous_phiFun h sgn).continuousOn
  set M_p : ℝ := max M_phi 1
  have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Domination of derivative `φ(v) * v^{z - 1} * log v` on `(0, R]` for `z ∈ B(z₀, z₀.re / 2)`
  set δ : ℝ := min (z₀.re / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le1 : δ ≤ z₀.re / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / 2 := min_le_right _ _
  set C_hi : ℝ := max 1 (R ^ (z₀.re + z₀.re / 2 - 1))
  have hChi_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_log : ℝ := 1 / δ + R * max 1 (R ^ (1 - δ))
  have hClog_pos : 0 < C_log := by positivity
  have hdom_int : IntervalIntegrable (fun v : ℝ => M_p * C_hi * C_log * v ^ (δ - 1)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)).const_mul _
  have hfun : PhiFun h sgn = fun z => ∫ v in (0 : ℝ)..R, (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1) :=
    funext (PhiFun_eq_intervalIntegral h sgn)
  rw [hfun]
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball z₀ (z₀.re / 2))
    (F := fun z (v : ℝ) => (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1))
    (F' := fun z (v : ℝ) => (phiFun h sgn v : ℂ) * ((v : ℂ) ^ (z - 1) * (Real.log v : ℂ)))
    (bound := fun v : ℝ => M_p * C_hi * C_log * v ^ (δ - 1))
    (x₀ := z₀) (a := 0) (b := R) hball
    (Filter.Eventually.of_forall fun z => by
      have hc : ContinuousOn (fun v : ℝ => (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1)) (Set.Ioc 0 R) :=
        (Complex.continuous_ofReal.comp (continuous_phiFun h sgn)).continuousOn.mul
          (fun v hv => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
            (Or.inl (by simp [show 0 < v from hv.1]))).continuousWithinAt)
      rw [Set.uIoc_of_le hR_pos.le]
      exact hc.aestronglyMeasurable measurableSet_Ioc)
    (by
      have hint_z0 : IntervalIntegrable (fun v : ℝ => M_p * v ^ (z₀.re - 1)) volume 0 R :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < z₀.re - 1)).const_mul M_p
      refine hint_z0.mono_fun' ?_ ?_
      · have hc : ContinuousOn (fun v : ℝ => (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z₀ - 1)) (Set.Ioc 0 R) :=
          (Complex.continuous_ofReal.comp (continuous_phiFun h sgn)).continuousOn.mul
            (fun v hv => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
              (Or.inl (by simp [show 0 < v from hv.1]))).continuousWithinAt)
        rw [Set.uIoc_of_le hR_pos.le]; exact hc.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
        rw [Set.uIoc_of_le hR_pos.le] at hv
        have hv0 : 0 < v := hv.1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
          Complex.sub_re, Complex.one_re]
        have hbd0 : |phiFun h sgn v| ≤ M_phi := by
          simpa [Real.norm_eq_abs] using hMphi v ⟨hv0.le, hv.2⟩
        exact mul_le_mul_of_nonneg_right (hbd0.trans (le_max_left _ _)) (Real.rpow_nonneg hv0.le _))
    (by
      have hc : ContinuousOn (fun v : ℝ => (phiFun h sgn v : ℂ) * ((v : ℂ) ^ (z₀ - 1) * (Real.log v : ℂ))) (Set.Ioc 0 R) :=
        (Complex.continuous_ofReal.comp (continuous_phiFun h sgn)).continuousOn.mul
          (ContinuousOn.mul
            (fun v hv => (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
              (Or.inl (by simp [show 0 < v from hv.1]))).continuousWithinAt)
            (fun v hv => (Complex.continuous_ofReal.continuousAt.comp
              (Real.continuousAt_log (ne_of_gt hv.1))).continuousWithinAt))
      rw [Set.uIoc_of_le hR_pos.le]
      exact hc.aestronglyMeasurable measurableSet_Ioc)
    (by
      refine Filter.Eventually.of_forall fun v hv z hz => ?_
      rw [Set.uIoc_of_le hR_pos.le] at hv
      have hv0 : 0 < v := hv.1
      have hzre_lo : z₀.re / 2 ≤ z.re := by
        have h1 := Complex.abs_re_le_norm (z - z₀)
        rw [Complex.sub_re] at h1
        have h2 : ‖z - z₀‖ < z₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [(abs_le.mp (h1.trans h2.le)).1]
      have hzre_hi : z.re ≤ z₀.re + z₀.re / 2 := by
        have h1 := Complex.abs_re_le_norm (z - z₀)
        rw [Complex.sub_re] at h1
        have h2 : ‖z - z₀‖ < z₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [(abs_le.mp (h1.trans h2.le)).2]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.sub_re, Complex.one_re]
      have hphi_bd0 : |phiFun h sgn v| ≤ M_phi := by
        simpa [Real.norm_eq_abs] using hMphi v ⟨hv0.le, hv.2⟩
      have hphi_bd : |phiFun h sgn v| ≤ M_p := hphi_bd0.trans (le_max_left _ _)
      have hlog_bd : v ^ (z.re - 1) * |Real.log v| ≤ C_hi * C_log * v ^ (δ - 1) := by
        by_cases hv1 : v ≤ 1
        · have hlog_neg : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv1
          rw [abs_of_nonpos hlog_neg]
          have hlog_ub : -Real.log v ≤ v ^ (-δ) / δ := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv0 (-δ))
            rw [Real.log_rpow hv0] at h1
            rw [le_div_iff₀ hδ]; linarith
          have hvpow1 : v ^ (z.re - 1) ≤ v ^ (2 * δ - 1) :=
            Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
          have hprod : v ^ (2 * δ - 1) * v ^ (-δ) = v ^ (δ - 1) := by
            rw [← Real.rpow_add hv0]; congr 1; ring
          have h1_le : 1 ≤ C_hi := le_max_left _ _
          have hd_le : 1 / δ ≤ C_log := by
            dsimp only [C_log]
            have : 0 ≤ R * max 1 (R ^ (1 - δ)) := by positivity
            linarith
          calc v ^ (z.re - 1) * (-Real.log v)
              ≤ v ^ (2 * δ - 1) * (v ^ (-δ) / δ) :=
                mul_le_mul hvpow1 hlog_ub (by linarith) (by positivity)
            _ = (1 / δ) * (v ^ (2 * δ - 1) * v ^ (-δ)) := by ring
            _ = (1 / δ) * v ^ (δ - 1) := by rw [hprod]
            _ ≤ (C_hi * C_log) * v ^ (δ - 1) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                calc 1 / δ = 1 * (1 / δ) := (one_mul _).symm
                  _ ≤ C_hi * C_log := mul_le_mul h1_le hd_le (by positivity) hChi_pos.le
        · push Not at hv1
          rw [abs_of_nonneg (Real.log_nonneg hv1.le)]
          have hlog_ub : Real.log v ≤ R := by
            have := Real.log_le_sub_one_of_pos hv0; linarith [hv.2]
          have hvpow : v ^ (z.re - 1) ≤ C_hi := by
            by_cases he : 0 ≤ z.re - 1
            · calc v ^ (z.re - 1) ≤ R ^ (z.re - 1) := Real.rpow_le_rpow hv0.le hv.2 he
                _ ≤ R ^ (z₀.re + z₀.re / 2 - 1) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith [hv.2]) (by linarith)
                _ ≤ C_hi := le_max_right _ _
            · push Not at he
              calc v ^ (z.re - 1) ≤ 1 ^ (z.re - 1) := Real.rpow_le_rpow_of_nonpos zero_lt_one hv1.le he.le
                _ = 1 := Real.one_rpow _
                _ ≤ C_hi := le_max_left _ _
          have hv1d : v ^ (1 - δ) ≤ max 1 (R ^ (1 - δ)) :=
            (Real.rpow_le_rpow hv0.le hv.2 (by linarith)).trans (le_max_right _ _)
          have hv_inv : (1 : ℝ) ≤ max 1 (R ^ (1 - δ)) * v ^ (δ - 1) := by
            have hprod : v ^ (1 - δ) * v ^ (δ - 1) = 1 := by
              rw [← Real.rpow_add hv0]; ring_nf; exact Real.rpow_zero v
            calc (1 : ℝ) = v ^ (1 - δ) * v ^ (δ - 1) := hprod.symm
              _ ≤ max 1 (R ^ (1 - δ)) * v ^ (δ - 1) := mul_le_mul_of_nonneg_right hv1d (by positivity)
          have hR_le : R ≤ C_log * v ^ (δ - 1) := by
            have h1 : R * max 1 (R ^ (1 - δ)) ≤ C_log := by dsimp only [C_log]; linarith [div_pos zero_lt_one hδ]
            calc R = R * 1 := (mul_one R).symm
              _ ≤ R * (max 1 (R ^ (1 - δ)) * v ^ (δ - 1)) := mul_le_mul_of_nonneg_left hv_inv hR_pos.le
              _ = (R * max 1 (R ^ (1 - δ))) * v ^ (δ - 1) := by ring
              _ ≤ C_log * v ^ (δ - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
          calc v ^ (z.re - 1) * Real.log v ≤ C_hi * R :=
                mul_le_mul hvpow hlog_ub (Real.log_nonneg hv1.le) hChi_pos.le
            _ ≤ C_hi * (C_log * v ^ (δ - 1)) := mul_le_mul_of_nonneg_left hR_le hChi_pos.le
            _ = C_hi * C_log * v ^ (δ - 1) := by ring
      calc |phiFun h sgn v| * (v ^ (z.re - 1) * |Real.log v|)
          ≤ M_p * (C_hi * C_log * v ^ (δ - 1)) :=
            mul_le_mul hphi_bd hlog_bd (by positivity) hMp_pos.le
        _ = M_p * C_hi * C_log * v ^ (δ - 1) := by ring)
    hdom_int
    (by
      refine Filter.Eventually.of_forall fun v hv z _ => ?_
      rw [Set.uIoc_of_le hR_pos.le] at hv
      have hv0 : 0 < v := hv.1
      have h1 : HasDerivAt (fun w : ℂ => (v : ℂ) ^ (w - 1)) ((v : ℂ) ^ (z - 1) * Complex.log (v : ℂ)) z := by
        have := ((hasDerivAt_id z).sub_const (1 : ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hv0.ne'))
        simpa [mul_comm] using this
      rw [← Complex.ofReal_log hv0.le] at h1
      exact h1.const_mul (phiFun h sgn v : ℂ))
  exact hd.2.differentiableAt.differentiableWithinAt

/-- Uniform bound for `PhiFun` on the vertical strip `1/8 ≤ Re z ≤ 3/2`. -/
lemma norm_PhiFun_le_strip (h : ℕ) (sgn : ℝ) :
    ∃ C_Phi > 0, ∀ z : ℂ, 1 / 8 ≤ z.re → z.re ≤ 3 / 2 → ‖PhiFun h sgn z‖ ≤ C_Phi := by
  set R : ℝ := (h : ℝ) + 1 / 4
  have hR_pos : 0 < R := by positivity
  obtain ⟨M_phi, hMphi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (continuous_phiFun h sgn).continuousOn
  set M_p : ℝ := max M_phi 1
  have hMp_pos : 0 < M_p := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C_top : ℝ := max 1 (R ^ (1 / 2 : ℝ))
  have hCtop_pos : 0 < C_top := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set I_dom : ℝ := ∫ v in (0 : ℝ)..R, (v ^ (-(7 / 8 : ℝ)) + C_top)
  have hdom_int : IntervalIntegrable (fun v : ℝ => v ^ (-(7 / 8 : ℝ)) + C_top) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).add intervalIntegrable_const
  have hIdom_nn : 0 ≤ I_dom :=
    intervalIntegral.integral_nonneg hR_pos.le fun v hv =>
      (add_nonneg (Real.rpow_nonneg hv.1 _) hCtop_pos.le)
  refine ⟨M_p * I_dom + 1, by positivity, fun z hz1 hz2 => ?_⟩
  rw [PhiFun_eq_intervalIntegral]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hR_pos.le (μ := volume)
    (f := fun v : ℝ => (phiFun h sgn v : ℂ) * (v : ℂ) ^ (z - 1))
    (g := fun v : ℝ => M_p * (v ^ (-(7 / 8 : ℝ)) + C_top)) ?_ (hdom_int.const_mul M_p)
  · rw [intervalIntegral.integral_const_mul] at hle
    linarith
  · refine Filter.Eventually.of_forall fun v hv => ?_
    have hv0 : 0 < v := hv.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
      Complex.sub_re, Complex.one_re]
    have hphi_bd0 : |phiFun h sgn v| ≤ M_phi := by
      simpa [Real.norm_eq_abs] using hMphi v ⟨hv0.le, hv.2⟩
    have hphi_bd : |phiFun h sgn v| ≤ M_p := hphi_bd0.trans (le_max_left _ _)
    have hpow_bd : v ^ (z.re - 1) ≤ v ^ (-(7 / 8 : ℝ)) + C_top := by
      by_cases hv1 : v ≤ 1
      · have h1 : v ^ (z.re - 1) ≤ v ^ (-(7 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
        linarith
      · push Not at hv1
        have h1 : v ^ (z.re - 1) ≤ C_top := by
          by_cases he : 0 ≤ z.re - 1
          · calc v ^ (z.re - 1) ≤ R ^ (z.re - 1) := Real.rpow_le_rpow hv0.le hv.2 he
              _ ≤ R ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hv.2]) (by linarith)
              _ ≤ C_top := le_max_right _ _
          · push Not at he
            calc v ^ (z.re - 1) ≤ 1 ^ (z.re - 1) := Real.rpow_le_rpow_of_nonpos zero_lt_one hv1.le he.le
              _ = 1 := Real.one_rpow _
              _ ≤ C_top := le_max_left _ _
        linarith [Real.rpow_nonneg hv0.le (-(7 / 8 : ℝ))]
    exact mul_le_mul hphi_bd hpow_bd (Real.rpow_nonneg hv0.le _) hMp_pos.le

/-- Contour shift from `Re z = 1/8` to `Re z = 3/2` for the singular-series vertical integral. -/
theorem contour_shift_singular {h M : ℕ} (hM : 3 ≤ M) {lam sgn : ℝ} (hlam : 1 < lam)
    (hsgn : |sgn| ≤ 1) :
    ∫ τ : ℝ, mellinW (2 * M) lam ((1 / 8 : ℂ) + (τ : ℂ) * I) *
        C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) *
        Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I)) =
      ∫ τ : ℝ, mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
        DSfun ((3 / 2 : ℂ) + (τ : ℂ) * I) *
        PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I) := by
  have h2M1 : 1 ≤ 2 * M := by omega
  have h2M6 : 6 ≤ 2 * M := by omega
  -- Entire on `{0 < Re z}`: H z = mellinW(2M)(z) * riemannZeta₁(z) * ζ(1+z) * A0(z) * dslope PhiFun 1 z
  let H (z : ℂ) : ℂ :=
    mellinW (2 * M) lam z * riemannZeta₁ z * riemannZeta (1 + z) * A0fun z *
      dslope (PhiFun h sgn) 1 z
  have hH_eq {z : ℂ} (hz : z ≠ 1) :
      H z = mellinW (2 * M) lam z * DSfun z * PhiFun h sgn z := by
    dsimp only [H]
    unfold DSfun
    rw [dslope_of_ne _ hz, slope_def_field, PhiFun_one_eq_zero hsgn, sub_zero,
      riemannZeta_eq_inv_sub_mul hz, div_eq_mul_inv]
    ring
  have hH_diff : DifferentiableOn ℂ H {z : ℂ | 0 < z.re} := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : DifferentiableOn ℂ (mellinW (2 * M) lam) {z : ℂ | 0 < z.re} :=
      (differentiable_mellinW h2M1 hlam).differentiableOn
    have h2 : DifferentiableOn ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
      differentiable_riemannZeta₁.differentiableOn
    have h3 : DifferentiableOn ℂ (fun z : ℂ => riemannZeta (1 + z)) {z : ℂ | 0 < z.re} := by
      intro z hz
      have hne : 1 + z ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith [show 0 < z.re from hz]
      exact ((differentiableAt_riemannZeta hne).comp z (differentiableAt_id.const_add 1)).differentiableWithinAt
    have h4 : DifferentiableOn ℂ A0fun {z : ℂ | 0 < z.re} := differentiableOn_A0fun
    have h5 : DifferentiableOn ℂ (dslope (PhiFun h sgn) 1) {z : ℂ | 0 < z.re} := by
      rw [differentiableOn_dslope (hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))]
      exact differentiableOn_PhiFun h sgn
    exact (((h1.mul h2).mul h3).mul h4).mul h5
  -- Uniform decay estimate for `H` on `1/8 ≤ Re z ≤ 3/2` away from `z = 1`
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le (2 * M) hlam (1 / 8) (3 / 2)
  obtain ⟨C_Phi, hCPhi, hbdPhi⟩ := norm_PhiFun_le_strip h sgn
  set M_A0 : ℝ := Real.exp (∑' p : Nat.Primes, (4 : ℝ) / ((p.val : ℝ) - 1) ^ 2)
  set M_Z : ℝ := ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (9 / 8 : ℂ) n‖
  have hMA0 : 0 < M_A0 := Real.exp_pos _
  have hMZ : 0 ≤ M_Z := tsum_nonneg fun _ => norm_nonneg _
  set K_H : ℝ := C_M * 144 * (M_Z + 1) * M_A0 * C_Phi * 2
  have hKH_pos : 0 < K_H := by positivity
  have hH_bd {z : ℂ} (hz1 : 1 / 8 ≤ z.re) (hz2 : z.re ≤ 3 / 2) (hdist : 1 / 2 ≤ ‖z - 1‖) :
      ‖H z‖ ≤ K_H / (1 + |z.im|) ^ 4 := by
    have hzne : z ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at hdist; norm_num at hdist
    rw [hH_eq hzne]
    unfold DSfun
    rw [riemannZeta_eq_inv_sub_mul hzne]
    have hreg := GoldbachDensityProgression.zeta_pole_removed_norm_le_on_strip z hz1
    have hinv : ‖z - 1‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hdist
      norm_num at this; exact this
    have hznorm : 1 + ‖z‖ ≤ 3 * (1 + |z.im|) := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have hre : |z.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hz2⟩
      linarith [abs_nonneg z.im]
    have hzeta_bd : ‖(z - 1)⁻¹ * riemannZeta₁ z‖ ≤ 162 * (1 + |z.im|) ^ 2 := by
      rw [norm_mul, norm_inv]
      have hsq : (1 + ‖z‖) ^ 2 ≤ 9 * (1 + |z.im|) ^ 2 := by
        calc (1 + ‖z‖) ^ 2 ≤ (3 * (1 + |z.im|)) ^ 2 := pow_le_pow_left₀ (by positivity) hznorm 2
          _ = 9 * (1 + |z.im|) ^ 2 := by ring
      calc ‖z - 1‖⁻¹ * ‖riemannZeta₁ z‖ ≤ 2 * (9 * (1 + ‖z‖) ^ 2) :=
            mul_le_mul hinv hreg (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (9 * (9 * (1 + |z.im|) ^ 2)) := by linarith
        _ = 162 * (1 + |z.im|) ^ 2 := by ring
    have hm := hbdM z hz1 hz2
    have hZ1 : ‖riemannZeta (1 + z)‖ ≤ M_Z := norm_riemannZeta_one_add_le hz1
    have hA0 : ‖A0fun z‖ ≤ M_A0 := norm_A0fun_le (by linarith)
    have hPhi : ‖PhiFun h sgn z‖ ≤ C_Phi := hbdPhi z hz1 hz2
    have hpow6 : (1 + |z.im|) ^ 6 ≤ (1 + |z.im|) ^ (2 * M) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) h2M6
    have hm6 : ‖mellinW (2 * M) lam z‖ ≤ C_M / (1 + |z.im|) ^ 6 :=
      hm.trans (div_le_div_of_nonneg_left hCM.le (by positivity) hpow6)
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hprod : ‖mellinW (2 * M) lam z‖ * (‖(z - 1)⁻¹ * riemannZeta₁ z‖ * ‖riemannZeta (1 + z)‖ * ‖A0fun z‖) *
          ‖PhiFun h sgn z‖ ≤
        (C_M / (1 + |z.im|) ^ 6) * (162 * (1 + |z.im|) ^ 2 * (M_Z + 1) * M_A0) * C_Phi := by
      have h1 : ‖(z - 1)⁻¹ * riemannZeta₁ z‖ * ‖riemannZeta (1 + z)‖ ≤ 162 * (1 + |z.im|) ^ 2 * (M_Z + 1) :=
        mul_le_mul hzeta_bd (by linarith) (norm_nonneg _) (by positivity)
      have h2 : ‖(z - 1)⁻¹ * riemannZeta₁ z‖ * ‖riemannZeta (1 + z)‖ * ‖A0fun z‖ ≤
          162 * (1 + |z.im|) ^ 2 * (M_Z + 1) * M_A0 :=
        mul_le_mul h1 hA0 (norm_nonneg _) (by positivity)
      have h3 : ‖mellinW (2 * M) lam z‖ * (‖(z - 1)⁻¹ * riemannZeta₁ z‖ * ‖riemannZeta (1 + z)‖ * ‖A0fun z‖) ≤
          (C_M / (1 + |z.im|) ^ 6) * (162 * (1 + |z.im|) ^ 2 * (M_Z + 1) * M_A0) :=
        mul_le_mul hm6 h2 (by positivity) (by positivity)
      exact mul_le_mul h3 hPhi (norm_nonneg _) (by positivity)
    have hsimp : (C_M / (1 + |z.im|) ^ 6) * (162 * (1 + |z.im|) ^ 2 * (M_Z + 1) * M_A0) * C_Phi =
        (C_M * 162 * (M_Z + 1) * M_A0 * C_Phi) / (1 + |z.im|) ^ 4 := by
      have hne : (1 + |z.im|) ≠ 0 := by positivity
      field_simp [hne]
    rw [hsimp] at hprod
    refine hprod.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    dsimp only [K_H]
    nlinarith [mul_nonneg (mul_nonneg hCM.le (show 0 ≤ M_Z + 1 by linarith)) (mul_nonneg hMA0.le hCPhi.le)]
  -- Vertical integrability on `Re z = 1/8` and `Re z = 3/2`
  have hH_vert_int (σ : ℝ) (hσ : σ = 1 / 8 ∨ σ = 3 / 2) :
      Integrable (fun τ : ℝ => H ((σ : ℂ) + (τ : ℂ) * I)) volume := by
    have hσ1 : 1 / 8 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
    have hσ2 : σ ≤ 3 / 2 := by rcases hσ with rfl | rfl <;> norm_num
    have hdist : ∀ τ : ℝ, 1 / 2 ≤ ‖((σ : ℂ) + (τ : ℂ) * I) - 1‖ := by
      intro τ
      have h := Complex.abs_re_le_norm (((σ : ℂ) + (τ : ℂ) * I) - 1)
      have hre : (((σ : ℂ) + (τ : ℂ) * I) - 1).re = σ - 1 := by simp
      rw [hre] at h
      rcases hσ with rfl | rfl
      · have h1 : (7 / 8 : ℝ) = |(1 / 8 : ℝ) - 1| := by norm_num
        linarith
      · have h1 : (1 / 2 : ℝ) = |(3 / 2 : ℝ) - 1| := by norm_num
        linarith
    have hcont : Continuous (fun τ : ℝ => H ((σ : ℂ) + (τ : ℂ) * I)) := by
      have hline : Continuous (fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine hH_diff.continuousOn.comp_continuous hline fun τ => ?_
      change 0 < ((σ : ℂ) + (τ : ℂ) * I).re
      simp; linarith
    refine (integrable_inv_one_add_sq.const_mul (2 * K_H)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    have hbd := hH_bd (z := (σ : ℂ) + (τ : ℂ) * I) (by simp; linarith) (by simp; linarith) (hdist τ)
    have him : ((σ : ℂ) + (τ : ℂ) * I).im = τ := by simp
    rw [him] at hbd
    have hsq : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 4 := by
      have h1 : (1 + |τ|) ^ 2 ≤ (1 + |τ|) ^ 4 := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
      have h2 : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 2 := by rw [← sq_abs τ]; nlinarith [abs_nonneg τ]
      linarith
    have hdiv : K_H / (1 + |τ|) ^ 4 ≤ 2 * K_H * (1 + τ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hr : (1 : ℝ) ≤ (2 * (1 + |τ|) ^ 4) / (1 + τ ^ 2) := (one_le_div (by positivity)).mpr hsq
      calc K_H = K_H * 1 := (mul_one _).symm
        _ ≤ K_H * ((2 * (1 + |τ|) ^ 4) / (1 + τ ^ 2)) := mul_le_mul_of_nonneg_left hr hKH_pos.le
        _ = 2 * K_H * (1 + τ ^ 2)⁻¹ * (1 + |τ|) ^ 4 := by rw [div_eq_mul_inv]; ring
    exact hbd.trans hdiv
  -- Cauchy's theorem on `[1/8, 3/2] × [-R, R]`
  have hrect (R : ℝ) (hR : 1 ≤ R) :
      GoldbachDensityProgression.rectangleBoundary (1 / 8) (3 / 2) (-R) R H = 0 := by
    have hsub : Set.uIcc (1 / 8 : ℝ) (3 / 2) ×ℂ Set.uIcc (-R) R ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hz
      change 0 < z.re; linarith [hz.1.1]
    simpa only [GoldbachDensityProgression.rectangleBoundary, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (⟨1 / 8, -R⟩ : ℂ) (⟨3 / 2, R⟩ : ℂ)
        (hH_diff.mono hsub)
  -- Horizontal edges tend to 0
  have hhoriz_zero (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Tendsto (fun R : ℝ => ∫ σ in (1 / 8 : ℝ)..(3 / 2), H ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖∫ σ in (1 / 8 : ℝ)..(3 / 2), H ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖ ≤ (2 * K_H) / R ^ 4 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hRpos : 0 < R := by linarith
      have hsabs : |s * R| = R := by
        rw [abs_mul, abs_of_pos hRpos]; rcases hs with rfl | rfl <;> norm_num
      have hpt : ∀ σ ∈ Set.uIoc (1 / 8 : ℝ) (3 / 2),
          ‖H ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖ ≤ K_H / R ^ 4 := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        have hdist : 1 / 2 ≤ ‖((σ : ℂ) + ((s * R : ℝ) : ℂ) * I) - 1‖ := by
          have h1 := Complex.abs_im_le_norm (((σ : ℂ) + ((s * R : ℝ) : ℂ) * I) - 1)
          have him : (((σ : ℂ) + ((s * R : ℝ) : ℂ) * I) - 1).im = s * R := by simp
          rw [him, hsabs] at h1; linarith
        have hbd := hH_bd (z := (σ : ℂ) + ((s * R : ℝ) : ℂ) * I) (by simp; linarith [hσ.1])
          (by simp; exact hσ.2) hdist
        have him : ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I).im = s * R := by simp
        rw [him, hsabs] at hbd
        exact hbd.trans (div_le_div_of_nonneg_left hKH_pos.le (by positivity)
          (pow_le_pow_left₀ hRpos.le (by linarith) 4))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |(3 / 2 : ℝ) - 1 / 8| ≤ 2 := by norm_num
      calc ‖∫ σ in (1 / 8 : ℝ)..(3 / 2), H ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖
          ≤ (K_H / R ^ 4) * |(3 / 2 : ℝ) - 1 / 8| := hint
        _ ≤ (K_H / R ^ 4) * 2 := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (2 * K_H) / R ^ 4 := by ring
    have hzero : Tendsto (fun R : ℝ => (2 * K_H) / R ^ 4) atTop (𝓝 0) := by
      have hpow : Tendsto (fun R : ℝ => R ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_id
      simpa using tendsto_const_nhds.div_atTop hpow
    exact squeeze_zero_norm' hbound hzero
  have hbot : Tendsto (fun R : ℝ => ∫ σ in (1 / 8 : ℝ)..(3 / 2), H ((σ : ℂ) + ((-R : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz_zero (-1) (Or.inr rfl)
  have htop : Tendsto (fun R : ℝ => ∫ σ in (1 / 8 : ℝ)..(3 / 2), H ((σ : ℂ) + (R : ℂ) * I))
      atTop (𝓝 0) := by simpa [one_mul] using hhoriz_zero 1 (Or.inl rfl)
  have hright : Tendsto (fun R : ℝ => ∫ τ in (-R)..R, H (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I))
      atTop (𝓝 (∫ τ : ℝ, H (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (hH_vert_int (3 / 2) (Or.inr rfl))
      tendsto_neg_atTop_atBot tendsto_id
  have hleft : Tendsto (fun R : ℝ => ∫ τ in (-R)..R, H (((1 / 8 : ℝ) : ℂ) + (τ : ℂ) * I))
      atTop (𝓝 (∫ τ : ℝ, H (((1 / 8 : ℝ) : ℂ) + (τ : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (hH_vert_int (1 / 8) (Or.inl rfl))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim1 : Tendsto (fun R : ℝ => GoldbachDensityProgression.rectangleBoundary (1 / 8) (3 / 2) (-R) R H)
      atTop (𝓝 (I * (∫ τ : ℝ, H (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) -
        I * (∫ τ : ℝ, H (((1 / 8 : ℝ) : ℂ) + (τ : ℂ) * I)))) := by
    have h1 := ((hbot.sub htop).add (hright.const_mul I)).sub (hleft.const_mul I)
    simpa only [GoldbachDensityProgression.rectangleBoundary, sub_zero, zero_add] using h1
  have hlim2 : Tendsto (fun R : ℝ => GoldbachDensityProgression.rectangleBoundary (1 / 8) (3 / 2) (-R) R H)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hrect R hR).symm
  have heq_I := tendsto_nhds_unique hlim1 hlim2
  have heq_H : ∫ τ : ℝ, H (((1 / 8 : ℝ) : ℂ) + (τ : ℂ) * I) = ∫ τ : ℝ, H (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination -heq_I
  -- Identify integrands on `Re z = 1/8` and `Re z = 3/2`
  have hLHS : (fun τ : ℝ => mellinW (2 * M) lam ((1 / 8 : ℂ) + (τ : ℂ) * I) *
        C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) * Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I))) =
      fun τ : ℝ => H (((1 / 8 : ℝ) : ℂ) + (τ : ℂ) * I) := by
    ext τ
    have h18 : ((1 / 8 : ℝ) : ℂ) = (1 / 8 : ℂ) := by push_cast; rfl
    rw [h18]
    set z : ℂ := (1 / 8 : ℂ) + (τ : ℂ) * I
    have hzre : z.re = 1 / 8 := by simp [z]
    have hzne : z ≠ 1 := by intro h; rw [h, Complex.one_re] at hzre; norm_num at hzre
    rw [hH_eq hzne, C0fun_eq_chiOneSub_mul_DSfun (by linarith) hzne,
      PhiFun_eq_chiOneSub_mul_Gfun hsgn (by linarith) (by linarith)]
    ring
  have hRHS : (fun τ : ℝ => mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
        DSfun ((3 / 2 : ℂ) + (τ : ℂ) * I) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I)) =
      fun τ : ℝ => H (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) := by
    ext τ
    have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; rfl
    rw [h32]
    set z : ℂ := (3 / 2 : ℂ) + (τ : ℂ) * I
    have hzne : z ≠ 1 := by intro h; have := congrArg Complex.re h; simp [z] at this; norm_num at this
    exact (hH_eq hzne).symm
  rw [hLHS, hRHS, heq_H]

/-- Haar invariance on `(0, ∞)` under `v ↦ k / v`: `∫_0^∞ f(k / v) / v dv = ∫_0^∞ f(u) / u du`. -/
private lemma integral_Ioi_div_self_comp_div {k : ℝ} (hk : 0 < k) (f : ℝ → ℂ) :
    ∫ v in Set.Ioi (0 : ℝ), f (k / v) * (v : ℂ)⁻¹ =
      ∫ u in Set.Ioi (0 : ℝ), f u * (u : ℂ)⁻¹ := by
  -- Use `u = exp s` via `integral_comp_exp_Ioi`? Even simpler: `integral_comp_mul_left_Ioi` + `integral_comp_inv_Ioi`!
  -- Wait: substitute `x = Real.exp s` on BOTH sides via `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`!
  have hexp (g : ℝ → ℂ) :
      ∫ u in Set.Ioi (0 : ℝ), g u * (u : ℂ)⁻¹ = ∫ s : ℝ, g (Real.exp s) := by
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.univ) (f := Real.exp) (f' := Real.exp) (g := fun u : ℝ => g u * (u : ℂ)⁻¹)
      MeasurableSet.univ
      (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
      Real.exp_injective.injOn
    rw [Set.image_univ, Real.range_exp] at h
    rw [h, MeasureTheory.setIntegral_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [abs_of_pos (Real.exp_pos s), Complex.real_smul]
    have hne : ((Real.exp s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
    field_simp [hne]
  rw [hexp (fun v => f (k / v)), hexp f]
  have hrew : (fun s : ℝ => f (k / Real.exp s)) = fun s : ℝ => f (Real.exp (Real.log k - s)) := by
    ext s
    rw [Real.exp_sub, Real.exp_log hk]
  rw [hrew, MeasureTheory.integral_sub_left_eq_self (fun t => f (Real.exp t)) (μ := volume) (Real.log k)]

/-- Support separation for `phiFun h sgn (k / u)` when `1 < u < kappaH h`: only `k = h` survives. -/
lemma phiFun_div_eq_ite {h : ℕ} (hh : 0 < h) (sgn : ℝ) {k : ℕ} (hk : 0 < k) {u : ℝ}
    (hu1 : 1 < u) (hu2 : u < kappaH h) :
    phiFun h sgn ((k : ℝ) / u) = if k = h then sgn * aWeight h u else 0 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu0 : 0 < u := lt_trans zero_lt_one hu1
  have hkh_le2 : kappaH h ≤ 2 := by
    unfold kappaH
    have : 1 / (25 * (h : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hgt_quarter : (1 / 4 : ℝ) < (k : ℝ) / u := by
    rw [lt_div_iff₀ hu0]; nlinarith
  have hH0 : HFun ((k : ℝ) / u) = 0 :=
    HFun_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
  have hHp : HFun ((k : ℝ) / u + (h : ℝ)) = 0 :=
    HFun_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
  split_ifs with hkh
  · subst hkh
    unfold phiFun aWeight
    rw [hH0, hHp]; ring
  · unfold phiFun
    rw [hH0, hHp]
    have hHm : HFun ((k : ℝ) / u - (h : ℝ)) = 0 := by
      apply HFun_eq_zero_of_abs_ge
      rcases lt_or_gt_of_ne hkh with hlt | hgt
      · have hkle : (k : ℝ) ≤ (h : ℝ) - 1 := by
          have : k + 1 ≤ h := hlt
          have hcast : (k : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast this
          linarith
        have hku : (k : ℝ) / u < (k : ℝ) := (div_lt_iff₀ hu0).mpr (by nlinarith)
        rw [abs_of_neg (by linarith)]; linarith
      · have hkge : (h : ℝ) + 1 ≤ (k : ℝ) := by
          have : h + 1 ≤ k := hgt
          exact_mod_cast this
        have hkh_pos : 0 < kappaH h := by unfold kappaH; positivity
        have hgap : (h : ℝ) + 1 / 2 ≤ ((h : ℝ) + 1) / kappaH h := by
          rw [le_div_iff₀ hkh_pos]
          have hprod : ((h : ℝ) + 1 / 2) * kappaH h =
              (h : ℝ) + 1 / 2 + 1 / 25 + 1 / (50 * (h : ℝ)) := by
            unfold kappaH
            have hh0 : (h : ℝ) ≠ 0 := by linarith
            field_simp [hh0]; ring
          rw [hprod]
          have h50 : 1 / (50 * (h : ℝ)) ≤ 1 / 50 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hku : ((h : ℝ) + 1) / kappaH h < (k : ℝ) / u := by
          have h1 : ((h : ℝ) + 1) / kappaH h ≤ (k : ℝ) / kappaH h :=
            div_le_div_of_nonneg_right hkge hkh_pos.le
          have h2 : (k : ℝ) / kappaH h < (k : ℝ) / u :=
            div_lt_div_of_pos_left (by linarith) hu0 hu2
          linarith
        rw [abs_of_pos (by linarith)]; linarith
    rw [hHm]; ring

/-- Proposition 5.3 (core identity): evaluation of the shifted vertical integral as `sgn * S_even h * KWa`. -/
theorem singular_vertical_integral_eq {h M : ℕ} (hh : 0 < h) (hM : 3 ≤ M) {lam sgn : ℝ}
    (hlam1 : 1 < lam) (hlam2 : lam < kappaH h) (hsgn : |sgn| ≤ 1) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ τ : ℝ, mellinW (2 * M) lam ((1 / 8 : ℂ) + (τ : ℂ) * I) *
        C0fun ((1 / 8 : ℂ) + (τ : ℂ) * I) *
        Gfun h sgn (1 - ((1 / 8 : ℂ) + (τ : ℂ) * I)) =
      ((sgn * S_even h * KWa h M lam : ℝ) : ℂ) := by
  have h2M2 : 2 ≤ 2 * M := by omega
  have h2M1 : 1 ≤ 2 * M := by omega
  rw [contour_shift_singular hM hlam1 hsgn]
  -- Swap `∑'_k S_even k * k^{-(3/2 + iτ)}` with `∫_τ`
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le (2 * M) hlam1 (3 / 2) (3 / 2)
  obtain ⟨C_Phi, hCPhi, hbdPhi⟩ := norm_PhiFun_le_strip h sgn
  let W_int (τ : ℝ) : ℂ :=
    mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I)
  have hW_cont : Continuous W_int := by
    have hline : Continuous (fun τ : ℝ => (3 / 2 : ℂ) + (τ : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : Continuous (fun τ : ℝ => mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I)) :=
      (differentiable_mellinW h2M1 hlam1).continuous.comp hline
    have h2 : Continuous (fun τ : ℝ => PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I)) :=
      (differentiableOn_PhiFun h sgn).continuousOn.comp_continuous hline (fun τ => by simp)
    exact h1.mul h2
  have hW_int : Integrable (fun τ : ℝ => ‖W_int τ‖) volume := by
    refine (integrable_inv_one_add_sq.const_mul (2 * C_M * C_Phi)).mono' hW_cont.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    dsimp only [W_int]
    rw [norm_mul]
    have hm := hbdM ((3 / 2 : ℂ) + (τ : ℂ) * I) (by simp) (by simp)
    have him : ((3 / 2 : ℂ) + (τ : ℂ) * I).im = τ := by simp
    rw [him] at hm
    have hphi := hbdPhi ((3 / 2 : ℂ) + (τ : ℂ) * I) (by simp; norm_num) (by simp)
    have hsq : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ (2 * M) := by
      have h1 : (1 + |τ|) ^ 2 ≤ (1 + |τ|) ^ (2 * M) :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) h2M2
      have h2 : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 2 := by rw [← sq_abs τ]; nlinarith [abs_nonneg τ]
      linarith
    have hm2 : C_M / (1 + |τ|) ^ (2 * M) ≤ 2 * C_M * (1 + τ ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hr : (1 : ℝ) ≤ (2 * (1 + |τ|) ^ (2 * M)) / (1 + τ ^ 2) := (one_le_div (by positivity)).mpr hsq
      calc C_M = C_M * 1 := (mul_one _).symm
        _ ≤ C_M * ((2 * (1 + |τ|) ^ (2 * M)) / (1 + τ ^ 2)) := mul_le_mul_of_nonneg_left hr hCM.le
        _ = 2 * C_M * (1 + τ ^ 2)⁻¹ * (1 + |τ|) ^ (2 * M) := by rw [div_eq_mul_inv]; ring
    calc ‖mellinW (2 * M) lam _‖ * ‖PhiFun h sgn _‖
        ≤ (2 * C_M * (1 + τ ^ 2)⁻¹) * C_Phi := mul_le_mul (hm.trans hm2) hphi (norm_nonneg _) (by positivity)
      _ = 2 * C_M * C_Phi * (1 + τ ^ 2)⁻¹ := by ring
  -- Summability of `S_even k * k^{-3/2}` directly from `hasSum_S_even_eq_DSfun` at `3/2`!
  have hS_nonneg (k : ℕ) : 0 ≤ S_even k := by
    unfold S_even singularSeries twinConst
    split_ifs
    · refine mul_nonneg (mul_nonneg (by norm_num) ?_) (Finset.prod_nonneg fun p hp => ?_)
      · exact tprod_nonneg fun p => by
          split_ifs with hp
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
          · norm_num
      · have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have hS_summable : Summable (fun k : ℕ => ‖(S_even k : ℂ) * (k : ℂ) ^ (-(3 / 2 : ℂ))‖) := by
    have hs := hasSum_S_even_eq_DSfun (z := (3 / 2 : ℂ)) (by norm_num)
    have hre := hs.map Complex.reCLM Complex.reCLM.continuous
    refine hre.summable.congr fun k => ?_
    change ((S_even k : ℂ) * (k : ℂ) ^ (-(3 / 2 : ℂ))).re = _
    by_cases hk : k = 0
    · subst hk; simp [S_even]
    · have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hcast : (k : ℂ) ^ (-(3 / 2 : ℂ)) = (((k : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hk0.le]; push_cast; rfl
      rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hS_nonneg k) (Real.rpow_nonneg hk0.le _))]
  let F (k : ℕ) (τ : ℝ) : ℂ :=
    (S_even k : ℂ) * (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) * W_int τ
  have hF_norm (k : ℕ) (τ : ℝ) :
      ‖F k τ‖ = ‖(S_even k : ℂ) * (k : ℂ) ^ (-(3 / 2 : ℂ))‖ * ‖W_int τ‖ := by
    have hpow : ‖(k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I))‖ = ‖(k : ℂ) ^ (-(3 / 2 : ℂ))‖ := by
      by_cases hk : k = 0
      · subst hk
        have h1 : -((3 / 2 : ℂ) + (τ : ℂ) * I) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this
        have h2 : -(3 / 2 : ℂ) ≠ 0 := by norm_num
        rw [Nat.cast_zero, Complex.zero_cpow h1, Complex.zero_cpow h2]
      · have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk0,
          Complex.norm_cpow_eq_rpow_re_of_pos hk0]
        simp
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul (S_even k : ℂ), hpow]
  have hF_int (k : ℕ) : Integrable (F k) volume := by
    have hcont : Continuous (F k) := by
      dsimp only [F]
      by_cases hk : k = 0
      · subst hk; simp [S_even]; exact continuous_const
      · have hpow : Continuous (fun τ : ℝ => (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I))) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
            (Or.inl (Nat.cast_ne_zero.mpr hk))
        exact (continuous_const.mul hpow).mul hW_cont
    refine (hW_int.const_mul ‖(S_even k : ℂ) * (k : ℂ) ^ (-(3 / 2 : ℂ))‖).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => (hF_norm k τ).le)
  have hF_sum : Summable (fun k : ℕ => ∫ τ : ℝ, ‖F k τ‖) := by
    have heq : (fun k : ℕ => ∫ τ : ℝ, ‖F k τ‖) =
        fun k => ‖(S_even k : ℂ) * (k : ℂ) ^ (-(3 / 2 : ℂ))‖ * (∫ τ : ℝ, ‖W_int τ‖) := by
      ext k; simp_rw [hF_norm k, integral_const_mul]
    rw [heq]
    exact hS_summable.mul_right _
  have hswap := (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).mul_left
    (1 / (2 * Real.pi : ℂ))
  have hpointwise (τ : ℝ) : (∑' k : ℕ, F k τ) =
      mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
        DSfun ((3 / 2 : ℂ) + (τ : ℂ) * I) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I) := by
    dsimp only [F]
    rw [tsum_mul_right, (hasSum_S_even_eq_DSfun (z := (3 / 2 : ℂ) + (τ : ℂ) * I) (by simp; norm_num)).tsum_eq]
    dsimp only [W_int]; ring
  -- Evaluate each k-th term by Fubini + Mellin inversion + Haar substitution!
  have hterm_eval (k : ℕ) : (1 / (2 * Real.pi : ℂ)) * ∫ τ : ℝ, F k τ =
      if k = h then ((sgn * S_even h * KWa h M lam : ℝ) : ℂ) else 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (0 : ℕ) ≠ h := hh.ne
      simp [F, S_even, hne]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      -- Plug in PhiFun = ∫_0^R phiFun(v) v^{1/2 + iτ} dv and swap ∫_τ and ∫_v
      set R : ℝ := (h : ℝ) + 1 / 4
      have hR_pos : 0 < R := by positivity
      have hinner_Fub : ∫ τ : ℝ, mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
            (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I) =
          ∫ v in Set.Ioc (0 : ℝ) R, ∫ τ : ℝ,
            mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
              (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) *
              ((phiFun h sgn v : ℂ) * (v : ℂ) ^ (((3 / 2 : ℂ) + (τ : ℂ) * I) - 1)) := by
        have hrew : (fun τ : ℝ => mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
              (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I)) =
            fun τ : ℝ => ∫ v in Set.Ioc (0 : ℝ) R,
              mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
                (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) *
                ((phiFun h sgn v : ℂ) * (v : ℂ) ^ (((3 / 2 : ℂ) + (τ : ℂ) * I) - 1)) := by
          ext τ
          rw [PhiFun_eq_intervalIntegral, intervalIntegral.integral_of_le hR_pos.le, ← integral_const_mul]
        rw [hrew]
        -- Joint integrability on ℝ × Ioc 0 R
        have hjoint : Integrable (Function.uncurry fun τ v : ℝ =>
            mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
              (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) *
              ((phiFun h sgn v : ℂ) * (v : ℂ) ^ (((3 / 2 : ℂ) + (τ : ℂ) * I) - 1)))
            (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) R))) := by
          obtain ⟨M_phi, hMphi⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
            (continuous_phiFun h sgn).continuousOn
          set B_v : ℝ := (k : ℝ) ^ (-(3 / 2 : ℝ)) * (max M_phi 1 * R ^ (1 / 2 : ℝ))
          have hm_int : Integrable (fun τ : ℝ => ‖mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I)‖) volume := by
            have hv := verticalIntegrable_mellinW h2M2 hlam1 (3 / 2)
            have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; rfl
            have heq : (fun τ : ℝ => ‖mellin (fun u : ℝ => (polyW (2 * M) lam u : ℂ)) (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖) =
                fun τ : ℝ => ‖mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I)‖ := by
              ext τ; rw [h32, mellin_polyW_eq h2M1 hlam1]
            rw [← heq]; exact hv.norm
          have hdom : Integrable (fun p : ℝ × ℝ => ‖mellinW (2 * M) lam ((3 / 2 : ℂ) + (p.1 : ℂ) * I)‖ * B_v)
              (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) R))) :=
            hm_int.mul_prod (integrable_const B_v)
          have hs : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) R) :=
            MeasurableSet.univ.prod measurableSet_Ioc
          have hmeas_eq : volume.prod (volume.restrict (Set.Ioc (0 : ℝ) R)) =
              (volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) R) := by
            rw [← MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.restrict_univ]
          have hcont : ContinuousOn (fun p : ℝ × ℝ =>
              mellinW (2 * M) lam ((3 / 2 : ℂ) + (p.1 : ℂ) * I) *
                (k : ℂ) ^ (-((3 / 2 : ℂ) + (p.1 : ℂ) * I)) *
                ((phiFun h sgn p.2 : ℂ) * (p.2 : ℂ) ^ (((3 / 2 : ℂ) + (p.1 : ℂ) * I) - 1)))
              ((Set.univ : Set ℝ) ×ˢ Set.Ioc (0 : ℝ) R) := by
            refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) (ContinuousOn.mul ?_ ?_)
            · exact ((differentiable_mellinW h2M1 hlam1).continuous.comp
                (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).continuousOn
            · exact ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).neg.const_cpow
                (Or.inl hkC)).continuousOn
            · exact (Complex.continuous_ofReal.comp ((continuous_phiFun h sgn).comp continuous_snd)).continuousOn
            · intro p hp
              have hv0 : 0 < p.2 := hp.2.1
              have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ)) p :=
                Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt
              have h2 : ContinuousAt (fun q : ℝ × ℝ => ((3 / 2 : ℂ) + (q.1 : ℂ) * I) - 1) p :=
                ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).sub continuous_const).continuousAt
              exact (h1.cpow h2 (Or.inl (by simp [hv0]))).continuousWithinAt
          refine hdom.mono' ?_ ?_
          · rw [hmeas_eq]
            exact hcont.aestronglyMeasurable (μ := volume.prod volume) hs
          · rw [hmeas_eq]
            filter_upwards [ae_restrict_mem hs] with p hp
            have hv0 : 0 < p.2 := hp.2.1
            change ‖mellinW (2 * M) lam ((3 / 2 : ℂ) + (p.1 : ℂ) * I) *
                (k : ℂ) ^ (-((3 / 2 : ℂ) + (p.1 : ℂ) * I)) *
                ((phiFun h sgn p.2 : ℂ) * (p.2 : ℂ) ^ (((3 / 2 : ℂ) + (p.1 : ℂ) * I) - 1))‖ ≤ _
            rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hkR, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_cpow_eq_rpow_re_of_pos hv0]
            have hre1 : (-((3 / 2 : ℂ) + (p.1 : ℂ) * I)).re = -(3 / 2 : ℝ) := by simp
            have hre2 : (((3 / 2 : ℂ) + (p.1 : ℂ) * I) - 1).re = 1 / 2 := by simp; norm_num
            rw [hre1, hre2]
            have hphi_bd0 : |phiFun h sgn p.2| ≤ M_phi := by
              simpa [Real.norm_eq_abs] using hMphi p.2 ⟨hv0.le, hp.2.2⟩
            have hphi_bd : |phiFun h sgn p.2| ≤ max M_phi 1 := hphi_bd0.trans (le_max_left _ _)
            have hv_bd : p.2 ^ (1 / 2 : ℝ) ≤ R ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hv0.le hp.2.2 (by norm_num)
            have h2 : |phiFun h sgn p.2| * p.2 ^ (1 / 2 : ℝ) ≤ max M_phi 1 * R ^ (1 / 2 : ℝ) :=
              mul_le_mul hphi_bd hv_bd (by positivity) (by positivity)
            have h3 : (k : ℝ) ^ (-(3 / 2 : ℝ)) * (|phiFun h sgn p.2| * p.2 ^ (1 / 2 : ℝ)) ≤ B_v :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            calc ‖mellinW (2 * M) lam _‖ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * (|phiFun h sgn p.2| * p.2 ^ (1 / 2 : ℝ))
                = ‖mellinW (2 * M) lam _‖ * ((k : ℝ) ^ (-(3 / 2 : ℝ)) * (|phiFun h sgn p.2| * p.2 ^ (1 / 2 : ℝ))) := by ring
              _ ≤ ‖mellinW (2 * M) lam _‖ * B_v := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        exact MeasureTheory.integral_integral_swap hjoint
      -- Factor out S_even k and apply Mellin inversion inside the v-integral!
      have hstep1 : (1 / (2 * Real.pi : ℂ)) * ∫ τ : ℝ, F k τ =
          (S_even k : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
            ((phiFun h sgn v : ℂ) * (polyW (2 * M) lam ((k : ℝ) / v) : ℂ)) * (v : ℂ)⁻¹ := by
        have hF_pull : ∫ τ : ℝ, F k τ = (S_even k : ℂ) * ∫ τ : ℝ,
            mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
              (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          dsimp only [F, W_int]; ring
        rw [hF_pull, hinner_Fub, mul_left_comm, ← integral_const_mul]
        congr 1
        have hIoc_eq : ∫ v in Set.Ioc (0 : ℝ) R, (1 / (2 * Real.pi : ℂ)) * ∫ τ : ℝ,
              mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
                (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) *
                ((phiFun h sgn v : ℂ) * (v : ℂ) ^ (((3 / 2 : ℂ) + (τ : ℂ) * I) - 1)) =
            ∫ v in Set.Ioc (0 : ℝ) R,
              ((phiFun h sgn v : ℂ) * (polyW (2 * M) lam ((k : ℝ) / v) : ℂ)) * (v : ℂ)⁻¹ := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
          have hv0 : 0 < v := hv.1
          have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
          have hpull_v : (fun τ : ℝ => mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
                (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) *
                ((phiFun h sgn v : ℂ) * (v : ℂ) ^ (((3 / 2 : ℂ) + (τ : ℂ) * I) - 1))) =
              fun τ : ℝ => ((phiFun h sgn v : ℂ) * (v : ℂ)⁻¹) *
                (mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
                  (((k : ℝ) / v : ℝ) : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I))) := by
            ext τ
            have hdiv : (((k : ℝ) / v : ℝ) : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) =
                (k : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) * (v : ℂ) ^ ((3 / 2 : ℂ) + (τ : ℂ) * I) := by
              have hkv_pos : 0 < (k : ℝ) / v := div_pos hkR hv0
              have hkvC : (((k : ℝ) / v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkv_pos.ne'
              rw [Complex.cpow_def_of_ne_zero hkvC, Complex.cpow_def_of_ne_zero hkC,
                Complex.cpow_def_of_ne_zero hvC, ← Complex.exp_add,
                ← Complex.ofReal_log hkv_pos.le, ← Complex.ofReal_natCast,
                ← Complex.ofReal_log hkR.le, ← Complex.ofReal_log hv0.le,
                Real.log_div hkR.ne' hv0.ne']
              congr 1; push_cast; ring
            have hvpow : (v : ℂ) ^ (((3 / 2 : ℂ) + (τ : ℂ) * I) - 1) =
                (v : ℂ) ^ ((3 / 2 : ℂ) + (τ : ℂ) * I) * (v : ℂ)⁻¹ := by
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hvC, Complex.cpow_neg_one]
            rw [hdiv, hvpow]; ring
          have hinv := mellinW_inversion h2M2 hlam1 (3 / 2) (div_pos hkR hv0)
          have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; rfl
          simp only [h32] at hinv
          rw [hpull_v, integral_const_mul, mul_left_comm, hinv]
          ring
        rw [hIoc_eq]
        -- Extend from Ioc 0 R to Ioi 0 since phiFun vanishes for v > R
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
        congr 1; ext v
        by_cases h1 : v ∈ Set.Ioc (0 : ℝ) R
        · have h2 : v ∈ Set.Ioi (0 : ℝ) := h1.1
          simp [Set.indicator_of_mem, h1, h2]
        · by_cases h2 : v ∈ Set.Ioi (0 : ℝ)
          · have hgt : R < v := by
              rw [Set.mem_Ioc, not_and_or] at h1
              rcases h1 with ha | hb
              · exact False.elim (ha h2)
              · exact not_le.mp hb
            simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
              phiFun_eq_zero_of_abs_ge h sgn (by rw [abs_of_pos h2]; exact hgt.le)]
          · simp [Set.indicator_of_notMem, h1, h2]
      -- Substitute u = k / v using Haar invariance `integral_Ioi_div_self_comp_div`!
      rw [hstep1]
      have hsub := integral_Ioi_div_self_comp_div hkR
        (fun u : ℝ => (phiFun h sgn ((k : ℝ) / u) : ℂ) * (polyW (2 * M) lam u : ℂ))
      have hsub2 : ∫ v in Set.Ioi (0 : ℝ),
            ((phiFun h sgn v : ℂ) * (polyW (2 * M) lam ((k : ℝ) / v) : ℂ)) * (v : ℂ)⁻¹ =
          ∫ u in Set.Ioi (0 : ℝ),
            ((phiFun h sgn ((k : ℝ) / u) : ℂ) * (polyW (2 * M) lam u : ℂ)) * (u : ℂ)⁻¹ := by
        rw [← hsub]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        rw [div_div_cancel₀ hkR.ne']
      rw [hsub2]
      -- Now use support of `polyW (2*M) lam u` (in `(1, lam) ⊂ (1, kappaH h)`) and `phiFun_div_eq_ite`!
      split_ifs with hkh
      · rw [hkh]
        have hcongr : ∫ u in Set.Ioi (0 : ℝ),
              ((phiFun h sgn ((h : ℝ) / u) : ℂ) * (polyW (2 * M) lam u : ℂ)) * (u : ℂ)⁻¹ =
            ((sgn * KWa h M lam : ℝ) : ℂ) := by
          unfold KWa
          have hcast_kwa : ((∫ u in Set.Ioi (0 : ℝ), (polyW M lam u) ^ 2 * aWeight h u / u : ℝ) : ℂ) =
              ∫ u in Set.Ioi (0 : ℝ), (((polyW M lam u) ^ 2 * aWeight h u / u : ℝ) : ℂ) :=
            (integral_ofReal (μ := volume.restrict (Set.Ioi (0 : ℝ)))
              (f := fun u : ℝ => (polyW M lam u) ^ 2 * aWeight h u / u)).symm
          rw [Complex.ofReal_mul, hcast_kwa, ← integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          by_cases hu : u ∈ Set.Ioo 1 lam
          · rw [phiFun_div_eq_ite hh sgn hh hu.1 (hu.2.trans hlam2)]
            simp only [↓reduceIte, ← polyW_sq M lam u]
            push_cast; ring
          · rw [polyW_eq_zero_of_notMem h2M1 hu, polyW_eq_zero_of_notMem (by omega : 1 ≤ M) hu]
            simp
        rw [hcongr]; push_cast; ring
      · have hzero : ∫ u in Set.Ioi (0 : ℝ),
              ((phiFun h sgn ((k : ℝ) / u) : ℂ) * (polyW (2 * M) lam u : ℂ)) * (u : ℂ)⁻¹ = 0 := by
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
          by_cases hu : u ∈ Set.Ioo 1 lam
          · rw [phiFun_div_eq_ite hh sgn hkpos hu.1 (hu.2.trans hlam2)]
            simp only [hkh, ↓reduceIte, Complex.ofReal_zero, zero_mul]
          · rw [polyW_eq_zero_of_notMem h2M1 hu]; simp
        rw [hzero, mul_zero]
  have hrhs := hswap.tsum_eq
  simp_rw [hterm_eval] at hrhs
  rw [tsum_ite_eq] at hrhs
  have hrew_int : ∫ τ : ℝ, mellinW (2 * M) lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
        DSfun ((3 / 2 : ℂ) + (τ : ℂ) * I) * PhiFun h sgn ((3 / 2 : ℂ) + (τ : ℂ) * I) =
      ∫ τ : ℝ, ∑' k : ℕ, F k τ :=
    integral_congr_ae (Filter.Eventually.of_forall fun τ => (hpointwise τ).symm)
  rw [hrew_int, ← hrhs]

end LeeRatiosPrimeCountEndpoint


import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtHalaszA

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology MeasureTheory
open scoped Classical BigOperators

noncomputable section

/-!
# MrtHalaszB: Gaussian Gallagher `L²`, Real-Line Parseval for `A₁`, and Tenenbaum `σ`-Integration

Proves the three analytic `L²` pillars of Halász's Mean Value Theorem using only elementary Gaussian
integrals (`integral_cexp_neg_mul_sq_add_real_mul_I`, `integral_gaussian`) and `MrtHalaszA`:
1. Gaussian-kernel Gallagher unit-interval `L²` bound `∫_{t₀-1}^{t₀+1} ‖L_g(σ+it)‖² dt ≤ C / (σ - 1)`
   plus full-line and `|t| ≥ T` tail weighted `L²` bounds for `L_g(σ+it) / (σ+it)`.
2. Real-line Parseval `∫_{v>0} ‖A₁(e^v)‖² e^{-2σv} dv ≤ (1/2π) ∫_ℝ ‖G₁(σ+it)/(σ+it)‖² dt`
   via Gaussian mollification `e^{-ε t²}` (Fubini + dominated convergence, zero Plancherel/Schwartz setup).
3. Tenenbaum `σ`-integration over `[1 + 1/log M, 3/2]` yielding `tenenbaum_A1_L2_bound`.
-/

/-! ## Section 1: Elementary Gaussian Fourier Transform & Approximate Identity -/

/-- Exact complex Gaussian Fourier integral for `a > 0` and `λ : ℝ`:
`∫ t : ℝ, exp(-(a : ℂ) * t^2 + I * λ * t) = √(π / a) * exp(-λ^2 / (4 a))`. -/
lemma integral_cexp_neg_mul_sq_add_I_mul {a : ℝ} (ha : 0 < a) (lam : ℝ) :
    (∫ t : ℝ, Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (t : ℂ))) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-(lam ^ 2 / (4 * a))) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  set c : ℝ := -lam / (2 * a)
  have hident : ∀ t : ℝ,
      Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (t : ℂ)) =
        Complex.exp (-((lam ^ 2 / (4 * a) : ℝ) : ℂ)) *
          Complex.exp (-(a : ℂ) * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    dsimp only [c]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [haC]
    ring_nf
    simp only [hI2]
    ring
  simp_rw [hident]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c]
  have hpi_a : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / a), Real.sqrt_eq_rpow]
  rw [hpi_a, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm]

lemma integrable_cexp_neg_mul_sq_add_I_mul {a : ℝ} (ha : 0 < a) (lam : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (t : ℂ))) := by
  refine (integrable_exp_neg_mul_sq ha).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [Complex.norm_exp]
    have hre : (-(a : ℂ) * (t : ℂ) ^ 2 + Complex.I * (lam : ℂ) * (t : ℂ)).re = -a * t ^ 2 := by
      simp [Complex.mul_re, sq]
    rw [hre]

/-- Normalized Gaussian kernel `gaussKer ε x = exp(-x^2 / (4 ε)) / √(4 π ε)`. -/
def gaussKer (ε x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (4 * ε)) / Real.sqrt (4 * Real.pi * ε)

lemma gaussKer_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ gaussKer ε x := by
  unfold gaussKer; positivity

lemma integral_gaussKer {ε : ℝ} (hε : 0 < ε) :
    (∫ x : ℝ, gaussKer ε x) = 1 := by
  unfold gaussKer
  rw [integral_div]
  have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * ε))) =
      fun x : ℝ => Real.exp (-(1 / (4 * ε)) * x ^ 2) := by
    ext x; congr 1; ring
  rw [hrew, integral_gaussian (1 / (4 * ε))]
  have hEq : Real.pi / (1 / (4 * ε)) = 4 * Real.pi * ε := by field_simp [hε.ne']
  rw [hEq, div_self (Real.sqrt_pos.mpr (by positivity)).ne']

lemma integrable_gaussKer {ε : ℝ} (hε : 0 < ε) : Integrable (gaussKer ε) := by
  unfold gaussKer
  have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * ε)) / Real.sqrt (4 * Real.pi * ε)) =
      fun x : ℝ => Real.exp (-(1 / (4 * ε)) * x ^ 2) / Real.sqrt (4 * Real.pi * ε) := by
    ext x; congr 2; ring
  rw [hrew]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * ε))).div_const _

lemma integral_gaussKer_tail_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    (∫ x in {x : ℝ | r ≤ |x|}, gaussKer ε x) ≤ Real.sqrt 2 * Real.exp (-(r ^ 2) / (8 * ε)) := by
  have hsub : ∀ x ∈ {x : ℝ | r ≤ |x|},
      gaussKer ε x ≤ Real.exp (-(r ^ 2) / (8 * ε)) *
        (Real.exp (-(1 / (8 * ε)) * x ^ 2) / Real.sqrt (4 * Real.pi * ε)) := by
    intro x hx
    change r ≤ |x| at hx
    have hrx : r ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hr] using hx)
    unfold gaussKer
    rw [← mul_div_assoc, ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have h1 : -(x ^ 2) / (4 * ε) = -(x ^ 2) / (8 * ε) + -(1 / (8 * ε)) * x ^ 2 := by ring
    rw [h1]
    have h2 : -(x ^ 2) / (8 * ε) ≤ -(r ^ 2) / (8 * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hint_rhs : Integrable (fun x : ℝ => Real.exp (-(r ^ 2) / (8 * ε)) *
      (Real.exp (-(1 / (8 * ε)) * x ^ 2) / Real.sqrt (4 * Real.pi * ε))) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * ε))).div_const _).const_mul _
  refine (setIntegral_mono_on (integrable_gaussKer hε).integrableOn hint_rhs.integrableOn
    (measurableSet_le measurable_const continuous_abs.measurable) hsub).trans ?_
  refine (setIntegral_le_integral hint_rhs (Filter.Eventually.of_forall fun _ => by positivity)).trans_eq ?_
  rw [integral_const_mul, integral_div, integral_gaussian (1 / (8 * ε))]
  have hEq : Real.pi / (1 / (8 * ε)) = 2 * (4 * Real.pi * ε) := by field_simp [hε.ne']; ring
  rw [hEq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel_right₀ _
    (Real.sqrt_pos.mpr (by positivity)).ne', mul_comm]

/-! ## Section 2: Gallagher Unit-Interval `L²` Bound for `dirSeries (lambdaG g)` -/

/-- Uniform Gaussian-weighted dyadic sum bound for `Λ_g`: for every `m ≥ 1`, `N : ℕ`, `1 < σ ≤ 2`,
`∑_{n=1}^N ‖dirTerm (lambdaG g) s n‖ * exp(-(log n - log m)^2 / 4) ≤ 3600`. -/
private lemma sum_lambdaG_gauss_kernel_le {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {s : ℂ} (hs1 : 1 < s.re) (m N : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc 1 N,
        ‖dirTerm (lambdaG g) s n‖ * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4))) ≤ 3600 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  let J : ℕ := Nat.log 2 N + 1
  let j₀ : ℕ := Nat.log 2 m
  have hm_lo : 2 ^ j₀ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_hi : m < 2 ^ (j₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hsub : Finset.Icc 1 N ⊆ (Finset.range J).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnN)),
      Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine (sum_biUnion_le_of_nonneg (fun _ => by positivity)).trans ?_
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- Bound each dyadic block j by 28 * 2 * exp(-(natDist j j₀) / 16)
  have hblock : ∀ j ∈ Finset.range J,
      (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        ‖dirTerm (lambdaG g) s n‖ * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4))) ≤
      56 * Real.exp (-(((Int.natAbs ((j : ℤ) - (j₀ : ℤ)) : ℕ) : ℝ) / 16)) := by
    intro j _
    set k : ℕ := Int.natAbs ((j : ℤ) - (j₀ : ℤ))
    have hexp_bd : ∀ (n : ℕ), n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) →
        Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4)) ≤ 2 * Real.exp (-((k : ℝ) / 16)) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by norm_num) j) hn_lo)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hdist : ((k : ℝ) - 1) / 2 ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
        by_cases hk1 : k ≤ 1
        · have : ((k : ℝ) - 1) / 2 ≤ 0 := by
            have : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
            linarith
          exact this.trans (abs_nonneg _)
        · have hk2 : 2 ≤ k := by omega
          by_cases hjj : j₀ ≤ j
          · have hk_eq : k = j - j₀ := by dsimp [k]; omega
            have hratio : ((2 : ℝ) ^ (k - 1)) ≤ (n : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ hm_pos]
              have hnat : 2 ^ (k - 1) * m ≤ n := by
                have h1 : m ≤ 2 ^ (j₀ + 1) := hm_hi.le
                have h2 : 2 ^ (k - 1) * 2 ^ (j₀ + 1) = 2 ^ j := by
                  rw [← pow_add]; congr 1; omega
                exact (Nat.mul_le_mul_left _ h1).trans (by rw [h2]; exact hn_lo)
              exact_mod_cast hnat
            have hlog := Real.log_le_log (by positivity) hratio
            rw [Real.log_pow, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog
            have h1 : ((k : ℝ) - 1) / 2 ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              nlinarith
            exact (h1.trans hlog).trans (le_abs_self _)
          · have hk_eq : k = j₀ - j := by dsimp [k]; omega
            have hratio : ((2 : ℝ) ^ (k - 1)) ≤ (m : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos]
              have hnat : 2 ^ (k - 1) * n ≤ m := by
                have h1 : n ≤ 2 ^ (j + 1) := hn_hi.le
                have h2 : 2 ^ (k - 1) * 2 ^ (j + 1) = 2 ^ j₀ := by
                  rw [← pow_add]; congr 1; omega
                exact (Nat.mul_le_mul_left _ h1).trans (by rw [h2]; exact hm_lo)
              exact_mod_cast hnat
            have hlog := Real.log_le_log (by positivity) hratio
            rw [Real.log_pow, Real.log_div hm_pos.ne' hn_pos.ne'] at hlog
            have h1 : ((k : ℝ) - 1) / 2 ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
              nlinarith
            have habs : Real.log (m : ℝ) - Real.log (n : ℝ) ≤ |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
              rw [abs_sub_comm]; exact le_abs_self _
            exact (h1.trans hlog).trans habs
      -- Now ((k - 1)/2)^2 / 4 ≥ (k - 2) / 16 (or even simpler: for k ≥ 1, (k-1)^2 ≥ k - 2 ⇒ ...)
      have hsq_ge : (k : ℝ) / 16 - 1 / 4 ≤ (Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4 := by
        by_cases hk1 : k ≤ 1
        · have : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
          have : (k : ℝ) / 16 - 1 / 4 ≤ 0 := by linarith
          exact this.trans (by positivity)
        · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hsq := pow_le_pow_left₀ (by linarith) hdist 2
          rw [sq_abs] at hsq
          nlinarith
      calc
        Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4))
          ≤ Real.exp (1 / 4 - (k : ℝ) / 16) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 / 4) * Real.exp (-((k : ℝ) / 16)) := by rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ 2 * Real.exp (-((k : ℝ) / 16)) := by
            have he : Real.exp (1 / 4 : ℝ) ≤ 2 := by
              have h1 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              have hlt16 : Real.exp (1 / 4 : ℝ) ^ 4 < (2 : ℝ) ^ 4 := by norm_num; linarith
              by_contra hgt
              push Not at hgt
              have : (2 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
              linarith
            exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    have hsum_blk : (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ‖dirTerm (lambdaG g) s n‖) ≤ 28 := by
      have hterm : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ‖dirTerm (lambdaG g) s n‖ ≤ ‖lambdaG g n‖ / ((2 ^ j : ℕ) : ℝ) := by
        intro n hn
        obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp hn
        have hn1 : 1 ≤ n := (Nat.one_le_pow j 2 (by norm_num)).trans hlo
        rw [norm_dirTerm, div_eq_mul_inv]
        simp only [hn1, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        rw [Real.rpow_neg_one] at h1
        exact h1.trans (inv_anti₀ (by positivity) (by exact_mod_cast hlo))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_div]
      have hsub_icc : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := fun n hn => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
        exact Finset.mem_Icc.mpr ⟨(Nat.one_le_pow j 2 (by norm_num)).trans hlo, hhi.le⟩
      have hcheb := (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun _ _ _ => norm_nonneg _)).trans
        (sum_norm_lambdaG_le hg hg2 (2 ^ (j + 1)))
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ))]
      have h2j : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
      linarith [hcheb, h2j]
    calc
      (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ‖dirTerm (lambdaG g) s n‖ * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4)))
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ‖dirTerm (lambdaG g) s n‖ * (2 * Real.exp (-((k : ℝ) / 16))) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hexp_bd n hn) (norm_nonneg _)
      _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ‖dirTerm (lambdaG g) s n‖) * (2 * Real.exp (-((k : ℝ) / 16))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 28 * (2 * Real.exp (-((k : ℝ) / 16))) := mul_le_mul_of_nonneg_right hsum_blk (by positivity)
      _ = 56 * Real.exp (-((k : ℝ) / 16)) := by ring
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum]
  -- Split j ∈ range J into j ≥ j₀ and j < j₀; each contributes ≤ ∑_{k=0}^{J+j₀} (e^{-1/16})^k ≤ 32
  let r : ℝ := Real.exp (-(1 / 16 : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 - 1 / 32 := by
    have h1 : 1 + 1 / 16 ≤ Real.exp (1 / 16 : ℝ) := by linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
    dsimp [r]; rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hgeom_le : ∀ K : ℕ, (∑ k ∈ Finset.range K, r ^ k) ≤ 32 := fun K => by
    rw [geom_sum_eq (by linarith : r ≠ 1)]
    have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hr_pos.le K]
  have hrew_exp : ∀ k : ℕ, Real.exp (-((k : ℝ) / 16)) = r ^ k := fun k => by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  let S_hi := (Finset.range J).filter (fun j => j₀ ≤ j)
  let S_lo := (Finset.range J).filter (fun j => ¬ j₀ ≤ j)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j => j₀ ≤ j)]
  have hhi_le : (∑ j ∈ S_hi, Real.exp (-(((Int.natAbs ((j : ℤ) - (j₀ : ℤ)) : ℕ) : ℝ) / 16))) ≤ 32 := by
    have hinj : Set.InjOn (fun j => j - j₀) (↑S_hi : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hmap : S_hi.image (fun j => j - j₀) ⊆ Finset.range (J + 1) := by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; exact Finset.mem_range.mpr (by omega)
    have heq : (∑ j ∈ S_hi, Real.exp (-(((Int.natAbs ((j : ℤ) - (j₀ : ℤ)) : ℕ) : ℝ) / 16))) =
        ∑ k ∈ S_hi.image (fun j => j - j₀), r ^ k := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hge : j₀ ≤ j := (Finset.mem_filter.mp hj).2
      have hnat : Int.natAbs ((j : ℤ) - (j₀ : ℤ)) = j - j₀ := by omega
      rw [hnat, hrew_exp]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => pow_nonneg hr_pos.le _)).trans (hgeom_le _)
  have hlo_le : (∑ j ∈ S_lo, Real.exp (-(((Int.natAbs ((j : ℤ) - (j₀ : ℤ)) : ℕ) : ℝ) / 16))) ≤ 32 := by
    have hinj : Set.InjOn (fun j => j₀ - j) (↑S_lo : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    have hmap : S_lo.image (fun j => j₀ - j) ⊆ Finset.range (j₀ + 1) := by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by omega)
    have heq : (∑ j ∈ S_lo, Real.exp (-(((Int.natAbs ((j : ℤ) - (j₀ : ℤ)) : ℕ) : ℝ) / 16))) =
        ∑ k ∈ S_lo.image (fun j => j₀ - j), r ^ k := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : ¬ j₀ ≤ j := (Finset.mem_filter.mp hj).2
      have hnat : Int.natAbs ((j : ℤ) - (j₀ : ℤ)) = j₀ - j := by omega
      rw [hnat, hrew_exp]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => pow_nonneg hr_pos.le _)).trans (hgeom_le _)
  nlinarith

/-- Continuity of `t ↦ dirSeries a (σ + i t)` for any absolutely summable Dirichlet series. -/
lemma continuous_dirSeries_im {a : ℕ → ℂ} {σ : ℝ}
    (hsum : Summable (fun n => ‖dirTerm a (σ : ℂ) n‖)) :
    Continuous (fun t : ℝ => dirSeries a ((σ : ℂ) + Complex.I * (t : ℂ))) := by
  refine continuous_tsum (fun n => ?_) hsum (fun n t => ?_)
  · unfold dirTerm
    split_ifs <;> fun_prop
  · simp only [norm_dirTerm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, le_rfl]

private lemma tendsto_sum_Icc_tsum_B {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℕ → α} (hf : Summable f) (hf0 : f 0 = 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 (∑' n, f n)) := by
  have h1 := hf.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), f n) = fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n := by
    ext N
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]
  rw [← heq]
  exact h1.comp (tendsto_add_atTop_nat 1)

private lemma integrableOn_finset_biUnion_of_forall {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {t : ι → Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn f (t i)) :
    IntegrableOn f (⋃ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    have hrew : (⋃ i ∈ insert a s', t i) = t a ∪ ⋃ i ∈ s', t i := by
      ext x; simp
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s')).union (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_biUnion_le_of_nonneg {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {t : ι → Set ℝ} {f : ℝ → ℝ}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∀ i ∈ s, IntegrableOn f (t i)) :
    (∫ x in ⋃ i ∈ s, t i, f x) ≤ ∑ i ∈ s, ∫ x in t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    have hrew : (⋃ i ∈ insert a s', t i) = t a ∪ ⋃ i ∈ s', t i := by ext x; simp
    rw [hrew, Finset.sum_insert ha]
    set U : Set ℝ := ⋃ i ∈ s', t i
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion s' fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hU_int : IntegrableOn f U := integrableOn_finset_biUnion_of_forall fun i hi => hf_int i (Finset.mem_insert_of_mem hi)
    have hta_int : IntegrableOn f (t a) := hf_int a (Finset.mem_insert_self a s')
    have hunion_eq : t a ∪ U = t a ∪ (U \ t a) := (Set.union_sdiff_self).symm
    rw [hunion_eq, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (hU_meas.diff (ht a (Finset.mem_insert_self a s'))) hta_int (hU_int.mono_set Set.sdiff_subset)]
    have hdiff_le : (∫ x in U \ t a, f x) ≤ ∫ x in U, f x :=
      setIntegral_mono_set hU_int (Filter.Eventually.of_forall fun _ => hf_nn _)
        (Filter.Eventually.of_forall fun _ h => Set.sdiff_subset h)
    have hih := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) (fun i hi => hf_int i (Finset.mem_insert_of_mem hi))
    linarith

/-- Helper for `integral_norm_sq_dirSeries_lambdaG_Icc`: Gaussian-weighted bound on truncated Dirichlet polynomials. -/
private lemma integral_norm_sq_partial_lambdaG_Icc {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (t₀ : ℝ) (N : ℕ) :
    let s₀ : ℂ := (σ : ℂ) + Complex.I * (t₀ : ℂ)
    let c : ℕ → ℂ := fun n => dirTerm (lambdaG g) s₀ n
    let P : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (-Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ))
    (∫ u in Set.Icc (-1 : ℝ) 1, ‖P u‖ ^ 2) ≤ 2000000 / (σ - 1) := by
  intro s₀ c P
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hsumL := summable_dirTerm_lambdaG hg hg2 (by rw [hs₀_re]; exact hσ1) (by rw [hs₀_re]; exact hσ2)
  have hcontP : Continuous (fun u : ℝ => ‖P u‖ ^ 2) := by
    dsimp [P]; fun_prop
  have hdom : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖P u‖ ^ 2 ≤ Real.exp 1 * (Real.exp (-(u ^ 2)) * ‖P u‖ ^ 2) := by
    intro u hu
    have hu2 : u ^ 2 ≤ 1 := by
      obtain ⟨hu1, hu2'⟩ := Set.mem_Icc.mp hu
      nlinarith
    have he1 : 1 ≤ Real.exp 1 * Real.exp (-(u ^ 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith [sq_nonneg ‖P u‖]
  have hint_rhs : Integrable (fun u : ℝ => Real.exp 1 * (Real.exp (-(u ^ 2)) * ‖P u‖ ^ 2)) := by
    have hM : ∀ u : ℝ, ‖P u‖ ^ 2 ≤ (∑ n ∈ Finset.Icc 1 N, ‖c n‖) ^ 2 := fun u => by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) 2
      rw [norm_mul, show -Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ) =
        ((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg1 : Integrable (fun u : ℝ => Real.exp 1 * ((∑ n ∈ Finset.Icc 1 N, ‖c n‖) ^ 2 * Real.exp (-(1 : ℝ) * u ^ 2))) :=
      ((integrable_exp_neg_mul_sq one_pos).const_mul _).const_mul _
    refine hg1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : Real.exp (-(u ^ 2)) = Real.exp (-(1 : ℝ) * u ^ 2) := by congr 1; ring
    rw [h1, mul_comm (Real.exp (-(1 : ℝ) * u ^ 2))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM u) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hstep1 : (∫ u in Set.Icc (-1 : ℝ) 1, ‖P u‖ ^ 2) ≤
      Real.exp 1 * ∫ u : ℝ, Real.exp (-(u ^ 2)) * ‖P u‖ ^ 2 := by
    refine (setIntegral_mono_on hcontP.integrableOn_Icc hint_rhs.integrableOn measurableSet_Icc hdom).trans ?_
    refine (setIntegral_le_integral hint_rhs (Filter.Eventually.of_forall fun _ => by positivity)).trans_eq ?_
    rw [integral_const_mul]
  have hexpand : (∫ u : ℝ, Real.exp (-(u ^ 2)) * ‖P u‖ ^ 2) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        c m * star (c n) * ((Real.sqrt Real.pi * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4)) : ℝ) : ℂ)).re := by
    have hpt : ∀ u : ℝ, Real.exp (-(u ^ 2)) * ‖P u‖ ^ 2 =
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          c m * star (c n) *
            Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2 + Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (u : ℂ))).re := by
      intro u
      have hnsq : ‖P u‖ ^ 2 = (P u * star (P u)).re := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hnsq, show Real.exp (-(u ^ 2)) * (P u * star (P u)).re =
          (((Real.exp (-(u ^ 2)) : ℝ) : ℂ) * (P u * star (P u))).re by
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]]
      congr 1
      dsimp only [P]
      rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hconj : star (Complex.exp (-Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ))) =
          Complex.exp (Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]; congr 1
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [star_mul, hconj, Complex.ofReal_exp]
      calc
        Complex.exp ((-(u ^ 2) : ℝ) : ℂ) *
            (c m * Complex.exp (-Complex.I * (u : ℂ) * (Real.log (m : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ)) * star (c n)))
          = c m * star (c n) * (Complex.exp ((-(u ^ 2) : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (u : ℂ) * (Real.log (m : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ)))) := by ring
        _ = _ := by
            congr 1
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
    simp_rw [hpt]
    have hint_term : ∀ m n : ℕ, Integrable (fun u : ℝ =>
        c m * star (c n) *
          Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2 + Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (u : ℂ))) :=
      fun m n => (integrable_cexp_neg_mul_sq_add_I_mul one_pos _).const_mul _
    have hcomm : (∫ u : ℝ, (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          c m * star (c n) *
            Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2 + Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (u : ℂ))).re) =
        (∫ u : ℝ, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          c m * star (c n) *
            Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2 + Complex.I * ((Real.log (n : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * (u : ℂ))).re := by
      exact Complex.reCLM.integral_comp_comm
        (MeasureTheory.integrable_finsetSum (Finset.Icc 1 N) fun m _ =>
          MeasureTheory.integrable_finsetSum (Finset.Icc 1 N) fun n _ => hint_term m n)
    rw [hcomm]
    congr 1
    rw [MeasureTheory.integral_finsetSum _ fun m _ => MeasureTheory.integrable_finsetSum _ fun n _ => hint_term m n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun n _ => hint_term m n]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hgauss := integral_cexp_neg_mul_sq_add_I_mul one_pos (Real.log (n : ℝ) - Real.log (m : ℝ))
    simp only [Complex.ofReal_one] at hgauss
    rw [integral_const_mul, hgauss]
    simp
  refine hstep1.trans ?_
  rw [hexpand]
  have hre_le : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        c m * star (c n) * ((Real.sqrt Real.pi * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4)) : ℝ) : ℂ)).re ≤
      Real.sqrt Real.pi * (∑ m ∈ Finset.Icc 1 N, ‖c m‖ *
        ∑ n ∈ Finset.Icc 1 N, ‖c n‖ * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4))) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [show ‖c m‖ * ‖c n‖ * (Real.sqrt Real.pi * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4))) =
        Real.sqrt Real.pi * (‖c m‖ * (‖c n‖ * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4)))) by ring]
  have hinner_bd : (∑ m ∈ Finset.Icc 1 N, ‖c m‖ *
        ∑ n ∈ Finset.Icc 1 N, ‖c n‖ * Real.exp (-((Real.log (n : ℝ) - Real.log (m : ℝ)) ^ 2 / 4))) ≤
      (84 / (σ - 1)) * 3600 := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ‖c m‖ * (3600 : ℝ) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
            (sum_lambdaG_gauss_kernel_le hg hg2 (by rw [hs₀_re]; exact hσ1) m N (Finset.mem_Icc.mp hm).1) (norm_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 N, ‖c m‖) * 3600 := (Finset.sum_mul _ _ _).symm
      _ ≤ (84 / (σ - 1)) * 3600 := by
          have hle := (hsumL.1.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => norm_nonneg _)).trans hsumL.2
          rw [hs₀_re] at hle
          exact mul_le_mul_of_nonneg_right hle (by norm_num)
  have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hspi : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have htot := hre_le.trans (mul_le_mul_of_nonneg_left hinner_bd (Real.sqrt_nonneg _))
  have hpos_rhs : 0 ≤ 84 / (σ - 1) * 3600 := by positivity
  have hmul1 : Real.sqrt Real.pi * (84 / (σ - 1) * 3600) ≤ 2 * (84 / (σ - 1) * 3600) :=
    mul_le_mul_of_nonneg_right hspi hpos_rhs
  have hmul2 : Real.exp 1 * (Real.sqrt Real.pi * (84 / (σ - 1) * 3600)) ≤
      3 * (2 * (84 / (σ - 1) * 3600)) :=
    mul_le_mul he1 hmul1 (by positivity) (by norm_num)
  have hnum : 3 * (2 * (84 / (σ - 1) * 3600)) ≤ 2000000 / (σ - 1) := by
    have : 3 * (2 * (84 / (σ - 1) * 3600)) = 1814400 / (σ - 1) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  linarith [mul_le_mul_of_nonneg_left htot (Real.exp_pos 1).le]

/-- **Gallagher Unit-Interval `L²` Bound** for `L_g(σ + i t) = dirSeries (lambdaG g) (σ + i t)`:
for every `t₀ : ℝ`, `1 < σ ≤ 2`, `∫ t in Icc (t₀ - 1) (t₀ + 1), ‖L_g(σ + i t)‖² ≤ 2000000 / (σ - 1)`. -/
theorem integral_norm_sq_dirSeries_lambdaG_Icc {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (t₀ : ℝ) :
    (∫ t in Set.Icc (t₀ - 1) (t₀ + 1),
        ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) ≤ 2000000 / (σ - 1) := by
  set s₀ : ℂ := (σ : ℂ) + Complex.I * (t₀ : ℂ)
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hsumL := summable_dirTerm_lambdaG hg hg2 (by rw [hs₀_re]; exact hσ1) (by rw [hs₀_re]; exact hσ2)
  have hshift : (∫ t in Set.Icc (t₀ - 1) (t₀ + 1),
        ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) =
      ∫ u in Set.Icc (-1 : ℝ) 1, ‖dirSeries (lambdaG g) (s₀ + Complex.I * (u : ℂ))‖ ^ 2 := by
    have hcomp := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun u : ℝ => Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun u => ‖dirSeries (lambdaG g) (s₀ + Complex.I * (u : ℂ))‖ ^ 2) u) (-t₀)
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    rw [← hcomp]
    congr 1; ext t
    have hmem : -t₀ + t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
      simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Icc (t₀ - 1) (t₀ + 1)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mpr ht)]
      have harg : (σ : ℂ) + Complex.I * (t : ℂ) = s₀ + Complex.I * ((-t₀ + t : ℝ) : ℂ) := by
        dsimp [s₀]; push_cast; ring
      rw [harg]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (hmem.mp h))]
  rw [hshift]
  let c : ℕ → ℂ := fun n => dirTerm (lambdaG g) s₀ n
  let P : ℕ → ℝ → ℂ := fun N u => ∑ n ∈ Finset.Icc 1 N, c n * Complex.exp (-Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ))
  have hPN_bd : ∀ N : ℕ, (∫ u in Set.Icc (-1 : ℝ) 1, ‖P N u‖ ^ 2) ≤ 2000000 / (σ - 1) := fun N =>
    integral_norm_sq_partial_lambdaG_Icc hg hg2 hσ1 hσ2 t₀ N
  -- Step 2: Pass N → ∞ via dominated convergence on Icc (-1) 1
  have hconv : Tendsto (fun N : ℕ => ∫ u in Set.Icc (-1 : ℝ) 1, ‖P N u‖ ^ 2) atTop
      (𝓝 (∫ u in Set.Icc (-1 : ℝ) 1, ‖dirSeries (lambdaG g) (s₀ + Complex.I * (u : ℂ))‖ ^ 2)) := by
    let B_const : ℝ := (∑' n, ‖c n‖) ^ 2
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B_const)
      (fun N => Continuous.aestronglyMeasurable (by unfold P; fun_prop))
      (integrableOn_const (by simp))
      (fun N => Filter.Eventually.of_forall fun u => ?_)
      (Filter.Eventually.of_forall fun u => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
      have hle1 : (∑ n ∈ Finset.Icc 1 N, ‖c n * Complex.exp (-Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ))‖) =
          ∑ n ∈ Finset.Icc 1 N, ‖c n‖ := Finset.sum_congr rfl fun n _ => by
        rw [norm_mul, show -Complex.I * (u : ℂ) * (Real.log (n : ℝ) : ℂ) =
          ((-(u * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hle1]
      exact hsumL.1.sum_le_tsum (Finset.Icc 1 N) (fun _ _ => norm_nonneg _)
    · have ht_sum : Summable (dirTerm (lambdaG g) (s₀ + Complex.I * (u : ℂ))) := by
        refine Summable.of_norm ?_
        have hre : (s₀ + Complex.I * (u : ℂ)).re = σ := by simp [s₀]
        simpa [norm_dirTerm, hre, hs₀_re] using hsumL.1
      have hlim := tendsto_sum_Icc_tsum_B ht_sum (by simp [dirTerm])
      have hP_eq : ∀ N : ℕ, P N u = ∑ n ∈ Finset.Icc 1 N, dirTerm (lambdaG g) (s₀ + Complex.I * (u : ℂ)) n := fun N => by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        dsimp only [c, dirTerm]; simp only [hn1, ↓reduceIte]
        rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
      simp_rw [hP_eq]
      exact (hlim.norm).pow 2
  exact le_of_tendsto hconv (Filter.Eventually.of_forall hPN_bd)

/-- Full-line and tail `L²` bounds for `L_g(σ + i t) / (σ + i t)`. -/
theorem integrable_and_integral_norm_sq_lambdaG_div {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) ∧
      (∫ t : ℝ, ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) ≤ 20000000 / (σ - 1) ∧
      ∀ T : ℝ, 1 ≤ T →
        (∫ t in {t : ℝ | T ≤ |t|}, ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ)) /
            ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) ≤ 40000000 / (T * (σ - 1)) := by
  let f : ℝ → ℝ := fun t => ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ)) /
      ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  have hf_nn : ∀ t, 0 ≤ f t := fun t => sq_nonneg _
  have hsumL_real : Summable (fun n => ‖dirTerm (lambdaG g) (σ : ℂ) n‖) := by
    have h := (summable_dirTerm_lambdaG hg hg2 (s := (σ : ℂ)) (by simpa using hσ1) (by simpa using hσ2)).1
    exact h
  have hcont_f : Continuous f := by
    have hcontL := continuous_dirSeries_im hsumL_real
    have hden_ne : ∀ t : ℝ, ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := fun t h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    refine Continuous.pow (Continuous.norm (hcontL.div (by fun_prop) hden_ne)) 2
  -- Bound f on each unit interval Icc (k : ℝ) ((k : ℝ) + 1)
  have hden_sq : ∀ t : ℝ, 1 + t ^ 2 ≤ ‖(σ : ℂ) + Complex.I * (t : ℂ)‖ ^ 2 := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, one_mul, zero_add]
    nlinarith
  have hunit : ∀ k : ℤ, (∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), f t) ≤
      (2000000 / (σ - 1)) / (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2) := by
    intro k
    have hpt : ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1),
        f t ≤ ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
          (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2) := by
      intro t ht
      obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp ht
      dsimp only [f]
      rw [norm_div, div_pow]
      have hmax_le : max (0 : ℝ) (|(k : ℝ)| - 1) ≤ |t| := by
        refine max_le (abs_nonneg t) ?_
        have h1 : |(k : ℝ)| ≤ |t| + 1 := by
          rcases le_or_gt 0 (k : ℝ) with hk0 | hk0
          · rw [abs_of_nonneg hk0]; linarith [le_abs_self t]
          · rw [abs_of_neg hk0]; linarith [neg_le_abs t]
        linarith
      have hsq : (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2 ≤ t ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hden_sq t])
    have hint_num : IntegrableOn (fun t : ℝ => ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 /
        (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      ((continuous_dirSeries_im hsumL_real).norm.pow 2 |>.div_const _).integrableOn_Icc
    refine (setIntegral_mono_on hcont_f.integrableOn_Icc hint_num measurableSet_Icc hpt).trans ?_
    rw [integral_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub_icc : Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1) :=
      Set.Icc_subset_Icc (by linarith) le_rfl
    have hint_big : IntegrableOn (fun t : ℝ => ‖dirSeries (lambdaG g) ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2)
        (Set.Icc ((k : ℝ) - 1) ((k : ℝ) + 1)) :=
      ((continuous_dirSeries_im hsumL_real).norm.pow 2).integrableOn_Icc
    exact (setIntegral_mono_set hint_big (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hsub_icc h)).trans
      (integral_norm_sq_dirSeries_lambdaG_Icc hg hg2 hσ1 hσ2 (k : ℝ))
  -- Telescoping bound on ∑_{k : ℤ} 1 / (1 + max(0, |k| - 1)^2) ≤ 10 and tail |k| ≥ K₀ ≤ 20 / T
  have hinv_tail : ∀ (K : ℕ) (M : ℕ), 1 ≤ K →
      (∑ n ∈ Finset.Icc K M, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2)) ≤ 4 / (K : ℝ) := by
    intro K M hK
    by_cases hKM : M < K
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · -- For n ≥ 2, 1/(1+(n-1)^2) ≤ 2/(n*(n-1)) = 2*(1/(n-1) - 1/n); for n = 1, 1 ≤ 4/1
      by_cases hK1 : K = 1
      · subst hK1
        have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 : (1 : ℝ) / (1 + ((1 : ℕ) - 1 : ℝ) ^ 2) = 1 := by norm_num
        rw [h1]
        have h2 : (∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2)) ≤ 2 := by
          have hterm : ∀ n ∈ Finset.Icc 2 M,
              (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) ≤ 2 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
            intro n hn
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
              field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]; ring
            rw [hdiff, show 2 * (1 / (((n : ℝ) - 1) * (n : ℝ))) = 2 / (((n : ℝ) - 1) * (n : ℝ)) by ring]
            rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.mul_sum]
          have htele : (∑ n ∈ Finset.Icc 2 M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) ≤ 1 := by
            have hind : ∀ L : ℕ, 1 ≤ L → (∑ n ∈ Finset.Icc 2 L, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) = 1 - 1 / (L : ℝ) := by
              intro L hL
              induction L with
              | zero => omega
              | succ r ih =>
                by_cases hr0 : r = 0
                · subst hr0; simp
                · have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hs, Finset.sum_insert (by simp), ih (by omega)]; push_cast; ring
            rw [hind M (by omega)]; linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
          linarith
        push_cast; linarith
      · have hK2 : 2 ≤ K := by omega
        have hterm : ∀ n ∈ Finset.Icc K M,
            (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) ≤ 2 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
          intro n hn
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hK2.trans (Finset.mem_Icc.mp hn).1)
          have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]; ring
          rw [hdiff, show 2 * (1 / (((n : ℝ) - 1) * (n : ℝ))) = 2 / (((n : ℝ) - 1) * (n : ℝ)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by nlinarith)]; nlinarith
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have htele : (∑ n ∈ Finset.Icc K M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) ≤ 1 / ((K : ℝ) - 1) := by
          have hind : ∀ L : ℕ, K ≤ L →
              (∑ n ∈ Finset.Icc K L, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) = 1 / ((K : ℝ) - 1) - 1 / (L : ℝ) := by
            intro L hL
            induction L with
            | zero => omega
            | succ r ih =>
              by_cases hr : r + 1 = K
              · subst hr; simp
              · have hs : Finset.Icc K (r + 1) = insert (r + 1) (Finset.Icc K r) := by
                  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hs, Finset.sum_insert (by simp), ih (by omega)]; push_cast; ring
          rw [hind M (by omega)]; linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
        have hK_half : (K : ℝ) / 2 ≤ (K : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
          linarith
        have hinv_le : 1 / ((K : ℝ) - 1) ≤ 2 / (K : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast (by omega : 0 < K))]; linarith
        have h4 : 2 * (2 / (K : ℝ)) = 4 / (K : ℝ) := by ring
        linarith
  -- Bound ∫_{-N}^N f ≤ 20000000 / (σ - 1) for every N ≥ 1
  have hIcc_bd : ∀ N : ℕ, (∫ t in Set.Icc (-(N : ℝ)) (N : ℝ), f t) ≤ 20000000 / (σ - 1) := by
    intro N
    by_cases hN0 : N = 0
    · subst hN0; simp; positivity
    have hcover : Set.Icc (-(N : ℝ)) (N : ℝ) ⊆ ⋃ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
      intro t ht
      obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp ht
      by_cases htop : t = (N : ℝ)
      · subst htop
        refine Set.mem_iUnion₂.mpr ⟨(N : ℤ) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Set.mem_Icc.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · have hlt : t < (N : ℝ) := lt_of_le_of_ne hhi htop
        let k : ℤ := Int.floor t
        have hk_lo : -(N : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast hlo)
        have hk_hi : k < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩,
          Set.mem_Icc.mpr ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩⟩
    have h1 := setIntegral_mono_set
      (integrableOn_finset_biUnion_of_forall fun k _ => hcont_f.integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ => hf_nn _)
      (Filter.Eventually.of_forall fun _ h => hcover h)
    have h2 : (∫ t in ⋃ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), Set.Icc (k : ℝ) ((k : ℝ) + 1), f t) ≤
        ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), f t :=
      setIntegral_finset_biUnion_le_of_nonneg
        (fun _ _ => measurableSet_Icc) hf_nn (fun _ _ => hcont_f.integrableOn_Icc)
    refine (h1.trans h2).trans ((Finset.sum_le_sum fun k _ => hunit k).trans ?_)
    simp_rw [div_eq_mul_inv (2000000 / (σ - 1))]
    rw [← Finset.mul_sum]
    have hsum_k : (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤ 10 := by
      -- Split into k = 0, k ∈ Icc 1 (N-1), and k ∈ Ico (-N) 0
      let Spos := (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter (fun k => 1 ≤ k)
      let Sneg := (Finset.Ico (-(N : ℤ)) (N : ℤ)).filter (fun k => k ≤ -1)
      have hsub_u : Finset.Ico (-(N : ℤ)) (N : ℤ) ⊆ insert 0 (Spos ∪ Sneg) := by
        intro k hk
        by_cases hk0 : k = 0
        · rw [hk0]; exact Finset.mem_insert_self 0 _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hp : 1 ≤ k
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, by omega⟩)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity)).trans ?_
      have h0_not : (0 : ℤ) ∉ Spos ∪ Sneg := by simp [Spos, Sneg]
      rw [Finset.sum_insert h0_not]
      refine (add_le_add le_rfl (sum_union_le_of_nonneg (fun _ => by positivity))).trans ?_
      have h0val : (1 + (max (0 : ℝ) (|((0 : ℤ) : ℝ)| - 1)) ^ 2)⁻¹ = 1 := by norm_num
      rw [h0val]
      have hpos_bd : (∑ k ∈ Spos, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤ 4 := by
        have hbi : (∑ k ∈ Spos, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤
            ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
          have hinj : Set.InjOn Int.toNat (↑Spos : Set ℤ) := by
            intro a ha b hb heq
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
          have hmap : Spos.image Int.toNat ⊆ Finset.Icc 1 N := by
            intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
            obtain ⟨hI, h1⟩ := Finset.mem_filter.mp hk
            have := (Finset.mem_Ico.mp hI).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : (∑ k ∈ Spos, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) =
              ∑ n ∈ Spos.image Int.toNat, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k hk => ?_
            have h1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
            have hkR : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
            have h1R : (1 : ℝ) ≤ (k.toNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.toNat)
            rw [one_div, hkR, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
        exact hbi.trans ((hinv_tail 1 N le_rfl).trans (by norm_num))
      have hneg_bd : (∑ k ∈ Sneg, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤ 4 := by
        have hbi : (∑ k ∈ Sneg, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤
            ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
          have hinj : Set.InjOn Int.natAbs (↑Sneg : Set ℤ) := by
            intro a ha b hb heq
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
          have hmap : Sneg.image Int.natAbs ⊆ Finset.Icc 1 N := by
            intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
            obtain ⟨hI, h1⟩ := Finset.mem_filter.mp hk
            have := (Finset.mem_Ico.mp hI).1; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : (∑ k ∈ Sneg, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) =
              ∑ n ∈ Sneg.image Int.natAbs, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k hk => ?_
            have h1 : k ≤ -1 := (Finset.mem_filter.mp hk).2
            have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h1R : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
            rw [one_div, habs, max_eq_right (by linarith)]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
        exact hbi.trans ((hinv_tail 1 N le_rfl).trans (by norm_num))
      linarith
    calc
      (2000000 / (σ - 1)) * _ ≤ (2000000 / (σ - 1)) * 10 :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
      _ = 20000000 / (σ - 1) := by ring
  -- Deduce Integrable f and ∫ f ≤ 20000000 / (σ - 1) via monotone convergence on Icc (-N) N
  have hlint_le : (∫⁻ t : ℝ, ENNReal.ofReal (f t)) ≤ ENNReal.ofReal (20000000 / (σ - 1)) := by
    have hmono : Monotone (fun N : ℕ => Set.indicator (Set.Icc (-(N : ℝ)) (N : ℝ)) (fun t => ENNReal.ofReal (f t))) := by
      intro m n hmn t
      dsimp only
      by_cases hm : t ∈ Set.Icc (-(m : ℝ)) (m : ℝ)
      · have hn : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
          obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hm
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hsup : (fun t : ℝ => ENNReal.ofReal (f t)) =
        fun t => ⨆ N : ℕ, Set.indicator (Set.Icc (-(N : ℝ)) (N : ℝ)) (fun t => ENNReal.ofReal (f t)) t := by
      ext t
      refine le_antisymm ?_ (iSup_le fun N => Set.indicator_le_self _ _ t)
      let N : ℕ := ⌈|t|⌉₊
      have ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := by
        have h1 : |t| ≤ (N : ℝ) := Nat.le_ceil |t|
        exact Set.mem_Icc.mpr (abs_le.mp h1)
      exact le_iSup_of_le N (by rw [Set.indicator_of_mem ht])
    have hmeas_ind : ∀ N : ℕ, Measurable (fun t : ℝ => Set.indicator (Set.Icc (-(N : ℝ)) (N : ℝ)) (fun t => ENNReal.ofReal (f t)) t) :=
      fun N => (ENNReal.continuous_ofReal.comp hcont_f).measurable.indicator measurableSet_Icc
    conv_lhs => rw [hsup]
    rw [lintegral_iSup hmeas_ind hmono]
    refine iSup_le fun N => ?_
    rw [lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hcont_f.integrableOn_Icc (Filter.Eventually.of_forall fun _ => hf_nn _)]
    exact ENNReal.ofReal_le_ofReal (hIcc_bd N)
  have hf_int : Integrable f := by
    refine ⟨hcont_f.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hf_le : (∫ t : ℝ, f t) ≤ 20000000 / (σ - 1) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 20000000 / (σ - 1)),
      ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)]
    exact hlint_le
  refine ⟨hf_int, hf_le, ?_⟩
  -- Tail |t| ≥ T: cover {T ≤ |t| ≤ N} by unit intervals with k ≥ K₀ := ⌊T⌋₊ or k ≤ -K₀ - 1
  intro T hT
  let K₀ : ℕ := ⌊T⌋₊
  have hK₀1 : 1 ≤ K₀ := Nat.le_floor hT
  have hK₀_half : T / 2 ≤ (K₀ : ℝ) := by
    have hlt : T < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one T
    have h1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀1
    linarith
  have htail_N : ∀ N : ℕ, K₀ + 1 ≤ N →
      (∫ t in {t : ℝ | T ≤ |t|} ∩ Set.Icc (-(N : ℝ)) (N : ℝ), f t) ≤ 40000000 / (T * (σ - 1)) := by
    intro N hKN
    let S_tail := Finset.Ico (K₀ : ℤ) (N : ℤ) ∪ Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ))
    have hcov : {t : ℝ | T ≤ |t|} ∩ Set.Icc (-(N : ℝ)) (N : ℝ) ⊆
        ⋃ k ∈ S_tail, Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
      intro t ⟨htT, htN⟩
      change T ≤ |t| at htT
      obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp htN
      rcases le_or_gt 0 t with ht0 | ht0
      · have ht_ge : (K₀ : ℝ) ≤ t := (Nat.floor_le (by linarith)).trans (by rwa [abs_of_nonneg ht0] at htT)
        by_cases htop : t = (N : ℝ)
        · subst htop
          refine Set.mem_iUnion₂.mpr ⟨(N : ℤ) - 1, Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            Set.mem_Icc.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · let k : ℤ := Int.floor t
          have hk1 : (K₀ : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast ht_ge)
          have hk2 : k < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast (lt_of_le_of_ne hhi htop))
          exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hk1, hk2⟩),
            Set.mem_Icc.mpr ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩⟩
      · have ht_le : t ≤ -(K₀ : ℝ) := by
          have : T ≤ -t := by rwa [abs_of_neg ht0] at htT
          have : (K₀ : ℝ) ≤ T := Nat.floor_le (by linarith)
          linarith
        by_cases hbot : t = -(K₀ : ℝ)
        · subst hbot
          refine Set.mem_iUnion₂.mpr ⟨-(K₀ : ℤ) - 1,
            Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            Set.mem_Icc.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
        · let k : ℤ := Int.floor t
          have hk1 : -(N : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast hlo)
          have hk2 : k < -(K₀ : ℤ) := Int.floor_lt.mpr (by exact_mod_cast (lt_of_le_of_ne ht_le hbot))
          exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hk1, hk2⟩),
            Set.mem_Icc.mpr ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩⟩
    have h1 := setIntegral_mono_set
      (integrableOn_finset_biUnion_of_forall fun k _ => hcont_f.integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ => hf_nn _)
      (Filter.Eventually.of_forall fun _ h => hcov h)
    have h2 : (∫ t in ⋃ k ∈ S_tail, Set.Icc (k : ℝ) ((k : ℝ) + 1), f t) ≤
        ∑ k ∈ S_tail, ∫ t in Set.Icc (k : ℝ) ((k : ℝ) + 1), f t :=
      setIntegral_finset_biUnion_le_of_nonneg
        (fun _ _ => measurableSet_Icc) hf_nn (fun _ _ => hcont_f.integrableOn_Icc)
    refine (h1.trans h2).trans ((Finset.sum_le_sum fun k _ => hunit k).trans ?_)
    simp_rw [div_eq_mul_inv (2000000 / (σ - 1))]
    rw [← Finset.mul_sum]
    have hsum_tail : (∑ k ∈ S_tail, (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤ 20 / T := by
      refine (sum_union_le_of_nonneg (fun _ => by positivity)).trans ?_
      have hpart1 : (∑ k ∈ Finset.Ico (K₀ : ℤ) (N : ℤ), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤ 4 / (K₀ : ℝ) := by
        have hbi : (∑ k ∈ Finset.Ico (K₀ : ℤ) (N : ℤ), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤
            ∑ n ∈ Finset.Icc K₀ N, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
          have hinj : Set.InjOn Int.toNat (↑(Finset.Ico (K₀ : ℤ) (N : ℤ)) : Set ℤ) := by
            intro a ha b hb heq
            have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega
          have hmap : (Finset.Ico (K₀ : ℤ) (N : ℤ)).image Int.toNat ⊆ Finset.Icc K₀ N := by
            intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : (∑ k ∈ Finset.Ico (K₀ : ℤ) (N : ℤ), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) =
              ∑ n ∈ (Finset.Ico (K₀ : ℤ) (N : ℤ)).image Int.toNat, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k hk => ?_
            have h1 : (K₀ : ℤ) ≤ k := (Finset.mem_Ico.mp hk).1
            have hkR : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
            have h1R : (1 : ℝ) ≤ (k.toNat : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.toNat)
            rw [one_div, hkR, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
        exact hbi.trans (hinv_tail K₀ N hK₀1)
      have hpart2 : (∑ k ∈ Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ)), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤ 4 / (K₀ : ℝ) := by
        have hbi : (∑ k ∈ Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ)), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) ≤
            ∑ n ∈ Finset.Icc K₀ N, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
          have hinj : Set.InjOn Int.natAbs (↑(Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ))) : Set ℤ) := by
            intro a ha b hb heq
            have := (Finset.mem_Ico.mp ha).2; have := (Finset.mem_Ico.mp hb).2; omega
          have hmap : (Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ))).image Int.natAbs ⊆ Finset.Icc K₀ N := by
            intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : (∑ k ∈ Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ)), (1 + (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)⁻¹) =
              ∑ n ∈ (Finset.Ico (-(N : ℤ)) (-(K₀ : ℤ))).image Int.natAbs, (1 : ℝ) / (1 + ((n : ℝ) - 1) ^ 2) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k hk => ?_
            have h2 : k < -(K₀ : ℤ) := (Finset.mem_Ico.mp hk).2
            have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h1R : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
            rw [one_div, habs, max_eq_right (by linarith)]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
        exact hbi.trans (hinv_tail K₀ N hK₀1)
      have h4K : 4 / (K₀ : ℝ) ≤ 8 / T := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < K₀)) (by linarith)]; linarith
      have h8_20 : 8 / T + 8 / T ≤ 20 / T := by
        have : 8 / T + 8 / T = 16 / T := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
      linarith
    calc
      (2000000 / (σ - 1)) * _ ≤ (2000000 / (σ - 1)) * (20 / T) :=
        mul_le_mul_of_nonneg_left hsum_tail (by positivity)
      _ = 40000000 / (T * (σ - 1)) := by rw [div_mul_div_comm]; congr 1 <;> ring
  -- Pass N → ∞ via dominated convergence on {T ≤ |t|}
  have hmeas_T : MeasurableSet {t : ℝ | T ≤ |t|} := measurableSet_le measurable_const continuous_abs.measurable
  have hconv_T : Tendsto (fun N : ℕ => ∫ t in {t : ℝ | T ≤ |t|} ∩ Set.Icc (-(N : ℝ)) (N : ℝ), f t)
      atTop (𝓝 (∫ t in {t : ℝ | T ≤ |t|}, f t)) := by
    have hrew : ∀ N : ℕ, (∫ t in {t : ℝ | T ≤ |t|} ∩ Set.Icc (-(N : ℝ)) (N : ℝ), f t) =
        ∫ t in {t : ℝ | T ≤ |t|}, Set.indicator (Set.Icc (-(N : ℝ)) (N : ℝ)) f t := fun N => by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence f
      (fun N => hcont_f.aestronglyMeasurable.indicator measurableSet_Icc)
      hf_int.integrableOn
      (fun N => Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => hf_nn _) _)]
        exact Set.indicator_le_self' (fun _ _ => hf_nn _) t)
      (Filter.Eventually.of_forall fun t => tendsto_atTop_of_eventually_const (i₀ := ⌈|t|⌉₊) fun N hN => by
        have ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := Set.mem_Icc.mpr (abs_le.mp ((Nat.le_ceil |t|).trans (by exact_mod_cast hN)))
        exact Set.indicator_of_mem ht f)
  exact le_of_tendsto hconv_T (Filter.eventually_atTop.mpr ⟨K₀ + 1, htail_N⟩)


end
end Conjectures.Goldbach.Ogp07.Mrt

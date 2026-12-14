import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.ComparisonMainTerm
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.Lchi3Nonvanishing
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.NewmanTauberian

/-!
# Euler Product Convergence at s = 1 for L(s, chi_3) and Main Term Limit

This module closes Pillar A of Heath-Brown (2001) by proving:
1. `Lchi3Complex` is holomorphic on `{s : C | 3 / 4 < s.re}` via Weierstrass M-test.
2. The logarithmic Euler-product Dirichlet series `∑ c_n / n^(1 + z)` has real bounded
   coefficients `|c_n| <= 2` supported on prime powers, is holomorphic on `Re(z) > 0`,
   and satisfies `exp(∑ c_n / n^(1 + z)) * Lchi3Complex(1 + z) = 1` on `Re(z) > 0` by
   analytic continuation from the real Euler product (`EulerProductLchi3.lean`).
3. Consequently `Lchi3Complex s ≠ 0` for all `Re(s) >= 1`.
4. For every `R >= 2`, there exists `delta in (0, 1]` such that `Lchi3Complex(1 + z)` is
   nonvanishing on `[-delta, R] x [-R, R]`, yielding a holomorphic logarithm `g(z)` via
   the L-path integral of `-L'(1+z) / L(1+z)` that matches `∑ c_n / n^(1 + z)` on `Re(z) > 0`.
5. Applying `newman_tauberian_dirichlet` (`NewmanTauberian.lean`) and subtracting the
   absolutely convergent higher prime-power tail (`k >= 2`) gives
     `∏_{p <= Y} Lchi3InvEulerFactor p 1 -> (Lchi3Real 1)⁻¹`
   and hence `mainTermConst Y -> sigma0`.
-/

namespace HeathBrown2001

open Complex Filter Topology MeasureTheory
open scoped Classical

/-! ## Section 1: Holomorphicity of Lchi3Complex on Re(s) > 3/4 -/

/-- Each Abel-summation term `Lchi3ComplexTerm · n` is entire. -/
private lemma differentiable_Lchi3ComplexTerm (n : ℕ) :
    Differentiable ℂ (fun s : ℂ => Lchi3ComplexTerm s n) := by
  intro s
  unfold Lchi3ComplexTerm
  have h1 : DifferentiableAt ℂ (fun z : ℂ => ((n : ℂ) + 1) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow
      (Or.inl (show ((n : ℂ) + 1) ≠ 0 by exact_mod_cast (Nat.succ_ne_zero n)))
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ((n : ℂ) + 2) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow
      (Or.inl (show ((n : ℂ) + 2) ≠ 0 by exact_mod_cast (Nat.succ_ne_zero (n + 1))))
  exact (differentiableAt_const _).mul (h1.sub h2)

/-- `Lchi3Complex` is holomorphic on the open half-plane `{s : C | 3/4 < s.re}`. -/
theorem differentiableOn_Lchi3Complex :
    DifferentiableOn ℂ Lchi3Complex {s : ℂ | (3 : ℝ) / 4 < s.re} := by
  intro s₀ hs₀
  change (3 : ℝ) / 4 < s₀.re at hs₀
  set r : ℝ := (s₀.re - (3 : ℝ) / 4) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set σ₀ : ℝ := ((3 : ℝ) / 4 + s₀.re) / 2
  have hσ₀ : (3 : ℝ) / 4 < σ₀ := by dsimp [σ₀]; linarith
  have hgt1 : (1 : ℝ) < σ₀ + 1 / 4 := by linarith
  set C : ℝ := 50000 * (‖s₀‖ + r)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hu : Summable (fun n : ℕ => C * (1 / ((n : ℝ) + 1) ^ (σ₀ + 1 / 4))) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (σ₀ + 1 / 4)) :=
      Real.summable_one_div_nat_rpow.mpr hgt1
    have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (σ₀ + 1 / 4)) :=
      (summable_nat_add_iff 1).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2.mul_left C
  have hdiff_ball : DifferentiableOn ℂ Lchi3Complex (Metric.ball s₀ r) := by
    unfold Lchi3Complex
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n => (differentiable_Lchi3ComplexTerm n).differentiableOn)
      Metric.isOpen_ball (fun n w hw => ?_)
    have hw_dist : ‖w - s₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hw_re : σ₀ ≤ w.re := by
      have habs : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
      have hsub := (abs_le.mp (habs.trans hw_dist.le)).1
      dsimp [σ₀, r] at *
      linarith
    have hw_pos : 0 < w.re := by linarith
    have hw_norm : ‖w‖ ≤ ‖s₀‖ + r := by
      calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ r + ‖s₀‖ := by linarith
        _ = ‖s₀‖ + r := by ring
    have hterm := norm_Lchi3ComplexTerm_le n hw_pos
    have hpow : 1 / ((n : ℝ) + 1) ^ (w.re + 1 / 4) ≤ 1 / ((n : ℝ) + 1) ^ (σ₀ + 1 / 4) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hp1 : (0 : ℝ) < ((n : ℝ) + 1) ^ (σ₀ + 1 / 4) := by positivity
      exact one_div_le_one_div_of_le hp1 (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith))
    calc ‖Lchi3ComplexTerm w n‖
        ≤ (50000 * ‖w‖) * (1 / ((n : ℝ) + 1) ^ (w.re + 1 / 4)) := hterm
      _ ≤ (50000 * (‖s₀‖ + r)) * (1 / ((n : ℝ) + 1) ^ (σ₀ + 1 / 4)) :=
          mul_le_mul (by linarith) hpow (by positivity) hC_nn
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds s₀ hr)).differentiableWithinAt

/-- `Lchi3Complex` is complex-differentiable at every point with `3/4 < s.re`. -/
theorem differentiableAt_Lchi3Complex {s : ℂ} (hs : (3 : ℝ) / 4 < s.re) :
    DifferentiableAt ℂ Lchi3Complex s :=
  differentiableOn_Lchi3Complex.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

/-! ## Section 2: Log-Euler Dirichlet Coefficients and Real Euler Identity -/

/-- Minimal prime factor of a prime power `p^k` (`k >= 1`) is `p`. -/
private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    intro h
    have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have hmf_prime : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  exact (Nat.prime_dvd_prime_iff_eq hmf_prime hp).mp (hmf_prime.dvd_of_dvd_pow hdvd)

/-- Prime-power factorization exponent `(p^k).factorization p = k`. -/
private lemma factorization_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).factorization p = k := by
  rw [hp.factorization_pow, Finsupp.single_eq_same]

/-- Every prime power `n` equals `n.minFac ^ (n.factorization n.minFac)`. -/
private lemma eq_minFac_pow_factorization_of_isPrimePow {n : ℕ} (h : IsPrimePow n) :
    n = n.minFac ^ (n.factorization n.minFac) := by
  rcases h with ⟨p, k, hp_nat, hk_pos, hpk⟩
  have hp : p.Prime := Nat.prime_iff.mpr hp_nat
  have hmin : n.minFac = p := by rw [← hpk]; exact minFac_prime_pow hp hk_pos
  rw [hmin, ← hpk, factorization_prime_pow hp]

/-- Coefficient at prime power `p^k` (`k >= 1`) in `log(Lchi3InvEulerFactor p s)`. -/
noncomputable def logEulerPrimeCoeff (p k : ℕ) : ℝ :=
  if p.Prime ∧ 5 ≤ p ∧ 1 ≤ k then
    if p % 3 = 2 then
      if 2 ∣ k then -(2 : ℝ) / (k : ℝ) else 0
    else if p % 3 = 1 then
      if aReal p = 2 then -(2 : ℝ) / (k : ℝ)
      else if 3 ∣ k then -(2 : ℝ) / (k : ℝ) else (1 : ℝ) / (k : ℝ)
    else 0
  else 0

/-- Dirichlet coefficient `c_n` of `log (L(s, chi_3)⁻¹)` supported on prime powers. -/
noncomputable def logEulerCoeff (n : ℕ) : ℝ :=
  if IsPrimePow n then
    logEulerPrimeCoeff n.minFac (n.factorization n.minFac)
  else 0

lemma abs_logEulerPrimeCoeff_le (p k : ℕ) :
    |logEulerPrimeCoeff p k| ≤ if 1 ≤ k then 2 / (k : ℝ) else 0 := by
  unfold logEulerPrimeCoeff
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    split_ifs
    · rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk_pos]
    · simp; positivity
    · rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk_pos]
    · rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk_pos]
    · rw [abs_div, abs_of_pos zero_lt_one, abs_of_pos hk_pos]
      exact div_le_div_of_nonneg_right (by norm_num) hk_pos.le
    · simp; positivity
    · simp; positivity
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2.2)]
    simp

lemma logEulerCoeff_zero : logEulerCoeff 0 = 0 := by
  unfold logEulerCoeff
  simp [not_isPrimePow_zero]

lemma logEulerCoeff_one : logEulerCoeff 1 = 0 := by
  unfold logEulerCoeff
  simp [not_isPrimePow_one]

lemma logEulerCoeff_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    logEulerCoeff (p ^ k) = logEulerPrimeCoeff p k := by
  unfold logEulerCoeff
  have hpp : IsPrimePow (p ^ k) := hp.isPrimePow.pow (by omega)
  rw [ite_eq_left hpp, minFac_prime_pow hp hk, factorization_prime_pow hp]

lemma abs_logEulerCoeff_le_two (n : ℕ) : |logEulerCoeff n| ≤ 2 := by
  unfold logEulerCoeff
  split_ifs with h
  · have hp : n.minFac.Prime := Nat.minFac_prime h.ne_one
    have hk : 1 ≤ n.factorization n.minFac :=
      hp.factorization_pos_of_dvd h.pos.ne' (Nat.minFac_dvd n)
    have hle := abs_logEulerPrimeCoeff_le n.minFac (n.factorization n.minFac)
    rw [ite_eq_left hk] at hle
    have hk1 : (1 : ℝ) ≤ (n.factorization n.minFac : ℝ) := by exact_mod_cast hk
    calc |logEulerPrimeCoeff n.minFac (n.factorization n.minFac)|
        ≤ 2 / (n.factorization n.minFac : ℝ) := hle
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hk1
      _ = 2 := by norm_num
  · simp

/-- Positivity of `Lchi3InvEulerFactor p σ` for every prime `p` and `σ >= 1`. -/
lemma Lchi3InvEulerFactor_pos {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 ≤ σ) :
    0 < Lchi3InvEulerFactor p σ := by
  unfold Lchi3InvEulerFactor
  split_ifs with h5 h2
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5.2
    have hpow : (5 : ℝ) ≤ (p : ℝ) ^ (2 * σ) := by
      calc (5 : ℝ) ≤ (p : ℝ) := hp5
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (2 * σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hinv : 1 / (p : ℝ) ^ (2 * σ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  · have hmod1 : p % 3 = 1 := by
      have hne0 : p % 3 ≠ 0 := by
        intro h0
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
          (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5.2
    have hpσ : (5 : ℝ) ≤ (p : ℝ) ^ σ := by
      calc (5 : ℝ) ≤ (p : ℝ) := hp5
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ
    have hx_lt : 1 / (p : ℝ) ^ σ < 1 := by
      have : 1 / (p : ℝ) ^ σ ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpσ
      linarith
    have hx_pos : 0 < 1 / (p : ℝ) ^ σ := by positivity
    have hx2 : 1 / (p : ℝ) ^ (2 * σ) = (1 / (p : ℝ) ^ σ) ^ 2 := by
      rw [one_div_pow, show (2 * σ : ℝ) = σ + σ by ring, Real.rpow_add (by linarith), sq]
    rcases (aReal_and_bNat_of_mod_three_eq_one hp hmod1).2 with hlin | hper
    · have ha : aReal p = 2 := by
        have h := hlin 1; simp only [pow_one] at h; norm_num at h; exact h
      rw [ha, hx2]
      have hsq : 1 - 2 / (p : ℝ) ^ σ + (1 / (p : ℝ) ^ σ) ^ 2 = (1 - 1 / (p : ℝ) ^ σ) ^ 2 := by ring
      rw [hsq]
      exact sq_pos_of_pos (by linarith)
    · have ha : aReal p = -1 := by
        have h := hper 1; simp only [pow_one] at h; exact h
      rw [ha, hx2]
      have hneg : -1 / (p : ℝ) ^ σ = -(1 / (p : ℝ) ^ σ) := by ring
      rw [hneg]
      nlinarith
  · norm_num

/-- Helper: reindex a `HasSum` along `m ↦ d * (m + 1) - 1` for `d >= 1`. -/
private lemma hasSum_of_dvd_indicator {d : ℕ} (hd : 1 ≤ d) {f : ℕ → ℝ} {S : ℝ}
    (h : HasSum (fun m : ℕ => f (d * (m + 1) - 1)) S) :
    HasSum (fun k : ℕ => if d ∣ (k + 1) then f k else 0) S := by
  let emb : ℕ → ℕ := fun m => d * (m + 1) - 1
  have hinj : Function.Injective emb := by
    intro m₁ m₂ hEq
    dsimp [emb] at hEq
    have h1 : 1 ≤ d * (m₁ + 1) := by nlinarith
    have h2 : 1 ≤ d * (m₂ + 1) := by nlinarith
    have : d * (m₁ + 1) = d * (m₂ + 1) := by omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) this)
  rw [← hinj.hasSum_iff]
  · refine h.congr_fun (fun m => ?_)
    dsimp [emb]
    have hpos : 1 ≤ d * (m + 1) := by nlinarith
    have hadd : d * (m + 1) - 1 + 1 = d * (m + 1) := Nat.sub_add_cancel hpos
    rw [hadd, ite_eq_left ⟨m + 1, rfl⟩]
  · intro k hk
    have hndvd : ¬ d ∣ (k + 1) := by
      rintro ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ m =>
        apply hk
        refine ⟨m, ?_⟩
        dsimp [emb]
        omega
    rw [ite_eq_right hndvd]

/-- Exact prime-by-prime logarithm expansion at any real `σ >= 1`. -/
lemma hasSum_logEulerPrimeCoeff_eq_log {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 ≤ σ) :
    HasSum (fun k : ℕ => logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ))
      (Real.log (Lchi3InvEulerFactor p σ)) := by
  by_cases h5 : 5 ≤ p
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp5_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5
    set x : ℝ := 1 / (p : ℝ) ^ σ
    have hx_pos : 0 < x := by positivity
    have hx_lt1 : x < 1 := by
      have hpσ : (5 : ℝ) ≤ (p : ℝ) ^ σ := by
        calc (5 : ℝ) ≤ (p : ℝ) := hp5_r
          _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ
      have : x ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpσ
      linarith
    have hx_pow : ∀ m : ℕ, x ^ m = 1 / (p : ℝ) ^ ((m : ℝ) * σ) := by
      intro m
      dsimp [x]
      rw [one_div_pow, ← Real.rpow_natCast ((p : ℝ) ^ σ) m, ← Real.rpow_mul hp_pos.le, mul_comm]
    by_cases hmod2 : p % 3 = 2
    · have hfac : Lchi3InvEulerFactor p σ = 1 - x ^ 2 := by
        unfold Lchi3InvEulerFactor
        rw [ite_eq_left ⟨hp, h5⟩, ite_eq_left hmod2, hx_pow 2]
        norm_num
      rw [hfac]
      have hx2_abs : |x ^ 2| < 1 := by rw [abs_of_pos (sq_pos_of_pos hx_pos)]; nlinarith
      have hser := (Real.hasSum_pow_div_log_of_abs_lt_one hx2_abs).neg
      simp only [neg_neg] at hser
      have hre := hasSum_of_dvd_indicator (d := 2) (by omega)
        (f := fun k : ℕ => -(2 : ℝ) / ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ))
        (S := Real.log (1 - x ^ 2)) (by
          refine hser.congr_fun (fun m => ?_)
          have hsub : 2 * (m + 1) - 1 + 1 = 2 * (m + 1) := by omega
          rw [hsub]
          have hpow2 : (x ^ 2) ^ (m + 1) = 1 / (p : ℝ) ^ (((2 * (m + 1) : ℕ) : ℝ) * σ) := by
            rw [← pow_mul, hx_pow]
          rw [hpow2]
          push_cast
          field_simp)
      refine hre.congr_fun (fun k => ?_)
      unfold logEulerPrimeCoeff
      rw [ite_eq_left ⟨hp, h5, by omega⟩, ite_eq_left hmod2]
      split_ifs <;> simp
    · have hmod1 : p % 3 = 1 := by
        have hne0 : p % 3 ≠ 0 := by
          intro h0
          have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
            (Nat.dvd_of_mod_eq_zero h0)
          omega
        omega
      rcases (aReal_and_bNat_of_mod_three_eq_one hp hmod1).2 with hlin | hper
      · have ha : aReal p = 2 := by
          have h := hlin 1; simp only [pow_one] at h; norm_num at h; exact h
        have hfac : Lchi3InvEulerFactor p σ = (1 - x) ^ 2 := by
          unfold Lchi3InvEulerFactor
          rw [ite_eq_left ⟨hp, h5⟩, ite_eq_right hmod2, ha]
          have h2 : 1 / (p : ℝ) ^ (2 * σ) = x ^ 2 := by
            have := hx_pow 2; norm_num at this; simpa [one_div] using this.symm
          rw [h2]; dsimp [x]; ring
        rw [hfac, Real.log_pow]
        have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos]; exact hx_lt1
        have hser := (Real.hasSum_pow_div_log_of_abs_lt_one hx_abs).mul_left (-2 : ℝ)
        have hsum_eq : -2 * -Real.log (1 - x) = (2 : ℕ) * Real.log (1 - x) := by push_cast; ring
        rw [hsum_eq] at hser
        refine hser.congr_fun (fun k => ?_)
        unfold logEulerPrimeCoeff
        rw [ite_eq_left ⟨hp, h5, by omega⟩, ite_eq_right hmod2, ite_eq_left hmod1, ite_eq_left ha,
          hx_pow (k + 1)]
        push_cast; ring
      · have ha : aReal p = -1 := by
          have h := hper 1; simp only [pow_one] at h; exact h
        have ha_ne : aReal p ≠ 2 := by rw [ha]; norm_num
        have hfac : Lchi3InvEulerFactor p σ = (1 - x ^ 3) / (1 - x) := by
          unfold Lchi3InvEulerFactor
          rw [ite_eq_left ⟨hp, h5⟩, ite_eq_right hmod2, ha]
          have h2 : 1 / (p : ℝ) ^ (2 * σ) = x ^ 2 := by
            have := hx_pow 2; norm_num at this; simpa [one_div] using this.symm
          rw [h2, show -1 / (p : ℝ) ^ σ = -x by dsimp [x]; ring]
          have hne : 1 - x ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hfac, Real.log_div (by nlinarith [sq_nonneg x]) (by linarith)]
        have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos]; exact hx_lt1
        have hx3_abs : |x ^ 3| < 1 := by rw [abs_of_pos (pow_pos hx_pos 3)]; nlinarith [sq_nonneg x]
        have hser1 := Real.hasSum_pow_div_log_of_abs_lt_one hx_abs
        have hser3 := (Real.hasSum_pow_div_log_of_abs_lt_one hx3_abs).neg
        simp only [neg_neg] at hser3
        have hre3 := hasSum_of_dvd_indicator (d := 3) (by omega)
          (f := fun k : ℕ => -(3 : ℝ) / ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ))
          (S := Real.log (1 - x ^ 3)) (by
            refine hser3.congr_fun (fun m => ?_)
            have hsub : 3 * (m + 1) - 1 + 1 = 3 * (m + 1) := by omega
            rw [hsub]
            have hpow3 : (x ^ 3) ^ (m + 1) = 1 / (p : ℝ) ^ (((3 * (m + 1) : ℕ) : ℝ) * σ) := by
              rw [← pow_mul, hx_pow]
            rw [hpow3]
            push_cast
            field_simp)
        have hser1' : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ))
            (-Real.log (1 - x)) := by
          refine hser1.congr_fun (fun k => ?_)
          rw [hx_pow (k + 1)]; push_cast; ring
        have hcomb := hre3.add hser1'
        have hval : Real.log (1 - x ^ 3) + -Real.log (1 - x) =
            Real.log (1 - x ^ 3) - Real.log (1 - x) := by ring
        rw [hval] at hcomb
        refine hcomb.congr_fun (fun k => ?_)
        unfold logEulerPrimeCoeff
        rw [ite_eq_left ⟨hp, h5, by omega⟩, ite_eq_right hmod2, ite_eq_left hmod1, ite_eq_right ha_ne]
        split_ifs <;> ring
  · have hfac : Lchi3InvEulerFactor p σ = 1 := by
      unfold Lchi3InvEulerFactor
      rw [ite_eq_right (fun h => h5 h.2)]
    rw [hfac, Real.log_one]
    refine hasSum_zero.congr_fun (fun k => ?_)
    unfold logEulerPrimeCoeff
    rw [ite_eq_right (fun h => h5 h.2.1), zero_div]

/-- Absolute summability of `logEulerCoeff n / n^σ` for real `σ > 1`. -/
lemma summable_norm_logEulerCoeff_real {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => |logEulerCoeff n / (n : ℝ) ^ σ|) := by
  have hbase : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ σ) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_rpow.mpr hσ).mul_left (2 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hbase
  rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact div_le_div_of_nonneg_right (abs_logEulerCoeff_le_two n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Shared splitting identity for any `Y : ℕ` and real `σ >= 1`:
    `(∑ p ∈ primeSet Y, log(Lchi3InvEulerFactor p σ)) - (∑ n ∈ Icc 1 Y, logEulerCoeff n / n^σ)`
    equals `∑ p ∈ primeSet Y, ∑' k, if Y < p^(k+1) then logEulerPrimeCoeff p (k+1) / p^((k+1)*σ) else 0`. -/
private lemma primeSet_log_sub_Icc_eq (Y : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ p ∈ primeSet Y, Real.log (Lchi3InvEulerFactor p σ)) -
      (∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ) ^ σ) =
      ∑ p ∈ primeSet Y, ∑' k : ℕ, if Y < p ^ (k + 1) then
        logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0 := by
  have hsplit_p : ∀ p ∈ primeSet Y,
      Real.log (Lchi3InvEulerFactor p σ) =
        (∑ k ∈ (Finset.range Y).filter (fun k => p ^ (k + 1) ≤ Y),
          logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ)) +
        ∑' k : ℕ, if Y < p ^ (k + 1) then
          logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hhas := hasSum_logEulerPrimeCoeff_eq_log hp_prime hσ
    rw [← hhas.tsum_eq]
    set S : Finset ℕ := (Finset.range Y).filter (fun k => p ^ (k + 1) ≤ Y)
    have hcompl : ∀ k : ℕ, (k ∉ S) ↔ Y < p ^ (k + 1) := by
      intro k
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_le]
      constructor
      · intro h
        by_cases hkY : k < Y
        · exact h hkY
        · have hpow_ge : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
          have hpow_le : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp_prime.two_le _
          omega
      · intro h _; exact h
    rw [← hhas.summable.sum_add_tsum_compl (s := S)]
    congr 1
    rw [tsum_subtype (s := (S : Set ℕ)ᶜ) (f := fun k => logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ))]
    refine tsum_congr (fun k => ?_)
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_notMem (by simpa using hk), ite_eq_right (fun hlt => (hcompl k).mpr hlt hk)]
    · rw [Set.indicator_of_mem (by simpa using hk), ite_eq_left ((hcompl k).mp hk)]
  have hhead : (∑ p ∈ primeSet Y,
      ∑ k ∈ (Finset.range Y).filter (fun k => p ^ (k + 1) ≤ Y),
        logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ)) =
      ∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ) ^ σ := by
    rw [Finset.sum_sigma']
    symm
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Y) IsPrimePow]
    have hzero : ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => ¬ IsPrimePow n),
        logEulerCoeff n / (n : ℝ) ^ σ = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      unfold logEulerCoeff
      rw [ite_eq_right (Finset.mem_filter.mp hn).2, zero_div]
    rw [hzero, add_zero]
    refine Finset.sum_nbij'
      (fun n => (⟨n.minFac, n.factorization n.minFac - 1⟩ : Σ _ : ℕ, ℕ))
      (fun pk => pk.1 ^ (pk.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hpp⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnY⟩
      have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
      have hk1 : 1 ≤ n.factorization n.minFac :=
        hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
      have hpow : n.minFac ^ (n.factorization n.minFac - 1 + 1) = n := by
        rw [Nat.sub_add_cancel hk1]
        exact (eq_minFac_pow_factorization_of_isPrimePow hpp).symm
      have hpY : n.minFac ≤ Y := le_trans (Nat.minFac_le (by omega)) hnY
      have hkY : n.factorization n.minFac - 1 < Y := by
        have hlt : n.factorization n.minFac < 2 ^ n.factorization n.minFac := Nat.lt_two_pow_self
        have h2p : 2 ^ n.factorization n.minFac ≤ n.minFac ^ n.factorization n.minFac :=
          Nat.pow_le_pow_left hp.two_le _
        have heq := eq_minFac_pow_factorization_of_isPrimePow hpp
        omega
      simp only [Finset.mem_sigma, primeSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨⟨hp.one_le, hpY⟩, hp⟩, ⟨hkY, by rw [hpow]; exact hnY⟩⟩
    · intro pk hpk
      simp only [Finset.mem_sigma, primeSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hpk
      rcases hpk with ⟨⟨_, hp⟩, ⟨_, hleY⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, hleY⟩, hp.isPrimePow.pow (by omega)⟩
    · intro n hn
      have hpp : IsPrimePow n := (Finset.mem_filter.mp hn).2
      have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
      have hk1 : 1 ≤ n.factorization n.minFac :=
        hp.factorization_pos_of_dvd hpp.pos.ne' (Nat.minFac_dvd n)
      rw [Nat.sub_add_cancel hk1]
      exact (eq_minFac_pow_factorization_of_isPrimePow hpp).symm
    · intro pk hpk
      simp only [Finset.mem_sigma, primeSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hpk
      have hp : pk.1.Prime := hpk.1.2
      have hmin : (pk.1 ^ (pk.2 + 1)).minFac = pk.1 := minFac_prime_pow hp (by omega)
      ext
      · exact hmin
      · simp only [hmin, factorization_prime_pow hp, Nat.add_sub_cancel]; rfl
    · intro n hn
      have hpp : IsPrimePow n := (Finset.mem_filter.mp hn).2
      have hp : n.minFac.Prime := Nat.minFac_prime hpp.ne_one
      have hk1 : 1 ≤ n.factorization n.minFac :=
        hp.factorization_pos_of_dvd hpp.pos.ne' (Nat.minFac_dvd n)
      have hpow : n = n.minFac ^ n.factorization n.minFac :=
        eq_minFac_pow_factorization_of_isPrimePow hpp
      unfold logEulerCoeff
      rw [ite_eq_left hpp, Nat.sub_add_cancel hk1]
      congr 1
      conv_lhs => rw [hpow]
      push_cast
      rw [← Real.rpow_natCast (n.minFac : ℝ) (n.factorization n.minFac),
        ← Real.rpow_mul (by exact_mod_cast hp.pos.le)]
  rw [Finset.sum_congr rfl hsplit_p, Finset.sum_add_distrib, hhead, add_sub_cancel_left]

/-- Indicator predicate for higher prime powers `p^k` with `k >= 2`. -/
private def IsHigherPrimePow (n : ℕ) : Prop :=
  IsPrimePow n ∧ 2 ≤ n.factorization n.minFac

/-- The sum of `2 / n` over all higher prime powers `p^k` (`k >= 2`) converges. -/
private lemma summable_higherPrimePow_bound :
    Summable (fun n : ℕ => if IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) := by
  have hp2_sum : Summable (fun p : ℕ => if p.Prime then (4 : ℝ) / (p : ℝ) ^ 2 else 0) := by
    have hsq : Summable (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv, Real.rpow_two] using
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).mul_left (4 : ℝ)
    refine hsq.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_)
    split_ifs <;> [exact le_rfl; positivity]
  refine summable_of_sum_le (fun n => by split_ifs <;> positivity) (fun s => ?_)
    (c := ∑' p : ℕ, if p.Prime then (4 : ℝ) / (p : ℝ) ^ 2 else 0)
  let P : Finset ℕ := (s.image Nat.minFac).filter Nat.Prime
  have hgroup : (∑ n ∈ s, if IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) ≤
      ∑ p ∈ P, ∑ n ∈ s.filter (fun n => IsHigherPrimePow n ∧ n.minFac = p), (2 : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_biUnion]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_filter.mp hn with ⟨hns, hhpp⟩
      refine Finset.mem_biUnion.mpr ⟨n.minFac, ?_, Finset.mem_filter.mpr ⟨hns, hhpp, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hns, Nat.minFac_prime hhpp.1.ne_one⟩
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr (fun n hn₁ hn₂ => ?_)
      exact hne ((Finset.mem_filter.mp hn₁).2.2.symm.trans (Finset.mem_filter.mp hn₂).2.2)
  have hprime_le : ∀ p ∈ P,
      (∑ n ∈ s.filter (fun n => IsHigherPrimePow n ∧ n.minFac = p), (2 : ℝ) / (n : ℝ)) ≤
        (4 : ℝ) / (p : ℝ) ^ 2 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    let K : Finset ℕ := (s.filter (fun n => IsHigherPrimePow n ∧ n.minFac = p)).image
      (fun n => n.factorization p - 2)
    have hre : (∑ n ∈ s.filter (fun n => IsHigherPrimePow n ∧ n.minFac = p), (2 : ℝ) / (n : ℝ)) =
        ∑ m ∈ K, (2 : ℝ) / (p : ℝ) ^ (m + 2) := by
      symm
      refine Finset.sum_nbij' (fun m => p ^ (m + 2)) (fun n => n.factorization p - 2)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases Finset.mem_filter.mp hn with ⟨hns, ⟨hpp, hk2⟩, hmin⟩
        have hpow : p ^ (n.factorization p - 2 + 2) = n := by
          rw [Nat.sub_add_cancel (hmin ▸ hk2), ← hmin]
          exact (eq_minFac_pow_factorization_of_isPrimePow hpp).symm
        rwa [hpow]
      · intro n hn; exact Finset.mem_image_of_mem _ hn
      · intro m _; rw [factorization_prime_pow hp_prime, Nat.add_sub_cancel]
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, ⟨hpp, hk2⟩, hmin⟩
        rw [Nat.sub_add_cancel (hmin ▸ hk2), ← hmin]
        exact (eq_minFac_pow_factorization_of_isPrimePow hpp).symm
      · intro m _; push_cast; rfl
    rw [hre]
    have hgeom : Summable (fun m : ℕ => (2 : ℝ) / (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ m) :=
      (summable_geometric_of_lt_one (by positivity)
        (by have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith)).mul_left _
    have hsum_eq : ∑' m : ℕ, (2 : ℝ) / (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ m =
        (2 : ℝ) / (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ))⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
        (by have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith)]
    calc ∑ m ∈ K, (2 : ℝ) / (p : ℝ) ^ (m + 2)
        = ∑ m ∈ K, (2 : ℝ) / (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ m := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [pow_add, one_div_pow]; ring
      _ ≤ ∑' m : ℕ, (2 : ℝ) / (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ m :=
          hgeom.sum_le_tsum K (fun _ _ => by positivity)
      _ = (2 : ℝ) / (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ))⁻¹ := hsum_eq
      _ ≤ (2 : ℝ) / (p : ℝ) ^ 2 * 2 := by
          have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
            have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
            linarith
          have hinv : (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
            simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h12
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (4 : ℝ) / (p : ℝ) ^ 2 := by ring
  calc (∑ n ∈ s, if IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0)
      ≤ ∑ p ∈ P, ∑ n ∈ s.filter (fun n => IsHigherPrimePow n ∧ n.minFac = p), (2 : ℝ) / (n : ℝ) := hgroup
    _ ≤ ∑ p ∈ P, (4 : ℝ) / (p : ℝ) ^ 2 := Finset.sum_le_sum hprime_le
    _ = ∑ p ∈ P, if p.Prime then (4 : ℝ) / (p : ℝ) ^ 2 else 0 :=
        Finset.sum_congr rfl (fun p hp => (ite_eq_left (Finset.mem_filter.mp hp).2).symm)
    _ ≤ ∑' p : ℕ, if p.Prime then (4 : ℝ) / (p : ℝ) ^ 2 else 0 :=
        hp2_sum.sum_le_tsum P (fun _ _ => by split_ifs <;> positivity)

/-- Unified tail bound for ANY `σ >= 1`: the discrepancy between
    `∑_{p <= Y} log(Lchi3InvEulerFactor p σ)` and `∑_{1 <= n <= Y} logEulerCoeff n / n^σ`
    is bounded by the higher prime-power tail `∑'_{n > Y, IsHigherPrimePow n} 2 / n`! -/
private lemma primeSet_sum_sub_Icc_bound_ge_one (Y : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) :
    |(∑ p ∈ primeSet Y, Real.log (Lchi3InvEulerFactor p σ)) -
      (∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ) ^ σ)| ≤
      ∑' n : ℕ, if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0 := by
  rw [primeSet_log_sub_Icc_eq Y hσ]
  have htail_base : Summable (fun n : ℕ => if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) :=
    summable_higherPrimePow_bound.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · positivity
      · exact le_rfl)
  have hterm_le : ∀ p ∈ primeSet Y,
      |∑' k : ℕ, if Y < p ^ (k + 1) then
        logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0| ≤
      ∑' n : ℕ, if Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p then (2 : ℝ) / (n : ℝ) else 0 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpY : p ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hsum_abs : Summable (fun k : ℕ => if Y < p ^ (k + 1) then (2 : ℝ) / (p : ℝ) ^ (k + 1) else 0) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hgeom : Summable (fun k : ℕ => (2 : ℝ) * (1 / (p : ℝ)) ^ k) :=
        (summable_geometric_of_lt_one (by positivity)
          (by have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith)).mul_left _
      refine hgeom.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · have : (1 / (p : ℝ)) ^ (k + 1) ≤ (1 / (p : ℝ)) ^ k := by
          rw [pow_succ]
          have h1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          nlinarith [pow_nonneg (show 0 ≤ 1 / (p : ℝ) by positivity) k]
        rw [one_div_pow] at this
        calc (2 : ℝ) / (p : ℝ) ^ (k + 1) = 2 * (1 / (p : ℝ) ^ (k + 1)) := by ring
          _ ≤ 2 * (1 / (p : ℝ)) ^ k := by linarith
      · positivity
    have hterm_b : ∀ k : ℕ,
        ‖if Y < p ^ (k + 1) then
          logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0‖ ≤
        if Y < p ^ (k + 1) then (2 : ℝ) / (p : ℝ) ^ (k + 1) else 0 := by
      intro k
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
        have hle := abs_logEulerPrimeCoeff_le p (k + 1)
        rw [ite_eq_left (by omega)] at hle
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        have h2 : |logEulerPrimeCoeff p (k + 1)| ≤ 2 :=
          hle.trans ((div_le_div_of_nonneg_left (by norm_num) zero_lt_one hk1).trans (by norm_num))
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
        have hpow_ge : (p : ℝ) ^ (k + 1) ≤ (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (le_mul_of_one_le_right (by positivity) hσ)
        calc |logEulerPrimeCoeff p (k + 1)| / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ)
            ≤ 2 / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) :=
              div_le_div_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          _ ≤ 2 / (p : ℝ) ^ (k + 1) :=
              div_le_div_of_nonneg_left (by norm_num) (pow_pos (by exact_mod_cast hp_prime.pos) _) hpow_ge
      · simp
    have hnorm_le : |∑' k : ℕ, if Y < p ^ (k + 1) then
        logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0| ≤
      ∑' k : ℕ, if Y < p ^ (k + 1) then (2 : ℝ) / (p : ℝ) ^ (k + 1) else 0 := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm (hsum_abs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_b)).trans
        (Summable.tsum_le_tsum hterm_b (hsum_abs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_b) hsum_abs)
    refine hnorm_le.trans (le_of_eq ?_)
    let emb : ℕ → ℕ := fun k => p ^ (k + 1)
    have hinj : Function.Injective emb := fun k₁ k₂ hEq => by
      have := Nat.pow_right_injective hp_prime.two_le hEq
      omega
    have hre := Function.Injective.tsum_eq hinj
      (f := fun n : ℕ => if Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p then (2 : ℝ) / (n : ℝ) else 0)
      (fun n hn => by
        have hne : (if Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p then (2 : ℝ) / (n : ℝ) else 0) ≠ 0 := hn
        have hcond : Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p := by
          by_contra hc; exact hne (ite_eq_right hc)
        rcases hcond with ⟨_, ⟨hpp, hk2⟩, hmin⟩
        refine ⟨n.factorization p - 1, ?_⟩
        dsimp [emb]
        rw [Nat.sub_add_cancel (by rw [← hmin]; omega), ← hmin]
        exact (eq_minFac_pow_factorization_of_isPrimePow hpp).symm)
    rw [← hre]
    refine tsum_congr (fun k => ?_)
    dsimp [emb]
    have hpp : IsPrimePow (p ^ (k + 1)) := hp_prime.isPrimePow.pow (by omega)
    have hmin : (p ^ (k + 1)).minFac = p := minFac_prime_pow hp_prime (by omega)
    by_cases hlt : Y < p ^ (k + 1)
    · have hk2 : 2 ≤ (p ^ (k + 1)).factorization (p ^ (k + 1)).minFac := by
        rw [hmin, factorization_prime_pow hp_prime]
        cases k with
        | zero => simp at hlt; omega
        | succ m => omega
      rw [ite_eq_left hlt, ite_eq_left ⟨hlt, ⟨hpp, hk2⟩, hmin⟩]
      push_cast; rfl
    · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt h.1)]
  calc |∑ p ∈ primeSet Y, ∑' k : ℕ, if Y < p ^ (k + 1) then
        logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0|
      ≤ ∑ p ∈ primeSet Y, |∑' k : ℕ, if Y < p ^ (k + 1) then
          logEulerPrimeCoeff p (k + 1) / (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * σ) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primeSet Y, ∑' n : ℕ,
          if Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p then (2 : ℝ) / (n : ℝ) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑' n : ℕ, ∑ p ∈ primeSet Y,
          if Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p then (2 : ℝ) / (n : ℝ) else 0 := by
        rw [Summable.tsum_finsetSum]
        intro p _
        refine htail_base.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.1⟩ h2
        · positivity
        · exact le_rfl
    _ ≤ ∑' n : ℕ, if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0 := by
        refine Summable.tsum_le_tsum (fun n => ?_) ?_ htail_base
        · by_cases hYn : Y < n ∧ IsHigherPrimePow n
          · rw [ite_eq_left hYn]
            by_cases hpm : n.minFac ∈ primeSet Y
            · rw [Finset.sum_eq_single n.minFac
                (fun p _ hpne => ite_eq_right (fun h => hpne h.2.2.symm))
                (fun hnot => absurd hpm hnot), ite_eq_left ⟨hYn.1, hYn.2, rfl⟩]
            · rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (fun (h : Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p) => hpm (h.2.2 ▸ hp)))]
              positivity
          · rw [ite_eq_right hYn, Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun (h : Y < n ∧ IsHigherPrimePow n ∧ n.minFac = _) => hYn ⟨h.1, h.2.1⟩))]
        · refine htail_base.of_nonneg_of_le
            (fun n => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (fun n => ?_)
          by_cases hYn : Y < n ∧ IsHigherPrimePow n
          · rw [ite_eq_left hYn]
            by_cases hpm : n.minFac ∈ primeSet Y
            · rw [Finset.sum_eq_single n.minFac
                (fun p _ hpne => ite_eq_right (fun h => hpne h.2.2.symm))
                (fun hnot => absurd hpm hnot), ite_eq_left ⟨hYn.1, hYn.2, rfl⟩]
            · rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (fun (h : Y < n ∧ IsHigherPrimePow n ∧ n.minFac = p) => hpm (h.2.2 ▸ hp)))]
              positivity
          · rw [ite_eq_right hYn, Finset.sum_eq_zero (fun _ _ => ite_eq_right (fun (h : Y < n ∧ IsHigherPrimePow n ∧ n.minFac = _) => hYn ⟨h.1, h.2.1⟩))]

/-- The higher prime-power tail tends to `0` as `Y -> ∞`. -/
private lemma tendsto_higherPrimePow_tail_zero :
    Tendsto (fun Y : ℕ => ∑' n : ℕ, if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0)
      atTop (nhds 0) := by
  have hsum := summable_higherPrimePow_bound
  have hsub : Tendsto (fun Y : ℕ =>
      (∑' n : ℕ, if IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) -
      ∑ n ∈ Finset.range (Y + 1), if IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0)
      atTop (nhds 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, if IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0)).sub
        (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  refine hsub.congr (fun Y => ?_)
  have hsplit := hsum.sum_add_tsum_nat_add (Y + 1)
  have hrew : (∑' n : ℕ, if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) =
      ∑' k : ℕ, if IsHigherPrimePow (k + (Y + 1)) then (2 : ℝ) / ((k + (Y + 1) : ℕ) : ℝ) else 0 := by
    have hsum_Y : Summable (fun n : ℕ => if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) :=
      hsum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · positivity
        · exact le_rfl)
    rw [← hsum_Y.sum_add_tsum_nat_add (Y + 1)]
    have h0 : ∑ n ∈ Finset.range (Y + 1),
        (if Y < n ∧ IsHigherPrimePow n then (2 : ℝ) / (n : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero (fun n hn => ite_eq_right (fun h => by have := Finset.mem_range.mp hn; omega))
    rw [h0, zero_add]
    refine tsum_congr (fun k => ?_)
    by_cases hp : IsHigherPrimePow (k + (Y + 1))
    · rw [ite_eq_left ⟨by omega, hp⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h => hp h.2), ite_eq_right hp]
  linarith

/-- Positivity of `Lchi3Real σ` for real `σ > 1`. -/
lemma Lchi3Real_pos_of_gt_one {σ : ℝ} (hσ : 1 < σ) : 0 < Lchi3Real σ := by
  have ht := tendsto_prod_Lchi3InvEulerFactor hσ
  have hge : 0 ≤ (Lchi3Real σ)⁻¹ := ge_of_tendsto' ht (fun Y =>
    Finset.prod_nonneg (fun p hp => (Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 hσ.le).le))
  have hne : Lchi3Real σ ≠ 0 := Lchi3Real_ne_zero_of_gt_one hσ
  have hinv_pos : 0 < (Lchi3Real σ)⁻¹ := lt_of_le_of_ne hge (inv_ne_zero hne).symm
  exact inv_pos.mp hinv_pos

/-- Real logarithmic Euler product identity for `σ > 1`:
    `∑' n, logEulerCoeff n / n^σ = -Real.log (Lchi3Real σ)`. -/
theorem tsum_logEulerCoeff_eq_neg_log_Lchi3Real {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, logEulerCoeff n / (n : ℝ) ^ σ) = -Real.log (Lchi3Real σ) := by
  have hLpos : 0 < Lchi3Real σ := Lchi3Real_pos_of_gt_one hσ
  have hlog_tend : Tendsto (fun Y : ℕ => ∑ p ∈ primeSet Y, Real.log (Lchi3InvEulerFactor p σ))
      atTop (nhds (-Real.log (Lchi3Real σ))) := by
    have ht := tendsto_prod_Lchi3InvEulerFactor hσ
    have hlog := (Real.continuousAt_log (inv_ne_zero hLpos.ne')).tendsto.comp ht
    rw [Real.log_inv] at hlog
    refine hlog.congr (fun Y => ?_)
    dsimp [Function.comp]
    exact Real.log_prod (s := primeSet Y)
      (fun p hp => (Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 hσ.le).ne')
  have hsum : Summable (fun n : ℕ => logEulerCoeff n / (n : ℝ) ^ σ) :=
    (summable_norm_logEulerCoeff_real hσ).of_abs
  have hpart_tend : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ) ^ σ)
      atTop (nhds (∑' n : ℕ, logEulerCoeff n / (n : ℝ) ^ σ)) := by
    have ht1 : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.range (Y + 1), logEulerCoeff n / (n : ℝ) ^ σ)
        atTop (nhds (∑' n : ℕ, logEulerCoeff n / (n : ℝ) ^ σ)) :=
      hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht1.congr (fun Y => ?_)
    rw [show Finset.range (Y + 1) = insert 0 (Finset.Icc 1 Y) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), logEulerCoeff_zero, zero_div, zero_add]
  have hdiff_tend : Tendsto (fun Y : ℕ =>
      (∑ p ∈ primeSet Y, Real.log (Lchi3InvEulerFactor p σ)) -
      (∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ) ^ σ)) atTop (nhds 0) :=
    squeeze_zero_norm (fun Y => by rw [Real.norm_eq_abs]; exact primeSet_sum_sub_Icc_bound_ge_one Y hσ.le)
      tendsto_higherPrimePow_tail_zero
  have heq := tendsto_nhds_unique (hlog_tend.sub hpart_tend) hdiff_tend
  linarith

/-! ## Section 3: Analytic Continuation to Re(z) > 0 and Nonvanishing on Re(s) >= 1 -/

/-- Complex Dirichlet series `∑' n, logEulerCoeff n / n^(1 + z)` on `Re(z) > 0`. -/
noncomputable def logEulerDirichlet (z : ℂ) : ℂ :=
  ∑' n : ℕ, (logEulerCoeff n : ℂ) / (n : ℂ) ^ (1 + z)

/-- `logEulerDirichlet` is holomorphic on `{z : C | 0 < z.re}`. -/
theorem differentiableOn_logEulerDirichlet :
    DifferentiableOn ℂ logEulerDirichlet {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  change 0 < z₀.re at hz₀
  set r : ℝ := z₀.re / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hgt1 : (1 : ℝ) < 1 + r := by linarith
  have hu : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ (1 + r)) := by
    simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_rpow.mpr hgt1).mul_left (2 : ℝ)
  have hdiff_ball : DifferentiableOn ℂ logEulerDirichlet (Metric.ball z₀ r) := by
    unfold logEulerDirichlet
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) Metric.isOpen_ball (fun n w hw => ?_)
    · intro w _
      cases n with
      | zero =>
        simp only [logEulerCoeff_zero, Complex.ofReal_zero, zero_div]
        exact (differentiableAt_const _).differentiableWithinAt
      | succ m =>
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
        have hcpow : DifferentiableAt ℂ (fun s : ℂ => ((m + 1 : ℕ) : ℂ) ^ (1 + s)) w :=
          (differentiableAt_id.const_add 1).const_cpow (Or.inl hne)
        have hne_pow : ((m + 1 : ℕ) : ℂ) ^ (1 + w) ≠ 0 := by
          rw [show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) by rfl]
          exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
        exact ((differentiableAt_const _).div hcpow hne_pow).differentiableWithinAt
    · cases n with
      | zero => simp [logEulerCoeff_zero]; positivity
      | succ m =>
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hw_dist : ‖w - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
        have hw_re : r ≤ w.re := by
          have habs : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
          have hsub := (abs_le.mp (habs.trans hw_dist.le)).1
          dsimp [r] at *; linarith
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
          show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) by rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (1 + w).re = 1 + w.re := by simp
        rw [hre]
        have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
        have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (1 + r) ≤ ((m + 1 : ℕ) : ℝ) ^ (1 + w.re) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        calc |logEulerCoeff (m + 1)| / ((m + 1 : ℕ) : ℝ) ^ (1 + w.re)
            ≤ 2 / ((m + 1 : ℕ) : ℝ) ^ (1 + w.re) :=
              div_le_div_of_nonneg_right (abs_logEulerCoeff_le_two _) (by positivity)
          _ ≤ 2 / ((m + 1 : ℕ) : ℝ) ^ (1 + r) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds z₀ hr)).differentiableWithinAt

/-- Agreement on the real half-line `x > 0`: `logEulerDirichlet (x : C) = (-Real.log (Lchi3Real (1 + x)) : C)`. -/
lemma logEulerDirichlet_ofReal {x : ℝ} (hx : 0 < x) :
    logEulerDirichlet (x : ℂ) = ((-Real.log (Lchi3Real (1 + x)) : ℝ) : ℂ) := by
  rw [← tsum_logEulerCoeff_eq_neg_log_Lchi3Real (by linarith : (1 : ℝ) < 1 + x)]
  unfold logEulerDirichlet
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  cases n with
  | zero => simp [logEulerCoeff_zero]
  | succ m =>
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Complex.ofReal_div]
    congr 1
    rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl,
      show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℕ) : ℝ) : ℂ) by rfl,
      ← Complex.ofReal_cpow hpos.le]

/-- Analytic continuation identity: `exp(logEulerDirichlet z) * Lchi3Complex(1 + z) = 1` for all `Re(z) > 0`. -/
theorem exp_logEulerDirichlet_mul_Lchi3Complex {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (logEulerDirichlet z) * Lchi3Complex (1 + z) = 1 := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro a ha b hb t s ht hs hts
    change 0 < a.re at ha
    change 0 < b.re at hb
    show 0 < (t • a + s • b).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul, zero_add]; have hs1 : s = 1 := by linarith
      rw [hs1, one_mul]; exact hb
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      nlinarith
  let Ψ : ℂ → ℂ := fun w => Complex.exp (logEulerDirichlet w) * Lchi3Complex (1 + w)
  have hΨ_diff : DifferentiableOn ℂ Ψ U := by
    intro w hw
    have hw_re : 0 < w.re := hw
    have hd1 : DifferentiableAt ℂ logEulerDirichlet w :=
      differentiableOn_logEulerDirichlet.differentiableAt (hU_open.mem_nhds hw)
    have hd2 : DifferentiableAt ℂ (fun u : ℂ => Lchi3Complex (1 + u)) w := by
      have hw1 : (3 : ℝ) / 4 < (1 + w).re := by simp; linarith
      exact (differentiableAt_Lchi3Complex hw1).comp w ((differentiableAt_id).const_add 1)
    exact ((Complex.differentiable_exp.differentiableAt.comp w hd1).mul hd2).differentiableWithinAt
  have hΨ_ana : AnalyticOnNhd ℂ Ψ U := hΨ_diff.analyticOnNhd hU_open
  have h1_ana : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U := analyticOnNhd_const
  have hreal_eq : ∀ x : ℝ, 0 < x → Ψ (x : ℂ) = 1 := by
    intro x hx
    dsimp [Ψ]
    rw [logEulerDirichlet_ofReal hx, ← Complex.ofReal_exp,
      show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl,
      Lchi3Complex_ofReal (by linarith : (1 : ℝ) ≤ 1 + x), ← Complex.ofReal_mul]
    have hLpos : 0 < Lchi3Real (1 + x) := Lchi3Real_pos_of_gt_one (by linarith)
    rw [Real.exp_neg, Real.exp_log hLpos, inv_mul_cancel₀ hLpos.ne', Complex.ofReal_one]
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, Ψ w = 1 := by
    rw [Filter.frequently_iff]
    intro s hs
    rcases Metric.mem_nhdsWithin_iff.mp hs with ⟨ε, hε, hsub⟩
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    refine ⟨((1 + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩, hreal_eq (1 + δ) (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((1 + δ : ℝ) : ℂ) - (1 : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  exact hΨ_ana.eqOn_of_preconnected_of_frequently_eq h1_ana hU_conv.isPreconnected
    (by show (0 : ℝ) < (1 : ℂ).re; simp) hfreq hz

/-- Nonvanishing of `Lchi3Complex s` on the entire closed half-plane `Re(s) >= 1`. -/
theorem Lchi3Complex_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    Lchi3Complex s ≠ 0 := by
  rcases eq_or_lt_of_le hs with hEq | hLt
  · have hrew : s = 1 + (s.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [← hEq]
      · simp
    rw [hrew]
    exact Lchi3Complex_ne_zero_of_re_eq_one s.im
  · have hpos : 0 < (s - 1).re := by simp; linarith
    have hprod := exp_logEulerDirichlet_mul_Lchi3Complex hpos
    rw [show 1 + (s - 1) = s by ring] at hprod
    intro h0
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod

/-! ## Section 4: Holomorphic Logarithm via L-Path Integral on [-delta, R] x [-R, R] -/

/-- Helper: open rectangle `{z : C | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}` is open. -/
private lemma isOpen_openRect (a b c d : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} := by
  have heq : {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} =
      ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b}) ∩ ({z : ℂ | c < z.im} ∩ {z : ℂ | z.im < d}) := by
    ext z; simp [and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-- Helper: open rectangle is convex. -/
private lemma convex_openRect (a b c d : ℝ) :
    Convex ℝ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} := by
  intro x hx y hy t s ht hs hts
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul, zero_add]; have hs1 : s = 1 := by linarith
      rw [hs1, one_mul]; exact hy1
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have h1 : t * a < t * x.re := mul_lt_mul_of_pos_left hx1 ht_pos
      have h2 : s * a ≤ s * y.re := mul_le_mul_of_nonneg_left hy1.le hs
      linarith [show (t + s) * a = a by rw [hts, one_mul]]
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul, zero_add]; have hs1 : s = 1 := by linarith
      rw [hs1, one_mul]; exact hy2
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have h1 : t * x.re < t * b := mul_lt_mul_of_pos_left hx2 ht_pos
      have h2 : s * y.re ≤ s * b := mul_le_mul_of_nonneg_left hy2.le hs
      linarith [show (t + s) * b = b by rw [hts, one_mul]]
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul, zero_add]; have hs1 : s = 1 := by linarith
      rw [hs1, one_mul]; exact hy3
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have h1 : t * c < t * x.im := mul_lt_mul_of_pos_left hx3 ht_pos
      have h2 : s * c ≤ s * y.im := mul_le_mul_of_nonneg_left hy3.le hs
      linarith [show (t + s) * c = c by rw [hts, one_mul]]
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul, zero_add]; have hs1 : s = 1 := by linarith
      rw [hs1, one_mul]; exact hy4
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have h1 : t * x.im < t * d := mul_lt_mul_of_pos_left hx4 ht_pos
      have h2 : s * y.im ≤ s * d := mul_le_mul_of_nonneg_left hy4.le hs
      linarith [show (t + s) * d = d by rw [hts, one_mul]]

/-- Helper: L-path antiderivative on an open rectangle containing `0` is holomorphic with derivative `F`. -/
private lemma hasDerivAt_L_path_integral {a b c d : ℝ} (ha : a < 0) (hb : 0 < b)
    (hc : c < 0) (hd : 0 < d) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d})
    (L₀ : ℂ) :
    let g : ℂ → ℂ := fun z =>
      L₀ + (∫ t : ℝ in (0 : ℝ)..z.re, F (t : ℂ)) +
        Complex.I * (∫ s : ℝ in (0 : ℝ)..z.im, F ((z.re : ℂ) + (s : ℂ) * Complex.I))
    ∀ z₀ : ℂ, a < z₀.re → z₀.re < b → c < z₀.im → z₀.im < d → HasDerivAt g (F z₀) z₀ := by
  intro g z₀ hz₀a hz₀b hz₀c hz₀d
  let U : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}
  have hU_open : IsOpen U := isOpen_openRect a b c d
  have hF_cont : ContinuousOn F U := hF.continuousOn
  have hrect_sub : ∀ x₁ x₂ y₁ y₂ : ℝ,
      a < x₁ → x₁ < b → a < x₂ → x₂ < b → c < y₁ → y₁ < d → c < y₂ → y₂ < d →
      Set.uIcc x₁ x₂ ×ℂ Set.uIcc y₁ y₂ ⊆ U := by
    intro x₁ x₂ y₁ y₂ hx₁a hx₁b hx₂a hx₂b hy₁c hy₁d hy₂c hy₂d w hw
    rcases Complex.mem_reProdIm.mp hw with ⟨hwx, hwy⟩
    rw [Set.mem_uIcc] at hwx hwy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hwx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    · rcases hwx with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    · rcases hwy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    · rcases hwy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  have hdiff_formula : ∀ z ∈ U,
      g z - g z₀ = (∫ t : ℝ in z₀.re..z.re, F ((t : ℂ) + (z₀.im : ℂ) * Complex.I)) +
        Complex.I * (∫ s : ℝ in z₀.im..z.im, F ((z.re : ℂ) + (s : ℂ) * Complex.I)) := by
    intro z hz
    rcases hz with ⟨hza, hzb, hzc, hzd⟩
    have hcauchy : (∫ t : ℝ in z₀.re..z.re, F ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
        (∫ t : ℝ in z₀.re..z.re, F ((t : ℂ) + (z₀.im : ℂ) * Complex.I)) +
        Complex.I * (∫ s : ℝ in (0 : ℝ)..z₀.im, F ((z.re : ℂ) + (s : ℂ) * Complex.I)) -
        Complex.I * (∫ s : ℝ in (0 : ℝ)..z₀.im, F ((z₀.re : ℂ) + (s : ℂ) * Complex.I)) = 0 := by
      have hsub := hrect_sub z₀.re z.re 0 z₀.im hz₀a hz₀b hza hzb hc hd hz₀c hz₀d
      have hdiff_sub : DifferentiableOn ℂ F
          (Set.uIcc ((z₀.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).re ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I).re ×ℂ
           Set.uIcc ((z₀.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I).im ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I).im) := by
        refine hF.mono (fun w hw => hsub ?_)
        simpa [Complex.mem_reProdIm] using hw
      simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
        ((z₀.re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) hdiff_sub
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
    have hcont_h0 : ∀ u v : ℝ, a < u → u < b → a < v → v < b →
        IntervalIntegrable (fun t : ℝ => F (t : ℂ)) MeasureTheory.volume u v := by
      intro u v hua hub hva hvb
      have hmap : ContinuousOn (fun t : ℝ => (t : ℂ)) (Set.uIcc u v) :=
        Complex.continuous_ofReal.continuousOn
      refine (hF_cont.comp hmap (fun t ht => ?_)).intervalIntegrable
      rw [Set.mem_uIcc] at ht
      refine ⟨?_, ?_, by simp [hc], by simp [hd]⟩
      · simp; rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      · simp; rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hcont_vz : ∀ u v : ℝ, c < u → u < d → c < v → v < d →
        IntervalIntegrable (fun s : ℝ => F ((z.re : ℂ) + (s : ℂ) * Complex.I)) MeasureTheory.volume u v := by
      intro u v huc hud hvc hvd
      have hmap : ContinuousOn (fun s : ℝ => (z.re : ℂ) + (s : ℂ) * Complex.I) (Set.uIcc u v) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      refine (hF_cont.comp hmap (fun s hs => ?_)).intervalIntegrable
      rw [Set.mem_uIcc] at hs
      refine ⟨by simp [hza], by simp [hzb], ?_, ?_⟩
      · simp; rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      · simp; rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hadd_x := intervalIntegral.integral_add_adjacent_intervals
      (hcont_h0 0 z₀.re ha hb hz₀a hz₀b) (hcont_h0 z₀.re z.re hz₀a hz₀b hza hzb)
    have hadd_y := intervalIntegral.integral_add_adjacent_intervals
      (hcont_vz 0 z₀.im hc hd hz₀c hz₀d) (hcont_vz z₀.im z.im hz₀c hz₀d hzc hzd)
    dsimp [g]
    linear_combination hcauchy - hadd_x - Complex.I * hadd_y
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hF_ca : ContinuousAt F z₀ := hF_cont.continuousAt (hU_open.mem_nhds ⟨hz₀a, hz₀b, hz₀c, hz₀d⟩)
  rcases Metric.continuousAt_iff.mp hF_ca (ε / 2) (by linarith) with ⟨r₁, hr₁_pos, hr₁⟩
  rcases Metric.isOpen_iff.mp hU_open z₀ ⟨hz₀a, hz₀b, hz₀c, hz₀d⟩ with ⟨r₂, hr₂_pos, hr₂⟩
  set r : ℝ := min (r₁ / 2) r₂
  have hr_pos : 0 < r := lt_min (by linarith) hr₂_pos
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun z hz => ?_⟩
  have hz_lt_r1 : ‖z - z₀‖ < r₁ / 2 := by
    have hlt : dist z z₀ < r₁ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    rwa [dist_eq_norm] at hlt
  have hz_U : z ∈ U := hr₂ (lt_of_lt_of_le hz (min_le_right _ _))
  rw [hdiff_formula z hz_U]
  have hsub_eq : ((∫ t : ℝ in z₀.re..z.re, F ((t : ℂ) + (z₀.im : ℂ) * Complex.I)) +
      Complex.I * (∫ s : ℝ in z₀.im..z.im, F ((z.re : ℂ) + (s : ℂ) * Complex.I))) -
      (z - z₀) • F z₀ =
      (∫ t : ℝ in z₀.re..z.re, (F ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - F z₀)) +
      Complex.I * (∫ s : ℝ in z₀.im..z.im, (F ((z.re : ℂ) + (s : ℂ) * Complex.I) - F z₀)) := by
    have hcont1 : IntervalIntegrable (fun t : ℝ => F ((t : ℂ) + (z₀.im : ℂ) * Complex.I))
        MeasureTheory.volume z₀.re z.re := by
      have hmap : ContinuousOn (fun t : ℝ => (t : ℂ) + (z₀.im : ℂ) * Complex.I) (Set.uIcc z₀.re z.re) :=
        Complex.continuous_ofReal.continuousOn.add continuousOn_const
      refine (hF_cont.comp hmap (fun t ht => ?_)).intervalIntegrable
      have hsub := hrect_sub z₀.re z.re z₀.im z₀.im hz₀a hz₀b hz_U.1 hz_U.2.1 hz₀c hz₀d hz₀c hz₀d
      exact hsub (Complex.mem_reProdIm.mpr ⟨by simpa using ht, by simp⟩)
    have hcont2 : IntervalIntegrable (fun s : ℝ => F ((z.re : ℂ) + (s : ℂ) * Complex.I))
        MeasureTheory.volume z₀.im z.im := by
      have hmap : ContinuousOn (fun s : ℝ => (z.re : ℂ) + (s : ℂ) * Complex.I) (Set.uIcc z₀.im z.im) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      refine (hF_cont.comp hmap (fun s hs => ?_)).intervalIntegrable
      have hsub := hrect_sub z.re z.re z₀.im z.im hz_U.1 hz_U.2.1 hz_U.1 hz_U.2.1 hz₀c hz₀d hz_U.2.2.1 hz_U.2.2.2
      exact hsub (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hs⟩)
    rw [intervalIntegral.integral_sub hcont1 intervalIntegrable_const,
      intervalIntegral.integral_sub hcont2 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, Complex.real_smul, Complex.real_smul]
    have hzz₀ : z - z₀ = ((z.re - z₀.re : ℝ) : ℂ) + ((z.im - z₀.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hzz₀]
    ring
  rw [hsub_eq]
  have h1 : ‖∫ t : ℝ in z₀.re..z.re, (F ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - F z₀)‖ ≤
      (ε / 2) * |z.re - z₀.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
    have hdist : dist ((t : ℂ) + (z₀.im : ℂ) * Complex.I) z₀ < r₁ := by
      rw [dist_eq_norm]
      have hrew : ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - z₀ = ((t - z₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hrew, Complex.norm_real, Real.norm_eq_abs]
      have hle : |t - z₀.re| ≤ |z.re - z₀.re| := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      linarith
    have hlt := hr₁ hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have h2 : ‖∫ s : ℝ in z₀.im..z.im, (F ((z.re : ℂ) + (s : ℂ) * Complex.I) - F z₀)‖ ≤
      (ε / 2) * |z.im - z₀.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
    have hdist : dist ((z.re : ℂ) + (s : ℂ) * Complex.I) z₀ < r₁ := by
      rw [dist_eq_norm]
      have hrew : ((z.re : ℂ) + (s : ℂ) * Complex.I) - z₀ =
          ((z.re - z₀.re : ℝ) : ℂ) + ((s - z₀.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hrew]
      have hle_im : |s - z₀.im| ≤ |z.im - z₀.im| := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have him_le : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
      calc ‖((z.re - z₀.re : ℝ) : ℂ) + ((s - z₀.im : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((z.re - z₀.re : ℝ) : ℂ)‖ + ‖((s - z₀.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re - z₀.re| + |s - z₀.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖z - z₀‖ + ‖z - z₀‖ := by linarith
        _ < r₁ := by linarith
    have hlt := hr₁ hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
  have him_le : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
  calc ‖(∫ t : ℝ in z₀.re..z.re, (F ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - F z₀)) +
        Complex.I * (∫ s : ℝ in z₀.im..z.im, (F ((z.re : ℂ) + (s : ℂ) * Complex.I) - F z₀))‖
      ≤ ‖∫ t : ℝ in z₀.re..z.re, (F ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - F z₀)‖ +
        ‖Complex.I * (∫ s : ℝ in z₀.im..z.im, (F ((z.re : ℂ) + (s : ℂ) * Complex.I) - F z₀))‖ :=
        norm_add_le _ _
    _ = ‖∫ t : ℝ in z₀.re..z.re, (F ((t : ℂ) + (z₀.im : ℂ) * Complex.I) - F z₀)‖ +
        ‖∫ s : ℝ in z₀.im..z.im, (F ((z.re : ℂ) + (s : ℂ) * Complex.I) - F z₀)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (ε / 2) * |z.re - z₀.re| + (ε / 2) * |z.im - z₀.im| := by linarith
    _ ≤ (ε / 2) * ‖z - z₀‖ + (ε / 2) * ‖z - z₀‖ := by nlinarith
    _ = ε * ‖z - z₀‖ := by ring

/-- Helper: if a complex function is real-valued on `[0, ∞)` and complex-differentiable at `t > 0`,
    its complex derivative at `(t : C)` has imaginary part `0`. -/
private lemma im_deriv_eq_zero_of_real_on_Ici {f : ℂ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (t : ℂ))
    (hreal : ∀ x : ℝ, 0 ≤ x → (f (x : ℂ)).im = 0) (ht : 0 < t) :
    (deriv f (t : ℂ)).im = 0 := by
  have hd : HasDerivAt (fun x : ℝ => f (x : ℂ)) (deriv f (t : ℂ)) t := by
    simpa [mul_one] using hf.hasDerivAt.comp_ofReal
  have him : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) (deriv f (t : ℂ)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hzero : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) 0 t := by
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    change ∀ᶠ x : ℝ in nhds t, (f (x : ℂ)).im = 0
    rw [Metric.eventually_nhds_iff]
    refine ⟨t, ht, fun x hx => ?_⟩
    have hx_nn : 0 ≤ x := by
      have : |x - t| < t := by simpa [Real.dist_eq] using hx
      linarith [(abs_lt.mp this).1]
    exact hreal x hx_nn
  exact him.unique hzero

set_option maxHeartbeats 600000 in
/-- Holomorphic extension of `logEulerDirichlet` across the line `Re(z) = 0` on every rectangle `[-δ, R] x [-R, R]`. -/
theorem exists_holomorphic_ext_logEulerDirichlet (R : ℝ) (hR : 2 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ g : ℂ → ℂ,
      (∀ z : ℂ, -δ ≤ z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R → DifferentiableAt ℂ g z) ∧
      (∀ z : ℂ, 0 < z.re → z.re ≤ R → -R ≤ z.im → z.im ≤ R →
        g z = ∑' n : ℕ, (logEulerCoeff n : ℂ) / (n : ℂ) ^ (1 + z)) ∧
      g 0 = ((-Real.log (Lchi3Real 1) : ℝ) : ℂ) := by
  have hopen_nz : IsOpen {z : ℂ | -(1 : ℝ) / 8 < z.re ∧ Lchi3Complex (1 + z) ≠ 0} := by
    have h1 : IsOpen {z : ℂ | -(1 : ℝ) / 8 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hcont : ContinuousOn (fun z : ℂ => Lchi3Complex (1 + z)) {z : ℂ | -(1 : ℝ) / 8 < z.re} := by
      refine differentiableOn_Lchi3Complex.continuousOn.comp
        (continuous_const.add continuous_id).continuousOn (fun z hz => ?_)
      change -(1 : ℝ) / 8 < z.re at hz
      show (3 : ℝ) / 4 < (1 + z).re
      simp; linarith
    exact hcont.isOpen_inter_preimage h1 isOpen_compl_singleton
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
      ∀ z : ℂ, -2 * δ < z.re → z.re < R + 1 → -(R + 1) < z.im → z.im < R + 1 →
        Lchi3Complex (1 + z) ≠ 0 := by
    let K : Set ℂ := (fun y : ℝ => (y : ℂ) * Complex.I) '' Set.Icc (-(R + 1)) (R + 1)
    have hK_comp : IsCompact K :=
      isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
    have hK_sub : K ⊆ {z : ℂ | -(1 : ℝ) / 8 < z.re ∧ Lchi3Complex (1 + z) ≠ 0} := by
      rintro _ ⟨y, _, rfl⟩
      exact ⟨by simp; norm_num, Lchi3Complex_ne_zero_of_one_le_re (by simp)⟩
    rcases hK_comp.exists_thickening_subset_open hopen_nz hK_sub with ⟨r, hr_pos, hr_sub⟩
    refine ⟨min (r / 3) (1 / 16), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
    intro z hza hzb hzc hzd
    by_cases hre0 : 0 ≤ z.re
    · exact Lchi3Complex_ne_zero_of_one_le_re (by simp; linarith)
    · have hz_neg : z.re < 0 := lt_of_not_ge hre0
      have hz_mem_K : (z.im : ℂ) * Complex.I ∈ K := ⟨z.im, ⟨hzc.le, hzd.le⟩, rfl⟩
      have hdist : dist z ((z.im : ℂ) * Complex.I) < r := by
        rw [dist_eq_norm]
        have hrew : z - (z.im : ℂ) * Complex.I = (z.re : ℂ) := by apply Complex.ext <;> simp
        rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hz_neg]
        have hle : min (r / 3) (1 / 16) ≤ r / 3 := min_le_left _ _
        linarith
      exact (hr_sub (Metric.mem_thickening_iff.mpr ⟨_, hz_mem_K, hdist⟩)).2
  rcases hδ_exists with ⟨δ, hδ_pos, hδ_le, hnz⟩
  refine ⟨δ, hδ_pos, by linarith, ?_⟩
  let U : Set ℂ := {z : ℂ | -2 * δ < z.re ∧ z.re < R + 1 ∧ -(R + 1) < z.im ∧ z.im < R + 1}
  have hU_open : IsOpen U := isOpen_openRect (-2 * δ) (R + 1) (-(R + 1)) (R + 1)
  have hU_conv : Convex ℝ U := convex_openRect (-2 * δ) (R + 1) (-(R + 1)) (R + 1)
  let L1 : ℂ → ℂ := fun z => Lchi3Complex (1 + z)
  have hL1_diff : DifferentiableOn ℂ L1 U := by
    intro z hz
    have hre : (3 : ℝ) / 4 < (1 + z).re := by simp; linarith [hz.1, hδ_le]
    exact ((differentiableAt_Lchi3Complex hre).comp z ((differentiableAt_id).const_add 1)).differentiableWithinAt
  let F : ℂ → ℂ := fun z => -(deriv L1 z) / L1 z
  have hF_diff : DifferentiableOn ℂ F U :=
    (hL1_diff.deriv hU_open).neg.div hL1_diff (fun z hz => hnz z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
  let L₀ : ℂ := ((-Real.log (Lchi3Real 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z =>
    L₀ + (∫ t : ℝ in (0 : ℝ)..z.re, F (t : ℂ)) +
      Complex.I * (∫ s : ℝ in (0 : ℝ)..z.im, F ((z.re : ℂ) + (s : ℂ) * Complex.I))
  have hg_hasDeriv : ∀ z ∈ U, HasDerivAt g (F z) z := fun z hz =>
    hasDerivAt_L_path_integral (by linarith) (by linarith) (by linarith) (by linarith) hF_diff L₀
      z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have hg0 : g 0 = L₀ := by dsimp [g]; simp
  have hexp_g : ∀ z ∈ U, Complex.exp (g z) * L1 z = 1 := by
    let Q : ℂ → ℂ := fun z => Complex.exp (g z) * L1 z
    have hQ_deriv : ∀ z ∈ U, HasDerivAt Q 0 z := by
      intro z hz
      have hdg := hg_hasDeriv z hz
      have hdL : HasDerivAt L1 (deriv L1 z) z :=
        (hL1_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
      have hmul : HasDerivAt Q (Complex.exp (g z) * F z * L1 z + Complex.exp (g z) * deriv L1 z) z :=
        ((Complex.hasDerivAt_exp (g z)).comp z hdg).mul hdL
      have hzero : Complex.exp (g z) * F z * L1 z + Complex.exp (g z) * deriv L1 z = 0 := by
        have hnz_z : L1 z ≠ 0 := hnz z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
        dsimp [F]
        field_simp [hnz_z]
        ring
      rwa [hzero] at hmul
    have hQ_const : ∀ z ∈ U, Q z = Q 0 := fun z hz =>
      hU_conv.is_const_of_fderivWithin_eq_zero (fun w hw => (hQ_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen hU_open hw, (hQ_deriv w hw).hasFDerivAt.fderiv]
          ext; simp)
        hz ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
    intro z hz
    change Q z = 1
    rw [hQ_const z hz]
    dsimp [Q]
    rw [hg0]
    dsimp [L₀, L1]
    rw [add_zero, ← Complex.ofReal_exp, show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl,
      Lchi3Complex_ofReal le_rfl, ← Complex.ofReal_mul, Real.exp_neg,
      Real.exp_log Lchi3Real_one_pos, inv_mul_cancel₀ Lchi3Real_one_pos.ne', Complex.ofReal_one]
  have hg_eq_V : ∀ z ∈ U, 0 < z.re → g z = logEulerDirichlet z := by
    let V : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < R + 1 ∧ -(R + 1) < z.im ∧ z.im < R + 1}
    have hV_open : IsOpen V := isOpen_openRect 0 (R + 1) (-(R + 1)) (R + 1)
    have hV_conv : Convex ℝ V := convex_openRect 0 (R + 1) (-(R + 1)) (R + 1)
    have hV_sub_U : V ⊆ U := fun z hz => ⟨by linarith [hz.1], hz.2.1, hz.2.2.1, hz.2.2.2⟩
    have hexp_diff : ∀ z ∈ V, Complex.exp (g z - logEulerDirichlet z) = 1 := by
      intro z hz
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      have h1 := hexp_g z (hV_sub_U hz)
      have h2 := exp_logEulerDirichlet_mul_Lchi3Complex hz.1
      exact mul_right_cancel₀ (Lchi3Complex_ne_zero_of_one_le_re (by simp; linarith [hz.1])) (h1.trans h2.symm)
    have hdiff_deriv : ∀ z ∈ V, HasDerivAt (fun w : ℂ => g w - logEulerDirichlet w) 0 z := by
      intro z hz
      have hdg := hg_hasDeriv z (hV_sub_U hz)
      have hdh : DifferentiableAt ℂ logEulerDirichlet z :=
        differentiableOn_logEulerDirichlet.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1)
      have hsub := hdg.sub hdh.hasDerivAt
      have hexp_d := (Complex.hasDerivAt_exp (g z - logEulerDirichlet z)).comp z hsub
      have hconst_d : HasDerivAt (fun w : ℂ => Complex.exp (g w - logEulerDirichlet w)) 0 z :=
        (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hV_open.mem_nhds hz) hexp_diff)
      have heq0 : Complex.exp (g z - logEulerDirichlet z) * (F z - deriv logEulerDirichlet z) = 0 :=
        hexp_d.unique hconst_d
      rw [hexp_diff z hz, one_mul] at heq0
      rwa [heq0] at hsub
    have h1_mem_V : (1 : ℂ) ∈ V := ⟨by simp, by simp; linarith, by simp; linarith, by simp; linarith⟩
    let D : ℂ → ℂ := fun w => g w - logEulerDirichlet w
    have hD_deriv : ∀ z ∈ V, HasDerivAt D 0 z := hdiff_deriv
    have hconst_V : ∀ z ∈ V, D z = D 1 := fun z hz =>
      hV_conv.is_const_of_fderivWithin_eq_zero
        (fun w hw => (hD_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen hV_open hw, (hD_deriv w hw).hasFDerivAt.fderiv]
          ext; simp)
        hz h1_mem_V
    have hF_real : ∀ t : ℝ, 0 < t → t ≤ 1 → (F (t : ℂ)).im = 0 := by
      intro t ht0 ht1
      have ht_U : (t : ℂ) ∈ U := ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
      have hL1_real : ∀ x : ℝ, 0 ≤ x → (L1 (x : ℂ)).im = 0 := by
        intro x hx
        dsimp [L1]
        rw [show (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) by push_cast; rfl,
          Lchi3Complex_ofReal (by linarith), Complex.ofReal_im]
      have hd_im : (deriv L1 (t : ℂ)).im = 0 :=
        im_deriv_eq_zero_of_real_on_Ici (hL1_diff.differentiableAt (hU_open.mem_nhds ht_U)) hL1_real ht0
      have hL_im : (L1 (t : ℂ)).im = 0 := hL1_real t ht0.le
      dsimp [F]
      rw [show -(deriv L1 (t : ℂ)) = ((-(deriv L1 (t : ℂ)).re : ℝ) : ℂ) by
        apply Complex.ext <;> simp [hd_im]]
      rw [show L1 (t : ℂ) = ((L1 (t : ℂ)).re : ℂ) by apply Complex.ext <;> simp [hL_im]]
      rw [← Complex.ofReal_div, Complex.ofReal_im]
    have hg1_im : (g 1).im = 0 := by
      have hg1 : g 1 = L₀ + ∫ t : ℝ in (0 : ℝ)..1, F (t : ℂ) := by
        dsimp [g]
        simp only [intervalIntegral.integral_same, mul_zero, add_zero]
      rw [hg1, Complex.add_im]
      have hL0_im : L₀.im = 0 := by simp [L₀]
      rw [hL0_im, zero_add]
      have hcont_F : IntervalIntegrable (fun t : ℝ => F (t : ℂ)) MeasureTheory.volume 0 1 := by
        have hmap : ContinuousOn (fun t : ℝ => (t : ℂ)) (Set.uIcc 0 1) :=
          Complex.continuous_ofReal.continuousOn
        refine (hF_diff.continuousOn.comp hmap (fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact ⟨by simp; linarith [ht.1], by simp; linarith [ht.2], by simp; linarith, by simp; linarith⟩
      have him_int : (∫ t : ℝ in (0 : ℝ)..1, F (t : ℂ)).im =
          ∫ t : ℝ in (0 : ℝ)..1, (F (t : ℂ)).im :=
        (Complex.imCLM.intervalIntegral_comp_comm hcont_F).symm
      rw [him_int]
      have hae : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (F (t : ℂ)).im = 0 := fun t ht => hF_real t ht.1 ht.2
      rw [intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hae, MeasureTheory.integral_zero]
    have hh1_im : (logEulerDirichlet 1).im = 0 := by
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, logEulerDirichlet_ofReal zero_lt_one, Complex.ofReal_im]
    have hdiff_1_zero : g 1 - logEulerDirichlet 1 = 0 := by
      have him0 : (g 1 - logEulerDirichlet 1).im = 0 := by simp [hg1_im, hh1_im]
      have hrew : g 1 - logEulerDirichlet 1 = (((g 1 - logEulerDirichlet 1).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hexp1 := hexp_diff 1 h1_mem_V
      rw [hrew, ← Complex.ofReal_exp] at hexp1
      have hre_exp : Real.exp (g 1 - logEulerDirichlet 1).re = 1 :=
        Complex.ofReal_injective (by simpa using hexp1)
      have hre0 : (g 1 - logEulerDirichlet 1).re = 0 :=
        Real.exp_injective (by simpa [Real.exp_zero] using hre_exp)
      rw [hrew, hre0, Complex.ofReal_zero]
    intro z hzU hzpos
    have hzV : z ∈ V := ⟨hzpos, hzU.2.1, hzU.2.2.1, hzU.2.2.2⟩
    have h : g z - logEulerDirichlet z = g 1 - logEulerDirichlet 1 := hconst_V z hzV
    rw [hdiff_1_zero] at h
    exact sub_eq_zero.mp h
  refine ⟨g, ?_, ?_, hg0⟩
  · intro z h1 h2 h3 h4
    exact (hg_hasDeriv z ⟨by linarith, by linarith, by linarith, by linarith⟩).differentiableAt
  · intro z h1 h2 h3 h4
    exact hg_eq_V z ⟨by linarith, by linarith, by linarith, by linarith⟩ h1

/-! ## Section 5: Euler Product Convergence at s = 1 and Main Term Limit -/

/-- **Euler Product Convergence at `s = 1`**:
    `∏_{p <= Y} Lchi3InvEulerFactor p 1 -> (Lchi3Real 1)⁻¹` as `Y -> ∞`. -/
theorem tendsto_prod_Lchi3InvEulerFactor_one :
    Tendsto (fun Y : ℕ => ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1)
      atTop (nhds (Lchi3Real 1)⁻¹) := by
  have htaub : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 Y, (logEulerCoeff n : ℂ) / (n : ℂ))
      atTop (nhds ((-Real.log (Lchi3Real 1) : ℝ) : ℂ)) :=
    newman_tauberian_dirichlet (M := 2) (by norm_num)
      (by simp [logEulerCoeff_zero])
      (fun n _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_logEulerCoeff_le_two n)
      ((-Real.log (Lchi3Real 1) : ℝ) : ℂ)
      exists_holomorphic_ext_logEulerDirichlet
  have hreal_part : Tendsto (fun Y : ℕ => ∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ))
      atTop (nhds (-Real.log (Lchi3Real 1))) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp htaub
    simp only [Complex.ofReal_re] at hre
    refine hre.congr (fun Y => ?_)
    dsimp [Function.comp]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by rfl, ← Complex.ofReal_div, Complex.ofReal_re]
  have hdiff_tend : Tendsto (fun Y : ℕ =>
      (∑ p ∈ primeSet Y, Real.log (Lchi3InvEulerFactor p 1)) -
      (∑ n ∈ Finset.Icc 1 Y, logEulerCoeff n / (n : ℝ))) atTop (nhds 0) :=
    squeeze_zero_norm (fun Y => by
      rw [Real.norm_eq_abs]
      simpa [Real.rpow_one] using primeSet_sum_sub_Icc_bound_ge_one Y le_rfl)
      tendsto_higherPrimePow_tail_zero
  have hlog_tend : Tendsto (fun Y : ℕ => ∑ p ∈ primeSet Y, Real.log (Lchi3InvEulerFactor p 1))
      atTop (nhds (-Real.log (Lchi3Real 1))) := by
    have h := hdiff_tend.add hreal_part
    simp only [zero_add] at h
    refine h.congr (fun Y => by ring)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_tend
  rw [Real.exp_neg, Real.exp_log Lchi3Real_one_pos] at hexp
  refine hexp.congr (fun Y => ?_)
  dsimp [Function.comp]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  exact Real.exp_log (Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl)

/-- **Pillar A Complete**: `mainTermConst Y -> sigma0` as `Y -> ∞`. -/
theorem tendsto_mainTermConst_sigma0 :
    Tendsto mainTermConst atTop (nhds sigma0) :=
  tendsto_mainTermConst_of_Lchi3_euler tendsto_prod_Lchi3InvEulerFactor_one

end HeathBrown2001

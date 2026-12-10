import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDEulerFactor
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDEulerProduct
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDIterSmoothing
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDSelbergDelangePackage

/-!
# Selberg-Delange Type Formula for `r^•(n) ξ^{Ω(n)}` (Lemma 11.2)

Assembles the Euler product (`EulerProduct`), uniform Euler quotient bounds (`EulerFactor`),
iterated Cesàro Mellin inversion (`IterSmoothing`), and keyhole contour shift
(`ContourShift` / `SelbergDelangePackage`) to prove `Conjectures.Goldbach.KcOmegaSelbergDelange`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

private lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  unfold rho
  refine Finset.prod_nonneg fun p hp => ?_
  have hgt : 2 < p := (Finset.mem_filter.mp hp).2
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
  exact div_nonneg (by linarith) (by linarith)

private lemma rfun_nonneg (b : ℤ) (d : ℕ) : 0 ≤ rfun b d := by
  unfold rfun
  split_ifs
  · exact rho_nonneg d
  · exact le_rfl

private lemma rflat_nonneg (b : ℤ) (d : ℕ) : 0 ≤ rflat b d := by
  unfold rflat
  refine mul_nonneg ?_ (rfun_nonneg b d)
  split_ifs <;> norm_num

private lemma coeff_pos_eq_norm (flat : Bool) (b : ℤ) (ξ : ℂ) (n : ℕ) :
    coeff flat b (‖ξ‖ : ℂ) n = ((‖coeff flat b ξ n‖ : ℝ) : ℂ) := by
  unfold coeff
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hnn : 0 ≤ (if flat then rflat b n else rfun b n) := by
      cases flat
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact rfun_nonneg b n
      · simp only [↓reduceIte]; exact rflat_nonneg b n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, norm_pow, ofReal_mul, ofReal_pow]

private lemma lseries_term_coeff_eq (flat : Bool) (b : ℤ) (w s : ℂ) (n : ℕ) :
    LSeries.term (coeff flat b w) s n = coeff flat b w n * (n : ℂ) ^ (-s) := by
  by_cases hn : n = 0
  · subst hn; simp [coeff]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

private lemma integrable_LSeries_mul_iterKernel {k : ℕ} {a : ℕ → ℂ} {y h : ℝ}
    (hy : 0 < y) (hh : 0 < h)
    (hAbs : Summable fun n : ℕ => ‖LSeries.term a (2 : ℂ) n‖) :
    Integrable (fun t : ℝ => LSeries a (2 + (t : ℂ) * Complex.I) *
      iterKernel k y h (2 + (t : ℂ) * Complex.I)) volume := by
  have hL_cont : Continuous (fun t : ℝ => LSeries a (2 + (t : ℂ) * Complex.I)) := by
    refine continuous_tsum (fun n => ?_) hAbs fun n t => ?_
    · by_cases hn : n = 0
      · subst hn; simpa using continuous_const
      · simp only [LSeries.term_of_ne_zero hn]
        refine continuous_const.div ?_ fun t => ?_
        · have heq : (fun u : ℝ => (n : ℂ) ^ ((2 : ℂ) + (u : ℂ) * Complex.I)) =
              fun u : ℝ => Complex.exp (Complex.log (n : ℂ) * ((2 : ℂ) + (u : ℂ) * Complex.I)) := by
            funext u; exact Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn) _
          rw [heq]
          exact (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).cexp
        · rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact Complex.exp_ne_zero _
    · by_cases hn : n = 0
      · subst hn; simp
      · simp only [LSeries.term_of_ne_zero hn, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, re_ofNat, mul_I_re,
          ofReal_im, neg_zero, add_zero, le_rfl]
  have hK_cont : Continuous (fun t : ℝ => iterKernel k y h (2 + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hmem : (2 : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | 0 < s.re} := by simp
    exact ((differentiableOn_iterKernel k hy hh).continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)).comp
      (f := fun u : ℝ => (2 : ℂ) + (u : ℂ) * Complex.I)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  let A_sum : ℝ := ∑' n : ℕ, ‖LSeries.term a (2 : ℂ) n‖
  let C_bd : ℝ := A_sum * ((2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * h) ^ ((2 : ℝ) + ((k + 1 : ℕ) : ℝ)) /
    h ^ (k + 1))
  refine (integrable_inv_one_add_sq.const_mul C_bd).mono' (hL_cont.mul hK_cont).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul]
  have hL_le : ‖LSeries a (2 + (t : ℂ) * Complex.I)‖ ≤ A_sum := by
    have hterm_eq : ∀ n : ℕ, ‖LSeries.term a (2 + (t : ℂ) * Complex.I) n‖ = ‖LSeries.term a (2 : ℂ) n‖ := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [LSeries.term_of_ne_zero hn, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, re_ofNat, mul_I_re,
          ofReal_im, neg_zero, add_zero]
    exact (norm_tsum_le_tsum_norm (hAbs.congr fun n => (hterm_eq n).symm)).trans_eq (tsum_congr hterm_eq)
  have hK_le := norm_iterKernel_le k hy hh (s := 2 + (t : ℂ) * Complex.I) (by simp)
  have hre2 : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
  rw [hre2] at hK_le
  have hnorm_sq : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hnorm_ge1 : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ := by
    have := Complex.re_le_norm ((2 : ℂ) + (t : ℂ) * Complex.I); simp at this; linarith
  have hpow_ge : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2) := by
    rw [pow_add]
    have h1 : (1 : ℝ) ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ k := one_le_pow₀ hnorm_ge1
    nlinarith [sq_nonneg t]
  have hK2 : ‖iterKernel k y h (2 + (t : ℂ) * Complex.I)‖ ≤
      ((2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * h) ^ ((2 : ℝ) + ((k + 1 : ℕ) : ℝ)) / h ^ (k + 1)) *
        (1 + t ^ 2)⁻¹ := by
    calc ‖iterKernel k y h (2 + (t : ℂ) * Complex.I)‖
        ≤ (2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * h) ^ ((2 : ℝ) + ((k + 1 : ℕ) : ℝ)) /
            (h ^ (k + 1) * ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2)) := hK_le
      _ ≤ (2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * h) ^ ((2 : ℝ) + ((k + 1 : ℕ) : ℝ)) /
            (h ^ (k + 1) * (1 + t ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
      _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
  calc ‖LSeries a (2 + (t : ℂ) * Complex.I)‖ * ‖iterKernel k y h (2 + (t : ℂ) * Complex.I)‖
      ≤ A_sum * (((2 : ℝ) ^ (k + 1) * (y + ((k + 1 : ℕ) : ℝ) * h) ^ ((2 : ℝ) + ((k + 1 : ℕ) : ℝ)) / h ^ (k + 1)) *
          (1 + t ^ 2)⁻¹) :=
        mul_le_mul hL_le hK2 (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
    _ = C_bd * (1 + t ^ 2)⁻¹ := by dsimp only [C_bd]; ring

/-- Positive-majorant unsmoothing bound: the difference between the `k`-fold smoothed sum and the
sharp sum `∑_{1 ≤ n ≤ X} coeff flat b ξ n` is dominated by the short-interval difference of the
positive-majorant smoothed sums at `X ± Δ`. -/
private lemma unsmooth_norm_le {k : ℕ} {flat : Bool} {b : ℤ} {ξ : ℂ} {X h : ℝ}
    (hX : 0 < X) (hh : 0 < h) (_h4Δ : 4 * (((k + 1 : ℕ) : ℝ) * h) ≤ X) :
    let Δ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    ‖(∑' n : ℕ, coeff flat b ξ n * ((iterCutoffR k X h n : ℝ) : ℂ)) -
      (∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff flat b ξ n)‖ ≤
    ‖(∑' n : ℕ, coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X + Δ) h n : ℝ) : ℂ)) -
      (∑' n : ℕ, coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X - Δ) h n : ℝ) : ℂ))‖ := by
  intro Δ
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  let N : ℕ := Nat.floor (X + 2 * Δ) + 1
  have hN_gt : X + 2 * Δ < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hfloor_le : Nat.floor X ≤ N := by
    have h1 : Nat.floor X ≤ Nat.floor (X + 2 * Δ) := Nat.floor_mono (by linarith)
    dsimp only [N]; omega
  -- All three `tsum`s vanish outside `Finset.Icc 1 N`
  have htsum_eq : ∀ (w : ℂ) (y : ℝ), y ≤ X + Δ →
      (∑' n : ℕ, coeff flat b w n * ((iterCutoffR k y h n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 N, coeff flat b w n * ((iterCutoffR k y h n : ℝ) : ℂ) := by
    intro w y hy
    refine tsum_eq_sum fun n hn => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hgt
    · have hn0 : n = 0 := by omega
      subst hn0; simp [coeff]
    · have hn_ge : y + ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) := by
        have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
        dsimp only [Δ] at hy hN_gt; linarith
      rw [(iterCutoffR_bounds k hh n).2.2.2 y hn_ge, ofReal_zero, mul_zero]
  rw [htsum_eq ξ X (by linarith), htsum_eq (‖ξ‖ : ℂ) (X + Δ) le_rfl,
    htsum_eq (‖ξ‖ : ℂ) (X - Δ) (by linarith)]
  have hS_rew : (∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff flat b ξ n) =
      ∑ n ∈ Finset.Icc 1 N, coeff flat b ξ n * (((if n ≤ Nat.floor X then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    have hfilt : Finset.Icc 1 (Nat.floor X) = (Finset.Icc 1 N).filter (fun n => n ≤ Nat.floor X) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [hS_rew, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hrew_lhs : (∑ n ∈ Finset.Icc 1 N,
        (coeff flat b ξ n * ((iterCutoffR k X h n : ℝ) : ℂ) -
          coeff flat b ξ n * (((if n ≤ Nat.floor X then (1 : ℝ) else 0) : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Icc 1 N, coeff flat b ξ n *
        (((iterCutoffR k X h n - if n ≤ Nat.floor X then (1 : ℝ) else 0 : ℝ) : ℂ)) :=
    Finset.sum_congr rfl fun n _ => by push_cast; ring
  have hrew_rhs : (∑ n ∈ Finset.Icc 1 N,
        (coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X + Δ) h n : ℝ) : ℂ) -
          coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X - Δ) h n : ℝ) : ℂ))) =
      (((∑ n ∈ Finset.Icc 1 N, ‖coeff flat b ξ n‖ *
        (iterCutoffR k (X + Δ) h n - iterCutoffR k (X - Δ) h n) : ℝ) : ℂ)) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_pos_eq_norm, ofReal_mul, ofReal_sub]; ring
  rw [hrew_lhs, hrew_rhs]
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ‖coeff flat b ξ n * (((iterCutoffR k X h n - if n ≤ Nat.floor X then (1 : ℝ) else 0 : ℝ) : ℂ))‖ ≤
        ‖coeff flat b ξ n‖ * (iterCutoffR k (X + Δ) h n - iterCutoffR k (X - Δ) h n) := by
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hbd := iterCutoffR_bounds k hh (n : ℝ)
    have hdiff_nn : 0 ≤ iterCutoffR k (X + Δ) h n - iterCutoffR k (X - Δ) h n :=
      sub_nonneg.mpr (hbd.2.1 (X - Δ) (X + Δ) (by linarith))
    by_cases hle : n ≤ Nat.floor X
    · have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hle
      rw [ite_eq_left hle, hbd.2.2.1 X hnX, sub_self, abs_zero]
      exact hdiff_nn
    · rw [ite_eq_right hle, sub_zero, abs_of_nonneg (hbd.1 X).1]
      have hXn : X < (n : ℝ) := by
        by_contra hnot; exact hle ((Nat.le_floor_iff hX.le).mpr (not_lt.mp hnot))
      by_cases hnΔ : (n : ℝ) ≤ X + Δ
      · rw [hbd.2.2.1 (X + Δ) hnΔ,
          hbd.2.2.2 (X - Δ) (by dsimp only [Δ]; linarith), sub_zero]
        exact (hbd.1 X).2
      · have hnΔ' : X + Δ < (n : ℝ) := not_le.mp hnΔ
        rw [hbd.2.2.2 X (by dsimp only [Δ] at hnΔ'; linarith)]
        exact hdiff_nn
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖coeff flat b ξ n‖ *
      (iterCutoffR k (X + Δ) h n - iterCutoffR k (X - Δ) h n) := by
    refine Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) ?_
    exact sub_nonneg.mpr ((iterCutoffR_bounds k hh n).2.1 (X - Δ) (X + Δ) (by linarith))
  calc ‖∑ n ∈ Finset.Icc 1 N, coeff flat b ξ n *
          (((iterCutoffR k X h n - if n ≤ Nat.floor X then (1 : ℝ) else 0 : ℝ) : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖coeff flat b ξ n *
          (((iterCutoffR k X h n - if n ≤ Nat.floor X then (1 : ℝ) else 0 : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖coeff flat b ξ n‖ *
          (iterCutoffR k (X + Δ) h n - iterCutoffR k (X - Δ) h n) := Finset.sum_le_sum hpt
    _ = ‖((∑ n ∈ Finset.Icc 1 N, ‖coeff flat b ξ n‖ *
          (iterCutoffR k (X + Δ) h n - iterCutoffR k (X - Δ) h n) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hsum_nn]

/-- Single-branch Selberg-Delange theorem (unified over `flat = false` and `flat = true`). -/
private lemma selberg_delange_branch {R M K_H C_H X₀ C_sd X₁ X : ℝ} {k : ℕ} (flat : Bool)
    (hR : 0 < R) (_hM : 1 ≤ M) (hrad_le : rad R flat ≤ M)
    (hKH : 1 ≤ K_H) (hCH : 1 ≤ C_H) (hX₀4 : Real.exp (Real.exp 4) ≤ X₀)
    (_hCsd : 1 ≤ C_sd) (hX₀ : X₀ ≤ X) (_hX₁ : X₁ ≤ X)
    (hH_all :
      let η : ℝ := 1 / Real.log (2 * Real.log X)
      η ≤ (1 - σR R flat) / 4 ∧
      ∀ (b : ℤ), b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 → allowed R flat b →
        ∀ ξ : ℂ, ‖ξ‖ ≤ rad R flat →
          DifferentiableOn ℂ (H_total flat b ξ) {s : ℂ | σR R flat < s.re} ∧
          (∀ s : ℂ, 1 - η ≤ s.re → ‖H_total flat b ξ s‖ ≤ C_H * (Real.log (Real.log X)) ^ K_H) ∧
          (∀ s : ℂ, ‖s - 1‖ ≤ η →
            ‖H_total flat b ξ s - H_total flat b ξ 1‖ ≤
              C_H * (Real.log (Real.log X)) ^ K_H * ‖s - 1‖))
    (hcontour : ∀ (σ₀ B_H : ℝ),
      let L : ℝ := Real.log X
      let η : ℝ := 1 / Real.log (2 * L)
      let δ : ℝ := L ^ (-(2 * M + 4))
      σ₀ < 1 - η → 1 ≤ B_H →
      (∀ (ξ : ℂ), ‖ξ‖ ≤ M → ∀ (H : ℂ → ℂ),
        DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re} →
        (∀ s : ℂ, 1 - η ≤ s.re → ‖H s‖ ≤ B_H) →
        (∀ s : ℂ, ‖s - 1‖ ≤ η → ‖H s - H 1‖ ≤ B_H * ‖s - 1‖) →
        ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
            zetaPow ξ (2 + (t : ℂ) * Complex.I) * H (2 + (t : ℂ) * Complex.I) *
              iterKernel k X (δ * X) (2 + (t : ℂ) * Complex.I)) -
          (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * H 1 / Complex.Gamma ξ‖ ≤
          C_sd * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M) ∧
      (∀ (ξ : ℂ), ‖ξ‖ ≤ M → ∀ (H_pos : ℂ → ℂ),
        DifferentiableOn ℂ H_pos {s : ℂ | σ₀ < s.re} →
        (∀ s : ℂ, 1 - η ≤ s.re → ‖H_pos s‖ ≤ B_H) →
        let Δ : ℝ := ((k + 1 : ℕ) : ℝ) * (δ * X)
        4 * Δ ≤ X ∧
        ‖(1 / (2 * Real.pi)) • (∫ t : ℝ,
            zetaPow (‖ξ‖ : ℂ) (2 + (t : ℂ) * Complex.I) * H_pos (2 + (t : ℂ) * Complex.I) *
              (iterKernel k (X + Δ) (δ * X) (2 + (t : ℂ) * Complex.I) -
                iterKernel k (X - Δ) (δ * X) (2 + (t : ℂ) * Complex.I)))‖ ≤
          C_sd * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M))
    {b : ℤ} (hb : b ≠ 0) (hbX : (Int.natAbs b : ℝ) ≤ X ^ 2) (hall : allowed R flat b)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ rad R flat) :
    ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => Gpart flat b ξ y) Filter.atTop (nhds G) ∧
      ‖(∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff flat b ξ n) -
        ((X : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log X) : ℂ)) *
          ξ ^ (if Even b then 0 else 1) / Complex.Gamma ξ) * G‖ ≤
        (2 * C_sd * C_H) * X * Real.exp ((ξ.re - 2) * Real.log (Real.log X)) *
          (Real.log (Real.log X)) ^ (K_H + M) := by
  let L : ℝ := Real.log X
  let η : ℝ := 1 / Real.log (2 * L)
  let δ : ℝ := L ^ (-(2 * M + 4))
  let h : ℝ := δ * X
  let Δ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  let B_H : ℝ := C_H * (Real.log L) ^ K_H
  have hX4 : Real.exp (Real.exp 4) ≤ X := hX₀4.trans hX₀
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX4
  have hL_ge : Real.exp 4 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hX4; rwa [Real.log_exp] at this
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 4) hL_ge
  have hll_ge4 : 4 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 4) hL_ge; rwa [Real.log_exp] at this
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL_pos _
  have hh_pos : 0 < h := mul_pos hδ_pos hX_pos
  have hσ_lt : σR R flat < 1 - η := by
    have hη_le : η ≤ (1 - σR R flat) / 4 := hH_all.1
    linarith [(σR_bounds hR flat).2]
  have hBH_ge1 : 1 ≤ B_H := by
    have hpow : (1 : ℝ) ≤ (Real.log L) ^ K_H := Real.one_le_rpow (by linarith) (by linarith)
    dsimp only [B_H]; nlinarith
  have hξ_M : ‖ξ‖ ≤ M := hξ.trans hrad_le
  have hξp_rad : ‖(‖ξ‖ : ℂ)‖ ≤ rad R flat := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; exact hξ
  have hH_ξ := hH_all.2 b hb hbX hall ξ hξ
  have hH_pos := hH_all.2 b hb hbX hall (‖ξ‖ : ℂ) hξp_rad
  have hpkg := hcontour (σR R flat) B_H hσ_lt hBH_ge1
  have hMain := hpkg.1 ξ hξ_M (H_total flat b ξ) hH_ξ.1 hH_ξ.2.1 hH_ξ.2.2
  have hDiff := hpkg.2 ξ hξ_M (H_total flat b (‖ξ‖ : ℂ)) hH_pos.1 hH_pos.2.1
  -- Connect `LSeries` to `zetaPow * H_total` on `Re s = 2`
  have hAbs_of : ∀ w : ℂ, ‖w‖ ≤ rad R flat →
      Summable (fun n : ℕ => ‖LSeries.term (coeff flat b w) (2 : ℂ) n‖) := by
    intro w hw
    have h1 := (dirichletSeries_eq_zetaPow_mul_H hR flat hb hall hw (s := (2 : ℂ)) (by norm_num)).1
    exact h1.congr fun n => by rw [lseries_term_coeff_eq]
  have hLS_of : ∀ (w : ℂ), ‖w‖ ≤ rad R flat → ∀ t : ℝ,
      LSeries (coeff flat b w) (2 + (t : ℂ) * Complex.I) =
        zetaPow w (2 + (t : ℂ) * Complex.I) * H_total flat b w (2 + (t : ℂ) * Complex.I) := by
    intro w hw t
    have h1 := (dirichletSeries_eq_zetaPow_mul_H hR flat hb hall hw
      (s := 2 + (t : ℂ) * Complex.I) (by simp)).2
    rw [← h1]
    exact tsum_congr fun n => lseries_term_coeff_eq flat b w _ n
  have hAvg_eq : (∑' n : ℕ, coeff flat b ξ n * ((iterCutoffR k X h n : ℝ) : ℂ)) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        zetaPow ξ (2 + (t : ℂ) * Complex.I) * H_total flat b ξ (2 + (t : ℂ) * Complex.I) *
          iterKernel k X h (2 + (t : ℂ) * Complex.I)) := by
    have hinv := iterCutoff_tsum_eq_vertical k (coeff flat b ξ) (by simp [coeff])
      hX_pos hh_pos two_pos (hAbs_of ξ hξ)
    simp only [ofReal_ofNat] at hinv
    rw [hinv]
    exact congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [hLS_of ξ hξ t]))
  have h4Δ : 4 * Δ ≤ X := hDiff.1
  have hx1_pos : 0 < X + Δ := by
    have : 0 < Δ := by dsimp only [Δ]; positivity
    linarith
  have hx2_pos : 0 < X - Δ := by linarith
  have hDiff_eq : (∑' n : ℕ, coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X + Δ) h n : ℝ) : ℂ)) -
        (∑' n : ℕ, coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X - Δ) h n : ℝ) : ℂ)) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        zetaPow (‖ξ‖ : ℂ) (2 + (t : ℂ) * Complex.I) * H_total flat b (‖ξ‖ : ℂ) (2 + (t : ℂ) * Complex.I) *
          (iterKernel k (X + Δ) h (2 + (t : ℂ) * Complex.I) -
            iterKernel k (X - Δ) h (2 + (t : ℂ) * Complex.I))) := by
    have hAbs_p := hAbs_of (‖ξ‖ : ℂ) hξp_rad
    have hinv1 := iterCutoff_tsum_eq_vertical k (coeff flat b (‖ξ‖ : ℂ)) (by simp [coeff])
      hx1_pos hh_pos two_pos hAbs_p
    have hinv2 := iterCutoff_tsum_eq_vertical k (coeff flat b (‖ξ‖ : ℂ)) (by simp [coeff])
      hx2_pos hh_pos two_pos hAbs_p
    simp only [ofReal_ofNat] at hinv1 hinv2
    rw [hinv1, hinv2, ← smul_sub, ← integral_sub
      (integrable_LSeries_mul_iterKernel hx1_pos hh_pos hAbs_p)
      (integrable_LSeries_mul_iterKernel hx2_pos hh_pos hAbs_p)]
    exact congrArg ((1 / (2 * Real.pi)) • ·) (integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [hLS_of (‖ξ‖ : ℂ) hξp_rad t]; ring))
  -- Combine `unsmooth_norm_le`, `hMain`, and `hDiff`
  refine ⟨H_core flat b ξ 1, tendsto_Gpart_H_core_one hR flat hb hall hξ, ?_⟩
  have hM_eq : ((X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) *
        ξ ^ (if Even b then 0 else 1) / Complex.Gamma ξ) * H_core flat b ξ 1 =
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * H_total flat b ξ 1 / Complex.Gamma ξ := by
    unfold H_total; ring
  rw [hM_eq]
  have huns := unsmooth_norm_le (k := k) (flat := flat) (b := b) (ξ := ξ) hX_pos hh_pos h4Δ
  dsimp only at huns
  change ‖(∑' n : ℕ, coeff flat b ξ n * ((iterCutoffR k X h n : ℝ) : ℂ)) -
      (∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff flat b ξ n)‖ ≤
    ‖(∑' n : ℕ, coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X + Δ) h n : ℝ) : ℂ)) -
      (∑' n : ℕ, coeff flat b (‖ξ‖ : ℂ) n * ((iterCutoffR k (X - Δ) h n : ℝ) : ℂ))‖ at huns
  rw [hAvg_eq, hDiff_eq] at huns
  set S_fin : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff flat b ξ n
  set Avg : ℂ := (1 / (2 * Real.pi)) • (∫ t : ℝ,
    zetaPow ξ (2 + (t : ℂ) * Complex.I) * H_total flat b ξ (2 + (t : ℂ) * Complex.I) *
      iterKernel k X h (2 + (t : ℂ) * Complex.I))
  set MainT : ℂ := (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * H_total flat b ξ 1 / Complex.Gamma ξ
  have htri : ‖S_fin - MainT‖ ≤ ‖Avg - S_fin‖ + ‖Avg - MainT‖ := by
    have h1 := norm_sub_le (Avg - MainT) (Avg - S_fin)
    rw [show (Avg - MainT) - (Avg - S_fin) = S_fin - MainT by ring] at h1
    linarith
  have hpow_add : (Real.log L) ^ K_H * (Real.log L) ^ M = (Real.log L) ^ (K_H + M) :=
    (Real.rpow_add (by linarith : 0 < Real.log L) K_H M).symm
  calc ‖S_fin - MainT‖ ≤ ‖Avg - S_fin‖ + ‖Avg - MainT‖ := htri
    _ ≤ C_sd * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M +
        C_sd * B_H * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ M := by
        exact add_le_add (huns.trans hDiff.2) hMain
    _ = (2 * C_sd * C_H) * X * Real.exp ((ξ.re - 2) * Real.log L) *
          ((Real.log L) ^ K_H * (Real.log L) ^ M) := by dsimp only [B_H]; ring
    _ = (2 * C_sd * C_H) * X * Real.exp ((ξ.re - 2) * Real.log L) * (Real.log L) ^ (K_H + M) := by
        rw [hpow_add]

end
end KcOmegaSD

open KcOmegaSD

theorem KcOmegaSD.kcOmegaSelbergDelange_thm : (by
  classical
  exact
    ∀ R : ℝ, 0 < R → ∃ K2 C : ℝ, 0 < K2 ∧ 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}
      let Rp : ℝ := (R + (pR:ℝ)) / 2
      let Rpf : ℝ := R + 1
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X^2 →
      let varpi : ℕ := if Even b then 0 else 1
      let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
      let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
      let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
      (∀ ξ : ℂ, ‖ξ‖ ≤ Rp → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
        let Phi : ℕ → ℂ := fun p => if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℂ)-1)*ξ/(((p:ℂ)-2)*((p:ℂ)-ξ)) else if p = 2 then (if Even b then 1 else 1/(2-ξ)) else 1
        let Gpart : ℕ → ℂ := fun y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Complex.exp (ξ * (Real.log (1 - 1/(p:ℝ)) : ℂ)) * Phi p
        let S : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), (rfun n : ℂ) * ξ^(ArithmeticFunction.cardFactors n)
        let M : ℂ := (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log X) : ℂ)) * ξ^varpi / Complex.Gamma ξ
        let E : ℝ := C * X * Real.exp ((ξ.re - 2) * Real.log (Real.log X)) * (Real.log (Real.log X))^K2
        ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => Gpart y) Filter.atTop (nhds G) ∧ ‖S - M * G‖ ≤ E) ∧
      (∀ ξ : ℂ, ‖ξ‖ ≤ Rpf →
        let Phib : ℕ → ℂ := fun p => if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℂ)-1)*ξ/(((p:ℂ)-2)*(p:ℂ)) else if p = 2 then (if Even b then 1 else 1/2) else 1
        let Gbpart : ℕ → ℂ := fun y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Complex.exp (ξ * (Real.log (1 - 1/(p:ℝ)) : ℂ)) * Phib p
        let Sb : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), (rfl n : ℂ) * ξ^(ArithmeticFunction.cardFactors n)
        let M : ℂ := (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log X) : ℂ)) * ξ^varpi / Complex.Gamma ξ
        let E : ℝ := C * X * Real.exp ((ξ.re - 2) * Real.log (Real.log X)) * (Real.log (Real.log X))^K2
        ∃ Gb : ℂ, Filter.Tendsto (fun y : ℕ => Gbpart y) Filter.atTop (nhds Gb) ∧ ‖Sb - M * Gb‖ ≤ E)) := by
  classical
  intro R hR
  let M_rad : ℝ := max 1 (max (rad R false) (rad R true))
  have hM_rad : 1 ≤ M_rad := le_max_left _ _
  have hrad_f : rad R false ≤ M_rad := (le_max_left _ _).trans (le_max_right _ _)
  have hrad_t : rad R true ≤ M_rad := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K_f, C_f, X0_f, hKf, hCf, hX0f4, hHf⟩ := H_total_bounds R hR false
  obtain ⟨K_t, C_t, X0_t, hKt, hCt, hX0t4, hHt⟩ := H_total_bounds R hR true
  obtain ⟨k, C_sd, X₁, hCsd, hX₁4, hcontour⟩ := selberg_delange_contour_package M_rad hM_rad
  let K2 : ℝ := max K_f K_t + M_rad
  let C : ℝ := 2 * C_sd * max C_f C_t
  let X0 : ℝ := max X₁ (max X0_f X0_t)
  have hK2_pos : 0 < K2 := by
    dsimp only [K2]; linarith [le_max_left K_f K_t]
  have hC_pos : 0 < C := by
    have hmaxC : 1 ≤ max C_f C_t := hCf.trans (le_max_left _ _)
    dsimp only [C]; positivity
  refine ⟨K2, C, hK2_pos, hC_pos, X0, ?_⟩
  intro X hX pR_s Rp_s Rpf_s b hb hbX varpi_s rho_s rfun_s rfl_s
  have hX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX0f : X0_f ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hX0t : X0_t ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX4 : Real.exp (Real.exp 4) ≤ X := hX₁4.trans hX₁
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX4
  have hL_ge : Real.exp 4 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX4; rwa [Real.log_exp] at this
  have hll_ge4 : 4 ≤ Real.log (Real.log X) := by
    have := Real.log_le_log (Real.exp_pos 4) hL_ge; rwa [Real.log_exp] at this
  constructor
  · intro ξ hξ hall Phi_s Gpart_s S_s M_s E_s
    have hξ' : ‖ξ‖ ≤ rad R false := hξ
    have hall' : allowed R false b := fun _ => hall
    obtain ⟨G, hG_lim, hG_bd⟩ := selberg_delange_branch (k := k) false hR hM_rad hrad_f
      hKf hCf hX0f4 hCsd hX0f hX₁ (hHf X hX0f) (fun σ₀ B_H => hcontour X σ₀ B_H hX₁)
      hb hbX hall' hξ'
    have hGp_eq : Gpart_s = KcOmegaSD.Gpart false b ξ := rfl
    have hS_eq : S_s = ∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff false b ξ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      dsimp only [coeff, rfun_s, rho_s, KcOmegaSD.rfun, KcOmegaSD.rho]
      simp [hn0]
    refine ⟨G, hGp_eq ▸ hG_lim, ?_⟩
    rw [hS_eq]
    refine hG_bd.trans ?_
    dsimp only [E_s]
    have hC_le : 2 * C_sd * C_f ≤ C := by
      dsimp only [C]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hpow_le : (Real.log (Real.log X)) ^ (K_f + M_rad) ≤ (Real.log (Real.log X)) ^ K2 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [K2]; linarith [le_max_left K_f K_t])
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hX_pos.le) (Real.exp_pos _).le)
      hpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
  · intro ξ hξ Phib_s Gbpart_s Sb_s M_s E_s
    have hξ' : ‖ξ‖ ≤ rad R true := hξ
    have hall' : allowed R true b := fun h => Bool.noConfusion h
    obtain ⟨Gb, hGb_lim, hGb_bd⟩ := selberg_delange_branch (k := k) true hR hM_rad hrad_t
      hKt hCt hX0t4 hCsd hX0t hX₁ (hHt X hX0t) (fun σ₀ B_H => hcontour X σ₀ B_H hX₁)
      hb hbX hall' hξ'
    have hGp_eq : Gbpart_s = KcOmegaSD.Gpart true b ξ := rfl
    have hSb_eq : Sb_s = ∑ n ∈ Finset.Icc 1 (Nat.floor X), coeff true b ξ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      dsimp only [coeff, rfl_s, rfun_s, rho_s, KcOmegaSD.rflat, KcOmegaSD.rfun, KcOmegaSD.rho]
      simp [hn0]
    refine ⟨Gb, hGp_eq ▸ hGb_lim, ?_⟩
    rw [hSb_eq]
    refine hGb_bd.trans ?_
    dsimp only [E_s]
    have hC_le : 2 * C_sd * C_t ≤ C := by
      dsimp only [C]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hpow_le : (Real.log (Real.log X)) ^ (K_t + M_rad) ≤ (Real.log (Real.log X)) ^ K2 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [K2]; linarith [le_max_right K_f K_t])
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hX_pos.le) (Real.exp_pos _).le)
      hpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)

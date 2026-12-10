import Mathlib

/-!
# Angular Schwartz window and Fourier-Mellin identity

Constructs, for every `J : ℕ` and `0 < δ ≤ 1/4`, an explicit smooth compactly
supported even real window `H : ℝ → ℝ` (with Schwartz lift `Hs : 𝓢(ℝ, ℂ)` and
inverse Fourier transform `g := 𝓕⁻ Hs : 𝓢(ℝ, ℂ)`) such that:
1. `tsupport H ⊆ (-1 - δ, -1 + δ) ∪ (1 - δ, 1 + δ)`.
2. `H v = 1` for all `v ∈ [1 - r₀, 1 + r₀]` (for an explicit `r₀ > 0`), so
   `H 1 = 1 ≠ 0` AND `H(1/u) = 1` identically on a neighborhood of `1`!
3. `∫_0^∞ v^(2j) H(v) dv = 0` for all `0 ≤ j ≤ J`, hence `iteratedDeriv m g 0 = 0`
   for all `m ≤ 2 * J + 1`, and `∫_0^∞ H = 0`, `∫_0^∞ g = 0`.
4. Fourier-Mellin identity `mellin Hs z = 2 * (2π)^(-z) * Γ(z) * cos(π z / 2) * mellin g (1 - z)`
   for `0 < Re z < 1`, plus rapid vertical decay of `mellin Hs` and `mellin g`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped FourierTransform SchwartzMap BigOperators

namespace GouQuadPrimes

lemma integral_Iic_zero_eq_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
  simpa using (integral_comp_neg_Ioi (0 : ℝ) f).symm

/-- Helper lemma (with abstract `H` to avoid `whnf` unfolding): if `H` is even, smooth,
compactly supported with vanishing even half-axis moments up to `2J`, and `g` is given by
the inverse Fourier integral of `H`, then `g` vanishes to order `J + 1` at `0`. -/
private lemma fourierInv_vanish_of_even_moments {J : ℕ}
    (H : ℝ → ℝ) (g : 𝓢(ℝ, ℂ))
    (hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H)
    (hH_compact : HasCompactSupport H)
    (hH_even : ∀ v, H (-v) = H v)
    (hH_moments : ∀ j : ℕ, j ≤ J → ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * j) * H v = 0)
    (hg_int_formula : ∀ u : ℝ, g u = ∫ v : ℝ, Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)) :
    (∀ m : ℕ, m ≤ J → iteratedDeriv m (fun x : ℝ => g x) 0 = 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖g u‖ ≤ C * |u| ^ (J + 1)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖deriv (fun x : ℝ => g x) u‖ ≤ C * |u| ^ J) := by
  have hg_iter : ∀ m : ℕ, ∀ u : ℝ,
      iteratedDeriv m (fun x : ℝ => g x) u =
        ∫ v : ℝ, ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m *
          Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ) := by
    intro m
    induction m with
    | zero => intro u; simp [hg_int_formula u]
    | succ k ih =>
      intro u
      rw [iteratedDeriv_succ]
      have hfn : iteratedDeriv k (fun x : ℝ => g x) =
          fun x => ∫ v : ℝ, ((2 * Real.pi * v : ℝ) : ℂ) ^ k * Complex.I ^ k *
            Complex.exp (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) * (H v : ℂ) := funext ih
      rw [hfn]
      let F : ℝ → ℝ → ℂ := fun x v => ((2 * Real.pi * v : ℝ) : ℂ) ^ k * Complex.I ^ k *
        Complex.exp (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) * (H v : ℂ)
      let F' : ℝ → ℝ → ℂ := fun x v => ((2 * Real.pi * v : ℝ) : ℂ) ^ (k + 1) * Complex.I ^ (k + 1) *
        Complex.exp (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) * (H v : ℂ)
      let bound : ℝ → ℝ := fun v => |2 * Real.pi * v| ^ (k + 1) * |H v|
      have hbound_int : Integrable bound := by
        have hcs : HasCompactSupport bound := hH_compact.norm.mul_left
        have hc1 : Continuous (fun v : ℝ => |2 * Real.pi * v| ^ (k + 1)) :=
          ((continuous_const.mul continuous_id).abs).pow (k + 1)
        exact (hc1.mul hH_smooth.continuous.abs).integrable_of_hasCompactSupport hcs
      have hF_cont : ∀ x : ℝ, Continuous (F x) := fun x => by
        have h1 : Continuous (fun v : ℝ => ((2 * Real.pi * v : ℝ) : ℂ) ^ k * Complex.I ^ k) :=
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow k).mul continuous_const
        have h2 : Continuous (fun v : ℝ => Complex.exp (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
        exact (h1.mul h2).mul (Complex.continuous_ofReal.comp hH_smooth.continuous)
      have hF'_cont : Continuous (F' u) := by
        have h1 : Continuous (fun v : ℝ => ((2 * Real.pi * v : ℝ) : ℂ) ^ (k + 1) * Complex.I ^ (k + 1)) :=
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow (k + 1)).mul continuous_const
        have h2 : Continuous (fun v : ℝ => Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
        exact (h1.mul h2).mul (Complex.continuous_ofReal.comp hH_smooth.continuous)
      have hF_int : Integrable (F u) :=
        (hF_cont u).integrable_of_hasCompactSupport ((hH_compact.comp_left Complex.ofReal_zero).mul_left)
      have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) volume := fun x =>
        (hF_cont x).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' u) volume := hF'_cont.aestronglyMeasurable
      have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (Metric.ball_mem_nhds u zero_lt_one)
        (Filter.Eventually.of_forall hF_meas)
        hF_int hF'_meas
        (Filter.Eventually.of_forall fun v x _ => by
          dsimp only [F', bound]
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          have hre : (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I).re = 0 := by simp
          rw [hre, Real.exp_zero, mul_one])
        hbound_int
        (Filter.Eventually.of_forall fun v x _ => by
          dsimp only [F, F']
          have hlin : HasDerivAt (fun y : ℝ => ((2 * Real.pi * v * y : ℝ) : ℂ) * Complex.I)
              (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) x := by
            have hmul := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((2 * Real.pi * v : ℝ) : ℂ)).mul_const Complex.I
            convert hmul using 1
            · ext y; simp only [Complex.ofRealCLM_apply]; push_cast; ring
            · simp
          have hexp := ((hlin.cexp.const_mul (((2 * Real.pi * v : ℝ) : ℂ) ^ k * Complex.I ^ k)).mul_const (H v : ℂ))
          convert hexp using 1
          rw [pow_succ, pow_succ]; ring)).2
      exact hderiv.deriv
  have hg_vanish : ∀ m : ℕ, m ≤ J → iteratedDeriv m (fun x : ℝ => g x) 0 = 0 := by
    intro m hm
    rw [hg_iter m 0]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have hint_m : Integrable (fun v : ℝ => ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ)) := by
      have hcs : HasCompactSupport (fun v : ℝ => ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ)) :=
        (hH_compact.comp_left Complex.ofReal_zero).mul_left
      have hc1 : Continuous (fun v : ℝ => ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m) :=
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow m).mul continuous_const
      exact (hc1.mul (Complex.continuous_ofReal.comp hH_smooth.continuous)).integrable_of_hasCompactSupport hcs
    have hsplit : ∫ v : ℝ, ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ) =
        (∫ v in Set.Ioi (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ)) +
        (∫ v in Set.Iic (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ)) := by
      have := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_m
      simpa [Set.compl_Ioi] using this.symm
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm2 : m = 2 * r := by omega
      have hrJ : r ≤ J := by omega
      have hpos_zero : ∫ v in Set.Ioi (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ) = 0 := by
        have hfac : ∀ v : ℝ, ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ) =
            ((2 * Real.pi : ℂ) ^ m * Complex.I ^ m) * Complex.ofRealCLM (v ^ (2 * r) * H v) := by
          intro v; simp only [Complex.ofRealCLM_apply]; rw [hm2]; push_cast; ring
        simp_rw [hfac, integral_const_mul]
        have hint_r : IntegrableOn (fun v : ℝ => v ^ (2 * r) * H v) (Set.Ioi 0) volume :=
          (((continuous_pow _).mul hH_smooth.continuous).integrable_of_hasCompactSupport
            hH_compact.mul_left).integrableOn
        rw [Complex.ofRealCLM.integral_comp_comm hint_r, Complex.ofRealCLM_apply, hH_moments r hrJ]
        simp
      have hneg_eq : ∫ v in Set.Iic (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ) =
          ∫ v in Set.Ioi (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ) := by
        rw [integral_Iic_zero_eq_Ioi_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        rw [hH_even v, hm2, mul_neg, Complex.ofReal_neg, pow_mul, neg_sq, ← pow_mul]
      rw [hsplit, hneg_eq, hpos_zero, add_zero]
    · have hneg_eq : ∫ v in Set.Iic (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ) =
          -(∫ v in Set.Ioi (0 : ℝ), ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m * (H v : ℂ)) := by
        rw [integral_Iic_zero_eq_Ioi_neg, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        rw [hH_even v, mul_neg, Complex.ofReal_neg, hr, pow_succ, pow_mul, neg_sq, ← pow_mul]
        ring
      rw [hsplit, hneg_eq, add_neg_cancel]
  have hderiv_unif : ∀ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, ‖iteratedDeriv m (fun x : ℝ => g x) u‖ ≤ B := by
    intro m
    let bound : ℝ → ℝ := fun v => |2 * Real.pi * v| ^ m * |H v|
    have hbound_int : Integrable bound :=
      ((((continuous_const.mul continuous_id).abs).pow m).mul hH_smooth.continuous.abs).integrable_of_hasCompactSupport
        hH_compact.norm.mul_left
    refine ⟨(∫ v : ℝ, bound v) + 1, by
      have : 0 ≤ ∫ v : ℝ, bound v := integral_nonneg fun v => by dsimp [bound]; positivity
      linarith, fun u => ?_⟩
    rw [hg_iter m u]
    calc
      ‖∫ v : ℝ, ((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m *
          Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)‖
        ≤ ∫ v : ℝ, ‖((2 * Real.pi * v : ℝ) : ℂ) ^ m * Complex.I ^ m *
            Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, bound v := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp [bound]
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          have hre : (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I).re = 0 := by simp
          rw [hre, Real.exp_zero, mul_one]
      _ ≤ (∫ v : ℝ, bound v) + 1 := by linarith
  have hiter_bound : ∀ (n : ℕ) (f : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ m < n, iteratedDeriv m f 0 = 0) →
      (∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, ‖iteratedDeriv n f u‖ ≤ B) →
      ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖f u‖ ≤ C * |u| ^ n := by
    intro n
    induction n with
    | zero =>
      intro f _ _ ⟨B, hB, hbd⟩
      exact ⟨B, hB, fun u => by simpa using hbd u⟩
    | succ k ih =>
      intro f hf hvan hbd
      have hih := ih (deriv f) (ContDiff.deriv' (by simpa using hf))
        (fun m hm => by rw [← iteratedDeriv_succ']; exact hvan (m + 1) (by omega))
        (by
          obtain ⟨B, hB, hBbd⟩ := hbd
          exact ⟨B, hB, fun u => by rw [← iteratedDeriv_succ']; exact hBbd u⟩)
      obtain ⟨C, hC, hCbd⟩ := hih
      refine ⟨C, hC, fun u => ?_⟩
      have hf0 : f 0 = 0 := by simpa using hvan 0 (Nat.zero_lt_succ k)
      have hmvt : ‖f u - f 0‖ ≤ (C * |u| ^ k) * ‖u - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.uIcc 0 u)
          (fun x _ => (hf.differentiable (by simp)).differentiableAt)
          (fun x hx => ?_) (convex_uIcc 0 u) Set.left_mem_uIcc Set.right_mem_uIcc
        have hx_le : |x| ≤ |u| := by
          rcases le_total 0 u with hu | hu
          · rw [Set.uIcc_of_le hu] at hx
            rw [abs_of_nonneg hx.1, abs_of_nonneg hu]; exact hx.2
          · rw [Set.uIcc_of_ge hu] at hx
            rw [abs_of_nonpos hx.2, abs_of_nonpos hu]; linarith [hx.1]
        calc
          ‖deriv f x‖ ≤ C * |x| ^ k := hCbd x
          _ ≤ C * |u| ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le k) hC.le
      rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      rw [pow_succ]; linarith
  exact ⟨hg_vanish,
    hiter_bound (J + 1) (fun x => g x) (g.smooth ⊤)
      (fun m hm => hg_vanish m (by omega)) (hderiv_unif (J + 1)),
    hiter_bound J (deriv (fun x => g x)) (ContDiff.deriv' (by simpa using g.smooth ⊤))
      (fun m hm => by rw [← iteratedDeriv_succ']; exact hg_vanish (m + 1) (by omega))
      (by
        obtain ⟨B, hB, hBbd⟩ := hderiv_unif (J + 1)
        exact ⟨B, hB, fun u => by rw [← iteratedDeriv_succ']; exact hBbd u⟩)⟩

/-- Generalized Vandermonde invertibility: if `J + 1` continuous nonnegative bump
functions have pairwise disjoint open intervals of positivity in `(0, ∞)` and vanish
outside them, their `(J + 1) × (J + 1)` even-moment matrix is invertible. -/
lemma moment_matrix_invertible {J : ℕ}
    {φ : Fin (J + 1) → ℝ → ℝ}
    {a b : Fin (J + 1) → ℝ}
    (hab : ∀ m, 0 < a m ∧ a m < b m)
    (hdisj : ∀ m₁ m₂ : Fin (J + 1), m₁ < m₂ → b m₁ ≤ a m₂)
    (hcont : ∀ m, Continuous (φ m))
    (hsupp : ∀ m x, x ∉ Set.Ioo (a m) (b m) → φ m x = 0)
    (hpos : ∀ m x, x ∈ Set.Ioo (a m) (b m) → 0 < φ m x) :
    IsUnit (Matrix.of (fun (j m : Fin (J + 1)) => ∫ x : ℝ, x ^ (2 * (j : ℕ)) * φ m x)).det := by
  let M : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
    Matrix.of (fun j m => ∫ x : ℝ, x ^ (2 * (j : ℕ)) * φ m x)
  change IsUnit M.det
  -- Show `Mᵀ` has trivial kernel, hence `det M = det Mᵀ ≠ 0`.
  have hker : ∀ v : Fin (J + 1) → ℝ, M.transpose.mulVec v = 0 → v = 0 := by
    intro v hv
    let P : Polynomial ℝ := ∑ j : Fin (J + 1), Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
    have hP_eval : ∀ x : ℝ, P.eval (x ^ 2) = ∑ j : Fin (J + 1), v j * x ^ (2 * (j : ℕ)) := by
      intro x
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_mul]
    have hroot_each : ∀ m : Fin (J + 1), ∃ x ∈ Set.Ioo (a m) (b m), P.eval (x ^ 2) = 0 := by
      intro m
      have hm_eq : ∑ j : Fin (J + 1), v j * (∫ x : ℝ, x ^ (2 * (j : ℕ)) * φ m x) = 0 := by
        have := congrFun hv m
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, mul_comm] using this
      have hint_j : ∀ j : Fin (J + 1), Integrable (fun x : ℝ => x ^ (2 * (j : ℕ)) * φ m x) := by
        intro j
        have hcs : HasCompactSupport (fun x : ℝ => x ^ (2 * (j : ℕ)) * φ m x) := by
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a m) (b := b m)) ?_
          intro x hx
          by_contra hnot
          have hnot_oo : x ∉ Set.Ioo (a m) (b m) := fun h => hnot ⟨h.1.le, h.2.le⟩
          exact hx (by simp [hsupp m x hnot_oo])
        exact ((continuous_pow _).mul (hcont m)).integrable_of_hasCompactSupport hcs
      have hint_sum : ∫ x : ℝ, P.eval (x ^ 2) * φ m x = 0 := by
        have heq : (fun x : ℝ => P.eval (x ^ 2) * φ m x) =
            fun x => ∑ j : Fin (J + 1), v j * (x ^ (2 * (j : ℕ)) * φ m x) := by
          ext x; rw [hP_eval x, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq, integral_finsetSum _ (fun j _ => (hint_j j).const_mul (v j))]
        simp_rw [integral_const_mul]
        exact hm_eq
      by_contra hno
      push Not at hno
      have hconn : IsPreconnected (Set.Ioo (a m) (b m)) := (convex_Ioo (a m) (b m)).isPreconnected
      have hmid : (a m + b m) / 2 ∈ Set.Ioo (a m) (b m) :=
        ⟨by linarith [(hab m).2], by linarith [(hab m).2]⟩
      have hcont_P : Continuous (fun x : ℝ => P.eval (x ^ 2)) :=
        P.continuous.comp (continuous_pow 2)
      rcases lt_or_gt_of_ne (hno _ hmid) with hlt | hgt
      · have hall_neg : ∀ x ∈ Set.Ioo (a m) (b m), P.eval (x ^ 2) < 0 := by
          intro x hx
          by_contra hge; push Not at hge
          have hpos_x : 0 < P.eval (x ^ 2) := lt_of_le_of_ne hge (Ne.symm (hno x hx))
          have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval (((a m + b m) / 2) ^ 2)) (P.eval (x ^ 2)) :=
            ⟨hlt.le, hpos_x.le⟩
          have hreach := hconn.intermediate_value hmid hx hcont_P.continuousOn h0_mem
          obtain ⟨c, hc, hc0⟩ := hreach
          exact hno c hc hc0
        have hint_neg : ∫ x : ℝ, P.eval (x ^ 2) * φ m x < 0 := by
          have hint_all : Integrable (fun x : ℝ => P.eval (x ^ 2) * φ m x) := by
            have heq : (fun x : ℝ => P.eval (x ^ 2) * φ m x) =
                fun x => ∑ j : Fin (J + 1), v j * (x ^ (2 * (j : ℕ)) * φ m x) := by
              ext x; rw [hP_eval x, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [heq]; exact integrable_finsetSum _ (fun j _ => (hint_j j).const_mul _)
          have hneg_ae : ∀ x : ℝ, 0 ≤ -(P.eval (x ^ 2) * φ m x) := by
            intro x
            by_cases hx : x ∈ Set.Ioo (a m) (b m)
            · have := mul_neg_of_neg_of_pos (hall_neg x hx) (hpos m x hx); linarith
            · simp [hsupp m x hx]
          have hpos_int : 0 < ∫ x : ℝ, -(P.eval (x ^ 2) * φ m x) := by
            have hcont_neg : Continuous (fun x : ℝ => -(P.eval (x ^ 2) * φ m x)) :=
              (hcont_P.mul (hcont m)).neg
            exact integral_pos_of_integrable_nonneg_ne_zero hcont_neg hint_all.neg hneg_ae
              (x := (a m + b m) / 2)
              (by
                have hval : -(P.eval (((a m + b m) / 2) ^ 2) * φ m ((a m + b m) / 2)) > 0 := by
                  have := mul_neg_of_neg_of_pos hlt (hpos m _ hmid); linarith
                linarith)
          rw [integral_neg] at hpos_int; linarith
        linarith
      · have hall_pos : ∀ x ∈ Set.Ioo (a m) (b m), 0 < P.eval (x ^ 2) := by
          intro x hx
          by_contra hle; push Not at hle
          have hneg_x : P.eval (x ^ 2) < 0 := lt_of_le_of_ne hle (hno x hx)
          have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval (x ^ 2)) (P.eval (((a m + b m) / 2) ^ 2)) :=
            ⟨hneg_x.le, hgt.le⟩
          have hreach := hconn.intermediate_value hx hmid hcont_P.continuousOn h0_mem
          obtain ⟨c, hc, hc0⟩ := hreach
          exact hno c hc hc0
        have hint_all : Integrable (fun x : ℝ => P.eval (x ^ 2) * φ m x) := by
          have heq : (fun x : ℝ => P.eval (x ^ 2) * φ m x) =
              fun x => ∑ j : Fin (J + 1), v j * (x ^ (2 * (j : ℕ)) * φ m x) := by
            ext x; rw [hP_eval x, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [heq]; exact integrable_finsetSum _ (fun j _ => (hint_j j).const_mul _)
        have hnn : ∀ x : ℝ, 0 ≤ P.eval (x ^ 2) * φ m x := by
          intro x
          by_cases hx : x ∈ Set.Ioo (a m) (b m)
          · exact mul_nonneg (hall_pos x hx).le (hpos m x hx).le
          · simp [hsupp m x hx]
        have hpos_int : 0 < ∫ x : ℝ, P.eval (x ^ 2) * φ m x :=
          integral_pos_of_integrable_nonneg_ne_zero (hcont_P.mul (hcont m)) hint_all hnn
            (x := (a m + b m) / 2)
            (by
              have hval : 0 < P.eval (((a m + b m) / 2) ^ 2) * φ m ((a m + b m) / 2) :=
                mul_pos hgt (hpos m _ hmid)
              linarith)
        linarith
    choose x hx_mem hx_root using hroot_each
    have hP_zero : P = 0 := by
      by_contra hPne
      have hdeg : P.natDegree ≤ J := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le J, fun j _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le (v j) (j : ℕ)).trans (by omega)
      have hinj : Function.Injective (fun m : Fin (J + 1) => (x m) ^ 2) := by
        intro m₁ m₂ heq
        by_contra hne
        have hlt_or : m₁ < m₂ ∨ m₂ < m₁ := lt_or_gt_of_ne hne
        rcases hlt_or with h | h
        · have hx1_pos : 0 < x m₁ := lt_trans (hab m₁).1 (hx_mem m₁).1
          have hx1_lt : x m₁ < x m₂ := lt_of_lt_of_le (hx_mem m₁).2 ((hdisj m₁ m₂ h).trans (hx_mem m₂).1.le)
          nlinarith
        · have hx2_pos : 0 < x m₂ := lt_trans (hab m₂).1 (hx_mem m₂).1
          have hx2_lt : x m₂ < x m₁ := lt_of_lt_of_le (hx_mem m₂).2 ((hdisj m₂ m₁ h).trans (hx_mem m₁).1.le)
          nlinarith
      let R : Finset ℝ := Finset.univ.image (fun m : Fin (J + 1) => (x m) ^ 2)
      have hR_card : R.card = J + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hR_sub : R ⊆ P.roots.toFinset := by
        intro y hy
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hx_root m))
      have hcard_le : R.card ≤ P.roots.card :=
        (Finset.card_le_card hR_sub).trans (Multiset.toFinset_card_le P.roots)
      have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      omega
    ext j
    have hcoeff : P.coeff (j : ℕ) = 0 := by rw [hP_zero]; simp
    have hcalc : P.coeff (j : ℕ) = v j := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hcalc, hcoeff]; rfl
  have hdet_ne : M.transpose.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hker v hv_eq)
  rw [Matrix.det_transpose] at hdet_ne
  exact isUnit_iff_ne_zero.mpr hdet_ne

/-- Bundled angular Schwartz window data for a given vanishing order `J` and width `δ`. -/
structure AngularWindowData (J : ℕ) (δ : ℝ) where
  H : ℝ → ℝ
  Hs : 𝓢(ℝ, ℂ)
  g : 𝓢(ℝ, ℂ)
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ δ / 4
  H_smooth : ContDiff ℝ (⊤ : ℕ∞) H
  H_compact : HasCompactSupport H
  H_even : ∀ v, H (-v) = H v
  H_supp : ∀ v, H v ≠ 0 → |v| ∈ Set.Ioo (1 - δ) (1 + δ)
  H_one_near_one : ∀ v, |v - 1| ≤ r₀ → H v = 1
  Hs_eq : ∀ v, Hs v = (H v : ℂ)
  g_def : g = 𝓕⁻ Hs
  fourier_g : 𝓕 g = Hs
  g_even : ∀ u, g (-u) = g u
  g_real : ∀ u, (g u).im = 0
  H_moments : ∀ j : ℕ, j ≤ J → ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * j) * H v = 0
  H_int_pos : ∫ v in Set.Ioi (0 : ℝ), H v = 0
  g_int_pos : ∫ u in Set.Ioi (0 : ℝ), g u = 0
  g_zero : g 0 = 0
  g_deriv_vanish : ∀ m : ℕ, m ≤ J → iteratedDeriv m (fun u : ℝ => g u) 0 = 0
  g_bound_near_zero : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖g u‖ ≤ C * |u| ^ (J + 1)
  g'_bound_near_zero : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, ‖deriv (fun x : ℝ => g x) u‖ ≤ C * |u| ^ J

/-- Existence of an angular Schwartz window with `H = 1` near `1` and `J`-fold vanishing of `g` at `0`. -/
theorem exists_angular_window (J : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    Nonempty (AngularWindowData J δ) := by
  let h : ℝ := δ / (4 * ((J + 4 : ℕ) : ℝ))
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ δ / 16 := by
    dsimp [h]
    have h1 : (16 : ℝ) ≤ 4 * ((J + 4 : ℕ) : ℝ) := by
      have : (4 : ℝ) ≤ ((J + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ J + 4 by omega)
      linarith
    exact div_le_div_of_nonneg_left hδ.le (by norm_num) h1
  let φ₀ : ContDiffBump (1 : ℝ) := ⟨h, 2 * h, hh_pos, by linarith⟩
  let c : Fin (J + 1) → ℝ := fun m => 1 + 4 * (((m : ℕ) + 1 : ℕ) : ℝ) * h
  let φ : Fin (J + 1) → ContDiffBump (0 : ℝ) := fun _ => ⟨h / 2, h, half_pos hh_pos, by linarith⟩
  let bfun : Fin (J + 1) → ℝ → ℝ := fun m x => φ m (x - c m)
  let aL : Fin (J + 1) → ℝ := fun m => c m - h
  let bR : Fin (J + 1) → ℝ := fun m => c m + h
  have hab : ∀ m : Fin (J + 1), 0 < aL m ∧ aL m < bR m := by
    intro m; dsimp [aL, bR, c]
    have hm : (1 : ℝ) ≤ (((m : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (m : ℕ) + 1 by omega)
    constructor <;> nlinarith
  have hdisj : ∀ m₁ m₂ : Fin (J + 1), m₁ < m₂ → bR m₁ ≤ aL m₂ := by
    intro m₁ m₂ hlt
    dsimp [aL, bR, c]
    have hstep : (((m₁ : ℕ) + 1 : ℕ) : ℝ) + 1 ≤ (((m₂ : ℕ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (m₁ : ℕ) + 1 + 1 ≤ (m₂ : ℕ) + 1 by omega)
    nlinarith
  have hb_cont : ∀ m, Continuous (bfun m) := fun m =>
    (φ m).continuous.comp (continuous_id.sub continuous_const)
  have hb_supp : ∀ m x, x ∉ Set.Ioo (aL m) (bR m) → bfun m x = 0 := by
    intro m x hx
    dsimp [bfun]
    refine (φ m).zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    dsimp [φ, aL, bR] at hx ⊢
    by_contra hlt; push Not at hlt
    exact hx ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hb_pos : ∀ m x, x ∈ Set.Ioo (aL m) (bR m) → 0 < bfun m x := by
    intro m x hx
    dsimp [bfun]
    refine (φ m).pos_of_mem_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp [φ, aL, bR] at hx ⊢
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hM_unit := moment_matrix_invertible hab hdisj hb_cont hb_supp hb_pos
  let M : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
    Matrix.of (fun j m => ∫ x : ℝ, x ^ (2 * (j : ℕ)) * bfun m x)
  let rhs : Fin (J + 1) → ℝ := fun j => -(∫ x : ℝ, x ^ (2 * (j : ℕ)) * φ₀ x)
  let coeff : Fin (J + 1) → ℝ := M⁻¹.mulVec rhs
  have hMc : M.mulVec coeff = rhs := by
    dsimp only [coeff]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  let Hplus : ℝ → ℝ := fun x => φ₀ x + ∑ m : Fin (J + 1), coeff m * bfun m x
  let H : ℝ → ℝ := fun x => Hplus x + Hplus (-x)
  have hHplus_supp : ∀ x, Hplus x ≠ 0 → x ∈ Set.Ioo (1 - δ) (1 + δ) := by
    intro x hx
    by_contra hnot
    apply hx
    have h0 : φ₀ x = 0 := by
      refine φ₀.zero_of_le_dist ?_
      rw [Real.dist_eq]; dsimp [φ₀]
      by_contra hlt; push Not at hlt
      have h1 := (abs_lt.mp hlt).1; have h2 := (abs_lt.mp hlt).2
      exact hnot ⟨by linarith, by linarith⟩
    have hm : ∀ m : Fin (J + 1), bfun m x = 0 := by
      intro m; refine hb_supp m x ?_
      intro hmem
      have h1 : 1 - δ < aL m := by
        dsimp [aL, c]
        have : (1 : ℝ) ≤ (((m : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (m : ℕ) + 1 by omega)
        nlinarith
      have h2 : bR m < 1 + δ := by
        dsimp [bR, c, h]
        have hm_le : (((m : ℕ) + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast (show (m : ℕ) + 1 ≤ J + 1 by omega)
        have hden : 0 < 4 * ((J + 4 : ℕ) : ℝ) := by positivity
        have hnum : (4 * (((m : ℕ) + 1 : ℕ) : ℝ) + 1) < 4 * ((J + 4 : ℕ) : ℝ) := by
          have : ((J + 1 : ℕ) : ℝ) + 3 = ((J + 4 : ℕ) : ℝ) := by push_cast; ring
          linarith
        have hmul : (4 * (((m : ℕ) + 1 : ℕ) : ℝ) + 1) * (δ / (4 * ((J + 4 : ℕ) : ℝ))) < δ := by
          rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
        linarith
      exact hnot ⟨lt_trans h1 hmem.1, lt_trans hmem.2 h2⟩
    simp [Hplus, h0, hm]
  have hHplus_pos_only : ∀ x, x ≤ 0 → Hplus x = 0 := by
    intro x hx
    by_contra hne
    have hmem := hHplus_supp x hne
    linarith [hmem.1]
  have hH_eq_Hplus : ∀ x, 0 ≤ x → H x = Hplus x := by
    intro x hx
    dsimp only [H]
    rw [hHplus_pos_only (-x) (by linarith), add_zero]
  have hHplus_smooth : ContDiff ℝ (⊤ : ℕ∞) Hplus := by
    refine φ₀.contDiff.add ?_
    refine ContDiff.sum fun m _ => contDiff_const.mul ?_
    exact (φ m).contDiff.comp (contDiff_id.sub contDiff_const)
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H :=
    hHplus_smooth.add (hHplus_smooth.comp contDiff_neg)
  have hH_supp : ∀ v, H v ≠ 0 → |v| ∈ Set.Ioo (1 - δ) (1 + δ) := by
    intro v hv
    by_cases h0 : 0 ≤ v
    · rw [abs_of_nonneg h0]; rw [hH_eq_Hplus v h0] at hv; exact hHplus_supp v hv
    · have hneg : 0 ≤ -v := by linarith
      rw [abs_of_neg (lt_of_not_ge h0)]
      have hev : H v = Hplus (-v) := by
        dsimp only [H]; rw [hHplus_pos_only v (by linarith), zero_add]
      rw [hev] at hv
      exact hHplus_supp (-v) hv
  have hH_compact : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 + δ)) (b := 1 + δ)) ?_
    intro v hv
    have hm := hH_supp v hv
    exact ⟨by linarith [(abs_lt.mp hm.2).1], by linarith [(abs_lt.mp hm.2).2]⟩
  have hH_even : ∀ v, H (-v) = H v := fun v => by dsimp only [H]; rw [neg_neg, add_comm]
  have hH_one_near : ∀ v, |v - 1| ≤ h → H v = 1 := by
    intro v hv
    have hv_pos : 0 ≤ v := by linarith [(abs_le.mp hv).1]
    rw [hH_eq_Hplus v hv_pos]
    dsimp only [Hplus]
    have h0 : φ₀ v = 1 := φ₀.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hv)
    have hm : ∀ m : Fin (J + 1), bfun m v = 0 := by
      intro m; refine hb_supp m v ?_
      intro hmem
      have ha_gt : 1 + h < aL m := by
        dsimp [aL, c]
        have : (1 : ℝ) ≤ (((m : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (m : ℕ) + 1 by omega)
        nlinarith
      linarith [(abs_le.mp hv).2, hmem.1]
    simp [h0, hm]
  have hH_moments : ∀ j : ℕ, j ≤ J → ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * j) * H v = 0 := by
    intro j hj
    let jf : Fin (J + 1) := ⟨j, by omega⟩
    have hrew : ∫ v in Set.Ioi (0 : ℝ), v ^ (2 * j) * H v =
        ∫ v : ℝ, v ^ (2 * (jf : ℕ)) * Hplus v := by
      have heq_ioi : Set.EqOn (fun v : ℝ => v ^ (2 * j) * H v)
          (fun v : ℝ => v ^ (2 * (jf : ℕ)) * Hplus v) (Set.Ioi 0) :=
        fun v hv => by simp [jf, hH_eq_Hplus v hv.le]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_ioi]
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hv : 0 < v
      · simp [hv]
      · simp [hv, hHplus_pos_only v (le_of_not_gt hv)]
    rw [hrew]
    have hint0 : Integrable (fun v : ℝ => v ^ (2 * (jf : ℕ)) * φ₀ v) := by
      refine ((continuous_pow _).mul φ₀.continuous).integrable_of_hasCompactSupport ?_
      exact φ₀.hasCompactSupport.mul_left
    have hintm : ∀ m : Fin (J + 1), Integrable (fun v : ℝ => v ^ (2 * (jf : ℕ)) * bfun m v) := by
      intro m
      refine ((continuous_pow _).mul (hb_cont m)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := aL m) (b := bR m)) ?_
      intro x hx
      by_contra hnot
      exact hx (by simp [hb_supp m x (fun h => hnot ⟨h.1.le, h.2.le⟩)])
    have hsplit : (fun v : ℝ => v ^ (2 * (jf : ℕ)) * Hplus v) =
        fun v => v ^ (2 * (jf : ℕ)) * φ₀ v + ∑ m : Fin (J + 1), coeff m * (v ^ (2 * (jf : ℕ)) * bfun m v) := by
      ext v; dsimp [Hplus]; rw [mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit, integral_add hint0 (integrable_finsetSum _ (fun m _ => (hintm m).const_mul _)),
      integral_finsetSum _ (fun m _ => (hintm m).const_mul _)]
    simp_rw [integral_const_mul]
    have hrow := congrFun hMc jf
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, rhs] at hrow
    have hcomm : ∑ m : Fin (J + 1), coeff m * ∫ v : ℝ, v ^ (2 * (jf : ℕ)) * bfun m v =
        -(∫ v : ℝ, v ^ (2 * (jf : ℕ)) * φ₀ v) := by
      simpa [mul_comm] using hrow
    linarith
  let Hs : 𝓢(ℝ, ℂ) :=
    (hH_compact.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hH_smooth)
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ Hs
  have hHs_eq : ∀ v : ℝ, Hs v = (H v : ℂ) := fun _ => rfl
  have hfg : 𝓕 g = Hs := by
    dsimp [g]; exact FourierTransform.fourier_fourierInv_eq Hs
  have hg_int_formula : ∀ u : ℝ, g u = ∫ v : ℝ, Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ) := by
    intro u
    have hcoe : g u = (𝓕⁻ (Hs : ℝ → ℂ)) u := congrFun (SchwartzMap.fourierInv_coe Hs) u
    rw [hcoe, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have harg : -2 * Real.pi * v * -u = 2 * Real.pi * v * u := by ring
    simp [hHs_eq, smul_eq_mul, harg]
  have hg_cos : ∀ u : ℝ, g u = ((2 * ∫ v in Set.Ioi (0 : ℝ), Real.cos (2 * Real.pi * v * u) * H v : ℝ) : ℂ) := by
    intro u
    rw [hg_int_formula u]
    have hint_all : Integrable (fun v : ℝ => Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)) := by
      have hcs : HasCompactSupport (fun v : ℝ => Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)) :=
        (hH_compact.comp_left Complex.ofReal_zero).mul_left
      exact ((by fun_prop : Continuous _).mul (Complex.continuous_ofReal.comp hH_smooth.continuous)).integrable_of_hasCompactSupport hcs
    have hsplit : ∫ v : ℝ, Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ) =
        (∫ v in Set.Ioi (0 : ℝ), Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)) +
        (∫ v in Set.Iic (0 : ℝ), Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ)) := by
      have := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_all
      simpa [Set.compl_Ioi] using this.symm
    have hneg_side : ∫ v in Set.Iic (0 : ℝ), Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ) =
        ∫ v in Set.Ioi (0 : ℝ), Complex.exp (((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I) * (H v : ℂ) := by
      rw [integral_Iic_zero_eq_Ioi_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [hH_even v]; congr 2; push_cast; ring
    rw [hsplit, hneg_side, ← integral_add hint_all.integrableOn (by
      have := (hint_all.comp_neg).integrableOn (s := Set.Ioi (0 : ℝ))
      refine this.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [hH_even v]; congr 2; push_cast; ring)]
    have hcomb : ∀ v : ℝ,
        Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ) +
        Complex.exp (((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I) * (H v : ℂ) =
        Complex.ofRealCLM (2 * (Real.cos (2 * Real.pi * v * u) * H v)) := by
      intro v
      have hcos : ((Real.cos (2 * Real.pi * v * u) : ℝ) : ℂ) =
          (Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) +
           Complex.exp (((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I)) / 2 := by
        have hneg : (((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I) =
            -(((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) := by simp
        rw [hneg, Complex.ofReal_cos, Complex.cos, neg_mul]
      have hlhs : Complex.exp (((2 * Real.pi * v * u : ℝ) : ℂ) * Complex.I) * (H v : ℂ) +
          Complex.exp (((-(2 * Real.pi * v * u) : ℝ) : ℂ) * Complex.I) * (H v : ℂ) =
          (2 : ℂ) * (((Real.cos (2 * Real.pi * v * u) : ℝ) : ℂ) * (H v : ℂ)) := by
        rw [hcos]; ring
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat] using hlhs
    simp_rw [hcomb]
    have hint_real : IntegrableOn (fun v : ℝ => 2 * (Real.cos (2 * Real.pi * v * u) * H v)) (Set.Ioi 0) volume := by
      have hcs : HasCompactSupport (fun v : ℝ => 2 * (Real.cos (2 * Real.pi * v * u) * H v)) :=
        (hH_compact.mul_left).mul_left
      exact (((by fun_prop : Continuous _).mul hH_smooth.continuous).const_mul 2).integrable_of_hasCompactSupport hcs |>.integrableOn
    rw [Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply, integral_const_mul]
  have hg_even : ∀ u : ℝ, g (-u) = g u := by
    intro u; rw [hg_cos (-u), hg_cos u]
    refine congrArg (fun r : ℝ => ((2 * r : ℝ) : ℂ)) (setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_)
    rw [show 2 * Real.pi * v * -u = -(2 * Real.pi * v * u) by ring, Real.cos_neg]
  have hg_real : ∀ u : ℝ, (g u).im = 0 := fun u => by rw [hg_cos u, Complex.ofReal_im]
  have hH_int_pos : ∫ v in Set.Ioi (0 : ℝ), H v = 0 := by
    simpa using hH_moments 0 (Nat.zero_le J)
  have hg_zero : g 0 = 0 := by
    rw [hg_cos 0]; simp [hH_int_pos]
  have hg_int_pos : ∫ u in Set.Ioi (0 : ℝ), g u = 0 := by
    have htot : ∫ u : ℝ, g u = 0 := by
      have h0 : (𝓕 (g : ℝ → ℂ)) 0 = Hs 0 := by
        have := congrFun (SchwartzMap.fourier_coe g) 0
        rw [← this, hfg]
      rw [Real.fourier_real_eq_integral_exp_smul, hHs_eq] at h0
      have hH0 : H 0 = 0 := by
        by_contra hne; have := hH_supp 0 hne; simp at this; linarith
      simpa [hH0] using h0
    have hint : Integrable (fun u : ℝ => g u) := g.integrable
    have hsplit : ∫ u : ℝ, g u = (∫ u in Set.Ioi (0 : ℝ), g u) + (∫ u in Set.Iic (0 : ℝ), g u) := by
      have := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
      simpa [Set.compl_Ioi] using this.symm
    have hsym : ∫ u in Set.Iic (0 : ℝ), g u = ∫ u in Set.Ioi (0 : ℝ), g u := by
      rw [integral_Iic_zero_eq_Ioi_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => hg_even u
    rw [hsplit, hsym] at htot
    linear_combination htot / 2
  obtain ⟨hg_vanish, hg_bound, hg'_bound⟩ :=
    fourierInv_vanish_of_even_moments H g hH_smooth hH_compact hH_even hH_moments hg_int_formula
  exact ⟨⟨H, Hs, g, h, hh_pos, by linarith, hH_smooth, hH_compact, hH_even, hH_supp,
    hH_one_near, hHs_eq, rfl, hfg, hg_even, hg_real, hH_moments, hH_int_pos, hg_int_pos,
    hg_zero, hg_vanish, hg_bound, hg'_bound⟩⟩

end GouQuadPrimes

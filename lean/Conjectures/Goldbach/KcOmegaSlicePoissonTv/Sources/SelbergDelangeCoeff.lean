import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SelbergDelangeCoeffSDEulerFactor
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SelbergDelangeCoeffSDEulerProduct
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SelbergDelangeCoeffSDIterSmoothing
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SelbergDelangeCoeffSDSelbergDelangePackage
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SelbergDelangeCoeffSDZetaPow
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SelbergDelangeCoeffCauchyCoeff

-- Source: KcOmegaSelbergDelangeCoeff.SDMain by caciniep.
section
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

end

-- Source: KcOmegaSelbergDelangeCoeff by caciniep.
section
namespace KcOmegaSDCoeff

noncomputable section

open Complex Real Filter Finset Topology

lemma exp_decay_poly_eventually (K : ℝ) :
    ∃ L0 : ℝ, 4 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      Real.exp 1 * L ^ (K + 4) * Real.exp (-(3 / 4 : ℝ) * L) ≤ 1 := by
  let N : ℕ := Nat.ceil (max 0 (K + 4)) + 1
  have hlim : Filter.Tendsto
      (fun L : ℝ => Real.exp 1 * ((3 / 4 : ℝ) * L) ^ N / (3 / 4 : ℝ) ^ N *
        Real.exp (-((3 / 4 : ℝ) * L))) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
    have h2 : Filter.Tendsto (fun L : ℝ => (3 / 4 : ℝ) * L) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4) tendsto_id
    have h3 := h1.comp h2
    have h4 := h3.const_mul (Real.exp 1 / (3 / 4 : ℝ) ^ N)
    simp only [mul_zero] at h4
    refine h4.congr fun L => ?_
    dsimp only [Function.comp_apply]
    ring
  have hev := hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L1, hL1⟩ := hev
  refine ⟨max 4 L1, le_max_left 4 L1, ?_⟩
  intro L hL
  have hL4 : 4 ≤ L := (le_max_left 4 L1).trans hL
  have hL1' : L1 ≤ L := (le_max_right 4 L1).trans hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hN_ge : K + 4 ≤ (N : ℝ) := by
    dsimp only [N]; push_cast
    exact (le_max_right 0 (K + 4)).trans ((Nat.le_ceil _).trans (by linarith))
  have hpow_le : L ^ (K + 4) ≤ L ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL_ge1 hN_ge
  have hsimp : Real.exp 1 * ((3 / 4 : ℝ) * L) ^ N / (3 / 4 : ℝ) ^ N *
      Real.exp (-((3 / 4 : ℝ) * L)) =
      Real.exp 1 * L ^ N * Real.exp (-(3 / 4 : ℝ) * L) := by
    rw [mul_pow, show -((3 / 4 : ℝ) * L) = -(3 / 4 : ℝ) * L by ring]
    field_simp [show (3 / 4 : ℝ) ^ N ≠ 0 by positivity]
  have hlt := hL1 L hL1'
  rw [hsimp] at hlt
  calc Real.exp 1 * L ^ (K + 4) * Real.exp (-(3 / 4 : ℝ) * L)
      ≤ Real.exp 1 * L ^ N * Real.exp (-(3 / 4 : ℝ) * L) := by gcongr
    _ ≤ 1 := hlt.le

lemma pow_div_Gamma_eq_pow_succ_div_Gamma_one_add (ϖ : ℕ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    ξ ^ ϖ / Complex.Gamma ξ = ξ ^ (ϖ + 1) / Complex.Gamma (1 + ξ) := by
  have hgam : Complex.Gamma (1 + ξ) = ξ * Complex.Gamma ξ := by
    rw [add_comm, Complex.Gamma_add_one ξ hξ]
  rw [hgam, pow_succ]
  by_cases hg : Complex.Gamma ξ = 0
  · simp [hg]
  · field_simp [hξ, hg]

lemma ofReal_Gpart_eq_kc_GpartC (flat : Bool) (b : ℤ) (α : ℝ) (y : ℕ) :
    ((∏ p ∈ (Finset.range y).filter Nat.Prime,
        Real.exp (α * Real.log (1 - 1 / (p : ℝ))) *
          (if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
            if flat then 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * (p : ℝ))
            else 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * ((p : ℝ) - α))
          else if p = 2 then
            if Even b then 1 else if flat then 1 / 2 else 1 / (2 - α)
          else 1) : ℝ) : ℂ) =
      kc_GpartC flat b (α : ℂ) y := by
  unfold kc_GpartC kc_PhiC
  push_cast
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  split_ifs <;> push_cast <;> rfl

set_option maxHeartbeats 1500000 in
lemma kc_omega_sd_coeff_core (R : ℝ) (hR : 0 < R) (flat : Bool)
    (K2 C_sd X0_sd : ℝ) (_hK2 : 0 < K2) (hC_sd : 0 < C_sd)
    (hSD : ∀ X : ℝ, X0_sd ≤ X → ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
      (flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
      ∀ ξ : ℂ, ‖ξ‖ ≤ kc_rad R flat →
        let varpi : ℕ := if Even b then 0 else 1
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
        let wfun : ℕ → ℝ := fun d => if flat then (if Squarefree d then 1 else 0) * rfun d else rfun d
        let S : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), (wfun n : ℂ) * ξ ^ (ArithmeticFunction.cardFactors n)
        let M : ℂ := (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log X) : ℂ)) * ξ ^ varpi / Complex.Gamma ξ
        let E : ℝ := C_sd * X * Real.exp ((ξ.re - 2) * Real.log (Real.log X)) * (Real.log (Real.log X)) ^ K2
        ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => kc_GpartC flat b ξ y) Filter.atTop (nhds G) ∧ ‖S - M * G‖ ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
      (flat = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
      let R1 : ℝ := (R + kc_rad R flat) / 2
      let varpi : ℕ := if Even b then 0 else 1
      let sb : ℝ := kc_sb b
      let mX : ℝ := Real.log (Real.log X) - sb
      let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
      let wfun : ℕ → ℝ := fun d => if flat then (if Squarefree d then 1 else 0) * rfun d else rfun d
      ∀ r' : ℕ, (r' : ℝ) ≤ R1 * mX →
        let α : ℝ := (r' : ℝ) / mX
        let GpartR : ℕ → ℝ := fun y =>
          ∏ p ∈ (Finset.range y).filter Nat.Prime,
            Real.exp (α * Real.log (1 - 1 / (p : ℝ))) *
              (if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
                if flat then 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * (p : ℝ))
                else 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * ((p : ℝ) - α))
              else if p = 2 then
                if Even b then 1 else if flat then 1 / 2 else 1 / (2 - α)
              else 1)
        let Sr : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X),
          if ArithmeticFunction.cardFactors n = r' + 1 + varpi then wfun n else 0
        let main : ℝ := X / Real.log X * mX ^ r' / (Nat.factorial r' : ℝ)
        ∃ G : ℝ, Filter.Tendsto GpartR Filter.atTop (nhds G) ∧
          |Sr - main * (Real.exp (sb * α) * G / Real.Gamma (1 + α))| ≤
            C * main * ((r' : ℝ) + 1) / mX ^ 2 := by
  let Rrad : ℝ := kc_rad R flat
  let Ropen : ℝ := kc_openRad R flat
  let R1 : ℝ := (R + Rrad) / 2
  have hR_lt_Rrad : R < Rrad := by
    dsimp only [Rrad, kc_rad]
    cases flat with
    | true => simp only [ite_true]; linarith
    | false => simp only [Bool.false_eq_true, ite_false]; linarith [kc_pR_spec (R := R) |>.2]
  have hR1_pos : 0 < R1 := by dsimp only [R1]; linarith
  have hR1_lt_Rrad : R1 < Rrad := by dsimp only [R1]; linarith
  have hRrad_lt_Ropen : Rrad < Ropen := kc_rad_lt_openRad hR flat

  obtain ⟨K1, hK1_ge1, hEuler⟩ := kc_euler_analytic_and_bounded R hR flat
  have hK1_pos : 0 < K1 := by linarith

  obtain ⟨C_S, hC_S, hStir⟩ := stirling_exp_div_pow_le

  let c_sb : ℝ := 1 / (4 * (Rrad + 2))
  have hRrad_pos : 0 < Rrad := hR1_pos.trans hR1_lt_Rrad
  have hc_sb_pos : 0 < c_sb := by dsimp only [c_sb]; positivity
  obtain ⟨X0_sb, hX0_sb_ge, hsb_bd⟩ := kc_sb_eventually_le_mul_log_log c_sb hc_sb_pos

  obtain ⟨L_dec, hL_dec4, hL_dec⟩ := exp_decay_poly_eventually K2
  let L_thr : ℝ := max L_dec (2 / R1 + 4)
  let X0 : ℝ := max (max X0_sd X0_sb) (Real.exp (Real.exp L_thr))
  let M2 : ℝ := Rrad * K1 / (Rrad - R1) ^ 3
  let C_quad : ℝ := M2 * ((2 + Real.pi ^ 4) / (2 * Real.pi)) * C_S
  let C : ℝ := C_sd * max 1 C_S + C_quad + 1
  have hM2_nn : 0 ≤ M2 := by
    dsimp only [M2]
    exact div_nonneg (mul_nonneg (hR1_pos.trans hR1_lt_Rrad).le hK1_pos.le)
      (pow_nonneg (sub_pos.mpr hR1_lt_Rrad).le 3)
  have hC_quad_nn : 0 ≤ C_quad := by
    dsimp only [C_quad]
    have hpi := Real.pi_pos
    positivity
  have hC_pos : 0 < C := by
    dsimp only [C]
    have : 0 < C_sd * max 1 C_S := mul_pos hC_sd (lt_of_lt_of_le zero_lt_one (le_max_left 1 C_S))
    linarith
  refine ⟨C, hC_pos, X0, ?_⟩
  intro X hX b hb hbX hdiv
  dsimp only
  intro r' hr'

  have hX_sd : X0_sd ≤ X := ((le_max_left X0_sd X0_sb).trans (le_max_left _ _)).trans hX
  have hX_sb : X0_sb ≤ X := ((le_max_right X0_sd X0_sb).trans (le_max_left _ _)).trans hX
  have hX_exp : Real.exp (Real.exp L_thr) ≤ X := (le_max_right _ _).trans hX
  have hL_ge : L_thr ≤ Real.log (Real.log X) := by
    have h1 : Real.exp L_thr ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos _) hX_exp
      rwa [Real.log_exp] at h
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  set L : ℝ := Real.log (Real.log X)
  have hL_dec' : L_dec ≤ L := (le_max_left _ _).trans hL_ge
  have hL_r1 : 2 / R1 + 4 ≤ L := (le_max_right _ _).trans hL_ge
  have hL_ge4 : 4 ≤ L := hL_dec4.trans hL_dec'
  have hL_pos : 0 < L := by linarith
  have hlogX_pos : 0 < Real.log X := by
    have h1 : Real.exp L_thr ≤ Real.log X := by
      have h := Real.log_le_log (Real.exp_pos _) hX_exp
      rwa [Real.log_exp] at h
    exact (Real.exp_pos L_thr).trans_le h1
  have hlogX_eq : Real.log X = Real.exp L := (Real.exp_log hlogX_pos).symm
  have hX_pos : 0 < X := (Real.exp_pos _).trans_le hX_exp
  set sb : ℝ := kc_sb b
  have hsb_nn : 0 ≤ sb := Finset.sum_nonneg fun p _ => by positivity
  have hsb_le : sb ≤ c_sb * L := hsb_bd X hX_sb b hb hbX
  have hc_sb_le : c_sb ≤ 1 / 8 := by
    dsimp only [c_sb]
    have h1 : (8 : ℝ) ≤ 4 * (Rrad + 2) := by linarith [hR1_pos.trans hR1_lt_Rrad]
    exact one_div_le_one_div_of_le (by norm_num) h1
  set mX : ℝ := L - sb
  have hmX_ge_half : (1 / 2 : ℝ) * L ≤ mX := by
    dsimp only [mX]; nlinarith
  have hmX_ge2 : 2 ≤ mX := by linarith
  have hmX_pos : 0 < mX := by linarith
  have hmX_le_L : mX ≤ L := by dsimp only [mX]; linarith
  have hinv_mX_le_R1 : 1 / mX ≤ R1 := by
    rw [div_le_iff₀ hmX_pos]
    have h1 : 2 / R1 ≤ L := by linarith
    have h2 : 2 ≤ R1 * L := by
      have := (div_le_iff₀ hR1_pos).mp h1
      linarith
    nlinarith

  obtain ⟨G_an, hG_an_lim, hF_diff, hF_bd⟩ := hEuler b hb hdiv
  let F : ℂ → ℂ := fun ξ => Complex.exp (ξ * (sb : ℂ)) * G_an ξ / Complex.Gamma (1 + ξ)

  set α : ℝ := (r' : ℝ) / mX
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg r') hmX_pos.le
  have hα_le_R1 : α ≤ R1 := (div_le_iff₀ hmX_pos).mpr hr'
  have hα_ball : (α : ℂ) ∈ Metric.ball (0 : ℂ) Ropen := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    exact hα_le_R1.trans_lt (hR1_lt_Rrad.trans hRrad_lt_Ropen)
  have hG_an_α := hG_an_lim (α : ℂ) hα_ball
  let G_R : ℝ := (G_an (α : ℂ)).re
  have hG_R_lim : Filter.Tendsto
      (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime,
        Real.exp (α * Real.log (1 - 1 / (p : ℝ))) *
          (if 2 < p ∧ ¬ ((p : ℤ) ∣ b) then
            if flat then 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * (p : ℝ))
            else 1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * ((p : ℝ) - α))
          else if p = 2 then
            if Even b then 1 else if flat then 1 / 2 else 1 / (2 - α)
          else 1)) Filter.atTop (nhds G_R) := by
    have hre := (Complex.continuous_re.tendsto (G_an (α : ℂ))).comp hG_an_α
    refine hre.congr fun y => ?_
    dsimp only [Function.comp_apply]
    rw [← ofReal_Gpart_eq_kc_GpartC flat b α y, Complex.ofReal_re]
  have hG_R_cast : (G_R : ℂ) = G_an (α : ℂ) := by
    have him : (G_an (α : ℂ)).im = 0 := by
      have h1 := (Complex.continuous_im.tendsto (G_an (α : ℂ))).comp hG_an_α
      have h0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
      have hconst : (Complex.im ∘ fun y => kc_GpartC flat b (α : ℂ) y) = fun _ => (0 : ℝ) := by
        ext y; dsimp only [Function.comp_apply]
        rw [← ofReal_Gpart_eq_kc_GpartC flat b α y, Complex.ofReal_im]
      rw [hconst] at h1
      exact tendsto_nhds_unique h1 h0
    apply Complex.ext
    · simp [G_R]
    · simp [him]
  have hF_α_cast : ((Real.exp (sb * α) * G_R / Real.Gamma (1 + α) : ℝ) : ℂ) = F (α : ℂ) := by
    dsimp only [F]
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, hG_R_cast,
      ← Complex.Gamma_ofReal (1 + α)]
    push_cast; ring_nf

  let varpi : ℕ := if Even b then 0 else 1
  have hvarpi_le1 : varpi ≤ 1 := by dsimp only [varpi]; split_ifs <;> omega
  let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
  let wfun : ℕ → ℝ := fun d => if flat then (if Squarefree d then 1 else 0) * rfun d else rfun d
  let S_C : ℂ → ℂ := fun ξ =>
    ∑ n ∈ Finset.Icc 1 (Nat.floor X), (wfun n : ℂ) * ξ ^ (ArithmeticFunction.cardFactors n)
  let g_main : ℂ → ℂ := fun ξ =>
    ((X / Real.log X : ℝ) : ℂ) * ξ ^ (varpi + 1) * Complex.exp (ξ * (mX : ℂ)) * F ξ

  have hSD_circle : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R1 → ∀ ξ : ℂ, ‖ξ‖ = ρ →
      ‖S_C ξ - g_main ξ‖ ≤
        C_sd * (X / Real.log X) * Real.exp (ρ * mX) * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) := by
    intro ρ hρ_pos hρ_le ξ hξ_norm
    have hξ_le_Rrad : ‖ξ‖ ≤ Rrad := by rw [hξ_norm]; exact hρ_le.trans hR1_lt_Rrad.le
    have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) Ropen := by
      rw [Metric.mem_ball, dist_zero_right]; exact hξ_le_Rrad.trans_lt hRrad_lt_Ropen
    have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (by rw [hξ_norm]; exact hρ_pos)
    obtain ⟨G_sd, hG_sd_lim, hSD_bd⟩ := hSD X hX_sd b hb hbX hdiv ξ hξ_le_Rrad
    have hG_eq : G_sd = G_an ξ := tendsto_nhds_unique hG_sd_lim (hG_an_lim ξ hξ_ball)

    have hMG_eq : ((X : ℂ) * Complex.exp ((ξ - 1) * (L : ℂ)) * ξ ^ varpi / Complex.Gamma ξ) * G_sd =
        g_main ξ := by
      rw [hG_eq]
      dsimp only [g_main, F]
      have hexp_split : Complex.exp ((ξ - 1) * (L : ℂ)) =
          ((Real.log X : ℂ)⁻¹) * Complex.exp (ξ * (mX : ℂ)) * Complex.exp (ξ * (sb : ℂ)) := by
        have h1 : (ξ - 1) * (L : ℂ) = -(L : ℂ) + (ξ * (mX : ℂ) + ξ * (sb : ℂ)) := by
          have : (mX : ℂ) + (sb : ℂ) = (L : ℂ) := by dsimp only [mX]; push_cast; ring
          linear_combination -ξ * this
        rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, ← hlogX_eq]
        ring
      have hgam_eq := pow_div_Gamma_eq_pow_succ_div_Gamma_one_add varpi hξ_ne
      calc ((X : ℂ) * Complex.exp ((ξ - 1) * (L : ℂ)) * ξ ^ varpi / Complex.Gamma ξ) * G_an ξ
          = (X : ℂ) * Complex.exp ((ξ - 1) * (L : ℂ)) * (ξ ^ varpi / Complex.Gamma ξ) * G_an ξ := by ring
        _ = (X : ℂ) * (((Real.log X : ℂ)⁻¹) * Complex.exp (ξ * (mX : ℂ)) * Complex.exp (ξ * (sb : ℂ))) *
            (ξ ^ (varpi + 1) / Complex.Gamma (1 + ξ)) * G_an ξ := by rw [hexp_split, hgam_eq]
        _ = ((X / Real.log X : ℝ) : ℂ) * ξ ^ (varpi + 1) * Complex.exp (ξ * (mX : ℂ)) *
            (Complex.exp (ξ * (sb : ℂ)) * G_an ξ / Complex.Gamma (1 + ξ)) := by
            push_cast; ring
    have hbd1 : ‖S_C ξ - g_main ξ‖ ≤ C_sd * X * Real.exp ((ξ.re - 2) * L) * L ^ K2 := by
      rw [← hMG_eq]; exact hSD_bd
    refine hbd1.trans ?_
    have hre_le : ξ.re ≤ ρ := (Complex.re_le_norm ξ).trans hξ_norm.le
    have hρsb : ρ * sb ≤ (1 / 4 : ℝ) * L := by
      have h1 : ρ * c_sb ≤ 1 / 4 := by
        dsimp only [c_sb]
        rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (Rrad + 2))]
        linarith [hρ_le.trans hR1_lt_Rrad.le]
      calc ρ * sb ≤ ρ * (c_sb * L) := mul_le_mul_of_nonneg_left hsb_le hρ_pos.le
        _ = (ρ * c_sb) * L := by ring
        _ ≤ (1 / 4 : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
    have hexp_le : X * Real.exp ((ξ.re - 2) * L) ≤
        (X / Real.log X) * Real.exp (ρ * mX) * Real.exp (-(3 / 4 : ℝ) * L) := by
      have h1 : Real.exp ((ξ.re - 2) * L) ≤ Real.exp ((ρ - 2) * L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL_pos.le)
      have h2 : Real.exp ((ρ - 2) * L) =
          (Real.log X)⁻¹ * Real.exp (ρ * mX) * Real.exp (ρ * sb - L) := by
        rw [hlogX_eq, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [mX]; ring
      have h3 : Real.exp (ρ * sb - L) ≤ Real.exp (-(3 / 4 : ℝ) * L) :=
        Real.exp_le_exp.mpr (by linarith)
      calc X * Real.exp ((ξ.re - 2) * L)
          ≤ X * Real.exp ((ρ - 2) * L) := mul_le_mul_of_nonneg_left h1 hX_pos.le
        _ = (X / Real.log X) * Real.exp (ρ * mX) * Real.exp (ρ * sb - L) := by
            rw [h2]; ring
        _ ≤ (X / Real.log X) * Real.exp (ρ * mX) * Real.exp (-(3 / 4 : ℝ) * L) := by
            gcongr
    have hLK2_nn : 0 ≤ L ^ K2 := Real.rpow_nonneg hL_pos.le K2
    calc C_sd * X * Real.exp ((ξ.re - 2) * L) * L ^ K2
        = C_sd * (X * Real.exp ((ξ.re - 2) * L)) * L ^ K2 := by ring
      _ ≤ C_sd * ((X / Real.log X) * Real.exp (ρ * mX) * Real.exp (-(3 / 4 : ℝ) * L)) * L ^ K2 := by
          gcongr
      _ = C_sd * (X / Real.log X) * Real.exp (ρ * mX) * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) := by
          ring

  have hS_cont : Continuous S_C := by
    dsimp only [S_C]; fun_prop
  have hg_cont : ∀ ρ : ℝ, 0 < ρ → ρ ≤ R1 → ContinuousOn g_main (Metric.sphere (0 : ℂ) ρ) := by
    intro ρ _ hρ_le
    have hsub : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) Ropen := fun w hw => by
      rw [Metric.mem_sphere, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_zero_right, hw]
      exact hρ_le.trans_lt (hR1_lt_Rrad.trans hRrad_lt_Ropen)
    have hF_c : ContinuousOn F (Metric.sphere (0 : ℂ) ρ) := (hF_diff.mono hsub).continuousOn
    have hpre : Continuous (fun ξ : ℂ =>
        ((X / Real.log X : ℝ) : ℂ) * ξ ^ (varpi + 1) * Complex.exp (ξ * (mX : ℂ))) := by fun_prop
    exact hpre.continuousOn.mul hF_c

  let Sr : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X),
    if ArithmeticFunction.cardFactors n = r' + 1 + varpi then wfun n else 0
  have hS_coeff : ∀ ρ : ℝ, 0 < ρ → circleAvg S_C ρ (r' + 1 + varpi) = (Sr : ℂ) := by
    intro ρ hρ
    rw [circleAvg_poly (Finset.Icc 1 (Nat.floor X)) (fun n => (wfun n : ℂ))
      (fun n => ArithmeticFunction.cardFactors n) hρ (r' + 1 + varpi)]
    dsimp only [Sr]
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp

  have hg_shift : ∀ ρ : ℝ, 0 < ρ →
      circleAvg g_main ρ (r' + 1 + varpi) =
        ((X / Real.log X : ℝ) : ℂ) * circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * F ξ) ρ r' := by
    intro ρ hρ
    have h1 : g_main = fun ξ => ξ ^ (varpi + 1) *
        (((X / Real.log X : ℝ) : ℂ) * (Complex.exp (ξ * (mX : ℂ)) * F ξ)) := by
      ext ξ; dsimp only [g_main]; ring
    rw [h1, show r' + 1 + varpi = r' + (varpi + 1) by omega, circleAvg_shift_pow hρ]
    unfold circleAvg
    have hpull : (fun θ : ℝ => ((X / Real.log X : ℝ) : ℂ) *
        (Complex.exp (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (mX : ℂ)) *
          F ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ r')) =
        (fun θ : ℝ => ((X / Real.log X : ℝ) : ℂ) *
          ((Complex.exp (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (mX : ℂ)) *
            F ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ r'))) := by ext θ; ring
    rw [hpull, intervalIntegral.integral_const_mul]; ring

  have hdec := hL_dec L hL_dec'
  have hdec_mX : Real.exp 1 * L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2 ≤ 1 / mX ^ 2 := by
    have hmX4 : mX ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hmX_pos.le hmX_le_L 4
    have hpow : L ^ K2 * L ^ 4 = L ^ (K2 + 4) := by
      rw [Real.rpow_add hL_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [le_div_iff₀ (pow_pos hmX_pos 2)]
    calc Real.exp 1 * L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2 * mX ^ 2
        = Real.exp 1 * L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 4 := by ring
      _ ≤ Real.exp 1 * L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * L ^ 4 := by gcongr
      _ = Real.exp 1 * (L ^ K2 * L ^ 4) * Real.exp (-(3 / 4 : ℝ) * L) := by ring
      _ = Real.exp 1 * L ^ (K2 + 4) * Real.exp (-(3 / 4 : ℝ) * L) := by rw [hpow]
      _ ≤ 1 := hdec

  refine ⟨G_R, hG_R_lim, ?_⟩
  let main : ℝ := X / Real.log X * mX ^ r' / (Nat.factorial r' : ℝ)
  have hmain_pos : 0 < main := by
    dsimp only [main]
    have : (0 : ℝ) < (Nat.factorial r' : ℝ) := by exact_mod_cast Nat.factorial_pos r'
    positivity
  have habs_eq : |Sr - main * (Real.exp (sb * α) * G_R / Real.Gamma (1 + α))| =
      ‖(Sr : ℂ) - (main : ℂ) * F (α : ℂ)‖ := by
    rw [← hF_α_cast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq]
  rcases Nat.eq_zero_or_pos r' with rfl | hr'_pos_nat
  ·
    let ρ : ℝ := 1 / mX
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le_R1 : ρ ≤ R1 := hinv_mX_le_R1
    have hmain0 : main = X / Real.log X := by dsimp only [main]; simp
    have hα0 : α = 0 := by dsimp only [α]; simp
    have hg0 : circleAvg g_main ρ (0 + 1 + varpi) = (main : ℂ) * F (α : ℂ) := by
      rw [hg_shift ρ hρ_pos, hmain0, hα0]
      have hholo : DifferentiableOn ℂ (fun ξ => Complex.exp (ξ * (mX : ℂ)) * F ξ)
          (Metric.ball (0 : ℂ) Ropen) :=
        ((Complex.differentiable_exp.comp (differentiable_id.mul_const (mX : ℂ))).differentiableOn).mul hF_diff
      have h0 := circleAvg_holo_zero hρ_pos (hρ_le_R1.trans_lt (hR1_lt_Rrad.trans hRrad_lt_Ropen)) hholo
      simp only [zero_mul, Complex.exp_zero, one_mul] at h0
      rw [h0]; push_cast; rfl
    rw [← hS_coeff ρ hρ_pos, ← hg0]
    have hE_nn : 0 ≤ C_sd * (X / Real.log X) * Real.exp (ρ * mX) * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) := by
      have : 0 ≤ L ^ K2 := Real.rpow_nonneg hL_pos.le K2
      positivity
    have hnorm := norm_circleAvg_sub_le hρ_pos hE_nn (0 + 1 + varpi)
      hS_cont.continuousOn (hg_cont ρ hρ_pos hρ_le_R1) (hSD_circle ρ hρ_pos hρ_le_R1)
    have hρmX : ρ * mX = 1 := by dsimp only [ρ]; field_simp [hmX_pos.ne']
    have hinv_pow : 1 / ρ ^ (0 + 1 + varpi) ≤ mX ^ 2 := by
      dsimp only [ρ]
      rw [one_div, one_div, inv_pow, inv_inv]
      have hmX1 : 1 ≤ mX := by linarith
      exact pow_le_pow_right₀ hmX1 (by omega)
    refine hnorm.trans ?_
    rw [hρmX, div_eq_mul_one_div]
    calc C_sd * (X / Real.log X) * Real.exp 1 * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) *
          (1 / ρ ^ (0 + 1 + varpi))
        ≤ C_sd * (X / Real.log X) * Real.exp 1 * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) * mX ^ 2 := by
          gcongr
      _ = C_sd * main * (Real.exp 1 * L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2) := by
          rw [hmain0]; ring
      _ ≤ C_sd * main * (1 / mX ^ 2) := by
          apply mul_le_mul_of_nonneg_left hdec_mX (by positivity)
      _ ≤ C * main * ((0 : ℕ) + 1 : ℝ) / mX ^ 2 := by
          simp only [Nat.cast_zero, zero_add, mul_one]
          rw [mul_one_div]
          apply div_le_div_of_nonneg_right _ (pow_nonneg hmX_pos.le 2)
          have hC_ge : C_sd ≤ C := by
            dsimp only [C]
            have : C_sd ≤ C_sd * max 1 C_S := le_mul_of_one_le_right hC_sd.le (le_max_left 1 C_S)
            linarith
          exact mul_le_mul_of_nonneg_right hC_ge hmain_pos.le
  ·
    have hr'1 : 1 ≤ r' := hr'_pos_nat
    have hr'_posR : (0 : ℝ) < (r' : ℝ) := by exact_mod_cast hr'1
    have hα_pos : 0 < α := div_pos hr'_posR hmX_pos
    have htri : ‖(Sr : ℂ) - (main : ℂ) * F (α : ℂ)‖ ≤
        ‖circleAvg S_C α (r' + 1 + varpi) - circleAvg g_main α (r' + 1 + varpi)‖ +
        ‖circleAvg g_main α (r' + 1 + varpi) - (main : ℂ) * F (α : ℂ)‖ := by
      rw [← hS_coeff α hα_pos]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _

    have hE_nn : 0 ≤ C_sd * (X / Real.log X) * Real.exp (α * mX) * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) := by
      have : 0 ≤ L ^ K2 := Real.rpow_nonneg hL_pos.le K2
      positivity
    have hterm1 : ‖circleAvg S_C α (r' + 1 + varpi) - circleAvg g_main α (r' + 1 + varpi)‖ ≤
        C_sd * C_S * main * ((r' : ℝ) + 1) / mX ^ 2 := by
      have hnorm := norm_circleAvg_sub_le hα_pos hE_nn (r' + 1 + varpi)
        hS_cont.continuousOn (hg_cont α hα_pos hα_le_R1) (hSD_circle α hα_pos hα_le_R1)
      have hαmX : α * mX = (r' : ℝ) := div_mul_cancel₀ (r' : ℝ) hmX_pos.ne'
      have hexp_α : Real.exp (r' : ℝ) / α ^ r' ≤ C_S * Real.sqrt (r' : ℝ) * (mX ^ r' / (Nat.factorial r' : ℝ)) := by
        have h1 : Real.exp (r' : ℝ) / α ^ r' = (Real.exp 1 / (r' : ℝ)) ^ r' * mX ^ r' := by
          have h2 : Real.exp (r' : ℝ) = (Real.exp 1) ^ r' := by rw [← Real.exp_nat_mul, mul_one]
          rw [h2]; dsimp only [α]; rw [div_pow, div_pow]; field_simp [hmX_pos.ne', hr'_posR.ne']
        rw [h1]
        have hst := hStir r' hr'1
        calc (Real.exp 1 / (r' : ℝ)) ^ r' * mX ^ r'
            ≤ (C_S * Real.sqrt (r' : ℝ) / (Nat.factorial r' : ℝ)) * mX ^ r' :=
              mul_le_mul_of_nonneg_right hst (pow_nonneg hmX_pos.le r')
          _ = C_S * Real.sqrt (r' : ℝ) * (mX ^ r' / (Nat.factorial r' : ℝ)) := by ring
      have hinv_extra : 1 / α ^ (1 + varpi) ≤ mX ^ 2 := by
        have hα_inv : α⁻¹ ≤ mX := by
          dsimp only [α]
          rw [inv_div]
          exact div_le_self hmX_pos.le (by exact_mod_cast hr'1)
        rw [one_div, ← inv_pow]
        calc (α⁻¹) ^ (1 + varpi) ≤ mX ^ (1 + varpi) := pow_le_pow_left₀ (by positivity) hα_inv _
          _ ≤ mX ^ 2 := pow_le_pow_right₀ (by linarith : 1 ≤ mX) (by omega)
      have hsqrt_le : Real.sqrt (r' : ℝ) ≤ (r' : ℝ) + 1 := by
        have h1r : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
        have h1 : Real.sqrt (r' : ℝ) ≤ (r' : ℝ) := by
          calc Real.sqrt (r' : ℝ) ≤ Real.sqrt ((r' : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right hr'_posR.le h1r)
            _ = (r' : ℝ) := Real.sqrt_sq hr'_posR.le
        linarith
      have hdec_no_e : L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2 ≤ 1 / mX ^ 2 := by
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        have hnn : 0 ≤ L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2 := by
          have : 0 ≤ L ^ K2 := Real.rpow_nonneg hL_pos.le K2
          positivity
        calc L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2
            = 1 * (L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2) := (one_mul _).symm
          _ ≤ Real.exp 1 * (L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2) :=
              mul_le_mul_of_nonneg_right he1 hnn
          _ = Real.exp 1 * L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2 := by ring
          _ ≤ 1 / mX ^ 2 := hdec_mX
      refine hnorm.trans ?_
      rw [hαmX, show r' + 1 + varpi = r' + (1 + varpi) by omega, pow_add]
      have hLK2_nn : 0 ≤ L ^ K2 := Real.rpow_nonneg hL_pos.le K2
      calc C_sd * (X / Real.log X) * Real.exp (r' : ℝ) * (Real.exp (-(3 / 4 : ℝ) * L) * L ^ K2) /
            (α ^ r' * α ^ (1 + varpi))
          = C_sd * (X / Real.log X) * (Real.exp (r' : ℝ) / α ^ r') * (1 / α ^ (1 + varpi)) *
            (L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L)) := by ring
        _ ≤ C_sd * (X / Real.log X) * (C_S * Real.sqrt (r' : ℝ) * (mX ^ r' / (Nat.factorial r' : ℝ))) *
            mX ^ 2 * (L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L)) := by gcongr
        _ = C_sd * C_S * main * Real.sqrt (r' : ℝ) * (L ^ K2 * Real.exp (-(3 / 4 : ℝ) * L) * mX ^ 2) := by
            dsimp only [main]; ring
        _ ≤ C_sd * C_S * main * ((r' : ℝ) + 1) * (1 / mX ^ 2) := by gcongr
        _ = C_sd * C_S * main * ((r' : ℝ) + 1) / mX ^ 2 := by ring

    have hterm2 : ‖circleAvg g_main α (r' + 1 + varpi) - (main : ℂ) * F (α : ℂ)‖ ≤
        C_quad * main * ((r' : ℝ) + 1) / mX ^ 2 := by
      rw [hg_shift α hα_pos]
      have hfac_main : (main : ℂ) =
          ((X / Real.log X : ℝ) : ℂ) * (((mX ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)) := by
        dsimp only [main]; push_cast; ring
      rw [hfac_main, mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hX_pos hlogX_pos)]
      have hquad := circleAvg_exp_mul_holo_sub_main hR1_pos hR1_lt_Rrad hRrad_lt_Ropen hK1_pos.le
        hmX_pos hF_diff hF_bd hr'1 hα_le_R1
      have hst := hStir r' hr'1
      have hsr_ne : Real.sqrt (r' : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr'_posR).ne'
      have hfac_pos : (0 : ℝ) < (Nat.factorial r' : ℝ) := by exact_mod_cast Nat.factorial_pos r'
      calc (X / Real.log X) *
            ‖circleAvg (fun ξ => Complex.exp (ξ * (mX : ℂ)) * F ξ) α r' -
              (((mX ^ r' / (Nat.factorial r' : ℝ) : ℝ) : ℂ)) * F (α : ℂ)‖
          ≤ (X / Real.log X) *
            (M2 * ((2 + Real.pi ^ 4) / (2 * Real.pi)) * (Real.exp 1 / (r' : ℝ)) ^ r' *
              (mX ^ r' / ((r' : ℝ) * Real.sqrt (r' : ℝ))) * ((r' : ℝ) ^ 2 / mX ^ 2)) :=
            mul_le_mul_of_nonneg_left hquad (div_pos hX_pos hlogX_pos).le
        _ ≤ (X / Real.log X) *
            (M2 * ((2 + Real.pi ^ 4) / (2 * Real.pi)) * (C_S * Real.sqrt (r' : ℝ) / (Nat.factorial r' : ℝ)) *
              (mX ^ r' / ((r' : ℝ) * Real.sqrt (r' : ℝ))) * ((r' : ℝ) ^ 2 / mX ^ 2)) := by
            have hpi := Real.pi_pos
            gcongr
        _ = C_quad * main * (r' : ℝ) / mX ^ 2 := by
            dsimp only [C_quad, main]
            field_simp [hsr_ne, hr'_posR.ne', hmX_pos.ne', hfac_pos.ne', hlogX_pos.ne']
        _ ≤ C_quad * main * ((r' : ℝ) + 1) / mX ^ 2 := by
            gcongr; linarith

    calc ‖(Sr : ℂ) - (main : ℂ) * F (α : ℂ)‖
        ≤ C_sd * C_S * main * ((r' : ℝ) + 1) / mX ^ 2 +
          C_quad * main * ((r' : ℝ) + 1) / mX ^ 2 :=
          htri.trans (add_le_add hterm1 hterm2)
      _ ≤ C * main * ((r' : ℝ) + 1) / mX ^ 2 := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (pow_nonneg hmX_pos.le 2)
          have hC_ge : C_sd * C_S + C_quad ≤ C := by
            dsimp only [C]
            have : C_sd * C_S ≤ C_sd * max 1 C_S :=
              mul_le_mul_of_nonneg_left (le_max_right 1 C_S) hC_sd.le
            linarith
          have hpos_m : 0 ≤ main * ((r' : ℝ) + 1) := by positivity
          have hfac : C_sd * C_S * main * ((r' : ℝ) + 1) + C_quad * main * ((r' : ℝ) + 1) =
              (C_sd * C_S + C_quad) * (main * ((r' : ℝ) + 1)) := by ring
          rw [hfac, show C * main * ((r' : ℝ) + 1) = C * (main * ((r' : ℝ) + 1)) by ring]
          exact mul_le_mul_of_nonneg_right hC_ge hpos_m

end
end KcOmegaSDCoeff

open KcOmegaSDCoeff

theorem Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff : (by
  classical
  exact
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p:ℝ)}
      let Rp : ℝ := (R + (pR:ℝ)) / 2
      let R1g : ℝ := (R + Rp) / 2
      let R1f : ℝ := (R + (R + 1)) / 2
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X^2 →
      let varpi : ℕ := if Even b then 0 else 1
      let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
      let mX : ℝ := Real.log (Real.log X) - sb
      let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
      let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
      let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
      (∀ r' : ℕ, (r':ℝ) ≤ R1g * mX → (∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
        let α : ℝ := (r':ℝ) / mX
        let Phi : ℕ → ℝ := fun p => if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*α/(((p:ℝ)-2)*((p:ℝ)-α)) else if p = 2 then (if Even b then 1 else 1/(2-α)) else 1
        let Gpart : ℕ → ℝ := fun y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (α * Real.log (1 - 1/(p:ℝ))) * Phi p
        let S : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), if ArithmeticFunction.cardFactors n = r' + 1 + varpi then rfun n else 0
        let main : ℝ := X / Real.log X * mX^r' / (Nat.factorial r' : ℝ)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => Gpart y) Filter.atTop (nhds G) ∧ |S - main * (Real.exp (sb * α) * G / Real.Gamma (1 + α))| ≤ C * main * ((r':ℝ) + 1) / mX^2) ∧
      (∀ r' : ℕ, (r':ℝ) ≤ R1f * mX →
        let α : ℝ := (r':ℝ) / mX
        let Phib : ℕ → ℝ := fun p => if 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*α/(((p:ℝ)-2)*(p:ℝ)) else if p = 2 then (if Even b then 1 else 1/2) else 1
        let Gbpart : ℕ → ℝ := fun y => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (α * Real.log (1 - 1/(p:ℝ))) * Phib p
        let Sb : ℝ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), if ArithmeticFunction.cardFactors n = r' + 1 + varpi then rfl n else 0
        let main : ℝ := X / Real.log X * mX^r' / (Nat.factorial r' : ℝ)
        ∃ Gb : ℝ, Filter.Tendsto (fun y : ℕ => Gbpart y) Filter.atTop (nhds Gb) ∧ |Sb - main * (Real.exp (sb * α) * Gb / Real.Gamma (1 + α))| ≤ C * main * ((r':ℝ) + 1) / mX^2)) := by
  classical
  intro R hR
  obtain ⟨K2, C_sd, hK2, hC_sd, X0_sd, hSD⟩ := KcOmegaSD.kcOmegaSelbergDelange_thm R hR
  have hSD_gen : ∀ X : ℝ, X0_sd ≤ X → ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
      (false = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
      ∀ ξ : ℂ, ‖ξ‖ ≤ kc_rad R false →
        let varpi : ℕ := if Even b then 0 else 1
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
        let wfun : ℕ → ℝ := fun d => if false then (if Squarefree d then 1 else 0) * rfun d else rfun d
        let S : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), (wfun n : ℂ) * ξ ^ (ArithmeticFunction.cardFactors n)
        let M : ℂ := (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log X) : ℂ)) * ξ ^ varpi / Complex.Gamma ξ
        let E : ℝ := C_sd * X * Real.exp ((ξ.re - 2) * Real.log (Real.log X)) * (Real.log (Real.log X)) ^ K2
        ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => kc_GpartC false b ξ y) Filter.atTop (nhds G) ∧ ‖S - M * G‖ ≤ E := by
    intro X hX b hb hbX hdiv ξ hξ
    exact (hSD X hX b hb hbX).1 ξ hξ (hdiv rfl)
  have hSD_flat : ∀ X : ℝ, X0_sd ≤ X → ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ X ^ 2 →
      (true = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
      ∀ ξ : ℂ, ‖ξ‖ ≤ kc_rad R true →
        let varpi : ℕ := if Even b then 0 else 1
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0
        let wfun : ℕ → ℝ := fun d => if true then (if Squarefree d then 1 else 0) * rfun d else rfun d
        let S : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor X), (wfun n : ℂ) * ξ ^ (ArithmeticFunction.cardFactors n)
        let M : ℂ := (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log (Real.log X) : ℂ)) * ξ ^ varpi / Complex.Gamma ξ
        let E : ℝ := C_sd * X * Real.exp ((ξ.re - 2) * Real.log (Real.log X)) * (Real.log (Real.log X)) ^ K2
        ∃ G : ℂ, Filter.Tendsto (fun y : ℕ => kc_GpartC true b ξ y) Filter.atTop (nhds G) ∧ ‖S - M * G‖ ≤ E := by
    intro X hX b hb hbX _ ξ hξ
    exact (hSD X hX b hb hbX).2 ξ hξ
  obtain ⟨Cg, hCg, X0g, hgen⟩ := kc_omega_sd_coeff_core R hR false K2 C_sd X0_sd hK2 hC_sd hSD_gen
  obtain ⟨Cf, hCf, X0f, hflat⟩ := kc_omega_sd_coeff_core R hR true K2 C_sd X0_sd hK2 hC_sd hSD_flat
  refine ⟨max Cg Cf, lt_of_lt_of_le hCg (le_max_left _ _), max X0g X0f, ?_⟩
  intro X hX _pR _Rp _R1g _R1f b hb hbX _varpi _sb _mX _rho _rfun _rfl
  have hXg : X0g ≤ X := (le_max_left X0g X0f).trans hX
  have hXf : X0f ≤ X := (le_max_right X0g X0f).trans hX
  constructor
  · intro r' hr' hdiv
    obtain ⟨G, hlim, hbd⟩ := hgen X hXg b hb hbX (fun _ => hdiv) r' hr'
    refine ⟨G, hlim, hbd.trans ?_⟩
    by_cases hden : (Real.log (Real.log X) - kc_sb b) ^ 2 = 0
    · dsimp only [_mX, _sb]
      change Cg * _ * _ / (Real.log (Real.log X) - kc_sb b) ^ 2 ≤
          max Cg Cf * _ * _ / (Real.log (Real.log X) - kc_sb b) ^ 2
      rw [hden, div_zero, div_zero]
    · have hpos : 0 < (Real.log (Real.log X) - kc_sb b) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hden)
      have h1 : 0 ≤ Cg * (X / Real.log X * (Real.log (Real.log X) - kc_sb b) ^ r' / (Nat.factorial r' : ℝ)) *
          ((r' : ℝ) + 1) / (Real.log (Real.log X) - kc_sb b) ^ 2 := (abs_nonneg _).trans hbd
      have h2 : 0 ≤ Cg * ((X / Real.log X * (Real.log (Real.log X) - kc_sb b) ^ r' / (Nat.factorial r' : ℝ)) *
          ((r' : ℝ) + 1)) := by
        rcases div_nonneg_iff.mp h1 with ⟨ha, _⟩ | ⟨_, hb'⟩
        · linarith
        · linarith
      have hmain_nn := nonneg_of_mul_nonneg_right h2 hCg
      apply div_le_div_of_nonneg_right _ hpos.le
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left Cg Cf) hmain_nn
  · intro r' hr'
    obtain ⟨Gb, hlim, hbd⟩ := hflat X hXf b hb hbX (fun h => Bool.noConfusion h) r' hr'
    refine ⟨Gb, hlim, hbd.trans ?_⟩
    by_cases hden : (Real.log (Real.log X) - kc_sb b) ^ 2 = 0
    · dsimp only [_mX, _sb]
      change Cf * _ * _ / (Real.log (Real.log X) - kc_sb b) ^ 2 ≤
          max Cg Cf * _ * _ / (Real.log (Real.log X) - kc_sb b) ^ 2
      rw [hden, div_zero, div_zero]
    · have hpos : 0 < (Real.log (Real.log X) - kc_sb b) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hden)
      have h1 : 0 ≤ Cf * (X / Real.log X * (Real.log (Real.log X) - kc_sb b) ^ r' / (Nat.factorial r' : ℝ)) *
          ((r' : ℝ) + 1) / (Real.log (Real.log X) - kc_sb b) ^ 2 := (abs_nonneg _).trans hbd
      have h2 : 0 ≤ Cf * ((X / Real.log X * (Real.log (Real.log X) - kc_sb b) ^ r' / (Nat.factorial r' : ℝ)) *
          ((r' : ℝ) + 1)) := by
        rcases div_nonneg_iff.mp h1 with ⟨ha, _⟩ | ⟨_, hb'⟩
        · linarith
        · linarith
      have hmain_nn := nonneg_of_mul_nonneg_right h2 hCf
      apply div_le_div_of_nonneg_right _ hpos.le
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right Cg Cf) hmain_nn

end

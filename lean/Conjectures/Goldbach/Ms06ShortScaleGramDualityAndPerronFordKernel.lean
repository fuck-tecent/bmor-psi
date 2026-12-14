import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogBlocks
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.HigherLogarithmicBlocks

namespace Ms06Proof

open Finset Filter
open LixiangAnalyticNumberTheory.ExponentialSums

noncomputable section

private def osc (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma star_osc (t : ℝ) (n : ℕ) : star (osc t n) = osc (-t) n := by
  unfold osc
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma osc_mul_star (t t' : ℝ) (n : ℕ) : osc t n * star (osc t' n) = osc (t - t') n := by
  rw [star_osc]
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def]
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z

private lemma gram_duality (W : ℕ) (T_set : Finset ℝ) (R_max : ℝ) (c : ℕ → ℂ)
    (hW : 1 ≤ W) (hR : 0 ≤ R_max)
    (hrow : ∀ t ∈ T_set,
      T_set.sum (fun t' =>
        (1 / (W : ℝ)) *
          ‖(Finset.Ioc W (2 * W)).sum (fun n => osc (t - t') n)‖) ≤ R_max) :
    T_set.sum (fun t =>
      ‖(1 / (W : ℂ)) *
        (Finset.Ioc W (2 * W)).sum (fun n => c n * osc t n)‖ ^ 2) ≤
      (R_max / (W : ℝ)) * ((Finset.Ioc W (2 * W)).sum (fun n => ‖c n‖ ^ 2)) := by
  let I_W : Finset ℕ := Finset.Ioc W (2 * W)
  let D : ℝ → ℂ := fun t => (1 / (W : ℂ)) * I_W.sum (fun n => c n * osc t n)
  let A : ℕ → ℂ := fun n => T_set.sum (fun t => star (D t) * osc t n)
  let K : ℝ → ℝ → ℂ := fun t t' => I_W.sum (fun n => osc (t - t') n)
  let S : ℝ := T_set.sum (fun t => ‖D t‖ ^ 2)
  let C2 : ℝ := I_W.sum (fun n => ‖c n‖ ^ 2)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC2nonneg : 0 ≤ C2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS_eq : ((S : ℝ) : ℂ) = (1 / (W : ℂ)) * I_W.sum (fun n => c n * A n) := by
    calc ((S : ℝ) : ℂ)
        = T_set.sum (fun t => ((‖D t‖ ^ 2 : ℝ) : ℂ)) := by
          dsimp only [S]
          push_cast
          rfl
      _ = T_set.sum (fun t => star (D t) * D t) := by
          refine Finset.sum_congr rfl (fun t _ => (star_mul_self_eq_norm_sq (D t)).symm)
      _ = T_set.sum (fun t => (1 / (W : ℂ)) * I_W.sum (fun n => star (D t) * (c n * osc t n))) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          dsimp only [D]
          rw [mul_left_comm, Finset.mul_sum]
      _ = (1 / (W : ℂ)) * T_set.sum (fun t => I_W.sum (fun n => c n * (star (D t) * osc t n))) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun n _ => by ring))
      _ = (1 / (W : ℂ)) * I_W.sum (fun n => c n * A n) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun n _ => ?_)
          dsimp only [A]
          rw [Finset.mul_sum]
  have hS_le : S ≤ (1 / (W : ℝ)) * I_W.sum (fun n => ‖c n‖ * ‖A n‖) := by
    have hnorm : S = ‖((S : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSnonneg]
    rw [hnorm, hS_eq, norm_mul, one_div, norm_inv, Complex.norm_natCast, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => by rw [norm_mul]))
  have hS_sq : S ^ 2 ≤ (1 / (W : ℝ)) ^ 2 * C2 * I_W.sum (fun n => ‖A n‖ ^ 2) := by
    have h1 : S ^ 2 ≤ ((1 / (W : ℝ)) * I_W.sum (fun n => ‖c n‖ * ‖A n‖)) ^ 2 :=
      pow_le_pow_left₀ hSnonneg hS_le 2
    have hcs : (I_W.sum (fun n => ‖c n‖ * ‖A n‖)) ^ 2 ≤
        C2 * I_W.sum (fun n => ‖A n‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I_W (fun n => ‖c n‖) (fun n => ‖A n‖)
    calc S ^ 2 ≤ (1 / (W : ℝ)) ^ 2 * (I_W.sum (fun n => ‖c n‖ * ‖A n‖)) ^ 2 := by
          simpa [mul_pow] using h1
      _ ≤ (1 / (W : ℝ)) ^ 2 * (C2 * I_W.sum (fun n => ‖A n‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (1 / (W : ℝ)) ^ 2 * C2 * I_W.sum (fun n => ‖A n‖ ^ 2) := by ring
  have hA_eq : ((I_W.sum (fun n => ‖A n‖ ^ 2) : ℝ) : ℂ) =
      T_set.sum (fun t => T_set.sum (fun t' => star (D t) * D t' * K t t')) := by
    have hterm : ∀ n : ℕ, ((‖A n‖ ^ 2 : ℝ) : ℂ) =
        T_set.sum (fun t => T_set.sum (fun t' => star (D t) * D t' * osc (t - t') n)) := by
      intro n
      rw [← star_mul_self_eq_norm_sq (A n), mul_comm]
      dsimp only [A]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t' _ => ?_)
      rw [star_mul (star (D t')) (osc t' n), star_star, ← osc_mul_star t t' n]
      ring
    calc ((I_W.sum (fun n => ‖A n‖ ^ 2) : ℝ) : ℂ)
        = I_W.sum (fun n => ((‖A n‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      _ = I_W.sum (fun n => T_set.sum (fun t =>
            T_set.sum (fun t' => star (D t) * D t' * osc (t - t') n))) :=
          Finset.sum_congr rfl (fun n _ => hterm n)
      _ = T_set.sum (fun t => I_W.sum (fun n =>
            T_set.sum (fun t' => star (D t) * D t' * osc (t - t') n))) := Finset.sum_comm
      _ = T_set.sum (fun t => T_set.sum (fun t' =>
            I_W.sum (fun n => star (D t) * D t' * osc (t - t') n))) :=
          Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
      _ = T_set.sum (fun t => T_set.sum (fun t' => star (D t) * D t' * K t t')) := by
          refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
          dsimp only [K]
          rw [Finset.mul_sum]
  have hK_symm : ∀ t t' : ℝ, ‖K t' t‖ = ‖K t t'‖ := by
    intro t t'
    have hconj : star (K t t') = K t' t := by
      dsimp only [K]
      rw [star_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [star_osc]
      have hneg : -(t - t') = t' - t := by ring
      rw [hneg]
    rw [← hconj, norm_star]
  have hA_le : I_W.sum (fun n => ‖A n‖ ^ 2) ≤ (W : ℝ) * R_max * S := by
    have hAnorm : I_W.sum (fun n => ‖A n‖ ^ 2) = ‖((I_W.sum (fun n => ‖A n‖ ^ 2) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    have h1 : I_W.sum (fun n => ‖A n‖ ^ 2) ≤
        T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ * ‖D t'‖ * ‖K t t'‖)) := by
      rw [hAnorm, hA_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t' _ => ?_))
      rw [norm_mul, norm_mul, norm_star]
    have h2 : T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ * ‖D t'‖ * ‖K t t'‖)) ≤
        T_set.sum (fun t => T_set.sum (fun t' =>
          ((‖D t‖ ^ 2 + ‖D t'‖ ^ 2) / 2) * ‖K t t'‖)) := by
      refine Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun t' _ => ?_))
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith [sq_nonneg (‖D t‖ - ‖D t'‖)]
    have h3 : T_set.sum (fun t => T_set.sum (fun t' =>
          ((‖D t‖ ^ 2 + ‖D t'‖ ^ 2) / 2) * ‖K t t'‖)) =
        T_set.sum (fun t => ‖D t‖ ^ 2 * T_set.sum (fun t' => ‖K t t'‖)) := by
      have hsplit : T_set.sum (fun t => T_set.sum (fun t' =>
            ((‖D t‖ ^ 2 + ‖D t'‖ ^ 2) / 2) * ‖K t t'‖)) =
          (1 / 2 : ℝ) * T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ ^ 2 * ‖K t t'‖)) +
          (1 / 2 : ℝ) * T_set.sum (fun t => T_set.sum (fun t' => ‖D t'‖ ^ 2 * ‖K t t'‖)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun t' _ => by ring)
      have hswap : T_set.sum (fun t => T_set.sum (fun t' => ‖D t'‖ ^ 2 * ‖K t t'‖)) =
          T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ ^ 2 * ‖K t t'‖)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
        rw [hK_symm t t']
      rw [hsplit, hswap]
      have hhalf : (1 / 2 : ℝ) * T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ ^ 2 * ‖K t t'‖)) +
          (1 / 2 : ℝ) * T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ ^ 2 * ‖K t t'‖)) =
          T_set.sum (fun t => T_set.sum (fun t' => ‖D t‖ ^ 2 * ‖K t t'‖)) := by ring
      rw [hhalf]
      refine Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm)
    have h4 : T_set.sum (fun t => ‖D t‖ ^ 2 * T_set.sum (fun t' => ‖K t t'‖)) ≤
        (W : ℝ) * R_max * S := by
      have hrowW : ∀ t ∈ T_set, T_set.sum (fun t' => ‖K t t'‖) ≤ (W : ℝ) * R_max := by
        intro t ht
        have hr := hrow t ht
        have hr' : (1 / (W : ℝ)) * T_set.sum (fun t' => ‖K t t'‖) ≤ R_max := by
          simpa [K, I_W, Finset.mul_sum] using hr
        have hmul := mul_le_mul_of_nonneg_left hr' hWpos.le
        have hcan : (W : ℝ) * ((1 / (W : ℝ)) * T_set.sum (fun t' => ‖K t t'‖)) =
            T_set.sum (fun t' => ‖K t t'‖) := by
          field_simp [hWpos.ne']
        linarith
      calc T_set.sum (fun t => ‖D t‖ ^ 2 * T_set.sum (fun t' => ‖K t t'‖))
          ≤ T_set.sum (fun t => ‖D t‖ ^ 2 * ((W : ℝ) * R_max)) :=
            Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hrowW t ht) (sq_nonneg _))
        _ = (W : ℝ) * R_max * S := by
            dsimp only [S]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t _ => by ring)
    exact h1.trans (h2.trans (h3.le.trans h4))
  have hS_quad : S * S ≤ ((R_max / (W : ℝ)) * C2) * S := by
    have hmul := mul_le_mul_of_nonneg_left hA_le (mul_nonneg (sq_nonneg (1 / (W : ℝ))) hC2nonneg)
    have hcomb : S ^ 2 ≤ (1 / (W : ℝ)) ^ 2 * C2 * ((W : ℝ) * R_max * S) :=
      hS_sq.trans hmul
    have hrhs : (1 / (W : ℝ)) ^ 2 * C2 * ((W : ℝ) * R_max * S) = ((R_max / (W : ℝ)) * C2) * S := by
      field_simp [hWpos.ne']
    rw [sq] at hcomb
    linarith
  by_cases hS0 : S = 0
  · change S ≤ (R_max / (W : ℝ)) * C2
    rw [hS0]
    exact mul_nonneg (div_nonneg hR hWpos.le) hC2nonneg
  · have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hS0)
    exact le_of_mul_le_mul_right hS_quad hSpos

private lemma sin_sub_bound (θ : ℝ) : |Real.sin θ - θ| ≤ θ ^ 2 / 2 := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 2 / 2 := by
    intro u hu
    refine ⟨sub_nonneg.mpr (Real.sin_le hu), ?_⟩
    let g' : ℝ → ℝ := fun x => x - 1 + Real.cos x
    have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (1 - Real.sin x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2 : HasDerivAt (fun y : ℝ => Real.cos y) (-Real.sin x) x := Real.hasDerivAt_cos x
      change HasDerivAt (fun y : ℝ => (y - 1) + Real.cos y) (1 - Real.sin x) x
      rw [sub_eq_add_neg]
      exact h1.add h2
    have hg'_mono : Monotone g' := by
      refine monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt) (fun x => ?_)
      rw [(hg'_deriv x).deriv]
      linarith [Real.sin_le_one x]
    have hg'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x := by
      intro x hx
      have h0 : g' 0 = 0 := by simp [g']
      linarith [hg'_mono hx]
    let g : ℝ → ℝ := fun x => x ^ 2 / 2 - x + Real.sin x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        simpa [mul_div_cancel_left₀ x (by norm_num : (2 : ℝ) ≠ 0)] using hp.div_const 2
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y) (x - 1) x := h1.sub (hasDerivAt_id x)
      have h3 : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x := Real.hasDerivAt_sin x
      exact h2.add h3
    have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hg_deriv x).deriv]
      exact hg'_nonneg x (le_of_lt (by simpa [interior_Ici] using hx))
    have hg0 : g 0 = 0 := by simp [g]
    have hgu : 0 ≤ g u := by
      have := hg_mono (Set.self_mem_Ici) hu hu
      linarith
    dsimp only [g] at hgu
    linarith
  by_cases hθ : 0 ≤ θ
  · have h := hnonneg θ hθ
    rw [abs_sub_comm, abs_of_nonneg h.1]
    exact h.2
  · have h := hnonneg (-θ) (by linarith)
    have heq : Real.sin θ - θ = (-θ) - Real.sin (-θ) := by
      rw [Real.sin_neg]
      ring
    rw [heq, abs_of_nonneg h.1]
    nlinarith [h.2]

private lemma cos_sub_one_bound (θ : ℝ) : |Real.cos θ - 1| ≤ θ ^ 2 / 2 := by
  have hid : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h1
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), h1]
  have hnonneg : 0 ≤ 1 - Real.cos θ := by
    rw [hid]
    positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hid]
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  nlinarith

private lemma norm_exp_I_sub_linear (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I)‖ ≤ θ ^ 2 := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I) =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hexp]
  have htri := norm_add_le ((Real.cos θ - 1 : ℝ) : ℂ) (((Real.sin θ - θ : ℝ) : ℂ) * Complex.I)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at htri
  linarith [cos_sub_one_bound θ, sin_sub_bound θ]

private lemma sum_Ioc_telescope (F : ℕ → ℂ) (W : ℕ) :
    ∀ k : ℕ, (Finset.Ioc W (W + k)).sum (fun n => F n - F (n - 1)) = F (W + k) - F W := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hset : Finset.Ioc W (W + (k + 1)) = insert (W + k + 1) (Finset.Ioc W (W + k)) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : W + k + 1 ∉ Finset.Ioc W (W + k) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hset, Finset.sum_insert hnotmem, ih]
    have hsub : W + k + 1 - 1 = W + k := by omega
    rw [hsub]
    ring

private lemma low_freq_osc_bound {W : ℕ} {t : ℝ} (hW : 2 ≤ W) (ht : 1 ≤ t) :
    (1 / (W : ℝ)) * ‖(Finset.Ioc W (2 * W)).sum (fun n => osc t n)‖ ≤
      3 / t + 3 / (W : ℝ) + 4 * t / (W : ℝ) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have htpos : 0 < t := by linarith
  let denom : ℂ := 1 + (t : ℂ) * Complex.I
  have hdenom_ge : t ≤ ‖denom‖ := by
    have him : denom.im = t := by simp [denom]
    have hle := Complex.abs_im_le_norm denom
    rw [him, abs_of_pos htpos] at hle
    exact hle
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hdenom_ge
    linarith
  let F : ℕ → ℂ := fun n => ((n : ℂ) / denom) * osc t n
  have htele : (Finset.Ioc W (2 * W)).sum (fun n => F n - F (n - 1)) = F (2 * W) - F W := by
    have h2W : 2 * W = W + W := by omega
    rw [h2W]
    exact sum_Ioc_telescope F W W
  have hFnorm : ‖F (2 * W) - F W‖ ≤ 3 * (W : ℝ) / t := by
    have hnormF : ∀ m : ℕ, ‖F m‖ = (m : ℝ) / ‖denom‖ := by
      intro m
      dsimp only [F, osc]
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri : ‖F (2 * W) - F W‖ ≤ ‖F (2 * W)‖ + ‖F W‖ := norm_sub_le _ _
    rw [hnormF (2 * W), hnormF W, Nat.cast_mul, Nat.cast_ofNat] at htri
    have hsum : 2 * (W : ℝ) / ‖denom‖ + (W : ℝ) / ‖denom‖ = 3 * (W : ℝ) / ‖denom‖ := by ring
    rw [hsum] at htri
    exact htri.trans (div_le_div_of_nonneg_left (by positivity) htpos hdenom_ge)
  have hstep : ∀ n ∈ Finset.Ioc W (2 * W),
      ‖F n - F (n - 1) - osc t n‖ ≤ 3 / (W : ℝ) + 4 * t / (W : ℝ) := by
    intro n hn
    have hnW : W < n := (Finset.mem_Ioc.mp hn).1
    have hn3 : 3 ≤ n := by omega
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hWle : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
    let h : ℝ := 1 / (n : ℝ)
    have hh0 : 0 < h := by dsimp only [h]; positivity
    have hh_half : h ≤ 1 / 2 := by
      dsimp only [h]
      rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h1mh_ge : 1 / 2 ≤ 1 - h := by linarith
    have h1mh_pos : 0 < 1 - h := by linarith
    have hlog_hi : Real.log (1 - h) ≤ -h := by
      linarith [Real.log_le_sub_one_of_pos h1mh_pos]
    have hlog_lo : -h - 2 * h ^ 2 ≤ Real.log (1 - h) := by
      have hinv : Real.log ((1 - h)⁻¹) ≤ (1 - h)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mh_pos)
      rw [Real.log_inv] at hinv
      have hgap : (1 - h)⁻¹ - 1 - h ≤ 2 * h ^ 2 := by
        have hEq : (1 - h)⁻¹ - 1 - h = h ^ 2 / (1 - h) := by
          field_simp [h1mh_pos.ne']
          ring
        rw [hEq, div_le_iff₀ h1mh_pos]
        nlinarith [sq_nonneg h]
      linarith
    have hlog_err : |Real.log (1 - h) + h| ≤ 2 * h ^ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hlog_abs : |Real.log (1 - h)| ≤ 2 * h := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg h]
    let θ : ℝ := t * Real.log (1 - h)
    have hθ_err : |θ + t * h| ≤ 2 * t * h ^ 2 := by
      have hfac : θ + t * h = t * (Real.log (1 - h) + h) := by dsimp only [θ]; ring
      rw [hfac, abs_mul, abs_of_pos htpos]
      nlinarith [hlog_err]
    have hθ_abs : |θ| ≤ 2 * t * h := by
      dsimp only [θ]
      rw [abs_mul, abs_of_pos htpos]
      nlinarith [hlog_abs]
    have hlog_rel : Real.log (((n - 1 : ℕ) : ℝ)) = Real.log (n : ℝ) + Real.log (1 - h) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) * (1 - h) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        dsimp only [h]
        field_simp [hn0.ne']
      rw [hcast, Real.log_mul hn0.ne' h1mh_pos.ne']
    have hosc_prev : osc t (n - 1) = osc t n * Complex.exp ((θ : ℂ) * Complex.I) := by
      unfold osc
      rw [← Complex.exp_add, hlog_rel]
      congr 1
      dsimp only [θ]
      push_cast
      ring
    have hcastC : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiff_id : F n - F (n - 1) - osc t n =
        (osc t n / denom) *
          (-(((((n : ℝ) - 1) * θ + t : ℝ) : ℂ) * Complex.I) -
            ((n : ℂ) - 1) * (Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I))) := by
      dsimp only [F]
      rw [hosc_prev, hcastC]
      field_simp [hdenom_ne]
      dsimp only [denom]
      push_cast
      ring
    have hlin_err : |((n : ℝ) - 1) * θ + t| ≤ 3 * t / (W : ℝ) := by
      have hrew : ((n : ℝ) - 1) * θ + t = ((n : ℝ) - 1) * (θ + t * h) + t * h := by
        dsimp only [h]
        field_simp [hn0.ne']
        ring
      have htri := abs_add_le (((n : ℝ) - 1) * (θ + t * h)) (t * h)
      have hnm : |((n : ℝ) - 1) * (θ + t * h)| = ((n : ℝ) - 1) * |θ + t * h| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
      have hth : |t * h| = t * h := abs_of_nonneg (mul_nonneg htpos.le hh0.le)
      rw [hnm, hth] at htri
      rw [hrew]
      have h1 : ((n : ℝ) - 1) * |θ + t * h| ≤ 2 * t * h := by
        have hmul := mul_le_mul_of_nonneg_left hθ_err (by linarith : 0 ≤ (n : ℝ) - 1)
        have hnh : ((n : ℝ) - 1) * (2 * t * h ^ 2) ≤ (n : ℝ) * (2 * t * h ^ 2) := by
          nlinarith [sq_nonneg h]
        have hsimp : (n : ℝ) * (2 * t * h ^ 2) = 2 * t * h := by
          dsimp only [h]
          field_simp [hn0.ne']
        linarith
      have h3h : 3 * t * h ≤ 3 * t / (W : ℝ) := by
        dsimp only [h]
        have : 3 * t * (1 / (n : ℝ)) = 3 * t / (n : ℝ) := by ring
        rw [this]
        exact div_le_div_of_nonneg_left (by positivity) hWpos hWle
      linarith
    have hquad_err : ‖((n : ℂ) - 1) *
        (Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I))‖ ≤
        4 * t ^ 2 / (W : ℝ) := by
      rw [norm_mul]
      have hnm1 : ‖((n : ℂ) - 1)‖ = (n : ℝ) - 1 := by
        have hEq : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [hnm1]
      have hsq : θ ^ 2 ≤ 4 * t ^ 2 * h ^ 2 := by
        rw [← sq_abs θ]
        have := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 2
        linarith
      have h1 : ((n : ℝ) - 1) *
          ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I)‖ ≤
          (n : ℝ) * (4 * t ^ 2 * h ^ 2) := by
        calc ((n : ℝ) - 1) *
              ‖Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I)‖
            ≤ ((n : ℝ) - 1) * θ ^ 2 :=
              mul_le_mul_of_nonneg_left (norm_exp_I_sub_linear θ) (by linarith)
          _ ≤ ((n : ℝ) - 1) * (4 * t ^ 2 * h ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by linarith)
          _ ≤ (n : ℝ) * (4 * t ^ 2 * h ^ 2) := by nlinarith [sq_nonneg t, sq_nonneg h]
      have hsimp : (n : ℝ) * (4 * t ^ 2 * h ^ 2) = 4 * t ^ 2 / (n : ℝ) := by
        dsimp only [h]
        field_simp [hn0.ne']
      rw [hsimp] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) hWpos hWle)
    rw [hdiff_id, norm_mul, norm_div]
    have hosc1 : ‖osc t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [hosc1]
    have hbig : ‖-(((((n : ℝ) - 1) * θ + t : ℝ) : ℂ) * Complex.I) -
        ((n : ℂ) - 1) * (Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I))‖ ≤
        3 * t / (W : ℝ) + 4 * t ^ 2 / (W : ℝ) := by
      have htri := norm_sub_le (-(((((n : ℝ) - 1) * θ + t : ℝ) : ℂ) * Complex.I))
        (((n : ℂ) - 1) * (Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I)))
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at htri
      linarith [hlin_err, hquad_err]
    calc 1 / ‖denom‖ * ‖-(((((n : ℝ) - 1) * θ + t : ℝ) : ℂ) * Complex.I) -
            ((n : ℂ) - 1) * (Complex.exp ((θ : ℂ) * Complex.I) - (1 + (θ : ℂ) * Complex.I))‖
        ≤ (1 / t) * (3 * t / (W : ℝ) + 4 * t ^ 2 / (W : ℝ)) := by
          refine mul_le_mul ?_ hbig (norm_nonneg _) (by positivity)
          exact one_div_le_one_div_of_le htpos hdenom_ge
      _ = 3 / (W : ℝ) + 4 * t / (W : ℝ) := by field_simp [htpos.ne', hWpos.ne']
  have hsum_split : (Finset.Ioc W (2 * W)).sum (fun n => osc t n) =
      (Finset.Ioc W (2 * W)).sum (fun n => F n - F (n - 1)) -
      (Finset.Ioc W (2 * W)).sum (fun n => F n - F (n - 1) - osc t n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  have hcard : ((Finset.Ioc W (2 * W)).card : ℝ) = (W : ℝ) := by
    rw [Nat.card_Ioc]
    have : 2 * W - W = W := by omega
    rw [this]
  have htot : ‖(Finset.Ioc W (2 * W)).sum (fun n => osc t n)‖ ≤
      3 * (W : ℝ) / t + (W : ℝ) * (3 / (W : ℝ) + 4 * t / (W : ℝ)) := by
    rw [hsum_split, htele]
    have h1 := norm_sub_le (F (2 * W) - F W)
      ((Finset.Ioc W (2 * W)).sum (fun n => F n - F (n - 1) - osc t n))
    have h2 : ‖(Finset.Ioc W (2 * W)).sum (fun n => F n - F (n - 1) - osc t n)‖ ≤
        (W : ℝ) * (3 / (W : ℝ) + 4 * t / (W : ℝ)) := by
      calc ‖(Finset.Ioc W (2 * W)).sum (fun n => F n - F (n - 1) - osc t n)‖
          ≤ (Finset.Ioc W (2 * W)).sum (fun n => ‖F n - F (n - 1) - osc t n‖) :=
            norm_sum_le _ _
        _ ≤ (Finset.Ioc W (2 * W)).sum (fun _ => 3 / (W : ℝ) + 4 * t / (W : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = (W : ℝ) * (3 / (W : ℝ) + 4 * t / (W : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    linarith [h1, hFnorm, h2]
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (W : ℝ))
  have hrhs : (1 / (W : ℝ)) * (3 * (W : ℝ) / t + (W : ℝ) * (3 / (W : ℝ) + 4 * t / (W : ℝ))) =
      3 / t + 3 / (W : ℝ) + 4 * t / (W : ℝ) := by
    field_simp [hWpos.ne', htpos.ne']
    ring
  linarith

private lemma osc_eq_e (t : ℝ) (n : ℕ) :
    osc t n = e ((t / (2 * Real.pi)) * Real.log (n : ℝ)) := by
  unfold osc e
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma sum_Ioc_nat_eq_int (N M : ℕ) (f : ℝ → ℂ) :
    (Finset.Ioc N M).sum (fun n => f (n : ℝ)) =
      (Finset.Ioc (N : ℤ) (M : ℤ)).sum (fun n => f (n : ℝ)) := by
  refine Finset.sum_bij' (fun (n : ℕ) _ => (n : ℤ)) (fun (n : ℤ) _ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n _
    simp
  · intro n hn
    have h1 := (Finset.mem_Ioc.mp hn).1
    omega
  · intro n _
    simp

private lemma norm_osc_sum_abs (W : ℕ) (v : ℝ) :
    ‖(Finset.Ioc W (2 * W)).sum (fun n => osc v n)‖ =
      ‖(Finset.Ioc W (2 * W)).sum (fun n => osc |v| n)‖ := by
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv]
  · rw [abs_of_neg (lt_of_not_ge hv)]
    have hconj : star ((Finset.Ioc W (2 * W)).sum (fun n => osc v n)) =
        (Finset.Ioc W (2 * W)).sum (fun n => osc (-v) n) := by
      rw [star_sum]
      exact Finset.sum_congr rfl (fun n _ => star_osc v n)
    rw [← hconj, norm_star]

private lemma archimedean_kernel_decay :
    ∃ (c2 C_g : ℝ), 0 < c2 ∧ 0 < C_g ∧
      Filter.Eventually (fun x : ℝ =>
        let L : ℝ := Real.log x
        ∀ (W : ℕ) (v : ℝ),
          (1 / 2 : ℝ) * Real.exp (L ^ (98 / 100 : ℝ)) ≤ (W : ℝ) →
          (W : ℝ) ≤ 2 * x → 1 ≤ |v| → |v| ≤ x ^ 3 →
          (1 / (W : ℝ)) *
            ‖(Finset.Ioc W (2 * W)).sum (fun n => osc v n)‖ ≤
            C_g * (1 / |v| + Real.exp (- c2 * (L ^ (94 / 100 : ℝ)))))
        Filter.atTop := by
  obtain ⟨κ, C_mid, hκ, hC_mid, h_mid⟩ := logarithmic_block_power_saving 17 (by omega)
  let c2 : ℝ := min (min (1 / 2 : ℝ) (κ / 2)) (1 / (18 * (10 : ℝ) ^ (12 : ℕ)))
  let B_hi : ℝ := Real.exp 4265200 + 4
  let C_g : ℝ := max (max (60 : ℝ) C_mid) B_hi
  have hc2_pos : 0 < c2 := by
    dsimp only [c2]
    exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hCg_pos : 0 < C_g := by
    dsimp only [C_g]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 60) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c2, C_g, hc2_pos, hCg_pos, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp 40804, ?_⟩
  intro x hx
  intro L W v hWlo _ hv1 hvx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 40804) hx
  have hLge : (40804 : ℝ) ≤ L := by
    dsimp only [L]
    have := Real.log_le_log (Real.exp_pos 40804) hx
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL98_ge : (202 : ℝ) ≤ L ^ (98 / 100 : ℝ) := by
    have hsq : (202 : ℝ) ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hL0.le]
      norm_num
      linarith
    have hpow : Real.sqrt L ≤ L ^ (98 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hL94_le_98 : L ^ (94 / 100 : ℝ) ≤ L ^ (98 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hW_exp : Real.exp ((1 / 2 : ℝ) * L ^ (98 / 100 : ℝ)) ≤ (W : ℝ) := by
    have hhalf : Real.exp (L ^ (98 / 100 : ℝ) - Real.log 2) =
        (1 / 2 : ℝ) * Real.exp (L ^ (98 / 100 : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    have hexp_le : Real.exp ((1 / 2 : ℝ) * L ^ (98 / 100 : ℝ)) ≤
        Real.exp (L ^ (98 / 100 : ℝ) - Real.log 2) := by
      apply Real.exp_le_exp.mpr
      linarith
    linarith
  have hWpos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hW_exp
  have hlogW_ge : (1 / 2 : ℝ) * L ^ (98 / 100 : ℝ) ≤ Real.log (W : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hW_exp
    rwa [Real.log_exp] at this
  have hlogW_100 : (100 : ℝ) ≤ Real.log (W : ℝ) := by linarith
  have hW2 : 2 ≤ W := by
    have h100 : (101 : ℝ) ≤ (W : ℝ) := by
      have he1 : (101 : ℝ) ≤ Real.exp 100 := by
        linarith [Real.add_one_le_exp (100 : ℝ)]
      have he2 : Real.exp 100 ≤ Real.exp ((1 / 2 : ℝ) * L ^ (98 / 100 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have h2R : (2 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast h2R
  have hW1 : 1 ≤ W := by omega
  let t : ℝ := |v|
  have ht1 : 1 ≤ t := hv1
  have htpos : 0 < t := by linarith
  have htx : t ≤ x ^ 3 := hvx
  rw [norm_osc_sum_abs W v]
  change (1 / (W : ℝ)) * ‖(Finset.Ioc W (2 * W)).sum (fun n => osc t n)‖ ≤
    C_g * (1 / t + Real.exp (-c2 * L ^ (94 / 100 : ℝ)))
  have hCg_60 : (60 : ℝ) ≤ C_g := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCg_mid : C_mid ≤ C_g := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCg_hi : B_hi ≤ C_g := le_max_right _ _
  by_cases hlow : t ≤ 2 * Real.pi * Real.sqrt (W : ℝ)
  · have hbound := low_freq_osc_bound hW2 ht1
    have hsqrt_pos : 0 < Real.sqrt (W : ℝ) := Real.sqrt_pos.mpr hWpos
    have hsqrt_le : Real.sqrt (W : ℝ) ≤ (W : ℝ) := by
      have h1W : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
      calc Real.sqrt (W : ℝ) ≤ Real.sqrt ((W : ℝ) * (W : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (W : ℝ) := Real.sqrt_mul_self hWpos.le
    have h3W : 3 / (W : ℝ) ≤ 3 / Real.sqrt (W : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
    have h4tW : 4 * t / (W : ℝ) ≤ 32 / Real.sqrt (W : ℝ) := by
      have h8 : t ≤ 8 * Real.sqrt (W : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Real.sqrt_nonneg (W : ℝ))
        linarith only [hlow, h1]
      have hsq : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) := Real.mul_self_sqrt hWpos.le
      rw [div_le_div_iff₀ hWpos hsqrt_pos]
      have h1 := mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg (W : ℝ))
      have h2 : 4 * (8 * Real.sqrt (W : ℝ)) * Real.sqrt (W : ℝ) =
          32 * (Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ)) := by ring
      linarith only [h1, h2, hsq]
    have hinv_sqrt : 1 / Real.sqrt (W : ℝ) ≤ Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := by
      have hsq_exp : Real.exp ((1 / 4 : ℝ) * L ^ (98 / 100 : ℝ)) ≤ Real.sqrt (W : ℝ) := by
        rw [Real.le_sqrt (Real.exp_pos _).le hWpos.le, sq, ← Real.exp_add]
        have hhalf : (1 / 4 : ℝ) * L ^ (98 / 100 : ℝ) + (1 / 4 : ℝ) * L ^ (98 / 100 : ℝ) =
            (1 / 2 : ℝ) * L ^ (98 / 100 : ℝ) := by ring
        rw [hhalf]
        exact hW_exp
      have hc2_quarter : c2 ≤ 1 / 4 := by
        have h1 : c2 ≤ 1 / (18 * (10 : ℝ) ^ (12 : ℕ)) := min_le_right _ _
        linarith only [h1, show (1 : ℝ) / (18 * (10 : ℝ) ^ (12 : ℕ)) ≤ 1 / 4 by norm_num]
      have hexp_mon : Real.exp (-(1 / 4 : ℝ) * L ^ (98 / 100 : ℝ)) ≤
          Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hL94_nn : 0 ≤ L ^ (94 / 100 : ℝ) := Real.rpow_nonneg hL0.le _
        have h1 : c2 * L ^ (94 / 100 : ℝ) ≤ (1 / 4 : ℝ) * L ^ (98 / 100 : ℝ) :=
          mul_le_mul hc2_quarter hL94_le_98 hL94_nn (by norm_num)
        linarith only [h1]
      calc 1 / Real.sqrt (W : ℝ)
          ≤ 1 / Real.exp ((1 / 4 : ℝ) * L ^ (98 / 100 : ℝ)) :=
            one_div_le_one_div_of_le (Real.exp_pos _) hsq_exp
        _ = Real.exp (-(1 / 4 : ℝ) * L ^ (98 / 100 : ℝ)) := by
            rw [one_div, ← Real.exp_neg]
            congr 1
            ring
        _ ≤ Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := hexp_mon
    have hmain : 3 / t + 3 / (W : ℝ) + 4 * t / (W : ℝ) ≤
        60 * (1 / t + Real.exp (-c2 * L ^ (94 / 100 : ℝ))) := by
      have hexp_nn : 0 ≤ Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := (Real.exp_pos _).le
      have h35 : 35 / Real.sqrt (W : ℝ) ≤ 35 * Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := by
        have : 35 / Real.sqrt (W : ℝ) = 35 * (1 / Real.sqrt (W : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hinv_sqrt (by norm_num)
      have h1t_nn : 0 ≤ 1 / t := by positivity
      have h32 : 3 / Real.sqrt (W : ℝ) + 32 / Real.sqrt (W : ℝ) = 35 / Real.sqrt (W : ℝ) := by ring
      linarith only [h3W, h4tW, h32, h35, h1t_nn, hexp_nn, show 3 / t = 3 * (1 / t) by ring]
    exact hbound.trans (hmain.trans
      (mul_le_mul_of_nonneg_right hCg_60 (by positivity)))
  · have hlow' : 2 * Real.pi * Real.sqrt (W : ℝ) < t := not_le.mp hlow
    by_cases hmid : t ≤ (W : ℝ) ^ (17 : ℕ)
    · let τ : ℝ := t / (2 * Real.pi)
      have hτpos : 0 < τ := by dsimp only [τ]; positivity
      have hτ_lo : (W : ℝ) ≤ |τ| ^ 2 := by
        rw [abs_of_pos hτpos]
        have hsq : Real.sqrt (W : ℝ) ≤ τ := by
          dsimp only [τ]
          rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
          linarith only [hlow']
        have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
        rwa [Real.sq_sqrt hWpos.le] at hp
      have hτ_hi : |τ| ≤ (W : ℝ) ^ (17 : ℕ) := by
        rw [abs_of_pos hτpos]
        have h2pi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
        exact (div_le_self htpos.le h2pi1).trans hmid
      have hsum_eq : (Finset.Ioc W (2 * W)).sum (fun n => osc t n) =
          (Finset.Ioc W (2 * W)).sum (fun n => e (logPhase τ 0 n)) := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [osc_eq_e t n]
        simp [logPhase, τ]
      have hmid_b := h_mid (M := W) (b := 2 * W) (τ := τ) hW1 le_rfl hτ_hi hτ_lo
      rw [hsum_eq]
      have hdiv : (1 / (W : ℝ)) * (C_mid * (W : ℝ) ^ (1 - κ)) = C_mid * (W : ℝ) ^ (-κ) := by
        have hrp : (W : ℝ) ^ (1 - κ) = (W : ℝ) * (W : ℝ) ^ (-κ) := by
          rw [sub_eq_add_neg, Real.rpow_add hWpos, Real.rpow_one]
        rw [hrp]
        field_simp [hWpos.ne']
      have hWpow : (W : ℝ) ^ (-κ) ≤ Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := by
        rw [Real.rpow_def_of_pos hWpos]
        apply Real.exp_le_exp.mpr
        have hc2_k : c2 ≤ κ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have h1 : (κ / 2) * L ^ (98 / 100 : ℝ) ≤ κ * Real.log (W : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hlogW_ge hκ.le
          linarith only [hm]
        have h2 : c2 * L ^ (94 / 100 : ℝ) ≤ (κ / 2) * L ^ (98 / 100 : ℝ) := by
          have hL94_nn : 0 ≤ L ^ (94 / 100 : ℝ) := Real.rpow_nonneg hL0.le _
          exact mul_le_mul hc2_k hL94_le_98 hL94_nn (by positivity)
        linarith only [h1, h2]
      calc (1 / (W : ℝ)) * ‖(Finset.Ioc W (2 * W)).sum (fun n => e (logPhase τ 0 n))‖
          ≤ (1 / (W : ℝ)) * (C_mid * (W : ℝ) ^ (1 - κ)) :=
            mul_le_mul_of_nonneg_left hmid_b (by positivity)
        _ = C_mid * (W : ℝ) ^ (-κ) := hdiv
        _ ≤ C_mid * Real.exp (-c2 * L ^ (94 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hWpow hC_mid.le
        _ ≤ C_g * (1 / t + Real.exp (-c2 * L ^ (94 / 100 : ℝ))) := by
            have h1t_nn : 0 ≤ 1 / t := by positivity
            have hexp_nn : 0 ≤ Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := (Real.exp_pos _).le
            exact mul_le_mul hCg_mid (le_add_of_nonneg_left h1t_nn) hexp_nn hCg_pos.le
    · have hmid' : (W : ℝ) ^ (17 : ℕ) < t := not_le.mp hmid
      let X : ℝ := Real.log (W : ℝ)
      let T : ℝ := Real.log t
      have hXpos : 0 < X := by dsimp only [X]; linarith only [hlogW_100]
      have hT_gt : 17 * X < T := by
        have hl := Real.log_lt_log (pow_pos hWpos 17) hmid'
        rw [Real.log_pow] at hl
        simpa [X, T] using hl
      have hTpos : 0 < T := by linarith only [hXpos, hT_gt]
      let l : ℕ := ⌊T / (2 * X)⌋₊
      have hl_ge8 : 8 ≤ l := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ (by positivity : 0 < 2 * X)]
        push_cast
        linarith only [hXpos, hT_gt]
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      have hl_lo : 2 * (l : ℝ) * X ≤ T := by
        have hfl := Nat.floor_le (show 0 ≤ T / (2 * X) by positivity)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * X)).mp hfl
        linarith only [hmul]
      have hl_hi : T ≤ (2 * (l : ℝ) + 2) * X := by
        have hfl := Nat.lt_floor_add_one (T / (2 * X))
        have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * X)).mp hfl
        linarith only [hmul]
      have hsum_int : (Finset.Ioc W (2 * W)).sum (fun n => osc t n) =
          (Finset.Ioc (W : ℤ) ((2 * W : ℕ) : ℤ)).sum
            (fun n => e ((t / (2 * Real.pi)) * Real.log (n : ℝ))) := by
        have h1 : (Finset.Ioc W (2 * W)).sum (fun n => osc t n) =
            (Finset.Ioc W (2 * W)).sum (fun n => e ((t / (2 * Real.pi)) * Real.log (n : ℝ))) :=
          Finset.sum_congr rfl (fun n _ => osc_eq_e t n)
        rw [h1]
        exact sum_Ioc_nat_eq_int W (2 * W) (fun u => e ((t / (2 * Real.pi)) * Real.log u))
      have hhi := vinogradov_logarithmic_block_large (l := l) (N := W) (M := 2 * W) (t := t)
        (by omega : 0 < W) hlogW_100 (by omega : W ≤ 2 * W) le_rfl htpos hl_ge8 hl_lo hl_hi
      have hT_le : T ≤ 3 * L := by
        have hl := Real.log_le_log htpos htx
        rw [Real.log_pow] at hl
        simpa [T, L] using hl
      have hexp_cmp : c2 * L ^ (94 / 100 : ℝ) ≤ X / (1000000000000 * (l : ℝ) ^ 2) := by
        have h1 : 4 * X ^ 3 / (1000000000000 * T ^ 2) ≤ X / (1000000000000 * (l : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : 4 * (l : ℝ) ^ 2 * X ^ 2 ≤ T ^ 2 := by
            have hp := pow_le_pow_left₀ (by positivity) hl_lo 2
            have heq : (2 * (l : ℝ) * X) ^ 2 = 4 * (l : ℝ) ^ 2 * X ^ 2 := by ring
            linarith only [hp, heq]
          have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1000000000000 * X)
          have heq1 : 4 * X ^ 3 * (1000000000000 * (l : ℝ) ^ 2) =
              1000000000000 * X * (4 * (l : ℝ) ^ 2 * X ^ 2) := by ring
          have heq2 : X * (1000000000000 * T ^ 2) = 1000000000000 * X * T ^ 2 := by ring
          linarith only [hm, heq1, heq2]
        have hX3 : (1 / 8 : ℝ) * (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) ≤ X ^ 3 := by
          have hcub := pow_le_pow_left₀ (by positivity) hlogW_ge 3
          have heq : ((1 / 2 : ℝ) * L ^ (98 / 100 : ℝ)) ^ 3 =
              (1 / 8 : ℝ) * (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) := by ring
          linarith only [hcub, heq]
        have hT2 : T ^ 2 ≤ 9 * L ^ (2 : ℕ) := by
          have hsq := pow_le_pow_left₀ hTpos.le hT_le 2
          have heq : (3 * L) ^ 2 = 9 * L ^ (2 : ℕ) := by ring
          linarith only [hsq, heq]
        have hL94_id : (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) / L ^ (2 : ℕ) = L ^ (94 / 100 : ℝ) := by
          rw [← Real.rpow_natCast (L ^ (98 / 100 : ℝ)) 3, ← Real.rpow_mul hL0.le,
            ← Real.rpow_natCast L 2, ← Real.rpow_sub hL0]
          congr 1
          norm_num
        have h2 : (1 / (18 * (10 : ℝ) ^ (12 : ℕ))) * L ^ (94 / 100 : ℝ) ≤
            4 * X ^ 3 / (1000000000000 * T ^ 2) := by
          rw [← hL94_id]
          rw [show (1 / (18 * (10 : ℝ) ^ (12 : ℕ))) * ((L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) / L ^ (2 : ℕ)) =
              (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) / (18 * (10 : ℝ) ^ (12 : ℕ) * L ^ (2 : ℕ)) by ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul : (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) * (1000000000000 * T ^ 2) ≤
              (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) * (1000000000000 * (9 * L ^ (2 : ℕ))) := by
            gcongr
          have hmul2 : 4 * ((1 / 8 : ℝ) * (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ)) *
                (18 * (10 : ℝ) ^ (12 : ℕ) * L ^ (2 : ℕ)) ≤
              4 * X ^ 3 * (18 * (10 : ℝ) ^ (12 : ℕ) * L ^ (2 : ℕ)) := by
            gcongr
          have hmid_eq : (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ) * (1000000000000 * (9 * L ^ (2 : ℕ))) =
              4 * ((1 / 8 : ℝ) * (L ^ (98 / 100 : ℝ)) ^ (3 : ℕ)) *
                (18 * (10 : ℝ) ^ (12 : ℕ) * L ^ (2 : ℕ)) := by ring
          linarith only [hmul, hmul2, hmid_eq]
        have hc2_hi : c2 ≤ 1 / (18 * (10 : ℝ) ^ (12 : ℕ)) := min_le_right _ _
        have h3 : c2 * L ^ (94 / 100 : ℝ) ≤
            (1 / (18 * (10 : ℝ) ^ (12 : ℕ))) * L ^ (94 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hc2_hi (Real.rpow_nonneg hL0.le _)
        linarith only [h1, h2, h3]
      have hdiv_hi : (1 / (W : ℝ)) * (B_hi * (W : ℝ) *
            Real.exp (-X / (1000000000000 * (l : ℝ) ^ 2))) =
          B_hi * Real.exp (-X / (1000000000000 * (l : ℝ) ^ 2)) := by
        field_simp [hWpos.ne']
      rw [hsum_int]
      have hhi' : (1 / (W : ℝ)) *
          ‖(Finset.Ioc (W : ℤ) ((2 * W : ℕ) : ℤ)).sum
            (fun n => e ((t / (2 * Real.pi)) * Real.log (n : ℝ)))‖ ≤
          B_hi * Real.exp (-X / (1000000000000 * (l : ℝ) ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 1 / (W : ℝ))
        simpa only [B_hi, X, hdiv_hi] using hmul
      have hexp_le : Real.exp (-X / (1000000000000 * (l : ℝ) ^ 2)) ≤
          Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith only [hexp_cmp]
      have hB_pos : 0 ≤ B_hi := by dsimp only [B_hi]; positivity
      have h1t_nn : 0 ≤ 1 / t := by positivity
      have hexp_nn : 0 ≤ Real.exp (-c2 * L ^ (94 / 100 : ℝ)) := (Real.exp_pos _).le
      calc (1 / (W : ℝ)) *
            ‖(Finset.Ioc (W : ℤ) ((2 * W : ℕ) : ℤ)).sum
              (fun n => e ((t / (2 * Real.pi)) * Real.log (n : ℝ)))‖
          ≤ B_hi * Real.exp (-X / (1000000000000 * (l : ℝ) ^ 2)) := hhi'
        _ ≤ B_hi * Real.exp (-c2 * L ^ (94 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_le hB_pos
        _ ≤ C_g * (1 / t + Real.exp (-c2 * L ^ (94 / 100 : ℝ))) :=
            mul_le_mul hCg_hi (le_add_of_nonneg_left h1t_nn) hexp_nn hCg_pos.le

end

end Ms06Proof

theorem Conjectures.Goldbach.Ms06ShortScaleGramDualityAndPerronFordKernel : (letI := Classical.propDecidable;
(∀ (W : ℕ) (T_set : Finset ℝ) (R_max : ℝ) (c : ℕ → ℂ),
  1 ≤ W → 0 ≤ R_max →
  let I_W : Finset ℕ := Finset.Ioc W (2 * W)
  (∀ t ∈ T_set,
    T_set.sum (fun t' =>
      (1 / (W : ℝ)) *
        ‖I_W.sum (fun n =>
          Complex.exp ((((t - t') * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))‖) ≤ R_max) →
  T_set.sum (fun t =>
    ‖(1 / (W : ℂ)) *
      I_W.sum (fun n =>
        c n * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ^ 2) ≤
    (R_max / (W : ℝ)) * (I_W.sum (fun n => ‖c n‖ ^ 2))) ∧
(∃ (c2 C_g : ℝ), 0 < c2 ∧ 0 < C_g ∧
  Filter.Eventually (fun x : ℝ =>
    let L : ℝ := Real.log x
    ∀ (W : ℕ) (v : ℝ),
      (1 / 2 : ℝ) * Real.exp (L ^ (98 / 100 : ℝ)) ≤ (W : ℝ) →
      (W : ℝ) ≤ 2 * x → 1 ≤ |v| → |v| ≤ x ^ 3 →
      (1 / (W : ℝ)) *
        ‖(Finset.Ioc W (2 * W)).sum (fun n =>
          Complex.exp (((v * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))‖ ≤
        C_g * (1 / |v| + Real.exp (- c2 * (L ^ (94 / 100 : ℝ)))))
    Filter.atTop)) := by
  exact ⟨Ms06Proof.gram_duality, Ms06Proof.archimedean_kernel_decay⟩

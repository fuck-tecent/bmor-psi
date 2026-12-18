import Conjectures.TriangleLogSaving.D04d.PrimeGap186Data.CapData15
import Conjectures.TriangleLogSaving.D04d.PrimeGap186Data.CapData16
import Conjectures.TriangleLogSaving.D04d.PrimeGap186Data.CapData17
import Mathlib

section
namespace TriangleD

open Real intervalIntegral
noncomputable section

def window (K x : ℝ) := K * (1 - K * |x|)

theorem continuous_window (K : ℝ) : Continuous (window K) := by
  unfold window
  fun_prop

theorem even_integral {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) (a : ℝ) :
    (∫ x in -a..a, f x) = 2 * ∫ x in (0:ℝ)..a, f x := by
  have hl := integral_comp_neg (a:=(0:ℝ)) (b:=a) f
  simp only [he, neg_zero] at hl
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable (-a) 0)
      (hf.intervalIntegrable 0 a), ← hl, two_mul]

private theorem area_half {K : ℝ} (hK : 0 < K) :
    (∫ x in (0:ℝ)..(1/K), K * (1 - K*x)) = 1/2 := by
  let A := fun x => K*x - K^2 * (x*x) / 2
  have ha (x : ℝ) : HasDerivAt A (K * (1 - K*x)) x := by
    have hi := hasDerivAt_id' x
    convert (hi.const_mul K).sub (((hi.mul hi).const_mul (K^2)).div_const 2) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => ha x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold A
  field_simp
  ring

private theorem cosine_half {K u : ℝ} (hK : 0 < K) (hu : u ≠ 0) :
    (∫ x in (0:ℝ)..(1/K), cos (x*u) * (K * (1 - K*x))) =
      K^2 * (1 - cos (u/K)) / u^2 := by
  let A := fun x => K * (1-K*x) * sin (x*u)/u - K^2 * cos (x*u) / u^2
  have ha (x : ℝ) : HasDerivAt A (cos (x*u) * (K * (1 - K*x))) x := by
    have hi := hasDerivAt_id' x
    have hxu := hi.mul_const u
    have hw := ((hi.const_mul K).const_sub 1).const_mul K
    convert ((hw.mul hxu.sin).div_const u).sub
      ((hxu.cos.const_mul (K^2)).div_const (u^2)) using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => ha x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold A
  rw [one_div, mul_inv_cancel₀ hK.ne', inv_mul_eq_div]
  simp only [sub_self,mul_zero,zero_mul,zero_div,zero_sub,sin_zero,cos_zero]
  ring

theorem cosine_integral {K : ℝ} (hK : 0 < K) (u : ℝ) :
    (∫ x in -(1/K)..(1/K), cos (x*u) * window K x) = sinc (u/(2*K)) ^ 2 := by
  rw [even_integral (f:=fun x => cos (x*u) * window K x)
    ((by fun_prop : Continuous (fun x => cos (x*u))).mul (continuous_window K))
    (fun x => by simp [window])]
  have hi :
      (∫ x in (0:ℝ)..(1/K), cos (x*u) * window K x) =
      ∫ x in (0:ℝ)..(1/K), cos (x*u) * (K * (1 - K*x)) := by
    apply integral_congr
    rw [Set.uIcc_of_le (by positivity : (0:ℝ) ≤ 1/K)]
    intro x hx
    simp only [window, abs_of_nonneg hx.1]
  rw [hi]
  by_cases hu : u = 0
  · subst u
    simp only [mul_zero, cos_zero,one_mul,area_half hK,zero_div,sinc_zero]
    norm_num
  rw [cosine_half hK hu, sinc_of_ne_zero (div_ne_zero hu (by positivity)), div_pow,
    sin_sq_eq_half_sub,show 2 * (u/(2*K)) = u/K by ring]
  field_simp

theorem area {K : ℝ} (hK : 0 < K) : (∫ x in -(1/K)..(1/K), window K x) = 1 := by
  simpa using cosine_integral hK 0

end
end TriangleD
end

section
namespace TriangleD

open Finset Real intervalIntegral
open scoped ComplexConjugate

private theorem sinc_scaled_lower {δ u : ℝ} (hδ : 0 < δ) (hu : |u| ≤ δ) :
    1 ≤ (π^2/4) * sinc (u/(2*δ))^2 := by
  have hπ : 0 < π := pi_pos
  have hπ2 : 2 < π := lt_trans (by norm_num) pi_gt_three
  have hx : |u/(2*δ)| ≤ π/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*δ)]
    apply (div_le_iff₀ (by positivity : 0 < 2*δ)).mpr
    calc
      |u| ≤ δ := hu
      _ ≤ (π/2)*(2*δ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hπ2.le) hδ.le]
  have hs : 2/π ≤ sinc (u/(2*δ)) := by
    let x := u/(2*δ)
    change |x| ≤ π/2 at hx
    change 2/π ≤ sinc x
    have habs : sinc |x| = sinc x := by
      rcases le_or_gt 0 x with hp | hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_neg hn, sinc_neg]
    rw [← habs]
    by_cases hzero : |x| = 0
    · rw [hzero, sinc_zero]
      exact (div_le_iff₀ hπ).mpr (by simpa using hπ2.le)
    · have hp := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hzero)
      rw [sinc_of_ne_zero hzero]
      exact (le_div_iff₀ hp).mpr (mul_le_sin hp.le hx)
  calc
    1 = (π^2/4) * (2/π)^2 := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hs _) (by positivity)

private theorem pair_norm {n : ℕ} (γ : Fin n → ℝ) (t : ℝ) :
    ‖∑ j : Fin n, Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))‖^4 =
      ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        cos (t * (γ p.1.1 + γ p.1.2 - γ p.2.1 - γ p.2.2)) := by
  let z (j : Fin n) := Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))
  let A : ℂ := ∑ j : Fin n, z j
  let b (p : Fin n × Fin n) := z p.1 * z p.2
  have hb : (∑ p : Fin n × Fin n, b p) = A * A := by
    rw [← univ_product_univ, sum_product]
    change (∑ j : Fin n, ∑ k : Fin n, z j * z k) = (∑ j, z j) * ∑ k, z k
    rw [sum_mul]
    simp only [mul_sum]
  have hstar (j : Fin n) :
      conj (z j) = Complex.exp (-(Complex.I * (γ j : ℂ) * (t : ℂ))) := by
    dsimp only [z]
    rw [← Complex.exp_conj]
    simp
  have hterm (p : (Fin n × Fin n) × (Fin n × Fin n)) :
      (b p.1 * conj (b p.2)).re =
        cos (t * (γ p.1.1 + γ p.1.2 - γ p.2.1 - γ p.2.2)) := by
    unfold b
    rw [map_mul, hstar, hstar]
    simp only [z, ← Complex.exp_add]
    have he : Complex.I * (γ p.1.1 : ℂ) * (t : ℂ) +
        Complex.I * (γ p.1.2 : ℂ) * (t : ℂ) +
        (-(Complex.I * (γ p.2.1 : ℂ) * (t : ℂ)) +
          -(Complex.I * (γ p.2.2 : ℂ) * (t : ℂ))) =
          Complex.I * ((t * (γ p.1.1 + γ p.1.2 - γ p.2.1 - γ p.2.2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hprod : A * A * conj (A*A) = ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
      b p.1 * conj (b p.2) := by
    rw [← hb, map_sum]
    calc
      _ = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, b p * conj (b q) := by
        rw [sum_mul]
        simp only [mul_sum]
      _ = _ := by
        conv_rhs => rw [← univ_product_univ]
        exact (sum_product univ univ
          (fun p : (Fin n × Fin n) × (Fin n × Fin n) => b p.1 * conj (b p.2))).symm
  have hn := congrArg Complex.re hprod
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.norm_mul, ← pow_two, ← pow_mul] at hn
  simp only [Complex.re_sum, hterm] at hn
  exact hn

theorem energy_four {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (γ : Fin n → ℝ) :
    let W : ℝ → ℂ := fun t =>
      ∑ j : Fin n, Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))
    let E4 : ℕ := ((((univ ×ˢ univ) ×ˢ (univ ×ˢ univ)).filter
      (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
        |γ p.1.1 + γ p.1.2 - γ p.2.1 - γ p.2.2| ≤ δ)).card)
    (E4 : ℝ) ≤ (π^2/4) * δ *
      ∫ t in (-1 / δ)..(1 / δ), (1 - δ * |t|) * ‖W t‖^4 := by
  classical
  dsimp only
  let d : (Fin n × Fin n) × (Fin n × Fin n) → ℝ :=
    fun p => γ p.1.1 + γ p.1.2 - γ p.2.1 - γ p.2.2
  let E := (univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter
    (fun p => |d p| ≤ δ)
  let G : ((Fin n × Fin n) × (Fin n × Fin n)) → ℝ := fun p => sinc (d p/(2*δ))^2
  have hsum :
      (∫ t in -(1 / δ)..(1 / δ),
        (1 - δ * |t|) * ‖∑ j : Fin n, Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))‖^4) =
          (∑ p, G p) / δ := by
    have he (t : ℝ) : δ * ((1 - δ * |t|) *
        ‖∑ j : Fin n, Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))‖^4) =
        ∑ p, cos (t*d p) * window δ t := by
      rw [pair_norm, ← sum_mul]
      change δ * ((1 - δ * |t|) * (∑ p, cos (t * d p))) =
        (∑ p, cos (t * d p)) * window δ t
      unfold window
      ring
    apply (eq_div_iff hδ.ne').mpr
    rw [mul_comm, ← integral_const_mul]
    simp_rw [he]
    rw [integral_finsetSum (f := fun p t => cos (t*d p) * window δ t) (fun p _ => by
      exact (((by fun_prop : Continuous (fun t => cos (t*d p))).mul
        (continuous_window δ)).intervalIntegrable _ _))]
    exact sum_congr rfl (fun p _ => cosine_integral hδ (d p))
  rw [neg_div, hsum]
  have hcount : (E.card : ℝ) ≤ (π^2/4) * ∑ p, G p := by
    calc
      (E.card : ℝ) = ∑ _p ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ E, (π^2/4) * G p :=
        sum_le_sum (fun p hp => sinc_scaled_lower hδ (mem_filter.mp hp).2)
      _ ≤ ∑ p, (π^2/4) * G p :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => by unfold G; positivity)
      _ = _ := by rw [mul_sum]
  have hEl : (δ : ℝ) * ((∑ p, G p) / δ) = ∑ p, G p := by field_simp
  rw [mul_assoc, hEl]
  simpa only [E, d, univ_product_univ] using hcount

end TriangleD
end

section
namespace TriangleD

open Real intervalIntegral Finset

theorem energy_upper {V δ CM CN : ℝ} {n : ℕ} (γ : Fin n → ℝ)
    (hV : 2 ≤ V) (hδ : 0 < δ) (hM : 0 ≤ CM) (_hN : 0 ≤ CN)
    (hn : (n : ℝ) ≤ CN * V * Real.log (2 * V)) :
    let W : ℝ → ℂ := fun t => ∑ j : Fin n, Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))
    (∫ t in (-1 / δ)..(1 / δ), ‖W t‖ ^ 2)
      ≤ CM * V * (Real.log (2 * V)) ^ 2 * max (1 : ℝ) (1 / (δ * Real.log (2 * V))) →
    (Real.pi ^ 2 / 4) * δ *
        (∫ t in (-1 / δ)..(1 / δ), (1 - δ * |t|) * ‖W t‖ ^ 4)
      ≤ 3 * CN ^ 2 * CM * V ^ 3 * (Real.log (2 * V)) ^ 4 *
        max δ (1 / Real.log (2 * V)) := by
  intro W h
  have hv : 0 < V := by linarith
  have hl : 0 < log (2*V) := log_pos (by linarith)
  have hw (t : ℝ) : ‖W t‖ ≤ (n:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hc : Continuous W := by dsimp [W]; fun_prop
  have hI :
      (∫ t in (-1 / δ)..(1 / δ), (1 - δ * |t|) * ‖W t‖ ^ 4) ≤
      (CN*V*log (2*V))^2 * ∫ t in (-1 / δ)..(1 / δ), ‖W t‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_on (div_le_div_of_nonneg_right (by norm_num) hδ.le)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t _
    calc
      _ ≤ 1 * ‖W t‖ ^ 4 := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ = ‖W t‖ ^ 2 * ‖W t‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact (hw t).trans hn
  have hpi : π^2 / 4 ≤ 3 := by nlinarith [pi_pos,pi_lt_d2]
  have heq : δ * max 1 (1 / (δ * log (2 * V))) = max δ (1 / log (2 * V)) := by
    rw [mul_max_of_nonneg _ _ hδ.le, mul_one]
    congr 1
    field_simp
  calc
    _ ≤ (π ^ 2 / 4) * δ * ((CN*V*log (2*V))^2 *
        (CM*V*log (2*V)^2 * max 1 (1 / (δ * log (2 * V))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hI.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    _ ≤ 3 * δ * ((CN*V*log (2*V))^2 *
        (CM*V*log (2*V)^2 * max 1 (1 / (δ * log (2 * V))))) := by gcongr
    _ = _ := by rw [← heq]; ring

end TriangleD
end

theorem Conjectures.TriangleLogSaving.D04d : (∀ (V δ CM CN : ℝ) (n : ℕ) (γ : Fin n → ℝ),
  2 ≤ V → 0 < δ → 0 ≤ CM → 0 ≤ CN →
  (n : ℝ) ≤ CN * V * Real.log (2 * V) →
  let W : ℝ → ℂ := fun t => ∑ j : Fin n, Complex.exp (Complex.I * (γ j : ℂ) * (t : ℂ))
  (∫ t in (-1 / δ)..(1 / δ), ‖W t‖ ^ 2)
    ≤ CM * V * (Real.log (2 * V)) ^ 2 * max (1 : ℝ) (1 / (δ * Real.log (2 * V))) →
  let E4 : ℕ :=
    ((((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
      (fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
        |γ p.1.1 + γ p.1.2 - γ p.2.1 - γ p.2.2| ≤ δ)).card)
  (E4 : ℝ) ≤ (Real.pi ^ 2 / 4) * δ *
    ∫ t in (-1 / δ)..(1 / δ), (1 - δ * |t|) * ‖W t‖ ^ 4 ∧
  (E4 : ℝ) ≤ 3 * CN ^ 2 * CM * V ^ 3 * (Real.log (2 * V)) ^ 4 *
    max δ (1 / Real.log (2 * V))) := by
  intro V δ CM CN n γ hV hδ hM hN hn W h E4
  have hfour := TriangleD.energy_four hδ γ
  exact ⟨hfour, le_trans hfour (TriangleD.energy_upper γ hV hδ hM hN hn h)⟩

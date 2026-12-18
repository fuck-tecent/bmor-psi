import Mathlib
import Conjectures.TriangleLogSaving.Z01c

open MeasureTheory Finset Conjectures.TriangleLogSaving.Z01cAux
namespace Taper
noncomputable section
private def W (d : ℝ) := 4 / (4 + d ^ 2)
private def U (d x : ℝ) := Complex.exp (Complex.I * (d:ℂ) * (x:ℂ))
private def power {n : ℕ} (γ : Fin n → ℝ) (t : ℝ) := ‖∑ i, U (γ i) t‖ ^ 2
private def coeff {n : ℕ} (γ : Fin n → ℝ) (x : ℝ) :=
  (∑ i, ∑ j, (W (γ i - γ j):ℂ) * U (γ i - γ j) (Real.log x)).re
private def term (s d x : ℝ) :=
  U d s * ((Real.exp (-2 * |x|):ℂ) * U d x)

private lemma ti (s d : ℝ) : Integrable (term s d) := by
  apply Integrable.const_mul
  apply integrable_exp_neg_two_abs.ofReal.mul_bdd (c := 1) (by unfold U; fun_prop)
  filter_upwards with x
  unfold U
  rw [show Complex.I * (d:ℂ) * (x:ℂ) = ((d*x:ℝ):ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma reprF {n : ℕ} (γ : Fin n → ℝ) (s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-2 * |x|) * power γ (s+x)) ∧
    (∫ x : ℝ, Real.exp (-2 * |x|) * power γ (s+x)) = coeff γ (Real.exp s) := by
  have hid : (fun x : ℝ => Real.exp (-2 * |x|) * power γ (s+x)) =
      fun x => ∑ i, ∑ j, (term s (γ i-γ j) x).re := by
    funext x
    have h := norm_sq_sum_exp n γ (fun _ => 1) (Real.exp s) x
    have he (d : ℝ) :
        U d (s+x) = U d s * U d x := by
      simp only [U, Complex.ofReal_add, mul_add, Complex.exp_add]
    dsimp only at h
    simp only [map_one, one_mul, Real.log_exp, mul_assoc (4:ℝ)] at h
    unfold power
    simp_rw [he]
    exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) h
  rw [hid]
  have hj (i : Fin n) := integrable_finset_sum_real univ
    (fun j x => (term s (γ i-γ j) x).re) (fun j _ => (ti s _).re)
  refine ⟨integrable_finsetSum _ (fun i _ => hj i), ?_⟩
  unfold coeff
  rw [integral_finsetSum _ (fun i _ => hj i), Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum_real univ (fun j x => (term s (γ i-γ j) x).re)
      (fun j _ => (ti s _).re), Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  refine (integral_re (ti s (γ i-γ j))).trans ?_
  change (∫ x, term s (γ i-γ j) x).re = _
  unfold term
  rw [integral_const_mul, Real.log_exp, mul_comm (U _ s)]
  unfold U W
  rw [integral_exp_neg_two_abs_mul_exp]
private lemma lower {n : ℕ} (γ : Fin n → ℝ) (s δ : ℝ) :
    Real.exp (-2 * |δ|) * coeff γ (Real.exp s) ≤ coeff γ (Real.exp (s+δ)) := by
  obtain ⟨hi,he⟩ := reprF γ s
  obtain ⟨hj,hf⟩ := reprF γ (s+δ)
  rw [← he, ← hf, ← integral_const_mul,
    ← integral_sub_right_eq_self (fun x : ℝ => Real.exp (-2 * |x|) * power γ (s+δ+x)) δ]
  apply integral_mono (hi.const_mul _) (hj.comp_sub_right δ)
  intro x
  dsimp only
  rw [show s + δ + (x - δ) = s+x by ring, ← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (by unfold power; positivity)
  exact Real.exp_le_exp.mpr (by linarith [abs_sub x δ])
end
end Taper

theorem Conjectures.TriangleLogSaving.Fa04 : (∀ (T : ℝ), 2 ≤ T → ∀ (n : ℕ) (γ : Fin n → ℝ),
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let Fcal : ℝ → ℝ := fun x =>
    (∑ i : Fin n, ∑ j : Fin n,
      (w (γ i - γ j) : ℂ) *
        Complex.exp (Complex.I * (((γ i - γ j : ℝ) : ℂ)) * Real.log x)).re
  let F : ℝ → ℝ := fun α =>
    (2 * Real.pi / (T * Real.log T)) * Fcal (Real.rpow T α)
  (∀ s δ : ℝ,
    Real.exp (-2 * |δ|) * Fcal (Real.exp s) ≤ Fcal (Real.exp (s + δ))) ∧
  (∀ α α₀ : ℝ, |α - α₀| ≤ 1 / Real.log T →
    Real.exp (-2) * F α₀ ≤ F α)) := by
  intro T hT n γ w Fcal F
  refine ⟨Taper.lower γ, ?_⟩
  intro α α₀ hα
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  let s := Real.log T * α₀
  let δ := Real.log T * (α - α₀)
  have hd : |δ| ≤ 1 := by
    unfold δ
    rw [abs_mul, abs_of_pos hl, mul_comm]
    exact (le_div_iff₀ hl).mp hα
  have hn : 0 ≤ Taper.coeff γ (Real.exp s) := by
    rw [← (Taper.reprF γ s).2]
    exact integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  unfold F
  have he (u : ℝ) : Real.rpow T u = Real.exp (Real.log T * u) := Real.rpow_def_of_pos ht u
  rw [he, he, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show Real.log T * α = s + δ by unfold s δ; ring]
  exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith : (-2:ℝ) ≤ -2*|δ|)) hn)
    (Taper.lower γ s δ)

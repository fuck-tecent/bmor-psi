import Mathlib
open MeasureTheory Finset
namespace ShiftCos
noncomputable section
private lemma integrableCos {K : ℝ → ℝ} (h : Integrable K) (u b : ℝ) :
    Integrable (fun x => Real.cos (u*(x+b))*K x) :=
  h.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun x => by simpa using Real.abs_cos_le_one (u*(x+b)))

private lemma shift {K : ℝ → ℝ} (h : Integrable K) (he : ∀ x, K (-x) = K x)
    (u b : ℝ) (hp : 0 ≤ (∫ a : ℝ, (K a:ℂ)*Complex.exp (Complex.I*(u:ℂ)*(a:ℂ))).re) :
    (∫ x : ℝ, Real.cos (u*(x+b))*K x) ≤ ∫ x : ℝ, Real.cos (u*(x+0))*K x := by
  have e (x : ℝ) : Complex.I*(u:ℂ)*(x:ℂ) = ((u*x : ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  have hi : Integrable (fun a : ℝ => (K a:ℂ)*Complex.exp (Complex.I*(u:ℂ)*(a:ℂ))) :=
    h.ofReal.mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun a => by rw [e, Complex.norm_exp_ofReal_mul_I])
  have hp' : 0 ≤ ∫ x : ℝ, Real.cos (u*(x+0))*K x := by
    refine hp.trans_eq ?_
    refine (integral_re hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    change ((K x:ℂ)*Complex.exp (Complex.I*(u:ℂ)*(x:ℂ))).re = _
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, add_zero, mul_comm]
  have hn := integral_neg_eq_self (fun x : ℝ => Real.cos (u*(x+b))*K x) volume
  have hi' := integrableCos h u (-b)
  have hid (x : ℝ) : Real.cos (u*(-x+b))*K (-x) = Real.cos (u*(x+ -b))*K x := by
    rw [he, show u*(-x+b) = -(u*(x+ -b)) by ring,Real.cos_neg]
  simp_rw [hid] at hn
  have hh : (∫ x : ℝ, Real.cos (u*(x+b))*K x) + (∫ x : ℝ, Real.cos (u*(x+ -b))*K x) =
      2*Real.cos (u*b)*(∫ x : ℝ, Real.cos (u*(x+0))*K x) := by
    rw [← integral_add (integrableCos h u b) hi', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [add_zero, mul_add, mul_neg, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  linarith only [hh, hn, mul_le_of_le_one_left hp' (Real.cos_le_one (u*b))]
end
end ShiftCos

theorem Conjectures.TriangleLogSaving.Fa02 : (∀ (T : ℝ), 2 ≤ T → ∀ (n : ℕ) (γ : Fin n → ℝ) (K : ℝ → ℝ),
  MeasureTheory.Integrable K MeasureTheory.volume →
  (∀ a : ℝ, K (-a) = K a) →
  (∀ u : ℝ,
    0 ≤ (∫ a : ℝ,
      (K a : ℂ) * Complex.exp (Complex.I * (u : ℂ) * (a : ℂ))).re) →
  let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
  let F : ℝ → ℝ := fun α =>
    (2 * Real.pi / (T * Real.log T)) *
      (∑ i : Fin n, ∑ j : Fin n,
        (w (γ i - γ j) : ℂ) *
          Complex.exp (Complex.I * ((α * (γ i - γ j) * Real.log T : ℝ) : ℂ))).re
  ∀ b : ℝ, (∫ α : ℝ, F α * K (α - b)) ≤ ∫ α : ℝ, F α * K α) := by
  intro T hT n γ K hK hEven hPos w F b
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  let u := fun i j => (γ i - γ j)*Real.log T
  have h (a : ℝ) : (∫ x : ℝ, F x*K (x-a)) =
      2 * Real.pi / (T * Real.log T) *
      ∑ i : Fin n, ∑ j : Fin n, w (γ i - γ j) *
        (∫ x : ℝ, Real.cos (u i j*(x+a))*K x) := by
    rw [← integral_add_right_eq_self (fun x : ℝ => F x*K (x-a)) a]
    have he (d x : ℝ) : Complex.I * ((x*d*Real.log T:ℝ):ℂ) =
        ((d*Real.log T*x:ℝ):ℂ)*Complex.I := by push_cast; ring
    simp only [F, add_sub_cancel_right, Complex.re_sum, Complex.re_ofReal_mul, he,
      Complex.exp_ofReal_mul_I_re, mul_assoc _ _ (K _), sum_mul]
    rw [integral_const_mul]
    congr 1
    have hi (i j : Fin n) := (ShiftCos.integrableCos hK (u i j) a).const_mul (w (γ i-γ j))
    have hi' (i : Fin n) := integrable_finsetSum univ (fun j _ => hi i j)
    rw [integral_finsetSum _ (fun i _ => hi' i)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact sum_congr rfl (fun j _ => integral_const_mul _ _)
  have h0 := h 0
  simp only [sub_zero] at h0
  rw [h b,h0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (ShiftCos.shift hK hEven (u i j) b (hPos _))
    (by unfold w; positivity)

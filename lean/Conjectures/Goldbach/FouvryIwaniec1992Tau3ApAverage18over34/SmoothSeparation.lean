import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyDefs

/-!
Finite Abel summation in the modulus. The vector of coefficients has bounded
variation in the reciprocal modulus; the bound on each constant vector is
summed over the whole dyadic interval even when only the first few terms are needed.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Abel

private lemma telescope {A : Type*} [AddCommGroup A] (f : ℕ → A)
    {l n : ℕ} (h : l ≤ n) :
    (∑ j ∈ Ico l n, (f j - f (j+1))) = f l - f n := by
  rw [sum_Ico_eq_sub _ h, sum_range_sub', sum_range_sub']
  abel

variable {T : Finset ℕ} {Q : ℕ} {R : ℕ → ℕ → ℂ} {B : ℝ}

/-- A normalized bound on constant coefficient vectors is homogeneous.
The extension by zero is used because the bound asks for all t. -/
private lemma constant_vector
    (h : ∀ β : ℕ → ℂ, (∀ t, ‖β t‖ ≤ 1) →
      (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ T, β t * R q t‖) ≤ B)
    (b : ℕ → ℂ) {K : ℝ} (hK : 0 < K) (hb : ∀ t ∈ T, ‖b t‖ ≤ K) :
    (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ T, b t * R q t‖) ≤ K * B := by
  let β : ℕ → ℂ := fun t => if t ∈ T then b t / K else 0
  have hβ : ∀ t, ‖β t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ T
    · simp only [β, ite_eq_left ht, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hK]
      exact (div_le_one hK).mpr (hb t ht)
    · simp [β, ht]
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h β hβ) hK.le)
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun q _ => ?_
  have he : (∑ t ∈ T, b t * R q t) = (K : ℂ) * ∑ t ∈ T, β t * R q t := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [← mul_assoc, show β t = b t / K from ite_eq_left ht, mul_div_cancel₀ _ hK']
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]

private lemma point_bound (F : ℕ → ℕ → ℂ) {q : ℕ} (hq : q ∈ Ioc (Q / 2) Q) :
    ‖∑ t ∈ T, F q t * R q t‖ ≤ ‖∑ t ∈ T, F (Q+1) t * R q t‖ +
      ∑ j ∈ Ioc (Q / 2) Q, ‖∑ t ∈ T, (F j t - F (j+1) t) * R q t‖ := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hq
  let g : ℕ → ℂ := fun j => ∑ t ∈ T, F j t * R q t
  have he : g q = g (Q+1) + ∑ j ∈ Ico q (Q+1), (g j - g (j+1)) := by
    rw [telescope g (by omega : q ≤ Q+1)]
    abel
  have hsub : Ico q (Q+1) ⊆ Ioc (Q / 2) Q := by
    intro j hj
    simp only [mem_Ico, mem_Ioc] at *
    omega
  change ‖g q‖ ≤ ‖g (Q+1)‖ + _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans_eq ?_
  simp only [g, sub_mul, sum_sub_distrib]

lemma reciprocal_le {q : ℕ} (hQ : 1 ≤ Q) (hq : Q / 2 < q) :
    (q : ℝ)⁻¹ ≤ 2 / Q := by
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hQ₀ : 0 < (Q : ℝ) := by exact_mod_cast hQ
  rw [inv_eq_one_div, div_le_div_iff₀ hq₀ hQ₀, one_mul]
  exact_mod_cast (show Q ≤ 2 * q by omega)

/-- A single uniform packet estimate controls the moving coefficients. -/
theorem separate (hQ : 1 ≤ Q) (hB : 0 ≤ B)
    (h : ∀ β : ℕ → ℂ, (∀ t, ‖β t‖ ≤ 1) →
      (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ T, β t * R q t‖) ≤ B)
    (F : ℕ → ℕ → ℂ) {A : ℝ} (hA : 0 < A)
    (hend : ∀ t ∈ T, ‖F (Q+1) t‖ ≤ A * ((Q+1 : ℕ) : ℝ)⁻¹)
    (hdiff : ∀ j ∈ Ioc (Q / 2) Q, ∀ t ∈ T,
      ‖F j t - F (j+1) t‖ ≤ A * ((j : ℝ)⁻¹ - ((j+1 : ℕ) : ℝ)⁻¹)) :
    (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ T, F q t * R q t‖) ≤ A * (2 / Q) * B := by
  let r : ℕ → ℝ := fun j => (j : ℝ)⁻¹
  have he : (∑ j ∈ Ioc (Q / 2) Q, (r j - r (j+1))) =
      r (Q / 2 + 1) - r (Q+1) := by
    rw [show Ioc (Q / 2) Q = Ico (Q / 2 + 1) (Q+1) by
      ext j; simp only [mem_Ioc, mem_Ico]; omega]
    exact telescope r (by omega)
  refine (sum_le_sum (fun q hq => point_bound (T := T) (R := R) F hq)).trans ?_
  rw [sum_add_distrib, sum_comm (s := Ioc (Q / 2) Q) (t := Ioc (Q / 2) Q)]
  calc
    _ ≤ A * r (Q+1) * B +
        ∑ j ∈ Ioc (Q / 2) Q, A * (r j - r (j+1)) * B := by
      refine add_le_add (constant_vector h (F (Q+1)) (by unfold r; positivity) hend) ?_
      refine sum_le_sum fun j hj => constant_vector h (fun t => F j t - F (j+1) t) ?_ (hdiff j hj)
      have hj₀ : 0 < (j : ℝ) :=
        Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)
      exact mul_pos hA (sub_pos.mpr (inv_strictAnti₀ hj₀ (by push_cast; linarith)))
    _ = A * r (Q / 2 + 1) * B := by
      rw [← sum_mul, ← mul_sum, he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (reciprocal_le hQ (Nat.lt_succ_self _)) hA.le) hB

end Dwork.Tau.Mean.Abel

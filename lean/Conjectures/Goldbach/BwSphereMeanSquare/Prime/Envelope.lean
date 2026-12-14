import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Base

namespace SpBWA
open SpBW Finset MeasureTheory
private theorem term_bound (x y : ℂ) : 2 * ‖x * y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_mul]
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

private theorem prod_bound (I : Finset ℕ) (f g : ℕ → ℂ) :
    2 * ‖∑ n ∈ I, f n * g n‖ ≤ (∑ n ∈ I, ‖f n‖ ^ 2) + ∑ n ∈ I, ‖g n‖ ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun n _ => term_bound _ _

private theorem model_bound (I : Finset ℕ) (f g : ℕ → ℕ → ℂ) :
    2 * ‖∑ q ∈ I, ((c q ^ 2 : ℝ) : ℂ) * ∑ n ∈ R q, f q n * g q n‖ ≤
    (∑ q ∈ I, c q ^ 2 * ∑ n ∈ R q, ‖f q n‖ ^ 2) + ∑ q ∈ I, c q ^ 2 * ∑ n ∈ R q, ‖g q n‖ ^ 2 := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (prod_bound _ _ _) (sq_nonneg _)

theorem envelope (H : ℝ) (h : 0 < H) (I J : Finset ℕ) (x : ℝ) :
    ‖(H:ℂ)⁻¹ * (P I x * P J x - M H I J x)‖ ≤ (A H I x + A H J x)/2 := by
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,A,A,
    ← mul_add,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := model_bound (Icc 1 (Q H)) (fun q a => V I (x - (a:ℝ)/q)) (fun q a => V J (x - (a:ℝ)/q))
  apply (norm_sub_le _ _).trans
  unfold M
  linarith only [term_bound (P I x) (P J x), hm]

theorem contA (H : ℝ) (I : Finset ℕ) : Continuous (A H I) := by
  unfold A P V e
  fun_prop

theorem average (H : ℝ) (I J : Finset ℕ) (d : ℤ) (Y Z : ℝ) (h : Y ≤ Z)
    (hi : ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x => (A H I x : ℂ) * e (-(d : ℝ) * x))‖ ≤ Y)
    (hj : ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x => (A H J x : ℂ) * e (-(d : ℝ) * x))‖ ≤ Y) :
    ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x => (((A H I x + A H J x)/2 : ℝ) : ℂ) * e (-(d : ℝ) * x))‖ ≤ Z := by
  let f := fun (S : Finset ℕ) (x : ℝ) => (A H S x : ℂ) * e (-(d:ℝ)*x)
  have eq : (fun x => (((A H I x + A H J x)/2 : ℝ) : ℂ) * e (-(d : ℝ) * x)) =
      (fun x => (f I x + f J x) / 2) := by
    funext x
    dsimp only [f]
    push_cast
    ring
  have hf (S : Finset ℕ) : IntegrableOn (f S) (Set.Icc 0 1) := by
    have hA := contA H S
    have hf : Continuous (f S) := by unfold f e; fun_prop
    exact hf.integrableOn_Icc
  rw [eq,integral_div,integral_add (hf I) (hf J),norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (norm_add_le _ _).trans ((add_le_add hi hj).trans (by linarith))
end SpBWA

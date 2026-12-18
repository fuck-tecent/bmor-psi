import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace K032Aux

private lemma abs_min_sub_min_le (x y t : ℝ) : |min x t - min y t| ≤ |x - y| := by
  rcases le_total x t with hxt | htx <;> rcases le_total y t with hyt | hty
  · rw [min_eq_left hxt, min_eq_left hyt]
  · rw [min_eq_left hxt, min_eq_right hty, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right htx, min_eq_left hyt, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right htx, min_eq_right hty, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_one_sub_le (x y : ℝ) :
    |min x (1 - x) - min y (1 - y)| ≤ |x - y| := by
  rcases le_total x (1 - x) with hx | hx <;> rcases le_total y (1 - y) with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy]
    rw [abs_le]
    have hxy : x - y ≤ |x - y| := le_abs_self _
    have hyx : y - x ≤ |x - y| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
    constructor <;> linarith
  · rw [min_eq_right hx, min_eq_left hy]
    rw [abs_le]
    have hxy : x - y ≤ |x - y| := le_abs_self _
    have hyx : y - x ≤ |x - y| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
    constructor <;> linarith
  · rw [min_eq_right hx, min_eq_right hy]
    have heq : 1 - x - (1 - y) = -(x - y) := by ring
    rw [heq, abs_neg]

end K032Aux

theorem Conjectures.TriangleLogSaving.K032 : (∀ (m : ℕ) (η t : ℝ) (P : Fin m → Fin m → ℂ) (ρ : Fin m → ℝ) (f : Fin m → ℂ),
  0 ≤ η → η ≤ 1 → 0 ≤ t →
  (∀ a : Fin m, 0 ≤ ρ a ∧ ρ a ≤ η) →
  (∀ a : Fin m, (∑ b : Fin m, ‖P a b‖ ^ 2) = η) →
  (∀ a b : Fin m, ‖P a b‖ = ‖P b a‖) →
  (∀ a : Fin m, ‖f a‖ = 1) →
  let d : Fin m → ℝ := fun a => if η = 0 then 0 else Real.sqrt (ρ a / η)
  let VP : ℝ := (∑ _a : Fin m, η) -
    (∑ a : Fin m, ∑ b : Fin m, f a * starRingEnd ℂ (f b) * ((‖P a b‖ ^ 2 : ℝ) : ℂ)).re
  let VK : ℝ := (∑ a : Fin m, ρ a) -
    (∑ a : Fin m, ∑ b : Fin m,
      f a * starRingEnd ℂ (f b) * (((d a ^ 2 * d b ^ 2 * ‖P a b‖ ^ 2 : ℝ) : ℂ))).re
  |VK - VP| ≤ 3 * ∑ a : Fin m, (η - ρ a) ∧
  |(∑ _a : Fin m, min (min η (1 - η)) t) - (∑ a : Fin m, min (min (ρ a) (1 - ρ a)) t)|
    ≤ ∑ a : Fin m, (η - ρ a)) := by
  intro m η t P ρ f hη0 _hη1 _ht hρ hPsum hPsym hf d VP VK
  constructor
  · by_cases hηz : η = 0
    · subst hηz
      have hρ0 : ∀ a : Fin m, ρ a = 0 := fun a => le_antisymm (hρ a).2 (hρ a).1
      have hP0 : ∀ a b : Fin m, ‖P a b‖ ^ 2 = 0 := by
        intro a b
        have hle : ‖P a b‖ ^ 2 ≤ ∑ c : Fin m, ‖P a c‖ ^ 2 :=
          Finset.single_le_sum (f := fun c : Fin m => ‖P a c‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        rw [hPsum a] at hle
        exact le_antisymm hle (sq_nonneg _)
      have hVP0 : VP = 0 := by
        dsimp only [VP]
        simp_rw [hP0, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, Complex.zero_re, sub_zero]
      have hVK0 : VK = 0 := by
        dsimp only [VK]
        simp_rw [hρ0, hP0, mul_zero, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
          Complex.zero_re, sub_zero]
      rw [hVP0, hVK0, sub_self, abs_zero]
      simp_rw [hρ0, sub_zero, Finset.sum_const_zero, mul_zero]
      exact le_rfl
    · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hηz)
      have hd_sq : ∀ a : Fin m, d a ^ 2 = ρ a / η := by
        intro a
        dsimp only [d]
        simp only [hηz, ↓reduceIte]
        exact Real.sq_sqrt (div_nonneg (hρ a).1 hη_pos.le)
      have hd_le1 : ∀ a : Fin m, d a ^ 2 ≤ 1 := by
        intro a; rw [hd_sq a, div_le_one hη_pos]; exact (hρ a).2
      have hdiff_eq : VK - VP =
          -(∑ a : Fin m, (η - ρ a)) +
          (∑ a : Fin m, ∑ b : Fin m,
            f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)).re := by
        dsimp only [VK, VP]
        have h1 : (∑ a : Fin m, ρ a) - (∑ _a : Fin m, η) = -(∑ a : Fin m, (η - ρ a)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        have h2 :
            (∑ a : Fin m, ∑ b : Fin m, f a * starRingEnd ℂ (f b) * ((‖P a b‖ ^ 2 : ℝ) : ℂ)).re -
            (∑ a : Fin m, ∑ b : Fin m,
              f a * starRingEnd ℂ (f b) * (((d a ^ 2 * d b ^ 2 * ‖P a b‖ ^ 2 : ℝ) : ℂ))).re =
            (∑ a : Fin m, ∑ b : Fin m,
              f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)).re := by
          rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          push_cast; ring
        linarith
      rw [hdiff_eq]
      have htri := abs_add_le (-(∑ a : Fin m, (η - ρ a)))
        (∑ a : Fin m, ∑ b : Fin m,
          f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)).re
      have hsum_nn : 0 ≤ ∑ a : Fin m, (η - ρ a) :=
        Finset.sum_nonneg fun a _ => by linarith [(hρ a).2]
      rw [abs_neg, abs_of_nonneg hsum_nn] at htri
      have hre_le :
          |(∑ a : Fin m, ∑ b : Fin m,
            f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)).re|
          ≤ 2 * ∑ a : Fin m, (η - ρ a) := by
        have h1 : |(∑ a : Fin m, ∑ b : Fin m,
            f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)).re| ≤
            ‖∑ a : Fin m, ∑ b : Fin m,
              f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)‖ :=
          Complex.abs_re_le_norm _
        have h2 : ‖∑ a : Fin m, ∑ b : Fin m,
              f a * starRingEnd ℂ (f b) * (((1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 : ℝ) : ℂ)‖ ≤
            ∑ a : Fin m, ∑ b : Fin m,
              ((1 - d a ^ 2) + (1 - d b ^ 2)) * ‖P a b‖ ^ 2 := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [norm_mul, norm_mul, hf a, Complex.norm_conj, hf b, one_mul, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have hcoef_nn : 0 ≤ (1 - d a ^ 2 * d b ^ 2) * ‖P a b‖ ^ 2 := by
            have hprod : d a ^ 2 * d b ^ 2 ≤ 1 := by
              nlinarith [hd_le1 a, hd_le1 b, sq_nonneg (d a), sq_nonneg (d b)]
            exact mul_nonneg (by linarith) (sq_nonneg _)
          rw [abs_of_nonneg hcoef_nn]
          have hcoef_le : 1 - d a ^ 2 * d b ^ 2 ≤ (1 - d a ^ 2) + (1 - d b ^ 2) := by
            nlinarith [sq_nonneg (d a), hd_le1 a, hd_le1 b]
          exact mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
        have h3 : (∑ a : Fin m, ∑ b : Fin m, ((1 - d a ^ 2) + (1 - d b ^ 2)) * ‖P a b‖ ^ 2) =
            2 * ∑ a : Fin m, (η - ρ a) := by
          have hrew : ∀ a b : Fin m,
              ((1 - d a ^ 2) + (1 - d b ^ 2)) * ‖P a b‖ ^ 2 =
                (1 - d a ^ 2) * ‖P a b‖ ^ 2 + (1 - d b ^ 2) * ‖P a b‖ ^ 2 := fun a b => by ring
          simp_rw [hrew, Finset.sum_add_distrib]
          have hA : (∑ a : Fin m, ∑ b : Fin m, (1 - d a ^ 2) * ‖P a b‖ ^ 2) =
              ∑ a : Fin m, (η - ρ a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, hPsum a, hd_sq a]
            field_simp [hη_pos.ne']
          have hB : (∑ a : Fin m, ∑ b : Fin m, (1 - d b ^ 2) * ‖P a b‖ ^ 2) =
              ∑ b : Fin m, (η - ρ b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hsym : (∑ a : Fin m, (1 - d b ^ 2) * ‖P a b‖ ^ 2) =
                (1 - d b ^ 2) * ∑ a : Fin m, ‖P b a‖ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by rw [hPsym a b]
            rw [hsym, hPsum b, hd_sq b]
            field_simp [hη_pos.ne']
          rw [hA, hB]; ring
        linarith
      linarith
  · rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
    have h1 := K032Aux.abs_min_sub_min_le (min η (1 - η)) (min (ρ a) (1 - ρ a)) t
    have h2 := K032Aux.abs_min_one_sub_le η (ρ a)
    have h3 : |η - ρ a| = η - ρ a := abs_of_nonneg (by linarith [(hρ a).2])
    linarith

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

open Finset Polynomial

namespace MX6Triangle

noncomputable def S (a : ℕ → ℝ) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j

noncomputable def P (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)

noncomputable def F (a : ℕ → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Icc 1 N, C (a i) * X^i

noncomputable def T (a : ℕ → ℝ) (N : ℕ) : Polynomial ℝ :=
  -∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
    C (a i * a j) * ∑ k ∈ range (i+j), X^k

lemma sum_min (f : ℕ → ℝ) (N t : ℕ) :
    (∑ i ∈ Icc 1 (min N t), f i) = ∑ i ∈ Icc 1 N, if i ≤ t then f i else 0 := by
  classical
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc, le_min_iff]
  tauto

theorem S_pairs (a : ℕ → ℝ) (N t : ℕ) :
    S a N t = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      if i+j ≤ t then a i*a j else 0 := by
  classical
  unfold S
  rw [sum_min]
  apply sum_congr rfl
  intro i hi
  rw [sum_min]
  by_cases hit : i ≤ t
  · simp only [hit, ite_true, mul_sum, mul_ite, mul_zero]
    apply sum_congr rfl
    intro j hj
    have he : j ≤ t-i ↔ i+j ≤ t := by omega
    simp only [he]
  · simp only [hit, ite_false]
    symm
    apply sum_eq_zero
    intro j hj
    rw [if_neg (by omega)]

theorem S_zero_of_ge (a : ℕ → ℝ) (N t : ℕ)
    (ha : ∑ i ∈ Icc 1 N, a i = 0) (ht : 2*N ≤ t) : S a N t = 0 := by
  rw [S_pairs]
  have he : (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      if i+j ≤ t then a i*a j else 0) =
      ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, a i*a j := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [if_pos (by obtain ⟨_,hi⟩ := mem_Icc.mp hi; obtain ⟨_,hj⟩ := mem_Icc.mp hj; omega)]
  rw [he]
  simp_rw [← mul_sum, ha, mul_zero]
  simp

theorem coeff_T (a : ℕ → ℝ) (N t : ℕ)
    (ha : ∑ i ∈ Icc 1 N, a i = 0) : (T a N).coeff t = S a N t := by
  classical
  have hgeom (m : ℕ) : (∑ k ∈ range m, (X : Polynomial ℝ)^k).coeff t =
      if t < m then 1 else 0 := by
    simp [finsetSum_coeff, coeff_X_pow, eq_comm]
  have hc : (T a N).coeff t =
      -∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if t < i+j then a i*a j else 0 := by
    simp only [T, coeff_neg, finsetSum_coeff, coeff_C_mul, hgeom,
      mul_ite, mul_one, mul_zero]
  have hz : (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, a i*a j) = 0 := by
    simp_rw [← mul_sum, ha, mul_zero]
    simp
  rw [hc, S_pairs]
  have hh : (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if t < i+j then a i*a j else 0) +
      (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if i+j ≤ t then a i*a j else 0) = 0 := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    convert hz using 1
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases h : t < i+j <;> simp [h, show i+j ≤ t ↔ ¬t < i+j by omega]
  linarith

theorem mul_T (a : ℕ → ℝ) (N : ℕ)
    (ha : ∑ i ∈ Icc 1 N, a i = 0) : (1-X)*T a N = (F a N)^2 := by
  classical
  have hterm (i j : ℕ) :
      (1-X) * (-(C (a i*a j) * ∑ k ∈ range (i+j), (X : Polynomial ℝ)^k)) =
      C (a i*a j) * (X^(i+j)-1) := by
    calc
      _ = C (a i*a j) * ((X-1) * ∑ k ∈ range (i+j), X^k) := by ring
      _ = _ := by rw [mul_geom_sum]
  have hz : (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, C (a i*a j) : Polynomial ℝ) = 0 := by
    simp_rw [← map_sum (C : ℝ →+* Polynomial ℝ), ← mul_sum, ha, mul_zero]
    simp
  have ht : (1-X)*T a N = ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
      C (a i*a j)*(X^(i+j)-1) := by
    unfold T
    rw [← sum_neg_distrib]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_neg_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    exact hterm i j
  rw [ht]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [hz, sub_zero]
  unfold F
  rw [pow_two]
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [map_mul, pow_add]
  ring

theorem P_nonneg (a : ℕ → ℝ) (N : ℕ) : 0 ≤ P a N :=
  (abs_nonneg (S a N 0)).trans
    (Finset.le_sup' (fun t => |S a N t|) (by simp : 0 ∈ range (2*N+1)))

theorem coeff_bound (a : ℕ → ℝ) (N : ℕ)
    (ha : ∑ i ∈ Icc 1 N, a i = 0) (t : ℕ) : ‖(T a N).coeff t‖ ≤ P a N := by
  rw [coeff_T a N t ha, Real.norm_eq_abs]
  by_cases ht : t < 2*N+1
  · exact Finset.le_sup' (fun t => |S a N t|) (mem_range.mpr ht)
  · rw [S_zero_of_ge a N t ha (by omega), abs_zero]
    exact P_nonneg a N

noncomputable def FC (a : ℕ → ℝ) (N : ℕ) : Polynomial ℂ :=
  (F a N).map Complex.ofRealHom

noncomputable def TC (a : ℕ → ℝ) (N : ℕ) : Polynomial ℂ :=
  (T a N).map Complex.ofRealHom

theorem FC_eq (a : ℕ → ℝ) (N : ℕ) :
    FC a N = ∑ i ∈ Icc 1 N, C (a i : ℂ)*X^i := by
  unfold FC F
  change (Polynomial.mapRingHom Complex.ofRealHom) _ = _
  rw [map_sum]
  simp

theorem mul_TC (a : ℕ → ℝ) (N : ℕ) (ha : ∑ i ∈ Icc 1 N, a i = 0) :
    (1-X)*TC a N = (FC a N)^2 := by
  have h := congrArg (Polynomial.map Complex.ofRealHom) (mul_T a N ha)
  simpa [TC, FC] using h

theorem coeff_TC (a : ℕ → ℝ) (N t : ℕ) (ha : ∑ i ∈ Icc 1 N, a i = 0) :
    (TC a N).coeff t = (S a N t : ℂ) := by
  simp [TC, coeff_T a N t ha]

theorem coeff_bound_TC (a : ℕ → ℝ) (N : ℕ)
    (ha : ∑ i ∈ Icc 1 N, a i = 0) (t : ℕ) : ‖(TC a N).coeff t‖ ≤ P a N := by
  simpa [TC] using coeff_bound a N ha t

theorem coeff_TC_zero (a : ℕ → ℝ) (N t : ℕ)
    (ha : ∑ i ∈ Icc 1 N, a i = 0) (ht : 2*N ≤ t) : (TC a N).coeff t = 0 := by
  rw [coeff_TC a N t ha, S_zero_of_ge a N t ha ht]
  rfl


end MX6Triangle

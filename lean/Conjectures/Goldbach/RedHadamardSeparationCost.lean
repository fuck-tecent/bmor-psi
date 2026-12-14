import Mathlib

open scoped ComplexConjugate
open Finset

namespace Conjectures.Goldbach.RedHadamardSeparationCost_aux

lemma cs {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i, u i * conj (v i)‖ ≤ Real.sqrt (∑ i, ‖u i‖^2) * Real.sqrt (∑ i, ‖v i‖^2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma coord {n : ℕ} (u : Fin n → ℂ) (h : ∀ i, ‖u i‖ ≤ 1) :
    (∑ i, ‖u i‖^2) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ)^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

variable {n : ℕ} (W : Fin n → Fin n → ℂ)
  (hw : ∀ i j, (∑ k, W i k * star (W j k)) = if i=j then (n:ℂ) else 0)

include hw in
lemma energy (b : Fin n → ℂ) :
    (∑ j, ‖∑ i, W i j * conj (b i)‖^2) = (n : ℝ) * ∑ i, ‖b i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj, map_sum, map_mul, starRingEnd_self_apply]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ l, (∑ j, W l j * star (W i j)) * (b i * conj (b l)) := by
      simp only [sum_mul, Complex.star_def]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [hw, ite_mul, zero_mul]; simp

include hw in
lemma mass : (∑ p : Fin n × Fin n, W p.1 p.2 * conj (W p.1 p.2)) = (n:ℂ)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [Complex.star_def] at hw
  simp [hw, pow_two]

include hw in
lemma rank (b d : Fin n → ℂ) (hb : ∀ i, ‖b i‖ ≤ 1) (hd : ∀ j, ‖d j‖ ≤ 1)
    (a : ℂ) :
    ‖∑ p : Fin n × Fin n, W p.1 p.2 * conj (a * b p.1 * d p.2)‖ ≤
      ‖a‖ * ((n:ℝ) * Real.sqrt n) := by
  have h : (∑ j, ‖∑ i, W i j * conj (b i)‖^2) ≤ (n:ℝ)^2 := by
    rw [energy W hw, sq]
    exact mul_le_mul_of_nonneg_left (coord b hb) (by positivity)
  rw [Fintype.sum_prod_type, sum_comm]
  have e : (∑ j, ∑ i, W i j * conj (a * b i * d j)) =
      conj a * ∑ j, (∑ i, W i j * conj (b i)) * conj (d j) := by
    simp only [map_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [e, norm_mul, Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (cs (fun j => ∑ i, W i j * conj (b i)) d).trans ?_
  exact mul_le_mul ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity)))
    (Real.sqrt_le_sqrt (coord d hd)) (by positivity) (by positivity)

end Conjectures.Goldbach.RedHadamardSeparationCost_aux

open Conjectures.Goldbach.RedHadamardSeparationCost_aux

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.RedHadamardSeparationCost : (by
  classical
  exact
    ∀ n r : ℕ, 0 < n → ∀ W : Fin n → Fin n → ℂ,
      (∀ i j, (∑ k, W i k * star (W j k)) = if i=j then (n:ℂ) else 0) →
      ∀ b d : Fin r → Fin n → ℂ, (∀ k i, ‖b k i‖ ≤ 1) → (∀ k j, ‖d k j‖ ≤ 1) →
      ∀ a : Fin r → ℂ, ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      (∑ i, ∑ j, ‖W i j - ∑ k, a k * b k i * d k j‖^2) ≤ ε^2 * (n:ℝ)^2 →
      (1-ε)*Real.sqrt n ≤ ∑ k, ‖a k‖) := by
  classical
  intro n r hn W hw b d hb hd a ε he _ herr
  let U : Fin n × Fin n → ℂ := fun p => W p.1 p.2
  let A : Fin r → Fin n × Fin n → ℂ := fun k p => a k * b k p.1 * d k p.2
  let E : Fin n × Fin n → ℂ := fun p => U p - ∑ k, A k p
  have hu : (∑ p, ‖U p‖^2) = (n:ℝ)^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.sq_norm, ← Complex.mul_conj]
    exact mass W hw
  have he' : (∑ p, ‖E p‖^2) ≤ (ε * n)^2 := by
    rw [Fintype.sum_prod_type, mul_pow]
    exact herr
  have hres : ‖∑ p, U p * conj (E p)‖ ≤ (n:ℝ) * (ε * n) := by
    refine (cs U E).trans ?_
    rw [hu, Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt he').trans_eq
      (Real.sqrt_sq (by positivity))) (by positivity)
  have hsum : ‖∑ k, ∑ p, U p * conj (A k p)‖ ≤
      (∑ k, ‖a k‖) * ((n:ℝ) * Real.sqrt n) := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun k _ => rank W hw (b k) (d k) (hb k) (hd k) (a k)
  have eq : (n:ℂ)^2 = (∑ p, U p * conj (E p)) + ∑ k, ∑ p, U p * conj (A k p) := by
    rw [← mass W hw, sum_comm (γ := Fin r), ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp only [E, map_sub, map_sum, mul_sub, mul_sum, sub_add_cancel]
    rfl
  have key : (n:ℝ)^2 ≤ (n:ℝ) * (ε*n) + (∑ k, ‖a k‖) * ((n:ℝ) * Real.sqrt n) := by
    have h := (norm_add_le _ _).trans (add_le_add hres hsum)
    rw [← eq] at h
    simpa using h
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) * Real.sqrt n by positivity)
  calc
    _ = (n:ℝ)^2 - (n:ℝ) * (ε*n) := by
      have h := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
      linear_combination ((1-ε) * (n:ℝ)) * h
    _ ≤ _ := by linarith only [key]

import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

open Finset
open scoped Classical ComplexConjugate

noncomputable section
namespace KcNpcShift

def diffChild (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  A.filter (fun x => x + h ∈ A)

def phaseDiff (f : ℕ → ℝ) (h x : ℕ) : ℝ := f (x + h) - f x

def phaseWave (E : ℝ → ℂ) (A : Finset ℕ) (f : ℕ → ℝ) : ℂ :=
  ∑ x ∈ A, E (f x)

theorem eK_zero : KcNpc.eK 0 = 1 := by
  simpa using KcNpc.parseval_eK_int (0 : ℤ)

theorem eK_sub (x y : ℝ) :
    KcNpc.eK (x - y) = KcNpc.eK x * conj (KcNpc.eK y) := by
  calc
    _ = KcNpc.eK (x - y) * (KcNpc.eK y * conj (KcNpc.eK y)) := by
      rw [KcNpc.parseval_eK_conj, mul_one]
    _ = (KcNpc.eK (x - y) * KcNpc.eK y) * conj (KcNpc.eK y) := by ring
    _ = KcNpc.eK x * conj (KcNpc.eK y) := by
      rw [← KcNpc.parseval_eK_add, sub_add_cancel]

theorem linear_twist_difference (P : ℕ → ℝ) (ξ : ℝ) (h n : ℕ) :
    phaseDiff (fun j => P j + ξ * (j : ℝ)) h n =
      phaseDiff P h n + ξ * (h : ℝ) := by
  unfold phaseDiff
  push_cast
  ring

theorem linear_twist_correlation (P : ℕ → ℝ) (ξ : ℝ)
    (A : Finset ℕ) (h : ℕ) :
    phaseWave KcNpc.eK A (phaseDiff (fun j => P j + ξ * (j : ℝ)) h) =
      phaseWave KcNpc.eK A (phaseDiff P h) * KcNpc.eK (ξ * (h : ℝ)) := by
  unfold phaseWave
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [linear_twist_difference, KcNpc.parseval_eK_add]

theorem norm_linear_twist_correlation (P : ℕ → ℝ) (ξ : ℝ)
    (A : Finset ℕ) (h : ℕ) :
    ‖phaseWave KcNpc.eK A (phaseDiff (fun j => P j + ξ * (j : ℝ)) h)‖ =
      ‖phaseWave KcNpc.eK A (phaseDiff P h)‖ := by
  rw [linear_twist_correlation, norm_mul, KcNpc.parseval_norm_eK, mul_one]

lemma positive_difference_reindex (A : Finset ℕ) (M : ℕ)
    (hA : ∀ x ∈ A, x ≤ M) (W : ℕ → ℕ → ℝ) :
    (∑ x ∈ A, ∑ y ∈ A, if x < y then W x y else 0) =
      ∑ h ∈ Icc 1 M, ∑ x ∈ diffChild A h, W x (x+h) := by
  classical
  have row (x : ℕ) :
      (∑ y ∈ A, if x < y then W x y else 0) =
      ∑ h ∈ Icc 1 M, if x+h ∈ A then W x (x+h) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij (fun y _ => y-x) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyA,hxy⟩ := mem_filter.mp hy
      have hyM := hA y hyA
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rwa [show x+(y-x)=y by omega]
    · intro y hy z hz he
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      omega
    · intro h hh
      obtain ⟨hhI,hhA⟩ := mem_filter.mp hh
      have hh1 := (mem_Icc.mp hhI).1
      exact ⟨x+h,mem_filter.mpr ⟨hhA,by omega⟩,by omega⟩
    · intro y hy
      have hy' := (mem_filter.mp hy).2
      rw [show x+(y-x)=y by omega]
  calc
    _ = ∑ x ∈ A, ∑ h ∈ Icc 1 M,
        if x+h ∈ A then W x (x+h) else 0 :=
      sum_congr rfl (fun x _ => row x)
    _ = ∑ h ∈ Icc 1 M, ∑ x ∈ A,
        if x+h ∈ A then W x (x+h) else 0 := sum_comm
    _ = _ := by simp only [diffChild,sum_filter]

lemma phase_square_expand (E : ℝ → ℂ)
    (hzero : E 0 = 1)
    (hsub : ∀ a b : ℝ, E (a-b) = E a * conj (E b))
    (A : Finset ℕ) (M : ℕ) (f : ℕ → ℝ)
    (hA : ∀ x ∈ A, x ≤ M) :
    ‖phaseWave E A f‖^2 = (A.card : ℝ) +
      2 * ∑ h ∈ Icc 1 M, (phaseWave E (diffChild A h) (phaseDiff f h)).re := by
  classical
  let W : ℕ → ℕ → ℝ := fun x y => (E (f y - f x)).re
  have symmW (x y : ℕ) : W x y = W y x := by
    simp only [W,hsub,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have pair :
      ‖phaseWave E A f‖^2 = ∑ x ∈ A, ∑ y ∈ A, W x y := by
    calc
      _ = (conj (phaseWave E A f) * phaseWave E A f).re := by
        rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      _ = _ := by
        unfold phaseWave
        rw [map_sum,sum_mul,Complex.re_sum]
        refine sum_congr rfl ?_
        intro x _
        rw [mul_sum,Complex.re_sum]
        refine sum_congr rfl ?_
        intro y _
        dsimp only [W]
        rw [hsub,mul_comm]
  have splitW (x y : ℕ) :
      W x y = (if x = y then (1:ℝ) else 0) +
        (if x < y then W x y else 0) +
        (if y < x then W y x else 0) := by
    by_cases h : x = y
    · subst y
      simp [W,hzero]
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [h,hl,not_lt.mpr hl.le]
    · simpa [h,hl,not_lt.mpr hl.le] using symmW x y
  have diag :
      (∑ x ∈ A, ∑ y ∈ A, if x = y then (1:ℝ) else 0) =
        (A.card : ℝ) := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := by
        refine sum_congr rfl ?_
        intro x hx
        simp [hx]
      _ = _ := by simp
  have swap :
      (∑ x ∈ A, ∑ y ∈ A, if y < x then W y x else 0) =
      ∑ x ∈ A, ∑ y ∈ A, if x < y then W x y else 0 :=
    sum_comm
  calc
    _ = ∑ x ∈ A, ∑ y ∈ A,
        ((if x=y then (1:ℝ) else 0) +
         (if x<y then W x y else 0) +
         (if y<x then W y x else 0)) := by
      rw [pair]
      exact sum_congr rfl
        (fun x _ => sum_congr rfl (fun y _ => splitW x y))
    _ = _ := by
      simp only [sum_add_distrib]
      rw [diag,swap,positive_difference_reindex A M hA W,two_mul]
      simp only [phaseWave,Complex.re_sum,phaseDiff,W]
      ring

theorem norm_sq_le_differences (A : Finset ℕ) (M : ℕ) (P : ℕ → ℝ)
    (hA : ∀ x ∈ A, x ≤ M) :
    ‖phaseWave KcNpc.eK A P‖ ^ 2 ≤ (A.card : ℝ) +
      2 * ∑ h ∈ Icc 1 M, ‖phaseWave KcNpc.eK (diffChild A h) (phaseDiff P h)‖ := by
  rw [phase_square_expand KcNpc.eK eK_zero eK_sub A M P hA]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Finset.sum_le_sum
  intro h hh
  exact Complex.re_le_norm _

theorem norm_sq_linear_twist_le_differences (A : Finset ℕ) (M : ℕ)
    (P : ℕ → ℝ) (ξ : ℝ) (hA : ∀ x ∈ A, x ≤ M) :
    ‖phaseWave KcNpc.eK A (fun j => P j + ξ * (j : ℝ))‖ ^ 2 ≤ (A.card : ℝ) +
      2 * ∑ h ∈ Icc 1 M, ‖phaseWave KcNpc.eK (diffChild A h) (phaseDiff P h)‖ := by
  have ht := norm_sq_le_differences A M (fun j => P j + ξ * (j : ℝ)) hA
  simpa only [norm_linear_twist_correlation] using ht

end KcNpcShift

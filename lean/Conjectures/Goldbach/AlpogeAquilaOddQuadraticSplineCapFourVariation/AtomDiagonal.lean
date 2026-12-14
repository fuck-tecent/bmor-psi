import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.VectorGram
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace KernelCert

def atomZ (z : ℤ) : ℤ := if 0 ≤ z ∧ z ≤ 1024 then atomDiff z.toNat else 0

theorem diagonal_row (k : ℤ) : diagonal k = ∑ i ∈ Finset.range 1025, atomDiff i*atomZ (i+k) := by
  unfold diagonal
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ (i:ℤ)+k ∧ (i:ℤ)+k ≤ 1024
  · let j := ((i:ℤ)+k).toNat
    have he : (j:ℤ) = i+k := Int.toNat_of_nonneg h.1
    have hj : j ∈ Finset.range 1025 := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [atomZ,h,show (j:ℤ)-i=k by omega,j]
    · intro p _ hp
      apply if_neg
      omega
  · rw [Finset.sum_eq_zero,atomZ,if_neg h,mul_zero]
    intro j hj
    apply if_neg
    obtain hh := Finset.mem_range.mp hj
    omega

theorem diagonal_neg (k : ℤ) : diagonal (-k) = diagonal k := by
  unfold diagonal
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (j:ℤ)-i=k
  · simp [h,show (i:ℤ)-j = -k by omega,mul_comm]
  · simp [h,show (i:ℤ)-j ≠ -k by omega]

def natAcc (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => natAcc f n+f n

theorem natAcc_sum (f : ℕ → ℤ) (n : ℕ) : natAcc f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natAcc]
  | succ n ih => rw [natAcc,ih,Finset.sum_range_succ]

def corrTicks (v : ℕ → ℤ) (k : ℕ) : ℤ := natAcc (fun i ↦ v i*v (i+k)) (1025-k)

theorem corrTicks_eq {v : ℕ → ℤ} (hv : ∀ j < 1025, v j = atomDiff j) {k : ℕ} (hk : k < 1025) :
    corrTicks v k = diagonal k := by
  rw [diagonal_row,corrTicks,natAcc_sum,← Finset.sum_range_add_sum_Ico
    (fun i ↦ atomDiff i*atomZ ((i:ℤ)+k)) (show 1025-k ≤ 1025 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (1025-k) 1025),add_zero]
  · apply Finset.sum_congr rfl
    intro i hi
    obtain hh := Finset.mem_range.mp hi
    have ht : 0 ≤ (i:ℤ)+k ∧ (i:ℤ)+k ≤ 1024 := by omega
    rw [atomZ,if_pos ht,show ((i:ℤ)+k).toNat=i+k by omega,hv i (by omega),hv (i+k) (by omega)]
  · intro i hi
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
    simp [atomZ,show ¬ (0 ≤ (i:ℤ)+k ∧ (i:ℤ)+k ≤ 1024) by omega]

end KernelCert
end AquilaSpline

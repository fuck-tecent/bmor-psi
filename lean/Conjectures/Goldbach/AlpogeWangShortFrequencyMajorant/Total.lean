import Mathlib
open Finset
namespace ShortFrequency
lemma total_energy {K:ℕ} (w : Fin K → ℤ →₀ ℝ) (hw : ∀ i n, 0 ≤ w i n) :
    (∑ i, ∑ n ∈ (w i).support, (w i n)^2) ≤ ∑ n ∈ (∑ i, w i).support, ((∑ i, w i) n)^2 := by
  classical
  let W := ∑ i,w i
  have wi (i:Fin K) (n:ℤ) : w i n ≤ W n := by
    simp only [W,Finsupp.finsetSum_apply]
    exact single_le_sum (fun j _ => hw j n) (mem_univ i)
  have sub (i:Fin K) : (w i).support ⊆ W.support := by
    intro n hn
    apply Finsupp.mem_support_iff.mpr
    exact ((lt_of_le_of_ne (hw i n) (Ne.symm (Finsupp.mem_support_iff.mp hn))).trans_le (wi i n)).ne'
  calc
    _ = ∑ i,∑ n ∈ W.support,(w i n)^2 := by
      apply sum_congr rfl
      intro i _
      apply sum_subset (sub i)
      intro n _ hn
      simp [Finsupp.notMem_support_iff.mp hn]
    _ ≤ ∑ i,∑ n ∈ W.support,w i n*W n := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro n _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (wi i n) (hw i n)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      rw [← sum_mul,sq]
      simp only [W,Finsupp.finsetSum_apply]
end ShortFrequency
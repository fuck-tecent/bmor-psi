import Conjectures.TriangleLogSaving.Am112.AmKernel
import Conjectures.TriangleLogSaving.Am112.AmDiag
namespace PairBudget
open Finset
noncomputable section

theorem sieve_sq {P : Finset ℕ} (hP : AllPrime P) (z h M : ℕ) :
    ∑ i ∈ range M, (sieve P z h i)^2 ≤
      M * (∑ D ∈ family P z, diag D h) + (z:ℝ)^6 := by
  have hp : ∀ D ∈ family P z, AllPrime D :=
    fun _ hD => hP.mono (mem_powerset.mp (mem_filter.mp hD).1)
  have hz : ((family P z).card:ℝ) ≤ z := by exact_mod_cast family_card hP z
  calc
    _ = ∑ D ∈ family P z, ∑ E ∈ family P z, ∑ i ∈ range M,
        kernel D h i * kernel E h i := by
      simp only [sieve,sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ D ∈ family P z, ∑ E ∈ family P z,
        (M * (if D = E then diag D h else 0) + (z:ℝ)^4) := by
      exact sum_le_sum (fun D hD => sum_le_sum (fun E hE =>
        kernel_sum (hp D hD) (hp E hE) (mem_filter.mp hD).2 (mem_filter.mp hE).2 h M))
    _ = M * (∑ D ∈ family P z, diag D h) + ((family P z).card:ℝ)^2 * (z:ℝ)^4 := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      rw [sq,mul_assoc]
      congr 2
      apply sum_congr rfl
      intro D hD
      rw [sum_ite_eq,ite_eq_left hD]
    _ ≤ _ := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 2)
        (by positivity : 0 ≤ (z:ℝ)^4)).trans (le_of_eq (by ring))

theorem sieve_total {P : Finset ℕ} (hP : AllPrime P) (z N H : ℕ) :
    ∑ h ∈ Icc 1 H, ∑ i ∈ range (N+1), (sieve P z h i)^2 ≤
      H * (((N:ℝ)+1) * corrMass P + (z:ℝ)^6) := by
  calc
    _ ≤ ∑ h ∈ Icc 1 H, (((N+1:ℕ):ℝ) * (∑ D ∈ family P z, diag D h) + (z:ℝ)^6) :=
      sum_le_sum (fun h _ => sieve_sq hP z h (N+1))
    _ ≤ ((N:ℝ)+1) * (H * corrMass P) + H * (z:ℝ)^6 := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (diag_total hP H z) (by positivity)) _
    _ = _ := by ring

end
end PairBudget

import Conjectures.Goldbach.KcOmegaSliceBound.Cover
import Conjectures.Goldbach.KcOmegaSliceBound.Geometric

open Finset
open KcSieve

namespace KcSlice

theorem weighted_euler (b : ℤ) (hb : b ≠ 0) (u : ℝ) (hu : 0 < u)
    (huP : u < (Pnext b : ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℕ,
      ∑ d ∈ Dset b x, CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) /
        (d : ℝ) ^ 2 ≤ M := by
  classical
  have hPp := (Pnext_mem b hb).1
  have hP1 : 1 ≤ Pnext b := hPp.pos
  have hPR : (0 : ℝ) < Pnext b := by exact_mod_cast hPp.pos
  let t : ℝ := (((Pnext b : ℝ) ^ 2) + u ^ 2) / (2 * u ^ 2)
  have ht : 1 < t := by
    dsimp only [t]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have htu : t * u ^ 2 < (Pnext b : ℝ) ^ 2 := by
    have he : t * u ^ 2 = (((Pnext b : ℝ) ^ 2) + u ^ 2) / 2 := by
      dsimp only [t]
      field_simp
    rw [he]
    nlinarith
  obtain ⟨K, hK, hρ⟩ := KcOmegaSliceAux.singular_le_geometric t ht
  have hq : ((Pnext b - 1 : ℕ) : ℝ) + 1 = (Pnext b : ℝ) := by
    rw [Nat.cast_sub hP1]
    norm_num
  obtain ⟨M, hM, hbound⟩ := euler_bound (Pnext b - 1) (t * u ^ 2)
    (by positivity) (by simpa only [hq] using htu)
  refine ⟨K * M, mul_pos hK hM, ?_⟩
  intro x
  have hsum : ∑ d ∈ Dset b x, CentralSelberg.singular d * u ^ (2 * ArithmeticFunction.cardFactors d) /
      (d : ℝ) ^ 2 ≤
      K * ∑ d ∈ (Finset.Icc 1 (x + b.natAbs)).filter
        (fun d : ℕ => ∀ p ∈ d.primeFactors, Pnext b - 1 < p),
          (t * u ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ d ∈ Dset b x, K * (t * u ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hh : CentralSelberg.singular d ≤ K * t ^ (ArithmeticFunction.cardFactors d) :=
          hρ d hd1
        have he : (K * t ^ (ArithmeticFunction.cardFactors d)) * u ^ (2 * ArithmeticFunction.cardFactors d) =
            K * (t * u ^ 2) ^ (ArithmeticFunction.cardFactors d) := by
          rw [mul_pow, ← pow_mul]
          ring
        have hh' := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ u ^ (2 * ArithmeticFunction.cardFactors d)))
          (sq_nonneg (d : ℝ))
        simpa only [he] using hh'
      _ = K * ∑ d ∈ Dset b x, (t * u ^ 2) ^ (ArithmeticFunction.cardFactors d) / (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, ?_⟩
          intro q hq
          have hh := Dset_primes b x d hd q hq
          omega
        · intro d hd hnd
          positivity
  exact hsum.trans (mul_le_mul_of_nonneg_left (hbound (x + b.natAbs)) hK.le)

end KcSlice

import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ArchiveVaughan

open Finset
open scoped ArithmeticFunction
open OAI.Problem337

namespace KcSqrtLogBilinear

noncomputable def monomial (d : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  HyperbolaCorrelation.phase (θ * (n : ℝ)^d)

noncomputable def column (d X : ℕ) (θ : ℝ) (m n : ℕ) : ℂ :=
  if m*n ≤ X then monomial d θ (m*n) else 0

noncomputable def rowSum (d X L U n k : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Icc L (min U (X / max n k)),
    HyperbolaCorrelation.phase ((θ * ((n : ℝ)^d - (k : ℝ)^d)) * (m : ℝ)^d)

theorem column_inner (d X L U n k : ℕ) (θ : ℝ) (h : 0 < max n k) :
    (∑ m ∈ Icc L U, column d X θ m n * (starRingEnd ℂ) (column d X θ m k)) =
      rowSum d X L U n k θ := by
  unfold column rowSum
  rw [HyperbolaCorrelation.cutoff_correlation X L U n k h]
  apply sum_congr rfl
  intro m _
  unfold monomial
  rw [← HyperbolaCorrelation.phase_sub]
  congr 1
  push_cast
  ring

theorem block_expansion (d N U V j : ℕ) (θ : ℝ) :
    Vaughan.typeIIBlock N U V j (monomial d θ) =
      ∑ m ∈ Icc (max (U+1) (2^j)) (min N (2^(j+1)-1)),
        (Vaughan.typeIICoefficient U m : ℂ) *
          ∑ n ∈ Ioc V (N/2^j), (Λ n : ℂ) * column d N θ m n := by
  unfold Vaughan.typeIIBlock VaughanDyadic.block
  rw [VaughanDyadic.shell_eq_Icc]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  by_cases h : m*n ≤ N <;> simp only [column, h, ite_true, ite_false, mul_assoc, mul_zero]

theorem block_sq_le_rows (d N U V j : ℕ) (θ C : ℝ) (hC : 0 ≤ C)
    (hrows : ∀ n ∈ Ioc V (N/2^j),
      (∑ k ∈ Ioc V (N/2^j), ‖rowSum d N (max (U+1) (2^j))
        (min N (2^(j+1)-1)) n k θ‖) ≤ C) :
    ‖Vaughan.typeIIBlock N U V j (monomial d θ)‖^2 ≤
      ((2^(j+1) : ℕ) : ℝ) * (1+Real.log ((2^(j+1) : ℕ) : ℝ))^3 * C *
        ((N/2^j : ℕ) * (Real.log ((N/2^j : ℕ) : ℝ))^2) := by
  rw [block_expansion]
  refine (VaughanBilinear.norm_bilinear_sq_le_energy _ _ _ _ _ C ?_).trans ?_
  · intro n hn
    have hn0 : 0 < n := Nat.zero_le V |>.trans_lt (mem_Ioc.mp hn).1
    simpa only [column_inner _ _ _ _ _ _ _ (hn0.trans_le (le_max_left n _))] using hrows n hn
  · have hrow := Vaughan.typeII_shell_energy_le N U j
    rw [VaughanDyadic.shell_eq_Icc] at hrow
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right hrow hC)
      (Vaughan.mangoldt_column_energy_le V (N/2^j))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hrow) hC)


theorem norm_fourth_le_gram {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (z : ι → κ → ℂ) :
    ‖∑ m ∈ I, a m * ∑ n ∈ J, b n * z m n‖^4 ≤
      (∑ m ∈ I, ‖a m‖^2)^2 * (∑ n ∈ J, ‖b n‖^2)^2 *
        ∑ n ∈ J, ∑ k ∈ J, ‖∑ m ∈ I, z m n * (starRingEnd ℂ) (z m k)‖^2 := by
  classical
  let K := fun (n k : κ) => ‖∑ m ∈ I, z m n * (starRingEnd ℂ) (z m k)‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (J ×ˢ J)
    (fun p : κ × κ => ‖b p.1‖ * ‖b p.2‖) (fun p : κ × κ => K p.1 p.2)
  simp only [Finset.sum_product, mul_pow] at hcs
  have hpair :
      (∑ n ∈ J, ∑ k ∈ J, ‖b n‖^2 * ‖b k‖^2) = (∑ n ∈ J, ‖b n‖^2)^2 := by
    rw [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hpair] at hcs
  have h := VaughanBilinear.norm_bilinear_sq_le I J a b z
  calc
    _ = (‖∑ m ∈ I, a m * ∑ n ∈ J, b n * z m n‖^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = (∑ m ∈ I, ‖a m‖^2)^2 *
        (∑ n ∈ J, ∑ k ∈ J, ‖b n‖ * ‖b k‖ * K n k)^2 := by rw [mul_pow]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm

theorem row_sq (d X L U n k : ℕ) (θ : ℝ) :
    (‖rowSum d X L U n k θ‖^2 : ℂ) =
      ∑ m ∈ Icc L (min U (X / max n k)), ∑ t ∈ Icc L (min U (X / max n k)),
        HyperbolaCorrelation.phase ((θ * ((n : ℝ)^d - (k : ℝ)^d)) *
          ((m : ℝ)^d - (t : ℝ)^d)) := by
  rw [← Complex.mul_conj']
  unfold rowSum
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro t _
  rw [← HyperbolaCorrelation.phase_sub]
  congr 1
  ring

theorem block_fourth_le (d N U V j : ℕ) (θ : ℝ) :
    ‖Vaughan.typeIIBlock N U V j (monomial d θ)‖^4 ≤
      (((2^(j+1) : ℕ) : ℝ) * (1+Real.log ((2^(j+1) : ℕ) : ℝ))^3)^2 *
        ((N/2^j : ℕ) * (Real.log ((N/2^j : ℕ) : ℝ))^2)^2 *
        ∑ n ∈ Ioc V (N/2^j), ∑ k ∈ Ioc V (N/2^j),
          ‖rowSum d N (max (U+1) (2^j)) (min N (2^(j+1)-1)) n k θ‖^2 := by
  rw [block_expansion]
  refine (norm_fourth_le_gram _ _ _ _ _).trans ?_
  have hrow := Vaughan.typeII_shell_energy_le N U j
  rw [VaughanDyadic.shell_eq_Icc] at hrow
  have hc := Vaughan.mangoldt_column_energy_le V (N/2^j)
  have hrows : 0 ≤ ∑ m ∈ Icc (max (U+1) (2^j)) (min N (2^(j+1)-1)),
      ‖(Vaughan.typeIICoefficient U m : ℂ)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcols : 0 ≤ ∑ n ∈ Ioc V (N/2^j), ‖(Λ n : ℂ)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  apply mul_le_mul (mul_le_mul (pow_le_pow_left₀ hrows hrow 2)
    (pow_le_pow_left₀ hcols hc 2) (sq_nonneg _) (sq_nonneg _))
  · apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro k _
    rw [column_inner _ _ _ _ _ _ _ (((Nat.zero_le V).trans_lt (mem_Ioc.mp hn).1).trans_le
      (le_max_left n k))]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end KcSqrtLogBilinear

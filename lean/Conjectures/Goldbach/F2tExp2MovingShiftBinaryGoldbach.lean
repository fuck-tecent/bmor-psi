import Conjectures.Goldbach.F2tExp2MovingShiftBinaryGoldbach.Part30e3DegEqAssemblyFq

namespace GoldbachF2tExp2MovingShift

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2BdhAux.Part30b
open GoldbachF2tExp2MovingShiftAux.Part30e
open scoped Classical

private theorem cor_exp2_binary_goldbach_mobius_deg_le_Fq (K : Type) [Field K] [Fintype K] [CharP K 2] :
    letI : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree ≤ n →
        (1 / (qK K : ℝ) ^ n) * |((∑ F : MonicDegK K n, muK F.1 * muK (F.1 + N) : ℤ) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
  obtain ⟨C₁, hC₁pos, hC₁⟩ := cor_exp2_binary_goldbach_mobius_Fq (K := K)
  obtain ⟨C₂, hC₂pos, hC₂⟩ := cor_exp2_binary_goldbach_mobius_deg_eq_Fq (K := K)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁pos (le_max_left C₁ C₂), fun n hn N hN0 hNdeg => ?_⟩
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hinv_nn : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ n := by positivity
  have hfactor : (1 / (qK K : ℝ) ^ n) * |((∑ F : MonicDegK K n, muK F.1 * muK (F.1 + N) : ℤ) : ℝ)| =
      |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (F.1 + N) : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hinv_nn, Int.cast_sum]
    congr 2
    refine Finset.sum_congr rfl (fun F _ => ?_)
    exact Int.cast_mul _ _
  rw [hfactor]
  rcases Nat.lt_or_eq_of_le hNdeg with hlt | heq
  · have hsub_eq : (∑ F : MonicDegK K n, (muK F.1 * muK (F.1 + N) : ℝ)) =
        ∑ F : MonicDegK K n, (muK F.1 * muK (N - F.1) : ℝ) := by
      refine Finset.sum_congr rfl (fun F _ => ?_)
      have hsub : N - F.1 = F.1 + N := by
        have hneg : -F.1 = F.1 := (eq_neg_of_add_eq_zero_left (add_self_polyK F.1)).symm
        rw [sub_eq_add_neg, hneg, add_comm]
      rw [hsub]
    rw [hsub_eq]
    refine (hC₁ n hn N hN0 hlt).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg _)) (sq_nonneg _)
  · refine (hC₂ n hn N hN0 heq).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg _)) (sq_nonneg _)

private theorem moving_shift_lhs_bridge {K : Type} [Field K] [Fintype K] [CharP K 2]
    (n : ℕ) (N : K[X]) :
    letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    (1 / (Fintype.card K : ℝ) ^ n) *
      |((∑ c : Fin n → K,
          muK (Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) *
          muK ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) + N) : ℤ) : ℝ)| =
    (1 / (qK K : ℝ) ^ n) * |((∑ F : MonicDegK K n, muK F.1 * muK (F.1 + N) : ℤ) : ℝ)| := by
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  congr 3
  let eF := (degreeLTEquivFun K n).symm.trans (degreeLTEquivMonicDegK K n)
  exact Fintype.sum_equiv eF _ _ (fun _ => rfl)

end GoldbachF2tExp2MovingShift

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.F2tExp2MovingShiftBinaryGoldbach : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2], letI : DecidableEq K := Classical.decEq K; let q : ℕ := Fintype.card K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let lamK : Polynomial K → ℤ := fun F => @ite ℤ (F = 0) (Classical.propDecidable _) 0 ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card); let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (N : Polynomial K), N ≠ 0 → N.natDegree ≤ n → (1 / (q : ℝ) ^ n) * |((∑ c : Fin n → K, muK (monicPoly n c) * muK (monicPoly n c + N) : ℤ) : ℝ)| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  classical
  intro K _ _ _
  obtain ⟨C₀, hC₀, hbound⟩ := GoldbachF2tExp2MovingShift.cor_exp2_binary_goldbach_mobius_deg_le_Fq K
  refine ⟨C₀, hC₀, fun n hn N hN0 hNdeg => ?_⟩
  have hbr := GoldbachF2tExp2MovingShift.moving_shift_lhs_bridge (K := K) n N
  dsimp only
  simpa only [GoldbachF2tExp2CorrAux.Part27a1.muK, GoldbachF2tExp2CorrAux.Part27a1.qK] using
    (hbr.trans_le (hbound n hn N hN0 hNdeg))

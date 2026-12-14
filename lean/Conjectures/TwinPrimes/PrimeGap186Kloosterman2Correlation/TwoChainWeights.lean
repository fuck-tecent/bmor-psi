import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PurityWeights
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TwoChainWeights.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# The two chains on the image of monodromy

The six-dimensional residue has chains of lengths four and two, on weights
1 through 4 and 2 through 3 respectively. The lowering operator below acts by
3, 4, 3 along the long chain and by 1 on the short one. We verify its brackets
in the original basis, without changing the Frobenius or the connection.
-/

noncomputable section
namespace Dwork.Birch.Weights
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- The two starting vectors in the basis of `L6` are b00 and 15 b10 - 7 b01. -/
def lowering : Matrix (Fin 6) (Fin 6) K :=
  !![0, 5/4,     0, 7/12,     0,    0;
     0,   0, 29/52,    0, 22/39,    0;
     0,   0,     0,    0,     0, -2/3;
     0,   0, 27/52,    0, 14/13,    0;
     0,   0,     0,    0,     0,  5/4;
     0,   0,     0,    0,     0,    0]

variable [CharZero K]

set_option maxHeartbeats 1600000 in
theorem chains : Relations (fun i => 2 * (wt6 i : K) - 5) L6 lowering := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L6, G6, lowering, wt6, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [L6, G6, wt6]
  · ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [lowering, wt6]

def tensorWt {m : ℕ} (i : Fin m → Fin 6) : ℕ := ∑ r, wt6 (i r)

theorem chains_tensor (k : ℕ) :
    Relations (fun i => 2 * (tensorWt i : K) - 2 * (↑(5 * k : ℕ) : K))
      (rep (2 * k) L6) (rep (2 * k) lowering) := by
  have he : (fun i : Fin (2 * k) → Fin 6 =>
      ∑ r : Fin (2 * k), (2 * (wt6 (i r) : K) - 5)) =
      fun i => 2 * (tensorWt i : K) - 2 * (↑(5 * k : ℕ) : K) := by
    funext i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tensorWt, Nat.cast_sum]
    push_cast
    ring
  rw [← he]
  exact chains.tensor _

theorem tensorWt_lt {m : ℕ} (i : Fin m → Fin 6) : tensorWt i < 6 ^ m := by
  have hw (j : Fin 6) : wt6 j ≤ 4 := by fin_cases j <;> decide
  have ht : tensorWt i ≤ ∑ _ : Fin m, 4 := Finset.sum_le_sum fun _ _ => hw _
  have hb (s : ℕ) : 4 * s < 6 ^ s := by
    induction s with
    | zero => decide
    | succ s ih => rw [pow_succ]; omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at ht
  exact ht.trans_lt (hb _)

theorem nil_reindex {k N : ℕ} (e : (Fin (2 * k) → Fin 6) ≃ Fin N) :
    ((rep (2 * k) (L6 (R := K))).reindex e e) ^ N = 0 := by
  have hN : N = 6 ^ (2 * k) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using (Fintype.card_congr e).symm
  have ht : ∀ i : Fin (2 * k) → Fin 6, tensorWt i < N := by
    intro i
    rw [hN]
    exact tensorWt_lt _
  have hh := nil_of_weight tensorWt (2 * (↑(5 * k : ℕ) : K)) (chains_tensor k) ht
  change (Matrix.reindexAlgEquiv K K e (rep (2 * k) (L6 (R := K)))) ^ N = 0
  rw [← map_pow, hh, map_zero]

theorem eigenvalue {k q : ℕ} (hq : 2 ≤ q)
    (A : Fin (2 * k) → Matrix (Fin 6) (Fin 6) K)
    (hl : ∀ r i j, i ≠ j → wt6 i ≤ wt6 j → A r i j = 0)
    (hd : ∀ r i, A r i i = (q : K) ^ wt6 i)
    {v φ : (Fin (2 * k) → Fin 6) → K} {μ : K}
    (hv : v ≠ 0) (hX : rep (2 * k) L6 *ᵥ v = 0)
    (he : tensorMatrixProd A *ᵥ v = μ • v)
    (hφ : φ ≠ 0) (hXt : (rep (2 * k) L6)ᵀ *ᵥ φ = 0)
    (he' : (tensorMatrixProd A)ᵀ *ᵥ φ = μ • φ) : μ = (q : K) ^ (5 * k) := by
  refine pure tensorWt (5 * k) (chains_tensor k) hq (tensorMatrixProd A)
    (tensor_lower wt6 A hl) ?_ hv hX he hφ hXt he'
  intro i
  simp only [tensorMatrixProd_apply, hd, Finset.prod_pow_eq_pow_sum, tensorWt]

end Dwork.Birch.Weights

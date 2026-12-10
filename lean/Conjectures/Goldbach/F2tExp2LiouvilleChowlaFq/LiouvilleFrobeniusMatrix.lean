import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleAffine
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29c1GoodSetsAndPackingFq

namespace LiouvilleFrobeniusMatrix
open Polynomial Char2Chowla.Part27a1 Finset LiouvilleTail LiouvilleSquare LiouvilleAffine
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

/-- Coordinates are ordered as in Part29 matrices: the row is the odd Frobenius
coordinate, and the column is the even one. -/
noncomputable def evenCoords (m : ℕ) : (Fin (2*m) → K) ≃ degreeLT K m × MonicDegK K m :=
  ((boxEquiv K (2*m)).trans (frobSplitEquivEvenK m)).trans (Equiv.prodComm _ _)

noncomputable def oddCoords (m : ℕ) : (Fin (2*m+1) → K) ≃ MonicDegK K m × degreeLT K (m+1) :=
  ((boxEquiv K (2*m+1)).trans (frobSplitEquivOddK m)).trans (Equiv.prodComm _ _)

theorem evenCoords_val (m : ℕ) (c : Fin (2*m) → K) :
    (evenCoords m c).2.1^2 + X * (evenCoords m c).1.1^2 = P (2*m) c := by
  change (split0K (boxEquiv K _ c).1)^2 + X * (split1K (boxEquiv K _ c).1)^2 = _
  rw [← frobenius_split_exists_K, boxEquiv_val]

theorem oddCoords_val (m : ℕ) (c : Fin (2*m+1) → K) :
    (oddCoords m c).2.1^2 + X * (oddCoords m c).1.1^2 = P (2*m+1) c := by
  change (split0K (boxEquiv K _ c).1)^2 + X * (split1K (boxEquiv K _ c).1)^2 = _
  rw [← frobenius_split_exists_K, boxEquiv_val]

omit [Fintype K] [CharP K 2] in
/-- Square-root tuple contribution, with the CRT congruences enforced. -/
noncomputable def masked {L : ℕ} (h d : Fin L → K[X]) (F : K[X]) : ℤ :=
  if ∀ i, d i^2 ∣ F+h i then ∏ i, mu ((F+h i)/d i^2) else 0

omit [CharP K 2] in
theorem sum_masked {L : ℕ} (h : Fin L → K[X]) {F : K[X]} (hm : ∀ i, (F + h i).Monic) (B : ℕ) :
    (∑ d ∈ divisorTuples K L B, (masked h d F : ℝ)) = ∏ i, (truncated B (F+h i):ℝ) := by
  exact_mod_cast (product_expansion h hm B).symm

omit [CharP K 2] in
theorem abs_sum_masked {L : ℕ} (h : Fin L → K[X]) {F : K[X]} (hm : ∀ i, (F + h i).Monic) (B : ℕ) :
    |∑ d ∈ divisorTuples K L B, (masked h d F : ℝ)| ≤ 1 := by
  rw [sum_masked h hm B, abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  exact_mod_cast abs_truncated_le_one B (F+h i)

end LiouvilleFrobeniusMatrix

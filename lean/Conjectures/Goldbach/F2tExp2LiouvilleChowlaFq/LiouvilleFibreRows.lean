import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFrobeniusMatrix
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreQuotient
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleUniformDual

namespace LiouvilleFibreRows

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open LiouvilleFrobeniusMatrix LiouvilleFibreQuotient LiouvilleMaskedPeriod
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem frobNorm_add_shift (A B h : K[X]) :
    A ^ 2 + X * B ^ 2 + h =
      frobNormMapK (A+split0K h,B+split1K h) := by
  conv_lhs => rw [frobenius_split_exists_K h]
  simp only [frobNormMapK, CharTwo.add_sq]
  ring

/-- One term of the actual short square-root expansion in Frobenius row coordinates.
All congruences which depend only on the row are tested once. -/
theorem masked_eq_prod_row {L : ℕ} (h d : Fin L → K[X]) (hd : ∀ i, (d i).Monic)
    (x : K[X] × K[X]) (F₁ : K[X]) :
    masked h d ((frobNormMapK x)^2 + X*F₁^2) =
      if ∀ i, d i ∣ F₁ + split1K (h i) then
        ∏ i, maskedMu ((F₁+split1K (h i)) /ₘ d i) (d i) (split0K (h i)) x
      else 0 := by
  classical
  have hg (i : Fin L) : d i ^ 2 ∣ (frobNormMapK x)^2 + X*F₁^2 + h i ↔
      d i ∣ frobNormMapK x + split0K (h i) ∧ d i ∣ F₁ + split1K (h i) := by
    rw [frobNorm_add_shift, square_dvd_frobNorm_iff]
  unfold masked
  by_cases hB : ∀ i, d i ∣ F₁+split1K (h i)
  · rw [ite_eq_left hB]
    by_cases hA : ∀ i, d i ∣ frobNormMapK x + split0K (h i)
    · rw [ite_eq_left (fun i => (hg i).mpr ⟨hA i,hB i⟩)]
      apply prod_congr rfl
      intro i _
      unfold maskedMu
      rw [ite_eq_left (hA i), frobNorm_add_shift, ← divByMonic_eq_div _ ((hd i).pow 2),
        quotient_frobNorm (hd i) _ (hA i) (hB i)]
      rfl
    · obtain ⟨i,hi⟩ := not_forall.mp hA
      rw [ite_eq_right (fun hall => hi ((hg i).mp (hall i)).1)]
      symm
      exact prod_eq_zero (mem_univ i) (by simp [maskedMu,hi])
  · simp only [ite_eq_right hB]
    exact ite_eq_right (fun hall => hB (fun i => ((hg i).mp (hall i)).2))

end LiouvilleFibreRows

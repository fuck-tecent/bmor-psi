import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreRows
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleUniformDualBox

namespace LiouvilleGramBoxes
open Polynomial Finset LiouvilleFrobeniusMatrix LiouvilleFibreRows LiouvilleMaskedPeriod
open LiouvilleUniformDualBox LiouvilleUniformDual LiouvilleFibreQuotient
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part29a Char2Chowla.Part29b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

noncomputable def gramTerm {L : ℕ} (h d : Fin L → K[X]) (F G Y : K[X]) : ℤ :=
  masked h d (F^2+X*Y^2) * masked h d (G^2+X*Y^2)

noncomputable def box {L : ℕ} (h d : Fin L → K[X]) (F G base : K[X]) (k : ℕ) : ℤ :=
  ∑ x ∈ subBoxK ((k+1)/2) (k/2) 0, gramTerm h d F G (base + X*frobNormMapK x)

/-- Fixed-column compatibilities are tested only once. The remaining square
congruences use the actual quotient Möbius factors on the varying coordinate. -/
theorem masked_column {L : ℕ} (h d : Fin L → K[X]) (hd : ∀ i, (d i).Monic)
    (F base : K[X]) (x : K[X] × K[X]) :
    masked h d (F^2 + X*(base + X*frobNormMapK x)^2) =
      if ∀ i, d i ∣ F+split0K (h i) then
        ∏ i, maskedOriginal (d i) (F+split0K (h i)) base (split1K (h i)) x else 0 := by
  let Y := base + X*frobNormMapK x
  have he (i : Fin L) : d i^2 ∣ F^2 + X*Y^2 + h i ↔
      d i ∣ F+split0K (h i) ∧ d i ∣ Y+split1K (h i) := by
    rw [frobNorm_add_shift, square_dvd_frobNorm_iff]
  unfold masked
  by_cases hcol : ∀ i, d i ∣ F+split0K (h i)
  · rw [ite_eq_left hcol]
    by_cases hvar : ∀ i, d i ∣ Y+split1K (h i)
    · rw [ite_eq_left (fun i => (he i).mpr ⟨hcol i,hvar i⟩)]
      apply prod_congr rfl
      intro i _
      unfold maskedOriginal shiftInput
      rw [ite_eq_left (hvar i), frobNorm_add_shift, ← divByMonic_eq_div _ ((hd i).pow 2),
        quotient_frobNorm (hd i) _ (hcol i) (hvar i)]
      rfl
    · obtain ⟨i,hi⟩ := not_forall.mp hvar
      rw [ite_eq_right (fun hall => hi ((he i).mp (hall i)).2)]
      symm
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  · rw [ite_eq_right hcol]
    exact ite_eq_right (fun hall => hcol (fun i => ((he i).mp (hall i)).1))

theorem masked_column_sharp {L : ℕ} (h d : Fin L → K[X]) (hd : ∀ i, (d i).Monic)
    (F base : K[X]) {c : K} (hc : c ≠ 0) (x : K[X] × K[X])
    (hcol : ∀ i, d i ∣ F + split0K (h i)) :
    masked h d (F^2 + X*(base + X*frobNormMapK x)^2) =
      ∏ i, let G := F + split0K (h i); let e := effective (d i) G;
           -(guard (d i) G base (split1K (h i)) x) *
           maskedMu ((C c⁻¹*G) /ₘ e) e (tdualShiftK c false (split1K (h i)))
             (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c base false) x) := by
  rw [masked_column h d hd, ite_eq_left hcol]
  exact prod_congr rfl fun i _ => pullback (hd i) (hcol i) hc x

theorem even_eq {L m : ℕ} (h d : Fin L → K[X]) (F G : MonicDegK K m) (hm : 1 ≤ m) :
    (∑ y : degreeLT K m, gramTerm h d F.1 G.1 y.1) =
      ∑ a : K, box h d F.1 G.1 (C a) (m-1) :=
  sum_degreeLT_eq_sum_const_subBoxK hm _

theorem odd_eq {L m κ : ℕ} (h d : Fin L → K[X]) (F G : degreeLT K (m+1))
    (hκ : 1 ≤ κ) (hm : 2*κ < m) :
    (∑ y : MonicDegK K m, gramTerm h d F.1 G.1 y.1) =
      ∑ top : MonicDegK K (2*κ-1), ∑ a : K,
        box h d F.1 G.1 (top.1*X^(m-2*κ+1)+C a) (m-2*κ) :=
  sum_monicDegK_eq_sum_top_const_subBoxK hκ hm _

theorem even_bound {L m : ℕ} (h d : Fin L → K[X]) (F G : MonicDegK K m) (hm : 1 ≤ m)
    (V : ℝ) (hv : ∀ a : K, |(box h d F.1 G.1 (C a) (m-1) : ℝ)| ≤ V*(qK K:ℝ)^(m-1)) :
    |((∑ y : degreeLT K m, gramTerm h d F.1 G.1 y.1 : ℤ):ℝ)| ≤ (qK K:ℝ)^m*V := by
  rw [even_eq h d F G hm, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : K, V*(qK K:ℝ)^(m-1) := sum_le_sum fun a _ => hv a
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      change (qK K:ℝ)*(V*(qK K:ℝ)^(m-1)) = _
      have hp : (qK K:ℝ)^(m-1) * qK K = (qK K:ℝ)^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      linear_combination V*hp

theorem odd_bound {L m κ : ℕ} (h d : Fin L → K[X]) (F G : degreeLT K (m+1))
    (hκ : 1 ≤ κ) (hm : 2*κ < m) (V : ℝ)
    (hv : ∀ (top : MonicDegK K (2*κ-1)) (a : K),
      |(box h d F.1 G.1 (top.1*X^(m-2*κ+1)+C a) (m-2*κ) : ℝ)| ≤ V*(qK K:ℝ)^(m-2*κ)) :
    |((∑ y : MonicDegK K m, gramTerm h d F.1 G.1 y.1 : ℤ):ℝ)| ≤ (qK K:ℝ)^m*V := by
  rw [odd_eq h d F G hκ hm]
  push_cast
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _top : MonicDegK K (2*κ-1), ∑ _a : K, V*(qK K:ℝ)^(m-2*κ) := by
      apply sum_le_sum
      intro top _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hv top a)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, card_monicDegK, Nat.cast_pow]
      change (qK K:ℝ)^(2*κ-1)*((qK K:ℝ)*(V*(qK K:ℝ)^(m-2*κ))) = _
      have hp : (qK K:ℝ)^(2*κ-1) * qK K * (qK K:ℝ)^(m-2*κ) = (qK K:ℝ)^m := by
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      linear_combination V*hp

end LiouvilleGramBoxes

import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Five
import Conjectures.Goldbach.RedSparsePrimeBasisMod357.Sign
namespace Sparse
open Finset
noncomputable section
variable (B : Finset ℕ) (L D : ℝ) (e : ZMod 5 → ZMod 7 → ℝ)

lemma mass_row (he : ∀ a b, 0 ≤ e a b) (hd : (∑ a, ∑ b, e a b) ≤ D)
    (hv : ∀ a b, L ≤ F B a b + e a b) (a : ZMod 5) : 7*L-D ≤ C B a := by
  have h := sum_le_sum (s := univ) fun b _ => hv a b
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
  norm_num at h
  have h' : (∑ b, e a b) ≤ D := (single_le_sum
    (f := fun i => ∑ b, e i b) (fun i _ => sum_nonneg fun j _ => he i j) (mem_univ a)).trans hd
  unfold C
  linarith

lemma row_gap (he : ∀ a b, 0 ≤ e a b)
    (hv : ∀ a b, L ≤ F B a b + e a b) (a : ZMod 5) (k : ZMod 7) (hk : k ≠ 0) :
    ‖Y B a k‖ ≤ C B a - 7*L + 2*∑ b, e a b := by
  have h := shift_bound (fun b => (F B a b:ℝ)) L k hk
  simp only [Complex.ofReal_natCast] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ b, ((F B a b:ℝ)-L+2*e a b) := by
      refine sum_le_sum fun b _ => ?_
      exact abs_le.mpr ⟨by linarith [hv a b], by linarith [he a b]⟩
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum]
      norm_num [C]

lemma all_gap (he : ∀ a b, 0 ≤ e a b) (hd : (∑ a, ∑ b, e a b) ≤ D)
    (hv : ∀ a b, L ≤ F B a b + e a b) (k : ZMod 7) (hk : k ≠ 0) :
    (∑ a ∈ (univ : Finset (ZMod 5)).erase 0, ‖Y B a k‖) ≤
      (B.card:ℝ)^2 - C B 0 - 4*(7*L-D) := by
  have h := sum_le_sum (s := (univ : Finset (ZMod 5)).erase 0)
    fun a _ => row_gap B L e he hv a k hk
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card,nsmul_eq_mul,← mul_sum,sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),mass,
    sum_erase_eq_sub (mem_univ _)] at h
  norm_num at h
  rw [sum_erase_eq_sub (mem_univ _)]
  have hd0 : 0 ≤ D := (sum_nonneg fun i _ => sum_nonneg fun j _ => he i j).trans hd
  have h0 : 0 ≤ ∑ b, e 0 b := sum_nonneg fun b _ => he 0 b
  linarith

lemma diff_bound (k : ZMod 7) (j : ZMod 5) :
    ‖X B j k ^ 2 - Y B 0 k‖ ≤ ∑ a ∈ (univ : Finset (ZMod 5)).erase 0, ‖Y B a k‖ := by
  rw [square_X, ← sum_erase_add _ _ (mem_univ 0),zc,mul_one,add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by rw [norm_mul,nc,mul_one])
end
end Sparse

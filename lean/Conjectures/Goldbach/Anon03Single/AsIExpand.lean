import Conjectures.Goldbach.Anon03Single.AsIExpandDefs
import Conjectures.Goldbach.Anon03Single.AsIExpandPoint
import Conjectures.Goldbach.Anon03Single.AsIReindex
import Conjectures.Goldbach.Anon03Single.AsIExpandCount

/- Compare the two expansions at fixed product and then apply the
   exceptional-set divisor moment estimate. -/

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

private lemma abs_total {I : Type} {s : Finset I} {f g : I → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private lemma abs_first_weight (s d₁ d₂ : ℕ) :
    |(liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ)| ≤ 1 := by
  have hb (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast abs_moebius_le_one (n := d)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hb d₂)).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb d₁)).trans
    (ChowlaLiouvilleTypeI.abs_liouville_real_le_one s)

lemma first_expand {X h z S W : ℕ} (hX : 1 ≤ X) (_hh : 1 ≤ h) (_hz : 1 ≤ z)
    (_hS : 1 ≤ S) (_hW : 1 ≤ W) (F : ℕ → ℂ) (hF0 : F 0 = 0) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hFC : ∀ v, F v ≠ 0 → v.Coprime h) :
    |first z S W h X F - (combos z S W h X F).re| ^ 2 ≤
      10 * (((S*W : ℕ):ℝ) + ((tailSet z S X).card:ℝ)) * (X:ℝ) * Lg X ^ 256 := by
  -- Membership already supplies the positivity of the tuple factors.
  rw [first_sub_combos]
  refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans
    (expand_count (z := z) (S := S) (W := W) (h := h) hX)
  refine abs_total fun n hn => abs_total fun s hs =>
    abs_total fun d₁ hd₁ => abs_total fun d₂ hd₂ => ?_
  by_cases hd : s*d₁*d₂ ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_first_weight s d₁ d₂)).trans ?_
    let m := n / (s*d₁*d₂)
    have he : s*d₁*d₂*m = n := Nat.mul_div_cancel' hd
    obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hn
    have hm : 1 ≤ m := Nat.pos_of_mul_pos_left (he.symm ▸ hn₁ : 0 < s*d₁*d₂*m)
    have hprod : s*d₁*d₂*m ≤ X := he.le.trans (hnX.trans (Nat.sub_le _ _))
    have hp := expand_point (W := W) hs hm hprod (mem_Icc.mp (mem_filter.mp hd₁).1).1
      (mem_Icc.mp (mem_filter.mp hd₂).1).1 F hF0 hF hFC
    dsimp only at hp
    rw [he] at hp
    exact hp
  · rw [ite_eq_right hd, ite_eq_right hd, abs_zero]

end ASingle.TI
end

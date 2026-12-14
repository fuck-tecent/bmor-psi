import Conjectures.Goldbach.Ogp12FactorWeighted.FwPPair

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma four {r s t a : ℕ} (h : ℤ) (I J : Finset Point) (F : Kernel) :
    (∑ z ∈ I, ∑ w ∈ J, M r a z w * D s a z w * D t a (z+h•w) w * F z w) =
    (∑ z ∈ I, ∑ w ∈ J, M r a z w * M s a z w * shift h (M t a) z w * F z w)
    - (t:ℂ)⁻¹ * (∑ z ∈ I, ∑ w ∈ J, M r a z w * M s a z w * F z w)
    - (s:ℂ)⁻¹ * (∑ z ∈ I, ∑ w ∈ J, M r a z w * shift h (M t a) z w * F z w)
    + ((s:ℂ)*(t:ℂ))⁻¹ * (∑ z ∈ I, ∑ w ∈ J, M r a z w * F z w) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  simp only [D,shift,mul_inv]
  ring

lemma four_le {a b c d : ℂ} {E : ℝ} (ha : ‖a‖ ≤ E) (hb : ‖b‖ ≤ E) (hc : ‖c‖ ≤ E)
    (hd : ‖d‖ ≤ E) : ‖a - b - c + d‖ ≤ 4*E := by
  apply (norm_add_le _ _).trans
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc)) hd).trans_eq ?_
  ring

theorem bad {r s t a : ℕ} [NeZero r] (hb : CircleBound) (hi : Inter)
    (har : a.Coprime r) (has : a.Coprime s) (hat : a.Coprime t)
    (hrs : r.Coprime s) (hrt : r.Coprime t)
    (hsf : Squarefree s) (htf : Squarefree t) (hr : Rough 0 s) (h : ℤ)
    {I J : Finset Point} {A B : ℝ} (gi : Grid I A (r*s*t)) (gj : Grid J B (r*s*t))
    (F : Kernel) (hf : ∀ z ∈ I, ∀ w ∈ J, ‖F z w‖ ≤ 1) :
    ‖∑ z ∈ I, ∑ w ∈ J, M r a z w * D s a z w * D t a (z+h•w) w * F z w‖ ≤
      4 * T r ^ 3 * T s ^ 3 * T t ^ 3 * h.natAbs.gcd (s.gcd t) * A^2 * B^2 /
        ((r:ℝ)*s*t) := by
  let _ : NeZero s := ⟨hsf.ne_zero⟩
  let _ : NeZero t := ⟨htf.ne_zero⟩
  have hrs' : r*s ∣ r*s*t := dvd_mul_right _ _
  have hrt' : r*t ∣ r*s*t := by rw [mul_right_comm]; exact dvd_mul_right _ _
  have h' := cost_M hb har
  have h₁ := (Cost.mul hrs h' (cost_M hb has)).grid (gi.of_dvd hrs') (gj.of_dvd hrs') F hf
  have h₂ := (Cost.mul hrt h' ((cost_M hb hat).shift h)).grid
    (gi.of_dvd hrt') (gj.of_dvd hrt') F hf
  have hrd : r ∣ r*s*t := (dvd_mul_right _ s).trans hrs'
  have h₃ := h'.grid (gi.of_dvd hrd) (gj.of_dvd hrd) F hf
  have hr₀ := T_nonneg r
  have hs₀ := T_nonneg s
  have ht₀ := T_nonneg t
  have ht₁ : 1 ≤ T t ^ 3 := one_le_pow₀ (T_one t)
  have hs₁ : 1 ≤ T s ^ 3 := one_le_pow₀ (T_one s)
  have hg : 1 ≤ (h.natAbs.gcd (s.gcd t) : ℝ) := Nat.one_le_cast.mpr
    (Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hsf.ne_zero)))
  let E := T r ^ 3 * T s ^ 3 * T t ^ 3 * (h.natAbs.gcd (s.gcd t) : ℝ) /
        ((r:ℝ)*s*t) * A^2 * B^2
  rw [four]
  refine le_trans (four_le (E := E) (pair hb hi har has hat hrs hrt hsf htf hr h gi gj F hf)
    ?_ ?_ ?_) (le_of_eq (by unfold E; ring))
  · rw [norm_mul,norm_inv,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    unfold E
    calc
      _ = T r ^ 3 * T s ^ 3 * 1 * 1 / ((r:ℝ)*s*t) * A^2 * B^2 := by
        simp only [div_eq_mul_inv,mul_inv];ring
      _ ≤ _ := by gcongr
  · rw [norm_mul,norm_inv,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
    unfold E
    calc
      _ = T r ^ 3 * 1 * T t ^ 3 * 1 / ((r:ℝ)*s*t) * A^2 * B^2 := by
        simp only [div_eq_mul_inv,mul_inv];ring
      _ ≤ _ := by gcongr
  · rw [norm_mul,norm_inv,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
    unfold E
    calc
      _ = T r ^ 3 * 1 * 1 * 1 / ((r:ℝ)*s*t) * A^2 * B^2 := by
        simp only [div_eq_mul_inv,mul_inv];ring
      _ ≤ _ := by gcongr

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

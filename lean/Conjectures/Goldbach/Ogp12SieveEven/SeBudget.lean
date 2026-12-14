import Conjectures.Goldbach.Ogp12SieveEven.SeRough
import Conjectures.Goldbach.Ogp12SieveEven.SeSMert

namespace Conjectures.Goldbach.Ogp12SieveEven_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

lemma seV_lower : ∃ d : ℝ, 0 < d ∧ ∀ᶠ X : ℕ in atTop,
    d < Real.log X * ssV X (ssZ X) := by
  let B := (1 + seMert / Real.log 2) / Real.log 2
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm : 0 < seMert := zero_lt_one.trans_le seMert_ge
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 / B / 2, by positivity, ?_⟩
  filter_upwards [ssZ_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1]
    with X hz hx
  have hz' : ssZ X ≤ X := by
    unfold ssZ
    exact Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hx.le) (by norm_num)
  have hsub (p) (hp : p ∈ ssPr (ssZ X)) := mem_ssPr.mp hp
  have h := seMert_bound X (fun p hp => (hsub p hp).1) 2 X le_rfl (hz.trans hz')
  rw [filter_true_of_mem (fun p hp =>
    ⟨by exact_mod_cast (hsub p hp).1.two_le, (hsub p hp).2.le.trans hz'⟩),
    prod_inv_distrib] at h
  have hv := ssV_pos (X:ℤ) (ssZ X)
  have hi : (ssV X (ssZ X))⁻¹ ≤ Real.log X * B := h.trans_eq (by unfold B; ring)
  have hd : 1 / B ≤ Real.log X * ssV X (ssZ X) := by
    rw [div_le_iff₀ hB]
    have ht := mul_le_mul_of_nonneg_right hi hv.le
    rw [inv_mul_cancel₀ hv.ne'] at ht
    exact ht.trans_eq (by ring)
  exact (half_lt_self (by positivity : 0 < 1 / B)).trans_le hd

lemma seBudget_le (h : SsVolume) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * ssBudget X ≤ ε * ssScale X X := by
  obtain ⟨d,hd,hd'⟩ := seV_lower
  let b := psi 1 * (Real.pi / 2)
  have hb : 0 < b := by have := psi_one.1; unfold b; positivity
  filter_upwards [ssRawBound h,ssBase_pos h,hd',
    ssLog.eventually (eventually_ge_atTop (C * 1.00001 / (ε*d*b))), ssLog.eventually
      (eventually_gt_atTop 0)] with X hX hbX hv hl hl0
  change d < Real.log X * ssV X (ssZ X) at hv
  change b * X ≤ _ at hX
  rw [div_le_iff₀ (by positivity)] at hl
  have hh := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  have hi := mul_le_mul_of_nonneg_left hX (show 0 ≤ Real.log X * ε * d by positivity)
  have hj := mul_le_mul_of_nonneg_right hv.le
    (show 0 ≤ Real.log X * ε * 1.00001 * ssBase X * Real.log X ^ 2 by positivity)
  rw [ssBudget, ← mul_div_assoc, div_le_iff₀ (by positivity), ssScale]
  linarith only [hh,hi,hj]

lemma sePowSmall (h : SsVolume)
    {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ ε * ssScale X X := by
  filter_upwards [ssSave hb C,seBudget_le h 1 he] with X h1 h2
  rw [one_mul] at h2
  exact h1.trans h2

lemma seTail_small (h : SsVolume) (hb : SsBV)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Even X → seTail X ((X:ℝ)^θ) ≤ ε * ssScale X X := by
  obtain ⟨K,_,hk⟩ := hb θ hθ hθ'
  filter_upwards [hk,seBudget_le h K he,eventually_gt_atTop 2] with X h1 h2 hx
  intro hev
  refine le_trans ?_ h2
  rw [ssBudget,← mul_div_assoc]
  refine le_trans ?_ (h1 (ssRes X))
  exact sum_le_sum fun d hd => le_of_eq (by rw [seE_eq hx hev (mem_Icc.mp hd).1])

end
end Conjectures.Goldbach.Ogp12SieveEven_aux

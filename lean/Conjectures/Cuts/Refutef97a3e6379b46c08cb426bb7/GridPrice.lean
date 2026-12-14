import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.LossMoments

/-! Choice of the auxiliary range and uniform payment of the lattice error. -/
noncomputable section
namespace PreGcd.GridPrice
open Finset Real

theorem choose_range {Y X : ℕ} (hy : 2 ≤ Y) (hx : Y^100 ≤ X) :
    ∃ R : ℕ, Y ≤ R ∧ R^100 ≤ X ∧ X ≤ R^200 := by
  let S := (range (X+1)).filter fun r => r^100 ≤ X
  have mem {r : ℕ} (hr : r^100 ≤ X) : r ∈ S := by
    have h : r ≤ r^100 := Nat.le_self_pow (by decide) _
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.trans hr)),hr⟩
  have hn : S.Nonempty := ⟨Y,mem hx⟩
  let R := S.max' hn
  have hr : Y ≤ R := le_max' S _ (mem hx)
  have hh : X < (R+1)^100 := by
    by_contra! h
    exact (Nat.lt_succ_self R).not_ge (le_max' S _ (mem h))
  refine ⟨R,hr,(mem_filter.mp (max'_mem S hn)).2,hh.le.trans ?_⟩
  rw [show 200 = 2*100 by decide, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith : R+1 ≤ R^2) _

theorem range_le_div {R X d : ℕ} (hR : 2 ≤ R) (hx : R^100 ≤ X)
    (hd : 1 ≤ d) (hd' : d ≤ X.sqrt) : R^24 ≤ X/d := by
  have hs : R^24 ≤ X.sqrt := Nat.le_sqrt.mpr (by
    rw [← pow_add]
    exact (pow_le_pow_right₀ (by omega : 1 ≤ R) (by decide : 24+24 ≤ 100)).trans hx)
  exact (Nat.le_div_iff_mul_le hd).mpr ((Nat.mul_le_mul hs hd').trans (Nat.sqrt_le X))

theorem price {W R X : ℕ} (hw : 1 ≤ W) (hR : 2 ≤ R)
    (hX : R^100 ≤ X) (hX' : X ≤ R^200) {C V L : ℝ} {D : ℕ}
    (hC : 0 < C) (hV : 0 ≤ V)
    (hmain : 1/L ≤ C * loss D / density W / (Real.log R)^4) :
    V/L + 100*V / (R:ℝ)^8 ≤ ((C+100)*200^4) * V * loss D / density W / (Real.log X)^4 := by
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have hx : (1:ℝ) < X := by
    exact_mod_cast lt_of_lt_of_le (one_lt_pow₀ (show 1 < R from hR) (by decide : 100 ≠ 0)) hX
  have hlr := Real.log_pos hr
  have hlx := Real.log_pos hx
  have hd : 0 < density W := div_pos (by exact_mod_cast Nat.totient_pos.mpr hw)
    (by exact_mod_cast (show 0 < W from hw))
  have hdl : density W ≤ loss D := by
    apply le_trans _ (loss_one_le D)
    exact (div_le_one (by exact_mod_cast (show 0 < W from hw) : (0:ℝ) < W)).mpr
      (by exact_mod_cast Nat.totient_le W)
  have hld := loss_nonneg D
  have hlogs : (Real.log R)^4 ≤ (R:ℝ)^8 := by
    have hh : Real.log R ≤ (R:ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans
      (sub_le_self _ zero_le_one)
    exact (pow_le_pow_left₀ hlr.le hh 4).trans (pow_le_pow_right₀ hr.le (by decide))
  have hlog : (Real.log X)^4 ≤ 200^4 * (Real.log R)^4 := by
    have hh := Real.log_le_log (show (0:ℝ) < X by positivity)
      (by exact_mod_cast hX' : (X:ℝ) ≤ (R:ℝ)^200)
    rw [Real.log_pow] at hh
    norm_num at hh
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlx.le hh 4
  have herr : 100 / (R:ℝ)^8 ≤ 100 * loss D / density W / (Real.log R)^4 := by
    apply le_trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100) (by positivity) hlogs)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hdl (by norm_num))
  calc
    _ = V * (1 / L + 100 / (R:ℝ)^8) := by ring
    _ ≤ V * (C * loss D / density W / (Real.log R)^4 +
        100 * loss D / density W / (Real.log R)^4) :=
      mul_le_mul_of_nonneg_left (add_le_add hmain herr) hV
    _ = (C+100) * V * loss D / density W / (Real.log R)^4 := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      refine (mul_le_mul_of_nonneg_left hlog (by positivity :
        0 ≤ (C+100)*V*loss D/density W)).trans_eq ?_
      ring

end PreGcd.GridPrice

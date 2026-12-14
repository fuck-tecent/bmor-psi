import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.SmoothTail

/-! Choice of the smoothing length and truncation height. The order
of smoothing depends only on the requested saving. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

structure Cut (X Q W H L m : ℕ) (e : ℝ) : Prop where
  len : 1 ≤ L
  fit : L ≤ W
  height : 1 ≤ H
  cap : (H : ℝ) ≤ (Q : ℝ) / W * (X : ℝ)^(5 * e)
  gap : 4 * H ≤ Q
  span : (L : ℝ) ≤ 2 * W * (X : ℝ)^(-e)
  decay : ((Q : ℝ) / H / L)^m ≤ (X : ℝ)^(-2 : ℝ)

variable {X Q u U v V w W H L m : ℕ} {e : ℝ}

theorem exists_cut (he : 0 < e) (he' : e ≤ 1 / 1000000) (hm : 1 ≤ e * m)
    (hX : 3 ≤ X) (hx : 8 ≤ (X : ℝ)^e)
    (hQ : (X : ℝ)^(51 / 100 : ℝ) ≤ Q) (hbox : CoreBox X u U v V w W) :
    ∃ H L : ℕ, Cut X Q W H L m e := by
  obtain ⟨_, _, hw, _, _, _, _, hW, hW'⟩ := hbox
  have hp : 0 < W := by omega
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < X := by positivity
  have hWQ : (W : ℝ) ≤ Q := hW'.trans
    ((Real.rpow_le_rpow_of_exponent_le hX' (by norm_num)).trans hQ)
  have hq : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hWQ
  let A := (Q : ℝ) / W * (X : ℝ)^(3 * e)
  let B := (W : ℝ) * (X : ℝ)^(-e)
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    ((one_le_div (by positivity)).mpr hWQ) (Real.one_le_rpow hX' (by positivity))
  have hb : 1 ≤ B := by
    unfold B
    rw [Real.rpow_neg hX0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hX' (by linarith)).trans hW
  have hA : (⌈A⌉₊ : ℝ) ≤ 2 * A := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ A)]
  have hB : (⌈B⌉₊ : ℝ) ≤ 2 * B := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ B)]
  have hA1 : 1 ≤ ⌈A⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil A)
  have hB1 : 1 ≤ ⌈B⌉₊ := by exact_mod_cast hb.trans (Nat.le_ceil B)
  refine ⟨⌈A⌉₊,⌈B⌉₊,hB1,?_,hA1,?_,?_,?_,?_⟩
  · apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hX' (by linarith))
  · refine hA.trans ?_
    have hi : 2 ≤ (X : ℝ)^(2*e) :=
      (show (2 : ℝ) ≤ 8 by norm_num).trans (hx.trans
        (Real.rpow_le_rpow_of_exponent_le hX' (by linarith)))
    unfold A
    rw [show 5 * e = 3 * e + 2 * e by ring, Real.rpow_add hX0,
      ← mul_assoc ((Q : ℝ) / W) ((X : ℝ)^(3*e)) _, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  · have hk : 8 * (X : ℝ)^(3*e) ≤ W := calc
      _ ≤ (X : ℝ)^e * (X : ℝ)^(3*e) := by gcongr
      _ = (X : ℝ)^(e + 3*e) := (Real.rpow_add hX0 _ _).symm
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hX' (by linarith)).trans hW
    have h4 : 4 * (⌈A⌉₊ : ℝ) ≤ (Q : ℝ) := calc
      _ ≤ 4 * (2 * A) := by gcongr
      _ = ((Q : ℝ) / W) * (8 * (X : ℝ)^(3*e)) := by unfold A; ring
      _ ≤ ((Q : ℝ) / W) * W := by gcongr
      _ = _ := div_mul_cancel₀ _ (by positivity)
    exact_mod_cast h4
  · simpa only [B, mul_assoc] using hB
  · have hr : (Q : ℝ) / ⌈A⌉₊ / ⌈B⌉₊ ≤ (X : ℝ)^(-2 * e) := by
      rw [div_div, div_le_iff₀ (by positivity)]
      calc
        _ = (X : ℝ)^(-2*e) * (A * B) := by
          unfold A B
          rw [show -2*e = -(3 * e + -e) by ring, Real.rpow_neg hX0.le, Real.rpow_add hX0]
          field_simp
        _ ≤ _ := by
          have hA0 : 0 ≤ A := by linarith
          have hB0 : 0 ≤ B := by linarith
          gcongr <;> apply Nat.le_ceil
    refine (pow_le_pow_left₀ (by positivity) hr m).trans ?_
    rw [← Real.rpow_mul_natCast hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX' (by linarith)

end Dwork.Tau.Mean

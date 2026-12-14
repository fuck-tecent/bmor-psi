import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Basic

namespace Ordinary
open Filter Topology

open Finset

theorem normalized (X : ℝ) (hx : 4 ≤ X)
    (hb : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X → |Z X n| ≤ 1/2)
    (h : (4:ℝ)/7 * |∑ n ∈ Icc 2 (N X - 1), triple X n| ≤
        (∑ n ∈ Icc 2 (N X - 1), pair X n) - (∑ n ∈ Icc 2 (N X - 1), pen X n) + 1/14) :
    4/7 * |R X| ≤ P X - Q X + 1/X := by
  have hx0 : 0 < X := by linarith
  have hn : 4 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hf := Nat.floor_le hx0.le
  have e (n : ℕ) (h1 : 0 < n) (h2 : n ≤ ⌊X⌋₊) : |Z X n| ≤ 1/2 :=
    hb n h1 ((Nat.cast_le.mpr h2).trans hf)
  have last : |triple X (N X)| ≤ 1/8 := by
    unfold triple N
    rw [abs_mul, abs_mul]
    have l := e (⌊X⌋₊-1-1) (by omega) (by omega)
    have m := e (⌊X⌋₊-1) (by omega) (by omega)
    have r := e (⌊X⌋₊-1+1) (by omega) (by omega)
    convert mul_le_mul (mul_le_mul l m (abs_nonneg _) (by norm_num)) r
      (abs_nonneg _) (by norm_num) using 1
    norm_num
  have hi : 2 ≤ N X := by unfold N; omega
  have eq : (∑ n ∈ Icc 2 (N X), triple X n) =
      (∑ n ∈ Icc 2 (N X - 1), triple X n) + triple X (N X) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ N X by omega)] using
      sum_Icc_succ_top (a:=2) (b:=N X - 1) (by omega) (triple X)
  rw [R,P,Q,abs_div,abs_of_pos hx0,← mul_div_assoc,← sub_div,← add_div,
    div_le_div_iff_of_pos_right hx0,eq]
  linarith [abs_add_le (∑ n ∈ Icc 2 (N X - 1), triple X n) (triple X (N X))]

theorem limit (hp : Tendsto P atTop (𝓝 (1/576 + 1/(49*12))))
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, 27/2458624 - ε ≤ Q X)
    (h : ∀ X : ℝ, 4 ≤ X → 4/7 * |R X| ≤ P X - Q X + 1/X) :
    ∀ᶠ X : ℝ in atTop, |R X| < 3/500 := by
  filter_upwards [hp.eventually (eventually_lt_nhds
    (show (1/576 + 1/(49*12):ℝ) < 1/576 + 1/(49*12) + 1/10000000 by norm_num)),
    hq (1/10000000) (by norm_num), eventually_gt_atTop (10000000:ℝ)] with X ha hb hx
  have hc : 1/X < 1/10000000 := one_div_lt_one_div_of_lt (by norm_num) hx
  linarith [h X (by linarith)]

end Ordinary

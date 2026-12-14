import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- An exact integer Gram certificate for the high block.
   Subtract eight squares. The remainder is strictly diagonally dominant.
   The rows below are witnesses only, and are checked with integer arithmetic. -/
namespace TfcHighBlock

private def coeffs : List ℤ := [307184, 201317, -158649, -43458, 63969, 13070, -30873, -3921, 16338, 313, -9026, 1373, 5043, -2231, -2781, 2656, 1479, -2818, -737, 2804, 327, -2664, -110, 2436, -1]

private def freq (d : ℕ) : ℤ :=
  coeffs.getD d 0 * (if d = 0 then 7344490 else 3672245)

private def input (i j : ℕ) : ℤ :=
  (if i = j then ((i : ℤ) + 4) * 734449000000 - 110167350000 -
    (if 21 ≤ i then 154260000000 else 0) else 0) -
  (freq (i - j + (j - i)) - freq (i + j + 8))

private def rows : List (List ℤ) :=
  [[791902, 0, 0, 0, 0, 0, 0, 0],
   [-932105, 632136, 0, 0, 0, 0, 0, 0],
   [693838, -138440, 1246576, 0, 0, 0, 0, 0],
   [207892, 1257474, -575686, 896868, 0, 0, 0, 0],
   [-273254, -163424, 593109, -140242, 1742848, 0, 0, 0],
   [-70954, -492393, 120655, 1439911, -412610, 1315681, 0, 0],
   [130269, 131589, -241981, -203616, 431454, -117464, 2154242, 0],
   [30499, 232913, -37913, -622907, 86876, 1244981, -376439, 1887853],
   [-68905, -95195, 116557, 182223, -178828, -191682, 335916, -109919],
   [-14519, -120602, 14499, 309514, -26765, -573234, 91466, 823632],
   [38438, 71149, -60659, -142455, 86697, 187678, -143126, -129383],
   [6636, 64119, -5343, -162213, 9212, 291431, -28484, -384374],
   [-21869, -55699, 32252, 112558, -44997, -151336, 72374, 135891],
   [-2008, -32896, 596, 83923, 2491, -149142, 8183, 191719],
   [12386, 45375, -16714, -82841, 24237, 116573, -39577, -111724],
   [-1020, 14645, 8767, -35319, -7505, 66115, 1388, -88027],
   [-6863, -25549, 9175, 52437, -13000, -76071, 21805, 75253],
   [13068, 10677, -13912, -15542, 11235, 12433, -8387, 233],
   [3418, 21410, -3881, -44177, 6169, 65063, -12410, -65687],
   [-13003, -14892, 13885, 26750, -11604, -32701, 10128, 25461],
   [-1516, -18525, 958, 38478, -2321, -57355, 7046, 58701],
   [12354, 16316, -13324, -31275, 11422, 41676, -10739, -37541],
   [510, 16228, 555, -33996, 230, 51193, -3949, -52941],
   [-11296, -16018, 12356, 31669, -10838, -43738, 10632, 41442],
   [5, -14145, -1249, 29936, 819, -45511, 2164, 47486],
   [0, 6, -7175, -4164, 7721, 6725, -7159, -6303],
   [0, 0, 3, -9972, -572, 18170, -394, -20780],
   [0, 0, 0, 4, -5132, -1307, 5498, 1560],
   [0, 0, 0, 0, 2, -6799, -184, 9629],
   [0, 0, 0, 0, 0, 3, -4152, -616],
   [0, 0, 0, 0, 0, 0, 2, -4738],
   [0, 0, 0, 0, 0, 0, 0, 2]]

private def B (i k : ℕ) : ℤ := (rows.getD i []).getD k 0

private def total (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range n).map f).sum

private def R (i j : ℕ) : ℤ := input i j - total 8 (fun k => B i k * B j k)

private def margin (i : ℕ) : ℤ :=
  2 * R i i - total 45 (fun j => (R i j).natAbs)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
private theorem certificate : ∀ i : Fin 45, 0 < margin i.val := by
  decide +kernel

private theorem real_total (n : ℕ) (f : ℕ → ℤ) :
    (total n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  unfold total
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range,
    Finset.sum_range, Int.cast_sum]

private theorem symmR (i j : ℕ) : R i j = R j i := by
  by_cases hij : i = j
  · subst j
    rfl
  have he : (fun k => B i k * B j k) = (fun k => B j k * B i k) :=
    funext fun _ => mul_comm _ _
  unfold R input
  rw [he, ite_eq_right hij, ite_eq_right (Ne.symm hij), Nat.add_comm i j, Nat.add_comm (i - j)]

private theorem row_bound (i : Fin 45) :
    0 < 2 * (R i i : ℝ) - ∑ j : Fin 45, |(R i j : ℝ)| := by
  have h : 0 < (margin i.val : ℝ) := Int.cast_pos.mpr (certificate i)
  unfold margin at h
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, real_total,
    Int.natCast_natAbs, Int.cast_abs] at h
  exact h

private theorem dominant_pos {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, 0 < 2 * A i i - ∑ j, |A i j|) (z : Fin n → ℝ) (hz : z ≠ 0) :
    0 < ∑ i, ∑ j, z i * A i j * z j := by
  have hpos : 0 < ∑ i, (2 * A i i - ∑ j, |A i j|) * z i ^ 2 := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! hn
      exact hz (funext hn)
    exact ⟨i, Finset.mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩
  have hp (i j : Fin n) :
      (if i = j then 2 * A i i * z i ^ 2 else 0) -
        |A i j| * z i ^ 2 / 2 - |A j i| * z j ^ 2 / 2 ≤ z i * A i j * z j := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self (A i i)) (sq_nonneg (z i))]
    rw [ite_eq_right he, hs j i]
    have hb := neg_abs_le (z i * A i j * z j)
    rw [abs_mul, abs_mul] at hb
    have hc := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (|z i| - |z j|))
    rw [sub_sq, sq_abs, sq_abs] at hc
    nlinarith only [hb, hc]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hp i j
  have he : (∑ i, ∑ j, |A j i| * z j ^ 2 / 2) =
      ∑ i, ∑ j, |A i j| * z i ^ 2 / 2 := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  rw [he] at h
  apply lt_of_lt_of_le _ h
  simp only [sub_mul, Finset.sum_sub_distrib] at hpos
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  linarith only [hpos]

private theorem gram_nonneg {n m : ℕ} (C : Fin n → Fin m → ℝ) (z : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, z i * (∑ k, C i k * C j k) * z j := by
  have h : 0 ≤ ∑ k, (∑ i, z i * C i k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_le_of_eq h
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

set_option maxRecDepth 4000 in
private theorem input_pos (z : Fin 45 → ℝ) (hz : z ≠ 0) :
    0 < ∑ i : Fin 45, ∑ j : Fin 45, z i * (input i j : ℝ) * z j := by
  have hr := dominant_pos (fun i j : Fin 45 => (R i j : ℝ))
    (fun i j => congrArg (fun y : ℤ => (y : ℝ)) (symmR i j)) row_bound z hz
  have hg := gram_nonneg (fun (i : Fin 45) (k : Fin 8) => (B i k : ℝ)) z
  simp only [R, Int.cast_sub, real_total, Int.cast_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib] at hr
  exact lt_of_le_of_lt hg (sub_pos.mp hr)

private theorem freq_cast (d : ℕ) :
    (freq d : ℝ) = 734449000000 * ((coeffs.getD d 0 : ℝ) /
      (if d = 0 then 100000 else 200000)) := by
  unfold freq
  by_cases h : d = 0 <;> simp only [h, ite_true, ite_false, Int.cast_mul, Int.cast_ofNat] <;> ring

end TfcHighBlock

open TfcHighBlock

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.Q4HighBlockFinitePositive : (by
  classical
  exact
    let a : List ℤ := [307184, 201317, -158649, -43458, 63969, 13070, -30873, -3921, 16338, 313, -9026, 1373, 5043, -2231, -2781, 2656, 1479, -2818, -737, 2804, 327, -2664, -110, 2436, -1]
    let f : ℕ → ℝ := fun d => (a.getD d 0 : ℝ) / (if d=0 then 100000 else 200000)
    let P : Fin 45 → Fin 45 → ℝ := fun i j =>
      f (i.val-j.val+(j.val-i.val)) - f (i.val+j.val+8)
    let H : Fin 45 → Fin 45 → ℝ := fun i j =>
      (if i=j then (i.val : ℝ)+4-3/20-(if 21 ≤ Fin.val i then 180/857 else 0) else 0)-P i j
    ∀ z : Fin 45 → ℝ, z ≠ 0 →
      0 < Finset.univ.sum (fun i => Finset.univ.sum (fun j => z i * H i j * z j))) := by
  classical
  intro a f P H z hz
  have hscale (i j : Fin 45) : (input i j : ℝ) = 734449000000 * H i j := by
    change (input i j : ℝ) = 734449000000 *
      ((if i = j then (i.val : ℝ) + 4 - 3/20 - (if 21 ≤ i.val then 180/857 else 0)
        else 0) - ((coeffs.getD (i.val - j.val + (j.val - i.val)) 0 : ℝ) /
          (if i.val - j.val + (j.val - i.val) = 0 then 100000 else 200000) -
        (coeffs.getD (i.val + j.val + 8) 0 : ℝ) /
          (if i.val + j.val + 8 = 0 then 100000 else 200000)))
    unfold input
    rw [Int.cast_sub, Int.cast_sub (freq _) (freq _), freq_cast, freq_cast]
    by_cases he : i = j
    · rw [ite_eq_left (congrArg Fin.val he), ite_eq_left he]
      by_cases hk : 21 ≤ i.val <;> simp only [hk, ite_true, ite_false, Int.cast_sub, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, Int.cast_ofNat, Int.cast_zero] <;> ring
    · rw [ite_eq_right (mt Fin.ext he), ite_eq_right he, Int.cast_zero]
      ring
  have hp := input_pos z hz
  have heq : (∑ i : Fin 45, ∑ j : Fin 45, z i * (input i j : ℝ) * z j) =
      734449000000 * (∑ i, ∑ j, z i * H i j * z j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hscale]
    ring
  rw [heq] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailLane
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailPrice

/- SPDX-License-Identifier: Apache-2.0
   The last two payments after the initial four stages. The number of
   pairs of stages is arbitrary and does not enter the finite check. -/

open Set MeasureTheory
noncomputable section
namespace WuChen.Tail

def front (R n : ℕ) : ℝ → ℝ := billed R (profile R) n

def back (R n : ℕ) : ℝ → ℝ := step (point 200 3 13) R (front R n)

def dropIntegrand (n : ℕ) (v : ℝ) : ℝ :=
  front 0 n v / (v - 1) * (Real.log (v - 2) + 1 / 400)

def dropCost (n : ℕ) : ℝ :=
  4 / (58245 / 100000) * ∫ v in 3..point 200 3 13, dropIntegrand n v

def payCell (g h : ℝ) (n i : ℕ) : ℝ :=
  4 / (58245 / 100000) * (∫ u in point 200 2 i..point 200 2 (i + 1),
    back 0 n u / (u - 1) * (g + 1 / 400)) +
  4 * (∫ u in point 200 2 i..point 200 2 (i + 1), back 1 n u / u * h)

def payCost (G H : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 13 100, payCell (G i) (H i) n i

theorem front_regular (R n : ℕ) : Regular 3 (front R n) :=
  billed_regular (by positivity) (profile_regular R) n

theorem back_regular (R n : ℕ) : Regular (point 200 2 13) (back R n) := by
  have h := point_le 200 3 13
  exact step_regular (by linarith) (by positivity) ((front_regular R n).restrict h)
    (point_adjacent 200 13).le

theorem dropIntegrand_regular (n : ℕ) : Regular 3 (dropIntegrand n) := by
  have hf := front_regular 0 n
  have hi : ContinuousOn (fun w => front 0 n w / (w - 1)) (Ici 3) := by
    simpa only [add_zero] using weight_cont (by norm_num : (2 : ℝ) ≤ 3) le_rfl hf.cont
  have hl : ContinuousOn (fun w : ℝ => Real.log (w - 2)) (Ici 3) :=
    (show ContinuousOn (fun w : ℝ => w - 2) (Ici 3) by fun_prop).log
      fun w hw => show w - 2 ≠ 0 by linarith [show 3 ≤ w from hw]
  refine ⟨hi.mul (hl.add continuousOn_const), ?_⟩
  intro w hw
  exact mul_nonneg (div_nonneg (hf.nn w hw) (by linarith))
    (add_nonneg (Real.log_nonneg (by linarith)) (by norm_num))

theorem dropIntegrand_int (n i : ℕ) : IntervalIntegrable (dropIntegrand n) volume
    (point 200 3 i) (point 200 3 (i + 1)) :=
  ContinuousOn.intervalIntegrable_of_Icc (point_mono 200 3 (Nat.le_succ i))
    ((dropIntegrand_regular n).cont.mono fun _ hx => (point_le _ _ _).trans hx.1)

def roundNat (x y d : ℕ) : ℕ := x * y / d + 1

theorem roundNat_upper (x y d : ℕ) (hd : 0 < d) : (x : ℝ) * y ≤ d * (roundNat x y d : ℝ) := by
  exact_mod_cast (show x * y ≤ d * roundNat x y d from (Nat.lt_mul_div_succ _ hd).le)

def dropDebit (B : ℕ → ℕ) (i : ℕ) : ℕ :=
  roundNat (ordinate B 72 (400 + (i + 1))) (logNat 1000000000 (200 + (i + 1)) 200 + 2500000)
    (1000000000 * (400 + i))

def lineDebit (U V G H : ℕ → ℕ) (i : ℕ) : ℕ :=
  roundNat (U (i + 1 - 13)) (G i + 2500000) (1000000000 * (200 + i)) +
  roundNat (V (i + 1 - 13)) (H i * 58245) (100000000 * (400 + i))

theorem bill_credit {x y d : ℕ} (hd : 0 < d) :
    (x : ℝ) / 1000000000 / d * ((y : ℝ) / 1000000000 + 1 / 400) ≤
      (roundNat x (y + 2500000) (1000000000 * d) : ℝ) / 1000000000 := by
  have h := roundNat_upper x (y + 2500000) (1000000000 * d) (by positivity)
  push_cast at h
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp
  nlinarith only [h]

theorem bill_slope {x y d : ℕ} (hd : 0 < d) :
    4 * ((x : ℝ) / 1000000000 / d * ((y : ℝ) / 1000)) ≤
      4 / (58245 / 100000) * ((roundNat x (y * 58245) (100000000 * d) : ℝ) / 1000000000) := by
  have h := roundNat_upper x (y * 58245) (100000000 * d) (by positivity)
  push_cast at h
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp
  nlinarith only [h]

variable {R n i : ℕ} {B U V G H : ℕ → ℕ}

theorem front_covers (h : allOk (lane R B) 0 1400 = true) (n : ℕ) :
    Covers 200 3 (front R n) (fun i => units 1000000000 (ordinate B 72) (400 + i)) 1000 :=
  (lane_majorant h).bill (by norm_num) (by positivity) (profile_regular R) (profile_le R) n

theorem drop_log_le (i : ℕ) {x : ℝ} (hx : 3 ≤ x) (hxi : x ≤ point 200 3 (i + 1)) :
    Real.log (x - 2) ≤ (logNat 1000000000 (200 + (i + 1)) 200 : ℝ) / 1000000000 := by
  have h := logNat_upper (by norm_num : 0 < 1000000000) (by omega : 0 < 200 + (i + 1))
    (by norm_num : 0 < 200)
  have h' := (le_max_right _ _).trans h
  push_cast at h'
  refine (Real.log_le_log (by linarith : 0 < x - 2) ?_).trans h'
  unfold point at hxi
  push_cast at hxi
  linarith

theorem drop_cell_le (h : allOk (lane 0 B) 0 1400 = true) (n : ℕ) (hi : i < 13) :
    (∫ v in point 200 3 i..point 200 3 (i + 1), dropIntegrand n v) ≤
      units 1000000000 (dropDebit B) i := by
  let W := (logNat 1000000000 (200 + (i + 1)) 200 : ℝ) / 1000000000 + 1 / 400
  have hW : 0 ≤ W := by unfold W; positivity
  have hf := front_regular 0 n
  have hx := point_le 200 3 i
  have hxy := point_mono 200 3 (Nat.le_succ i)
  have hint : IntervalIntegrable (fun w => front 0 n w / (w - 1)) volume
      (point 200 3 i) (point 200 3 (i + 1)) := by
    simpa only [add_zero] using weight_int (by norm_num : (2 : ℝ) ≤ 3) le_rfl hf.cont hx hxy
  have hcell := cell_le (by norm_num : 0 < 200) (by norm_num : (2 : ℝ) ≤ 3)
    (le_refl (0 : ℝ)) hf (front_covers h n) (show i < 1000 by omega)
  have hj : (200 : ℝ) * (3 - 1 + 0) + i = ↑(400 + i : ℕ) := by push_cast; ring
  simp only [Nat.cast_ofNat] at hcell
  rw [hj] at hcell
  simp only [add_zero] at hcell
  calc
    _ ≤ ∫ v in point 200 3 i..point 200 3 (i + 1), front 0 n v / (v - 1) * W := by
      refine intervalIntegral.integral_mono_on hxy (dropIntegrand_int n i) (hint.mul_const W) ?_
      intro v hv
      have hv' := hx.trans hv.1
      exact mul_le_mul_of_nonneg_left (add_le_add_left (drop_log_le i hv' hv.2) _)
        (div_nonneg (hf.nn v hv') (by linarith))
    _ ≤ _ := by
      rw [intervalIntegral.integral_mul_const]
      exact (mul_le_mul_of_nonneg_right hcell hW).trans (bill_credit (d := 400 + i)
        (x := ordinate B 72 (400 + (i + 1))) (y := logNat 1000000000 (200 + (i + 1)) 200)
        (by omega))

theorem drop_le (h : allOk (lane 0 B) 0 1400 = true) (n : ℕ) :
    dropCost n ≤ 4 / (58245 / 100000) * ∑ i ∈ Finset.range 13, units 1000000000 (dropDebit B) i := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := point 200 3) (n := 13) (fun i _ => dropIntegrand_int n i)
  rw [show point 200 3 0 = 3 by norm_num [point]] at he
  unfold dropCost
  rw [← he]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ hi => drop_cell_le h n (Finset.mem_range.mp hi)) (by norm_num)

def backLane (R : ℕ) (B U : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (ChargeAt ((2 + R) * 200 + 13) (fun j => ordinate B 72 (400 + (13 + j))) U i)

theorem back_covers (h : allOk (lane R B) 0 1400 = true)
    (hu : allOk (backLane R B U) 0 87 = true) (n : ℕ) :
    Covers 200 (point 200 2 13) (back R n) (units 1000000000 U) 87 := by
  refine (lane_majorant h).bill_even (by norm_num) (by positivity)
    (profile_regular R) (profile_le R) n (by norm_num : 13 + 87 ≤ 1000) ?_
  refine shifted_charges (by norm_num) (by norm_num) ?_
  intro i hi
  exact of_decide_eq_true (allOk_mono hu (Nat.zero_le i) hi)

theorem back_cell_le
    (h : Covers 200 (point 200 2 13) (back R n) (units 1000000000 U) 87)
    (hl : 13 ≤ i) (hi : i < 100) :
    (∫ u in point 200 2 i..point 200 2 (i + 1), back R n u / (u - 1 + R)) ≤
      units 1000000000 U (i + 1 - 13) / ↑(200 * (1 + R) + i : ℕ) := by
  have hh := cell_le (by norm_num : 0 < 200) (point_le 200 2 13)
    (Nat.cast_nonneg (α := ℝ) R) (back_regular R n) h (show i - 13 < 87 by omega)
  have ha : (200 : ℝ) * (point 200 2 13 - 1 + R) + ↑(i - 13 : ℕ) =
      ↑(200 * (1 + R) + i : ℕ) := by
    rw [Nat.cast_sub hl]
    unfold point
    push_cast
    ring
  rw [point_add, point_add, show 13 + (i - 13) = i by omega,
    show 13 + (i - 13 + 1) = i + 1 by omega,
    show i - 13 + 1 = i + 1 - 13 by omega] at hh
  simp only [Nat.cast_ofNat] at hh
  rw [ha] at hh
  exact hh

theorem payCell_le
    (h₀ : Covers 200 (point 200 2 13) (back 0 n) (units 1000000000 U) 87)
    (h₁ : Covers 200 (point 200 2 13) (back 1 n) (units 1000000000 V) 87)
    (G H : ℕ → ℕ) (hl : 13 ≤ i) (hi : i < 100) :
    payCell (units 1000000000 G i) (units 1000 H i) n i ≤
      4 / (58245 / 100000) * units 1000000000 (lineDebit U V G H) i := by
  have p := back_cell_le h₀ hl hi
  have q := back_cell_le h₁ hl hi
  simp only [Nat.cast_zero, add_zero] at p
  simp only [Nat.cast_one, sub_add_cancel] at q
  have hG : 0 ≤ units 1000000000 G i + 1 / 400 := by unfold units; positivity
  have hH : 0 ≤ units 1000 H i := by unfold units; positivity
  have p' := (mul_le_mul_of_nonneg_right p hG).trans
    (bill_credit (d := 200 + i) (x := U (i + 1 - 13)) (y := G i) (by omega))
  have q' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q hH)
    (by norm_num : (0 : ℝ) ≤ 4)).trans
    (bill_slope (d := 400 + i) (x := V (i + 1 - 13)) (y := H i) (by omega))
  unfold payCell
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  refine (add_le_add (mul_le_mul_of_nonneg_left p' (by norm_num : (0 : ℝ) ≤ 4 / (58245 / 100000)))
    q').trans_eq ?_
  unfold units lineDebit
  rw [Nat.cast_add, Nat.cast_ofNat, add_div, ← mul_add]

theorem pay_le
    (h₀ : Covers 200 (point 200 2 13) (back 0 n) (units 1000000000 U) 87)
    (h₁ : Covers 200 (point 200 2 13) (back 1 n) (units 1000000000 V) 87)
    (G H : ℕ → ℕ) :
    payCost (units 1000000000 G) (units 1000 H) n ≤ 4 / (58245 / 100000) *
      ∑ i ∈ Finset.Ico 13 100, units 1000000000 (lineDebit U V G H) i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hi =>
    payCell_le h₀ h₁ G H (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2

def gather (A : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gather A a n + A (a + n)

theorem gather_eq (A : ℕ → ℕ) (a n : ℕ) :
    (∑ i ∈ Finset.Ico a (a + n), units 1000000000 A i) =
      (gather A a n : ℝ) / 1000000000 := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih, gather, Nat.cast_add, add_div]
    norm_num [units]

def lineOK (G H L M T : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (PriceOK 200 i 1000000000 (G i) (H i) (L i) (M i) (T i))

theorem line_certified {L M T : ℕ → ℕ} (h : allOk (lineOK G H L M T) 13 87 = true)
    (hl : 13 ≤ i) (hi : i < 100) :
    Price (point 200 2 i) (units 1000000000 G i) (units 1000 H i) := by
  have hs : PriceOK 200 i 1000000000 (G i) (H i) (L i) (M i) (T i) :=
    of_decide_eq_true (allOk_mono h hl hi)
  simpa only [point, units, Nat.cast_ofNat] using hs.price (by norm_num) (by omega) (by norm_num)

theorem full_cost {A : ℕ → ℕ}
    (h₀ : allOk (lane 0 A) 0 1400 = true) (h₁ : allOk (lane 1 B) 0 1400 = true)
    (hu : allOk (backLane 0 A U) 0 87 = true) (hv : allOk (backLane 1 B V) 0 87 = true)
    (hs : gather (dropDebit A) 0 13 + gather (lineDebit U V G H) 13 87 ≤ 1511457)
    (n : ℕ) :
    dropCost n + payCost (units 1000000000 G) (units 1000 H) n ≤ 1038 / 100000 := by
  have hd := drop_le h₀ n
  have hp := pay_le (back_covers h₀ hu n) (back_covers h₁ hv n) G H
  have ha := gather_eq (dropDebit A) 0 13
  have hb := gather_eq (lineDebit U V G H) 13 87
  rw [Nat.zero_add, Nat.Ico_zero_eq_range] at ha
  rw [show 13 + 87 = 100 by rfl] at hb
  rw [ha] at hd
  rw [hb] at hp
  have hh : (gather (dropDebit A) 0 13 : ℝ) + gather (lineDebit U V G H) 13 87 ≤ 1511457 := by
    exact_mod_cast hs
  linarith only [hd, hp, hh]

end WuChen.Tail

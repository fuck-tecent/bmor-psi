import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real

private def cap : ℕ → ℕ
  | 0 => 15001
  | 1 => 14278
  | 2 => 12718
  | 3 => 10535
  | 4 => 7987
  | 5 => 5343
  | 6 => 2852
  | 7 => 718
  | 8 => 920
  | 9 => 1990
  | 10 => 2501
  | 11 => 2523
  | 12 => 2173
  | 13 => 1596
  | 14 => 942
  | 15 => 343
  | 16 => 106
  | 17 => 346
  | 18 => 375
  | 19 => 235
  | _ => 0

set_option maxHeartbeats 5000000 in
private theorem tripleCheck : ∀ i j k : Fin 20,
    (362 < i.val^2 + j.val^2 + k.val^2 → cap i * cap j * cap k ≤ 50000000000) ∧
    (724 < i.val^2 + j.val^2 + k.val^2 → cap i * cap j * cap k ≤ 1000000000) := by
  decide +kernel

private theorem angles :
    (0.809016 ≤ cos (π/5) ∧ cos (π/5) ≤ 0.809018) ∧
    (0.587784 ≤ sin (π/5) ∧ sin (π/5) ≤ 0.587787) ∧
    (0.309016 ≤ cos (2*(π/5)) ∧ cos (2*(π/5)) ≤ 0.309018) ∧
    (0.951055 ≤ sin (2*(π/5)) ∧ sin (2*(π/5)) ≤ 0.951058) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  have ha : 0.809016 ≤ cos (π/5) ∧ cos (π/5) ≤ 0.809018 := by
    rw [cos_pi_div_five]
    constructor <;> nlinarith
  have hc : 0.309016 ≤ cos (2*(π/5)) ∧ cos (2*(π/5)) ≤ 0.309018 := by
    rw [cos_two_mul]
    have hh := quadratic_root_cos_pi_div_five
    constructor <;> linarith [ha.1, ha.2]
  refine ⟨ha, ?_, hc, ?_⟩
  · have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π/5 by linarith [pi_pos])
      (by linarith [pi_pos])
    have he := sin_sq_add_cos_sq (π/5)
    have hh := quadratic_root_cos_pi_div_five
    constructor <;> nlinarith [ha.1, ha.2]
  · have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 2*(π/5) by linarith [pi_pos])
      (by linarith [pi_pos])
    have he := sin_sq_add_cos_sq (2*(π/5))
    constructor <;> nlinarith [hc.1, hc.2]

private theorem sinDiv (x : ℝ) :
    -(0.000001) ≤ sin x / π - sin x * 0.318310 ∧
    sin x / π - sin x * 0.318310 ≤ 0.000001 := by
  have hi : |1 / π - 0.318310| ≤ 0.000001 := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ pi_pos]
      linarith [Real.pi_lt_d6]
    · rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]
      linarith [Real.pi_gt_d6]
  rw [← abs_le, show sin x / π - sin x * 0.318310 = sin x * (1 / π - 0.318310) by ring,
    abs_mul]
  exact (mul_le_mul (abs_sin_le_one x) hi (abs_nonneg _) zero_le_one).trans (by norm_num)

private noncomputable def coef (k : ℕ) : ℝ :=
  if k = 0 then 3 / 20 else
    ((1 - (k : ℝ) / 20) * (1 + 2 * Real.cos (Real.pi * (k : ℝ) / 10)) +
      Real.sin (Real.pi * (k : ℝ) / 10) / Real.pi) / 20

set_option maxHeartbeats 5000000 in
private theorem coef_bound (k : ℕ) (hk : k ≤ 19) : |coef k| ≤ (cap k : ℝ) / 100000 := by
  obtain ⟨ha,hb,hc,hd⟩ := angles
  interval_cases k
  · norm_num [coef,cap]
  · have hs := sinDiv (π * ((1 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (1 : ℕ) ≠ 0), show π * ((1 : ℕ) : ℝ) / 10 = π/2 - (2*(π/5)) by norm_num <;> ring, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((2 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (2 : ℕ) ≠ 0), show π * ((2 : ℕ) : ℝ) / 10 = π/5 by norm_num <;> ring] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((3 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (3 : ℕ) ≠ 0), show π * ((3 : ℕ) : ℝ) / 10 = π/2 - (π/5) by norm_num <;> ring, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((4 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (4 : ℕ) ≠ 0), show π * ((4 : ℕ) : ℝ) / 10 = 2*(π/5) by norm_num <;> ring] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((5 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (5 : ℕ) ≠ 0), show π * ((5 : ℕ) : ℝ) / 10 = π/2 by norm_num <;> ring, cos_pi_div_two, sin_pi_div_two] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2]
  · have hs := sinDiv (π * ((6 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (6 : ℕ) ≠ 0), show π * ((6 : ℕ) : ℝ) / 10 = π - (2*(π/5)) by norm_num <;> ring, cos_pi_sub, sin_pi_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((7 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (7 : ℕ) ≠ 0), show π * ((7 : ℕ) : ℝ) / 10 = π - (π/2 - (π/5)) by norm_num <;> ring, cos_pi_sub, sin_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((8 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (8 : ℕ) ≠ 0), show π * ((8 : ℕ) : ℝ) / 10 = π - (π/5) by norm_num <;> ring, cos_pi_sub, sin_pi_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((9 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (9 : ℕ) ≠ 0), show π * ((9 : ℕ) : ℝ) / 10 = π - (π/2 - (2*(π/5))) by norm_num <;> ring, cos_pi_sub, sin_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((10 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (10 : ℕ) ≠ 0), show π * ((10 : ℕ) : ℝ) / 10 = π - (0) by norm_num <;> ring, cos_pi_sub, sin_pi_sub, cos_zero, sin_zero] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2]
  · have hs := sinDiv (π * ((11 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (11 : ℕ) ≠ 0), show π * ((11 : ℕ) : ℝ) / 10 = 2*π - (π - (π/2 - (2*(π/5)))) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_sub, sin_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((12 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (12 : ℕ) ≠ 0), show π * ((12 : ℕ) : ℝ) / 10 = 2*π - (π - (π/5)) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_sub, sin_pi_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((13 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (13 : ℕ) ≠ 0), show π * ((13 : ℕ) : ℝ) / 10 = 2*π - (π - (π/2 - (π/5))) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_sub, sin_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((14 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (14 : ℕ) ≠ 0), show π * ((14 : ℕ) : ℝ) / 10 = 2*π - (π - (2*(π/5))) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_sub, sin_pi_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((15 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (15 : ℕ) ≠ 0), show π * ((15 : ℕ) : ℝ) / 10 = 2*π - (π/2) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_two, sin_pi_div_two] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2]
  · have hs := sinDiv (π * ((16 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (16 : ℕ) ≠ 0), show π * ((16 : ℕ) : ℝ) / 10 = 2*π - (2*(π/5)) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]
  · have hs := sinDiv (π * ((17 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (17 : ℕ) ≠ 0), show π * ((17 : ℕ) : ℝ) / 10 = 2*π - (π/2 - (π/5)) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((18 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (18 : ℕ) ≠ 0), show π * ((18 : ℕ) : ℝ) / 10 = 2*π - (π/5) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ha.1, ha.2, hb.1, hb.2]
  · have hs := sinDiv (π * ((19 : ℕ) : ℝ) / 10)
    simp only [coef, ite_eq_right (by decide : (19 : ℕ) ≠ 0), show π * ((19 : ℕ) : ℝ) / 10 = 2*π - (π/2 - (2*(π/5))) by norm_num <;> ring, cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at hs ⊢
    norm_num only [cap, Nat.cast_ofNat] at ⊢
    rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, hc.1, hc.2, hd.1, hd.2]

theorem Conjectures.LonelyRunner.CosineTripleProductTwoCutoffs : (by
  classical
  exact
    let c : ℕ → ℝ := fun k =>
      if k = 0 then 3 / 20 else
        ((1 - (k : ℝ) / 20) * (1 + 2 * Real.cos (Real.pi * (k : ℝ) / 10)) +
          Real.sin (Real.pi * (k : ℝ) / 10) / Real.pi) / 20
    ∀ i j k : ℕ, i ≤ 19 → j ≤ 19 → k ≤ 19 →
      let w := i ^ 2 + j ^ 2 + k ^ 2
      (362 < w → |c i * c j * c k| ≤ 50 / 1000000) ∧
      (724 < w → |c i * c j * c k| ≤ 1 / 1000000)) := by
  classical
  intro c i j k hi hj hk w
  have h1 := coef_bound i hi
  have h2 := coef_bound j hj
  have h3 := coef_bound k hk
  have hb : |c i * c j * c k| ≤ (↑(cap i * cap j * cap k) : ℝ) / 1000000000000000 := by
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
      h3 (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans h1) ((abs_nonneg _).trans h2))).trans ?_
    push_cast
    exact le_of_eq (by ring)
  have ht := tripleCheck ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, by omega⟩
  constructor
  · intro hw
    have hn : cap i * cap j * cap k ≤ 50000000000 := ht.1 hw
    have hr : (↑(cap i * cap j * cap k) : ℝ) ≤ 50000000000 := by exact_mod_cast hn
    linarith only [hb, hr]
  · intro hw
    have hn : cap i * cap j * cap k ≤ 1000000000 := ht.2 hw
    have hr : (↑(cap i * cap j * cap k) : ℝ) ≤ 1000000000 := by exact_mod_cast hn
    linarith only [hb, hr]

import Conjectures.Goldbach.FnsTwistsAtTwo.QuarticSeparation

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux.FractionalRadical

open QuarticSeparation

variable {K Γ₀ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

private theorem val_int_le_one (n : ℤ) : v (n : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases n with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)

private theorem val_int_of_pow_dvd {n : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ n) :
    v (n : K) ≤ v (2 : K) ^ k := by
  obtain ⟨m, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, map_mul, map_pow]
  exact (mul_le_mul_of_nonneg_left (val_int_le_one v m) zero_le).trans_eq (mul_one _)

private theorem val_unit_int (h₂ : v (2 : K) < 1) (m : ℤ) : v (1 + 2 * (m : K)) = 1 := by
  apply v.map_one_add_of_lt
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (val_int_le_one v m) zero_le).trans_lt (by rwa [mul_one])

private theorem val_odd_int (h₂ : v (2 : K) < 1) {n : ℤ} (hn : n % 2 = 1) : v (n : K) = 1 := by
  rw [show n = 1 + 2 * (n / 2) by omega, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  exact val_unit_int v h₂ _

omit [CharZero K] in
private theorem val_zeta {z : K} (hz : z ^ 2 + z + 1 = 0) : v z = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
  rw [← map_pow, show z ^ 3 = 1 by linear_combination (z - 1) * hz, map_one]

omit [CharZero K] in
private theorem cube_difference_value (h₂ : v (2 : K) < 1) {x y : K} (hy : v y = 1)
    (hn : v (x - y) < 1) : v (x ^ 3 - y ^ 3) = v (x - y) := by
  have hx : v x ≤ 1 := by
    rw [show x = (x - y) + y by ring]
    exact v.map_add_le hn.le hy.le
  have hterm : v (x + 2 * y) ≤ 1 := by
    apply v.map_add_le hx
    rw [map_mul, hy, mul_one]
    exact h₂.le
  have hsmall : v ((x - y) * (x + 2 * y)) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hterm zero_le).trans_lt (by rwa [mul_one])
  have h₃ : v (3 * y ^ 2) = 1 := by
    rw [map_mul, map_pow, hy, one_pow, mul_one, show (3 : K) = 1 + 2 by norm_num, v.map_one_add_of_lt h₂]
  have hp : v (x ^ 2 + x * y + y ^ 2) = 1 := by
    rw [show x ^ 2 + x * y + y ^ 2 = (x - y) * (x + 2 * y) + 3 * y ^ 2 by ring]
    exact (v.map_add_eq_of_lt_right (hsmall.trans_eq h₃.symm)).trans h₃
  rw [show x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring, map_mul, hp, mul_one]

private theorem sq_sub_value (h₂ : v (2 : K) < 1) {x y : K} (hy : v y = 1)
    (hgap : v (x ^ 2 - y ^ 2) = v (2 : K)) : v (x - y) ^ 2 = v (2 : K) := by
  have h₂pos : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hval : v (2 * y) = v (2 : K) := by rw [map_mul, hy, mul_one]
  have hsum : x + y = (x - y) + 2 * y := by ring
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, map_mul] at hgap
  have hdom : v (2 : K) < v (x - y) := by
    by_contra! h
    have ht : v (x + y) ≤ v (2 : K) := by rw [hsum]; exact v.map_add_le h hval.le
    have hle : v (x - y) * v (x + y) ≤ v (2 : K) * v (2 : K) := by gcongr
    rw [hgap] at hle
    exact ((mul_lt_mul_of_pos_left h₂ h₂pos).trans_eq (mul_one _)).not_ge hle
  have hplus : v (x + y) = v (x - y) := by
    rw [hsum]
    exact v.map_add_eq_of_lt_left (hval.trans_lt hdom)
  rwa [hplus, ← pow_two] at hgap

/-- In the even-`a` rows, the first shifted radical has half the value of `2`
in additive valuation convention. -/
theorem even_a_radical_value (h₂ : v (2 : K) < 1) {a b : ℤ}
    (R : Resolvent (a : K) (b : K)) (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hη : R.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3) (hn : v (R.eta - 1) ≤ v (2 : K)) :
    v (R.r₁ - R.zeta) ^ 2 = v (2 : K) := by
  have ht : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hlt : v (2 : K) ^ 2 < v (2 : K) := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ ht h₂ (by decide : 1 < 2)
  have hzu := val_zeta v R.zeta_quadratic
  have hbu := val_odd_int v h₂ hb
  have hb₁ : v ((b : K) - 1) ≤ v (2 : K) := by
    rw [← Int.cast_one, ← Int.cast_sub]
    have h : (2 : ℤ) ^ 1 ∣ b - 1 := by change (2 : ℤ) ∣ _; omega
    simpa only [pow_one] using val_int_of_pow_dvd v h
  have hetaB : v (R.eta - (b : K)) ≤ v (2 : K) ^ 2 := by
    have h : v (R.eta - (b : K)) < 1 := by
      rw [show R.eta - (b : K) = (R.eta - 1) - ((b : K) - 1) by ring]
      exact (v.map_sub_le hn hb₁).trans_lt h₂
    rw [← cube_difference_value v h₂ hbu h, hη, add_sub_cancel_right, map_pow]
    have hₐ : (2 : ℤ) ^ 1 ∣ a := by change (2 : ℤ) ∣ _; omega
    have hvₐ : v (a : K) ≤ v (2 : K) := by simpa only [pow_one] using val_int_of_pow_dvd v hₐ
    exact pow_le_pow_left₀ zero_le hvₐ 2
  have hmain : v (R.zeta * (R.eta - (b : K))) < v (2 : K) := by
    rw [map_mul, hzu, one_mul]
    exact hetaB.trans_lt hlt
  apply sq_sub_value v h₂ hzu
  rcases (by omega : b % 4 = 1 ∨ b % 4 = 3) with hb₄ | hb₄
  · have hbsmall : v ((b : K) - 1) ≤ v (2 : K) ^ 2 := by
      rw [← Int.cast_one, ← Int.cast_sub]
      apply val_int_of_pow_dvd v
      change (4 : ℤ) ∣ _
      omega
    have hsmall : v (((b : K) - 1) * R.zeta ^ 2) < v (2 : K) := by
      rw [map_mul, map_pow, hzu, one_pow, mul_one]
      exact hbsmall.trans_lt hlt
    have hnorm : v (2 * (b : K) * R.zeta) = v (2 : K) := by
      rw [map_mul, map_mul, hbu, hzu, mul_one, mul_one]
    have heq : R.r₁ ^ 2 - R.zeta ^ 2 =
        R.zeta * (R.eta - (b : K)) + ((b : K) - 1) * R.zeta ^ 2 + 2 * (b : K) * R.zeta := by
      rw [R.r₁_sq]
      linear_combination -(b : K) * R.zeta_quadratic
    rw [heq]
    exact (v.map_add_eq_of_lt_right ((v.map_add_lt hmain hsmall).trans_eq hnorm.symm)).trans hnorm
  · have hbsmall : v ((b : K) + 1) ≤ v (2 : K) ^ 2 := by
      rw [← Int.cast_one, ← Int.cast_add]
      apply val_int_of_pow_dvd v
      change (4 : ℤ) ∣ _
      omega
    have hzsub : v (R.zeta - 1) = 1 := by
      rw [show R.zeta - 1 = R.zeta ^ 2 + 2 * R.zeta by linear_combination -R.zeta_quadratic]
      have ha' : v (R.zeta ^ 2) = 1 := by rw [map_pow, hzu, one_pow]
      have hsmall : v (2 * R.zeta) < 1 := by rw [map_mul, hzu, mul_one]; exact h₂
      exact (v.map_add_eq_of_lt_left (hsmall.trans_eq ha'.symm)).trans ha'
    have hsmall : v (((b : K) + 1) * (R.zeta - 1)) < v (2 : K) := by
      rw [map_mul, hzsub, mul_one]
      exact hbsmall.trans_lt hlt
    have heq : R.r₁ ^ 2 - R.zeta ^ 2 =
        R.zeta * (R.eta - (b : K)) + ((b : K) + 1) * (R.zeta - 1) + 2 := by
      rw [R.r₁_sq]
      linear_combination -R.zeta_quadratic
    rw [heq]
    exact v.map_add_eq_of_lt_right (v.map_add_lt hmain hsmall)

/-- For `b ≡ 2 (mod 4)` with odd `a`, the shifted first square root has
half the value of `2` in additive valuation convention. -/
theorem odd_a_even_b_radical_value (h₂ : v (2 : K) < 1) {a b : ℤ}
    (R : Resolvent (a : K) (b : K)) (ha : a % 2 = 1) (hb : b % 4 = 2)
    (hη : R.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3) (hn : v (R.eta - 1) ≤ v (2 : K)) :
    v (R.r₀ - 1) ^ 2 = v (2 : K) := by
  have ht : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  have hlt : v (2 : K) ^ 2 < v (2 : K) := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ ht h₂ (by decide : 1 < 2)
  have hbv : v (b : K) = v (2 : K) := by
    have he : b = 2 * (1 + 2 * (b / 4)) := by omega
    nth_rw 1 [he]
    rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, map_mul,
      val_unit_int v h₂, mul_one]
  have hD : (2 : ℤ) ^ 2 ∣ a ^ 2 + b ^ 3 - 1 := by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 1 + 2 * m := ⟨a / 2, by omega⟩
    obtain ⟨n, hn'⟩ : ∃ n : ℤ, b = 2 * n := ⟨b / 2, by omega⟩
    refine ⟨m + m ^ 2 + 2 * n ^ 3, ?_⟩
    rw [hm, hn']
    ring
  have hsmall : v (R.eta - 1) < v (2 : K) := by
    rw [← cube_difference_value v h₂ v.map_one (hn.trans_lt h₂), hη, one_pow,
      show (a : K) ^ 2 + (b : K) ^ 3 - 1 = ((a ^ 2 + b ^ 3 - 1 : ℤ) : K) by push_cast; rfl]
    exact (val_int_of_pow_dvd v hD).trans_lt hlt
  apply sq_sub_value v h₂ v.map_one
  rw [R.r₀_sq, one_pow, show -(b : K) + R.eta - 1 = (R.eta - 1) - (b : K) by ring]
  exact (v.map_sub_eq_of_lt_right (hsmall.trans_eq hbv.symm)).trans hbv

theorem special_radical_value (h₂ : v (2 : K) < 1) (R : Resolvent (-3 : K) (-1))
    (he : R.eta = 2) : v (R.r₁ - 1) ^ 2 = v (2 : K) := by
  apply sq_sub_value v h₂ v.map_one
  rw [R.r₁_sq, he, show -(-1 : K) + R.zeta * 2 - 1 ^ 2 = 2 * R.zeta by ring,
    map_mul, val_zeta v R.zeta_quadratic, mul_one]

/-- A half-integral value is outside the group generated by the value of `2`. -/
theorem not_integer_power_of_two (h₂ : v (2 : K) < 1) {x : K} (h : v x ^ 2 = v (2 : K))
    (n : ℤ) : v x ≠ v (2 : K) ^ n := by
  intro he
  have ht : 0 < v (2 : K) := zero_lt_iff.mpr ((map_ne_zero v).mpr (by norm_num))
  rw [he] at h
  have h' : v (2 : K) ^ (n * 2) = v (2 : K) ^ (1 : ℤ) := by
    rw [zpow_mul, zpow_one]
    change (v (2 : K) ^ n) ^ ((2 : ℕ) : ℤ) = _
    simpa only [zpow_natCast] using h
  have h'' := (zpow_right_strictAnti₀ ht h₂).injective h'
  omega

end Conjectures.Goldbach.FnsTwistsAtTwoAux.FractionalRadical

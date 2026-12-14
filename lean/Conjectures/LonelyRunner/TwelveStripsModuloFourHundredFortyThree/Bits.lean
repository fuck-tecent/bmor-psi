import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Defs

namespace Strip443

def rs (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, 65536 ^ j

theorem rs_identity (n : ℕ) : rs n * 65535 + 1 = 65536 ^ n := by
  simpa [rs] using geom_sum_mul_add (65535 : ℕ) n

theorem rs_div (n : ℕ) : (65536 ^ n - 1) / 65535 = rs n := by
  have h := rs_identity n
  omega

theorem rep_rs : rep = rs 443 := rs_div 443

theorem rs_add (m n : ℕ) : rs (m + n) = rs m + 65536 ^ m * rs n := by
  simp [rs, Finset.sum_range_add, pow_add, Finset.mul_sum]

theorem rep_split (i : ℕ) (hi : i < 443) :
    rep = 65536 ^ (i + 1) * rs (442 - i) + 65536 ^ i + rs i := by
  rw [rep_rs, show 443 = i + (1 + (442 - i)) by omega, rs_add, rs_add]
  simp [rs, pow_succ]
  ring

theorem mul_rep_digit (c i : ℕ) (hc : c < 65536) (hi : i < 443) :
    dig (c * rep) i = c := by
  have hp : 0 < 65536 ^ i := by positivity
  have hr := rs_identity i
  have hl : c * rs i < 65536 ^ i := by nlinarith
  unfold dig
  rw [rep_split i hi]
  have he : c * (65536 ^ (i + 1) * rs (442 - i) + 65536 ^ i + rs i) =
      65536 ^ i * (c * 65536 * rs (442 - i) + c) + c * rs i := by
    rw [pow_succ]
    ring
  rw [he, Nat.mul_add_div hp, Nat.div_eq_of_lt hl, add_zero]
  simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hc]

theorem base_pow (i : ℕ) : 65536 ^ i = 2 ^ (16 * i) := by
  rw [pow_mul]
  norm_num

theorem dig_and (a b i : ℕ) : dig (a &&& b) i = dig a i &&& dig b i := by
  unfold dig
  rw [base_pow, Nat.and_div_two_pow, show 65536 = 2 ^ 16 by norm_num,
    Nat.and_mod_two_pow]

theorem digit_bit (n i j : ℕ) (hj : j < 16) :
    Nat.testBit (dig n i) j = Nat.testBit n (16 * i + j) := by
  unfold dig
  rw [base_pow, show 65536 = 2 ^ 16 by norm_num,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hj, Nat.add_comm]

theorem good_digits {w : ℕ} (hw : good w = true) :
    w < 65536 ^ 443 ∧ ∀ j : ℕ, j < 443 → dig w j < 512 := by
  have hg : w < 65536 ^ 443 ∧ w &&& (65024 * rep) = 0 := by
    simpa [good] using hw
  refine ⟨hg.1, ?_⟩
  intro j hj
  have ha := congrArg (fun n => dig n j) hg.2
  rw [dig_and, mul_rep_digit 65024 j (by norm_num) hj] at ha
  have hz : dig w j &&& 65024 = 0 := by simpa [dig] using ha
  have hb : dig w j < 2 ^ 16 := by
    exact Nat.mod_lt _ (by norm_num)
  change dig w j < 2 ^ 9
  apply Nat.lt_pow_two_of_testBit
  intro t ht
  by_cases ht' : 16 ≤ t
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) ht'))
  · have hm : Nat.testBit 65024 t = true := by
      interval_cases t <;> norm_num [Nat.testBit_eq_decide_div_mod_eq] at ht ⊢
    have he := congrArg (fun n => Nat.testBit n t) hz
    simpa [hm] using he

theorem full_bit (i : ℕ) (hi : i < 443) :
    Nat.testBit (32768 * rep) (16 * i + 15) = true := by
  rw [← digit_bit _ i 15 (by omega), mul_rep_digit 32768 i (by norm_num) hi]
  decide

theorem dig_add_carry (x y i : ℕ) : ∃ e : ℕ, e ≤ 1 ∧
    dig (x + y) i = (dig x i + dig y i + e) % 65536 := by
  let e := if 65536 ^ i ≤ x % 65536 ^ i + y % 65536 ^ i then 1 else 0
  refine ⟨e, ?_, ?_⟩
  · dsimp [e]
    split <;> omega
  · unfold dig
    rw [Nat.add_div (by positivity)]
    dsimp [e]
    omega

theorem check_bound {w k mask c i : ℕ} (hc : check w k mask c = true)
    (hi : i < 443) (hm : Nat.testBit mask (16 * i + 15) = true)
    (hsmall : dig (conv w k) i < 32768) : dig (conv w k) i ≤ c := by
  have hg : c < 32768 ∧
      (conv w k + (32767 - c) * rep) &&& mask = 0 := by
    simpa [check] using hc
  have hb := congrArg (fun n => Nat.testBit n (16 * i + 15)) hg.2
  have hb' : Nat.testBit (conv w k + (32767 - c) * rep) (16 * i + 15) = false := by
    simpa [hm] using hb
  rw [← digit_bit _ i 15 (by omega)] at hb'
  obtain ⟨e, he, hd⟩ := dig_add_carry (conv w k) ((32767 - c) * rep) i
  rw [mul_rep_digit (32767 - c) i (by omega) hi] at hd
  have hs : dig (conv w k) i + (32767 - c) + e < 65536 := by omega
  rw [Nat.mod_eq_of_lt hs] at hd
  rw [hd, Nat.testBit_eq_decide_div_mod_eq] at hb'
  norm_num at hb'
  omega

end Strip443

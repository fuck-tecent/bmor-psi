import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Defs

namespace Strip443

theorem dig_shift (n k i : ℕ) :
    dig (n * 65536 ^ k) i = if k ≤ i then dig n (i - k) else 0 := by
  induction k generalizing i with
  | zero => simp [dig]
  | succ k ih =>
    cases i with
    | zero => simp [dig, pow_succ, ← Nat.mul_assoc]
    | succ i =>
      have he : dig (n * 65536 ^ (k + 1)) (i + 1) = dig (n * 65536 ^ k) i := by
        simp only [dig, pow_succ, ← Nat.mul_assoc]
        rw [Nat.mul_div_mul_right _ _ (by norm_num : 0 < 65536)]
      rw [he, ih]
      simp

theorem dig_low (n m k i : ℕ) (hi : i < k) :
    dig (n + m * 65536 ^ k) i = dig n i := by
  have he (z : ℕ) : dig z i = z % 65536 ^ (i + 1) / 65536 ^ i := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
    rfl
  rw [he, he]
  have hd : 65536 ^ (i + 1) ∣ m * 65536 ^ k := by
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow 65536 (by omega)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem dig_div (n k i : ℕ) :
    dig n (k + i) = dig (n / 65536 ^ k) i := by
  simp [dig, pow_add, Nat.div_div_eq_div_mul]

theorem dig_w_bound (w : ℕ) (hw : w < 65536 ^ 443)
    (hd : ∀ j : ℕ, j < 443 → dig w j < 512) (i : ℕ) : dig w i < 512 := by
  by_cases hi : i < 443
  · exact hd i hi
  · have hp : 65536 ^ 443 ≤ 65536 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hz : w / 65536 ^ i = 0 := Nat.div_eq_of_lt (hw.trans_le hp)
    simp [dig, hz]

set_option maxRecDepth 4096 in
theorem dig_duplicate (w t : ℕ) (hw : w < 65536 ^ 443) :
    dig (w * (1 + 65536 ^ 443)) t =
      if t < 443 then dig w t else dig w (t - 443) := by
  rw [Nat.mul_add, Nat.mul_one]
  by_cases ht : t < 443
  · simp only [ht, ite_true]
    exact dig_low w w 443 t ht
  · simp only [ht, ite_false]
    have he : t = 443 + (t - 443) := by omega
    rw [he, dig_div]
    have hq : (w + w * 65536 ^ 443) / 65536 ^ 443 = w := by
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hw, zero_add]
    rw [hq]
    rw [show 443 + (t - 443) - 443 = t - 443 by omega]

theorem dig_sum (f : ℕ → ℕ)
    (hd : ∀ j ∈ Finset.range 43, ∀ i : ℕ, dig (f j) i < 512) (i : ℕ) :
    dig (∑ j ∈ Finset.range 43, f j) i = ∑ j ∈ Finset.range 43, dig (f j) i := by
  have hb (t : ℕ) : (∑ j ∈ Finset.range 43, dig (f j) t) < 65536 := by
    have h := Finset.sum_le_sum (s := Finset.range 43)
      (f := fun j => dig (f j) t) (g := fun _ => 511)
      (fun j hj => Nat.le_sub_one_of_lt (hd j hj t))
    norm_num at h
    omega
  have hq (t : ℕ) : (∑ j ∈ Finset.range 43, f j) / 65536 ^ t =
      ∑ j ∈ Finset.range 43, f j / 65536 ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have he : (∑ j ∈ Finset.range 43, f j / 65536 ^ t) =
          65536 * (∑ j ∈ Finset.range 43, (f j / 65536 ^ t) / 65536) +
          ∑ j ∈ Finset.range 43, dig (f j) t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        exact (Nat.div_add_mod (f j / 65536 ^ t) 65536).symm
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, he,
        Nat.mul_add_div (by norm_num : 0 < 65536), Nat.div_eq_of_lt (hb t), add_zero]
      simp [Nat.div_div_eq_div_mul]
  rw [dig, hq, Finset.sum_nat_mod]
  change (∑ j ∈ Finset.range 43, dig (f j) i) % 65536 = _
  exact Nat.mod_eq_of_lt (hb i)

theorem dig_shift_duplicate (w a j i : ℕ) (hw : w < 65536 ^ 443) (hi : i < 443) :
    dig (w * (1 + 65536 ^ 443) * 65536 ^ (443 - (a*j % 443))) (443 + i) =
      dig w ((i + a*j) % 443) := by
  have hr : a*j % 443 < 443 := Nat.mod_lt _ (by norm_num)
  rw [dig_shift, if_pos (by omega)]
  have he : 443 + i - (443 - a*j % 443) = i + a*j % 443 := by omega
  rw [he, dig_duplicate w _ hw]
  have hm : (i + a*j) % 443 = (i + a*j % 443) % 443 := by omega
  rw [hm]
  by_cases ht : i + a*j % 443 < 443
  · simp [ht, Nat.mod_eq_of_lt ht]
  · simp only [ht, if_false]
    have he : (i + a*j % 443) % 443 = i + a*j % 443 - 443 := by omega
    rw [he]

theorem conv_eq (w a i : ℕ) (hw : w < 65536 ^ 443)
    (hd : ∀ j : ℕ, j < 443 → dig w j < 512) (hi : i < 443) :
    dig (conv w (kernel a)) i = ∑ j ∈ Finset.range 43, dig w ((i + a*j) % 443) := by
  have hk : kernel a = ∑ j ∈ Finset.range 43, 65536 ^ (443 - (a*j % 443)) := by
    have he (l : List ℕ) :
        l.foldr (fun j t => 65536 ^ (443 - (a*j % 443)) + t) 0 =
          (l.map (fun j => 65536 ^ (443 - (a*j % 443)))).sum := by
      induction l with
      | nil => rfl
      | cons j l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
    unfold kernel
    rw [he]
    simpa only [List.toFinset_range] using (List.sum_toFinset (fun j => 65536 ^ (443 - (a*j % 443)))
      (List.nodup_range (n := 43))).symm
  unfold conv
  rw [← dig_div, hk, Finset.mul_sum]
  rw [dig_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact dig_shift_duplicate w a j i hw hi
  · intro j hj t
    rw [dig_shift]
    split
    · rw [dig_duplicate w _ hw]
      split <;> exact dig_w_bound w hw hd _
    · norm_num

end Strip443

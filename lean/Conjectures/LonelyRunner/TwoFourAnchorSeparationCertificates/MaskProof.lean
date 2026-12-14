import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Mask
namespace LR

lemma row4_eq (w i j x : ℕ) :
    row4 w i j x = taPack 401 (fun k => m4 w i j k x) := by
  unfold row4
  split
  · rename_i h
    rw [taOnes_eq]
    apply taP_ext
    intro k _
    unfold m4
    rw [ite_eq_left (by tauto)]
  · rename_i h
    have hc := taM_miss 0 401 x (fun j => 1024 ^ j)
      (fun q => taOnes (min 401 q)) (by decide) (fun q => by
        simp only [taOnes_eq, taPack, one_mul, Nat.sub_zero])
    simp only [Nat.zero_add] at hc
    change taMiss _ _ = taPack 401 (taM_gap x) at hc
    rw [hc,taOnes_eq,taP_sub _ _ _ ?_]
    · apply taP_ext
      intro k _
      unfold taM_gap m4
      split_ifs <;> first | decide | tauto
    · intro k _
      unfold taM_gap
      split <;> decide

lemma mask4_eq (w : ℕ) (L : List (ℕ × ℕ)) (x : ℕ) :
    mask4 w L x = taPack (401*L.length) (fun z =>
      let p := L.getD (z/401) (0,0)
      m4 w p.1 p.2 (Nat.mod z 401) x) := by
  induction L with
  | nil => simp [mask4,taPack]
  | cons a L ih =>
    change row4 w a.1 a.2 x + (mask4 w L x <<< 4010) = _
    have hs (r k : ℕ) : r <<< (10 * k) = r * 1024 ^ k := by
      rw [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ) ^ 10 = 1024 by decide]
    have ht (r : ℕ) : r <<< 4010 = r * 1024 ^ 401 := hs r 401
    rw [row4_eq,ih,ht]
    simp only [taPack,List.length_cons, Nat.mul_succ]
    rw [add_comm (401*L.length) 401, Finset.sum_range_add, Finset.sum_mul]
    apply congrArg₂ Nat.add
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      have em : Nat.mod i 401 = i := Nat.mod_eq_of_lt h
      simp only [Nat.div_eq_of_lt h,List.getD_cons_zero,em]
    · apply Finset.sum_congr rfl
      intro i _
      have eq : (401+i)/401=i/401+1 := by omega
      have em : Nat.mod (401+i) 401 = Nat.mod i 401 := by
        change (401+i) % 401 = i % 401
        omega
      rw [eq, List.getD_cons_succ,em,add_comm 401 i,pow_add,mul_assoc]

end LR

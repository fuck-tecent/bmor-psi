import Conjectures.Goldbach.FctQuartic.Sieve
namespace Quartic.Check
open FctNearCheck OAI.NumberTheory.Beal.Pair

variable {k len z m i j x y w : ℕ} {a b odd : Bool}

lemma strip_ok (hk : k ≠ 8) (hm : 0 < m) (hi : i < len)
    (h : relation a b (x^2) ((i+1)^k) z) :
    (strip k len z a b m).testBit i := by
  let u := if b then (m-z % m) % m else z % m
  let v := if a then m-yval k (i % m) % m else yval k (i % m) % m
  have hu : u < m := by unfold u; split <;> exact Nat.mod_lt _ hm
  have hv : v ≤ m := by unfold v; split; exact Nat.sub_le _ _; exact (Nat.mod_lt _ hm).le
  have hr : (v+u) % m = x^2 % m := by
    unfold v u
    have he : yval k (i % m) % m = (i+1)^k % m := by
      simp only [yval,beq_iff_eq,ite_eq_right (by omega : k ≠ 8)]
      rw [Nat.pow_mod (i % m + 1), Nat.mod_add_mod, ← Nat.pow_mod]
    rw [he]
    exact relation_mod hm h
  have hmtrx : (matrix 2 k m a).testBit (u*m + i % m) := by
    simp only [matrix,beq_iff_eq,ite_eq_right (by omega : k ≠ 8)]
    apply build_ok (Nat.mod_lt _ hm)
    apply double_ok (show v+u < m+m by omega)
    rw [hr,Nat.pow_mod]
    exact powers_ok (Nat.mod_lt _ hm)
  unfold strip
  rw [copies_bit hm (by rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) (by
    rw [Nat.mul_succ]; have := Nat.mod_add_div len m; have := Nat.mod_lt len hm; omega)]
  rw [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt _ hm),
    Bool.true_and,Nat.testBit_shiftRight]
  exact hmtrx

lemma reject_ok (hc : Nat.Coprime y j) (ho : odd → j < y)
    (hi : i+1 = scale odd*y) (hx : 1 < x)
    (h : relation a b (x^2) ((i+1)^k) (term odd k j)) :
    reject odd k j a b i = false := by
  have he : (i+1) / scale odd = y := by
    rw [hi,Nat.mul_div_cancel_left _ (by cases odd <;> decide : 0 < scale odd)]
  have hv : (if a then term odd k j-(i+1)^k else
      if b then (i+1)^k-term odd k j else (i+1)^k+term odd k j) = x^2 := by
    rcases h with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> simp <;> omega
  have hd : (odd && y.ble j) = false := by
    cases odd
    · rfl
    simp only [Bool.true_and,Bool.eq_false_iff, ne_eq, Nat.ble_eq]
    exact (ho rfl).not_ge
  have hn := Nat.one_lt_pow (by decide : 2 ≠ 0) hx
  simp only [reject,he,hv,hd,hc.gcd_eq_one,Bool.false_or]
  have hh (t : ℕ) : ¬ (t^2 < x^2 ∧ x^2 < (t+1)^2) := by
    rintro ⟨h1,h2⟩
    rcases le_or_gt x t with h|h
    · exact h1.not_ge (Nat.pow_le_pow_left h _)
    · exact h2.not_ge (Nat.pow_le_pow_left h _)
  have hx0 : (x^2).ble 1 = false := by rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq]; exact hn.not_ge
  simp [hx0]
  intro hlt
  exact le_of_not_gt (fun hh' => hh _ ⟨hlt,hh'⟩)

lemma row_ok (hk : k ≠ 8) (hy : 0 < y) (hc : Nat.Coprime y j)
    (ho : odd → j < y) (hodd : Odd y) (hw : y ≤ w) (hx : 1 < x)
    (h : relation a b (x^2) ((scale odd*y)^k) (term odd k j))
    (hr : row odd k w j a b) : False := by
  let i := scale odd*y-1
  have hs : 0 < scale odd := by cases odd <;> decide
  have hi : i+1 = scale odd*y := Nat.sub_add_cancel (Nat.mul_pos hs hy)
  have hi' : i < scale odd*w := by have := Nat.mul_le_mul_left (scale odd) hw; omega
  have hit : (copies (2*scale odd) (w/2+1) (1 <<< (scale odd-1))).testBit i := by
    rw [copies_bit (by positivity) (by cases odd <;> decide)]
    · obtain ⟨l,hl⟩ := hodd
      have hm : i % (2*scale odd) = scale odd - 1 := by
        cases odd <;> simp [scale] at * <;> omega
      rw [hm,Nat.one_shiftLeft,Nat.testBit_two_pow]
      simp
    · cases odd <;> simp [scale] at hi' ⊢ <;> omega
  rw [←hi] at h
  have hm : ∀ m ∈ primes, 0 < m := by decide
  have ht := sift_bit (l:=primes) (fun m hmem => strip_ok hk (hm m hmem) hi' h)
    (show ((copies (2*scale odd) (w/2+1) (1 <<< (scale odd-1))) &&& low (scale odd*w)).testBit i by
      rw [Nat.testBit_and,hit,testBit_low hi'];rfl)
  unfold row at hr
  have hh := allBits_ok hr ht
  rw [zero_add,reject_ok hc ho hi hx h] at hh
  contradiction

end Quartic.Check

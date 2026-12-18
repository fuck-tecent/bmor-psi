import Conjectures.Goldbach.FctQuartic.SevenDescent

namespace Quartic.Grid

lemma odd_aux {a b y : ℕ} (ha : 0 < a) (hb : 0 < b) (hy : 1 < y)
    (hc : a.Coprime b) (hw : a+b ≤ 1157721) (ho : Odd (a+b))
    (he : (b:ℤ) * form false a b = (y:ℤ)^2) : False := by
  have hs : Odd (a^2+b^2) := by
    have h (n : ℕ) : n^2 % 2=n % 2 := by
      rw [sq,Nat.mul_mod];rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> decide
    rw [Nat.odd_iff,Nat.add_mod,h,h,←Nat.add_mod]
    exact Nat.odd_iff.mp ho
  apply descent (hc.cast (R:=ℤ)) (by omega : 1 < (y:ℤ)) he
  · simpa using hs
  · omega
  · change (a:ℤ).natAbs < 1157722;omega
  · change (b:ℤ).natAbs ≤ 1157721;omega
  · intro;omega

theorem oddCase {a b y : ℕ} (ha : Odd a) (hb : Odd b) (hy : 1 < y)
    (hc : a.Coprime b) (hw : a ≤ 1157721) (hlt : b < a)
    (he : a^7+b^7=2*y^2 ∨ a^7=b^7+2*y^2) : False := by
  have ha' := Nat.odd_iff.mp ha
  have hb' := Nat.odd_iff.mp hb
  let m := (a+b)/2
  let n := (a-b)/2
  have hm : 0 < m := by unfold m;omega
  have hn : 0 < n := by unfold n;omega
  have h1 : m+n=a := by unfold m n;omega
  have h2 : m=n+b := by unfold m n;omega
  have hco : m.Coprime n := by
    have d := Nat.gcd_dvd_left m n
    have e := Nat.gcd_dvd_right m n
    have h3 : m.gcd n ∣ a := h1 ▸ Nat.dvd_add d e
    have h4 : m.gcd n ∣ b := by
      have h := Nat.dvd_sub d e
      rwa [show m-n=b by omega] at h
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h3 h4)
  have ea : (a:ℤ) = (m:ℤ)+n := by omega
  have eb : (b:ℤ) = (m:ℤ)-n := by omega
  rcases he with h|h
  · apply odd_aux hn hm hy hco.symm (by omega) (by rwa [Nat.add_comm,h1])
    have h' : (a:ℤ)^7+(b:ℤ)^7=2*(y:ℤ)^2 := by exact_mod_cast h
    rw [ea,eb] at h'
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    rw [← h']
    simp only [form,sign,Bool.false_eq_true,ite_false];ring
  apply odd_aux hm hn hy hco (by omega) (by rwa [h1])
  have h' : (a:ℤ)^7=(b:ℤ)^7+2*(y:ℤ)^2 := by exact_mod_cast h
  rw [ea,eb] at h'
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  simp only [form,sign,Bool.false_eq_true,ite_false]
  linear_combination h'

end Quartic.Grid

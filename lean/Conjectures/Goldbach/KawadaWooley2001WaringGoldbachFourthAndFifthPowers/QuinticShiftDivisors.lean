import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear

namespace KawadaWooley.QuinticShift
open Finset
noncomputable section

def dividedDiff (n l : ℕ) := 5*n^4+10*n^3*l+10*n^2*l^2+5*n*l^3+l^4

theorem shifted_fifth (n l : ℕ) :
    (n+l)^5=n^5+l*dividedDiff n l := by unfold dividedDiff; ring

theorem left_coprime {n l d : ℕ} (hn : n.Coprime l) (hd : d ∣ dividedDiff n l) :
    n.Coprime d := by
  apply Nat.Coprime.of_dvd_right hd
  have he : dividedDiff n l = l^4+(5*n^3+10*n^2*l+10*n*l^2+5*l^3)*n := by unfold dividedDiff; ring
  rw [Nat.Coprime,he,Nat.gcd_add_mul_right_right]
  exact (hn.pow_right 4).gcd_eq_one

theorem gcd_shift_divides_five {n l d : ℕ} (hn : n.Coprime l) (hd : d ∣ dividedDiff n l) :
    d.gcd l ∣ 5 := by
  have he : dividedDiff n l = (5*n^4)+(10*n^3+10*n^2*l+5*n*l^2+l^3)*l := by unfold dividedDiff; ring
  have h := Nat.gcd_dvd_gcd_of_dvd_right l hd
  rw [he,Nat.gcd_add_mul_right_right,Nat.Coprime.gcd_mul_right_cancel_right 5 (hn.pow_left 4),Nat.gcd_comm l d] at h
  exact h.trans (Nat.gcd_dvd_right l 5)

/-- Every solution determines a fifth root of unity whose multiplication lifts n to n+l. -/
theorem exists_rotation {n l d : ℕ} (hn : n.Coprime l) (hd : d ∣ dividedDiff n l) :
    ∃ y : (ZMod d)ˣ, y^5=1 ∧ (y:ZMod d)*n=(n:ZMod d)+l := by
  let u := ZMod.unitOfCoprime n (left_coprime hn hd)
  have hu : (u:ZMod d) = n := rfl
  let t := ((n:ZMod d)+l)*(↑u⁻¹:ZMod d)
  have ht : t*(n:ZMod d) = (n:ZMod d)+l := by
    have hc : (↑u⁻¹:ZMod d)*(n:ZMod d) = 1 := by rw [←hu]; simp
    dsimp only [t]
    rw [mul_assoc,hc,mul_one]
  have hpow : ((n:ZMod d)+l)^5=(n:ZMod d)^5 := by
    have h : (((n+l)^5:ℕ):ZMod d) = ((n^5+l*dividedDiff n l:ℕ):ZMod d) := congrArg (fun k : ℕ => (k:ZMod d)) (shifted_fifth n l)
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff ..).mpr hd,mul_zero,add_zero] using h
  have ht5 : t^5=1 := by
    dsimp only [t]
    rw [mul_pow,hpow,←hu,←mul_pow]
    simp
  let y : (ZMod d)ˣ := ⟨t,t^4,by simpa only [←pow_succ'] using ht5,by simpa only [←pow_succ] using ht5⟩
  exact ⟨y,Units.ext (by change t^5=1; exact ht5),ht⟩

theorem same_rotation {n m l d : ℕ} (hd : 0 < d) (y : (ZMod d)ˣ)
    (hn : (y:ZMod d)*n=(n:ZMod d)+l) (hm : (y:ZMod d)*m=(m:ZMod d)+l) :
    n ≡ m [MOD d / d.gcd l] := by
  have he : (l:ZMod d)*n=(l:ZMod d)*m := by
    linear_combination (m:ZMod d)*hn-(n:ZMod d)*hm
  have h : l*n ≡ l*m [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact he)
  exact h.cancel_left_div_gcd hd

end
end KawadaWooley.QuinticShift

import Conjectures.Goldbach.FctQuartic.TileBits
namespace Quartic.Tile
open OAI.NumberTheory.Beal
variable {q i j k u v r t d y : ℕ}

lemma off_eq (hp : 0 < q) (hd : 315*d ≡ 1 [MOD q]) (hr : r ≤ 1015) :
    ((315:ZMod q)*(off q d u r:ℕ)) = (u:ZMod q)-315*r := by
  have hh := (ZMod.natCast_eq_natCast_iff ..).mpr hd
  push_cast at hh
  unfold off
  change (315:ZMod q)*(((u*d+q*1015-r) % q:ℕ):ZMod q) = _
  rw [ZMod.natCast_mod,Nat.cast_sub (by omega)]
  push_cast
  rw [ZMod.natCast_self,zero_mul,add_zero,mul_sub,show (315:ZMod q)*(u*d)=u*(315*d) by ring,hh,mul_one]

lemma hit (hp : 0 < q) (hq : q ≤ 163) (hd : 315*d ≡ 1 [MOD q])
    (hr : r ≤ 1015) (ht : t ≤ 1015) (hi : i < 209) (hj : j < 1015)
    (he : xval r u i ^ 7 + 32*zval t v j ^ 7 = (y:ℤ)^2) :
    (filt r t u v (q,d)).testBit (i*1180+j) := by
  let a := off q d u r
  let b := off q d v t
  have ha : a < q := Nat.mod_lt _ hp
  have hb : b < q := Nat.mod_lt _ hp
  change (wide q >>> (a*1180+b)).testBit _ = _
  rw [Nat.testBit_shiftRight,show a*1180+b+(i*1180+j)=(a+i)*1180+(b+j) by ring]
  apply repeat_bit (k:=8) hp hq (by omega) _ (by omega) (by norm_num;omega)
  refine ⟨y,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  have h := congrArg (fun z : ℤ => (z:ZMod q)) he
  have hx : (a:ZMod q)*2520 + 1 + (i:ZMod q)*2520 = (xval r u i:ZMod q) := by
    unfold xval
    push_cast
    linear_combination 8 * off_eq (u:=u) hp hd hr
  have hz : ((b:ZMod q)+j)*315 = (zval t v j:ZMod q) := by
    unfold zval
    push_cast
    linear_combination off_eq (u:=v) hp hd ht
  push_cast at h ⊢
  rw [show ((a:ZMod q)+i)*2520+1=a*2520+1+(i:ZMod q)*2520 by ring,hx,hz,mul_comm _ (32:ZMod q)]
  exact h

lemma bits_bit (hr : r ≤ 1015) (ht : t ≤ 1015) (hi : i < 209) (hj : j < 1015)
    (he : xval r u i ^ 7 + 32*zval t v j ^ 7 = (y:ℤ)^2) :
    (bits r t u v).testBit (i*1180+j) := by
  have hp : ∀ z ∈ qs, 0 < z.1 ∧ z.1 ≤ 163 ∧ 315*z.2 % z.1 = 1 % z.1 := by decide
  have hs : start.testBit (i*1180+j) := by
    change (Pair.copies 1180 209 (Pair.low 1015)).testBit _ = _
    have hh : Pair.low 1015 < 2^1180 := by
      rw [Pair.low_eq]; exact lt_of_le_of_lt (Nat.sub_le ..) (Nat.pow_lt_pow_right (by decide) (by decide))
    rw [Pair.copies_bit (by decide) hh (by omega),
      show (i*1180+j) % 1180=j by omega]
    exact Pair.testBit_low hj
  unfold bits
  generalize qs = l at hp ⊢
  induction l with
  | nil => exact hs
  | cons z l ih =>
    change ((List.rec (motive := fun _ => ℕ) start (fun z _ w => w.land (filt r t u v z)) l) &&& filt r t u v z).testBit _ = _
    obtain ⟨a,b,c⟩ := hp z (.head ..)
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨ih (fun z hz => hp z (.tail _ hz)),hit a b c hr ht hi hj he⟩

lemma sound (hr : r ≤ 1015) (ht : t ≤ 1015) (hi : i < 209) (hj : j < 1015)
    (he : xval r u i ^ 7 + 32*zval t v j ^ 7 = (y:ℤ)^2)
    (hy : 1 < y) (hb : zval t v j ≠ 0)
    (hc : Nat.Coprime (xval r u i).natAbs (zval t v j).natAbs)
    (h : row r t u v) : False := by
  have hm := bits_bit hr ht hi hj he
  rw [row,show @allBits = @Pair.allBits from rfl] at h
  have hx : reject r t u v (0+(i*1180+j)) :=
    Pair.allBits_ok (p:=reject r t u v) (fuel:=18) (start:=0) h hm
  have hn : (y^2).ble 1 = false := by
    rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq];exact (Nat.one_lt_pow (by decide : 2 ≠ 0) hy).not_ge
  rw [zero_add,reject,show (i*1180+j)/1180=i by omega,show (i*1180+j) % 1180=j by omega,
    he,←Int.natCast_pow,Int.toNat_natCast] at hx
  simp [hb,hn,hc.gcd_eq_one] at hx
  generalize bisect 2 (y^2) 72 0 = w at hx
  rcases le_or_gt y w with h|h
  · exact hx.1.not_ge (Nat.pow_le_pow_left h _)
  exact hx.2.not_ge (Nat.pow_le_pow_left (by omega) _)
end Quartic.Tile

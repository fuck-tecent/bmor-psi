import Conjectures.Goldbach.FctQuartic.Tile
import Conjectures.Erdos.Oai14Beal.EdwardsPart01
import Conjectures.Goldbach.FctNear.Proof

namespace Quartic.Tile
open OAI.NumberTheory.Beal
variable {q i j k u v r t d : ℕ}

def OK (q i j : ℕ) : Prop :=
  ∃ y : ℕ, ((i*2520+1)^7 + (j*315)^7*32) % q = y^2 % q

lemma stripe_bit (hp : 0 < q) (hj : j < 1180) (h : OK q i j) :
    (stripe q i).testBit j := by
  obtain ⟨y,he⟩ := h
  let a := (i*2520+1)^7 % q
  let b := ((j % q*315)^7*32) % q
  have ha : a < q := Nat.mod_lt _ hp
  have hb : b < q := Nat.mod_lt _ hp
  have hh : (b+a) % q = y^2 % q := by
    have hm : b = ((j*315)^7*32) % q :=
      (((Nat.mod_modEq j q).mul (Nat.ModEq.refl _)).pow 7).mul (Nat.ModEq.refl _)
    rw [hm,add_comm]; exact (Nat.add_mod ..).symm.trans he
  have hs : (sqr q).testBit ((b+a) % q * q) := by
    rw [hh,Nat.pow_mod y]
    apply Pair.unionBit (Nat.mod_lt y hp)
    change (1 <<< ((y % q)^2 % q*q)).testBit _ = _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow];simp
  have htab : (tab q).testBit (a*q+j % q) := by
    apply Pair.unionBit (Nat.mod_lt j hp)
    change (((sqr q ||| (sqr q <<< (q*q))) >>> (b*q)) <<< (j % q)).testBit _ = _
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,
      Nat.testBit_shiftRight,← Nat.add_mul]
    exact FctNearCheck.double_ok (by omega) hs
  have hcut : ((tab q >>> (a*q)) &&& low q) < 2^q := by
    have hh : ((tab q >>> (a*q)) &&& low q) ≤ low q := Nat.and_le_right
    change _ ≤ Pair.low q at hh
    rw [Pair.low_eq] at hh
    have := Nat.two_pow_pos q
    omega
  refine (Pair.copies_bit (k:=j) (n:=1180/q+1) hp hcut (by
    rw [Nat.mul_succ];have := Nat.mod_add_div 1180 q;have := Nat.mod_lt 1180 hp;omega)).trans ?_
  rw [Nat.testBit_and,Nat.testBit_shiftRight,htab,Bool.true_and]
  exact Pair.testBit_low (Nat.mod_lt j hp)

lemma pack_bit (hp : 0 < q) (hj : j < 1180) (h : OK q i j)
    {b n : ℕ} (h1 : b ≤ i) (h2 : i < b+n) (h3 : n ≤ 2^k) :
    (pack q k b n).testBit ((i-b)*1180+j) := by
  induction k generalizing b n with
  | zero =>
    rw [pow_zero] at h3
    have e : i = b := by omega
    subst b
    rw [Nat.sub_self,zero_mul,zero_add]
    change (stripe q i &&& low 1180).testBit j = _
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨stripe_bit hp hj h,Pair.testBit_low hj⟩
  | succ k ih =>
    change (Bool.rec (motive:=fun _ => ℕ)
      ((pack q k b (n/2)) ||| (pack q k (b+n/2) (n-n/2) <<< (n/2*1180)))
      (stripe q b &&& low 1180) (n.ble 1)).testBit _ = _
    rw [pow_succ] at h3
    by_cases hn : n ≤ 1
    · rw [Nat.ble_eq.mpr hn]
      have e : i = b := by omega
      subst b
      simp only [Nat.sub_self,zero_mul,zero_add]
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨stripe_bit hp hj h,Pair.testBit_low hj⟩
    have he : n.ble 1 = false := by rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq];exact hn
    rw [he]
    simp only [Nat.testBit_or,Bool.or_eq_true]
    by_cases hi : i < b+n/2
    · exact .inl (ih h1 hi (by omega))
    right
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show (i-b)*1180+j-n/2*1180=(i-(b+n/2))*1180+j by omega]
    exact ih (by omega) (by omega) (by omega)

noncomputable def repeatBand (q k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => Nat) (pack q 8 0 q) (fun i s =>
    Bool.rec (extend s ((q.mul 1180).shiftLeft i)) s ((q.add 209).ble (q.shiftLeft i))) k

lemma repeat_bit (hp : 0 < q) (hq : q ≤ 163) (hj : j < 1180) (h : OK q i j)
    (hi : i < q+209) (hi' : i < q*2^k) :
    (repeatBand q k).testBit (i*1180+j) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at hi'
    exact pack_bit (k:=8) hp hj h (b:=0) (n:=q) (by omega) (by omega) (by norm_num;omega)
  | succ k ih =>
    change (Bool.rec (motive:=fun _ => ℕ) (extend (repeatBand q k) ((q*1180) <<< k))
      (repeatBand q k) ((q+209).ble (q <<< k))).testBit _ = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,show q*1180*2^k=q*2^k*1180 by ring]
    rw [pow_succ,←mul_assoc] at hi'
    by_cases ht : q+209 ≤ q*2^k
    · rw [Nat.ble_eq.mpr ht]
      exact ih h hi (by omega)
    rw [show (q+209).ble (q*2^k) = false by rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq];exact ht]
    change (repeatBand q k ||| (repeatBand q k <<< (q*2^k*1180))).testBit _ = _
    simp only [Nat.testBit_or,Bool.or_eq_true]
    by_cases ht' : i < q*2^k
    · exact .inl (ih h hi ht')
    right
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show i*1180+j-q*2^k*1180=(i-q*2^k)*1180+j by omega]
    apply ih _ (by omega) (by omega)
    obtain ⟨y,hy⟩ := h
    refine ⟨y,Eq.trans ?_ hy⟩
    have hm : i-q*2^k ≡ i [MOD q] := by
      rw [Nat.ModEq,← Nat.add_mul_mod_self_left (i-q*2^k) q (2^k),Nat.sub_add_cancel (by omega)]
    exact (((hm.mul (Nat.ModEq.refl _)).add (Nat.ModEq.refl _)).pow 7).add (Nat.ModEq.refl _)
end Quartic.Tile

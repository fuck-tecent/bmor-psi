import Conjectures.Goldbach.FctQuartic.FormMask
import Conjectures.Erdos.Oai14Beal.EdwardsPart01

namespace Quartic.Forms
open OAI.NumberTheory.Beal Tile
variable {q a s t c : ℕ} {g n : Bool}

lemma evalArg (hp : 0 < q) :
    (arg g q c (s % q) : ZMod q) =
      (if g then -((c:ZMod q)*s^2)^2 else ((c:ZMod q)*s^2)^2) := by
  cases g
  · change (↑(((c*(s % q)^2)^2) % q):ZMod q) = ((c:ZMod q)*s^2)^2
    rw [ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_mod]
  change (↑(q-((c*(s % q)^2)^2) % q):ZMod q) = -((c:ZMod q)*s^2)^2
  rw [Nat.cast_sub (Nat.mod_lt _ hp).le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_mod]

def coeff (n : Bool) (q c : ℕ) : ℕ := Bool.rec c (q-c % q) n

lemma poly_ok (hp : 0 < q) (he : value g n c s a = (t:ℤ)^2) :
    (poly (a % q) (arg g q c (s % q))*coeff n q c) % q = (t % q)^2 % q := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have h := congrArg (fun z : ℤ => (z:ZMod q)) he
  have hn : (coeff n q c:ZMod q) = (if n then -(c:ZMod q) else (c:ZMod q)) := by
    cases n
    · rfl
    change (↑(q-c % q):ZMod q) = -(c:ZMod q)
    rw [Nat.cast_sub (Nat.mod_lt _ hp).le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
  let b := arg g q c (s % q)
  let x := (a % q)^2
  change (Nat.cast ((((x*7+b*35)*x+b^2*21)*x+b^3)*coeff n q c) : ZMod q) = _
  unfold x b
  push_cast
  rw [ZMod.natCast_mod,ZMod.natCast_mod,hn,evalArg hp]
  unfold value at h
  cases g <;> cases n <;> simp only [ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
    push_cast at h <;> rw [← h] <;> ring

lemma word_bit (hp : 0 < q) (he : value g n c s a = (t:ℤ)^2) (hpar : (a+s) % 2=1) :
    (word g n c q (s % q)).testBit (a % q) := by
  have hs : (squares q).testBit ((t % q)^2 % q) := by
    apply Pair.unionBit (Nat.mod_lt t hp)
    change (1 <<< ((t % q)^2 % q)).testBit _ = _
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow];simp
  have hok : Bool.rec (motive:=fun _ => ℕ) 1 ((a % q+s % q) % 2) (q.beq 16) = 1 := by
    by_cases h : q=16
    · subst q;change (a % 16+s % 16) % 2=1;omega
    rw [show q.beq 16 = false by rw [Bool.eq_false_iff,ne_eq,Nat.beq_eq];exact h]
  apply Pair.unionBit (Nat.mod_lt a hp)
  change (((squares q >>> ((poly (a % q) (arg g q c (s % q))*coeff n q c) % q)) &&&
    (Bool.rec (motive:=fun _ => ℕ) 1 ((a % q+s % q) % 2) (q.beq 16))) <<< (a % q)).testBit _ = _
  rw [poly_ok hp he,hok,Nat.testBit_shiftLeft,Nat.sub_self,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.add_zero,hs]
  simp

lemma mask_bit (hp : 0 < q) (he : value g n c s a = (t:ℤ)^2)
    (hpar : (a+s) % 2=1) (hw : a < width g) : (mask g n c s q).testBit a := by
  have hf (f : ℕ → ℕ) (k : ℕ) : force f k = f k := by cases k <;> rfl
  rw [mask,hf]
  let z := word g n c q (s % q)
  have h : z &&& low q < 2^q := by
    refine lt_of_le_of_lt Nat.and_le_right ?_
    change Pair.low q < _
    rw [Pair.low_eq];have := Nat.two_pow_pos q;omega
  refine (Pair.copies_bit (k:=a) (n:=width g/q+1) hp h (by
    rw [Nat.mul_succ];have := Nat.mod_add_div (width g) q;have := Nat.mod_lt (width g) hp;omega)).trans ?_
  rw [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨word_bit hp he hpar,Pair.testBit_low (Nat.mod_lt a hp)⟩

lemma excluded (ha : a ≠ 0) (ht : t ≠ 0) (hc : a.Coprime s)
    (he : value g n c s a = (t:ℤ)^2) (hpar : (a+s) % 2=1)
    (hw : a < width g) (h : row g n c s) : False := by
  have hq : ∀ q ∈ mods g n c, 0 < q := by unfold mods;split_ifs <;> decide
  have hm := Pair.sift_bit (fun q h => mask_bit (hq q h) he hpar hw) (Pair.testBit_low hw)
  rw [row,show @allBits = @Pair.allBits from rfl,show @sift = @Pair.sift ℕ from rfl] at h
  have hx := Pair.allBits_ok h hm
  rw [zero_add,reject,he,← Int.natCast_pow,Int.toNat_natCast] at hx
  simp [ha,ht,hc.gcd_eq_one] at hx
  generalize bisect 2 (t^2) 75 0 = w at hx
  rcases le_or_gt t w with h|h
  · exact hx.1.not_ge (Nat.pow_le_pow_left h _)
  exact hx.2.not_ge (Nat.pow_le_pow_left (by omega) _)
end Quartic.Forms

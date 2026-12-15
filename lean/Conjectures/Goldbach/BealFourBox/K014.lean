import Mathlib
import Conjectures.Goldbach.BealFourBox.I000
import Conjectures.Goldbach.BealFourBox.K001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
Specialize the Horner evaluations to Nat directly. Both identities are definitional.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Klein.SieveCommon
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair
def tile (period width mask : ℕ) : ℕ :=
  copies period (width/period + 1) (mask &&& low period) &&& low width
def bits (n : ℕ) (f : ℕ → Bool) : ℕ :=
  unionBits n fun i => bif f i then Nat.shiftLeft 1 i else 0
def memo (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.rec 0 (fun j _ => (f j).add 0) (i.add 1)
def loop (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n
def tasks {α : Type} (check : α → Bool) : List α → Prop :=
  List.rec True (fun a _ rest => check a = true ∧ rest)
def ifPower (d depth : ℕ) (x : ℤ) (k : ℕ → Bool) : Bool :=
  (x < 0) ||
  let n := x.toNat
  let a := bisect d n depth 0
  ((a^d == n) && k a) || (a^d < n && n < (a+1)^d)
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

-- OAI.NumberTheory.Beal.Klein.SieveSyzygy
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair
namespace Syzygy
def width := 262144
def tval (i : ℕ) : ℤ := (i : ℤ) - 163840
def localRow (n k mask : ℕ) (q h : ℤ) : ℕ :=
  memo (fun r =>
    tile k width (bits k fun i => maskTest n k mask q r (tval i)))
    (residue n h)
def initial (q h : ℤ) : ℕ :=
  localRow 4 4 mask4 q h &&& localRow 5 5 mask5 q h &&& localRow 9 3 mask9 q h
def squares (p : ℕ) : ℕ :=
  unionBits p fun i => 1 <<< (i^2 % p)
def poly (m q h t : ℕ) : ℕ :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q + m * (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b + m * ((c + t)*t))*t
def cellSlow (p m q h offset : ℕ) : ℕ :=
  bits p fun i =>
    (squares p).testBit (poly m q h (i+offset) % p)
def cell (p m q h offset : ℕ) : ℕ :=
  let a := Nat.add (Nat.add (Nat.add (Nat.pow h 7) (Nat.mul (Nat.mul 938 (Nat.pow h 5)) (Nat.pow q 3))) (Nat.mul (Nat.mul 9288 (Nat.pow h 3)) (Nat.pow q 6))) (Nat.mul (Nat.mul 23328 h) (Nat.pow q 9))
  let b := Nat.add (Nat.mul (Nat.mul 21 (Nat.pow h 4)) q) (Nat.mul m (Nat.add (Nat.mul (Nat.mul 612 (Nat.pow h 2)) (Nat.pow q 4)) (Nat.mul 3888 (Nat.pow q 7))))
  let c := Nat.mul (Nat.mul 66 h) (Nat.pow q 2)
  bits p fun i =>
    let t := Nat.add i offset
    let v := Nat.add a (Nat.mul (Nat.add b (Nat.mul m (Nat.mul (Nat.add c t) t))) t)
    (squares p).testBit (Nat.mod v p)
theorem cell_eq : cell = cellSlow := by rfl
def row (p : ℕ) (q h : ℤ) : ℕ :=
  memo (fun r =>
    tile p width (cell p (residue p (-1)) (residue p q) r (residue p (-163840))))
    (residue p h)
def sieve (q h : ℤ) : ℕ :=
  sift (fun p => row (max 1 p) q h)
    [7,11,13,16,17,19,23,25,29,31,37,41,43,47,53] (initial q h)
def key (a : InvData ℤ) : ℤ :=
  (a.q*249 + a.h)*width + a.t
def pivot : Tree (InvData ℤ) → ℤ :=
  Tree.rec key (fun _ _ _ r => r)
def lookup (a : InvData ℤ) : Tree (InvData ℤ) → Bool :=
  Tree.rec
    (fun b => decide (a = b))
    (fun l _ left right => if key a ≤ pivot l then left else right)
def known (a : InvData ℤ) : Bool :=
  lookup a candidates || decide (a ∈ exceptions)
def exactTest (q h t : ℤ) : Bool :=
  ifPower 2 32 (InvData.rhs q h t) fun j =>
    known ⟨q,h,t,j⟩
def checkRow (q h : ℤ) : Bool :=
  allBits (fun i => exactTest q h (tval i)) 18 0 (sieve q h)
def checkQ (k : ℕ) : Bool :=
  loop 249 fun i => checkRow ((k : ℤ) - 6) ((i : ℤ) - 124)
def Run : Prop := tasks checkQ (List.range 13)
end Syzygy
end OAI.NumberTheory.Beal.Klein.Sieve
end
end

-- OAI.NumberTheory.Beal.Klein.SieveVerifySyzygy
section
namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
-- Keep each of the independent kernel evaluations in a separate declaration.
set_option maxHeartbeats 16000000 in
private theorem test13_0 : checkQ 0 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_1 : checkQ 1 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_2 : checkQ 2 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_3 : checkQ 3 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_4 : checkQ 4 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_5 : checkQ 5 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_6 : checkQ 6 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_7 : checkQ 7 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_8 : checkQ 8 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_9 : checkQ 9 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_10 : checkQ 10 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_11 : checkQ 11 = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test13_12 : checkQ 12 = true := by
  decide +kernel
theorem verified : Run :=
  ⟨test13_0, test13_1, test13_2, test13_3, test13_4, test13_5, test13_6, test13_7, test13_8, test13_9, test13_10, test13_11, test13_12, True.intro⟩
end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
end

-- OAI.NumberTheory.Beal.Klein.SieveBoxes
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair
namespace Boxes
def width := 201
def size := width*width
def coord (i : ℕ) : ℤ := (i : ℤ) - 100
def lineSlow (p : ℕ) (A : Form ℕ) (offset y z : ℕ) : ℕ :=
  bits p fun x => A.q ⟨x+offset,y+offset,z⟩ % p == 0
def line (p : ℕ) (A : Form ℕ) (offset j z : ℕ) : ℕ :=
  let y := Nat.add j offset
  let b := Nat.mul 2 (Nat.add (Nat.mul A.xxxy y) (Nat.mul A.xxxz z))
  let c := Nat.mul 3 (Nat.add (Nat.mul (Nat.add (Nat.mul A.xxyy y) (Nat.mul (Nat.mul 2 A.xxyz) z)) y) (Nat.mul (Nat.mul A.xxzz z) z))
  let d := Nat.mul 2 (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.xyyy y) (Nat.mul (Nat.mul 3 A.xyyz) z)) y) (Nat.mul (Nat.mul (Nat.mul 3 A.xyzz) z) z)) y) (Nat.mul (Nat.mul (Nat.mul A.xzzz z) z) z))
  let e := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.yyyy y) (Nat.mul (Nat.mul 2 A.yyyz) z)) y) (Nat.mul (Nat.mul (Nat.mul 3 A.yyzz) z) z)) y) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 A.yzzz) z) z) z)) y) (Nat.mul (Nat.mul (Nat.mul (Nat.mul A.zzzz z) z) z) z)
  bits p fun i =>
    let x := Nat.add i offset
    let v := Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul A.xxxx x) b) x) c) x) d) x) e
    Nat.beq (Nat.mod v p) 0
theorem line_eq : line = lineSlow := by rfl
def plane (p : ℕ) (A : Form ℤ) (z : ℤ) : ℕ :=
  memo (fun r =>
    let block := unionBits p fun j =>
      let row := line p (A.map (residue p)) (residue p (-100)) j r
      (tile p width row) <<< (width*j)
    tile (width*p) size block)
    (residue p z)
def sieve (A : Form ℤ) (z : ℤ) : ℕ :=
  sift (fun p => plane (max 1 p) A z) [5,7,11,13,17] (low size)
def ifQuot (x d : ℤ) (k : ℤ → Bool) : Bool :=
  (d != 0) && (x == 0 || x % d != 0 || k (x/d))
def reject (b : Box) (P : Vec ℤ) : Bool :=
  (b.d % P.content != 0) ||
  (b.A.q P != 0) ||
  ifQuot (b.A.h P * b.d ^ 2) (b.g ^ 3) fun z =>
    ifQuot (b.A.t9 P * b.d ^ 6) (9 * b.g ^ 8) fun v =>
      ifPower 4 96 (z^7 - v^3) fun u =>
        u == 0 || u.gcd v.natAbs != 1
def checkPlane (b : Box) (z : ℤ) : Bool :=
  allBits
    (fun i => reject b ⟨coord (i % width), coord (i/width), z⟩)
    16 0 (sieve b.A z)
def check (b : Box) : Bool :=
  loop width fun i => checkPlane b (coord i)
def Run : Prop := tasks check boxes
end Boxes
end OAI.NumberTheory.Beal.Klein.Sieve
end
end

-- OAI.NumberTheory.Beal.Klein.SieveVerifyBoxes
section
namespace OAI.NumberTheory.Beal.Klein.Sieve.Boxes
-- Keep each of the independent kernel evaluations in a separate declaration.
set_option maxHeartbeats 16000000 in
private theorem test21_0 : check boxes[0] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_1 : check boxes[1] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_2 : check boxes[2] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_3 : check boxes[3] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_4 : check boxes[4] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_5 : check boxes[5] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_6 : check boxes[6] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_7 : check boxes[7] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_8 : check boxes[8] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_9 : check boxes[9] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_10 : check boxes[10] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_11 : check boxes[11] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_12 : check boxes[12] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_13 : check boxes[13] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_14 : check boxes[14] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_15 : check boxes[15] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_16 : check boxes[16] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_17 : check boxes[17] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_18 : check boxes[18] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_19 : check boxes[19] = true := by
  decide +kernel
set_option maxHeartbeats 16000000 in
private theorem test21_20 : check boxes[20] = true := by
  decide +kernel
theorem verified : Run :=
  ⟨test21_0, test21_1, test21_2, test21_3, test21_4, test21_5, test21_6, test21_7, test21_8, test21_9, test21_10, test21_11, test21_12, test21_13, test21_14, test21_15, test21_16, test21_17, test21_18, test21_19, test21_20, True.intro⟩
end OAI.NumberTheory.Beal.Klein.Sieve.Boxes
end

-- OAI.NumberTheory.Beal.Klein.SieveCommonProof
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair
theorem tile_bit {period width mask i : ℕ} (hp : 0 < period) (hi : i < width)
    (hb : mask.testBit (i % period)) :
    (tile period width mask).testBit i := by
  rw [tile, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, testBit_low hi⟩
  have hi' : i < period * (width/period + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div width period
    have := Nat.mod_lt width hp
    omega
  have hw : mask &&& low period < 2^period := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [low_eq]
    have := Nat.two_pow_pos period
    omega
  rw [copies_bit hp hw hi', Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hb, testBit_low (Nat.mod_lt i hp)⟩
theorem bits_bit {n i : ℕ} {f : ℕ → Bool} (hi : i < n) (h : f i) :
    (bits n f).testBit i := by
  unfold bits
  apply unionBit hi
  rw [h, Bool.cond_true]
  change (1 <<< i).testBit i = true
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self
theorem memo_eq (f : ℕ → ℕ) (i : ℕ) : memo f i = f i := rfl
theorem loop_ok {n i : ℕ} {f : ℕ → Bool} (h : loop n f) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (loop n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he ▸ h.2
    exact ih h.1 (by omega)
theorem tasks_ok {α : Type} {check : α → Bool} {l : List α} (h : tasks check l)
    {a : α} (ha : a ∈ l) : check a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    change check b = true ∧ tasks check l at h
    rcases List.mem_cons.mp ha with rfl | hm
    · exact h.1
    · exact ih h.2 hm
theorem cast_res {p : ℕ} (hp : 0 < p) (x : ℤ) : (residue p x : ZMod p) = x := by
  have h : (residue p x : ℤ) = x % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  simpa using congrArg (fun v : ℤ => (v : ZMod p)) h
theorem ifPower_ok {d depth y : ℕ} {x : ℤ} {k : ℕ → Bool}
    (h : ifPower d depth x k) (hd : d ≠ 0) (he : (y : ℤ)^d = x) :
    k y := by
  have h0 : ¬ x < 0 := by rw [← he]; exact not_lt_of_ge (pow_nonneg (by omega) _)
  have hn : y^d = x.toNat := by
    rw [← he, ← Nat.cast_pow, Int.toNat_natCast]
  unfold ifPower at h
  dsimp only at h
  generalize bisect d _ depth 0 = a at h
  simp [h0, ← hn] at h
  rcases h with ⟨ha,hk⟩ | ⟨h₁,h₂⟩
  · exact (Nat.pow_left_inj hd).mp ha ▸ hk
  · rcases le_or_gt y a with hy | hy
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₁).elim
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₂).elim
end OAI.NumberTheory.Beal.Klein.Sieve
end
end
end

-- OAI.NumberTheory.Beal.Klein.SieveSyzygyProof
section
namespace OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
open OAI.NumberTheory.Beal.Pair
variable {q h t j : ℤ}
private theorem residue_eq {p : ℕ} {x y : ℤ} (he : (x : ZMod p) = y) :
    residue p x = residue p y :=
  congrArg Int.toNat ((ZMod.intCast_eq_intCast_iff x y p).mp he)
private theorem local_bit {n k mask i : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hi : i < width) (hm : maskTest n k mask q h (tval i)) :
    (localRow n k mask q h).testBit i := by
  have hh : residue n (residue n h) = residue n h :=
    residue_eq (by rw [Int.cast_natCast, cast_res hn])
  have ht : residue k (tval (i % k)) = residue k (tval i) :=
    residue_eq (by simp [tval])
  rw [localRow, memo_eq]
  apply tile_bit hk hi
  apply bits_bit (Nat.mod_lt i hk)
  rw [maskTest, hh, ht]
  exact hm
private theorem initial_bit {i : ℕ} (hi : i < width)
    (ha : allowed q h (tval i)) : (initial q h).testBit i := by
  simp only [initial, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact local_bit (by decide) (by decide) hi ha.1
  · exact local_bit (by decide) (by decide) hi ha.2.1
  · exact local_bit (by decide) (by decide) hi ha.2.2
private theorem square_bit {p a : ℕ} (hp : 0 < p)
    (he : (a : ZMod p) = (j : ZMod p)^2) : (squares p).testBit (a % p) := by
  have : NeZero p := ⟨hp.ne'⟩
  let r := (j : ZMod p).val
  have hr : r < p := ZMod.val_lt _
  have hr' : (r : ZMod p) = j := ZMod.natCast_zmod_val _
  have h : a % p = r^2 % p := by
    rw [← ZMod.val_natCast, ← ZMod.val_natCast, he, Nat.cast_pow, hr']
  unfold squares
  apply unionBit hr
  rw [h, Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self
private theorem row_bit {p i : ℕ} (hp : 0 < p) (hi : i < width)
    (he : j^2 = InvData.rhs q h (tval i)) : (row p q h).testBit i := by
  rw [row, memo_eq]
  apply tile_bit hp hi
  rw [cell_eq]
  unfold cellSlow
  apply bits_bit (Nat.mod_lt i hp)
  apply square_bit (j := j) hp
  rw [← Int.cast_pow, he]
  simp [poly, cast_res hp, InvData.rhs, tval, sub_eq_add_neg]
private theorem sieve_bit {i : ℕ} (hi : i < width) (ha : allowed q h (tval i))
    (he : j^2 = InvData.rhs q h (tval i)) : (sieve q h).testBit i := by
  unfold sieve
  apply sift_bit _ (initial_bit hi ha)
  intro p _
  exact row_bit (by omega) hi he
private theorem lookup_ok {a : InvData ℤ} {t : Tree (InvData ℤ)}
    (hl : lookup a t) : a ∈ t := by
  change t.has a
  induction t with
  | leaf b =>
    change decide (a = b) = true at hl
    rw [Tree.has]
    exact of_decide_eq_true hl
  | node l r il ir =>
    change (if key a ≤ pivot l then lookup a l else lookup a r) = true at hl
    rw [Tree.has]
    split at hl
    · exact .inl (il hl)
    · exact .inr (ir hl)
private theorem known_ok {a : InvData ℤ} (hk : known a) :
    a ∈ candidates ∨ a ∈ exceptions := by
  rw [known, Bool.or_eq_true, decide_eq_true_eq] at hk
  exact hk.imp_left lookup_ok
theorem sound (hr : Run) : SiftGoal := by
  rintro ⟨q,h,t,j⟩
  dsimp only
  intro hq hh ht₀ ht₁ hj he ha
  have hc : checkRow q h = true := by
    let k := (q+6).toNat
    let l := (h+124).toNat
    have hk : k ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hl : l < 249 := by omega
    unfold Run at hr
    have hr' := tasks_ok hr hk
    unfold checkQ at hr'
    have hr'' := loop_ok hr' hl
    rw [show (k : ℤ) - 6 = q by omega, show (l : ℤ) - 124 = h by omega] at hr''
    exact hr''
  obtain ⟨i,hi,rfl⟩ : ∃ i < width, tval i = t :=
    ⟨(t+163840).toNat, by unfold width; omega, by unfold tval; omega⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, (k : ℤ) = j :=
    ⟨j.toNat, Int.toNat_of_nonneg hj⟩
  have hb := sieve_bit hi ha he
  unfold checkRow at hc
  have hp := allBits_ok hc hb
  rw [zero_add] at hp
  unfold exactTest at hp
  exact known_ok (ifPower_ok hp (by decide) he)
end OAI.NumberTheory.Beal.Klein.Sieve.Syzygy
end

-- OAI.NumberTheory.Beal.Klein.SieveBoxesProof
section
namespace OAI.NumberTheory.Beal.Klein.Sieve.Boxes
open OAI.NumberTheory.Beal.Pair
private theorem wpos : 0 < width := by decide
private theorem index_lt {i j n : ℕ} (hi : i < width) (hj : j < n) :
    width*j + i < width*n := by
  calc width*j + i < width*j + width := by omega
       _ = width * (j+1) := (Nat.mul_succ ..).symm
       _ ≤ width*n := Nat.mul_le_mul_left _ hj
private theorem plane_bit {p : ℕ} (hp : 0 < p) {A : Form ℤ} {z : ℤ}
    {i j : ℕ} (hi : i < width) (hj : j < width)
    (hq : A.q ⟨coord i, coord j, z⟩ = 0) :
    (plane p A z).testBit (width*j + i) := by
  have hj' := Nat.mod_lt j hp
  rw [plane, memo_eq]
  dsimp only
  apply tile_bit (Nat.mul_pos wpos hp) (index_lt hi hj)
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (index_lt hi hj')]
  apply unionBit hj'
  apply shift_test
  apply tile_bit hp hi
  rw [line_eq, lineSlow]
  apply bits_bit (Nat.mod_lt i hp)
  rw [beq_iff_eq, ← ZMod.val_natCast]
  have h := congrArg (fun n : ℤ => (n : ZMod p)) hq
  refine Eq.trans ?_ (@ZMod.val_zero p)
  apply congrArg ZMod.val
  simpa [Form.q, Form.map, cast_res hp, coord, sub_eq_add_neg] using h
private theorem sieve_bit {A : Form ℤ} {z : ℤ}
    {i j : ℕ} (hi : i < width) (hj : j < width)
    (hq : A.q ⟨coord i, coord j, z⟩ = 0) :
    (sieve A z).testBit (width*j + i) := by
  unfold sieve
  apply sift_bit _ (testBit_low (index_lt hi hj))
  intro p _
  exact plane_bit (by omega) hi hj hq
private theorem ifQuot_ok {x d y : ℤ} {k : ℤ → Bool} (h : ifQuot x d k)
    (hy : y ≠ 0) (he : x = y*d) : k y := by
  rw [ifQuot, Bool.and_eq_true] at h
  have hd : d ≠ 0 := by simpa using h.1
  simpa [he, hy, hd, Int.mul_ediv_cancel y hd] using h.2
private theorem reject_ok {b : Box} {P : Vec ℤ} (s : Solution)
    (h : reject b P)
    (hd : (P.content : ℤ) ∣ b.d)
    (hq : b.A.q P = 0)
    (hz : b.A.h P * b.d ^ 2 = s.z * b.g ^ 3)
    (hv : b.A.t9 P * b.d ^ 6 = 9 * s.v * b.g ^ 8) : False := by
  rw [reject, Int.emod_eq_zero_of_dvd hd, hq] at h
  simp only [bne_self_eq_false, Bool.false_or] at h
  have h' := ifQuot_ok h s.z0 hz
  rw [mul_comm 9, mul_assoc] at hv
  have h'' := ifQuot_ok h' s.v0 hv
  have hu : (s.u.natAbs : ℤ)^4 = s.z^7 - s.v^3 := by
    have he : Even (4 : ℕ) := ⟨2,rfl⟩
    rw [Int.natCast_natAbs, he.pow_abs]
    exact eq_sub_of_add_eq s.eqn
  have hf := ifPower_ok h'' (by decide) hu
  have hc : s.u.natAbs.gcd s.v.natAbs = 1 := s.gcd
  simp [s.u0, hc] at hf
private theorem index_exists {x : ℤ} (hx : x.natAbs ≤ 100) :
    ∃ i < width, coord i = x :=
  ⟨(x+100).toNat, by unfold width; omega, by unfold coord; omega⟩
theorem sound (hr : Run) : BoxGoal := by
  rintro b hb s ⟨x,y,z⟩
  dsimp only
  intro hx hy hz hd hq hh ht
  obtain ⟨i,hi,rfl⟩ := index_exists hx
  obtain ⟨j,hj,rfl⟩ := index_exists hy
  obtain ⟨k,hk,rfl⟩ := index_exists hz
  apply reject_ok s _ hd hq hh ht
  unfold Run at hr
  have hc := tasks_ok hr hb
  unfold check at hc
  have hc' := loop_ok hc hk
  unfold checkPlane at hc'
  have hp := allBits_ok hc' (sieve_bit hi hj hq)
  rwa [zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div wpos,
    Nat.div_eq_of_lt hi, add_zero] at hp
end OAI.NumberTheory.Beal.Klein.Sieve.Boxes
end

-- OAI.NumberTheory.Beal.Klein.Sieve
section
namespace OAI.NumberTheory.Beal.Klein.Sieve
theorem siftGoal : SiftGoal := Syzygy.sound Syzygy.verified
theorem boxGoal : BoxGoal := Boxes.sound Boxes.verified
end OAI.NumberTheory.Beal.Klein.Sieve
end

import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsChoices

/- SPDX-License-Identifier: Apache-2.0
   Local integer certificate for the finite path estimates. -/
namespace PS.DP.Cert
open Finset

def runMax (f : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => f l
  | n + 1 => max (f (l+n+1)) (runMax f l n)

theorem runMax_eq (f : ℕ → ℕ) (l n : ℕ) :
    runMax f l n = (Icc l (l+n)).sup f := by
  induction n with
  | zero => simp [runMax]
  | succ n h =>
    have hs : Icc l (l+n.succ) = insert (l+n+1) (Icc l (l+n)) := by
      ext i
      simp only [mem_insert, mem_Icc]
      omega
    rw [runMax, h, hs, sup_insert]

def fastPeak (f : ℕ → ℕ) (l r : ℕ) : ℕ :=
  let a := min 143 l
  let b := min 143 r
  if a ≤ b then runMax f a (b-a) else 0

theorem fastPeak_eq (f : ℕ → ℕ) (l r : ℕ) : fastPeak f l r = peak f l r := by
  unfold fastPeak peak
  dsimp only
  split
  next h => rw [runMax_eq, Nat.add_sub_of_le h]
  next h => rw [Icc_eq_empty_of_lt (lt_of_not_ge h), sup_empty]; rfl

def gain (t : Table) (o : Bool) (k i : ℕ) : ℕ :=
  let f := t (!o) (max (first (!o)) (k-40))
  let B := up (fastPeak f (i*(k+1)/(k+1-40)) ((i+1)*k/(k-40))) (k-40)
  let S := up (fastPeak f ((i*k-5760)/(k-40)) (((i+1)*(k+1)-5760)/(k+1-40))) (k-40)
  if o then oddStep k i B S else evenStep k i B S

theorem gain_eq (t : Table) (o : Bool) (k i : ℕ) : gain t o k i = inc t o k i := by
  simp only [gain, fastPeak_eq, inc, bcost, scost]

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) (i : ℕ) (hi : i<n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hl
    · exact he.symm ▸ h₁
    · exact ih h₂ hl

def verify (t : Table) (o : Bool) (a n : ℕ) :=
  every (fun j =>
    let k := a+j
    every (fun i => decide (t o (k+1) i + gain t o k i ≤ t o k i)) 144) n

def Good (t : Table) (o : Bool) (a b : ℕ) :=
  ∀ k i, a ≤ k → k < b → i < 144 → t o (k+1) i + inc t o k i ≤ t o k i

theorem checked {t : Table} {o : Bool} {a b : ℕ} (h : verify t o a (b-a) = true) :
    Good t o a b := by
  intro k i hk hb hi
  unfold verify at h
  have hj := every_spec h (k-a) (by omega)
  have he := of_decide_eq_true (every_spec hj i hi)
  rw [Nat.add_sub_of_le hk, gain_eq] at he
  exact he

theorem join {t : Table} {o : Bool} {a b c : ℕ} (h₁ : Good t o a b) (h₂ : Good t o b c) :
    Good t o a c := by
  intro k i hk hl hi
  rcases lt_or_ge k b with h | h
  · exact h₁ k i hk h hi
  · exact h₂ k i h hl hi

def readVal (w i : ℕ) : ℕ := (w >>> (25*i)) % 33554432

def fastRootPeak (f : ℕ → ℕ) (R x : ℕ) :=
  fastPeak f (144*(200-x-1)/(R+1)) (144*(200-x)/(R+1))

def fastRoot (t : Table) (X Y : ℕ) : ℕ :=
  let R := rmin X Y
  let f := t true (max 120 (40*R/(Y+1)))
  let v := if 7*(Y+1) ≤ R then up 1814 (4^(R/(Y+1)-7))
    else if X+1 ≤ 150 then min (fastRootPeak f R X) (fastRootPeak f R Y)
    else fastRootPeak f R X
  up ((if X < 136 then 32 else 16)*50*v) (X*Y*R)

theorem fastRoot_eq (t : Table) (X Y : ℕ) : fastRoot t X Y = rootFee t X Y := by
  simp only [fastRoot, fastRootPeak, fastPeak_eq, rootFee, rootNum, rootPeak]

def addRange (f : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addRange f l n + f (l+n)

theorem addRange_eq (f : ℕ → ℕ) (l n : ℕ) :
    addRange f l n = ∑ i ∈ Ico l (l+n), f i := by
  induction n with
  | zero => simp [addRange]
  | succ n h => rw [addRange, h, Nat.add_succ, sum_Ico_succ_top (by omega)]

def sumRows (t : Table) (a b : ℕ) :=
  addRange (fun y => addRange (fun x => fastRoot t x y) y (200-y)) a (b-a)

theorem sumRows_eq (t : Table) {a b : ℕ} (h : a ≤ b) (h' : b ≤ 200) :
    sumRows t a b = ∑ y ∈ Ico a b, ∑ x ∈ Ico y 200, rootFee t x y := by
  rw [sumRows, addRange_eq, Nat.add_sub_of_le h]
  refine sum_congr rfl fun y hy => ?_
  have hb := (mem_Ico.mp hy).2
  rw [addRange_eq, Nat.add_sub_of_le (show y ≤ 200 by omega)]
  exact sum_congr rfl fun x _ => fastRoot_eq _ _ _

theorem sumRows_join (t : Table) {a b c d e : ℕ} (h : a ≤ b) (h' : b ≤ c)
    (h'' : c ≤ 200) (hl : sumRows t a b = d) (hr : sumRows t b c = e) :
    sumRows t a c = d+e := by
  rw [← hl, ← hr, sumRows_eq t (h.trans h') h'', sumRows_eq t h (h'.trans h''),
    sumRows_eq t h' h'', sum_Ico_consecutive _ h h']

end PS.DP.Cert

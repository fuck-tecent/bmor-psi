namespace Ref939.Low

/-- Carry-free union of two halves, retaining only the low part. -/
def step (width u : Nat) : Nat :=
  ((u ||| (u >>> width)) &&& ((1 <<< width) - 1))

/-- Collapse up to 2^k layers onto their shared modulus m. -/
def fold (m : Nat) : Nat → Nat → Nat
  | 0, u => u
  | k+1, u => fold m k (step (m <<< k) u)

theorem step_hit {n i u : Nat} (hi : i < n)
    (hu : u.testBit i = true ∨ u.testBit (n+i) = true) :
    (step n u).testBit i = true := by
  rw [step, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact ⟨hu, decide_eq_true hi⟩

theorem fold_hit {m i : Nat} (hi : i < m) (k : Nat)
    {u j : Nat} (hj : j < 2^k) (hu : u.testBit (i+m*j) = true) :
    (fold m k u).testBit i = true := by
  induction k generalizing j u with
  | zero =>
    have e : j = 0 := by simp at hj; omega
    simpa [e,fold] using hu
  | succ k ih =>
    have lo (t : Nat) (ht : t < 2^k) : i+m*t < m <<< k := by
      have hh := Nat.mul_le_mul_left m ht
      rw [Nat.mul_succ] at hh
      rw [Nat.shiftLeft_eq]
      omega
    rw [fold]
    by_cases h : j < 2^k
    · exact ih h (step_hit (lo j h) (Or.inl hu))
    · rw [Nat.pow_succ] at hj
      have s : j - 2^k < 2^k := by omega
      refine ih s (step_hit (lo _ s) (Or.inr ?_))
      have e : m <<< k + (i + m*(j-2^k)) = i + m*j := by
        rw [Nat.shiftLeft_eq]
        have a : 2^k + (j-2^k) = j := by omega
        have t := congrArg (m * ·) a
        rw [Nat.mul_add] at t
        omega
      rwa [e]

theorem fold_mod {m p k u i : Nat} (hm : 0 < m) (hp : 0 < p) (hk : p ≤ 2^k)
    (hu : u.testBit (i % (m*p)) = true) :
    (fold m k u).testBit (i % m) = true := by
  have lt := Nat.mod_lt i (Nat.mul_pos hm hp)
  have hj : (i % (m*p)) / m < p := by
    rw [Nat.div_lt_iff_lt_mul hm,Nat.mul_comm p]
    exact lt
  refine fold_hit (Nat.mod_lt i hm) k (Nat.lt_of_lt_of_le hj hk) ?_
  have t := Nat.mod_add_div (i % (m*p)) m
  rw [Nat.mod_mod_of_dvd i (Nat.dvd_mul_right _ _)] at t
  rwa [t]

def tile (n b : Nat) := b ||| (b <<< n)

theorem tile_hit {x y n b : Nat} (h : b.testBit ((x+y) % n) = true) :
    (tile n b >>> (x % n)).testBit (y % n) = true := by
  rw [tile,Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true,Nat.mod_add_mod_eq]
  split
  · exact Or.inl h
  · right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), by simpa using h⟩

/-- Visit just the marked slots of a binary interval of size 2^d. -/
def verify (w : Nat) (f : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (fun start mask => mask.beq 0 || f start)
    (fun d next start mask =>
      let b := (1 <<< d)
      let count := w*b
      mask.beq 0 ||
        (next start (mask &&& ((1 <<< count)-1)) &&
          next (start+b) (mask >>> count)))

theorem verify_hit {w j i d start mask : Nat} {f : Nat → Bool}
    (ok : verify w f d start mask) (hi : i < 2^d) (hj : j < w)
    (hit : mask.testBit (w*i+j)) : f (start+i) := by
  have hm : mask.beq 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.beq_eq] at h
    rw [h,Nat.zero_testBit] at hit
    contradiction
  induction d generalizing i start mask with
  | zero =>
    have e : i = 0 := by simp at hi; omega
    change (mask.beq 0 || f start) = true at ok
    rw [hm,Bool.false_or] at ok
    rwa [e]
  | succ d ih =>
    change (mask.beq 0 || (verify w f d start (mask &&& ((1 <<< (w*(1 <<< d)))-1)) &&
      verify w f d (start+(1 <<< d)) (mask >>> (w*(1 <<< d))))) = true at ok
    rw [hm,Bool.false_or,Bool.and_eq_true,Nat.one_shiftLeft d] at ok
    by_cases low : i < 2^d
    · apply ih ok.1 low
      · rw [Nat.testBit_and,Bool.and_eq_true,Nat.one_shiftLeft,
          Nat.testBit_two_pow_sub_one]
        have lt := Nat.mul_le_mul_left w low
        rw [Nat.mul_succ] at lt
        exact ⟨hit,decide_eq_true (by omega)⟩
      · apply Bool.eq_false_iff.mpr
        intro h
        rw [Nat.beq_eq] at h
        have lt := Nat.mul_le_mul_left w low
        rw [Nat.mul_succ] at lt
        have q := congrArg (fun n => Nat.testBit n (w*i+j)) h
        change (mask &&& ((1 <<< (w*2^d))-1)).testBit (w*i+j) = Nat.testBit 0 (w*i+j) at q
        rw [Nat.testBit_and,hit,Bool.true_and,Nat.one_shiftLeft,
          Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Nat.zero_testBit] at q
        contradiction
    · rw [Nat.pow_succ] at hi
      have hs : i-2^d < 2^d := by omega
      have hhit : (mask >>> (w*2^d)).testBit (w*(i-2^d)+j) = true := by
        rw [Nat.testBit_shiftRight,← Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le (by omega)]
        exact hit
      have hh : (mask >>> (w*2^d)).beq 0 = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [Nat.beq_eq] at h
        rw [h,Nat.zero_testBit] at hhit
        contradiction
      have result := ih ok.2 hs hhit hh
      rwa [Nat.add_assoc,Nat.add_sub_of_le (by omega)] at result

structure Mask where
  p : Nat
  depth : Nat
  word : Nat

def Mask.valid (t : Mask) : Prop := 0 < t.p ∧ t.p ≤ 2^t.depth

def Mask.has (t : Mask) (m y : Nat) : Bool :=
  ((t.word >>> (y % (m*t.p))) &&& 1).beq 1

def Mask.hit (t : Mask) (m e : Nat) : Nat :=
  let n := m*t.p
  fold m t.depth (t.word &&& (tile n t.word >>> (e % n)))

theorem Mask.has_bit {t : Mask} {m y : Nat} (h : t.has m y) :
    t.word.testBit (y % (m*t.p)) = true := by
  rw [Mask.has, Nat.beq_eq] at h
  have q := congrArg (fun b => b.testBit 0) h
  simpa [Nat.testBit_and,Nat.testBit_shiftRight] using q

theorem Mask.hit_ok {t : Mask} {m y z e : Nat} (hm : 0 < m) (ht : t.valid)
    (hy : t.has m y) (hz : t.has m z) (eq : e+y=z) :
    (t.hit m e).testBit (y % m) = true := by
  apply fold_mod hm ht.1 ht.2
  rw [Nat.testBit_and,Bool.and_eq_true]
  rw [← eq] at hz
  exact ⟨has_bit hy,tile_hit (has_bit hz)⟩

def hasAll (m y : Nat) : List Mask → Bool
  | [] => true
  | t::ts => t.has m y && hasAll m y ts

def hits (m e : Nat) : List Mask → Nat
  | [] => (1 <<< m)-1
  | t::ts => t.hit m e &&& hits m e ts

theorem hits_ok {ts : List Mask} {m e y z : Nat}
    (hm : 0 < m) (ht : ∀ t ∈ ts, t.valid)
    (hy : hasAll m y ts) (hz : hasAll m z ts)
    (eq : e + y = z) : (hits m e ts).testBit (y % m) := by
  induction ts with
  | nil =>
    rw [hits,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ hm)
  | cons t ts ih =>
    simp only [hasAll,Bool.and_eq_true] at hy hz
    rw [hits,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨Mask.hit_ok hm (ht t (by simp)) hy.1 hz.1 eq, ?_⟩
    exact ih (fun a h => ht a (by simp [h])) hy.2 hz.2

/-- Read a short slice of the table, checking exact values after a modular hit. -/
def someAt (row : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  Nat.rec false (fun i prev => f (row i) || prev)

def allAt (row : Nat → Nat) (f : Nat → Bool) : Nat → Bool :=
  Nat.rec true (fun i prev => f (row i) && prev)

theorem all_of_some {row : Nat → Nat} {f : Nat → Bool} {y n : Nat}
    (hy : someAt row (Nat.beq y) n) (h : allAt row f n) : f y := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    change (Nat.beq y (row n) || someAt row (Nat.beq y) n) = true at hy
    change (f (row n) && allAt row f n) = true at h
    rw [Bool.or_eq_true,Nat.beq_eq] at hy
    rw [Bool.and_eq_true] at h
    rcases hy with rfl|hy
    · exact h.1
    exact ih hy h.2

structure Table where
  base : Nat
  m : Nat
  depth : Nat
  masks : List Mask
  index : Nat → Nat
  quot : Nat → Nat

def raw (B y : Nat) := (B-y)+(y-B)

namespace Table

variable (t : Table)

def valid : Prop :=
  0 < t.m ∧ t.m ≤ 2^t.depth ∧ ∀ w ∈ t.masks, w.valid

def size (r : Nat) := t.index (r+1) - t.index r

def entry (r i : Nat) := r+t.m*t.quot (t.index r+i)

def has (y : Nat) : Bool :=
  let r := y % t.m
  hasAll t.m y t.masks && someAt (t.entry r) (Nat.beq y) (t.size r)

def clear (e r : Nat) : Bool :=
  let s := (e+r) % t.m
  allAt (t.entry r) (fun y =>
    !((e.gcd (raw t.base y)).beq 1) ||
    allAt (t.entry s) (fun z => !((e+y).beq z)) (t.size s)) (t.size r)

def ok (e : Nat) := verify 1 (t.clear e) t.depth 0 (hits t.m e t.masks)

theorem safe {y z e : Nat} (hv : t.valid)
    (hy : t.has y) (hz : t.has z) (he : t.ok e)
    (cp : Nat.gcd e (raw t.base y) = 1) : e+y≠z := by
  intro eq
  simp only [has,Bool.and_eq_true] at hy hz
  have hit := hits_ok hv.1 hv.2.2 hy.1 hz.1 eq
  have hi := Nat.lt_of_lt_of_le (Nat.mod_lt y hv.1) hv.2.1
  have h := verify_hit (w:=1) (i:=y % t.m) (j:=0) (d:=t.depth) (start:=0)
    (mask:=hits t.m e t.masks) (f:=t.clear e) he hi (by decide) (by simpa using hit)
  rw [Nat.zero_add,clear] at h
  have hi' := all_of_some hy.2 h
  simp only [cp, Nat.add_mod_mod,eq] at hi'
  have hj : allAt (t.entry (z % t.m)) (fun a => !(z.beq a)) (t.size (z % t.m)) := hi'
  have hx := all_of_some hz.2 hj
  simp at hx

end Table

def signed (B n : Nat) := if n % 16 < 8 then B+n else B-n

def Accept (t : Table) (n : Nat) :=
  bif (n % 2).beq 0 then t.ok n else t.has (signed t.base n)

def avoids (k p : Nat) := !((k % (p*p)).beq 0)

def kept (k : Nat) :=
  avoids k 2 && avoids k 3 && avoids k 5 && avoids k 7 &&
  avoids k 11 && avoids k 13 && avoids k 17 && avoids k 19 &&
  avoids k 23 && avoids k 29 && avoids k 31 && avoids k 37 &&
  avoids k 41 && avoids k 43 && avoids k 47 && avoids k 53

def scan (B k a : Nat) (f : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec
    (fun i => B.ble (a.mul (i.pow k)) || f i)
    (fun b next i => B.ble (a.mul (i.pow k)) ||
      (next i && next (i.add (Nat.shiftLeft 1 b))))

def U (t : Table) (z w v d i : Nat) : Bool :=
  let a := z^7*w^6*v^5
  !kept (v*w*z) || scan t.base 4 a (fun u => Accept t (a*u^4)) d i

def V (t : Table) (z w : Nat) := scan t.base 5 (z^7*w^6) (fun v => U t z w v 15 1)

def W (t : Table) (z : Nat) := scan t.base 6 (z^7) (fun w => V t z w 12 1)

def Z (t : Table) := scan t.base 7 1 (fun z => W t z 10 1)

private theorem join {B k a d i : Nat} {f : Nat → Bool}
    (l : scan B k a f d i) (r : scan B k a f d (i+(1 <<< d))) :
    scan B k a f (d+1) i := by
  change (B.ble (a*i^k) || (scan B k a f d i &&
    scan B k a f d (i+(1 <<< d)))) = true
  simp only [l,r,Bool.and_true,Bool.or_true]

private theorem down {B k a i : Nat} {f : Nat → Bool} (ok : f i) :
    scan B k a f 0 i := by
  change (B.ble (a*i^k) || f i) = true
  simp only [ok,Bool.or_true]

variable {t : Table} {z w v d i : Nat}

theorem sU (l : U t z w v d i) (r : U t z w v d (i+(1 <<< d))) :
    U t z w v (d+1) i := by
  simp only [U,Bool.or_eq_true] at l r ⊢
  rcases l with h|l
  · exact Or.inl h
  rcases r with h|r
  · exact Or.inl h
  exact Or.inr (join l r)

theorem sV (l : V t z w d i) (r : V t z w d (i+(1 <<< d))) :
    V t z w (d+1) i := join l r

theorem sW (l : W t z d i) (r : W t z d (i+(1 <<< d))) :
    W t z (d+1) i := join l r

theorem sZ (l : Z t d i) (r : Z t d (i+(1 <<< d))) :
    Z t (d+1) i := join l r

theorem dV (h : U t z w i 15 1) : V t z w 0 i :=
  down (f := fun v => U t z w v 15 1) h

theorem dW (h : V t z i 12 1) : W t z 0 i :=
  down (f := fun w => V t z w 12 1) h

theorem dZ (h : W t i 10 1) : Z t 0 i :=
  down (f := fun z => W t z 10 1) h

end Ref939.Low

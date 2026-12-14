import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

namespace OddBox

-- Each segment stores an exponent, the first base and the number of bases.
inductive Runs where
  | seg (a l n : ℕ)
  | cat (s t : Runs)

def width : Runs → ℕ
  | .seg _ _ n => n
  | .cat s t => width s + width t

def val : Runs → ℕ → ℕ
  | .seg a l _, i => (l + i)^a
  | .cat s t, i => if i < width s then val s i else val t (i - width s)

def Has (s : Runs) (x : ℕ) := ∃ i, i < width s ∧ val s i = x

def gather (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (f n) ||| gather f n

def spread (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k+1, w, x => if n ≤ w then x else spread n k (w+w) (x ||| (x <<< w))

-- Repeat one period along a run, placing consecutive values w bits apart.
def pack (m w : ℕ) (f : ℕ → ℕ) : Runs → ℕ
  | .cat s t => pack m w f s ||| (pack m w f t <<< (w * width s))
  | .seg a l n =>
    let p := gather (fun i => f (((l+i)^a) % m) <<< (w*i)) (min n m)
    (spread (w*n) 18 (w*m) p) &&& ((1 <<< (w*n))-1)

def C : Runs := (.seg 3 96641 7391)
def D : Runs := (.seg 5 980 45)
def E : Runs := (.cat (.cat (.seg 7 137 5) (.seg 9 46 2)) (.cat (.seg 11 23 1) (.cat (.seg 15 10 1) (.seg 25 4 1))))
def F : Runs := (.cat D E)
def A : Runs := (.seg 3 2 104030)
def B : Runs := (.seg 4 2 5791)
def G : Runs := (.seg 5 2 1023)
def H : Runs := (.seg 6 2 321)
def I : Runs := (.cat (.cat (.cat (.cat (.cat (.seg 7 2 140) (.seg 8 2 75)) (.cat (.seg 9 2 46) (.cat (.seg 10 2 31) (.seg 11 2 22)))) (.cat (.cat (.seg 12 2 16) (.cat (.seg 13 2 13) (.seg 14 2 10))) (.cat (.seg 15 2 9) (.cat (.seg 16 2 7) (.seg 17 2 6))))) (.cat (.cat (.cat (.seg 18 2 5) (.seg 19 2 5)) (.cat (.seg 20 2 4) (.cat (.seg 21 2 4) (.seg 22 2 3)))) (.cat (.cat (.seg 23 2 3) (.cat (.seg 24 2 3) (.seg 25 2 3))) (.cat (.seg 26 2 2) (.cat (.seg 27 2 2) (.seg 28 2 2)))))) (.cat (.cat (.cat (.cat (.seg 29 2 2) (.seg 30 2 2)) (.cat (.seg 31 2 2) (.cat (.seg 32 2 1) (.seg 33 2 1)))) (.cat (.cat (.seg 34 2 1) (.cat (.seg 35 2 1) (.seg 36 2 1))) (.cat (.seg 37 2 1) (.cat (.seg 38 2 1) (.seg 39 2 1))))) (.cat (.cat (.cat (.seg 40 2 1) (.seg 41 2 1)) (.cat (.seg 42 2 1) (.cat (.seg 43 2 1) (.seg 44 2 1)))) (.cat (.cat (.seg 45 2 1) (.cat (.seg 46 2 1) (.seg 47 2 1))) (.cat (.seg 48 2 1) (.cat (.seg 49 2 1) (.seg 50 2 1)))))))
def J : Runs := (.cat H I)
def K : Runs := (.cat G J)
def M : Runs := (.cat B K)

-- For d = 0 the allowed values are all powers of exponent at least six in J.
def setBits (m : ℕ) : Runs → ℕ
  | .cat s t => setBits m s ||| setBits m t
  | .seg a l n => gather (fun i => 1 <<< ((l+i)^a % m)) n

def choices (m d : ℕ) := if d = 0 then setBits m J else gather (fun i => 1 <<< (i^d % m)) m

def comb (add : Bool) (m x y : ℕ) :=
  if add then (x+y) % m else (x+(m-y)) % m

def row (s : Runs) (add : Bool) (d m y : ℕ) :=
  pack m 1 (fun x => (choices m d >>> comb add m x y) &&& 1) s

def tab (s : Runs) (add : Bool) (d m : ℕ) :=
  gather (fun y => row s add d m y <<< (width s*y)) m

-- Bit i + width s * j represents the pair of indices i and j.
-- Cache rows by residue when the second axis is long.
def grid (s t : Runs) (add : Bool) (d m : ℕ) :=
  if m < width t ∧ width s < 10000 then
    pack m (width s) (fun y =>
      (tab s add d m >>> (width s*y)) &&& ((1 <<< width s)-1)) t
  else pack m (width s) (row s add d m) t

def sieve (s t : Runs) (add : Bool) (d : ℕ) : List ℕ → ℕ
  | [] => (1 <<< (width s * width t)) - 1
  | m :: ms => grid s t add d m &&& sieve s t add d ms

def bisect (d v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid^d ≤ v then bisect d v k mid hi else bisect d v k lo mid

def checkOne (s t : Runs) (add : Bool) (d i : ℕ) : Bool :=
  let x := val s (i % width s)
  let y := val t (i / width s)
  let v := if add then x+y else x-y
  !(Nat.beq (Nat.gcd x y) 1) || (!(Nat.beq d 0) && !(Nat.beq ((bisect d v 26 0 67108864)^d) v)) ||
    !(Nat.ble 4 v) || !(Nat.ble v (2^50))

-- Split the packed mask recursively, skipping empty halves.
def visit (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, k, u => Nat.beq u 0 || f k
  | h+1, k, u =>
    Nat.beq u 0 ||
    (visit f h k (u &&& ((1 <<< (1 <<< h)) - 1)) &&
     visit f h (k + (1 <<< h)) (u >>> (1 <<< h)))

def check (s t : Runs) (add : Bool) (d : ℕ) (ms : List ℕ) : Bool :=
  visit (checkOne s t add d) 27 0 (sieve s t add d ms)
def ms0 : List ℕ := [8191, 8209, 8221, 8231]
def ms2 : List ℕ := [16, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
def ms3 : List ℕ := [7, 9, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103]
def ms4 : List ℕ := [16, 5, 9, 13, 17, 29, 37, 41, 53, 61, 73]
def ms5 : List ℕ := [11, 25, 31, 41, 61, 71, 101, 131]

theorem gather_on {f : ℕ → ℕ} {i n k : ℕ} (hi : i < n)
    (h : (f i).testBit k = true) : (gather f n).testBit k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [gather, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : i = n
    · exact .inl (e ▸ h)
    · exact .inr (ih (by omega))

theorem shift_on {x i : ℕ} (k : ℕ) (h : x.testBit i = true) :
    (x <<< k).testBit (i+k) = true := by
  simp [Nat.testBit_shiftLeft, h]

theorem spread_on (k : ℕ) {n w x i r : ℕ} (hr : r < 2^k)
    (hu : i+w*r < n) (hx : x.testBit i = true) :
    (spread n k w x).testBit (i+w*r) = true := by
  induction k generalizing w x r i with
  | zero =>
    have h : r = 0 := by simpa using hr
    simp [spread, h, hx]
  | succ k ih =>
    rw [spread]
    split
    · have h : r = 0 := by
        by_contra hn
        have := Nat.mul_le_mul_left w (show 1 ≤ r by omega)
        omega
      simp [h, hx]
    · rw [pow_succ] at hr
      have e : i+w*r = (i+w*(r % 2))+(w+w)*(r/2) := by
        calc
          _ = i + w * (r % 2+2*(r/2)) := by rw [Nat.mod_add_div]
          _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_two, Nat.add_assoc]
      rw [e] at hu ⊢
      apply ih (by omega) hu
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases Nat.mod_two_eq_zero_or_one r with h|h
      · left
        simpa [h] using hx
      · right
        simpa [h] using shift_on w hx

theorem trim_on {x i n : ℕ} (hi : i < n) (h : x.testBit i = true) :
    (x &&& ((1 <<< n)-1)).testBit i = true := by
  simp [Nat.shiftLeft_eq, hi, h]

theorem pack_on (s : Runs) {m w i j : ℕ} {f : ℕ → ℕ}
    (hs : width s ≤ 2^18) (hm : 0 < m) (hi : i < width s) (hj : j < w)
    (h : (f (val s i % m)).testBit j = true) :
    (pack m w f s).testBit (j+w*i) = true := by
  induction s generalizing i with
  | cat s t ih it =>
    simp only [width] at hs hi
    rw [pack, Nat.testBit_or, Bool.or_eq_true]
    simp only [val] at h
    split at h
    · exact .inl (ih (by omega) (by omega) h)
    · right
      have e : j+w*i = (j+w*(i-width s))+w*width s := by
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      rw [e]
      exact shift_on _ (it (by omega) (by omega) h)
  | seg a l n =>
    simp only [width] at hs hi
    simp only [val] at h
    have hu : j+w*i < w*n := by
      have := Nat.mul_le_mul_left w (show i+1 ≤ n from hi)
      rw [Nat.mul_succ] at this
      omega
    have e : j+w*i = (j+w*(i % m))+(w*m)*(i/m) := by
      rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
    rw [pack]
    apply trim_on hu
    rw [e] at hu ⊢
    apply spread_on 18 (lt_of_le_of_lt (Nat.div_le_self i m) (by omega)) hu
    apply gather_on (i := i % m) (lt_min (lt_of_le_of_lt (Nat.mod_le _ _) hi) (Nat.mod_lt _ hm))
    apply shift_on
    have em : (l+i % m)^a % m = (l+i)^a % m := (Nat.ModEq.pow a (Nat.add_mod_mod l i m))
    rw [em]
    exact h

theorem single_on (k : ℕ) : ((1 : ℕ) <<< k).testBit k = true := by
  simp

theorem set_on (s : Runs) (m : ℕ) {i : ℕ} (hi : i < width s) :
    (setBits m s).testBit (val s i % m) = true := by
  induction s generalizing i with
  | seg a l n => exact gather_on (f := fun j => 1 <<< ((l+j)^a % m)) (i := i) hi (single_on _)
  | cat s t ih it =>
    rw [setBits, Nat.testBit_or, Bool.or_eq_true, val]
    simp only [width] at hi
    split
    · exact .inl (ih (by omega))
    · exact .inr (it (by omega))

def Allowed (d u : ℕ) := if d = 0 then Has J u else ∃ x, x^d = u

theorem choices_on {d u m : ℕ} (hm : 0 < m) (h : Allowed d u) :
    (choices m d).testBit (u % m) = true := by
  unfold Allowed at h
  unfold choices
  split
  · rw [ite_eq_left (by assumption)] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact set_on J m hi
  · rw [ite_eq_right (by assumption)] at h
    obtain ⟨x, rfl⟩ := h
    rw [Nat.pow_mod]
    exact gather_on (f := fun j => 1 <<< (j^d % m)) (Nat.mod_lt x hm) (single_on _)

def Relation (add : Bool) (x y u : ℕ) := if add then x+y = u else u+y = x

theorem comb_eq {x y u m : ℕ} {add : Bool} (hm : 0 < m) (h : Relation add x y u) :
    comb add m (x % m) (y % m) = u % m := by
  unfold Relation at h
  unfold comb
  split
  · rw [ite_eq_left (by assumption)] at h
    rw [← h, ← Nat.add_mod]
  · rw [ite_eq_right (by assumption)] at h
    rw [← h, Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod u, ← Nat.mod_add_mod y m (m-y % m),
      Nat.add_sub_of_le (Nat.mod_lt y hm).le, Nat.add_mod_mod, Nat.add_mod_right]

theorem grid_on (s t : Runs) {i j d m u : ℕ} {add : Bool}
    (hs : width s ≤ 2^18) (ht : width t ≤ 2^18)
    (hi : i < width s) (hj : j < width t) (hm : 0 < m)
    (hr : Relation add (val s i) (val t j) u) (hu : Allowed d u) :
    (grid s t add d m).testBit (i+width s*j) = true := by
  have hrow : (row s add d m (val t j % m)).testBit i = true := by
    unfold row
    simpa only [Nat.one_mul, Nat.zero_add] using
      (pack_on s (f := fun x => (choices m d >>> comb add m x (val t j % m)) &&& 1)
        hs hm hi (show 0 < 1 by decide) (by
          rw [Nat.testBit_and, Nat.testBit_one_zero, Nat.testBit_shiftRight, Nat.add_zero,
            comb_eq hm hr, choices_on hm hu]
          rfl))
  unfold grid
  split
  · apply pack_on _ ht hm hj hi
    apply trim_on hi
    rw [Nat.testBit_shiftRight, Nat.add_comm]
    unfold tab
    apply gather_on (Nat.mod_lt (val t j) hm)
    exact shift_on _ hrow
  · exact pack_on _ ht hm hj hi hrow

theorem sieve_on (s t : Runs) {i j d u : ℕ} {add : Bool} {ms : List ℕ}
    (hs : width s ≤ 2^18) (ht : width t ≤ 2^18)
    (hi : i < width s) (hj : j < width t) (hms : ∀ m ∈ ms, 0 < m)
    (hr : Relation add (val s i) (val t j) u) (hu : Allowed d u) :
    (sieve s t add d ms).testBit (i+width s*j) = true := by
  induction ms with
  | nil =>
    have h := Nat.mul_le_mul_left (width s) (show j+1 ≤ width t from hj)
    rw [Nat.mul_succ] at h
    rw [sieve, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  | cons m ms ih =>
    rw [sieve, Nat.testBit_and, grid_on s t hs ht hi hj (hms m (by simp)) hr hu,
      ih (fun p hp => hms p (by simp [hp]))]
    rfl

theorem visit_on (f : ℕ → Bool) (h : ℕ) {k u i : ℕ} (hi : i < 2^h)
    (hu : u.testBit i = true) (hv : visit f h k u = true) : f (k+i) = true := by
  induction h generalizing k u i with
  | zero =>
    have h : i = 0 := by simpa using hi
    rw [visit, Bool.or_eq_true, Nat.beq_eq] at hv
    rcases hv with rfl|hv
    · simp at hu
    · simpa [h]
  | succ h ih =>
    rw [visit, Bool.or_eq_true, Nat.beq_eq] at hv
    rcases hv with rfl|hv
    · simp at hu
    rw [Bool.and_eq_true, Nat.shiftLeft_eq 1 h, Nat.one_mul] at hv
    by_cases hle : i < 2^h
    · exact ih hle (trim_on hle hu) hv.1
    · rw [pow_succ] at hi
      have hbit : (u >>> (2^h)).testBit (i-2^h) = true := by
        rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega), hu]
      have := ih (by omega) hbit hv.2
      rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at this

theorem bisect_eq (n : ℕ) {lo hi x d : ℕ} (hd : 0 < d)
    (hl : lo ≤ x) (hh : x < hi) (hw : hi ≤ lo + 2^n) :
    bisect d (x^d) n lo hi = x := by
  induction n generalizing lo hi with
  | zero =>
    rw [bisect]
    simp only [pow_zero] at hw
    omega
  | succ n ih =>
    rw [pow_succ] at hw
    rw [bisect]
    split
    · apply ih _ hh (by omega)
      by_contra! h
      exact (Nat.not_le_of_lt ((Nat.pow_lt_pow_iff_left hd.ne').2 h)) (by assumption)
    · apply ih hl _ (by omega)
      by_contra! h
      exact absurd (Nat.pow_le_pow_left h d) (by assumption)

theorem checkOne_false (s t : Runs) {i j d u : ℕ} {add : Bool}
    (hi : i < width s) (hd : d = 0 ∨ 2 ≤ d)
    (hr : Relation add (val s i) (val t j) u) (hu : Allowed d u)
    (hl : 4 ≤ u) (hh : u ≤ 2^50) (hc : Nat.Coprime (val s i) (val t j)) :
    checkOne s t add d (i + width s*j) = false := by
  have hv : (if add then val s i + val t j else val s i - val t j) = u := by
    unfold Relation at hr
    split <;> split at hr <;> first | contradiction | omega
  have hb : (!(Nat.beq d 0) && !(Nat.beq ((bisect d u 26 0 67108864)^d) u)) = false := by
    rcases hd with rfl|hd
    · rfl
    rw [Allowed, ite_eq_right (by omega)] at hu
    obtain ⟨x, rfl⟩ := hu
    have hx : x < 67108864 := by
      by_contra! hn
      have := (Nat.pow_le_pow_left hn 2).trans (Nat.pow_le_pow_right (show 0 < x by omega) hd)
      omega
    rw [bisect_eq 26 (by omega) (Nat.zero_le x) hx (by decide)]
    simp
  have hc' : Nat.gcd (val s i) (val t j) = 1 := hc
  unfold checkOne
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left i j (show 0 < width s by omega),
    Nat.div_eq_of_lt hi, Nat.zero_add, hv, hb, hc']
  simp [Nat.ble_eq, hl]
  exact hh

theorem exclude {s t : Runs} {d x y u : ℕ} {add : Bool} {ms : List ℕ}
    (h : check s t add d ms = true)
    (bounds : width s ≤ 2^18 ∧ width t ≤ 2^18 ∧ width s * width t ≤ 2^27 ∧
      (d = 0 ∨ 2 ≤ d) ∧ ∀ m ∈ ms, 0 < m)
    (hx : Has s x) (hy : Has t y) (hu : Allowed d u)
    (hr : Relation add x y u) (hl : 4 ≤ u) (hh : u ≤ 2^50) (hc : Nat.Coprime x y) : False := by
  obtain ⟨hs, ht, hst, hd, hm⟩ := bounds
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  have hp := Nat.mul_le_mul_left (width s) (show j+1 ≤ width t from hj)
  rw [Nat.mul_succ] at hp
  have hbit := sieve_on s t hs ht hi hj hm hr hu
  have he := visit_on _ 27 (by omega) hbit (show visit _ _ _ _ = true from h)
  rw [Nat.zero_add, checkOne_false s t hi hd hr hu hl hh hc] at he
  contradiction

theorem cat_left {s t : Runs} {x : ℕ} (h : Has s x) : Has (.cat s t) x := by
  obtain ⟨i, hi, hx⟩ := h
  exact ⟨i, by rw [width]; omega, by rw [val, ite_eq_left hi, hx]⟩

theorem cat_right {s t : Runs} {x : ℕ} (h : Has t x) : Has (.cat s t) x := by
  obtain ⟨i, hi, hx⟩ := h
  refine ⟨width s + i, by rw [width]; omega, ?_⟩
  rw [val, ite_eq_right (by omega), Nat.add_sub_cancel_left, hx]

def covers (low a : ℕ) : Runs → Bool
  | .seg e l n => Nat.beq a e && (Nat.ble l 2 || Nat.ble ((l-1)^a) low) &&
    Nat.ble (2^50+1) ((l+n)^a)
  | .cat s t => covers low a s || covers low a t

def gap (low a : ℕ) :=
  let k := bisect a low 26 0 67108864
  Nat.ble (k^a) low && Nat.ble (2^50+1) ((k+1)^a)

def valid (low start : ℕ) (oddOnly : Bool) (s : Runs) (a : ℕ) :=
  Nat.ble (a+1) start || (oddOnly && Nat.beq (a % 2) 0) || covers low a s || gap low a

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && every f n

theorem every_get {f : ℕ → Bool} {n a : ℕ} (h : every f n = true)
    (ha : 0 < a) (han : a ≤ n) : f a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : a = n+1
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem covered {low x a : ℕ} {s : Runs} (hx : 1 < x)
    (hl : low < x^a) (hh : x^a ≤ 2^50) (h : covers low a s = true) : Has s (x^a) := by
  induction s with
  | cat s t ih it =>
    rw [covers, Bool.or_eq_true] at h
    exact h.elim (fun e => cat_left (ih e)) (fun e => cat_right (it e))
  | seg e l n =>
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨rfl, hl'⟩, hh'⟩ := h
    have hu : x < l+n := by
      by_contra! hn
      have := Nat.pow_le_pow_left hn a
      omega
    have hd : l ≤ x := by
      by_contra! hn
      have := Nat.pow_le_pow_left (show x ≤ l-1 by omega) a
      omega
    exact ⟨x-l, by rw [width]; omega, by rw [val, Nat.add_sub_of_le hd]⟩

theorem get_run {low start x a : ℕ} {oddOnly : Bool} {s : Runs}
    (hv : every (valid low start oddOnly s) 50 = true)
    (hx : 1 < x) (ha : 0 < a) (hs : start ≤ a)
    (ho : oddOnly = true → Odd a) (hl : low < x^a) (hh : x^a ≤ 2^50) : Has s (x^a) := by
  have han : a ≤ 50 := by
    by_contra! hn
    have := (Nat.pow_lt_pow_right (show 1 < 2 by decide) hn).trans_le (Nat.pow_le_pow_left hx a)
    omega
  have h := every_get hv ha han
  simp only [valid, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ((h|⟨e,he⟩)|hc)|hg
  · omega
  · obtain ⟨k,hk⟩ := ho e
    omega
  · exact covered hx hl hh hc
  · let k := bisect a low 26 0 67108864
    have h : k^a ≤ low ∧ 2^50+1 ≤ (k+1)^a := by
      simpa only [gap, Bool.and_eq_true, Nat.ble_eq] using hg
    rcases Nat.lt_or_ge k x with ht|ht
    · have := Nat.pow_le_pow_left (show k+1 ≤ x from ht) a
      omega
    · have := Nat.pow_le_pow_left ht a
      omega
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okCB3 : check C B false 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okCK3 : check C K false 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okBB3 : check B B true 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okBK3 : check B K true 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okKK3 : check K K true 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okCI2 : check C I false 2 ms2 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okFM2 : check F M false 2 ms2 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okEA2 : check E A false 2 ms2 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okFA3 : check F A false 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okFM3 : check F M false 3 ms3 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okFM4 : check F M false 4 ms4 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okFK5 : check F K false 5 ms5 = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem okFJ0 : check F J false 0 ms0 = true := by decide +kernel

theorem fitsM {x a : ℕ} (hx : 1 < x) (ha : 4 ≤ a) (hh : x^a ≤ 2^50) : Has M (x^a) :=
  get_run (low := 0) (oddOnly := false) (by decide +kernel)
    hx (by omega) ha (by simp) (Nat.pow_pos (by omega)) hh

theorem fitsK {x a : ℕ} (hx : 1 < x) (ha : 5 ≤ a) (hh : x^a ≤ 2^50) : Has K (x^a) :=
  get_run (low := 0) (oddOnly := false) (by decide +kernel)
    hx (by omega) ha (by simp) (Nat.pow_pos (by omega)) hh

theorem fitsJ {x a : ℕ} (hx : 1 < x) (ha : 6 ≤ a) (hh : x^a ≤ 2^50) : Has J (x^a) :=
  get_run (low := 0) (oddOnly := false) (by decide +kernel)
    hx (by omega) ha (by simp) (Nat.pow_pos (by omega)) hh

theorem fitsI {x a : ℕ} (hx : 1 < x) (ha : 7 ≤ a) (hh : x^a ≤ 2^50) : Has I (x^a) :=
  get_run (low := 0) (oddOnly := false) (by decide +kernel)
    hx (by omega) ha (by simp) (Nat.pow_pos (by omega)) hh

theorem pow_low {x a : ℕ} (hx : 1 < x) (ha : 2 ≤ a) : 4 ≤ x^a :=
  (Nat.pow_le_pow_left (show 2 ≤ x from hx) 2).trans (Nat.pow_le_pow_right (by omega) ha)

set_option maxHeartbeats 3000000 in
theorem ordered
    {x a y b z c : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (ha : 2 ≤ a) (hab : a ≤ b) (hc : 2 ≤ c)
    (hh : a*b+b*c+c*a < a*b*c) (hp : Nat.Coprime x y) (he : x^a+y^b = z^c)
    (hl : 902576261010649 < z^c) (hu : z^c ≤ 2^50) (ho : Odd c) : False := by
  have hxy := hp.pow a b
  have hzy : Nat.Coprime (z^c) (y^b) := he ▸ Nat.coprime_add_self_left.mpr hxy
  have xl := pow_low hx ha
  have xu : x^a ≤ 2^50 := by omega
  have yu : y^b ≤ 2^50 := by omega
  obtain ⟨k, hk⟩ := ho
  have ho : Odd c := ⟨k,hk⟩
  by_cases c3 : c = 3
  · subst c3
    have hC : Has C (z^3) := covered hz hl hu (by decide +kernel)
    by_cases a2 : a = 2
    · subst a
      have hI := fitsI hy (by omega) yu
      exact exclude okCI2 (by decide +kernel) hC hI
        (show Allowed 2 (x^2) from ⟨x,rfl⟩) he xl xu hzy
    by_cases a3 : a = 3
    · subst a
      have hb : 4 ≤ b := by omega
      have hd : Allowed 3 (x^3) := ⟨x,rfl⟩
      by_cases b4 : b = 4
      · subst b
        have hB : Has B (y^4) := covered hy (low := 0) (Nat.pow_pos (by omega)) yu (by decide +kernel)
        exact exclude okCB3 (by decide +kernel) hC hB hd he xl xu hzy
      · exact exclude okCK3 (by decide +kernel) hC (fitsK hy (by omega) yu) hd he xl xu hzy
    have hd : Allowed 3 (z^3) := ⟨z,rfl⟩
    by_cases a4 : a = 4
    · subst a
      have hxB : Has B (x^4) := covered hx (low := 0) (Nat.pow_pos (by omega)) xu (by decide +kernel)
      by_cases b4 : b = 4
      · subst b
        have hyB : Has B (y^4) := covered hy (low := 0) (Nat.pow_pos (by omega)) yu (by decide +kernel)
        exact exclude okBB3 (by decide +kernel) hxB hyB hd he (by omega) hu hxy
      · exact exclude okBK3 (by decide +kernel) hxB (fitsK hy (by omega) yu) hd he (by omega) hu hxy
    · exact exclude okKK3 (by decide +kernel) (fitsK hx (by omega) xu) (fitsK hy (by omega) yu)
        hd he (by omega) hu hxy
  have hF : Has F (z^c) := get_run (start := 5) (oddOnly := true)
    (by decide +kernel) hz (by omega) (by omega) (fun _ => ho) hl hu
  by_cases a2 : a = 2
  · subst a
    have hd : Allowed 2 (x^2) := ⟨x,rfl⟩
    have hb : 3 ≤ b := by
      by_contra! h
      have : b = 2 := by omega
      subst b
      omega
    by_cases b3 : b = 3
    · subst b
      have hE : Has E (z^c) := get_run (start := 7) (oddOnly := true)
        (by decide +kernel) hz (by omega) (by omega) (fun _ => ho) hl hu
      have hA : Has A (y^3) := covered hy (low := 0) (Nat.pow_pos (by omega)) yu (by decide +kernel)
      exact exclude okEA2 (by decide +kernel) hE hA hd he xl xu hzy
    · exact exclude okFM2 (by decide +kernel) hF (fitsM hy (by omega) yu) hd he xl xu hzy
  by_cases a3 : a = 3
  · subst a
    have hd : Allowed 3 (x^3) := ⟨x,rfl⟩
    by_cases b3 : b = 3
    · subst b
      have hA : Has A (y^3) := covered hy (low := 0) (Nat.pow_pos (by omega)) yu (by decide +kernel)
      exact exclude okFA3 (by decide +kernel) hF hA hd he xl xu hzy
    · exact exclude okFM3 (by decide +kernel) hF (fitsM hy (by omega) yu) hd he xl xu hzy
  by_cases a4 : a = 4
  · subst a
    have hd : Allowed 4 (x^4) := ⟨x,rfl⟩
    exact exclude okFM4 (by decide +kernel) hF (fitsM hy hab yu) hd he xl xu hzy
  by_cases a5 : a = 5
  · subst a
    have hd : Allowed 5 (x^5) := ⟨x,rfl⟩
    exact exclude okFK5 (by decide +kernel) hF (fitsK hy hab yu) hd he xl xu hzy
  have hd : Allowed 0 (x^a) := fitsJ hx (by omega) xu
  exact exclude okFJ0 (by decide +kernel) hF (fitsJ hy (by omega) yu) hd he xl xu hzy

end OddBox

open OddBox

theorem Conjectures.Goldbach.FctNearOdd : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    z^c ≤ 2^50 → Odd c → False) := by
  intro x a y b z c hx hy hz ha hb hc hh hp _ he hl hu ho
  rcases Nat.le_total a b with h|h
  · exact ordered hx hy hz ha h hc hh hp he hl hu ho
  · have he' : y^b + x^a = z^c := by rw [Nat.add_comm, he]
    have hh' : b*a+a*c+c*b < b*a*c := by
      rw [Nat.mul_comm b a, Nat.mul_comm a c, Nat.mul_comm c b]
      omega
    exact ordered hy hx hz hb h hc hh' hp.symm he' hl hu ho

import Mathlib

namespace SignFive

abbrev St := Bool × Bool × Bool

def sep (a b c x y z : Bool) : Bool :=
  ((a ^^ b) ^^ (x ^^ y)) || ((a ^^ c) ^^ (x ^^ z))


def d01 (x y : St) : Bool := sep x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
def d02 (x y : St) : Bool := sep false x.2.1 x.2.2 y.1 y.2.1 y.2.2
def d03 (x y : St) : Bool := sep false x.1 x.2.2 y.1 y.2.1 y.2.2
def d04 (x y : St) : Bool := sep false x.1 x.2.1 y.1 y.2.1 y.2.2
def d12 (x y : St) : Bool := sep false x.2.1 x.2.2 false y.2.1 y.2.2
def d13 (x y : St) : Bool := sep false x.1 x.2.2 false y.2.1 y.2.2
def d14 (x y : St) : Bool := sep false x.1 x.2.1 false y.2.1 y.2.2
def d23 (x y : St) : Bool := sep false x.1 x.2.2 false y.1 y.2.2
def d24 (x y : St) : Bool := sep false x.1 x.2.1 false y.1 y.2.2
def d34 (x y : St) : Bool := sep false x.1 x.2.1 false y.1 y.2.1

def allSt (f : St → Bool) : Bool :=
  f (false, false, false) &&
  f (false, false, true) &&
  f (false, true, false) &&
  f (false, true, true) &&
  f (true, false, false) &&
  f (true, false, true) &&
  f (true, true, false) &&
  f (true, true, true)

lemma useSt {f : St → Bool} (h : allSt f = true) (x : St) : f x = true := by
  simp only [allSt, Bool.and_eq_true] at h
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> tauto

def zero : St := (false,false,false)

def search : Bool :=
  allSt fun x1 =>
  !(d01 zero x1) ||
  allSt fun x2 =>
  !(d02 zero x2 && d12 x1 x2) ||
  allSt fun x3 =>
  !(d03 zero x3 && d13 x1 x3 && d23 x2 x3) ||
  allSt fun x4 =>
  !(d04 zero x4 && d14 x1 x4 && d24 x2 x4 && d34 x3 x4) ||
  allSt fun y0 =>
  !(d01 y0 x1 && d02 y0 x2 && d03 y0 x3 && d04 y0 x4) ||
  allSt fun y1 =>
  !(d01 zero y1 && d12 y1 x2 && d13 y1 x3 && d14 y1 x4 && d01 y0 y1) ||
  allSt fun y2 =>
  !(d02 zero y2 && d12 x1 y2 && d23 y2 x3 && d24 y2 x4 && d02 y0 y2 && d12 y1 y2) ||
  allSt fun y3 =>
  !(d03 zero y3 && d13 x1 y3 && d23 x2 y3 && d34 y3 x4 && d03 y0 y3 && d13 y1 y3 && d23 y2 y3) ||
  allSt fun y4 =>
  !(d04 zero y4 && d14 x1 y4 && d24 x2 y4 && d34 x3 y4 && d04 y0 y4 && d14 y1 y4 && d24 y2 y4 && d34 y3 y4) ||
  (((zero == y0) && (x1 == y1) && (x2 == y2)) ||
  ((zero == y0) && (x1 == y1) && (x3 == y3)) ||
  ((zero == y0) && (x1 == y1) && (x4 == y4)) ||
  ((zero == y0) && (x2 == y2) && (x3 == y3)) ||
  ((zero == y0) && (x2 == y2) && (x4 == y4)) ||
  ((zero == y0) && (x3 == y3) && (x4 == y4)) ||
  ((x1 == y1) && (x2 == y2) && (x3 == y3)) ||
  ((x1 == y1) && (x2 == y2) && (x4 == y4)) ||
  ((x1 == y1) && (x3 == y3) && (x4 == y4)) ||
  ((x2 == y2) && (x3 == y3) && (x4 == y4)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma checked : search = true := by decide +kernel

abbrev Idx := Fin 5
abbrev Rows := Idx → Fin 10 → Idx → Bool

def pivot (i : Idx) : Idx := if i = 0 then 1 else 0

def pack (i : Idx) (v : Idx → Bool) : St :=
  let w := fun k => v (pivot i) ^^ v k
  ![(w 2,w 3,w 4), (w 2,w 3,w 4), (w 1,w 3,w 4), (w 1,w 2,w 4), (w 1,w 2,w 3)] i

def unpack (i : Idx) (x : St) : Idx → Bool :=
  ![![false,false,x.1,x.2.1,x.2.2],
    ![false,false,x.1,x.2.1,x.2.2],
    ![false,x.1,false,x.2.1,x.2.2],
    ![false,x.1,x.2.1,false,x.2.2],
    ![false,x.1,x.2.1,x.2.2,false]] i

lemma recover (i k : Idx) (hk : k ≠ i) (v : Idx → Bool) :
    unpack i (pack i v) k = (v (pivot i) ^^ v k) := by
  fin_cases i <;> fin_cases k <;> first | contradiction | rfl | exact (Bool.xor_self _).symm

def code (s : Rows) (i : Idx) (a : Fin 10) : St :=
  pack i fun k => s i a k ^^ s 0 0 k

lemma code_zero (s : Rows) : code s 0 0 = zero := by
  simp [code, pack, zero]

lemma cancel : ∀ p q a b c d u v : Bool,
    ((p ^^ (a ^^ u)) ^^ (q ^^ (b ^^ u))) = ((p ^^ (c ^^ v)) ^^ (q ^^ (d ^^ v))) →
      (a = c ↔ b = d) := by decide

lemma transfer (s : Rows) (i j : Idx) (a b : Fin 10) (k l : Idx)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (h : (unpack i (code s i a) k ^^ unpack j (code s j b) k) =
      (unpack i (code s i a) l ^^ unpack j (code s j b) l)) :
    (s i a k = s i a l ↔ s j b k = s j b l) := by
  unfold code at h
  rw [recover i k ki, recover j k kj, recover i l li, recover j l lj] at h
  exact cancel _ _ _ _ _ _ _ _ h

lemma sep_false : ∀ a b c x y z : Bool, sep a b c x y z ≠ true →
    (b ^^ y) = (a ^^ x) ∧ (c ^^ z) = (a ^^ x) := by decide

lemma separate (s : Rows) (i j r t u : Idx)
    (cover : ∀ k : Idx, k ≠ i → k ≠ j → k = r ∨ k = t ∨ k = u)
    (a b : Fin 10)
    (h : ¬ ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j →
        (s i a k = s i a l ↔ s j b k = s j b l)) :
    let v := unpack i (code s i a)
    let w := unpack j (code s j b)
    sep (v r) (v t) (v u) (w r) (w t) (w u) = true := by
  intro v w
  by_contra e
  obtain ⟨ht,hu⟩ := sep_false _ _ _ _ _ _ e
  have h' : ∀ k, k ≠ i → k ≠ j → (v k ^^ w k) = (v r ^^ w r) := by
    intro k ki kj
    rcases cover k ki kj with rfl | rfl | rfl
    · rfl
    · exact ht
    · exact hu
  apply h
  intro k l ki kj li lj
  exact transfer s i j a b k l ki kj li lj ((h' k ki kj).trans (h' l li lj).symm)

lemma step {p q : Bool} (h : (!p || q) = true) (hp : p = true) : q = true := by
  simpa [hp] using h

end SignFive

open SignFive

set_option maxHeartbeats 2500000 in

theorem Conjectures.Goldbach.MolsTenCompatibleSignRestrictions : (by
  classical
  exact
    ∀ s : Fin 5 → Fin 10 → Fin 5 → Bool,
    let fixed := fun i => ∀ a b k l, k ≠ i → l ≠ i →
      (s i a k = s i a l ↔ s i b k = s i b l)
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ (fixed i ∧ fixed j ∧ fixed k)) →
    ∃ (i j : Fin 5) (a b : Fin 10), i ≠ j ∧
      ∀ k l, k ≠ i → k ≠ j → l ≠ i → l ≠ j →
        (s i a k = s i a l ↔ s j b k = s j b l)) := by
  classical
  intro s fixed hf
  by_contra hn
  have chooseRow (i : Idx) : ∃ a, code s i 0 = code s i a → fixed i := by
    by_contra! h
    apply (h 0).2
    intro a b k l ki li
    have e := (h a).1.symm.trans (h b).1
    apply transfer s i i a b k l ki ki li li
    rw [e, Bool.xor_self, Bool.xor_self]
  choose alt ha using chooseRow
  have h01 (a b : Fin 10) : d01 (code s 0 a) (code s 1 b) = true :=
    separate s 0 1 2 3 4 (by decide) a b (fun h => hn ⟨0,1,a,b,by decide,h⟩)
  have h02 (a b : Fin 10) : d02 (code s 0 a) (code s 2 b) = true :=
    separate s 0 2 1 3 4 (by decide) a b (fun h => hn ⟨0,2,a,b,by decide,h⟩)
  have h03 (a b : Fin 10) : d03 (code s 0 a) (code s 3 b) = true :=
    separate s 0 3 1 2 4 (by decide) a b (fun h => hn ⟨0,3,a,b,by decide,h⟩)
  have h04 (a b : Fin 10) : d04 (code s 0 a) (code s 4 b) = true :=
    separate s 0 4 1 2 3 (by decide) a b (fun h => hn ⟨0,4,a,b,by decide,h⟩)
  have h12 (a b : Fin 10) : d12 (code s 1 a) (code s 2 b) = true :=
    separate s 1 2 0 3 4 (by decide) a b (fun h => hn ⟨1,2,a,b,by decide,h⟩)
  have h13 (a b : Fin 10) : d13 (code s 1 a) (code s 3 b) = true :=
    separate s 1 3 0 2 4 (by decide) a b (fun h => hn ⟨1,3,a,b,by decide,h⟩)
  have h14 (a b : Fin 10) : d14 (code s 1 a) (code s 4 b) = true :=
    separate s 1 4 0 2 3 (by decide) a b (fun h => hn ⟨1,4,a,b,by decide,h⟩)
  have h23 (a b : Fin 10) : d23 (code s 2 a) (code s 3 b) = true :=
    separate s 2 3 0 1 4 (by decide) a b (fun h => hn ⟨2,3,a,b,by decide,h⟩)
  have h24 (a b : Fin 10) : d24 (code s 2 a) (code s 4 b) = true :=
    separate s 2 4 0 1 3 (by decide) a b (fun h => hn ⟨2,4,a,b,by decide,h⟩)
  have h34 (a b : Fin 10) : d34 (code s 3 a) (code s 4 b) = true :=
    separate s 3 4 0 1 2 (by decide) a b (fun h => hn ⟨3,4,a,b,by decide,h⟩)
  have h := checked
  unfold search at h
  rw [← code_zero s] at h
  have h := step (useSt h (code s 1 0)) (by
    exact h01 0 0)
  have h := step (useSt h (code s 2 0)) (by
    simp only [Bool.and_eq_true]
    exact ⟨h02 0 0, h12 0 0⟩)
  have h := step (useSt h (code s 3 0)) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨h03 0 0, h13 0 0⟩, h23 0 0⟩)
  have h := step (useSt h (code s 4 0)) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨h04 0 0, h14 0 0⟩, h24 0 0⟩, h34 0 0⟩)
  have h := step (useSt h (code s 0 (alt 0))) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨h01 (alt 0) 0, h02 (alt 0) 0⟩, h03 (alt 0) 0⟩, h04 (alt 0) 0⟩)
  have h := step (useSt h (code s 1 (alt 1))) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨h01 0 (alt 1), h12 (alt 1) 0⟩, h13 (alt 1) 0⟩, h14 (alt 1) 0⟩, h01 (alt 0) (alt 1)⟩)
  have h := step (useSt h (code s 2 (alt 2))) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨h02 0 (alt 2), h12 0 (alt 2)⟩, h23 (alt 2) 0⟩, h24 (alt 2) 0⟩, h02 (alt 0) (alt 2)⟩, h12 (alt 1) (alt 2)⟩)
  have h := step (useSt h (code s 3 (alt 3))) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨h03 0 (alt 3), h13 0 (alt 3)⟩, h23 0 (alt 3)⟩, h34 (alt 3) 0⟩, h03 (alt 0) (alt 3)⟩, h13 (alt 1) (alt 3)⟩, h23 (alt 2) (alt 3)⟩)
  have h := step (useSt h (code s 4 (alt 4))) (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨h04 0 (alt 4), h14 0 (alt 4)⟩, h24 0 (alt 4)⟩, h34 0 (alt 4)⟩, h04 (alt 0) (alt 4)⟩, h14 (alt 1) (alt 4)⟩, h24 (alt 2) (alt 4)⟩, h34 (alt 3) (alt 4)⟩)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩ | ⟨⟨hi,hj⟩,hk⟩
  · exact hf 0 1 2 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 0 1 3 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 0 1 4 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 0 2 3 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 0 2 4 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 0 3 4 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 1 2 3 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 1 2 4 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 1 3 4 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩
  · exact hf 2 3 4 (by decide) (by decide) (by decide) ⟨ha _ hi, ha _ hj, ha _ hk⟩

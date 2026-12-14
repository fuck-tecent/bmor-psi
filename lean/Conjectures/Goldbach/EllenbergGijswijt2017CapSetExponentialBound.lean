import Mathlib

/-
MIT License

Copyright (c) 2026 Richord-Li

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: https://github.com/Richord-Li/fields-capset-lean4
Revision: 41562ce9ce389172c5cd8a0ecd9b0a654a15deef
Changes: combine the upper-bound modules and transport the vector model
to the frozen ZMod 3 finite-set statement.
-/



namespace FieldsCapSet

inductive F3 : Type where
  | z0 : F3
  | z1 : F3
  | z2 : F3
  deriving DecidableEq, Repr

namespace F3

def add : F3 → F3 → F3
  | z0, b => b
  | a, z0 => a
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z1 => z0
  | z2, z2 => z1

def neg : F3 → F3
  | z0 => z0
  | z1 => z2
  | z2 => z1

def sub (a b : F3) : F3 := add a (neg b)

def mul : F3 → F3 → F3
  | z0, _ => z0
  | _, z0 => z0
  | z1, b => b
  | a, z1 => a
  | z2, z2 => z1

def inv : F3 → F3
  | z0 => z0
  | z1 => z1
  | z2 => z2

instance : Add F3 := ⟨add⟩
instance : Neg F3 := ⟨neg⟩
instance : Sub F3 := ⟨sub⟩
instance : Mul F3 := ⟨mul⟩

theorem add_zero (a : F3) : a + z0 = a := by cases a <;> rfl
theorem zero_add (a : F3) : z0 + a = a := by cases a <;> rfl
theorem add_comm (a b : F3) : a + b = b + a := by cases a <;> cases b <;> rfl
theorem add_assoc (a b c : F3) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem add_neg (a : F3) : a + (-a) = z0 := by cases a <;> rfl
theorem neg_add (a : F3) : (-a) + a = z0 := by cases a <;> rfl
theorem neg_neg (a : F3) : -(-a) = a := by cases a <;> rfl
theorem neg_zero : (-z0 : F3) = z0 := rfl
theorem neg_add_distrib (a b : F3) : -(a + b) = (-a) + (-b) := by
  cases a <;> cases b <;> rfl

theorem mul_zero (a : F3) : a * z0 = z0 := by cases a <;> rfl
theorem zero_mul (a : F3) : z0 * a = z0 := by cases a <;> rfl
theorem mul_one (a : F3) : a * z1 = a := by cases a <;> rfl
theorem one_mul (a : F3) : z1 * a = a := by cases a <;> rfl
theorem mul_comm (a b : F3) : a * b = b * a := by cases a <;> cases b <;> rfl
theorem mul_assoc (a b c : F3) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem left_distrib (a b c : F3) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem right_distrib (a b c : F3) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_neg (a b : F3) : a * (-b) = -(a * b) := by
  cases a <;> cases b <;> rfl
theorem neg_mul (a b : F3) : (-a) * b = -(a * b) := by
  cases a <;> cases b <;> rfl

theorem inv_mul_cancel {a : F3} (h : a ≠ z0) : inv a * a = z1 := by
  cases a with
  | z0 => exact False.elim (h rfl)
  | z1 => rfl
  | z2 => rfl

theorem mul_inv_cancel {a : F3} (h : a ≠ z0) : a * inv a = z1 := by
  cases a with
  | z0 => exact False.elim (h rfl)
  | z1 => rfl
  | z2 => rfl

theorem mul_ne_zero {a b : F3} (ha : a ≠ z0) (hb : b ≠ z0) : a * b ≠ z0 := by
  cases a <;> cases b <;> intro h <;> first | exact ha rfl | exact hb rfl | cases h

theorem char_three (a : F3) : a + a + a = z0 := by cases a <;> rfl
theorem neg_sub_self (a : F3) : (-a) + (-a) = a := by cases a <;> rfl

theorem eq_of_sum_zero_left {a b : F3} (h : a + a + b = z0) : b = a := by
  cases a <;> cases b <;> first | rfl | cases h

theorem eq_of_sum_zero_mid {a b : F3} (h : a + b + a = z0) : b = a := by
  cases a <;> cases b <;> first | rfl | cases h

theorem eq_of_sum_zero_right {a b : F3} (h : b + a + a = z0) : b = a := by
  cases a <;> cases b <;> first | rfl | cases h

def toDeg : F3 → Nat
  | z0 => 0
  | z1 => 1
  | z2 => 2

def dual : F3 → F3
  | z0 => z2
  | z1 => z1
  | z2 => z0

theorem dual_involutive (e : F3) : dual (dual e) = e := by cases e <;> rfl
theorem toDeg_le_two (e : F3) : toDeg e ≤ 2 := by cases e <;> decide
theorem toDeg_dual_add (e : F3) : toDeg (dual e) + toDeg e = 2 := by cases e <;> rfl

def powExp (x e : F3) : F3 :=
  match e with
  | z0 => z1
  | z1 => x
  | z2 => x * x

end F3

def sumF3 {α : Type} (xs : List α) (f : α → F3) : F3 :=
  match xs with
  | [] => F3.z0
  | x :: rest => f x + sumF3 rest f

theorem sumF3_nil {α : Type} (f : α → F3) : sumF3 [] f = F3.z0 := rfl
theorem sumF3_cons {α : Type} (x : α) (xs : List α) (f : α → F3) :
    sumF3 (x :: xs) f = f x + sumF3 xs f := rfl

theorem sumF3_congr {α : Type} (xs : List α) {f g : α → F3}
    (h : ∀ x, x ∈ xs → f x = g x) : sumF3 xs f = sumF3 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumF3]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem sumF3_zero {α : Type} (xs : List α) : sumF3 xs (fun _ => F3.z0) = F3.z0 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [sumF3, ih, F3.zero_add]

theorem sumF3_eq_zero {α : Type} (xs : List α) {f : α → F3}
    (h : ∀ x, x ∈ xs → f x = F3.z0) : sumF3 xs f = F3.z0 := by
  rw [sumF3_congr xs (g := fun _ => F3.z0) h, sumF3_zero]

theorem sumF3_add {α : Type} (xs : List α) (f g : α → F3) :
    sumF3 xs (fun x => f x + g x) = sumF3 xs f + sumF3 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumF3, ih]
    cases (f x) <;> cases (g x) <;> cases (sumF3 rest f) <;> cases (sumF3 rest g) <;> rfl

theorem sumF3_mul_left {α : Type} (c : F3) (xs : List α) (f : α → F3) :
    c * sumF3 xs f = sumF3 xs (fun x => c * f x) := by
  induction xs with
  | nil => exact F3.mul_zero c
  | cons x rest ih =>
    simp only [sumF3, F3.left_distrib, ih]

theorem sumF3_mul_right {α : Type} (c : F3) (xs : List α) (f : α → F3) :
    sumF3 xs f * c = sumF3 xs (fun x => f x * c) := by
  induction xs with
  | nil => exact F3.zero_mul c
  | cons x rest ih =>
    simp only [sumF3, F3.right_distrib, ih]

theorem sumF3_append {α : Type} (xs ys : List α) (f : α → F3) :
    sumF3 (xs ++ ys) f = sumF3 xs f + sumF3 ys f := by
  induction xs with
  | nil => simp [sumF3, F3.zero_add]
  | cons x rest ih =>
    simp only [List.cons_append, sumF3, ih, F3.add_assoc]

theorem sumF3_map {α β : Type} (xs : List α) (g : α → β) (f : β → F3) :
    sumF3 (xs.map g) f = sumF3 xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, sumF3, ih]

theorem sumF3_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → F3) :
    sumF3 xs (fun x => sumF3 ys (fun y => f x y)) =
    sumF3 ys (fun y => sumF3 xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    exact (sumF3_eq_zero ys (fun _ _ => rfl)).symm
  | cons x rest ih =>
    simp only [sumF3, ih, ← sumF3_add]

theorem sumF3_filter_split {α : Type} (xs : List α) (p : α → Bool) (f : α → F3) :
    sumF3 xs f = sumF3 (xs.filter p) f + sumF3 (xs.filter (fun x => !p x)) f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumF3, List.filter]
    cases hp : p x with
    | true =>
      simp only [Bool.not_true, sumF3]
      rw [ih, F3.add_assoc]
    | false =>
      simp only [Bool.not_false, sumF3]
      rw [ih]
      cases (f x) <;> cases (sumF3 (List.filter p rest) f) <;>
        cases (sumF3 (List.filter (fun y => !p y) rest) f) <;> rfl

theorem sumF3_filter_eq_of_vanish {α : Type} (xs : List α) (p : α → Bool) (f : α → F3)
    (h : ∀ x, x ∈ xs → p x = false → f x = F3.z0) :
    sumF3 xs f = sumF3 (xs.filter p) f := by
  rw [sumF3_filter_split xs p f]
  have hz : sumF3 (xs.filter (fun x => !p x)) f = F3.z0 := by
    apply sumF3_eq_zero
    intro x hx
    have hmem := (List.mem_filter.mp hx).1
    have hp : (!p x) = true := (List.mem_filter.mp hx).2
    cases hpx : p x with
    | false => exact h x hmem hpx
    | true => rw [hpx] at hp; cases hp
  rw [hz, F3.add_zero]

def sumNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumNat rest f

theorem sumNat_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumNat (xs ++ ys) f = sumNat xs f + sumNat ys f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumNat (xs.map g) f = sumNat xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sumNat, ih]

theorem sumNat_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    c * sumNat xs f = sumNat xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih => simp [sumNat, Nat.left_distrib, ih]

theorem sumNat_filter_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    sumNat (xs.filter p) f ≤ sumNat xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.filter, sumNat]
    cases p x with
    | true =>
      simp only [sumNat]
      exact Nat.add_le_add_left ih (f x)
    | false =>
      exact Nat.le_trans ih (Nat.le_add_left (sumNat rest f) (f x))

theorem sumNat_const_le {α : Type} (xs : List α) (B : Nat) (f : α → Nat)
    (h : ∀ x, x ∈ xs → B ≤ f x) : xs.length * B ≤ sumNat xs f := by
  induction xs with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.length_cons, sumNat, Nat.right_distrib, Nat.one_mul]
    rw [Nat.add_comm (rest.length * B) B]
    exact Nat.add_le_add (h x (List.Mem.head rest)) (ih (fun y hy => h y (List.Mem.tail x hy)))

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} : α → Vec α n → Vec α (n + 1)
  deriving DecidableEq, Repr

def vzero : (n : Nat) → Vec F3 n
  | 0 => Vec.nil
  | n + 1 => Vec.cons F3.z0 (vzero n)

def vones : (n : Nat) → Vec F3 n
  | 0 => Vec.nil
  | n + 1 => Vec.cons F3.z1 (vones n)

def vadd : {n : Nat} → Vec F3 n → Vec F3 n → Vec F3 n
  | 0, Vec.nil, Vec.nil => Vec.nil
  | _ + 1, Vec.cons a u, Vec.cons b v => Vec.cons (a + b) (vadd u v)

def vneg : {n : Nat} → Vec F3 n → Vec F3 n
  | 0, Vec.nil => Vec.nil
  | _ + 1, Vec.cons a u => Vec.cons (-a) (vneg u)

def vsmul : {n : Nat} → F3 → Vec F3 n → Vec F3 n
  | 0, _, Vec.nil => Vec.nil
  | _ + 1, c, Vec.cons a u => Vec.cons (c * a) (vsmul c u)

def vappend : {k m : Nat} → Vec F3 k → Vec F3 m → Vec F3 (k + m)
  | 0, m, Vec.nil, w => by rw [Nat.zero_add]; exact w
  | k + 1, m, Vec.cons a u, w => by
    rw [Nat.succ_add]
    exact Vec.cons a (vappend u w)

theorem vadd_zero {n : Nat} (u : Vec F3 n) : vadd u (vzero n) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vzero, vadd, F3.add_zero, ih]

theorem zero_vadd {n : Nat} (u : Vec F3 n) : vadd (vzero n) u = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vzero, vadd, F3.zero_add, ih]

theorem vadd_comm {n : Nat} (u v : Vec F3 n) : vadd u v = vadd v u := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons b v => simp [vadd, F3.add_comm, ih]

theorem vadd_assoc {n : Nat} (u v w : Vec F3 n) :
    vadd (vadd u v) w = vadd u (vadd v w) := by
  induction u with
  | nil => cases v; cases w; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      cases w with
      | cons c w => simp [vadd, F3.add_assoc, ih]

theorem vneg_sub_self {n : Nat} (u : Vec F3 n) : vadd (vneg u) (vneg u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vneg, vadd, F3.neg_sub_self, ih]

theorem vadd_self_three {n : Nat} (u : Vec F3 n) : vadd (vadd u u) u = vzero n := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [vadd, vzero, F3.char_three, ih]

theorem vadd_neg_third {n : Nat} (u v : Vec F3 n) :
    vadd (vadd u v) (vadd (vneg u) (vneg v)) = vzero n := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      simp only [vneg, vadd, vzero]
      have h1 : (a + b) + ((-a) + (-b)) = F3.z0 := by
        cases a <;> cases b <;> rfl
      rw [h1, ih]

def vhead : {n : Nat} → Vec F3 (n + 1) → F3
  | _, Vec.cons a _ => a

def vtail : {n : Nat} → Vec F3 (n + 1) → Vec F3 n
  | _, Vec.cons _ u => u

theorem vec_cons_inj {n : Nat} {a b : F3} {u v : Vec F3 n}
    (h : Vec.cons a u = Vec.cons b v) : a = b ∧ u = v :=
  ⟨congrArg vhead h, congrArg vtail h⟩

theorem eq_of_vsum_zero_left {n : Nat} {u v : Vec F3 n}
    (h : vadd (vadd u u) v = vzero n) : v = u := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      simp only [vadd, vzero] at h
      rcases vec_cons_inj h with ⟨hab, huv⟩
      rw [F3.eq_of_sum_zero_left hab, ih huv]

theorem eq_of_vsum_zero_mid {n : Nat} {u v : Vec F3 n}
    (h : vadd (vadd u v) u = vzero n) : v = u := by
  rw [vadd_assoc, vadd_comm v u, ← vadd_assoc] at h
  exact eq_of_vsum_zero_left h

theorem eq_of_vsum_zero_right {n : Nat} {u v : Vec F3 n}
    (h : vadd (vadd v u) u = vzero n) : v = u := by
  rw [vadd_comm v u] at h
  exact eq_of_vsum_zero_mid h

def allVecs : (n : Nat) → List (Vec F3 n)
  | 0 => [Vec.nil]
  | n + 1 =>
    (allVecs n).map (Vec.cons F3.z0) ++
    (allVecs n).map (Vec.cons F3.z1) ++
    (allVecs n).map (Vec.cons F3.z2)

theorem allVecs_length (n : Nat) : (allVecs n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allVecs, List.length_append, List.length_map, ih]
    omega

theorem mem_allVecs {n : Nat} (v : Vec F3 n) : v ∈ allVecs n := by
  induction v with
  | nil => exact List.Mem.head []
  | cons a u ih =>
    simp only [allVecs]
    cases a with
    | z0 =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_map_of_mem ih
    | z1 =>
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map_of_mem ih
    | z2 =>
      apply List.mem_append_right
      exact List.mem_map_of_mem ih

end FieldsCapSet



namespace FieldsCapSet

def weight : {s : Nat} → Vec F3 s → Nat
  | 0, Vec.nil => 0
  | _ + 1, Vec.cons a u => (if a = F3.z0 then 0 else 1) + weight u

theorem weight_vones (s : Nat) : weight (vones s) = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [vones, weight, ih]
    have hz : (if F3.z1 = F3.z0 then 0 else 1) = 1 := rfl
    omega

def dot : {s : Nat} → Vec F3 s → Vec F3 s → F3
  | 0, Vec.nil, Vec.nil => F3.z0
  | _ + 1, Vec.cons a u, Vec.cons b v => a * b + dot u v

theorem dot_vzero_left {s : Nat} (c : Vec F3 s) : dot (vzero s) c = F3.z0 := by
  induction c with
  | nil => rfl
  | cons b v ih => simp [vzero, dot, F3.zero_mul, F3.zero_add, ih]

theorem dot_vadd_left {s : Nat} (u v c : Vec F3 s) :
    dot (vadd u v) c = dot u c + dot v c := by
  induction u with
  | nil => cases v; cases c; rfl
  | cons a u ih =>
    cases v with
    | cons b v =>
      cases c with
      | cons x c =>
        simp only [vadd, dot, F3.right_distrib, ih]
        cases (a * x) <;> cases (b * x) <;> cases (dot u c) <;> cases (dot v c) <;> rfl

theorem dot_vsmul_left {s : Nat} (k : F3) (u c : Vec F3 s) :
    dot (vsmul k u) c = k * dot u c := by
  induction u with
  | nil => cases c; simp [vsmul, dot, F3.mul_zero]
  | cons a u ih =>
    cases c with
    | cons x c =>
      simp only [vsmul, dot, F3.left_distrib, F3.mul_assoc, ih]

theorem vec_eta {s : Nat} (v : Vec F3 (s + 1)) : v = Vec.cons (vhead v) (vtail v) := by
  cases v; rfl

def extractPivot {s : Nat} :
    List (Vec F3 (s + 1)) → Option (F3 × Vec F3 s × List (Vec F3 (s + 1)))
  | [] => none
  | Vec.cons a u :: rest =>
    if a = F3.z0 then
      match extractPivot rest with
      | none => none
      | some (p0, ptail, rem) => some (p0, ptail, Vec.cons a u :: rem)
    else
      some (a, u, rest)

theorem extractPivot_none {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))}, extractPivot eqs = none →
      ∀ v, v ∈ eqs → vhead v = F3.z0
  | [], _, v, hv => by cases hv
  | Vec.cons a u :: rest, hnone, v, hv => by
    simp only [extractPivot] at hnone
    split at hnone
    · rename_i ha0
      split at hnone
      · rename_i hrest
        cases hv with
        | head => exact ha0
        | tail _ hmem => exact extractPivot_none hrest v hmem
      · cases hnone
    · cases hnone

theorem extractPivot_some_nonzero {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))} {p0 : F3} {ptail : Vec F3 s} {rem : List (Vec F3 (s + 1))},
      extractPivot eqs = some (p0, ptail, rem) → p0 ≠ F3.z0
  | [], _, _, _, h => by cases h
  | Vec.cons a u :: rest, p0, ptail, rem, h => by
    simp only [extractPivot] at h
    split at h
    · split at h
      · cases h
      · rename_i q0 qtail qrem heq
        injection h with htuple
        injection htuple with hp0 _
        rw [← hp0]
        exact extractPivot_some_nonzero heq
    · rename_i hne
      injection h with htuple
      injection htuple with hp0 _
      rw [← hp0]
      exact hne

theorem extractPivot_some_length {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))} {p0 : F3} {ptail : Vec F3 s} {rem : List (Vec F3 (s + 1))},
      extractPivot eqs = some (p0, ptail, rem) → eqs.length = rem.length + 1
  | [], _, _, _, h => by cases h
  | Vec.cons a u :: rest, p0, ptail, rem, h => by
    simp only [extractPivot] at h
    split at h
    · split at h
      · cases h
      · rename_i q0 qtail qrem heq
        injection h with htuple
        injection htuple with _ h2
        injection h2 with _ hrem
        rw [← hrem]
        simp only [List.length_cons, extractPivot_some_length heq]
    · injection h with htuple
      injection htuple with _ h2
      injection h2 with _ hrem
      rw [← hrem]
      rfl

theorem extractPivot_some_mem {s : Nat} :
    ∀ {eqs : List (Vec F3 (s + 1))} {p0 : F3} {ptail : Vec F3 s} {rem : List (Vec F3 (s + 1))},
      extractPivot eqs = some (p0, ptail, rem) →
      ∀ v, v ∈ eqs → v = Vec.cons p0 ptail ∨ v ∈ rem
  | [], _, _, _, h, _, hv => by cases hv
  | Vec.cons a u :: rest, p0, ptail, rem, h, v, hv => by
    simp only [extractPivot] at h
    split at h
    · split at h
      · cases h
      · rename_i q0 qtail qrem heq
        injection h with htuple
        injection htuple with hp0 h2
        injection h2 with hpt hrem
        subst hp0; subst hpt; subst hrem
        cases hv with
        | head => exact Or.inr (List.Mem.head qrem)
        | tail _ hmem =>
          cases extractPivot_some_mem heq v hmem with
          | inl hpiv => exact Or.inl hpiv
          | inr hqrem => exact Or.inr (List.Mem.tail _ hqrem)
    · injection h with htuple
      injection htuple with hp0 h2
      injection h2 with hpt hrem
      subst hp0; subst hpt; subst hrem
      cases hv with
      | head => exact Or.inl rfl
      | tail _ hmem => exact Or.inr hmem

theorem kernel_hamming_bound :
    ∀ (s : Nat) (eqs : List (Vec F3 s)),
      ∃ c : Vec F3 s, (∀ a, a ∈ eqs → dot a c = F3.z0) ∧ weight c + eqs.length ≥ s
  | 0, eqs =>
    ⟨Vec.nil,
     fun a _ => by cases a; rfl,
     by simp [weight]⟩
  | s + 1, eqs => by
    cases hpiv : extractPivot eqs with
    | none =>
      have hall0 := extractPivot_none hpiv
      let tails := eqs.map vtail
      obtain ⟨cs, hcs_ker, hcs_wt⟩ := kernel_hamming_bound s tails
      refine ⟨Vec.cons F3.z1 cs, ?_, ?_⟩
      · intro v hv
        rw [vec_eta v]
        simp only [dot]
        rw [hall0 v hv, F3.zero_mul, F3.zero_add]
        exact hcs_ker (vtail v) (List.mem_map_of_mem hv)
      · have hlen : tails.length = eqs.length := by simp [tails]
        simp only [weight]
        have hz1 : (if F3.z1 = F3.z0 then 0 else 1) = 1 := rfl
        rw [hz1]
        omega
    | some triple =>
      rcases triple with ⟨p0, ptail, rem⟩
      have hp0 : p0 ≠ F3.z0 := extractPivot_some_nonzero hpiv
      have hlen : eqs.length = rem.length + 1 := extractPivot_some_length hpiv
      have hmem := extractPivot_some_mem hpiv
      let elim (v : Vec F3 (s + 1)) : Vec F3 s :=
        vadd (vsmul (vhead v * (-(F3.inv p0))) ptail) (vtail v)
      let reduced := rem.map elim
      obtain ⟨cs, hcs_ker, hcs_wt⟩ := kernel_hamming_bound s reduced
      let c0 : F3 := (-(F3.inv p0)) * dot ptail cs
      refine ⟨Vec.cons c0 cs, ?_, ?_⟩
      · intro v hv
        cases hmem v hv with
        | inl heq =>
          subst heq
          simp only [dot]
          
          have hcalc : p0 * c0 + dot ptail cs = F3.z0 := by
            show p0 * (-(F3.inv p0) * dot ptail cs) + dot ptail cs = F3.z0
            rw [← F3.mul_assoc, F3.mul_neg, F3.mul_inv_cancel hp0, F3.neg_mul, F3.one_mul,
                F3.neg_add]
          exact hcalc
        | inr hrem =>
          have hred : dot (elim v) cs = F3.z0 :=
            hcs_ker (elim v) (List.mem_map_of_mem hrem)
          simp only [elim, dot_vadd_left, dot_vsmul_left] at hred
          rw [vec_eta v]
          simp only [dot]
          show vhead v * (-(F3.inv p0) * dot ptail cs) + dot (vtail v) cs = F3.z0
          rw [← F3.mul_assoc]
          exact hred
      · have hred_len : reduced.length = rem.length := by simp [reduced]
        simp only [weight]
        omega

def vecOfList {α : Type} (f : α → F3) : (pts : List α) → Vec F3 pts.length
  | [] => Vec.nil
  | x :: xs => Vec.cons (f x) (vecOfList f xs)

theorem vecOfList_congr {α : Type} (pts : List α) {f g : α → F3}
    (h : ∀ x, x ∈ pts → f x = g x) : vecOfList f pts = vecOfList g pts := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    simp only [vecOfList]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem vecOfList_zero {α : Type} (pts : List α) {f : α → F3}
    (h : ∀ x, x ∈ pts → f x = F3.z0) : vecOfList f pts = vzero pts.length := by
  induction pts with
  | nil => rfl
  | cons x xs ih =>
    simp only [vecOfList, List.length_cons, vzero]
    rw [h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem vecOfList_add {α : Type} (pts : List α) (f g : α → F3) :
    vecOfList (fun x => f x + g x) pts = vadd (vecOfList f pts) (vecOfList g pts) := by
  induction pts with
  | nil => rfl
  | cons x xs ih => simp only [vecOfList, vadd, ih]

theorem vecOfList_smul {α : Type} (pts : List α) (k : F3) (f : α → F3) :
    vecOfList (fun x => k * f x) pts = vsmul k (vecOfList f pts) := by
  induction pts with
  | nil => rfl
  | cons x xs ih => simp only [vecOfList, vsmul, ih]

theorem dot_vecOfList_sumF3 {α β : Type} (pts : List α) (terms : List β)
    (g : β → α → F3) (c : Vec F3 pts.length) :
    dot (vecOfList (fun y => sumF3 terms (fun t => g t y)) pts) c =
    sumF3 terms (fun t => dot (vecOfList (g t) pts) c) := by
  induction terms with
  | nil =>
    simp only [sumF3]
    rw [vecOfList_zero pts (fun _ _ => rfl), dot_vzero_left]
  | cons t rest ih =>
    simp only [sumF3]
    rw [vecOfList_add, dot_vadd_left, ih]

inductive IsNodup {α : Type} : List α → Prop where
  | nil : IsNodup []
  | cons {x : α} {xs : List α} : (x ∉ xs) → IsNodup xs → IsNodup (x :: xs)

theorem isNodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, IsNodup xs → IsNodup (xs.filter p)
  | [], _ => IsNodup.nil
  | x :: xs, IsNodup.cons hnot hnodup => by
    simp only [List.filter]
    cases p x with
    | false => exact isNodup_filter p hnodup
    | true =>
      apply IsNodup.cons
      · intro hmem
        exact hnot (List.mem_filter.mp hmem).1
      · exact isNodup_filter p hnodup

theorem exists_nonzero_diag_dot {α : Type} [DecidableEq α] :
    ∀ {pts : List α}, IsNodup pts → ∀ (c : Vec F3 pts.length) (d : α → F3),
      (∀ x, x ∈ pts → d x ≠ F3.z0) → weight c ≥ 1 →
      ∃ x0, x0 ∈ pts ∧ dot (vecOfList (fun y => if x0 = y then d x0 else F3.z0) pts) c ≠ F3.z0
  | [], _, Vec.nil, _, _, hwt => by simp [weight] at hwt
  | x :: xs, IsNodup.cons hnot hnodup, Vec.cons c0 cs, d, hd, hwt => by
    by_cases hc0 : c0 = F3.z0
    · subst hc0
      simp only [weight, ↓reduceIte, Nat.zero_add] at hwt
      obtain ⟨x0, hx0_mem, hx0_dot⟩ :=
        exists_nonzero_diag_dot hnodup cs d (fun y hy => hd y (List.Mem.tail x hy)) hwt
      refine ⟨x0, List.Mem.tail x hx0_mem, ?_⟩
      simp only [vecOfList, dot, F3.mul_zero, F3.zero_add]
      exact hx0_dot
    · refine ⟨x, List.Mem.head xs, ?_⟩
      simp only [vecOfList, dot, ↓reduceIte]
      have htail : vecOfList (fun y => if x = y then d x else F3.z0) xs = vzero xs.length := by
        apply vecOfList_zero
        intro y hy
        have hxy : x ≠ y := fun heq => hnot (heq ▸ hy)
        simp [hxy]
      rw [htail, dot_vzero_left, F3.add_zero]
      exact F3.mul_ne_zero (hd x (List.Mem.head xs)) hc0

theorem diagonal_rank_bound {α : Type} [DecidableEq α]
    (pts : List α) (hnodup : IsNodup pts)
    (d : α → F3) (hd : ∀ x, x ∈ pts → d x ≠ F3.z0)
    (terms : List ((α → F3) × (α → F3)))
    (hdecomp : ∀ x, x ∈ pts → ∀ y, y ∈ pts →
      sumF3 terms (fun uv => uv.1 x * uv.2 y) = (if x = y then d x else F3.z0)) :
    pts.length ≤ terms.length := by
  apply Nat.le_of_not_lt
  intro hgt
  let eqs : List (Vec F3 pts.length) := terms.map (fun uv => vecOfList uv.2 pts)
  have heqs_len : eqs.length = terms.length := by simp [eqs]
  obtain ⟨c, hc_ker, hc_wt⟩ := kernel_hamming_bound pts.length eqs
  have hwt1 : weight c ≥ 1 := by omega
  obtain ⟨x0, hx0_mem, hx0_ne⟩ := exists_nonzero_diag_dot hnodup c d hd hwt1
  
  have hvec_eq :
      vecOfList (fun y => if x0 = y then d x0 else F3.z0) pts =
      vecOfList (fun y => sumF3 terms (fun uv => uv.1 x0 * uv.2 y)) pts :=
    vecOfList_congr pts (fun y hy => (hdecomp x0 hx0_mem y hy).symm)
  have hzero : dot (vecOfList (fun y => sumF3 terms (fun uv => uv.1 x0 * uv.2 y)) pts) c = F3.z0 := by
    rw [dot_vecOfList_sumF3]
    apply sumF3_eq_zero
    intro uv huv
    rw [vecOfList_smul, dot_vsmul_left]
    have hker : dot (vecOfList uv.2 pts) c = F3.z0 :=
      hc_ker (vecOfList uv.2 pts) (List.mem_map_of_mem huv)
    rw [hker, F3.mul_zero]
  rw [hvec_eq] at hx0_ne
  exact hx0_ne hzero

end FieldsCapSet



namespace FieldsCapSet

theorem isNodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, IsNodup xs → IsNodup (xs.map f)
  | [], _ => IsNodup.nil
  | x :: xs, IsNodup.cons hnot hnod => by
    simp only [List.map_cons]
    apply IsNodup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hnot (hinj y x hfy ▸ hy)
    · exact isNodup_map hinj hnod

theorem isNodup_append {α : Type} :
    ∀ {xs ys : List α}, IsNodup xs → IsNodup ys → (∀ x, x ∈ xs → x ∉ ys) → IsNodup (xs ++ ys)
  | [], ys, _, hys, _ => hys
  | x :: xs, ys, IsNodup.cons hnot hxs, hys, hdisj => by
    simp only [List.cons_append]
    apply IsNodup.cons
    · intro hmem
      cases List.mem_append.mp hmem with
      | inl hx => exact hnot hx
      | inr hy => exact hdisj x (List.Mem.head xs) hy
    · exact isNodup_append hxs hys (fun z hz => hdisj z (List.Mem.tail x hz))

theorem isNodup_allVecs (n : Nat) : IsNodup (allVecs n) := by
  induction n with
  | zero => exact IsNodup.cons (fun h => by cases h) IsNodup.nil
  | succ n ih =>
    simp only [allVecs]
    have h0 : IsNodup ((allVecs n).map (Vec.cons F3.z0)) :=
      isNodup_map (fun _ _ h => (vec_cons_inj h).2) ih
    have h1 : IsNodup ((allVecs n).map (Vec.cons F3.z1)) :=
      isNodup_map (fun _ _ h => (vec_cons_inj h).2) ih
    have h2 : IsNodup ((allVecs n).map (Vec.cons F3.z2)) :=
      isNodup_map (fun _ _ h => (vec_cons_inj h).2) ih
    have h01 : IsNodup ((allVecs n).map (Vec.cons F3.z0) ++ (allVecs n).map (Vec.cons F3.z1)) := by
      apply isNodup_append h0 h1
      intro v hv0 hv1
      rcases List.mem_map.mp hv0 with ⟨u0, _, rfl⟩
      rcases List.mem_map.mp hv1 with ⟨u1, _, heq⟩
      exact absurd (vec_cons_inj heq).1 (by decide)
    apply isNodup_append h01 h2
    intro v hv01 hv2
    rcases List.mem_map.mp hv2 with ⟨u2, _, rfl⟩
    cases List.mem_append.mp hv01 with
    | inl hv0 =>
      rcases List.mem_map.mp hv0 with ⟨u0, _, heq⟩
      exact absurd (vec_cons_inj heq).1 (by decide)
    | inr hv1 =>
      rcases List.mem_map.mp hv1 with ⟨u1, _, heq⟩
      exact absurd (vec_cons_inj heq).1 (by decide)

def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → ys.length = (eraseFirst a ys).length + 1
  | [], h => by cases h
  | x :: xs, h => by
    simp only [eraseFirst]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      cases h with
      | head => exact False.elim (hxa rfl)
      | tail _ hmem => rw [length_eraseFirst_of_mem a hmem]

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a z : α} (hne : z ≠ a) :
    ∀ {ys : List α}, z ∈ ys → z ∈ eraseFirst a ys
  | [], h => by cases h
  | x :: xs, h => by
    simp only [eraseFirst]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      cases h with
      | head => exact False.elim (hne rfl)
      | tail _ hmem => exact hmem
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail x (mem_eraseFirst_of_ne hne hmem)

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, IsNodup xs → ∀ {ys : List α}, (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, IsNodup.cons hnot hnod, ys, hsub => by
    have hx : x ∈ ys := hsub x (List.Mem.head xs)
    have hlen := length_eraseFirst_of_mem x hx
    have hsub' : ∀ z, z ∈ xs → z ∈ eraseFirst x ys := by
      intro z hz
      have hzx : z ≠ x := fun heq => hnot (heq ▸ hz)
      exact mem_eraseFirst_of_ne hzx (hsub z (List.Mem.tail x hz))
    have ih := nodup_length_le hnod hsub'
    simp only [List.length_cons]
    omega

def deg : {n : Nat} → Vec F3 n → Nat
  | 0, Vec.nil => 0
  | _ + 1, Vec.cons e es => F3.toDeg e + deg es

def dualVec : {n : Nat} → Vec F3 n → Vec F3 n
  | 0, Vec.nil => Vec.nil
  | _ + 1, Vec.cons e es => Vec.cons (F3.dual e) (dualVec es)

theorem dualVec_involutive {n : Nat} (e : Vec F3 n) : dualVec (dualVec e) = e := by
  induction e with
  | nil => rfl
  | cons a es ih => simp [dualVec, F3.dual_involutive, ih]

theorem deg_dualVec_add {n : Nat} (e : Vec F3 n) : deg (dualVec e) + deg e = 2 * n := by
  induction e with
  | nil => rfl
  | cons a es ih =>
    rename_i m
    have ha : F3.toDeg (F3.dual a) + F3.toDeg a = 2 := F3.toDeg_dual_add a
    simp only [dualVec, deg]
    omega

def lowExps (n : Nat) : List (Vec F3 n) :=
  (allVecs n).filter (fun e => decide (deg e ≤ (2 * n) / 3))

def highExps (n : Nat) : List (Vec F3 n) :=
  (allVecs n).filter (fun e => decide (deg e > 2 * ((2 * n) / 3) + 1))

def midExps (n : Nat) : List (Vec F3 n) :=
  (allVecs n).filter (fun e => decide (deg e ≤ 2 * ((2 * n) / 3) + 1))

theorem highExps_length_le_lowExps (n : Nat) :
    (highExps n).length ≤ (lowExps n).length := by
  have hnod_high : IsNodup (highExps n) :=
    isNodup_filter _ (isNodup_allVecs n)
  have hinj : ∀ x y : Vec F3 n, dualVec x = dualVec y → x = y := by
    intro x y h
    have h2 := congrArg dualVec h
    rw [dualVec_involutive, dualVec_involutive] at h2
    exact h2
  have hnod_map : IsNodup ((highExps n).map dualVec) := isNodup_map hinj hnod_high
  have hsub : ∀ v, v ∈ (highExps n).map dualVec → v ∈ lowExps n := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
    have hgt_bool : decide (deg e > 2 * ((2 * n) / 3) + 1) = true := (List.mem_filter.mp he).2
    have hgt : deg e > 2 * ((2 * n) / 3) + 1 := of_decide_eq_true hgt_bool
    have hsum : deg (dualVec e) + deg e = 2 * n := deg_dualVec_add e
    have hle : deg (dualVec e) ≤ (2 * n) / 3 := by omega
    exact List.mem_filter.mpr ⟨mem_allVecs (dualVec e), decide_eq_true hle⟩
  have hle_len := nodup_length_le hnod_map hsub
  rw [List.length_map] at hle_len
  exact hle_len

def monom : {n : Nat} → Vec F3 n → Vec F3 n → F3
  | 0, Vec.nil, Vec.nil => F3.z1
  | _ + 1, Vec.cons e es, Vec.cons x xs => F3.powExp x e * monom es xs

def coeff1 (g : F3 → F3) : F3 → F3
  | F3.z0 => g F3.z0
  | F3.z1 => F3.z2 * g F3.z1 + g F3.z2
  | F3.z2 => F3.z2 * g F3.z0 + F3.z2 * g F3.z1 + F3.z2 * g F3.z2

theorem coeff1_zero (e : F3) : coeff1 (fun _ => F3.z0) e = F3.z0 := by
  cases e <;> rfl

theorem coeff1_add (g1 g2 : F3 → F3) (e : F3) :
    coeff1 (fun x => g1 x + g2 x) e = coeff1 g1 e + coeff1 g2 e := by
  cases e <;> simp only [coeff1] <;>
    cases (g1 F3.z0) <;> cases (g1 F3.z1) <;> cases (g1 F3.z2) <;>
    cases (g2 F3.z0) <;> cases (g2 F3.z1) <;> cases (g2 F3.z2) <;> rfl

theorem coeff1_smul (k : F3) (g : F3 → F3) (e : F3) :
    coeff1 (fun x => k * g x) e = k * coeff1 g e := by
  cases e <;> simp only [coeff1] <;> cases k <;>
    cases (g F3.z0) <;> cases (g F3.z1) <;> cases (g F3.z2) <;> rfl

theorem coeff1_recon (g : F3 → F3) (x : F3) :
    (coeff1 g F3.z0 * F3.powExp x F3.z0 + coeff1 g F3.z1 * F3.powExp x F3.z1) +
      coeff1 g F3.z2 * F3.powExp x F3.z2 = g x := by
  simp only [coeff1]
  cases x <;> cases (g F3.z0) <;> cases (g F3.z1) <;> cases (g F3.z2) <;> rfl

def coeffs : (n : Nat) → (Vec F3 n → F3) → Vec F3 n → F3
  | 0, f, Vec.nil => f Vec.nil
  | n + 1, f, Vec.cons e0 es =>
    coeffs n (fun xs => coeff1 (fun x0 => f (Vec.cons x0 xs)) e0) es

theorem coeffs_zero : ∀ (n : Nat) (e : Vec F3 n), coeffs n (fun _ => F3.z0) e = F3.z0
  | 0, Vec.nil => rfl
  | n + 1, Vec.cons e0 es => by
    simp only [coeffs]
    have h0 : (fun _ : Vec F3 n => coeff1 (fun _ => F3.z0) e0) = (fun _ : Vec F3 n => F3.z0) := by
      funext _; exact coeff1_zero e0
    rw [h0]
    exact coeffs_zero n es

theorem coeffs_add : ∀ (n : Nat) (f g : Vec F3 n → F3) (e : Vec F3 n),
    coeffs n (fun x => f x + g x) e = coeffs n f e + coeffs n g e
  | 0, f, g, Vec.nil => rfl
  | n + 1, f, g, Vec.cons e0 es => by
    simp only [coeffs]
    have hfg :
        (fun xs => coeff1 (fun x0 => f (Vec.cons x0 xs) + g (Vec.cons x0 xs)) e0) =
        (fun xs => coeff1 (fun x0 => f (Vec.cons x0 xs)) e0 +
                   coeff1 (fun x0 => g (Vec.cons x0 xs)) e0) := by
      funext xs; exact coeff1_add _ _ e0
    rw [hfg]
    exact coeffs_add n _ _ es

theorem coeffs_smul : ∀ (n : Nat) (k : F3) (f : Vec F3 n → F3) (e : Vec F3 n),
    coeffs n (fun x => k * f x) e = k * coeffs n f e
  | 0, k, f, Vec.nil => rfl
  | n + 1, k, f, Vec.cons e0 es => by
    simp only [coeffs]
    have hkf :
        (fun xs => coeff1 (fun x0 => k * f (Vec.cons x0 xs)) e0) =
        (fun xs => k * coeff1 (fun x0 => f (Vec.cons x0 xs)) e0) := by
      funext xs; exact coeff1_smul k _ e0
    rw [hkf]
    exact coeffs_smul n k _ es

theorem eval_coeffs : ∀ (n : Nat) (f : Vec F3 n → F3) (x : Vec F3 n),
    sumF3 (allVecs n) (fun e => coeffs n f e * monom e x) = f x
  | 0, f, Vec.nil => by
    simp [allVecs, sumF3, coeffs, monom, F3.mul_one, F3.add_zero]
  | n + 1, f, Vec.cons x0 xs => by
    simp only [allVecs, sumF3_append, sumF3_map, coeffs, monom]
    have pull (e0 : F3) :
        sumF3 (allVecs n)
          (fun es => coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es *
            (F3.powExp x0 e0 * monom es xs)) =
        coeff1 (fun y0 => f (Vec.cons y0 xs)) e0 * F3.powExp x0 e0 := by
      have hswap :
          (fun es => coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es *
            (F3.powExp x0 e0 * monom es xs)) =
          (fun es => (coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es *
            monom es xs) * F3.powExp x0 e0) := by
        funext es
        cases (coeffs n (fun ys => coeff1 (fun y0 => f (Vec.cons y0 ys)) e0) es) <;>
          cases (F3.powExp x0 e0) <;> cases (monom es xs) <;> rfl
      rw [hswap, ← sumF3_mul_right, eval_coeffs n]
    rw [pull F3.z0, pull F3.z1, pull F3.z2]
    exact coeff1_recon (fun y0 => f (Vec.cons y0 xs)) x0

def deltaFn {n : Nat} (a x : Vec F3 n) : F3 :=
  if x = a then F3.z1 else F3.z0

def evalAtList {n : Nat} : (pts : List (Vec F3 n)) → Vec F3 pts.length → Vec F3 n → F3
  | [], Vec.nil, _ => F3.z0
  | a :: as, Vec.cons c0 cs, x => c0 * deltaFn a x + evalAtList as cs x

theorem evalAtList_outside {n : Nat} :
    ∀ (pts : List (Vec F3 n)) (c : Vec F3 pts.length) (z : Vec F3 n),
      z ∉ pts → evalAtList pts c z = F3.z0
  | [], Vec.nil, _, _ => rfl
  | a :: as, Vec.cons c0 cs, z, hnot => by
    have hza : z ≠ a := fun heq => hnot (heq ▸ List.Mem.head as)
    have hzas : z ∉ as := fun hmem => hnot (List.Mem.tail a hmem)
    simp only [evalAtList, deltaFn, hza, ↓reduceIte, F3.mul_zero, F3.zero_add]
    exact evalAtList_outside as cs z hzas

theorem evalAtList_head {n : Nat} (a : Vec F3 n) (as : List (Vec F3 n))
    (hnot : a ∉ as) (c0 : F3) (cs : Vec F3 as.length) :
    evalAtList (a :: as) (Vec.cons c0 cs) a = c0 := by
  simp only [evalAtList, deltaFn, ↓reduceIte, F3.mul_one]
  rw [evalAtList_outside as cs a hnot, F3.add_zero]

theorem evalAtList_tail {n : Nat} (a : Vec F3 n) (as : List (Vec F3 n))
    (hnot : a ∉ as) (c0 : F3) (cs : Vec F3 as.length) (x : Vec F3 n) (hx : x ∈ as) :
    evalAtList (a :: as) (Vec.cons c0 cs) x = evalAtList as cs x := by
  have hxa : x ≠ a := fun heq => hnot (heq ▸ hx)
  simp only [evalAtList, deltaFn, hxa, ↓reduceIte, F3.mul_zero, F3.zero_add]

theorem filter_congr_on_mem {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ x, x ∈ xs → p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem support_length_evalAtList {n : Nat} :
    ∀ {pts : List (Vec F3 n)}, IsNodup pts → ∀ (c : Vec F3 pts.length),
      (pts.filter (fun x => decide (evalAtList pts c x ≠ F3.z0))).length = weight c
  | [], _, Vec.nil => rfl
  | a :: as, IsNodup.cons hnot hnod, Vec.cons c0 cs => by
    simp only [List.filter]
    rw [evalAtList_head a as hnot c0 cs]
    have htail_eq :
        as.filter (fun x => decide (evalAtList (a :: as) (Vec.cons c0 cs) x ≠ F3.z0)) =
        as.filter (fun x => decide (evalAtList as cs x ≠ F3.z0)) := by
      apply filter_congr_on_mem
      intro x hx
      rw [evalAtList_tail a as hnot c0 cs x hx]
    rw [htail_eq]
    have ih := support_length_evalAtList hnod cs
    simp only [weight]
    by_cases hc0 : c0 = F3.z0
    · subst hc0
      have hd0 : decide (F3.z0 ≠ F3.z0) = false := rfl
      rw [hd0]
      simp only [↓reduceIte, Nat.zero_add]
      exact ih
    · have hd1 : decide (c0 ≠ F3.z0) = true := decide_eq_true hc0
      rw [hd1]
      simp only [hc0, ↓reduceIte, List.length_cons]
      omega

theorem coeffs_evalAtList {n : Nat} :
    ∀ (pts : List (Vec F3 n)) (c : Vec F3 pts.length) (e : Vec F3 n),
      coeffs n (evalAtList pts c) e =
      dot (vecOfList (fun a => coeffs n (deltaFn a) e) pts) c
  | [], Vec.nil, e => by
    simp only [evalAtList, vecOfList, dot]
    exact coeffs_zero n e
  | a :: as, Vec.cons c0 cs, e => by
    have hfun :
        evalAtList (a :: as) (Vec.cons c0 cs) =
        (fun x => c0 * deltaFn a x + evalAtList as cs x) := rfl
    rw [hfun, coeffs_add, coeffs_smul, coeffs_evalAtList as cs e]
    simp only [vecOfList, dot, F3.mul_comm c0]

def bicoeff1 : F3 → F3 → F3 → F3
  | F3.z0, F3.z0, F3.z0 => F3.z1
  | F3.z1, F3.z1, F3.z0 => F3.z2
  | F3.z1, F3.z0, F3.z1 => F3.z2
  | F3.z2, F3.z2, F3.z0 => F3.z1
  | F3.z2, F3.z1, F3.z1 => F3.z2
  | F3.z2, F3.z0, F3.z2 => F3.z1
  | _, _, _ => F3.z0

theorem bicoeff1_deg {e a b : F3} (h : bicoeff1 e a b ≠ F3.z0) :
    F3.toDeg a + F3.toDeg b = F3.toDeg e := by
  cases e <;> cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

theorem bicoeff1_expand (e x y : F3) :
    F3.powExp ((-x) + (-y)) e =
    sumF3 [F3.z0, F3.z1, F3.z2] (fun a =>
      sumF3 [F3.z0, F3.z1, F3.z2] (fun b =>
        bicoeff1 e a b * F3.powExp x a * F3.powExp y b)) := by
  cases e <;> cases x <;> cases y <;> rfl

def bicoeff : {n : Nat} → Vec F3 n → Vec F3 n → Vec F3 n → F3
  | 0, Vec.nil, Vec.nil, Vec.nil => F3.z1
  | _ + 1, Vec.cons e es, Vec.cons a as, Vec.cons b bs =>
    bicoeff1 e a b * bicoeff es as bs

theorem bicoeff_deg : ∀ {n : Nat} {e a b : Vec F3 n},
    bicoeff e a b ≠ F3.z0 → deg a + deg b = deg e
  | 0, Vec.nil, Vec.nil, Vec.nil, _ => rfl
  | _ + 1, Vec.cons e es, Vec.cons a as, Vec.cons b bs, h => by
    simp only [bicoeff] at h
    have h1 : bicoeff1 e a b ≠ F3.z0 := fun h0 => h (by rw [h0, F3.zero_mul])
    have h2 : bicoeff es as bs ≠ F3.z0 := fun h0 => h (by rw [h0, F3.mul_zero])
    have hd1 := bicoeff1_deg h1
    have hd2 := bicoeff_deg h2
    simp only [deg]
    omega

theorem sumF3_allVecs_succ {n : Nat} (f : Vec F3 (n + 1) → F3) :
    sumF3 (allVecs (n + 1)) f =
    sumF3 [F3.z0, F3.z1, F3.z2] (fun c => sumF3 (allVecs n) (fun u => f (Vec.cons c u))) := by
  simp only [allVecs, sumF3_append, sumF3_map, sumF3, F3.add_zero]
  cases (sumF3 (allVecs n) (fun u => f (Vec.cons F3.z0 u))) <;>
    cases (sumF3 (allVecs n) (fun u => f (Vec.cons F3.z1 u))) <;>
    cases (sumF3 (allVecs n) (fun u => f (Vec.cons F3.z2 u))) <;> rfl

theorem monom_neg_add_expand : ∀ {n : Nat} (e x y : Vec F3 n),
    monom e (vadd (vneg x) (vneg y)) =
    sumF3 (allVecs n) (fun a =>
      sumF3 (allVecs n) (fun b => bicoeff e a b * monom a x * monom b y))
  | 0, Vec.nil, Vec.nil, Vec.nil => rfl
  | n + 1, Vec.cons e0 es, Vec.cons x0 xs, Vec.cons y0 ys => by
    simp only [vneg, vadd, monom]
    rw [bicoeff1_expand e0 x0 y0, monom_neg_add_expand es xs ys]
    rw [sumF3_allVecs_succ]
    rw [sumF3_mul_right]
    apply sumF3_congr
    intro a0 _
    rw [sumF3_mul_right]
    have hpull :
        sumF3 [F3.z0, F3.z1, F3.z2] (fun b0 =>
          bicoeff1 e0 a0 b0 * F3.powExp x0 a0 * F3.powExp y0 b0 *
            sumF3 (allVecs n) (fun as =>
              sumF3 (allVecs n) (fun bs => bicoeff es as bs * monom as xs * monom bs ys))) =
        sumF3 [F3.z0, F3.z1, F3.z2] (fun b0 =>
          sumF3 (allVecs n) (fun as =>
            (bicoeff1 e0 a0 b0 * F3.powExp x0 a0 * F3.powExp y0 b0) *
              sumF3 (allVecs n) (fun bs => bicoeff es as bs * monom as xs * monom bs ys))) :=
      sumF3_congr _ (fun _ _ => sumF3_mul_left _ _ _)
    rw [hpull, sumF3_comm [F3.z0, F3.z1, F3.z2] (allVecs n)]
    apply sumF3_congr
    intro as _
    rw [sumF3_allVecs_succ]
    apply sumF3_congr
    intro b0 _
    rw [sumF3_mul_left]
    apply sumF3_congr
    intro bs _
    simp only [bicoeff, monom]
    cases (bicoeff1 e0 a0 b0) <;> cases (F3.powExp x0 a0) <;> cases (F3.powExp y0 b0) <;>
      cases (bicoeff es as bs) <;> cases (monom as xs) <;> cases (monom bs ys) <;> rfl

def IsThreeTermAP {n : Nat} (x y z : Vec F3 n) : Prop :=
  vadd x z = vadd y y

theorem isThreeTermAP_iff_sum_zero {n : Nat} (x y z : Vec F3 n) :
    IsThreeTermAP x y z ↔ vadd (vadd x y) z = vzero n := by
  induction x with
  | nil =>
    cases y; cases z
    simp [IsThreeTermAP, vadd, vzero]
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      cases z with
      | cons c zs =>
        simp only [IsThreeTermAP, vadd, vzero]
        have h1d : (a + c = b + b) ↔ ((a + b) + c = F3.z0) := by
          cases a <;> cases b <;> cases c <;> decide
        constructor
        · intro h
          rcases vec_cons_inj h with ⟨hhead, htail⟩
          rw [h1d.mp hhead, (ih ys zs).mp htail]
        · intro h
          rcases vec_cons_inj h with ⟨hhead, htail⟩
          rw [h1d.mpr hhead, (ih ys zs).mpr htail]

def IsCapSet {n : Nat} (A : List (Vec F3 n)) : Prop :=
  IsNodup A ∧ ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A →
    vadd (vadd x y) z = vzero n → x = y ∧ y = z

theorem isCapSet_iff_no_distinct_AP {n : Nat} (A : List (Vec F3 n)) :
    IsCapSet A ↔
      (IsNodup A ∧ ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A →
        IsThreeTermAP x y z → ¬(x ≠ y ∧ y ≠ z ∧ x ≠ z)) := by
  constructor
  · rintro ⟨hnod, hcap⟩
    refine ⟨hnod, ?_⟩
    intro x hx y hy z hz hap ⟨hxy, _, _⟩
    have hz0 := (isThreeTermAP_iff_sum_zero x y z).mp hap
    exact hxy (hcap x hx y hy z hz hz0).1
  · rintro ⟨hnod, hno⟩
    refine ⟨hnod, ?_⟩
    intro x hx y hy z hz hz0
    have hap := (isThreeTermAP_iff_sum_zero x y z).mpr hz0
    by_cases hxy : x = y
    · subst hxy
      have hzx : z = x := eq_of_vsum_zero_left hz0
      exact ⟨rfl, hzx.symm⟩
    · by_cases hyz : y = z
      · subst hyz
        have hxy' : x = y := eq_of_vsum_zero_right hz0
        exact ⟨hxy', rfl⟩
      · by_cases hxz : x = z
        · subst hxz
          have hyx : y = x := eq_of_vsum_zero_mid hz0
          exact ⟨hyx.symm, hyx⟩
        · exact False.elim (hno x hx y hy z hz hap ⟨hxy, hyz, hxz⟩)

theorem capset_polynomial_bound {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length ≤ 3 * (lowExps n).length := by
  rcases hA with ⟨hnodA, hcapA⟩
  let d := (2 * n) / 3
  let D := 2 * d + 1
  
  let eqs : List (Vec F3 A.length) :=
    (highExps n).map (fun e => vecOfList (fun a => coeffs n (deltaFn a) e) A)
  have heqs_len : eqs.length ≤ (lowExps n).length := by
    rw [List.length_map]
    exact highExps_length_le_lowExps n
  obtain ⟨c, hc_ker, hc_wt⟩ := kernel_hamming_bound A.length eqs
  let P : Vec F3 n → F3 := evalAtList A c
  
  let Sigma : List (Vec F3 n) := A.filter (fun x => decide (P x ≠ F3.z0))
  have hSigma_nod : IsNodup Sigma := isNodup_filter _ hnodA
  have hSigma_len : Sigma.length = weight c := support_length_evalAtList hnodA c
  
  have hP_deg : ∀ t : Vec F3 n,
      P t = sumF3 (midExps n) (fun e => coeffs n P e * monom e t) := by
    intro t
    rw [← eval_coeffs n P t]
    apply sumF3_filter_eq_of_vanish
    intro e _ hmid_false
    have hgt : deg e > D := by
      cases hle : decide (deg e ≤ D) with
      | true => rw [hle] at hmid_false; cases hmid_false
      | false =>
        have hnot : ¬(deg e ≤ D) := of_decide_eq_false hle
        omega
    have he_high : e ∈ highExps n :=
      List.mem_filter.mpr ⟨mem_allVecs e, decide_eq_true hgt⟩
    have hcoeff0 : coeffs n P e = F3.z0 := by
      show coeffs n (evalAtList A c) e = F3.z0
      rw [coeffs_evalAtList]
      exact hc_ker _ (List.mem_map_of_mem he_high)
    rw [hcoeff0, F3.zero_mul]
  
  let Gamma (a b : Vec F3 n) : F3 :=
    sumF3 (midExps n) (fun e => coeffs n P e * bicoeff e a b)
  have hGamma_vanish : ∀ a b : Vec F3 n, deg a > d → deg b > d → Gamma a b = F3.z0 := by
    intro a b ha hb
    apply sumF3_eq_zero
    intro e he
    have he_le : deg e ≤ D := of_decide_eq_true (List.mem_filter.mp he).2
    have hbi0 : bicoeff e a b = F3.z0 := by
      if hne : bicoeff e a b = F3.z0 then
        exact hne
      else
        have hdeg := bicoeff_deg hne
        omega
    rw [hbi0, F3.mul_zero]
  let highA : List (Vec F3 n) :=
    (allVecs n).filter (fun a => !decide (deg a ≤ d))
  let terms1 : List ((Vec F3 n → F3) × (Vec F3 n → F3)) :=
    (lowExps n).map (fun a =>
      (fun x => monom a x,
       fun y => sumF3 (allVecs n) (fun b => Gamma a b * monom b y)))
  let terms2 : List ((Vec F3 n → F3) × (Vec F3 n → F3)) :=
    (lowExps n).map (fun b =>
      (fun x => sumF3 highA (fun a => Gamma a b * monom a x),
       fun y => monom b y))
  let terms := terms1 ++ terms2
  have hterms_len : terms.length = 2 * (lowExps n).length := by
    simp only [terms, terms1, terms2, List.length_append, List.length_map]
    omega
  
  have hP_expand : ∀ x y : Vec F3 n,
      sumF3 terms (fun uv => uv.1 x * uv.2 y) = P (vadd (vneg x) (vneg y)) := by
    intro x y
    rw [hP_deg (vadd (vneg x) (vneg y))]
    
    have hrhs :
        sumF3 (midExps n) (fun e => coeffs n P e * monom e (vadd (vneg x) (vneg y))) =
        sumF3 (allVecs n) (fun a =>
          sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) := by
      have step1 :
          sumF3 (midExps n) (fun e => coeffs n P e * monom e (vadd (vneg x) (vneg y))) =
          sumF3 (midExps n) (fun e =>
            sumF3 (allVecs n) (fun a =>
              sumF3 (allVecs n) (fun b =>
                coeffs n P e * (bicoeff e a b * monom a x * monom b y)))) := by
        apply sumF3_congr
        intro e _
        rw [monom_neg_add_expand e x y, sumF3_mul_left]
        apply sumF3_congr
        intro a _
        rw [sumF3_mul_left]
      rw [step1, sumF3_comm (midExps n) (allVecs n)]
      apply sumF3_congr
      intro a _
      rw [sumF3_comm (midExps n) (allVecs n)]
      apply sumF3_congr
      intro b _
      show sumF3 (midExps n) (fun e => coeffs n P e * (bicoeff e a b * monom a x * monom b y)) =
        sumF3 (midExps n) (fun e => coeffs n P e * bicoeff e a b) * monom a x * monom b y
      rw [sumF3_mul_right, sumF3_mul_right]
      apply sumF3_congr
      intro e _
      cases (coeffs n P e) <;> cases (bicoeff e a b) <;>
        cases (monom a x) <;> cases (monom b y) <;> rfl
    rw [hrhs]
    
    rw [sumF3_filter_split (allVecs n) (fun a => decide (deg a ≤ d))]
    simp only [terms, sumF3_append]
    
    have ht1 :
        sumF3 terms1 (fun uv => uv.1 x * uv.2 y) =
        sumF3 (lowExps n) (fun a =>
          sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) := by
      simp only [terms1, sumF3_map]
      apply sumF3_congr
      intro a _
      rw [sumF3_mul_left]
      apply sumF3_congr
      intro b _
      cases (monom a x) <;> cases (Gamma a b) <;> cases (monom b y) <;> rfl
    
    have ht2 :
        sumF3 terms2 (fun uv => uv.1 x * uv.2 y) =
        sumF3 highA (fun a =>
          sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) := by
      have hfilt :
          sumF3 highA (fun a =>
            sumF3 (allVecs n) (fun b => Gamma a b * monom a x * monom b y)) =
          sumF3 highA (fun a =>
            sumF3 (lowExps n) (fun b => Gamma a b * monom a x * monom b y)) := by
        apply sumF3_congr
        intro a ha
        have ha_not : (!decide (deg a ≤ d)) = true := (List.mem_filter.mp ha).2
        have ha_gt : deg a > d := by
          cases hda : decide (deg a ≤ d) with
          | true => rw [hda] at ha_not; cases ha_not
          | false =>
            have hn : ¬(deg a ≤ d) := of_decide_eq_false hda
            omega
        apply sumF3_filter_eq_of_vanish
        intro b _ hb_false
        have hb_gt : deg b > d := by
          have hn : ¬(deg b ≤ d) := of_decide_eq_false hb_false
          omega
        rw [hGamma_vanish a b ha_gt hb_gt, F3.zero_mul, F3.zero_mul]
      rw [hfilt, sumF3_comm highA (lowExps n)]
      simp only [terms2, sumF3_map]
      apply sumF3_congr
      intro b _
      rw [sumF3_mul_right]
    rw [ht1]
    show sumF3 (lowExps n) _ + sumF3 terms2 _ = sumF3 (lowExps n) _ + sumF3 highA _
    rw [ht2]
  
  have hdiag : ∀ x, x ∈ Sigma → ∀ y, y ∈ Sigma →
      sumF3 terms (fun uv => uv.1 x * uv.2 y) = (if x = y then P x else F3.z0) := by
    intro x hx y hy
    rw [hP_expand x y]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, vneg_sub_self]
    · simp only [hxy, ↓reduceIte]
      have hxA : x ∈ A := (List.mem_filter.mp hx).1
      have hyA : y ∈ A := (List.mem_filter.mp hy).1
      have hz_notA : vadd (vneg x) (vneg y) ∉ A := by
        intro hzA
        have hsum0 : vadd (vadd x y) (vadd (vneg x) (vneg y)) = vzero n := vadd_neg_third x y
        exact hxy (hcapA x hxA y hyA _ hzA hsum0).1
      exact evalAtList_outside A c _ hz_notA
  have hd_ne : ∀ x, x ∈ Sigma → P x ≠ F3.z0 :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  
  have hrank : Sigma.length ≤ terms.length :=
    diagonal_rank_bound Sigma hSigma_nod P hd_ne terms hdiag
  omega

end FieldsCapSet



namespace FieldsCapSet

theorem deg_le_two_mul : ∀ {n : Nat} (e : Vec F3 n), deg e ≤ 2 * n
  | 0, Vec.nil => Nat.le_refl 0
  | n + 1, Vec.cons a es => by
    have ha := F3.toDeg_le_two a
    have hes := deg_le_two_mul es
    simp only [deg]
    omega

theorem pow_le_pow_of_le {a b : Nat} (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_of_le hab k) hab

theorem pow_pos_of_pos {a : Nat} (ha : a > 0) : ∀ k : Nat, a ^ k > 0
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (pow_pos_of_pos ha k) ha

theorem mul_pow_eq (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [Nat.pow_succ, mul_pow_eq a b n]
    
    rw [Nat.mul_assoc (a ^ n) (b ^ n) (a * b),
        ← Nat.mul_assoc (b ^ n) a b,
        Nat.mul_comm (b ^ n) a,
        Nat.mul_assoc a (b ^ n) b,
        ← Nat.mul_assoc (a ^ n) a (b ^ n * b)]

theorem pow_mul_eq (a m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by simp
  | n + 1 => by
    have hm : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [hm, Nat.pow_add, Nat.pow_succ, pow_mul_eq a m n]

theorem cross_pow_le {a b c d : Nat} (h : a * d ≤ c * b) :
    ∀ n : Nat, a ^ n * d ^ n ≤ c ^ n * b ^ n := by
  intro n
  rw [← mul_pow_eq a d n, ← mul_pow_eq c b n]
  exact pow_le_pow_of_le h n

theorem sumNat_congr {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ x, x ∈ xs → f x = g x) : sumNat xs f = sumNat xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumNat]
    rw [h x (List.Mem.head rest), ih (fun y hy => h y (List.Mem.tail x hy))]

def genWeight (p q n : Nat) (e : Vec F3 n) : Nat :=
  p ^ (3 * deg e) * q ^ (6 * n - 3 * deg e)

theorem sumNat_genWeight (p q : Nat) :
    ∀ n : Nat, sumNat (allVecs n) (genWeight p q n) = (q ^ 6 + p ^ 3 * q ^ 3 + p ^ 6) ^ n
  | 0 => by
    simp [allVecs, sumNat, genWeight, deg]
  | n + 1 => by
    simp only [allVecs, sumNat_append, sumNat_map]
    have h0 :
        sumNat (allVecs n) (fun es => genWeight p q (n + 1) (Vec.cons F3.z0 es)) =
        q ^ 6 * sumNat (allVecs n) (genWeight p q n) := by
      rw [sumNat_mul_left]
      apply sumNat_congr
      intro es _
      have hdeg := deg_le_two_mul es
      have hexp : 6 * (n + 1) - 3 * deg (Vec.cons F3.z0 es) = (6 * n - 3 * deg es) + 6 := by
        simp only [deg, F3.toDeg]; omega
      have hd0 : 3 * deg (Vec.cons F3.z0 es) = 3 * deg es := by simp [deg, F3.toDeg]
      rw [genWeight, genWeight, hexp, hd0, Nat.pow_add]
      ac_rfl
    have h1 :
        sumNat (allVecs n) (fun es => genWeight p q (n + 1) (Vec.cons F3.z1 es)) =
        (p ^ 3 * q ^ 3) * sumNat (allVecs n) (genWeight p q n) := by
      rw [sumNat_mul_left]
      apply sumNat_congr
      intro es _
      have hdeg := deg_le_two_mul es
      have hexp : 6 * (n + 1) - 3 * deg (Vec.cons F3.z1 es) = (6 * n - 3 * deg es) + 3 := by
        simp only [deg, F3.toDeg]; omega
      have hd1 : 3 * deg (Vec.cons F3.z1 es) = 3 * deg es + 3 := by
        simp only [deg, F3.toDeg]; omega
      rw [genWeight, genWeight, hexp, hd1, Nat.pow_add, Nat.pow_add]
      ac_rfl
    have h2 :
        sumNat (allVecs n) (fun es => genWeight p q (n + 1) (Vec.cons F3.z2 es)) =
        p ^ 6 * sumNat (allVecs n) (genWeight p q n) := by
      rw [sumNat_mul_left]
      apply sumNat_congr
      intro es _
      have hdeg := deg_le_two_mul es
      have hexp : 6 * (n + 1) - 3 * deg (Vec.cons F3.z2 es) = 6 * n - 3 * deg es := by
        simp only [deg, F3.toDeg]; omega
      have hd2 : 3 * deg (Vec.cons F3.z2 es) = 3 * deg es + 6 := by
        simp only [deg, F3.toDeg]; omega
      rw [genWeight, genWeight, hexp, hd2, Nat.pow_add]
      ring
    rw [h0, h1, h2, sumNat_genWeight p q n]
    rw [Nat.pow_succ _ n, ← Nat.right_distrib, ← Nat.right_distrib]
    ac_rfl

theorem lowExps_saddle_bound {p q : Nat} (hpq : p ≤ q) (n : Nat) :
    (lowExps n).length * (p ^ 2 * q ^ 4) ^ n ≤ (q ^ 6 + p ^ 3 * q ^ 3 + p ^ 6) ^ n := by
  rw [← sumNat_genWeight p q n]
  apply Nat.le_trans _
    (sumNat_filter_le (allVecs n) (fun e => decide (deg e ≤ (2 * n) / 3)) (genWeight p q n))
  apply sumNat_const_le
  intro e he
  have hle : deg e ≤ (2 * n) / 3 := of_decide_eq_true (List.mem_filter.mp he).2
  have h3 : 3 * deg e ≤ 2 * n := by omega
  let k := 2 * n - 3 * deg e
  have hk1 : 3 * deg e + k = 2 * n := by omega
  have hk2 : 6 * n - 3 * deg e = 4 * n + k := by omega
  have hpow : (p ^ 2 * q ^ 4) ^ n = p ^ (3 * deg e) * p ^ k * q ^ (4 * n) := by
    rw [mul_pow_eq, ← pow_mul_eq p 2 n, ← pow_mul_eq q 4 n, ← hk1, Nat.pow_add]
  rw [hpow, genWeight, hk2, Nat.pow_add q (4 * n) k]
  have hpk : p ^ k ≤ q ^ k := pow_le_pow_of_le hpq k
  have hstep :
      p ^ (3 * deg e) * p ^ k * q ^ (4 * n) ≤ p ^ (3 * deg e) * q ^ k * q ^ (4 * n) :=
    Nat.mul_le_mul_right (q ^ (4 * n)) (Nat.mul_le_mul_left (p ^ (3 * deg e)) hpk)
  have hrhs : p ^ (3 * deg e) * q ^ k * q ^ (4 * n) = p ^ (3 * deg e) * (q ^ (4 * n) * q ^ k) := by
    ac_rfl
  rw [← hrhs]
  exact hstep

theorem capset_exponential_parametric {p q : Nat} (hpq : p ≤ q)
    {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * (p ^ 2 * q ^ 4) ^ n ≤ 3 * (q ^ 6 + p ^ 3 * q ^ 3 + p ^ 6) ^ n := by
  have hpoly := capset_polynomial_bound A hA
  have hsaddle := lowExps_saddle_bound hpq n
  have h1 : A.length * (p ^ 2 * q ^ 4) ^ n ≤ (3 * (lowExps n).length) * (p ^ 2 * q ^ 4) ^ n :=
    Nat.mul_le_mul_right _ hpoly
  have h2 : (3 * (lowExps n).length) * (p ^ 2 * q ^ 4) ^ n =
      3 * ((lowExps n).length * (p ^ 2 * q ^ 4) ^ n) := Nat.mul_assoc 3 _ _
  rw [h2] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 3 hsaddle)

theorem capset_bound_12digits {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * 6953815548190681 ^ n ≤ 3 * 19158489294939613 ^ n := by
  have h := capset_exponential_parametric (p := 389) (q := 463) (by decide) A hA
  have hpq1 : 389 ^ 2 * 463 ^ 4 = 6953815548190681 := by decide
  have hpq2 : 463 ^ 6 + 389 ^ 3 * 463 ^ 3 + 389 ^ 6 = 19158489294939613 := by decide
  rw [hpq1, hpq2] at h
  exact h

theorem capset_bound_2755105 {n : Nat} (A : List (Vec F3 n)) (hA : IsCapSet A) :
    A.length * 1000000 ^ n ≤ 3 * 2755105 ^ n := by
  have h := capset_exponential_parametric (p := 21) (q := 25) (by decide) A hA
  have hd1 : 21 ^ 2 * 25 ^ 4 = 172265625 := by decide
  have hd2 : 25 ^ 6 + 21 ^ 3 * 25 ^ 3 + 21 ^ 6 = 474609871 := by decide
  rw [hd1, hd2] at h
  have hcross : 474609871 ^ n * 1000000 ^ n ≤ 2755105 ^ n * 172265625 ^ n :=
    cross_pow_le (by decide) n
  
  have hmul :
      (A.length * 1000000 ^ n) * 172265625 ^ n ≤ (3 * 2755105 ^ n) * 172265625 ^ n := by
    have lhs_eq :
        (A.length * 1000000 ^ n) * 172265625 ^ n = (A.length * 172265625 ^ n) * 1000000 ^ n := by
      ac_rfl
    rw [lhs_eq]
    apply Nat.le_trans (Nat.mul_le_mul_right (1000000 ^ n) h)
    have mid_eq :
        (3 * 474609871 ^ n) * 1000000 ^ n = 3 * (474609871 ^ n * 1000000 ^ n) := by ac_rfl
    have rhs_eq :
        (3 * 2755105 ^ n) * 172265625 ^ n = 3 * (2755105 ^ n * 172265625 ^ n) := by ac_rfl
    rw [mid_eq, rhs_eq]
    exact Nat.mul_le_mul_left 3 hcross
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos_of_pos (by decide) n)

end FieldsCapSet


namespace FieldsCapSet

def f3ToZMod : F3 → ZMod 3
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2

theorem f3ToZMod_add (a b : F3) :
    f3ToZMod (a + b) = f3ToZMod a + f3ToZMod b := by
  cases a <;> cases b <;> decide

def zModToF3 (a : ZMod 3) : F3 :=
  if a = 0 then .z0 else if a = 1 then .z1 else .z2

theorem f3ToZMod_zModToF3 (a : ZMod 3) : f3ToZMod (zModToF3 a) = a := by
  fin_cases a <;> rfl

def vecToFn : {n : ℕ} → Vec F3 n → (Fin n → ZMod 3)
  | 0, .nil => fun i => Fin.elim0 i
  | n + 1, .cons a v => Fin.cases (f3ToZMod a) (vecToFn v)

def fnToVec : {n : ℕ} → (Fin n → ZMod 3) → Vec F3 n
  | 0, _ => .nil
  | n + 1, a => .cons (zModToF3 (a 0)) (fnToVec (fun i => a i.succ))

theorem vecToFn_fnToVec {n : ℕ} (a : Fin n → ZMod 3) :
    vecToFn (fnToVec a) = a := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [fnToVec, vecToFn, f3ToZMod_zModToF3]
    · simpa only [fnToVec, vecToFn, Fin.cases_succ] using
        congrFun (ih (fun j => a j.succ)) j

theorem fnToVec_injective {n : ℕ} : Function.Injective (@fnToVec n) := by
  intro a b h
  simpa only [vecToFn_fnToVec] using congrArg vecToFn h

theorem vecToFn_vadd {n : ℕ} (u v : Vec F3 n) :
    vecToFn (vadd u v) = vecToFn u + vecToFn v := by
  induction u with
  | nil => cases v; funext i; exact Fin.elim0 i
  | cons a u ih =>
    cases v with
    | cons b v =>
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [vadd, vecToFn, f3ToZMod_add]
      · simpa only [vadd, vecToFn, Fin.cases_succ, Pi.add_apply] using
          congrFun (ih v) j

theorem vecToFn_vzero (n : ℕ) : vecToFn (vzero n) = 0 := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [vzero, vecToFn, f3ToZMod]
    · simpa only [vzero, vecToFn, Fin.cases_succ, Pi.zero_apply] using congrFun ih j

theorem fn_add_three {n : ℕ} (a : Fin n → ZMod 3) : a + a + a = 0 := by
  simpa only [vecToFn_vadd, vecToFn_fnToVec, vecToFn_vzero] using
    congrArg vecToFn (vadd_self_three (fnToVec a))

theorem listNodup_to_IsNodup {α : Type} (L : List α) (h : L.Nodup) : IsNodup L := by
  induction L with
  | nil => exact IsNodup.nil
  | cons a L ih =>
    rcases List.nodup_cons.mp h with ⟨ha, hL⟩
    exact IsNodup.cons ha (ih hL)

theorem finset_capset_transport {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y) :
    IsCapSet (A.toList.map fnToVec) := by
  classical
  refine ⟨isNodup_map (fun x y h => fnToVec_injective h)
    (listNodup_to_IsNodup A.toList A.nodup_toList), ?_⟩
  intro x hx y hy z hz hxyz
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
  rcases List.mem_map.mp hz with ⟨c, hc, rfl⟩
  have haA : a ∈ A := by simpa using ha
  have hbA : b ∈ A := by simpa using hb
  have hcA : c ∈ A := by simpa using hc
  have habc : a + b + c = 0 := by
    simpa only [vecToFn_vadd, vecToFn_fnToVec, vecToFn_vzero] using
      congrArg vecToFn hxyz
  have hap : a + c = b + b := by
    linear_combination habc - fn_add_three b
  have hab : a = b := hA a haA b hbA c hcA hap
  have hcb : c = b := hA c hcA b hbA a haA (by simpa only [add_comm] using hap)
  exact ⟨congrArg fnToVec hab, (congrArg fnToVec hcb).symm⟩

end FieldsCapSet

theorem Conjectures.Goldbach.EllenbergGijswijt2017CapSetExponentialBound :
    (letI := Classical.propDecidable;
      ∃ C : ℝ, C > 0 ∧ ∀ n : ℕ, n ≥ 1 → ∀ A : Finset (Fin n → ZMod 3),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y) →
      (A.card : ℝ) ≤ C * ((2756 : ℝ) / 1000) ^ n) := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro n _ A hA
  have h := FieldsCapSet.capset_bound_2755105 (A.toList.map FieldsCapSet.fnToVec)
    (FieldsCapSet.finset_capset_transport A hA)
  simp only [List.length_map, Finset.length_toList] at h
  have hr : (A.card : ℝ) * (1000000 : ℝ)^n ≤ 3 * (2755105 : ℝ)^n := by
    exact_mod_cast h
  have hpos : 0 < (1000000 : ℝ)^n := by positivity
  calc
    (A.card : ℝ) ≤ (3 * (2755105 : ℝ)^n) / (1000000 : ℝ)^n :=
      (le_div_iff₀ hpos).mpr hr
    _ = 3 * ((2755105 : ℝ) / 1000000)^n := by rw [div_pow, mul_div_assoc]
    _ ≤ 3 * ((2756 : ℝ) / 1000)^n := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num)
          (by norm_num : (2755105 : ℝ) / 1000000 ≤ (2756 : ℝ) / 1000) n)
        (by norm_num)

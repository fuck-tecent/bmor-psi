import Conjectures.Erdos.P364.Digits
import Conjectures.Erdos.P364.Geometry
import Conjectures.Erdos.P364.Search
import Conjectures.Erdos.P364.Unimodular

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Grid.lean -/
section
namespace BealWork.Packed

def digits (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * (2^w)^i

variable {w n l i j x : ℕ} {f g : ℕ → ℕ}

lemma digits_succ (w n : ℕ) (f : ℕ → ℕ) :
    digits w (n+1) f = f 0 + 2^w * digits w n (fun i => f (i+1)) := by
  unfold digits
  rw [Finset.sum_range_succ',pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_succ]
  ring

lemma digits_lt (hf : ∀ i < n, f i < 2^w) : digits w n f < (2^w)^n := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega))
    have hh := Nat.mul_le_mul_left (2^w) h
    have := hf 0 (by omega)
    rw [digits_succ,pow_succ']
    rw [Nat.mul_succ] at hh
    omega

lemma digit_digits (hf : ∀ i < n, f i < 2^w) (i : ℕ) :
    digit w (digits w n f) i = if i<n then f i else 0 := by
  induction n generalizing i f with
  | zero => simp [digits,digit]
  | succ n ih =>
    have h := hf 0 (by omega)
    rw [digits_succ]
    cases i with
    | zero =>
      simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h,Nat.succ_pos,ite_true]
    | succ i =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h,zero_add]
      simp only [Nat.succ_lt_succ_iff]
      exact ih (f:=fun k => f (k+1)) (fun k hk => hf _ (by omega)) i

lemma digit_nested (w x : ℕ) (hi : i<l) (j : ℕ) :
    digit w x (i+l*j) = digit w (digit (w*l) x j) i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit,digit_bit]
  have he : w*(i+l*j)+k=w*l*j+(w*i+k) := by ring
  rw [he]
  by_cases hk : k < w
  · have ht : w*i+k<w*l := lt_of_lt_of_le (by omega : w*i+k<w*i+w)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi)
    simp [hk,ht]
  simp [hk]

lemma tile (w l n : ℕ) (f g : ℕ → ℕ) :
    digits w l f * digits (w*l) n g =
      digits (w*l) n (fun j => digits w l (fun i => f i * g j)) := by
  unfold digits
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma tile_digit (hf : ∀ i < l, ∀ j < n, f i * g j < 2^w)
    (hi : i<l) (hj : j<n) :
    digit w (digits w l f * digits (w*l) n g) (i+l*j) = f i * g j := by
  rw [tile,digit_nested w _ hi]
  have ht (k : ℕ) (hk : k<n) :
      digits w l (fun t => f t * g k) < 2^(w*l) := by
    rw [pow_mul]
    exact digits_lt (fun t ht => hf t ht k hk)
  rw [digit_digits ht,ite_eq_left hj,digit_digits (fun t ht => hf t ht j hj),ite_eq_left hi]

lemma tile_small {h : ℕ} (hw : h < 2^w) (hf : ∀ i < l, ∀ j < n, f i*g j ≤ h) :
    Small w (digits w l f * digits (w*l) n g) h := by
  intro t
  by_cases hl : l = 0
  · subst l; simp [digits,digit]
  have he : t % l + l*(t/l)=t := Nat.mod_add_div _ _
  have hi := Nat.mod_lt t (Nat.pos_of_ne_zero hl)
  rw [← he]
  by_cases hj : t/l<n
  · rw [tile_digit (fun i hi j hj => (hf i hi j hj).trans_lt hw) hi hj]
    exact hf _ hi _ hj
  rw [tile,digit_nested w _ hi]
  have ht (k : ℕ) (hk : k<n) :
      digits w l (fun t => f t * g k) < 2^(w*l) := by
    rw [pow_mul]
    exact digits_lt (fun t ht => (hf t ht k hk).trans_lt hw)
  rw [digit_digits ht,ite_eq_right hj,digit_zero]
  exact Nat.zero_le _

end BealWork.Packed
end

/- Series.lean -/
section
namespace BealWork.Packed

variable {w n : ℕ}

def diff (w n a b p : ℕ) := ((b <<< (w*n)) - (a + (p <<< w))) / (2^w-1)

lemma diff_eq (hw : 0<w) (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, f (i+1) = f i + g i) :
    diff w n (f 0) (f n) (digits w n g) = digits w n f := by
  have hh : digits w n f + f n * (2^w)^n =
      f 0 + 2^w * (digits w n f + digits w n g) := by
    have h1 : digits w (n+1) f = digits w n f + f n * (2^w)^n :=
      Finset.sum_range_succ _ _
    rw [← h1,digits_succ]
    congr 2
    simp only [digits,h,add_mul,Finset.sum_add_distrib]
  have h0 := base_gt hw
  have he : f n * (2^w)^n = (2^w-1)*digits w n f +
      (f 0 + digits w n g * 2^w) := by
    have h1 := Nat.sub_add_cancel h0.le
    have hx := congrArg (· * digits w n f) h1
    simp only [add_mul,one_mul] at hx
    rw [mul_add,mul_comm (2^w) (digits w n g)] at hh
    omega
  rw [diff,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul,he,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by omega : 0<2^w-1)]

lemma digits_add (w n : ℕ) (f g : ℕ → ℕ) :
    digits w n (fun i => f i + g i) = digits w n f + digits w n g := by
  simp only [digits,add_mul,Finset.sum_add_distrib]

lemma digits_mul (w n a : ℕ) (f : ℕ → ℕ) :
    digits w n (fun i => a * f i) = a * digits w n f := by
  simp only [digits,mul_assoc,Finset.mul_sum]

lemma digits_const (hw : 0<w) (n a : ℕ) :
    digits w n (fun _ => a) = a * ones w n := by
  induction n with
  | zero => simp [digits,ones]
  | succ n ih =>
    rw [digits_succ,ones_succ hw,ih]
    ring

def row1 (w n a h : ℕ) :=
  diff w n a (a+h*n) (h*ones w n)
def row2 (w n a h : ℕ) :=
  diff w n (a^2) ((a+h*n)^2) (2*h*row1 w n a h+h^2*ones w n)
def row3 (w n a h : ℕ) :=
  diff w n (a^3) ((a+h*n)^3) (3*h*row2 w n a h+3*h^2*row1 w n a h+h^3*ones w n)

lemma one_row (hw : 0<w) (n a h : ℕ) :
    row1 w n a h = digits w n (fun i => a+h*i) := by
  have ht := diff_eq hw n (fun i => a+h*i) (fun _ => h) (by intro; ring)
  simpa only [row1,digits_const hw,mul_zero,add_zero] using ht

lemma two_row (hw : 0<w) (n a h : ℕ) :
    row2 w n a h = digits w n (fun i => (a+h*i)^2) := by
  have ht := diff_eq hw n (fun i => (a+h*i)^2)
    (fun i => 2*h*(a+h*i)+h^2) (by intro; ring)
  simpa only [row2,one_row hw,mul_zero,add_zero,digits_add,digits_mul,digits_const hw] using ht

lemma three_row (hw : 0<w) (n a h : ℕ) :
    row3 w n a h = digits w n (fun i => (a+h*i)^3) := by
  have ht := diff_eq hw n (fun i => (a+h*i)^3)
    (fun i => 3*h*(a+h*i)^2+3*h^2*(a+h*i)+h^3) (by intro; ring)
  simpa only [row3,one_row hw,two_row hw,mul_zero,add_zero,digits_add,digits_mul,digits_const hw]
    using ht

def row (w n a h : ℕ) : ℕ → ℕ
  | 0 => ones w n
  | 1 => row1 w n a h
  | 2 => row2 w n a h
  | _ => row3 w n a h

lemma row_digits (hw : 0<w) (n a h d : ℕ) (hd : d≤3) :
    row w n a h d = digits w n (fun i => (a+h*i)^d) := by
  interval_cases d
  · simp only [row,pow_zero,digits_const hw,one_mul]
  · simpa only [row,pow_one] using one_row hw n a h
  · exact two_row hw n a h
  exact three_row hw n a h

end BealWork.Packed
end

/- Patch.lean -/
section
namespace BealWork.Packed

structure Axis where
  count : ℕ
  start : ℕ
  step : ℕ

def Axis.atIndex (a : Axis) (i : ℕ) := a.start+a.step*i
def Axis.good (a : Axis) : Prop := 0 < a.count ∧ a.atIndex (a.count-1) ≤ 2048

instance (a : Axis) : Decidable a.good := by unfold Axis.good; infer_instance

lemma Axis.bound {a : Axis} (h : a.good) {i : ℕ} (hi : i < a.count) :
    a.atIndex i ≤ 2048 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : i ≤ a.count-1)) _) h.2

structure Patch where
  hor : Axis
  vert : Axis

def Patch.Valid (p : Patch) : Prop := p.hor.good ∧ p.vert.good
instance (p : Patch) : Decidable p.Valid := by unfold Patch.Valid; infer_instance
def Patch.count (p : Patch) := p.hor.count*p.vert.count
def Patch.slot (p : Patch) (i j : ℕ) := i + p.hor.count*j

structure Member (p : Patch) (k : ℕ) (x y : ℤ) : Prop where
  cell : ∃ i j : ℕ, i < p.hor.count ∧ j < p.vert.count ∧
    k = p.slot i j ∧ x = p.hor.atIndex i ∧ y = p.vert.atIndex j

variable {p : Patch} {k : ℕ} {x y : ℤ}

lemma Member.lt (h : Member p k x y) : k < p.count := by
  obtain ⟨i,j,hi,hj,rfl,_,_⟩ := h.cell
  have hh := Nat.mul_le_mul_left p.hor.count (show j+1 ≤ p.vert.count from hj)
  rw [Nat.mul_succ] at hh
  unfold Patch.slot Patch.count
  omega

def mon (p : Patch) (a b : ℕ) :=
  row width p.hor.count p.hor.start p.hor.step a *
    row (width*p.hor.count) p.vert.count p.vert.start p.vert.step b

lemma mon_wire (hp : p.Valid) (h : Member p k x y) {a b e : ℕ} (hd : a+b=e) (he : e≤3) :
    Wire k (mon p a b) (2048^e) (x^a*y^b) := by
  obtain ⟨i,j,hi,hj,rfl,rfl,rfl⟩ := h.cell
  have hh : 0 < p.hor.count := hp.1.1
  have hb (l : ℕ) (hl : l < p.hor.count) (r : ℕ) (hr : r < p.vert.count) :
      p.hor.atIndex l^a * p.vert.atIndex r^b ≤ 2048^e := by
    rw [← hd,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Axis.bound hp.1 hl) a)
      (Nat.pow_le_pow_left (Axis.bound hp.2 hr) b)
  have hw : 2048^e < 2^width := by interval_cases e <;> decide
  unfold mon
  rw [row_digits (by decide : 0<width) _ _ _ _ (by omega),
    row_digits (Nat.mul_pos (by decide : 0<width) hh) _ _ _ _ (by omega)]
  constructor
  · exact tile_small hw hb
  change (digit width (digits width p.hor.count (fun r => p.hor.atIndex r ^ a) *
      digits (width*p.hor.count) p.vert.count (fun r => p.vert.atIndex r ^ b))
      (i+p.hor.count*j) : ℤ) = _
  rw [tile_digit (fun l hl r hr => (hb l hl r hr).trans_lt hw) hi hj]
  push_cast <;> rfl

end BealWork.Packed
end

/- SliceGrid.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def Included (p : Patch) (x y : ℤ) : Prop := ∃ i, Member p i x y
def Axis.hit (a : Axis) (x : ℤ) : Prop := ∃ j, j < a.count ∧ x = a.atIndex j

lemma included_iff {p : Patch} {x y : ℤ} :
    Included p x y ↔ p.hor.hit x ∧ p.vert.hit y := by
  constructor
  · rintro ⟨_,⟨⟨i,j,h1,h2,_,e,e'⟩⟩⟩
    exact ⟨⟨i,h1,e⟩,⟨j,h2,e'⟩⟩
  rintro ⟨⟨i,h1,e⟩,⟨j,h2,e'⟩⟩
  exact ⟨_,⟨⟨i,j,h1,h2,rfl,e,e'⟩⟩⟩

def Axis.first (a : Axis) := Axis.mk (a.count/2) a.start a.step
def Axis.last (a : Axis) := Axis.mk (a.count-a.count/2) (a.atIndex (a.count/2)) a.step

lemma Axis.split {a : Axis} {x : ℤ} (h : a.hit x) : a.first.hit x ∨ a.last.hit x := by
  obtain ⟨i,hi,rfl⟩ := h
  rcases lt_or_ge i (a.count/2) with e|e
  · exact .inl ⟨i,e,rfl⟩
  right
  refine ⟨i-a.count/2,by simp only [last];omega,?_⟩
  simp only [last,atIndex]
  rw [add_assoc,← Nat.mul_add,Nat.add_sub_of_le e]

def Patch.first (p : Patch) := if p.vert.count ≥ p.hor.count then
  Patch.mk p.hor p.vert.first else Patch.mk p.hor.first p.vert
def Patch.last (p : Patch) := if p.vert.count ≥ p.hor.count then
  Patch.mk p.hor p.vert.last else Patch.mk p.hor.last p.vert

lemma Included.split {p : Patch} {x y : ℤ} (h : Included p x y) :
    Included p.first x y ∨ Included p.last x y := by
  obtain ⟨ha,hb⟩ := included_iff.mp h
  rw [included_iff,included_iff,Patch.first,Patch.last]
  split_ifs
  · exact (Axis.split hb).imp (fun e => ⟨ha,e⟩) (fun e => ⟨ha,e⟩)
  exact (Axis.split ha).imp (fun e => ⟨e,hb⟩) (fun e => ⟨e,hb⟩)

def seg (t r d : ℕ) := Axis.mk ((t+d-r)/d) r d

lemma seg_hit {t r d x : ℕ} (hd : 0 < d) (hl : r ≤ x) (hr : x ≤ t) (he : d ∣ x-r) :
    (seg t r d).hit x := by
  obtain ⟨i,h⟩ := he
  refine ⟨i,?_,?_⟩
  · change i+1 ≤ (t+d-r)/d
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,Nat.mul_succ]
    omega
  simp only [seg,Axis.atIndex]
  omega

def Patch.low (p : Patch) (q : Quad) := q.eval p.hor.start p.vert.start

lemma Included.low_le {p : Patch} {q : Quad} {x y : ℤ} (h : Included p x y) (hp : q.Positive) :
    p.low q ≤ q.eval x y := by
  obtain ⟨⟨j,_,rfl⟩,⟨k,_,rfl⟩⟩ := included_iff.mp h
  have ha := hp.first
  have hb := hp.middle
  have hc := hp.last
  simp only [Patch.low,Quad.eval,Axis.atIndex]
  gcongr <;> omega

end BealWork.Packed
end

/- SumGrid.lean -/
section
namespace BealWork.Packed
open BealWork.Cone



 
structure Pair where
  pos : ℕ
  neg : ℕ

def Pair.add (a b : Pair) : Pair := ⟨a.pos+b.pos,a.neg+b.neg⟩
def Pair.part (a : ℕ) (c : ℤ) := Pair.mk (a*c.toNat) (a*(-c).toNat)

structure Delta (i : ℕ) (a : Pair) (h : ℕ) (v : ℤ) : Prop where
  pos : Small width a.pos h
  neg : Small width a.neg h
  val : (digit width a.pos i:ℤ) - digit width a.neg i = v

variable {i h k n : ℕ} {a b : Pair} {u v x y : ℤ} {p : Patch} {c : ℤ}

lemma Delta.add (ha : Delta i a h u) (hb : Delta i b k v) (hl : h+k < 2^width) :
    Delta i (a.add b) (h+k) (u+v) := by
  refine ⟨ha.pos.add hb.pos hl,ha.neg.add hb.neg hl,?_⟩
  simp only [Pair.add,ha.pos.add_digit hb.pos hl,ha.neg.add_digit hb.neg hl,Int.natCast_add]
  rw [← ha.val,← hb.val]
  ring

lemma Delta.value (ha : Delta i a h u) (hv : u = v) : Delta i a h v :=
  ⟨ha.pos,ha.neg,ha.val.trans hv⟩

lemma part_delta {m : ℕ} (hm : Wire i m h u) (hc : |c| ≤ k) (hl : h*k < 2^width) :
    Delta i (Pair.part m c) (h*k) (c*u) := by
  have hv := abs_le.mp hc
  have h1 : h*c.toNat ≤ h*k := Nat.mul_le_mul_left h (by omega)
  have h2 : h*(-c).toNat ≤ h*k := Nat.mul_le_mul_left h (by omega)
  have hp := hm.scale c.toNat (h1.trans_lt hl)
  have hn := hm.scale (-c).toNat (h2.trans_lt hl)
  refine ⟨fun j => (hp.small j).trans h1,fun j => (hn.small j).trans h2,?_⟩
  simp only [Pair.part,hp.exact',hn.exact']
  rw [← mul_sub,show (c.toNat:ℤ)-((-c).toNat:ℤ)=c by omega,mul_comm]

abbrev maxCoeff : ℕ := 2^39
def ok (f : Form) : Prop :=
  match f with
  | .two q => |q.a| ≤ maxCoeff ∧ |2*q.b| ≤ maxCoeff ∧ |q.c| ≤ maxCoeff
  | .three a b c d => |a| ≤ maxCoeff ∧ |3*b| ≤ maxCoeff ∧ |3*c| ≤ maxCoeff ∧ |d| ≤ maxCoeff

instance (f : Form) : Decidable (ok f) := by cases f <;> unfold ok <;> infer_instance

def pair (p : Patch) : Form → Pair
  | .two q =>
    ((Pair.part (mon p 2 0) q.a).add (Pair.part (mon p 1 1) (2*q.b))).add
      (Pair.part (mon p 0 2) q.c)
  | .three a b c d =>
    (((Pair.part (mon p 3 0) a).add (Pair.part (mon p 2 1) (3*b))).add
      (Pair.part (mon p 1 2) (3*c))).add (Pair.part (mon p 0 3) d)

lemma pair_delta {f : Form} (hp : p.Valid) (hm : Member p i x y) (h : ok f) :
    Delta i (pair p f) (2^77-1) (f.eval x y) := by
  have hw {a b : ℕ} (he : a+b≤3) : Wire i (mon p a b) (2048^3) (x^a*y^b) :=
    (mon_wire hp hm rfl he).weaken (Nat.pow_le_pow_right (by decide) he) rfl
  cases f with
  | two q =>
    have ha := part_delta (hw (by decide : 2+0≤3)) h.1 (by decide)
    have hb := part_delta (hw (by decide : 1+1≤3)) h.2.1 (by decide)
    have hc := part_delta (hw (by decide : 0+2≤3)) h.2.2 (by decide)
    have hz := (ha.add hb (by decide)).add hc (by decide)
    have ht := hz.value (v:=(Form.two q).eval x y) (by simp only [Form.eval,Quad.eval];ring)
    have hh : 2048^3*maxCoeff+2048^3*maxCoeff+2048^3*maxCoeff ≤ 2^77-1 := by decide
    exact ⟨fun j => (ht.pos j).trans hh,fun j => (ht.neg j).trans hh,ht.val⟩
  | three a b c d =>
    have ha := part_delta (hw (by decide : 3+0≤3)) h.1 (by decide)
    have hb := part_delta (hw (by decide : 2+1≤3)) h.2.1 (by decide)
    have hc := part_delta (hw (by decide : 1+2≤3)) h.2.2.1 (by decide)
    have hd := part_delta (hw (by decide : 0+3≤3)) h.2.2.2 (by decide)
    have hz := ((ha.add hb (by decide)).add hc (by decide)).add hd (by decide)
    have ht := hz.value (v:=(Form.three a b c d).eval x y) (by simp only [Form.eval];ring)
    have hh : 2048^3*maxCoeff+2048^3*maxCoeff+2048^3*maxCoeff+2048^3*maxCoeff ≤ 2^77-1 := by decide
    exact ⟨fun j => (ht.pos j).trans hh,fun j => (ht.neg j).trans hh,ht.val⟩

end BealWork.Packed
end

/- Ink.lean -/
section
namespace BealWork.Packed

lemma xor_ones {x k : ℕ} (h : x < 2^k) : (2^k-1) ^^^ x = 2^k-1-x := by
  have he := BitVec.toNat_not (x:=BitVec.ofNat k x)
  rw [BitVec.not_def,BitVec.toNat_xor,BitVec.toNat_allOnes,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h] at he
  exact he

def complement (n k x : ℕ) := fill width n (2^k-1) ^^^ x

variable {x a b n i k h h' : ℕ} {v : ℤ}

lemma complement_small (hk : k < width) (hs : Small width x (2^k-1)) (n : ℕ) :
    Small width (complement n k x) (2^k-1) := by
  intro j
  have h1 : 0 < 2^k := by positivity
  have h2 : 2^k-1 < 2^width := by have := Nat.pow_le_pow_right (by decide : 0<2) hk.le; omega
  have hm := small_fill (by decide) h2 n j
  have hx := hs j
  rw [complement,digit_xor]
  have ht := Nat.xor_lt_two_pow (show digit width (fill width n (2^k-1)) j < 2^k by omega)
      (show digit width x j < 2^k by omega)
  omega

lemma complement_digit (hk : k < width) (hi : i < n) (hs : digit width x i < 2^k) :
    digit width (complement n k x) i = 2^k-1-digit width x i := by
  have h2 : 2^k-1 < 2^width := by
    have := Nat.pow_le_pow_right (by decide : 0<2) hk.le
    have : 0 < 2^k := by positivity
    omega
  rw [complement,digit_xor,filled (by decide) h2 hi,xor_ones hs]

def coat (n a b : ℕ) :=
  let z := a + complement n 77 b + fill width n (bias+1)
  z &&& fill width n (span-1)

lemma coat_ok (hi : i < n) (ha : Small width a h) (hb : Small width b h')
    (hl : h ≤ 2^77-1) (hr : h' ≤ 2^77-1)
    (he : (digit width a i:ℤ) - digit width b i = v) (hv : |v| < bias) :
    Signed i (coat n a b) v := by
  have h1 : Small width a (2^77-1) := fun j => (ha j).trans hl
  have h2 : Small width b (2^77-1) := fun j => (hb j).trans hr
  have h3 := complement_small (by decide : 77<width) h2 n
  have h4 := small_fill (by decide : 0<width) (by decide : bias+1 < 2^width) n
  refine ⟨small_mask (small_fill (by decide) (by decide : span-1 < 2^width) n) _,?_⟩
  have h5 := h2 i
  have hv' := abs_lt.mp hv
  simp only [coat]
  rw [digit_and,filled (by decide : 0<width) (by decide : span-1 < 2^width) hi,
    Nat.and_two_pow_sub_one_eq_mod,(h1.add h3 (by decide)).add_digit h4 (by decide),
    h1.add_digit h3 (by decide),filled (by decide : 0<width) (by decide : bias+1 < 2^width) hi,
    complement_digit (by decide : 77<width) hi (show digit width b i < 2^77 by omega)]
  unfold bias at hv' ⊢
  omega

end BealWork.Packed
end

/- Paint.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def paint (p : Patch) (f : Form) :=
  let c := pair p f
  coat p.count c.pos c.neg

variable {p : Patch} {i k : ℕ} {x y : ℤ}

lemma paint_spec (hp : p.Valid) (hm : Member p i x y) {f : Form} (ho : ok f)
    (hv : |f.eval x y| < bias) : Signed i (paint p f) (f.eval x y) := by
  have hd := pair_delta hp hm ho
  exact coat_ok hm.lt hd.pos hd.neg le_rfl le_rfl hd.val hv

def chop (n x : ℕ) := x &&& fill width n (span-1)
lemma clipped {n h : ℕ} {v : ℤ} (hi : i<n) (hw : Wire i k h v) (hv : 0 ≤ v) (ht : v < span) :
    Raw i (chop n k) v := by
  refine ⟨small_mask (small_fill (by decide) (by decide : span-1 < 2^width) n) _,?_⟩
  rw [chop,digit_and,filled (by decide) (by decide : span-1 < 2^width) hi,
    Nat.and_two_pow_sub_one_eq_mod,Int.natCast_emod]
  exact hw.toReduced hv ht

def qok (q : Quad) : Prop :=
  0 ≤ q.a ∧ 0 ≤ q.b ∧ 0 ≤ q.c ∧ q.a ≤ 65536 ∧ 2*q.b ≤ 65536 ∧ q.c ≤ 65536

instance (q : Quad) : Decidable (qok q) := by unfold qok; infer_instance

def sizes (p : Patch) (q : Quad) :=
  mon p 2 0 * q.a.toNat + mon p 1 1 * (2*q.b).toNat + mon p 0 2 * q.c.toNat

lemma short_scale {i x : ℕ} {c v : ℤ} (hw : Wire i x (2048^2) v)
    (h1 : 0 ≤ c) (h2 : c ≤ 65536) : Wire i (x*c.toNat) (2048^2*65536) (v*c) := by
  have hh : 2048^2*c.toNat ≤ 2048^2*65536 := Nat.mul_le_mul_left _ (by omega)
  exact (hw.scale c.toNat (hh.trans_lt (by decide))).weaken hh (by rw [Int.toNat_of_nonneg h1])

lemma sizes_spec (hp : p.Valid) (hm : Member p i x y) {q : Quad} (ho : qok q) :
    Wire i (sizes p q) (2^40) (q.eval x y) := by
  obtain ⟨ha,hb,hc,h1,h2,h3⟩ := ho
  have ht {a b : ℕ} (he : a+b=2) := mon_wire hp hm he (by decide)
  have hA := short_scale (ht (a:=2) (b:=0) rfl) ha h1
  have hB := short_scale (ht (a:=1) (b:=1) rfl) (by omega) h2
  have hC := short_scale (ht (a:=0) (b:=2) rfl) hc h3
  exact ((hA.add hB (by decide)).add hC (by decide)).weaken (by decide)
    (by unfold Quad.eval; ring)

def weights (p : Patch) (q : Quad) (z : ℕ) := chop p.count (sizes p q*z)
lemma weights_spec (hp : p.Valid) (hm : Member p i x y) {q : Quad} (ho : qok q)
    {z : ℕ} (hz : z ≤ 2^38) (hv : 0 ≤ z*q.eval x y) (ht : z*q.eval x y < span) :
    Raw i (weights p q z) (z*q.eval x y) :=
  clipped hm.lt (((sizes_spec hp hm ho).scale z
    ((Nat.mul_le_mul_left _ hz).trans_lt (by decide))).value (mul_comm _ _)) hv ht

end BealWork.Packed
end

/- Loom.lean -/
section
namespace BealWork.Packed
open BealWork.Cone

def fitsSheet (s : Sheet) : Prop := ok s.a ∧ ok s.b ∧ ok s.c ∧ ok s.d
instance (s : Sheet) : Decidable (fitsSheet s) := by unfold fitsSheet; infer_instance

def weave (p : Patch) (s : Sheet) (q : Quad) (A C : ℕ) : Tape :=
  ⟨paint p s.a,paint p s.b,(if s.cubic then paint p s.c else 0),paint p s.d,
    weights p q A,weights p q C⟩

variable {p : Patch} {s : Sheet} {q g : Quad} {i A C : ℕ} {x y j k M : ℤ}

lemma eval_degree (s : Sheet) (x y : ℤ) : cubic (s.eval x y) = s.cubic := by
  cases e : s.cubic <;> simp [Sheet.eval,cubic,e]

lemma weave_prongs (hp : p.Valid) (hm : Member p i x y) (ho : fitsSheet s)
    (hb : (s.eval x y).Bounded bias) (q : Quad) (A C : ℕ) :
    prongs Raw i (weave p s q A C) (s.eval x y) := by
  obtain ⟨a,b,c,d⟩ := ho
  cases e : s.cubic <;>
    simp only [Sheet.eval,e,Bool.false_eq_true,↓reduceIte,Form.Bounded,prongs,weave] at hb ⊢
  · exact ⟨paint_spec hp hm a hb.1,paint_spec hp hm b hb.2.1,paint_spec hp hm d hb.2.2⟩
  · exact ⟨paint_spec hp hm a hb.1,paint_spec hp hm b hb.2.1,paint_spec hp hm c hb.2.2.1,
      paint_spec hp hm d hb.2.2.2⟩

lemma weave_entry (hp : p.Valid) (hm : Member p i x y) (ho : fitsSheet s) (hq : qok q)
    (ha : A ≤ 2^38) (hc : C ≤ 2^38)
    (h : (s.eval x y).Entry (A*q.eval x y) (C*q.eval x y)) :
    OpenLane s.cubic i (weave p s q A C) := by
  have ht := h.short
  have h1 := h.hu
  have h2 := h.hv
  unfold gate at ht
  exact ⟨_,_,_,eval_degree s x y,h,weights_spec hp hm hq ha h1.le (by unfold span;omega),
    weights_spec hp hm hq hc h2.le (by unfold span;omega),
    weave_prongs hp hm ho h.bounded _ _ _⟩

lemma weave_open (hp : p.Valid) (hm : Member p i x y) (ho : fitsSheet s) (hq : qok q)
    (ha : A ≤ 2^38) (hc : C ≤ 2^38)
    (hg : g.Positive) (hw : Weighted M g A C)
    (hpos : 0 < q.eval x y) (hM : 0 < M) (hj : 0 < j) (hk : 0 < k)
    (hl : (q.eval x y)^2*g.eval j k ≤ M^3)
    (hu : unitValue ((s.eval x y).eval j k)) (hb : (s.eval x y).Boxed bias j k) :
    OpenLane s.cubic i (weave p s q A C) :=
  weave_entry hp hm ho hq ha hc ⟨mul_pos hw.1 hpos,mul_pos hw.2.1 hpos,j,k,hj,hk,
    weighted_short hg hw hpos hM hj hk hl,hu,hb⟩

def axisHits (n : ℕ) (x : Tape) := near n x.a

lemma weave_axis (hp : p.Valid) (hm : Member p i x y) (ho : fitsSheet s)
    (hu : unitValue ((s.eval x y).eval 1 0)) (q : Quad) (A C : ℕ) :
    flag i (axisHits p.count (weave p s q A C)) = true := by
  have h : unitValue (s.a.eval x y) := by
    rw [Form.eval_first] at hu
    cases e : s.cubic <;> simpa [Sheet.eval,e,Form.first] using hu
  have hh : |s.a.eval x y| < bias := by
    rcases h with e|e <;> rw [e] <;> decide
  rw [axisHits,show (weave p s q A C).a=paint p s.a from rfl,near_spec hm.lt (paint_spec hp hm ho.1 hh)]
  unfold unitValue at h
  omega

end BealWork.Packed
end

/- Sweep.lean -/
section
namespace BealWork.Packed
open BealWork.Sieve BealWork.Cone

def nonzeroBits (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, off, t, m => checkBits test off t m
  | h+1, off, t, m =>
    bif Nat.beq m 0 then true else if t ≤ 1024 then checkBits test off t m else
    let u := t/2
    nonzeroBits test h off u (m &&& (2^u-1)) && nonzeroBits test h (off+u) (t-u) (m >>> u)


variable {test : ℕ → Bool} {i t h m off : ℕ}
lemma nonzeroBits_ok (hh : nonzeroBits test h off t m = true) (hi : m.testBit i = true) :
    test (off+i) = true := by
  induction h generalizing i t off m with
  | zero => exact checkBits_ok hh hi
  | succ h ih =>
    rw [nonzeroBits] at hh
    have he : Nat.beq m 0 = false := by
      cases h : Nat.beq m 0
      · rfl
      rw [Nat.beq_eq] at h
      simp [h] at hi
    simp only [he,Bool.cond_false] at hh
    split at hh
    · exact checkBits_ok hh hi
    rw [Bool.and_eq_true] at hh
    by_cases e : i < t / 2
    · apply ih hh.1
      rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi,decide_eq_true e]
      rfl
    rw [show off+i=off+t/2+(i-t/2) by omega]
    apply ih hh.2
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : t/2 ≤ i),hi]


def recheck (test : ℕ → Bool) (n m : ℕ) :=
  nonzeroBits (fun j => test (j/width)) 20 0 (n*width) m

lemma recheck_ok {n : ℕ} (hm : flag i m = true) (hp : recheck test n m = true) :
    test i = true := by
  have he := nonzeroBits_ok hp (show m.testBit (width*i) = true from hm)
  simpa only [Nat.zero_add,Nat.mul_div_cancel_left _ (by decide : 0<width)] using he

def Patch.lookup (p : Patch) (i : ℕ) :=
  (p.hor.atIndex (i % p.hor.count),p.vert.atIndex (i / p.hor.count))

lemma Member.lookup {p : Patch} {x y : ℤ} (h : Member p i x y) :
    ((p.lookup i).1:ℤ) = x ∧ ((p.lookup i).2:ℤ) = y := by
  obtain ⟨j,k,hj,_,rfl,rfl,rfl⟩ := h.cell
  simp only [Patch.lookup,Patch.slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ (show 0<p.hor.count by omega),Nat.div_eq_of_lt hj,Nat.zero_add,
    and_self]

def deg (s : Sheet) : ℕ := if s.cubic then 3 else 2
def scalar (p : Patch) (b : ℕ) (q g : Quad) (s : Sheet) (fuel i : ℕ) :=
  let z := p.lookup i
  let m := (q.eval z.1 z.2).toNat
  ray (fits b (deg s) m) (accept b (deg s) m) fuel g (s.eval z.1 z.2)

theorem scalar_ok {p : Patch} {b fuel : ℕ} {q g : Quad} {s : Sheet} {x y j k : ℤ}
    (h : Member p i x y) (hg : g.Positive)
    (hj : 0<j) (hk : 0≤k) (hc : PrimitiveCoord j k)
    (hfit : fits b (deg s) (q.eval x y).toNat (g.eval j k) = true)
    (hu : unitValue ((s.eval x y).eval j k))
    (ht : scalar p b q g s fuel i = true) :
    accept b (deg s) (q.eval x y).toNat (g.eval j k) = true := by
  simp only [scalar,h.lookup.1,h.lookup.2] at ht
  exact ray_sound (fits_down b _ _) hg ht hj hk hc hfit hu

end BealWork.Packed
end

/- Swift.lean -/
section
namespace BealWork.Cone

def swift (fits accept : ℤ → Bool) : ℕ → Quad → Form → Bool
  | 0,_,_ => false
  | n+1,q,f =>
    if f.skip || !(fits q.mid) then true
    else if f.fence 5 then
      let r := f.leaps 5 5
      swift fits accept n (q.slide r) (f.west r)
    else if f.turn.fence 5 then
      let r := f.turn.leaps 5 5
      swift fits accept n (q.swap.slide r) (f.turn.west r)
    else hit accept f.mid q.mid &&
      (swift fits accept n q.left f.left && swift fits accept n q.right f.right)

theorem swift_sound {fits accept : ℤ → Bool} (hfit : Downward fits) {fuel : ℕ}
    {q : Quad} {f : Form} (hp : q.Positive) (pass : swift fits accept fuel q f = true)
    {j k : ℤ} (hj : 0 < j) (hk : 0 < k) (prim : PrimitiveCoord j k)
    (hs : fits (q.eval j k) = true) (hf : unitValue (f.eval j k)) :
    accept (q.eval j k) = true := by
  induction fuel generalizing q f j k with
  | zero => simp [swift] at pass
  | succ fuel ih =>
    have hmid : fits q.mid = true := by
      apply hfit _ _ _ (Quad.le_eval hp.first.le hp.middle hp.last.le hj hk) hs
      unfold Quad.mid
      have := hp.first
      have := hp.middle
      have := hp.last
      omega
    have hkeep := Form.not_skip hj hk hf
    rw [swift,hkeep,hmid,Bool.not_true,Bool.or_false,ite_eq_right (by decide : ¬false=true)] at pass
    split at pass
    · rename_i h
      have hr := Form.leaps_fence 5 (by decide : (0:ℤ)<5) h
      have he := Form.past_fence hj hk hr.1 hf hr.2
      have hl := ih (hp.slide hr.1) pass (sub_pos.mpr he) hk (prim.slide _)
        (by rwa [Quad.slide_eval]) (by rwa [Form.west_eval])
      rwa [Quad.slide_eval] at hl
    split at pass
    · rename_i h
      have hr := Form.leaps_fence 5 (by decide : (0:ℤ)<5) h
      have hu : unitValue (f.turn.eval k j) := by
        rw [Form.eval_turn]
        unfold unitValue at *
        omega
      have he := Form.past_fence hk hj hr.1 hu hr.2
      have hl := ih (hp.swap.slide hr.1) pass (sub_pos.mpr he) hj (prim.swap.slide _)
        (by rwa [Quad.slide_eval,Quad.swap_eval]) (by rwa [Form.west_eval])
      rwa [Quad.slide_eval,Quad.swap_eval] at hl
    simp only [Bool.and_eq_true] at pass
    rcases lt_trichotomy k j with h|h|h
    · have h2 := ih hp.left pass.2.1 (sub_pos.mpr h) hk prim.left
        (by rwa [Quad.eval_left]) (by rwa [Form.eval_left])
      rwa [Quad.eval_left] at h2
    · subst k
      have he := prim.diag hj
      subst j
      rw [Form.eval_mid] at hf
      rw [Quad.eval_mid]
      exact (ite_eq_left hf : hit accept f.mid q.mid = accept q.mid).symm.trans pass.1
    have h2 := ih hp.right pass.2.2 hj (sub_pos.mpr h) prim.right
      (by rwa [Quad.eval_right]) (by rwa [Form.eval_right])
    rwa [Quad.eval_right] at h2

def sprint (fits accept : ℤ → Bool) (fuel : ℕ) (q : Quad) (f : Form) : Bool :=
  if fits q.a then hit accept f.first q.a && swift fits accept fuel q f else true

theorem sprint_sound {fits accept : ℤ → Bool} (hfit : Downward fits) {fuel : ℕ}
    {q : Quad} {f : Form} (hp : q.Positive) (pass : sprint fits accept fuel q f = true)
    {j k : ℤ} (hj : 0 < j) (hk : 0 ≤ k) (prim : PrimitiveCoord j k)
    (hs : fits (q.eval j k) = true) (hf : unitValue (f.eval j k)) :
    accept (q.eval j k) = true := by
  have hmin : q.a ≤ q.eval j k := by
    have ht : 1 ≤ j^2 := by nlinarith
    exact le_trans (le_mul_of_one_le_right hp.first.le ht) (Quad.le_first hp hj hk)
  have he := hfit _ _ hp.first hmin hs
  simp only [sprint,he,ite_true,Bool.and_eq_true] at pass
  rcases eq_or_lt_of_le hk with h|h
  · subst k
    have := prim.axis hj
    subst j
    rw [Form.eval_first] at hf
    simpa [hit,hf,Quad.eval] using pass.1
  exact swift_sound hfit hp pass.2 hj h prim hs hf

end BealWork.Cone

namespace BealWork.Packed
open BealWork.Cone

def extra (p : Patch) (b : ℕ) (q g : Quad) (s : Sheet) (fuel i : ℕ) :=
  let z := p.lookup i
  if Nat.gcd z.1 z.2 = 1 then
    let m := (q.eval z.1 z.2).toNat
    sprint (fits b (deg s) m) (accept b (deg s) m) fuel g (s.eval z.1 z.2)
  else true

theorem extra_ok {p : Patch} {b fuel i : ℕ} {q g : Quad} {s : Sheet} {x y j k : ℤ}
    (h : Member p i x y) (hc' : PrimitiveCoord x y) (hg : g.Positive)
    (hj : 0<j) (hk : 0≤k) (hc : PrimitiveCoord j k)
    (hfit : fits b (deg s) (q.eval x y).toNat (g.eval j k) = true)
    (hu : unitValue ((s.eval x y).eval j k))
    (ht : extra p b q g s fuel i = true) :
    accept b (deg s) (q.eval x y).toNat (g.eval j k) = true := by
  have h1 := hc'.gcd
  rw [← h.lookup.1,← h.lookup.2] at h1
  have hh : Nat.gcd (p.lookup i).1 (p.lookup i).2 = 1 := by simpa [Int.gcd] using h1
  simp only [extra,hh,↓reduceIte,h.lookup.1,h.lookup.2] at ht
  exact sprint_sound (fits_down b _ _) hg ht hj hk hc hfit hu

end BealWork.Packed
end

/- NormMask.lean -/
section
namespace BealWork.Packed

variable {n i x m a c p r h : ℕ}

def atMost (n x a : ℕ) := invMask n (lane n 42 (x + fill width n (2^42-1-a)))

lemma atMost_ok (hi : i<n) (hx : Wire i x (2^40) m)
    (ha : a ≤ 2^40) (hm : m ≤ a) : flag i (atMost n x a) = true := by
  have ht : 2^42-1-a < 2^width := by unfold width; omega
  have hh := hx.add (Wire.fixed hi ht) (by unfold width;omega)
  have hv : (m:ℤ)+((2^42-1-a:ℕ):ℤ) < 2^(42+1) := by omega
  rw [atMost,flag_inv hi,Bool.not_eq_true',← Bool.not_eq_true,flag_lane hi (by decide) hh hv]
  omega

def wrap30 (n x : ℕ) := x &&& fill width n (2^30-1)

lemma wrap_ok (hi : i<n) (hx : Wire i x h m) :
    Wire i (wrap30 n x) (2^40) (m % 2^30 : ℕ) := by
  have hh := small_fill (by decide : 0<width) (by decide : 2^30-1 < 2^width) n
  refine ⟨fun j => (small_mask hh x j).trans (by decide),?_⟩
  have he : digit width x i = m := by exact_mod_cast hx.exact'
  rw [wrap30,digit_and,filled (by decide) (by decide : 2^30-1 < 2^width) hi,
    Nat.and_two_pow_sub_one_eq_mod,he]

def modMask (n x p r : ℕ) :=
  let c := 2^30/p+1
  let z := x*c + fill width n (2^30-c*r)
  atMost n (wrap30 n z) (2^22-1)

lemma modRaw (hi : i<n) (hx : Wire i x (2^40) m) (hm : m < 2^22)
    (hc : c ≤ 2^30) (hp : 2^30 ≤ p*c) (hl : p*c ≤ 2^30+p)
    (ht : c*r ≤ 2^30) (he : m % p=r) :
    flag i (atMost n (wrap30 n (x*c + fill width n (2^30-c*r))) (2^22-1)) = true := by
  let j := m/p
  have h1 : m=p*j+r := by rw [← he,Nat.add_comm,Nat.mod_add_div]
  have h2 : p*j ≤ m := by omega
  have h3 : j*(p*c-2^30) ≤ m :=
    (Nat.mul_le_mul_left j (by omega : p*c-2^30 ≤ p)).trans (by rw [mul_comm];exact h2)
  have h4 : m*c+(2^30-c*r) = j*(p*c-2^30)+2^30*(j+1) := by
    rw [h1,add_mul,Nat.mul_sub,mul_comm c r,mul_add,mul_one,mul_comm (2^30) j,
      mul_assoc p j c,mul_left_comm p j c]
    have h5 := Nat.mul_le_mul_left j hp
    rw [mul_comm c r] at ht
    omega
  have h5 : (m*c+(2^30-c*r)) % 2^30 = j*(p*c-2^30) := by
    rw [h4,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : j*(p*c-2^30)<2^30)]
  have h6 := hx.scale c ((Nat.mul_le_mul_left _ hc).trans_lt (by decide))
  have h7 := h6.add (Wire.fixed hi (by unfold width;omega : 2^30-c*r < 2^width))
    (by have := Nat.mul_le_mul_left (2^40) hc; unfold width;omega)
  have h8 := wrap_ok hi (h7.value (show (m:ℤ)*c+((2^30-c*r:ℕ):ℤ)=
      ((m*c+(2^30-c*r):ℕ):ℤ) by simp only [Nat.cast_add,Nat.cast_mul]))
  exact atMost_ok hi h8 (by decide) (by omega)

lemma matches3 (hi : i<n) (hx : Wire i x (2^40) m) (hm : m < 2^22)
    (he : m % 3=r) : flag i (modMask n x 3 r) = true :=
  modRaw hi hx hm (by decide : 2^30/3+1 ≤ 2^30) (by decide : 2^30 ≤ 3*(2^30/3+1))
    (by decide) (by omega) he

lemma matches9 (hi : i<n) (hx : Wire i x (2^40) m) (hm : m < 2^22)
    (he : m % 9=r) : flag i (modMask n x 9 r) = true :=
  modRaw hi hx hm (by decide : 2^30/9+1 ≤ 2^30) (by decide : 2^30 ≤ 9*(2^30/9+1))
    (by decide) (by omega) he

end BealWork.Packed
end

/- Touch.lean -/
section
namespace BealWork.Packed

structure Bounds where
  b : ℕ
  m : ℕ
  small : ℕ
  tiny : ℕ

def Bounds.Good (B : Bounds) : Prop :=
  0 < B.m ∧ B.m < 2^22 ∧ B.small ≤ 2^40 ∧ B.tiny ≤ 2^40
instance decidableBoundsGood (B : Bounds) : Decidable B.Good := by unfold Bounds.Good; infer_instance

def Parity (d : Bool) (b m : ℕ) : Prop :=
  if d then m % 2=1 else m % 4=1 ∧ (b % 2=0 → m % 8=1)
def OneCase (d : Bool) (m : ℕ) : Prop :=
  if d then m % 9=1 ∨ m % 9=8 else m % 3=1
def TwoCase (d : Bool) (m : ℕ) : Prop :=
  if d then m % 9=4 ∨ m % 9=5 else m % 3=2
def ZeroCase (d : Bool) (m : ℕ) : Prop :=
  if d then m % 3=0 else m % 3≠0

structure Short (d : Bool) (B : Bounds) (m : ℕ) : Prop where
  pos : 0 < m
  top : m ≤ B.m
  two : Parity d B.b m
  three : (OneCase d m ∧ m ≤ B.small) ∨ (B.b % 3=1 ∧ TwoCase d m) ∨
    (B.b % 3=2 ∧ (ZeroCase d m ∨ m ≤ B.tiny))

def parityMask (d : Bool) (n b x : ℕ) :=
  let odd := lane n 0 x
  if d then odd else
    let one := odd &&& invMask n (lane n 1 x)
    if b % 2 = 0 then one &&& invMask n (lane n 2 x) else one

def oneMask (d : Bool) (n x : ℕ) :=
  if d then modMask n x 9 1 ||| modMask n x 9 8 else modMask n x 3 1

def twoMask (d : Bool) (n x : ℕ) :=
  if d then modMask n x 9 4 ||| modMask n x 9 5 else modMask n x 3 2

def zeroMask (d : Bool) (n x : ℕ) :=
  if d then modMask n x 3 0 else modMask n x 3 1 ||| modMask n x 3 2

def shortMask (d : Bool) (n : ℕ) (B : Bounds) (x : ℕ) :=
  let central := oneMask d n x &&& atMost n x B.small
  let side :=
    if B.b % 3 = 1 then twoMask d n x
    else if B.b % 3 = 2 then zeroMask d n x ||| atMost n x B.tiny else 0
  (parityMask d n B.b x &&& atMost n x B.m) &&& (central ||| side)

variable {d : Bool} {B : Bounds} {i n x m b : ℕ}

lemma parity_ok (hi : i<n) (hx : Wire i x (2^40) m) (he : Parity d b m) :
    flag i (parityMask d n b x) = true := by
  have hd : digit width x i = m := by exact_mod_cast hx.exact'
  have bit (k : ℕ) (hk : k<width) : flag i (lane n k x) = true ↔ m / 2^k % 2 = 1 := by
    rw [(lane_switch _ _ _).flag_iff,lane_eq hi hk,hd]
  cases d
  · simp only [Parity,parityMask,Bool.false_eq_true,↓reduceIte] at he ⊢
    split <;> simp only [flag_and,Bool.and_eq_true,flag_inv hi,Bool.not_eq_true',← Bool.not_eq_true,
      bit 0 (by decide),bit 1 (by decide),bit 2 (by decide)] <;> omega
  · simp only [Parity,parityMask,↓reduceIte,bit 0 (by decide),pow_zero,Nat.div_one] at he ⊢
    exact he

lemma one_ok (hi : i<n) (hx : Wire i x (2^40) m) (hm : m < 2^22)
    (he : OneCase d m) : flag i (oneMask d n x) = true := by
  cases d
  · exact matches3 hi hx hm he
  · rw [oneMask,ite_eq_left rfl,flag_or,Bool.or_eq_true]
    exact Or.imp (matches9 hi hx hm) (matches9 hi hx hm) he

lemma two_ok (hi : i<n) (hx : Wire i x (2^40) m) (hm : m < 2^22)
    (he : TwoCase d m) : flag i (twoMask d n x) = true := by
  cases d
  · exact matches3 hi hx hm he
  · rw [twoMask,ite_eq_left rfl,flag_or,Bool.or_eq_true]
    exact Or.imp (matches9 hi hx hm) (matches9 hi hx hm) he

lemma zero_ok (hi : i<n) (hx : Wire i x (2^40) m) (hm : m < 2^22)
    (he : ZeroCase d m) : flag i (zeroMask d n x) = true := by
  cases d
  · rw [zeroMask,ite_eq_right (by decide : ¬false=true),flag_or,Bool.or_eq_true]
    change m % 3≠0 at he
    exact Or.imp (matches3 hi hx hm) (matches3 hi hx hm) (by omega)
  · exact matches3 hi hx hm he

theorem short_ok (hi : i<n) (hx : Wire i x (2^40) m) (hb : B.Good)
    (hs : Short d B m) : flag i (shortMask d n B x) = true := by
  obtain ⟨_,hu,h1,h0⟩ := hb
  have hm := hs.top.trans_lt hu
  simp only [shortMask,flag_and,flag_or,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨parity_ok hi hx hs.two,atMost_ok hi hx (by omega) hs.top⟩,?_⟩
  rcases hs.three with ⟨h,l⟩|⟨h,e⟩|⟨h,e⟩
  · exact .inl ⟨one_ok hi hx hm h,atMost_ok hi hx h1 l⟩
  · right; rw [ite_eq_left h]; exact two_ok hi hx hm e
  · right; rw [ite_eq_right (by omega : B.b % 3≠1),ite_eq_left h,flag_or,Bool.or_eq_true]
    exact Or.imp (zero_ok hi hx hm) (atMost_ok hi hx h0) e

end BealWork.Packed
end

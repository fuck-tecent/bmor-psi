import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Rays
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.Progression

/-!
For two consecutive ratios u and v, evaluate a real linear
combination of three neighboring Laurent polynomials. Combine terms
with the same unknown coefficient before estimating its contribution.
Integer arithmetic bounds the first-order expansion in u and v
throughout each four-dimensional box.
-/

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

/-- An integer upper bound for the hypotenuse. Four Newton steps supply
a tight candidate. Only the final square comparison is needed for soundness. -/
def hyp (x y : ℕ) : ℕ :=
  let s := x*x + y*y
  let up := fun k : ℕ => (s+k*k+2*k-1)/(2*k)
  let z := up (up (up (up (x+y))))
  if s ≤ z*z then z else x+y

theorem hyp_sq (x y : ℕ) : x*x+y*y ≤ hyp x y * hyp x y := by
  unfold hyp
  dsimp only
  split
  · assumption
  nlinarith

theorem hyp_bd {z : ℂ} {x y : ℕ} (hx : |z.re| ≤ x) (hy : |z.im| ≤ y) :
    ‖z‖ ≤ hyp x y := by
  apply norm_from_coord z (by positivity)
  have hn : (x:ℝ)*x + y*y ≤ (hyp x y:ℝ)*hyp x y := by exact_mod_cast hyp_sq x y
  refine le_trans (add_le_add ?_ ?_) hn
  · simpa [abs_mul_self] using mul_self_le_mul_self (abs_nonneg _) hx
  · simpa [abs_mul_self] using mul_self_le_mul_self (abs_nonneg _) hy

structure GI where
  re : ℤ
  im : ℤ

namespace GI
variable (p q : GI)

def val : ℂ := liftC p.re p.im
def zero : GI := ⟨0,0⟩
def one : GI := ⟨1,0⟩
def add : GI := ⟨p.re + q.re, p.im + q.im⟩
def mul : GI := ⟨p.re*q.re-p.im*q.im,p.re*q.im+p.im*q.re⟩
def scale (k : ℕ) : GI := ⟨k*p.re,k*p.im⟩
def power : ℕ → GI
  | 0 => one
  | n+1 => (power n).mul p
def len := hyp p.re.natAbs p.im.natAbs

theorem len_bd : ‖p.val‖ ≤ (p.len:ℝ) :=
  hyp_bd (by simp [val,liftC]) (by simp [val,liftC])

theorem zero_val : zero.val = 0 := by apply Complex.ext <;> simp [zero,val,liftC]
theorem one_val : one.val = 1 := by apply Complex.ext <;> simp [one,val,liftC]
theorem add_val : (p.add q).val = p.val + q.val := by
  apply Complex.ext <;> simp [val,add,liftC]
theorem mul_val : (p.mul q).val = p.val * q.val := by
  apply Complex.ext <;> simp [val,mul,liftC]
theorem scale_val (k : ℕ) : (p.scale k).val = (k:ℂ) * p.val := by
  apply Complex.ext <;> simp [val,scale,liftC]
theorem power_val (n : ℕ) : (p.power n).val = p.val ^ n := by
  induction n with
  | zero => rw [power,one_val,pow_zero]
  | succ n ih => rw [power,mul_val,ih,pow_succ]

end GI
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

structure Weight where
  l : ℕ
  z : GI

def expense : List Weight → ℕ
  | [] => 0
  | w::t => w.z.len + expense t

def dotRay (w : Weight) (i : ℤ) : GI :=
  let j := remN 512 ((w.l:ℤ)*i)
  w.z.mul ⟨ring512.re j,ring512.im j⟩

def moment : List Weight → ℤ → GI
  | [], _ => GI.zero
  | w::t, i => (dotRay w i).add (moment t i)

def values (W : List Weight) (i : ℤ) := (moment W i).val

theorem values_nil : values [] = fun _ => 0 := by
  funext i
  simp only [values,moment,GI.zero_val]

theorem values_cons (w : Weight) (t : List Weight) :
    values (w::t) = fun i => w.z.val * ray w.l i + values t i := by
  funext i
  simp only [values,moment,GI.add_val,dotRay,GI.mul_val]
  rfl

def IsRow (F : (ℤ → ℂ) → ℂ) : Prop :=
  F (fun _ => 0) = 0 ∧ ∀ (x : ℂ) (g f : ℤ → ℂ),
    F (fun i => x*g i + f i) = x*F g + F f

namespace Scene
variable (S : Scene)

theorem core_row (N : ℕ) : IsRow (S.core N) := by
  constructor
  · simp [core]
  intro x g f
  simp only [core,add_mul,mul_add,mul_sum,sum_add_distrib,mul_assoc]
  abel

theorem west_row (N : ℕ) : IsRow (S.west N) := by
  constructor
  · simp [west]
  intro x g f
  simp only [west,add_mul,mul_add,mul_sum,sum_add_distrib,mul_assoc]
  abel

theorem row_norm {F : (ℤ → ℂ) → ℂ} (hr : IsRow F) {b : Bool}
    (h : ∀ g, Wave g → ‖F g‖ ≤ rowsCap b) (W : List Weight) :
    ‖F (values W)‖ ≤ expense W * rowsCap b := by
  induction W with
  | nil => simp [values_nil,hr.1,expense]
  | cons w t ih =>
    have h1 := h _ (ray_wave w.l)
    rw [values_cons,hr.2,expense,Nat.cast_add,add_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul w.z.len_bd h1 (norm_nonneg _) (by positivity)) ih

def wing (N : ℕ) (H L R : ℤ → ℂ) :=
  ∑ n ∈ range (N+1), S.A n * (L (rightIdx n) +
    S.u^(n+1) * (H (leftIdx (n+1)) + S.v^(n+2) * R (leftIdx (n+2))))

def score (N : ℕ) (H L R : ℤ → ℂ) :=
  H 0 + H 1 + (L 0 + L (-1)*S.u) + (R 0 + R (-1)*S.v) +
    S.wing N H L R + S.swap.wing N (reflect H) R L

theorem score_eq (N : ℕ) (H L R : ℤ → ℂ) :
    S.score N H L R = S.core N H + S.west N L + S.swap.west N R := by
  have hf (i : ℕ) : reflect H (leftIdx i) = H (rightIdx i) := by
    unfold reflect leftIdx rightIdx
    congr 1
    ring
  simp only [score,wing,hf,core,west,swap,mul_add,sum_add_distrib]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  abel

theorem score_bound {b : Bool} (h : S.Tested b) (H L R : List Weight) :
    (S.score (Bilateral.kept b) (values H) (values L) (values R)).re ≤
    ((expense H+expense L+expense R:ℕ):ℝ) * rowsCap b := by
  rw [score_eq,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans (add_le_add
    (row_norm (S.core_row _) h.core _) (row_norm (S.west_row _) h.west _)))
    (row_norm (S.swap.west_row _) h.east _)

end Scene
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

/-- Coordinates and widths of the bisection boxes have this common denominator. -/
def denom : ℕ := 1000000 * 2^32
theorem denom_pos : 0 < (denom:ℝ) := by norm_num [denom]

structure Rect where
  c : GI
  x : ℕ
  y : ℕ

structure Brick where
  a : Rect
  b : Rect

namespace Rect
variable (t : Rect)

def err (u : ℂ) := (denom:ℂ)*u - t.c.val
def has (u : ℂ) : Prop := |(t.err u).re| ≤ t.x ∧ |(t.err u).im| ≤ t.y
def rad := hyp t.x t.y
theorem err_bound {u : ℂ} (h : t.has u) : ‖t.err u‖ ≤ t.rad := hyp_bd h.1 h.2

def weight (w : GI) := w.re.natAbs*t.x + w.im.natAbs*t.y

theorem cost_bound {u : ℂ} (h : t.has u) (w : GI) :
    -((t.weight w):ℝ) ≤ (w.val*t.err u).re := by
  have hr := mul_le_mul_of_nonneg_left h.1 (abs_nonneg w.val.re)
  have hi := mul_le_mul_of_nonneg_left h.2 (abs_nonneg w.val.im)
  rw [← abs_mul] at hr hi
  rw [Complex.mul_re]
  have e : (t.weight w:ℝ) = |w.val.re| * t.x+|w.val.im| * t.y := by
    simp [weight,GI.val,liftC]
  rw [e]
  linarith only [(abs_le.mp hr).1,(abs_le.mp hi).2]

end Rect

def Brick.has (D : Brick) (u v : ℂ) := D.a.has u ∧ D.b.has v
def Brick.inside (D : Brick) (S : Scene) := D.has S.u S.v

/-- First-order complex expansion about the box center, with a uniform
remainder bound. All four quantities are scaled by denom to power d. -/
structure Jet where
  c : GI
  a : GI
  b : GI
  e : ℕ
  d : ℕ

namespace Jet
variable (p q : Jet)

def lin (s t : ℂ) := p.c.val + p.a.val*s + p.b.val*t
def Rep (s t : ℂ) (x : ℂ) : Prop :=
  ‖(denom:ℂ)^p.d*x - p.lin s t‖ ≤ p.e

def const (g : GI) : Jet := ⟨g,GI.zero,GI.zero,0,0⟩
def first (D : Brick) : Jet := ⟨D.a.c,GI.one,GI.zero,0,1⟩
def second (D : Brick) : Jet := ⟨D.b.c,GI.zero,GI.one,0,1⟩
def disk (g : GI) (e d : ℕ) : Jet := ⟨g,GI.zero,GI.zero,e,d⟩

theorem const_ok (g : GI) (s t : ℂ) : (const g).Rep s t g.val := by
  simp [Rep,lin,const,GI.zero_val]
theorem first_ok (D : Brick) (u v : ℂ) : (first D).Rep (D.a.err u) (D.b.err v) u := by
  simp [Rep,lin,first,GI.zero_val,GI.one_val,Rect.err]
theorem second_ok (D : Brick) (u v : ℂ) : (second D).Rep (D.a.err u) (D.b.err v) v := by
  simp [Rep,lin,second,GI.zero_val,GI.one_val,Rect.err]
theorem disk_ok {s t x : ℂ} {g : GI} {e d : ℕ} (h : ‖(denom:ℂ)^d*x-g.val‖ ≤ e) :
    (disk g e d).Rep s t x := by
  simpa [Rep,lin,disk,GI.zero_val] using h

def align (d : ℕ) : Jet :=
  let f := denom ^ (d-p.d)
  ⟨p.c.scale f,p.a.scale f,p.b.scale f,f*p.e,d⟩

def plus (p q : Jet) : Jet :=
  ⟨p.c.add q.c,p.a.add q.a,p.b.add q.b,p.e+q.e,p.d⟩

def add : Jet :=
  let d := max p.d q.d
  (p.align d).plus (q.align d)

variable {p q : Jet} {s t x y : ℂ}

theorem Rep.align (h : p.Rep s t x) {d : ℕ} (hd : p.d ≤ d) :
    (p.align d).Rep s t x := by
  have he : (denom:ℂ)^d * x - (p.align d).lin s t =
      (denom:ℂ)^(d-p.d) * ((denom:ℂ)^p.d*x - p.lin s t) := by
    simp only [Jet.align,lin,GI.scale_val,Nat.cast_pow]
    rw [mul_sub,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]
    ring
  rw [Rep,show (p.align d).d = d from rfl,he,norm_mul,norm_pow,Complex.norm_natCast]
  simp only [Jet.align,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem Rep.plus (h : p.Rep s t x) (k : q.Rep s t y) (hd : p.d = q.d) :
    (p.plus q).Rep s t (x+y) := by
  have he : (denom:ℂ)^p.d * (x+y) - (p.plus q).lin s t =
      ((denom:ℂ)^p.d*x - p.lin s t) + ((denom:ℂ)^q.d*y - q.lin s t) := by
    simp only [Jet.plus,lin,GI.add_val,hd]
    ring
  rw [Rep,show (p.plus q).d = p.d from rfl,he]
  simp only [Jet.plus,Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add h k)

theorem Rep.add (h : p.Rep s t x) (k : q.Rep s t y) : (p.add q).Rep s t (x+y) :=
  (h.align (le_max_left p.d q.d)).plus (k.align (le_max_right p.d q.d)) rfl

end Jet
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

namespace Jet
variable (p q : Jet) (D : Brick)

def reach := p.a.len*D.a.rad + p.b.len*D.b.rad + p.e

def times : Jet :=
  ⟨p.c.mul q.c,(p.c.mul q.a).add (p.a.mul q.c),(p.c.mul q.b).add (p.b.mul q.c),
    p.c.len*q.e + q.c.len*p.e + p.reach D*q.reach D, p.d+q.d⟩

def pow : ℕ → Jet
  | 0 => const GI.one
  | n+1 => (pow n).times p D

def lower : ℤ := p.c.re - D.a.weight p.a - D.b.weight p.b - p.e

variable {p q : Jet} {D : Brick} {u v x y : ℂ}

theorem Rep.away (h : p.Rep (D.a.err u) (D.b.err v) x) (hd : D.has u v) :
    ‖(denom:ℂ)^p.d*x-p.c.val‖ ≤ p.reach D := by
  have he : (denom:ℂ)^p.d*x-p.c.val =
      p.a.val * D.a.err u + p.b.val * D.b.err v +
        ((denom:ℂ)^p.d*x - p.lin (D.a.err u) (D.b.err v)) := by unfold lin; ring
  rw [he,reach,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) h
  rw [norm_mul,norm_mul]
  exact add_le_add
    (mul_le_mul p.a.len_bd (D.a.err_bound hd.1) (norm_nonneg _) (by positivity))
    (mul_le_mul p.b.len_bd (D.b.err_bound hd.2) (norm_nonneg _) (by positivity))

theorem Rep.times (h : p.Rep (D.a.err u) (D.b.err v) x)
    (k : q.Rep (D.a.err u) (D.b.err v) y) (hd : D.has u v) :
    (p.times q D).Rep (D.a.err u) (D.b.err v) (x*y) := by
  let s := D.a.err u
  let t := D.b.err v
  have he : (denom:ℂ)^(p.times q D).d*(x*y) - (p.times q D).lin s t =
      p.c.val * ((denom:ℂ)^q.d*y-q.lin s t) +
      q.c.val * ((denom:ℂ)^p.d*x-p.lin s t) +
      ((denom:ℂ)^p.d*x-p.c.val)*((denom:ℂ)^q.d*y-q.c.val) := by
    simp only [Jet.times,lin,GI.add_val,GI.mul_val,pow_add]
    ring
  rw [Rep,he]
  simp only [Jet.times,Nat.cast_add,Nat.cast_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul p.c.len_bd k (norm_nonneg _) (by positivity))
      (mul_le_mul q.c.len_bd h (norm_nonneg _) (by positivity))
  rw [norm_mul]
  exact mul_le_mul (h.away hd) (k.away hd) (norm_nonneg _) (by positivity)

theorem Rep.pow (h : p.Rep (D.a.err u) (D.b.err v) x) (hd : D.has u v) (n : ℕ) :
    (p.pow D n).Rep (D.a.err u) (D.b.err v) (x^n) := by
  induction n with
  | zero =>
    rw [Jet.pow,pow_zero,← GI.one_val]
    exact const_ok _ _ _
  | succ n ih =>
    rw [Jet.pow,pow_succ]
    exact ih.times h hd

theorem Rep.lower (h : p.Rep (D.a.err u) (D.b.err v) x) (hd : D.has u v) :
    (p.lower D:ℝ) ≤ (denom:ℝ)^p.d * x.re := by
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  have hn : ((denom:ℂ)^p.d*x).re = (denom:ℝ)^p.d * x.re := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw [Complex.sub_re,hn,lin,Complex.add_re,Complex.add_re] at he
  simp only [Jet.lower,Int.cast_sub,Int.cast_natCast]
  have hh : p.c.val.re = (p.c.re:ℝ) := rfl
  linarith only [he,hh,D.a.cost_bound hd.1 p.a,D.b.cost_bound hd.2 p.b]

end Jet
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

def lattice (m : ℕ) := m * 2^32
def focus : GI := ⟨-191206 * 2^32,204897 * 2^32⟩
def displacement (c : GI) (u : ℂ) := ‖(denom:ℂ)*u-c.val‖

/-- The initial step uses adjacent pairs, the next one takes the upper
half-plane, and the remaining steps shrink a disk about focus. -/
structure Stage where
  small : Bool
  narrow : Bool
  initial : ℕ
  goal : ℕ

def coarse : Stage := ⟨false,false,denom,lattice 420000⟩
def orient : Stage := ⟨true,false,lattice 420000,lattice 67000⟩
def shrink (a b : ℕ) : Stage := ⟨true,true,lattice a,lattice b⟩

theorem inc_power {x y r : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hr : 0 ≤ r) (n : ℕ) :
    (x+r)^n-x^n ≤ (y+r)^n-y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul (add_le_add_left h r) ih
      (sub_nonneg.mpr (pow_le_pow_left₀ hx (le_add_of_nonneg_right hr) n))
      (add_nonneg (hx.trans h) hr)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h n) hr
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    linarith only [h1,h2]

namespace Stage
variable (T : Stage)

def origin := if T.narrow then focus else GI.zero
def dest := if T.small then focus else GI.zero
def directed : Bool := T.small && !T.narrow
def window := Bilateral.kept T.small

def close (u : ℂ) : Prop := displacement T.origin u ≤ T.initial

def disk (n : ℕ) : Jet :=
  if n = 0 then Jet.const GI.one
  else if T.small then
    let k := triN n
    let a := T.origin.len
    Jet.disk (T.origin.power k) ((a+T.initial)^k - a^k) k
  else
    Jet.disk GI.zero ((lattice 461000)^pairsN n) (pairsN n)

def Confined (A : ℕ → ℂ) : Prop := ∀ (n : ℕ) (s t : ℂ), (T.disk n).Rep s t (A n)

theorem contain {v : ℤ → ℕ → ℂ} {w : ℤ → ℂ} {s : ℤ → ℤ}
    (h : Arm v w s) (hw : T.small = true → ∀ j, T.close (w j)) (j : ℤ) :
    T.Confined (v j) := by
  intro n x y
  unfold disk
  split
  · subst n
    rw [h.start,← GI.one_val]
    exact Jet.const_ok _ _ _
  split
  next ht =>
    apply Jet.disk_ok
    rw [GI.power_val]
    have he := h.centered (d := (denom:ℂ)) (c := T.origin.val)
      (Nat.cast_nonneg (α := ℝ) T.initial) (hw ht) j n
    rw [norm_pow] at he
    refine he.trans ((inc_power (norm_nonneg _) T.origin.len_bd (by positivity) _).trans ?_)
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right _ _) _),
      Nat.cast_pow,Nat.cast_add,Nat.cast_pow]
  apply Jet.disk_ok
  rw [GI.zero_val,sub_zero,norm_mul,norm_pow,Complex.norm_natCast,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left (h.paired j n) (by positivity)).trans ?_
  rw [← mul_pow]
  exact le_of_eq (by norm_num [denom,lattice])

end Stage
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

structure Loads where
  H : List Weight
  L : List Weight
  R : List Weight

namespace Stage
variable (T : Stage) (D : Brick)

def strand (p q : Jet) (H L R : ℤ → GI) (n : ℕ) : Jet :=
  let a := Jet.const (L (rightIdx n))
  let b := Jet.const (H (leftIdx (n+1)))
  let c := Jet.const (R (leftIdx (n+2)))
  (T.disk n).times (a.add ((p.pow D (n+1)).times
    (b.add ((q.pow D (n+2)).times c D)) D)) D

def strandSum (p q : Jet) (H L R : ℤ → GI) : ℕ → Jet
  | 0 => Jet.const GI.zero
  | n+1 => (strandSum p q H L R n).add (T.strand D p q H L R n)

def panel (W : Loads) : Jet :=
  let p := Jet.first D
  let q := Jet.second D
  let H := moment W.H
  let L := moment W.L
  let R := moment W.R
  let x := (Jet.const (H 0)).add (Jet.const (H 1))
  let y := (Jet.const (L 0)).add ((Jet.const (L (-1))).times p D)
  let z := (Jet.const (R 0)).add ((Jet.const (R (-1))).times q D)
  let f := T.strandSum D p q H L R (T.window+1)
  let g := T.strandSum D q p (fun i => H (1-i)) R L (T.window+1)
  ((((x.add y).add z).add f).add g)

def toll (W : Loads) := expense W.H+expense W.L+expense W.R

def reject (W : Loads) : Bool :=
  let p := T.panel D W
  decide ((denom^p.d * toll W * accuracy * rowsCost T.small:ℕ) < p.lower D * 1000000)

variable {T : Stage} {D : Brick}

theorem sum_ok {u v a b : ℂ} {p q : Jet} {A : ℕ → ℂ} (hd : D.has u v)
    (hp : p.Rep (D.a.err u) (D.b.err v) a)
    (hq : q.Rep (D.a.err u) (D.b.err v) b) (h : T.Confined A)
    (H L R : ℤ → GI) (m : ℕ) :
    (T.strandSum D p q H L R m).Rep (D.a.err u) (D.b.err v)
      (∑ n ∈ range m, A n * ((L (rightIdx n)).val + a^(n+1) *
        ((H (leftIdx (n+1))).val + b^(n+2) * (R (leftIdx (n+2))).val))) := by
  induction m with
  | zero =>
    rw [strandSum,range_zero,sum_empty,← GI.zero_val]
    exact Jet.const_ok _ _ _
  | succ m ih =>
    rw [strandSum,sum_range_succ]
    exact ih.add ((h m _ _).times ((Jet.const_ok _ _ _).add ((hp.pow hd _).times
      ((Jet.const_ok _ _ _).add ((hq.pow hd _).times (Jet.const_ok _ _ _) hd)) hd)) hd)

theorem panel_ok {S : Scene} (hd : D.inside S) (ha : T.Confined S.A) (hb : T.Confined S.B)
    (W : Loads) :
    (T.panel D W).Rep (D.a.err S.u) (D.b.err S.v)
      (S.score T.window (values W.H) (values W.L) (values W.R)) := by
  have hp := Jet.first_ok D S.u S.v
  have hq := Jet.second_ok D S.u S.v
  have hf := sum_ok hd hp hq ha (moment W.H) (moment W.L) (moment W.R) (T.window+1)
  have hg := sum_ok hd hq hp hb (fun i => moment W.H (1-i)) (moment W.R) (moment W.L)
    (T.window+1)
  have hc (w : List Weight) (i : ℤ) :
      (Jet.const (moment w i)).Rep (D.a.err S.u) (D.b.err S.v) (values w i) :=
    Jet.const_ok _ _ _
  exact (((((hc W.H 0).add (hc W.H 1)).add
    ((hc W.L 0).add ((hc W.L (-1)).times hp hd))).add
    ((hc W.R 0).add ((hc W.R (-1)).times hq hd))).add hf).add hg

theorem impossible {S : Scene} (hd : D.inside S) (ha : T.Confined S.A) (hb : T.Confined S.B)
    (ht : S.Tested T.small) {W : Loads} (hx : T.reject D W = true) : False := by
  have he := (panel_ok hd ha hb W).lower hd
  have hu := S.score_bound ht W.H W.L W.R
  have hn := he.trans (mul_le_mul_of_nonneg_left hu (pow_nonneg denom_pos.le _))
  rw [rowsCap,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 1000000)] at hn
  simp only [reject,decide_eq_true_eq] at hx
  have hv : ((denom^((T.panel D W).d)*toll W*accuracy*rowsCost T.small:ℕ):ℝ) <
      ((T.panel D W).lower D:ℝ) * 1000000 := by exact_mod_cast hx
  apply (not_lt_of_ge hn)
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_assoc,toll] using hv

end Stage
end MaxTerm513
end

noncomputable section
namespace MaxTerm513
open Filter Finset
open scoped Topology

/-- Each block of 77 bits stores an angle index and two signed coordinates.
The word order begins at the least significant end. -/
def unpackWeights : ℕ → ℕ → List Weight
  | _, 0 => []
  | x, n+1 =>
    let a := x / 2^9
    let b := a / 2^34
    let w : Weight := ⟨x % 2^9,⟨(a % 2^34:ℕ) - (2:ℤ)^33, (b % 2^34:ℕ) - (2:ℤ)^33⟩⟩
    w :: unpackWeights (b / 2^34) n

def panels (n x m y r z : ℕ) : Loads :=
  ⟨unpackWeights x n, unpackWeights y m, unpackWeights z r⟩

structure Witness (T : Stage) where
  D : Brick
  W : Loads
  accepted : T.reject D W = true

end MaxTerm513
end

import Mathlib.Algebra.Ring.Int.Defs

namespace WindowScalar
namespace Arithmetic

abbrev Coeffs := List Int

def add : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::add as bs

def times (a : Int) (p : Coeffs) := p.map (a * ·)

def product : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::as, b => add (times a b) (0 :: product as b)

def value {K : Type*} [CommRing K] (f : Int → K) (u : K) : Coeffs → K
  | [] => 0
  | a::as => f a + u * value f u as

variable {K : Type*} [CommRing K] (f : Int → K) (u : K)
variable (fa : ∀ i j, f (i+j) = f i + f j)
variable (fm : ∀ i j, f (i*j) = f i * f j) (fz : f 0 = 0)

include fa in
theorem value_add (a b : Coeffs) :
    value f u (add a b) = value f u a + value f u b := by
  induction a generalizing b with
  | nil => simp only [add, value, zero_add]
  | cons x xs ih =>
    cases b with
    | nil => simp only [add, value, add_zero]
    | cons y ys =>
      rw [add, value, value, value, fa, ih, mul_add]
      ac_rfl

include fm in
theorem value_times (c : Int) (b : Coeffs) :
    value f u (times c b) = f c * value f u b := by
  induction b with
  | nil => simp [times,value]
  | cons x xs ih =>
    change f (c*x) + u*value f u (times c xs) = f c*(f x + u*value f u xs)
    rw [fm,ih,mul_add,mul_left_comm u]

include fa fm fz in
theorem value_product (a b : Coeffs) :
    value f u (product a b) = value f u a * value f u b := by
  induction a with
  | nil => simp only [product,value,zero_mul]
  | cons x xs ih =>
    rw [product,value_add f u fa,value_times f u fm,value,fz,zero_add,ih,value]
    rw [add_mul,mul_assoc]

include fz in
theorem value_zeros (n : Nat) : value f u (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,value,fz,ih,mul_zero,zero_add]

include fa fm fz in
theorem replay (a b t h : Coeffs) (n : Int) (len : Nat)
    (cert : add (product b a) (product t h) = n :: List.replicate len 0)
    (root : value f u h = 0) : value f u b * value f u a = f n := by
  have e := congrArg (value f u) cert
  rw [value_add f u fa,value_product f u fa fm fz,value_product f u fa fm fz,
    root,mul_zero,add_zero,value,value_zeros f u fz,mul_zero,add_zero] at e
  exact e

def ev (u : K) (a : Coeffs) := value (fun i : Int => (i : K)) u a

theorem unitOfCertificate (u : K) (a b t h : Coeffs) (n : Int) (len : Nat)
    (cert : add (product b a) (product t h) = n :: List.replicate len 0)
    (root : ev u h = 0) : ev u b * ev u a = (n:K) :=
  replay (fun i : Int => (i : K)) u Int.cast_add Int.cast_mul Int.cast_zero a b t h n len cert root

theorem applyPivot (a b n x rhs : K) (unit : b*a=n) (row : -(a*x)+rhs=0) :
    n*x=b*rhs := by
  have hv : a*x=rhs := add_left_cancel ((neg_add_cancel _).trans row.symm)
  rw [←unit,mul_assoc,hv]

end Arithmetic
end WindowScalar


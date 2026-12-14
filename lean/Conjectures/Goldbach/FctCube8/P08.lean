import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.IsField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/- C31Q3 -/
section Bundled_C31Q3

namespace FctCube8.C31

structure Q3 (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

theorem Q3.ext {R : Type*} {x y : Q3 R} (hre : x.re=y.re) (him : x.im=y.im) : x=y := by
  cases x; cases y; simp_all

namespace Q3
variable {R S : Type*} [CommRing R] [CommRing S]

instance : Zero (Q3 R) := ⟨⟨0,0⟩⟩
instance : One (Q3 R) := ⟨⟨1,0⟩⟩
instance : Add (Q3 R) := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Neg (Q3 R) := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Mul (Q3 R) := ⟨fun x y =>
  ⟨x.re*y.re+3*x.im*y.im,x.re*y.im+x.im*y.re⟩⟩

@[simp] theorem zero_re : (0 : Q3 R).re = 0 := rfl
@[simp] theorem zero_im : (0 : Q3 R).im = 0 := rfl
@[simp] theorem one_re : (1 : Q3 R).re = 1 := rfl
@[simp] theorem one_im : (1 : Q3 R).im = 0 := rfl
@[simp] theorem add_re (x y : Q3 R) : (x+y).re=x.re+y.re := rfl
@[simp] theorem add_im (x y : Q3 R) : (x+y).im=x.im+y.im := rfl
@[simp] theorem neg_re (x : Q3 R) : (-x).re= -x.re := rfl
@[simp] theorem neg_im (x : Q3 R) : (-x).im= -x.im := rfl
@[simp] theorem mul_re (x y : Q3 R) : (x*y).re=x.re*y.re+3*x.im*y.im := rfl
@[simp] theorem mul_im (x y : Q3 R) : (x*y).im=x.re*y.im+x.im*y.re := rfl

instance : CommRing (Q3 R) :=
  { add_assoc _ _ _ := by apply Q3.ext <;> simp [add_assoc]
    zero_add _ := by apply Q3.ext <;> simp, add_zero _ := by apply Q3.ext <;> simp, add_comm _ _ := by apply Q3.ext <;> simp [add_comm]
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel _ := by apply Q3.ext <;> simp
    mul_assoc _ _ _ := by apply Q3.ext <;> simp <;> ring
    one_mul _ := by apply Q3.ext <;> simp
    mul_one _ := by apply Q3.ext <;> simp
    zero_mul _ := by apply Q3.ext <;> simp
    mul_zero _ := by apply Q3.ext <;> simp
    left_distrib _ _ _ := by apply Q3.ext <;> simp <;> ring
    right_distrib _ _ _ := by apply Q3.ext <;> simp <;> ring
    mul_comm _ _ := by apply Q3.ext <;> simp <;> ring }

@[simp] theorem sub_re (x y : Q3 R) : (x-y).re=x.re-y.re := by simp [sub_eq_add_neg]
@[simp] theorem sub_im (x y : Q3 R) : (x-y).im=x.im-y.im := by simp [sub_eq_add_neg]

def reAddHom : Q3 R →+ R where
  toFun := Q3.re
  map_zero' := rfl
  map_add' _ _ := rfl

def imAddHom : Q3 R →+ R where
  toFun := Q3.im
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem reAddHom_apply (x : Q3 R) : reAddHom x=x.re := rfl
@[simp] theorem imAddHom_apply (x : Q3 R) : imAddHom x=x.im := rfl

def base : R →+* Q3 R where
  toFun x := ⟨x,0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply Q3.ext <;> simp
  map_mul' _ _ := by apply Q3.ext <;> simp

@[simp] theorem base_re (x : R) : (base x).re=x := rfl
@[simp] theorem base_im (x : R) : (base x).im=0 := rfl

def map (f : R →+* S) : Q3 R →+* Q3 S where
  toFun x := ⟨f x.re,f x.im⟩
  map_one' := by apply Q3.ext <;> simp
  map_zero' := by apply Q3.ext <;> simp
  map_add' _ _ := by apply Q3.ext <;> simp
  map_mul' _ _ := by apply Q3.ext <;> simp [map_ofNat]

@[simp] theorem map_re (f : R →+* S) (x : Q3 R) : (map f x).re=f x.re := rfl
@[simp] theorem map_im (f : R →+* S) (x : Q3 R) : (map f x).im=f x.im := rfl

@[simp] theorem natCast_re (n : ℕ) : (n : Q3 R).re=(n:R) := by
  rw [← map_natCast (base : R →+* Q3 R)]; exact base_re _
@[simp] theorem natCast_im (n : ℕ) : (n : Q3 R).im=0 := by
  rw [← map_natCast (base : R →+* Q3 R)]; exact base_im _
@[simp] theorem intCast_re (n : ℤ) : (n : Q3 R).re=(n:R) := by
  rw [← map_intCast (base : R →+* Q3 R)]; exact base_re _
@[simp] theorem intCast_im (n : ℤ) : (n : Q3 R).im=0 := by
  rw [← map_intCast (base : R →+* Q3 R)]; exact base_im _

instance [CharZero R] : CharZero (Q3 R) := by
  constructor
  exact fun a b h => Nat.cast_injective (R:=R) (by simpa using congrArg Q3.re h)
instance [Nontrivial R] : Nontrivial (Q3 R) :=
  ⟨0,1,fun h => zero_ne_one (by simpa using congrArg Q3.re h : (0:R)=1)⟩

def norm (x : Q3 R) : R := x.re^2-3*x.im^2
def conj (x : Q3 R) : Q3 R := ⟨x.re,-x.im⟩
@[simp] theorem conj_mul (x : Q3 R) : conj x*x=base (norm x) := by
  apply Q3.ext <;> simp only [mul_re,mul_im,base_re,base_im,conj,norm] <;> ring
@[simp] theorem mul_conj (x : Q3 R) : x*conj x=base (norm x) := by rw [mul_comm,conj_mul]
@[simp] theorem norm_mul (x y : Q3 R) : norm (x*y)=norm x*norm y := by
  simp [norm];ring

theorem unit_of_norm {x : Q3 R} (h : IsUnit (norm x)) : IsUnit x := by
  obtain ⟨r,hr⟩ := h.exists_right_inv
  have hh : x*(conj x*base r)=1 := by rw [←mul_assoc,mul_conj,←map_mul,hr,map_one]
  exact ⟨⟨x,conj x*base r,hh,by rw [mul_comm,hh]⟩,rfl⟩

section
variable {K : Type*} [Field K]

theorem norm_nonzero (h3 : ¬IsSquare (3:K)) {x : Q3 K} (h : x ≠ 0) : norm x≠0 := by
  intro h0
  have he : x.re^2=3*x.im^2 := sub_eq_zero.mp h0
  by_cases hi : x.im=0
  · rw [hi,zero_pow (by decide : 2≠0),mul_zero] at he
    exact h (by apply Q3.ext; exact sq_eq_zero_iff.mp he; exact hi)
  · exact h3 ((isSquare_iff_exists_sq _).mpr
      ⟨x.re/x.im,by rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hi)]⟩)

theorem isField (h3 : ¬IsSquare (3:K)) : IsField (Q3 K) where
  exists_pair_ne := ⟨0,1,zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel {_x} hx :=
    (unit_of_norm (isUnit_iff_ne_zero.mpr (norm_nonzero h3 hx))).exists_right_inv

noncomputable abbrev field (h3 : ¬IsSquare (3:K)) : Field (Q3 K) :=
  (isField h3).toField

end

theorem domain [IsDomain R] (h : ∀ x : Q3 R, x ≠ 0 → norm x≠0) : IsDomain (Q3 R) := by
  have : NoZeroDivisors (Q3 R) := by
    constructor
    intro x y hxy
    by_cases hx : x=0
    · exact Or.inl hx
    right
    by_contra hy
    exact (mul_ne_zero (h x hx) (h y hy)) (by rw [←norm_mul,hxy];simp [norm])
  exact NoZeroDivisors.to_isDomain _

def red : Q3 (ZMod 961) →+* Q3 (ZMod 31) := map (ZMod.castHom (by decide) (ZMod 31))

theorem nonsquare31 : ¬IsSquare (3:ZMod 31) := by
  rintro ⟨x,hx⟩
  have h : ∀ x : ZMod 31, (3:ZMod 31) ≠ x*x := by decide +kernel
  exact h x hx

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
noncomputable instance : Field (Q3 (ZMod 31)) := field nonsquare31

end Q3
end FctCube8.C31

end Bundled_C31Q3

/- C31Cal -/
section Bundled_C31Cal

namespace FctCube8.C31.Cal

variable {Z E : Type*} [CommRing Z] [CommRing E] [DecidableEq Z] [DecidableEq E]

def f (x : Z) := x^3+2*x^2+2*x
def df (x : Z) := 3*x^2+4*x+2
def good (D : Z) (R : Z × Z) : Bool := decide (D * R.2^2 = f R.1)
def unit (red : Z →+* E) (x : Z) : Bool := decide (red x ≠ 0)

def chain (red : Z →+* E) (D : Z) (H S : Z × Z) : List Z → Option (Z × Z)
  | [] => some S
  | l :: ls =>
    let (n,d) := if H = S then (df H.1, 2*D*H.2) else (S.2-H.2, S.1-H.1)
    let x := D*l^2-2-H.1-S.1
    let T := (x,l*(H.1-x)-H.2)
    if unit red d && decide (d*l=n) && good D T then chain red D H T ls else none

def calibrate (red : Z →+* E) (D : Z) (H : Z × Z) (ls : List Z) (c : Z) : Bool :=
  good D H && unit red ((ls.length+2:ℕ):Z) &&
  match chain red D H H ls with
  | none => false
  | some S =>
    unit red (S.2-H.2) && decide (red (S.1-H.1)=0) &&
      decide (S.1-H.1=31*c*((ls.length+2:ℕ):Z)*D*(S.2-H.2))

end FctCube8.C31.Cal

end Bundled_C31Cal

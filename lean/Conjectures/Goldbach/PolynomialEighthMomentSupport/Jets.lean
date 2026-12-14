import Mathlib

-- WordJet
section
/-! Formal series indexed by words, with the shuffle product. -/
noncomputable section

namespace EightStableRing

structure Jet (I H : Type) where
  atWord : List I → H

namespace Jet
variable {I H : Type} [CommRing H]

omit [CommRing H] in
theorem ext {x y : (Jet I H)} (h : ∀ w, x.atWord w = y.atWord w) : x = y :=
  by cases x; cases y; exact congrArg Jet.mk (funext h)

def shift (i : I) (x : (Jet I H)) : (Jet I H) := ⟨fun w => x.atWord (i :: w)⟩

def scalar (r : H) : (Jet I H) := ⟨fun w => match w with
  | [] => r
  | _ :: _ => 0⟩

def shuffle : List I → (Jet I H) → (Jet I H) → H
  | [], x, y => x.atWord [] * y.atWord []
  | i::w, x, y => shuffle w (shift i x) y + shuffle w x (shift i y)

instance : Add (Jet I H) := ⟨fun x y => ⟨fun w => x.atWord w + y.atWord w⟩⟩
instance : Neg (Jet I H) := ⟨fun x => ⟨fun w => -x.atWord w⟩⟩
instance : Zero (Jet I H) := ⟨⟨fun _ => 0⟩⟩
instance : One (Jet I H) := ⟨scalar 1⟩
instance : Mul (Jet I H) := ⟨fun x y => ⟨fun w => shuffle w x y⟩⟩

@[simp] theorem at_zero (w : List I) : (0 : (Jet I H)).atWord w = 0 := rfl
@[simp] theorem at_neg (x : (Jet I H)) (w : List I) : (-x).atWord w = -x.atWord w := rfl
@[simp] theorem at_add (x y : (Jet I H)) (w : List I) :
    (x + y).atWord w = x.atWord w + y.atWord w := rfl
@[simp] theorem at_scalar (r : H) : (scalar r : (Jet I H)).atWord [] = r := rfl
@[simp] theorem at_scalar_cons (r : H) (i : I) (w : List I) :
    (scalar r).atWord (i :: w) = 0 := rfl
@[simp] theorem at_mul (x y : (Jet I H)) :
    (x * y).atWord [] = x.atWord [] * y.atWord [] := rfl
theorem at_mul_cons (x y : (Jet I H)) (i : I) (w : List I) :
    (x*y).atWord (i::w) = (shift i x * y).atWord w + (x * shift i y).atWord w := rfl

@[simp] theorem shift_zero (i : I) : shift i (0 : (Jet I H)) = 0 := rfl
@[simp] theorem shift_scalar (r : H) (i : I) : shift i (scalar r) = (0 : (Jet I H)) := rfl
@[simp] theorem shift_add (i : I) (x y : (Jet I H)) : shift i (x+y) = shift i x + shift i y := rfl
theorem shift_mul (i : I) (x y : (Jet I H)) : shift i (x*y) = shift i x * y + x * shift i y := rfl

private theorem mul_comm' (x y : (Jet I H)) : x*y = y*x := by
  apply Jet.ext; intro w
  induction w generalizing x y with
  | nil => exact mul_comm _ _
  | cons i w ih => rw [at_mul_cons, at_mul_cons, ih (shift i x), ih x, add_comm]

private theorem distrib' (x y z : (Jet I H)) : x * (y+z) = x*y + x*z := by
  apply Jet.ext; intro w
  induction w generalizing x y z with
  | nil => exact left_distrib _ _ _
  | cons i w ih =>
    rw [at_mul_cons, shift_add, ih, ih, at_add, at_add, at_add, at_mul_cons x y, at_mul_cons x z]
    ac_rfl

private theorem assoc' (x y z : (Jet I H)) : x*y*z = x*(y*z) := by
  apply Jet.ext; intro w
  induction w generalizing x y z with
  | nil => exact mul_assoc _ _ _
  | cons i w ih =>
    have dr : ∀ a b c : (Jet I H), (a+b)*c = a*c+b*c := by
      intro a b c
      rw [mul_comm', distrib', mul_comm' c a, mul_comm' c b]
    rw [at_mul_cons, at_mul_cons x (y*z), shift_mul, shift_mul, dr, distrib', at_add, at_add,
      ih, ih, ih, add_assoc]

private theorem zero_mul' (x : (Jet I H)) : 0*x = 0 := by
  apply Jet.ext; intro w
  induction w generalizing x with
  | nil => exact zero_mul _
  | cons i w ih => rw [at_mul_cons, shift_zero, ih, ih, at_zero, zero_add, at_zero]

@[simp] theorem scalar_mul_at (r : H) (x : (Jet I H)) (w : List I) :
    (scalar r * x).atWord w = r * x.atWord w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [at_mul_cons, shift_scalar, zero_mul', at_zero, zero_add, ih]; rfl

instance : CommRing (Jet I H) := CommRing.ofMinimalAxioms
  (fun _ _ _ => ext fun _ => add_assoc _ _ _)
  (fun _ => ext fun _ => zero_add _)
  (fun _ => ext fun _ => neg_add_cancel _)
  assoc' mul_comm' (fun x => ext fun w => (scalar_mul_at 1 x w).trans (one_mul _)) distrib'

def C : H →+* (Jet I H) where
  toFun := scalar
  map_one' := rfl
  map_zero' := by apply Jet.ext; intro w; cases w <;> rfl
  map_add' := by intro a b; apply Jet.ext; intro w; cases w <;> simp
  map_mul' := by intro a b; apply Jet.ext; intro w; rw [scalar_mul_at]; cases w <;> simp

@[simp] theorem at_C (r : H) : (C r : (Jet I H)).atWord [] = r := rfl
@[simp] theorem at_C_cons (r : H) (i : I) (w : List I) :
    (C r).atWord (i :: w) = 0 := rfl
@[simp] theorem C_mul_at (r : H) (x : (Jet I H)) (w : List I) :
    (C r * x).atWord w = r * x.atWord w := scalar_mul_at _ _ _
@[simp] theorem at_one : (1 : (Jet I H)).atWord [] = 1 := rfl
@[simp] theorem at_one_cons (i : I) (w : List I) :
    (1 : (Jet I H)).atWord (i :: w) = 0 := rfl

def ct : (Jet I H) →+* H where
  toFun := fun x => x.atWord []
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  map_one' := rfl
  map_zero' := rfl

@[simp] theorem at_sub (x y : (Jet I H)) (w : List I) :
    (x-y).atWord w = x.atWord w - y.atWord w := by
  rw [sub_eq_add_neg, at_add, at_neg, sub_eq_add_neg]

theorem mul_closed (A : Subring H) (x y : (Jet I H)) (w : List I)
    (h : ∀ r s : List I, r.length + s.length = w.length →
      x.atWord r * y.atWord s ∈ A) :
    (x*y).atWord w ∈ A := by
  induction w generalizing x y with
  | nil => exact h [] [] rfl
  | cons i w ih =>
    rw [at_mul_cons]
    refine A.add_mem (ih _ _ ?_) (ih _ _ ?_)
    · intro r s e
      exact h (i::r) s (by simp only [List.length_cons]; omega)
    · intro r s e
      exact h r (i::s) (by simp only [List.length_cons]; omega)

def overRing (A : Subring H) : Subring (Jet I H) := {
  carrier := {x | ∀ w, x.atWord w ∈ A}, add_mem' := by intro x y hx hy w; exact A.add_mem (hx w) (hy w)
  zero_mem' := fun _ => A.zero_mem
  one_mem' := by intro w; cases w; exact A.one_mem; exact A.zero_mem
  neg_mem' := by intro x hx w; exact A.neg_mem (hx w)
  mul_mem' := by intro x y hx hy w; exact mul_closed A _ _ w (fun _ _ _ => A.mul_mem (hx _) (hy _)) }

theorem mem_over (A : Subring H) (x : (Jet I H)) : x ∈ overRing A ↔ ∀ w, x.atWord w ∈ A := Iff.rfl

theorem finite_mul (x y : (Jet I H)) {n m : ℕ}
    (hx : ∀ w : List I, n < w.length → x.atWord w = 0)
    (hy : ∀ w : List I, m < w.length → y.atWord w = 0)
    (w : List I) (h : n+m < w.length) : (x*y).atWord w = 0 := by
  induction w generalizing x y n m with
  | nil => simp at h
  | cons i w ih =>
    rw [at_mul_cons]
    have hz : (shift i x * y).atWord w = 0 := by
      cases n with
      | zero =>
        have e : shift i x = 0 := ext fun r => hx (i::r) (by simp)
        rw [e,zero_mul,at_zero]
      | succ n =>
        exact ih (shift i x) y (n := n) (m := m)
          (fun r hr => hx (i::r) (by simpa)) hy (by simp only [List.length_cons] at h; omega)
    rw [hz, zero_add]
    cases m with
    | zero =>
      have e : shift i y = 0 := ext fun r => hy (i::r) (by simp)
      rw [e,mul_zero,at_zero]
    | succ m =>
      exact ih x (shift i y) (n := n) (m := m) hx
        (fun r hr => hy (i::r) (by simpa)) (by simp only [List.length_cons] at h; omega)

def finite : Subring (Jet I H) := {
  carrier := {x | ∃ n : ℕ, ∀ w : List I, n < w.length → x.atWord w = 0}, add_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨n+m,fun w h => by rw [at_add,hx _ (by omega),hy _ (by omega),add_zero]⟩
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  one_mem' := ⟨0,by intro w h; cases w <;> simp_all⟩
  neg_mem' := by
    rintro x ⟨n,hx⟩
    exact ⟨n,fun w h => by rw [at_neg,hx _ h, neg_zero]⟩
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    exact ⟨n+m,finite_mul x y hx hy⟩ }

theorem C_finite (r : H) : (C r : (Jet I H)) ∈ finite := by
  refine ⟨0,?_⟩
  intro w h
  cases w <;> simp_all

def truncate (x : (Jet I H)) (n : ℕ) : (Jet I H) := ⟨fun w => if w.length ≤ n then x.atWord w else 0⟩

theorem truncate_finite (x : (Jet I H)) (n : ℕ) : truncate x n ∈ finite :=
  ⟨n,fun _ h => by simp [truncate, h.not_ge]⟩

section
variable [Algebra ℚ H]

def word (D : I → Derivation ℚ H H) (x : H) (w : List I) :=
  w.foldl (fun y i => D i y) x

variable (D : I → Derivation ℚ H H) (a : H)

def jet (x : H) : (Jet I H) := ⟨fun w => a ^ w.length * word D x w⟩

@[simp] theorem jet_nil (x : H) : (jet D a x).atWord [] = x := by
  simp [jet, word]

theorem jet_shift (i : I) (x : H) :
    shift i (jet D a x) = C a * jet D a (D i x) := by
  apply Jet.ext; intro w
  rw [C_mul_at]
  simp only [shift, jet, word, List.foldl_cons, List.length_cons, pow_succ', mul_assoc]

theorem jet_zero : jet D a 0 = 0 := by
  apply Jet.ext; intro w
  induction w with
  | nil => simp
  | cons i w ih =>
    change (shift i (jet D a 0)).atWord w = _
    rw [jet_shift, map_zero, C_mul_at, ih, at_zero, mul_zero, at_zero]

theorem jet_alg (q : ℚ) : jet D a (algebraMap ℚ H q) = C (algebraMap ℚ H q) := by
  apply Jet.ext; intro w
  cases w with
  | nil => simp
  | cons i w =>
    change (shift i (jet D a _)).atWord w = _
    rw [jet_shift, Derivation.map_algebraMap, jet_zero, mul_zero, at_zero, at_C_cons]

theorem jet_add (x y : H) : jet D a (x+y) = jet D a x + jet D a y := by
    apply Jet.ext; intro w
    induction w generalizing x y with
    | nil => simp
    | cons i w ih =>
      change (shift i (jet D a _)).atWord w = (shift i (_ + _)).atWord w
      rw [shift_add, jet_shift, jet_shift, jet_shift, map_add, C_mul_at, ih,
        at_add, mul_add, at_add, C_mul_at, C_mul_at]

def J : H →+* (Jet I H) where
  toFun := jet D a
  map_zero' := jet_zero D a
  map_one' := by simpa only [map_one] using jet_alg D a 1
  map_add' := jet_add D a
  map_mul' := by
    intro x y
    apply Jet.ext; intro w
    induction w generalizing x y with
    | nil => simp
    | cons i w ih =>
      change (shift i (jet D a _)).atWord w = (shift i (_ * _)).atWord w
      rw [shift_mul, jet_shift, jet_shift, jet_shift, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, C_mul_at, mul_assoc (C a),
        mul_left_comm (jet D a x) (C a), at_add, C_mul_at, C_mul_at]
      rw [jet_add, at_add, ih, ih, mul_add, mul_comm (jet D a y), add_comm]

@[simp] theorem J_nil (x : H) : (J D a x).atWord [] = x := jet_nil D a x
theorem J_shift (i : I) (x : H) :
    shift i (J D a x) = C a * J D a (D i x) := jet_shift D a i x

end

def through (A : Subring H) (n : ℕ) : Subring (Jet I H) := {
  carrier := {x | ∀ w : List I, w.length ≤ n → x.atWord w ∈ A}, add_mem' := by intro x y hx hy w h; exact A.add_mem (hx w h) (hy w h)
  zero_mem' := fun _ _ => A.zero_mem
  one_mem' := by intro w _; cases w; exact A.one_mem; exact A.zero_mem
  neg_mem' := by intro x hx w h; exact A.neg_mem (hx w h)
  mul_mem' := by
    intro x y hx hy w h
    exact mul_closed A _ _ w (fun r s hrs => A.mul_mem (hx r (by omega)) (hy s (by omega))) }

omit [CommRing H] in
theorem shift_coeff (i : I) (x : (Jet I H)) (w : List I) :
    (shift i x).atWord w = x.atWord (i::w) := rfl

theorem product_top (x y : (Jet I H)) (w : List I)
    (h : ∀ r : List I, r.length < w.length → x.atWord r = 0) :
    (x*y).atWord w = x.atWord w * y.atWord [] := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    rw [at_mul_cons, ih (shift i x) y, ih x (shift i y), h w (by simp),
      zero_mul, add_zero, shift_coeff]
    · exact fun r hr => h r (by simp [hr.le])
    · exact fun r hr => h (i::r) (by simpa)

theorem product_delta (x y x' y' : (Jet I H)) (w : List I)
    (hx : ∀ r : List I, r.length < w.length → x.atWord r = x'.atWord r)
    (hy : ∀ r : List I, r.length < w.length → y.atWord r = y'.atWord r) :
    (x*y).atWord w - (x'*y').atWord w =
      (x.atWord w - x'.atWord w) * y.atWord [] +
      (y.atWord w - y'.atWord w) * x'.atWord [] := by
  rw [← at_sub, show x*y - x'*y' = (x-x')*y + (y-y')*x' by ring,
    at_add, product_top _ y, product_top _ x', at_sub, at_sub]
  · exact fun r hr => by rw [at_sub, hy r hr, sub_self]
  · exact fun r hr => by rw [at_sub, hx r hr, sub_self]

variable [Nontrivial H]

def unitBall (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v) : Subring H := {
  carrier := {x | v x ≤ 1}, add_mem' := by intro a b h g; exact (hv _ _).trans (max_le h g)
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by intro x hx; change v (-x) ≤ 1; rwa [v.map_neg]
  mul_mem' := by
    intro x y hx hy
    change v (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hx).trans hy }

variable [Algebra ℚ H] (D : I → Derivation ℚ H H) (a : H)

omit [Nontrivial H] in
theorem jet_bound {v : AbsoluteValue H ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i x, v (D i x) ≤ c * v x)
    (y : H) (w : List I) :
    v ((J D a y).atWord w) ≤ (v a * c) ^ w.length * v y := by
  induction w generalizing y with
  | nil => simp
  | cons i w ih =>
    rw [← shift_coeff, J_shift, C_mul_at, map_mul, List.length_cons, pow_succ']
    calc
      _ ≤ v a * ((v a * c)^w.length * (c * v y)) :=
        mul_le_mul_of_nonneg_left ((ih _).trans
          (mul_le_mul_of_nonneg_left (hd i y) (pow_nonneg (mul_nonneg (v.nonneg _) hc) _)))
          (v.nonneg _)
      _ = _ := by ring

omit [Nontrivial H] [Algebra ℚ H] in
theorem finite_values [Fintype I] {x : (Jet I H)} (hx : x ∈ finite) :
    (Set.range x.atWord).Finite := by
  obtain ⟨n,hn⟩ := hx
  let f (k : Fin (n+1)) := fun r : List.Vector I k.val => x.atWord r.val
  refine (Set.Finite.insert 0 (Set.finite_iUnion fun k => Set.finite_range (f k))).subset ?_
  rintro _ ⟨w,rfl⟩
  by_cases e : w.length ≤ n
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨w.length, Nat.lt_succ_of_le e⟩, ⟨⟨w,rfl⟩,rfl⟩⟩)
  · exact Or.inl (hn w (not_le.mp e))

end Jet

section
namespace Jet

variable {H I : Type} [Field H] [Algebra ℚ H]
  {D : I → Derivation ℚ H H} {a : H} {v : AbsoluteValue H ℝ} {c : ℝ}

theorem relative_bound (hv : IsNonarchimedean v) (hc : 0 ≤ c)
    (hd : ∀ i x, v (D i x) ≤ c * v x)
    (ha : v a * c < 1) (x : H) :
    C x * J D a x⁻¹ ∈ overRing (unitBall v hv) := by
  intro w
  change v ((C x * J D a x⁻¹).atWord w) ≤ 1
  rw [C_mul_at, map_mul]
  refine (mul_le_mul_of_nonneg_left (jet_bound D a hc hd x⁻¹ w) (v.nonneg _)).trans ?_
  rw [map_inv₀, mul_left_comm]
  by_cases h : x = 0
  · simp [h]
  rw [mul_inv_cancel₀ (v.pos h).ne', mul_one]
  exact pow_le_one₀ (mul_nonneg (v.nonneg _) hc) ha.le

theorem split_jet (hv : IsNonarchimedean v) (hc : 0 ≤ c)
    (hd : ∀ i x, v (D i x) ≤ c * v x)
    (ha : v a * c < 1) (x d : H) (hd0 : d ≠ 0) :
    ∃ T U : Jet I H, T ∈ finite ∧ U ∈ overRing (unitBall v hv) ∧
      U.atWord [] = 0 ∧ J D a x = T + C d * U := by
  by_cases hx : x = 0
  · exact ⟨0,0,finite.zero_mem, (overRing _).zero_mem,rfl,by simp [hx]⟩
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (div_pos (v.pos hd0) (v.pos hx)) ha
  let T := truncate (J D a x) L
  let U := C d⁻¹ * (J D a x - T)
  refine ⟨T,U,truncate_finite _ _,?_,?_,?_⟩
  · intro w
    change v (U.atWord w) ≤ 1
    simp only [U, T, C_mul_at, at_sub, truncate]
    split
    · simp
    · next e =>
      rw [sub_zero, map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos hd0), mul_one]
      refine (jet_bound D a hc hd x w).trans ?_
      refine (mul_le_mul_of_nonneg_right ?_ (v.nonneg _)).trans
        ((lt_div_iff₀ (v.pos hx)).mp hL).le
      exact pow_le_pow_of_le_one (mul_nonneg (v.nonneg _) hc) ha.le (not_le.mp e).le
  · simp [U,T,truncate]
  · unfold U
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hd0, map_one, one_mul]
    exact (add_sub_cancel _ _).symm

end Jet
end
end EightStableRing
end

end

-- StableRing
section
/-!
Finite localization at elements of absolute value one.  This file is independent of the
construction of a finite chart.  A chart is supplied by the hypothesis on denominators.
-/

noncomputable section

namespace EightStableRing
variable {H : Type} [Field H] [CharZero H] [Algebra ℚ H]
variable {v : AbsoluteValue H ℝ} {R : Subalgebra ℤ H}

def Clears (v : AbsoluteValue H ℝ) (R : Subalgebra ℤ H) (x : H) : Prop :=
  ∃ d ∈ R, v d = 1 ∧ d * x ∈ R

omit [CharZero H] [Algebra ℚ H] in
theorem Clears.of_mem {x : H} (hx : x ∈ R) : Clears v R x :=
  ⟨1, R.one_mem, map_one v, by simpa using hx⟩

omit [CharZero H] [Algebra ℚ H] in
theorem Clears.add {x y : H} (hx : Clears v R x) (hy : Clears v R y) :
    Clears v R (x + y) := by
  obtain ⟨d, hd, h1, h2⟩ := hx
  obtain ⟨e, he, h3, h4⟩ := hy
  refine ⟨d*e, R.mul_mem hd he, by rw [map_mul, h1, h3, one_mul], ?_⟩
  rw [show d * e * (x+y) = e * (d*x) + d * (e*y) by ring]
  exact R.add_mem (R.mul_mem he h2) (R.mul_mem hd h4)

omit [CharZero H] [Algebra ℚ H] in
theorem Clears.mul {x y : H} (hx : Clears v R x) (hy : Clears v R y) :
    Clears v R (x * y) := by
  obtain ⟨d, hd, h1, h2⟩ := hx
  obtain ⟨e, he, h3, h4⟩ := hy
  refine ⟨d*e, R.mul_mem hd he, by rw [map_mul, h1, h3, one_mul], ?_⟩
  rw [show d * e * (x*y) = (d*x) * (e*y) by ring]
  exact R.mul_mem h2 h4

omit [CharZero H] [Algebra ℚ H] in
theorem Clears.inv {x : H} (hx : Clears v R x) (hu : v x = 1) :
    Clears v R x⁻¹ := by
  obtain ⟨d, hd, h1, h2⟩ := hx
  have h : x ≠ 0 := by intro h; simp [h] at hu
  exact ⟨d*x, h2, by rw [map_mul, h1, hu, one_mul], by rwa [mul_inv_cancel_right₀ h]⟩

omit [CharZero H] in
theorem Clears.rat (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (q : ℚ) : Clears v R (algebraMap ℚ H q) := by
  have hd : v (q.den : H) = 1 := by
    simpa only [map_natCast (algebraMap ℚ H)] using hQ (q.den : ℚ) (by exact_mod_cast q.den_ne_zero)
  have eq : algebraMap ℚ H q = (q : H) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ H) q
  rw [eq, Rat.cast_def, div_eq_mul_inv]
  exact (Clears.of_mem (R.intCast_mem _)).mul ((Clears.of_mem (R.natCast_mem _)).inv hd)

omit [CharZero H] in
theorem Clears.field {U : Set H}
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    (hU : U ⊆ R)
    (htr : ∀ x ∈ IntermediateField.adjoin ℚ U, x ≠ 0 → v x = 1)
    {x : H} (hx : x ∈ IntermediateField.adjoin ℚ U) : Clears v R x := by
  induction hx using IntermediateField.adjoin_induction ℚ with
  | mem x hx => exact .of_mem (hU hx)
  | algebraMap q => exact .rat hQ q
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  | inv x hx h =>
    by_cases hh : x = 0
    · subst x; simpa using h
    exact h.inv (htr x hx hh)

omit [CharZero H] [Algebra ℚ H] in
theorem Clears.algebra {K : Type} [Field K] [Algebra K H] {U : Set H}
    (hK : ∀ a : K, Clears v R (algebraMap K H a))
    (hU : U ⊆ R) {x : H} (hx : x ∈ Algebra.adjoin K U) : Clears v R x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact .of_mem (hU hx)
  | algebraMap q => exact hK q
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂

omit [CharZero H] in
theorem adjoin_bound (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    {U : Set H} (hU : ∀ x ∈ U, v x ≤ 1) :
    ∀ x ∈ Algebra.adjoin ℤ U, v x ≤ 1 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hU x hx
  | algebraMap q =>
    by_cases hq : q = 0
    · simp [hq]
    have h := hQ (q : ℚ) (by exact_mod_cast hq)
    rw [map_intCast] at h
    simpa using h.le
  | add x y _ _ h₁ h₂ => exact (hv x y).trans (max_le h₁ h₂)
  | mul x y _ _ h₁ h₂ =>
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) h₁).trans h₂

omit [CharZero H] in
theorem adjoin_deriv (D : Derivation ℚ H H) {U : Set H}
    (hU : U ⊆ R) (hD : ∀ x ∈ U, D x ∈ R) :
    ∀ x ∈ Algebra.adjoin ℤ U, D x ∈ R := by
  have le : Algebra.adjoin ℤ U ≤ R := Algebra.adjoin_le hU
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap q => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact R.add_mem h₁ h₂
  | mul x y hx hy h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (le hx) h₂) (R.mul_mem (le hy) h₁)

variable {I : Type} [Fintype I]

omit [CharZero H] in
theorem stable_of_chart (hv : IsNonarchimedean v)
    (hQ : ∀ q : ℚ, q ≠ 0 → v (algebraMap ℚ H q) = 1)
    {U : Finset H} (hU : ∀ x ∈ U, v x ≤ 1)
    (hC : ∀ x, v x ≤ 1 → Clears v (Algebra.adjoin ℤ (U : Set H)) x)
    (D : I → Derivation ℚ H H) (hD : ∀ i x, v x ≤ 1 → v (D i x) ≤ 1)
    (S : Finset H) (hS : ∀ x ∈ S, v x ≤ 1) :
    ∃ B : Subalgebra ℤ H, B.FG ∧ (∀ x ∈ B, v x ≤ 1) ∧
      (∀ x ∈ S, x ∈ B) ∧ ∀ i x, x ∈ B → D i x ∈ B := by
  classical
  let T := S ∪ Finset.univ.image (fun t : I × ↥U => D t.1 t.2)
  have hT : ∀ x ∈ T, v x ≤ 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS x hx
    obtain ⟨⟨i,y⟩, _, rfl⟩ := Finset.mem_image.mp hx
    exact hD i _ (hU y y.property)
  let A := Algebra.adjoin ℤ (U : Set H)
  have haux : ∀ x : ↥T, ∃ d ∈ A, v d = 1 ∧ d * x.val ∈ A :=
    fun x => hC _ (hT _ x.property)
  choose d hd h1 hdT using haux
  let W := U ∪ Finset.univ.image (fun x : ↥T => (d x)⁻¹)
  let B := Algebra.adjoin ℤ (W : Set H)
  have gen : ∀ x ∈ W, x ∈ B := fun _ hx => Algebra.subset_adjoin hx
  have hAB : A ≤ B := Algebra.adjoin_le fun x hx => gen x (Finset.mem_union_left _ hx)
  have hdB : ∀ x : ↥T, (d x)⁻¹ ∈ B := fun x =>
    gen _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  have hTB : ∀ x ∈ T, x ∈ B := by
    intro x hx
    let t : ↥T := ⟨x,hx⟩
    have ne : d t ≠ 0 := by intro h; simpa [h] using h1 t
    simpa only [inv_mul_cancel_left₀ ne] using B.mul_mem (hdB t) (hAB (hdT t))
  have hDB : ∀ i x, x ∈ A → D i x ∈ B := by
    intro i
    apply adjoin_deriv (D i) (Algebra.adjoin_le_iff.mp hAB)
    intro x hx
    exact hTB _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, (⟨x,hx⟩ : ↥U)))))
  refine ⟨B, ⟨W,rfl⟩, adjoin_bound hv hQ ?_, fun x hx => hTB x (Finset.mem_union_left _ hx), ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hU x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    rw [map_inv₀, h1, inv_one]
  · intro i
    apply adjoin_deriv (D i) (show (W : Set H) ⊆ B from fun x hx => gen x hx)
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hDB i x (Algebra.subset_adjoin hx)
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact B.mul_mem (B.neg_mem (B.pow_mem (hdB t) 2)) (hDB i _ (hd t))

end EightStableRing

end

end

-- JetPolynomial
section
/-! Coefficient control for equations in shuffle series. -/
noncomputable section
namespace EightStableRing
namespace Poly
open MvPolynomial

variable {R K S σ I : Type} [CommRing R] [CommRing K] [CommRing S]

def bounded (A : Subring R) : Subring (MvPolynomial σ R) := {
  carrier := {Q | ∀ e, AddMonoidAlgebra.coeff Q e ∈ A}, add_mem' := by
    intro x y hx hy e
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact A.add_mem (hx e) (hy e)
  zero_mem' := by intro e; simp
  one_mem' := by
    classical
    intro e
    erw [MvPolynomial.coeff_one]
    split <;> simp
  neg_mem' := by
    intro x hx e
    erw [MvPolynomial.coeff_neg]
    exact A.neg_mem (hx e)
  mul_mem' := by
    classical
    intro x y hx hy e
    erw [MvPolynomial.coeff_mul]
    exact A.sum_mem fun p _ => A.mul_mem (hx _) (hy _) }

theorem C_bounded {A : Subring R} {r : R} (hr : r ∈ A) :
    (C r : MvPolynomial σ R) ∈ bounded A := by
  classical
  intro e
  erw [MvPolynomial.coeff_C]
  split
  · exact hr
  · exact A.zero_mem

theorem X_bounded (A : Subring R) (i : σ) : X i ∈ bounded A := by
  classical
  intro e
  erw [MvPolynomial.coeff_X]
  split <;> simp

theorem eval_mem {A : Subring S} (φ : R →+* S) {x : σ → S} {P : MvPolynomial σ R}
    (hc : ∀ e, φ (P.coeff e) ∈ A) (hx : ∀ i, x i ∈ A) :
    eval₂Hom φ x P ∈ A := by
  rw [P.as_sum]
  rw [map_sum]
  apply A.sum_mem
  intro e he
  rw [eval₂Hom_monomial]
  exact A.mul_mem (hc e) (A.prod_mem fun i _ => A.pow_mem (hx i) _)

def box (φ : R →+* S) (x b : σ → S) :
    MvPolynomial σ R →+* MvPolynomial σ S :=
  eval₂Hom (C.comp φ) (fun i => C (x i) + C (b i) * X i)

@[simp] theorem box_C (φ : R →+* S) (x b : σ → S) (c : R) :
    box φ x b (C c) = C (φ c) := by simp [box]
@[simp] theorem box_X (φ : R →+* S) (x b : σ → S) (i : σ) :
    box φ x b (X i) = C (x i) + C (b i) * X i := by simp [box]

theorem box_ct (φ : R →+* S) (x b : σ → S) (P : MvPolynomial σ R) :
    constantCoeff (box φ x b P) = eval₂Hom φ x P := by
  induction P using induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp [hp]

theorem box_derivative (φ : R →+* S) (x b : σ → S) (i : σ) (P : MvPolynomial σ R) :
    pderiv i (box φ x b P) = C (b i) * box φ x b (pderiv i P) := by
  classical
  induction P using induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp,hq,mul_add]
  | mul_X p j hp =>
    by_cases h : i = j
    · subst j
      simp only [map_mul,pderiv_mul,box_X,map_add,pderiv_C,pderiv_X_self,map_one,hp]
      ring
    · simp only [map_mul,pderiv_mul,box_X,map_add,pderiv_C,pderiv_X_of_ne (Ne.symm h),map_zero,hp]
      ring

theorem box_linear (φ : R →+* S) (x b : σ → S) (i : σ) (P : MvPolynomial σ R) :
    AddMonoidAlgebra.coeff (box φ x b P) (Finsupp.single i 1) = b i * eval₂Hom φ x (pderiv i P) := by
  have e : constantCoeff (pderiv i (box φ x b P)) =
      AddMonoidAlgebra.coeff (box φ x b P) (Finsupp.single i 1) := by
    change (pderiv i _).coeff 0 = _
    simp [coeff_pderiv]
  rw [← e, box_derivative, map_mul, constantCoeff_C, box_ct]

theorem shadow_mul (A : Subring R) (x y : Jet I R) (w : List I)
    (hx : ∀ r : List I, r.length < w.length → x.atWord r = 0)
    (hy : ∀ r : List I, r.length < w.length → y.atWord r = 0) (hw : 0 < w.length) :
    (x*y).atWord w ∈ A := by
  rw [Jet.product_top x y w hx, hy [] hw, mul_zero]
  exact A.zero_mem

theorem delta_eval (i : σ) (w : List I) (_hw : 0 < w.length)
    (U V : σ → Jet I R)
    (hu : ∀ j, (U j).atWord [] = 0)
    (hv : ∀ j, (V j).atWord [] = 0)
    (hl : ∀ j, ∀ r : List I, r.length < w.length → (U j).atWord r = (V j).atWord r)
    (he : ∀ j, j ≠ i → U j = V j)
    (P : MvPolynomial σ (Jet I R)) :
    (∀ r : List I, r.length < w.length →
      (eval U P).atWord r = (eval V P).atWord r) ∧
    (eval U P).atWord w - (eval V P).atWord w =
      ((U i).atWord w - (V i).atWord w) * (constantCoeff (pderiv i P)).atWord [] ∧
    (eval V P).atWord [] = (constantCoeff P).atWord [] := by
  classical
  induction P using induction_on with
  | C r => simp
  | add p q hp hq =>
    refine ⟨fun r hr => by rw [map_add,map_add,Jet.at_add,Jet.at_add,hp.1 r hr,hq.1 r hr],?_,?_⟩
    · simp only [map_add, Jet.at_add]
      rw [add_sub_add_comm, hp.2.1, hq.2.1, mul_add]
    · rw [map_add,map_add,Jet.at_add,Jet.at_add,hp.2.2,hq.2.2]
  | mul_X p j hp =>
    refine ⟨?_,?_,?_⟩
    · intro r hr
      rw [map_mul,map_mul,eval_X,eval_X]
      apply sub_eq_zero.mp
      rw [Jet.product_delta _ _ _ _ _ (fun s hs => hp.1 s (hs.trans hr))
        (fun s hs => hl j s (hs.trans hr)), hp.1 r hr, hl j r hr]
      ring
    · rw [map_mul,map_mul,eval_X,eval_X, Jet.product_delta _ _ _ _ _ hp.1 (hl j),
        hu, hp.2.2, pderiv_mul, map_add, map_mul, map_mul, constantCoeff_X]
      by_cases hij : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne hij, he j hij]
    · simp [hv]

theorem simple_root (A : Subring R) (i : σ) (w : List I)
    (U : σ → Jet I R) (hu : ∀ j, (U j).atWord [] = 0)
    (hl : ∀ r : List I, r.length < w.length → (U i).atWord r ∈ A)
    (he : ∀ j, j ≠ i → U j ∈ Jet.through A w.length)
    (P : MvPolynomial σ (Jet I R)) (hp : P ∈ bounded (Jet.overRing A))
    (hroot : eval U P = 0) (hs : (constantCoeff (pderiv i P)).atWord [] = 1) :
    (U i).atWord w ∈ A := by
  classical
  by_cases hw : w = []
  · rw [hw,hu]; exact A.zero_mem
  have hw' := List.length_pos_iff.mpr hw
  let V := Function.update U i (Jet.truncate (U i) (w.length - 1))
  have hV : V i = Jet.truncate (U i) (w.length-1) := Function.update_self ..
  have hVe : ∀ j, j ≠ i → U j = V j := fun j h => (Function.update_of_ne h _ _).symm
  have hVt : ∀ j, V j ∈ Jet.through A w.length := by
    intro j
    by_cases e : j = i
    · subst j
      rw [hV]
      intro r _
      simp only [Jet.truncate]
      split
      · exact hl r (by omega)
      · exact A.zero_mem
    rw [← hVe j e]
    exact he j e
  have hL : ∀ j, ∀ r : List I, r.length < w.length → (U j).atWord r = (V j).atWord r := by
    intro j r hr
    by_cases e : j = i
    · subst j
      rw [hV]
      simp [Jet.truncate,show r.length ≤ w.length-1 by omega]
    rw [hVe j e]
  have e := (delta_eval i w hw' U V hu (fun j => (hL j [] hw').symm.trans (hu j)) hL hVe P).2.1
  have ec : eval V P ∈ Jet.through A w.length :=
    eval_mem (RingHom.id _) (fun e r _ => hp e r) hVt
  have eV : (V i).atWord w = 0 := by
    rw [hV]
    simp [Jet.truncate, show ¬ w.length ≤ w.length-1 by omega]
  rw [hroot, hs, eV, Jet.at_zero, zero_sub, sub_zero, mul_one] at e
  rw [← e]
  exact A.neg_mem (ec w le_rfl)

theorem split_degree {e : σ →₀ ℕ} {j : σ} (h : j ∈ e.support) :
    Finsupp.degree e = Finsupp.degree (e - Finsupp.single j 1) + 1 := by
  have he : Finsupp.single j 1 ≤ e :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
  conv_lhs => rw [← tsub_add_cancel_of_le he]
  rw [map_add, Finsupp.degree_single]

theorem single_degree {e : σ →₀ ℕ} (h : Finsupp.degree e = 1) :
    ∃ i, e = Finsupp.single i 1 := by
  have ne : e ≠ 0 := fun hh => by simp [hh] at h
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ne
  have he : Finsupp.single i 1 ≤ e :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  rw [split_degree hi] at h
  have e0 : e - Finsupp.single i 1 = 0 :=
    (Finsupp.degree_eq_zero_iff _).mp (by omega)
  exact ⟨i, le_antisymm (tsub_eq_zero_iff_le.mp e0) he⟩

theorem coeff_box_mul_X (P : MvPolynomial σ R) (x b : σ → R) (i : σ)
    (e : σ →₀ ℕ) [DecidableEq σ] :
    AddMonoidAlgebra.coeff (P * (C (x i) + C (b i) * X i)) e =
      x i * AddMonoidAlgebra.coeff P e + b i * (if i ∈ e.support then AddMonoidAlgebra.coeff P (e - Finsupp.single i 1) else 0) := by
  rw [mul_add,mul_comm P (C _),mul_left_comm P,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    coeff_C_mul, coeff_C_mul, coeff_mul_X']

theorem box_scale (φ : R →+* S) (x b : σ → S) (d : S) (P : MvPolynomial σ R)
    (e : σ →₀ ℕ) :
    AddMonoidAlgebra.coeff (box φ x (fun i => d * b i) P) e =
      d ^ Finsupp.degree e * AddMonoidAlgebra.coeff (box φ x b P) e := by
  classical
  induction P using induction_on generalizing e with
  | C r =>
    rw [box_C, box_C, coeff_C]
    split
    · next h => simp [← h]
    · simp
  | add p q hp hq =>
    rw [map_add,map_add,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,Finsupp.add_apply,hp,hq,mul_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,box_X,box_X,coeff_box_mul_X _ x (fun j => d * b j) i,coeff_box_mul_X]
    simp only [hp]
    split
    · next h => rw [split_degree h,pow_succ]; ring
    · ring

open Filter
variable {H : Type} [Field H] {v : AbsoluteValue H ℝ}

theorem large_scale {a : H} (ha : v a < 1) (x : H) :
    ∀ᶠ n : ℕ in atTop, v (a^n * x) ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (v.pos h)) ha
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [map_mul, map_pow, ← le_div_iff₀ (v.pos h)]
  exact (pow_le_pow_of_le_one (v.nonneg _) ha.le hn).trans hm.le

theorem box_integral (hv : IsNonarchimedean v)
    (φ : R →+* H) (x b : σ → H) (P : MvPolynomial σ R)
    {a B : H} (ha0 : a ≠ 0) (ha : v a < 1)
    (hx : eval₂Hom φ x P = 0)
    (hd : ∀ i, v (B⁻¹ * (b i * eval₂Hom φ x (pderiv i P))) ≤ 1) :
    ∀ᶠ n : ℕ in atTop, C (a^n * B)⁻¹ * box φ x (fun i => a^n * b i) P ∈
      bounded (Jet.unitBall v hv) := by
  classical
  let T := box φ x b P
  have hsup : ∀ᶠ n : ℕ in atTop, ∀ e ∈ T.support,
      v (a^n * (B⁻¹ * T.coeff e)) ≤ 1 :=
    (eventually_all_finset _).mpr (fun e _ => large_scale ha _)
  filter_upwards [hsup] with n hn
  intro e
  change v (AddMonoidAlgebra.coeff _ e) ≤ 1
  rw [coeff_C_mul, box_scale]
  change v ((a^n * B)⁻¹ * ((a^n)^(Finsupp.degree e) * AddMonoidAlgebra.coeff T e)) ≤ 1
  by_cases he : e ∈ T.support
  · rcases lt_trichotomy (Finsupp.degree e) 1 with he0|he1|he2
    · have ee := (Finsupp.degree_eq_zero_iff e).mp (by omega)
      subst e
      rw [← constantCoeff_eq, show T = _ from rfl, box_ct, hx]
      simp
    · obtain ⟨i,rfl⟩ := single_degree he1
      rw [he1,pow_one, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ ha0)]
      exact (show v (B⁻¹ * AddMonoidAlgebra.coeff T (Finsupp.single i 1)) ≤ 1 from by
        change v (B⁻¹ * AddMonoidAlgebra.coeff (box φ x b P) (Finsupp.single i 1)) ≤ _
        rw [box_linear]; exact hd i)
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ Finsupp.degree e by omega)
      have hscale : (a^n * B)⁻¹ * ((a^n)^(Finsupp.degree e) * AddMonoidAlgebra.coeff T e) =
          (a^n)^k * (a^n * (B⁻¹ * AddMonoidAlgebra.coeff T e)) := by
        rw [hk,add_comm,pow_add,pow_two,mul_inv_rev]
        have hu := pow_ne_zero n ha0
        calc
          _ = ((a^n)⁻¹ * a^n) * ((a^n)^k * (a^n * (B⁻¹ * AddMonoidAlgebra.coeff T e))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hu,one_mul]
      rw [hscale,map_mul,map_pow,map_pow]
      exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀
        (pow_nonneg (v.nonneg _) _) (pow_le_one₀ (v.nonneg _) ha.le))).trans (hn e he)
  · have h0 := not_not.mp (mt mem_support_iff.mpr he)
    rw [h0]; simp

theorem eval_box_comp {A : Type} [CommRing A] (φ : R →+* S)
    (ψ : S →+* A) (x b : σ → S) (y : σ → A) (P : MvPolynomial σ R) :
    eval₂Hom ψ y (box φ x b P) =
      eval₂Hom (ψ.comp φ) (fun i => ψ (x i) + ψ (b i) * y i) P := by
  induction P using induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul,hp]; simp

theorem compose_eval (φ : R →+* S) (ψ : S →+* K) (x : σ → S) (P : MvPolynomial σ R) :
    ψ (eval₂Hom φ x P) = eval₂Hom (ψ.comp φ) (fun i => ψ (x i)) P := by
  induction P using induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp]; simp

theorem shift_identity (c j : H →+* K)
    (φ : R →+* H) (hj : j.comp φ = c.comp φ)
    (x b : σ → H) (T U : σ → K) (he : ∀ i, j (x i) = T i + c (b i) * U i)
    {B : H} (hb : B ≠ 0) (hb' : ∀ i, b i ≠ 0) (P : MvPolynomial σ R) :
    C (c B⁻¹) * box (c.comp φ) T (fun i => c (b i)) P =
      C (c B⁻¹ * j B) * eval₂Hom (C.comp j)
        (fun i => C (c (b i) * j (b i)⁻¹) * (X i - C (U i)))
        (C B⁻¹ * box φ x b P) := by
  let y := fun i => C (c (b i) * j (b i)⁻¹) * (X i - C (U i))
  have hh : eval₂Hom (C.comp j) y (box φ x b P) =
      box (c.comp φ) T (fun i => c (b i)) P := by
    rw [eval_box_comp]
    have eφ : (C.comp j : H →+* MvPolynomial σ K).comp φ =
        C.comp (c.comp φ) := by
      rw [RingHom.comp_assoc,hj]
    have eY : (fun i => (C.comp j) (x i) + (C.comp j) (b i) * y i) =
        fun i => C (T i) + C (c (b i)) * X i := by
      funext i
      have he1 : j (b i) * (c (b i) * j (b i)⁻¹) = c (b i) := by
        rw [mul_left_comm,←map_mul,mul_inv_cancel₀ (hb' i),map_one,mul_one]
      simp only [RingHom.comp_apply,y,he]
      rw [← mul_assoc,← map_mul, he1, map_add, map_mul]
      ring
    rw [eφ,eY]; rfl
  change _ = C (c B⁻¹ * j B) * eval₂Hom (C.comp j) y _
  rw [map_mul (eval₂Hom _ _), eval₂Hom_C, hh, ← mul_assoc,RingHom.comp_apply,
    ← map_mul,mul_assoc, ←map_mul,mul_inv_cancel₀ hb,map_one,mul_one]

theorem root_identity (c j : H →+* K)
    (φ : R →+* H) (hj : j.comp φ = c.comp φ)
    (x b : σ → H) (T U : σ → K) (he : ∀ i, j (x i) = T i + c (b i) * U i)
    (B : H) (P : MvPolynomial σ R) (hp : eval₂Hom φ x P = 0) :
    eval U (C (c B⁻¹) * box (c.comp φ) T (fun i => c (b i)) P) = 0 := by
  rw [map_mul]
  apply mul_eq_zero_of_right
  change eval₂Hom (RingHom.id _) U _ = 0
  rw [eval_box_comp]
  simp only [RingHom.id_comp, RingHom.id_apply, ← he, ← hj, ← compose_eval, hp, map_zero]

theorem derivative_identity (c : H →+* Jet I H)
    (φ : R →+* H) (hc : Jet.ct.comp c = RingHom.id H)
    (x b : σ → H) (T : σ → Jet I H) (he : ∀ i, Jet.ct (T i) = x i)
    (i : σ) (B : H) (P : MvPolynomial σ R)
    (hp : b i * eval₂Hom φ x (pderiv i P) = B) (hb : B ≠ 0) :
    (constantCoeff (pderiv i
      (C (c B⁻¹) * box (c.comp φ) T (fun k => c (b k)) P))).atWord [] = 1 := by
  have hc' : ∀ y, Jet.ct (c y) = y := fun y => DFunLike.congr_fun hc y
  change Jet.ct (constantCoeff _) = _
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add, box_derivative, map_mul,
    constantCoeff_C, map_mul constantCoeff, constantCoeff_C, box_ct, map_mul, map_mul,hc',hc',compose_eval,
    ← RingHom.comp_assoc, hc, RingHom.id_comp,show (fun j => Jet.ct (T j)) = x from funext he,
    hp, inv_mul_cancel₀ hb]

variable [Algebra ℚ H]
  {D : I → Derivation ℚ H H} {a : H} {c : ℝ}

theorem lifted_equation (hv : IsNonarchimedean v)
    (hc : 0 ≤ c) (hd : ∀ i x, v (D i x) ≤ c * v x)
    (ha : v a * c < 1)
    (x b : σ → H) (hb' : ∀ i, b i ≠ 0)
    (T U : σ → Jet I H)
    (he : ∀ i, Jet.J D a (x i) = T i + Jet.C (b i) * U i)
    (hT : ∀ i, T i ∈ Jet.finite) (hU : ∀ i, U i ∈ Jet.overRing (Jet.unitBall v hv))
    (hu : ∀ i, (U i).atWord [] = 0)
    (i : σ) (B : H) (P : MvPolynomial σ ℚ) (hb : B ≠ 0)
    (hp : eval₂Hom (algebraMap ℚ H) x P = 0)
    (hl : b i * eval₂Hom (algebraMap ℚ H) x (pderiv i P) = B)
    (hi : C B⁻¹ * box (algebraMap ℚ H) x b P ∈ bounded (Jet.unitBall v hv)) :
    ∃ Q : MvPolynomial σ (Jet I H), Q ∈ bounded Jet.finite ∧
      Q ∈ bounded (Jet.overRing (Jet.unitBall v hv)) ∧ eval U Q = 0 ∧
      (constantCoeff (pderiv i Q)).atWord [] = 1 := by
  let φ := algebraMap ℚ H
  let c₀ : H →+* Jet I H := Jet.C
  let j := Jet.J D a
  have hj : j.comp φ = c₀.comp φ := RingHom.ext (Jet.jet_alg D a)
  let Q := C (c₀ B⁻¹) * box (c₀.comp φ) T (fun k => c₀ (b k)) P
  have hT0 : ∀ i, Jet.ct (T i) = x i := by
    intro k
    have e := congrArg (fun y => Jet.atWord y []) (he k)
    change (T k).atWord [] = x k
    simpa [hu] using e.symm
  refine ⟨Q,?_,?_, root_identity c₀ j φ hj x b T U he B P hp,
    derivative_identity c₀ φ rfl x b T hT0 i B P hl hb⟩
  · apply (bounded Jet.finite).mul_mem (C_bounded (Jet.C_finite _))
    exact eval_mem (C.comp (c₀.comp φ))
      (fun _ => C_bounded (Jet.C_finite _))
      (fun k => (bounded Jet.finite).add_mem (C_bounded (hT k))
        ((bounded Jet.finite).mul_mem (C_bounded (Jet.C_finite _)) (X_bounded _ _)))
  · let A : Subring (Jet I H) := Jet.overRing (Jet.unitBall v hv)
    unfold Q
    rw [shift_identity c₀ j φ hj x b T U he hb hb' P]
    have hbj : c₀ B⁻¹ * j B ∈ A := by
      simpa only [inv_inv] using Jet.relative_bound hv hc hd ha B⁻¹
    apply (bounded A).mul_mem (C_bounded hbj)
    apply eval_mem
    · intro e
      apply C_bounded
      intro w
      change v ((Jet.J D a _).atWord w) ≤ 1
      apply (Jet.jet_bound D a hc hd _ w).trans
      exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀
        (mul_nonneg (v.nonneg _) hc) ha.le)).trans (hi e)
    · intro k
      exact (bounded A).mul_mem
        (C_bounded (Jet.relative_bound hv hc hd ha (b k)))
        ((bounded A).sub_mem (X_bounded _ _) (C_bounded (hU k)))

omit [Algebra ℚ H] in
theorem finite_coeff [Fintype I] (hv : IsNonarchimedean v)
    {Q : MvPolynomial σ (Jet I H)} (hf : Q ∈ bounded Jet.finite)
    (hi : Q ∈ bounded (Jet.overRing (Jet.unitBall v hv))) :
    ∃ T : Set H, T.Finite ∧ (∀ x ∈ T, v x ≤ 1) ∧
      ∀ A : Subring H, T ⊆ A → Q ∈ bounded (Jet.overRing A) := by
  let f := fun e => (AddMonoidAlgebra.coeff Q e).atWord
  refine ⟨⋃ e ∈ Q.support, Set.range (f e),
    Q.support.finite_toSet.biUnion (fun e _ => Jet.finite_values (hf e)),?_,?_⟩
  · intro x hx
    obtain ⟨e,he,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w,rfl⟩ := hx
    exact hi e w
  · intro A hA e w
    by_cases h : e ∈ Q.support
    · exact hA (Set.mem_iUnion₂.mpr ⟨e,h,w,rfl⟩)
    · have e0 := not_not.mp (mt mem_support_iff.mpr h)
      rw [e0,Jet.at_zero]
      exact A.zero_mem

end Poly
end EightStableRing
end

end

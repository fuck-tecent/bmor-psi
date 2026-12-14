import Conjectures.PlanarJacobian.DegreeWindowReduction.Exclusion9

/-!
The centered sextic on the (9,27) chart. The polynomial T below is twice
the degree-nine approximation to p^(3/2). Comparing two squares avoids
extracting a formal square root or introducing infinite series.
-/
namespace DegreeWindow

open Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

def cubic9 (a b : R) : R[X] := X^3 + (C a * X + C b)

def quad9 (a c d e : R) : R[X] := C c * X^2 + C d * X + C (e + a*c)

def line9 (c d : R) : R[X] := C (c^2) * X + C (2*c*d)

def sextic9 (a b c d e : R) : R[X] := (cubic9 a b)^2 + 2*quad9 a c d e

theorem sextic9_shape (a b c d e : R) :
    sextic9 a b c d e =
      X^6 + C (2*a)*X^4 + C (2*b)*X^3 + C (a^2+2*c)*X^2 +
      C (2*d+2*a*b)*X + C (b^2+2*a*c+2*e) := by
  simp only [sextic9, cubic9, quad9, map_add, map_mul, map_pow, map_ofNat]
  ring

theorem smallError9 (a b c d e : R) :
    cubic9 a b * line9 c d - (quad9 a c d e)^2 =
      -(C (a*c^2 + 2*c*e + d^2)*X^2) + C (b*c^2 - 2*d*e)*X +
        C (2*b*c*d - (e+a*c)^2) := by
  simp only [cubic9, line9, quad9, map_mul, map_pow, map_add, map_sub, map_ofNat]
  ring

theorem cubicDegree9 [Nontrivial R] (a b : R) : (cubic9 a b).natDegree = 3 := by
  have hl : (C a * X + C b).natDegree ≤ 1 := by compute_degree!
  rw [cubic9, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

private theorem cubicTimes9 (a b : R) (u : R[X]) (hu : u.natDegree ≤ 3) :
    (cubic9 a b*u).coeff 5 = u.coeff 2 := by
  have hl : (C a * X + C b).natDegree ≤ 1 := by compute_degree!
  have h := natDegree_mul_le_of_le hl hu
  rw [cubic9, add_mul, coeff_add, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h
    (show 1+3 < 5 by decide)), add_zero]
  exact coeff_X_pow_mul u 3 2

private theorem quadTimes9 (a c d e : R) :
    (quad9 a c d e * line9 c d).coeff 2 = 3*c^2*d := by
  rw [line9, mul_add, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_C]
  norm_num [quad9, coeff_C, coeff_X, coeff_X_pow]
  ring

private theorem cubicSquare9 (a b : R) (u : R[X]) (hu : u.natDegree ≤ 0) :
    ((cubic9 a b)^2 * u).coeff 5 = 0 := by
  let l := C a * X + C b
  have ht : (cubic9 a b)^2 = X^6 + (2*X^3 + l)*l := by
    unfold cubic9 l
    ring
  have hd : ((2*X^3 + l)*l).natDegree ≤ 4 := by unfold l; compute_degree!
  have h := natDegree_mul_le_of_le hd hu
  rw [ht, add_mul, coeff_add, coeff_X_pow_mul', ite_eq_right (by decide : ¬6 ≤ 5),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (show 4+0 < 5 by decide)), zero_add]

theorem defectIdentity9 (s f v l q : R) :
    (2*q - (2*s^3 + (6*(s*f) + 3*v))) * (2*q + (2*s^3 + (6*(s*f) + 3*v))) =
    4 * (q^2 - (s^2 + 2*f)^3 - l*(s^2 + 2*f)) -
      (s^2*(12*(s*v-f^2) - 4*l) +
       (4*(s*(f*v)) + (9*v^2 + 32*(f*(s*v-f^2)) - 8*(l*f)))) := by
  ring

section

variable [IsDomain R] [CharZero R]

theorem productZero9 (q t : R[X]) (ht : t.natDegree = 9)
    (h : ((2*q - t)*(2*q + t)).natDegree ≤ 8) : (2*q - t)*(2*q + t) = 0 := by
  by_contra hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
  have htn : t ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [ht]; decide)
  have hsub := natDegree_sub_le (2*q+t) (2*q-t)
  rw [show (2*q+t) - (2*q-t) = 2*t by ring,
    natDegree_mul (by norm_num : (2 : R[X]) ≠ 0) htn, ht, natDegree_ofNat] at hsub
  omega

private theorem cancelSquare9 (s f v l q : R[X])
    (hs : s.natDegree = 3) (hf : f.natDegree ≤ 2) (hv : v.natDegree ≤ 1)
    (hl : l.natDegree ≤ 0) (he : (s*v-f^2).natDegree ≤ 2)
    (hs5 : ∀ u : R[X], u.natDegree ≤ 0 → (s^2*u).coeff 5 = 0)
    (h : (q^2 - (s^2 + 2*f)^3 - l*(s^2 + 2*f)).natDegree ≤ 5) :
    (12*(s*v-f^2) - 4*l).natDegree ≤ 0 ∧
    (q^2 - (s^2 + 2*f)^3 - l*(s^2 + 2*f)).coeff 5 = (s*(f*v)).coeff 5 := by
  let t := 2*s^3 + (6*(s*f) + 3*v)
  let D := q^2 - (s^2 + 2*f)^3 - l*(s^2 + 2*f)
  let H := 12*(s*v-f^2) - 4*l
  let B := 9*v^2 + 32*(f*(s*v-f^2)) - 8*(l*f)
  let A := 4*(s*(f*v)) + B
  have hnum (n : ℕ) : (n : R[X]).natDegree ≤ 0 := (natDegree_natCast n).le
  have sn : s ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hs]; decide)
  have hleft : (2*s^3).natDegree = 9 := by
    rw [natDegree_mul (by norm_num : (2 : R[X]) ≠ 0) (pow_ne_zero _ sn),
      natDegree_ofNat, natDegree_pow, hs]
  have hright : (6*(s*f) + 3*v).natDegree ≤ 5 :=
    natDegree_add_le_of_le
      (natDegree_mul_le_of_le (hnum 6) (natDegree_mul_le_of_le hs.le hf))
      (natDegree_mul_le_of_le (hnum 3) hv)
  have ht : t.natDegree = 9 :=
    (natDegree_add_eq_left_of_natDegree_lt (hright.trans_lt
      (show 5 < (2*s^3).natDegree by rw [hleft]; decide))).trans hleft
  have hb : B.natDegree ≤ 4 :=
    natDegree_sub_le_of_le
      (natDegree_add_le_of_le
        (natDegree_mul_le_of_le (hnum 9) (natDegree_pow_le_of_le 2 hv))
        (natDegree_mul_le_of_le (hnum 32) (natDegree_mul_le_of_le hf he)))
      (natDegree_mul_le_of_le (hnum 8) (natDegree_mul_le_of_le hl hf))
  have ha : A.natDegree ≤ 6 :=
    natDegree_add_le_of_le (natDegree_mul_le_of_le (hnum 4)
      (natDegree_mul_le_of_le hs.le (natDegree_mul_le_of_le hf hv))) hb
  have hh : H.natDegree ≤ 2 := natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (hnum 12) he) (natDegree_mul_le_of_le (hnum 4) hl)
  have hd : (4*D).natDegree ≤ 5 := natDegree_mul_le_of_le (hnum 4) h
  have hid : (2*q-t)*(2*q+t) = 4*D - (s^2*H + A) := defectIdentity9 s f v l q
  have hz : (2*q-t)*(2*q+t) = 0 := by
    apply productZero9 q t ht
    rw [hid]
    exact natDegree_sub_le_of_le hd (natDegree_add_le_of_le
      (natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 hs.le) hh) ha)
  have main := sub_eq_zero.mp (hid.symm.trans hz)
  have hconst : H.natDegree ≤ 0 := by
    by_contra! hpos
    have hn : H ≠ 0 := ne_zero_of_natDegree_gt hpos
    have bound : (s^2*H).natDegree ≤ 6 := by
      rw [eq_sub_of_add_eq main.symm]
      exact natDegree_sub_le_of_le hd ha
    rw [natDegree_mul (pow_ne_zero _ sn) hn, natDegree_pow, hs] at bound
    omega
  refine ⟨hconst, ?_⟩
  have hcoeff := congrArg (fun p : R[X] => p.coeff 5) main
  change (4*D).coeff 5 = (s^2*H + (4*(s*(f*v)) + B)).coeff 5 at hcoeff
  rw [coeff_ofNat_mul, coeff_add, coeff_add, coeff_ofNat_mul,
    coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by decide : 4 < 5)), add_zero] at hcoeff
  rw [hs5 H hconst, zero_add] at hcoeff
  exact mul_left_cancel₀ (by norm_num : (4 : R) ≠ 0) hcoeff

private theorem smallTerms9 (a b c d e l : R)
    (h : (12*(cubic9 a b*line9 c d - (quad9 a c d e)^2) -
      4*C l).natDegree ≤ 0) :
    a*c^2 + 2*c*e + d^2 = 0 ∧ b*c^2 - 2*d*e = 0 := by
  rw [smallError9] at h
  have h2 := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 2))
  have h1 := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 0 < 1))
  simp only [coeff_sub, coeff_ofNat_mul, coeff_add, coeff_neg, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_C] at h2 h1
  norm_num at h2 h1
  constructor
  · linear_combination -h2
  · linear_combination h1

/-- Finite extraction of all three scalar constraints, including the
coefficient left over from the right face. -/
theorem centeredEquations9 (a b c d e l : R) (q : R[X])
    (h : (q^2 - (sextic9 a b c d e)^3 - C l*sextic9 a b c d e).natDegree ≤ 5) :
    a*c^2 + 2*c*e + d^2 = 0 ∧ b*c^2 - 2*d*e = 0 ∧
    (q^2 - (sextic9 a b c d e)^3 - C l*sextic9 a b c d e).coeff 5 =
      -3*(4*a*d*e + 4*b*c*e + 2*b*d^2 - c^2*d) := by
  have hf : (quad9 a c d e).natDegree ≤ 2 := by unfold quad9; compute_degree!
  have hv : (line9 c d).natDegree ≤ 1 := by unfold line9; compute_degree!
  have he : (cubic9 a b*line9 c d - (quad9 a c d e)^2).natDegree ≤ 2 := by
    rw [smallError9]
    compute_degree!
  obtain ⟨ht, hw⟩ := cancelSquare9 (cubic9 a b) (quad9 a c d e) (line9 c d) (C l) q
    (cubicDegree9 a b) hf hv (natDegree_C l).le he (cubicSquare9 a b) h
  obtain ⟨h8,h7⟩ := smallTerms9 a b c d e l ht
  rw [cubicTimes9 a b _ (natDegree_mul_le_of_le hf hv), quadTimes9] at hw
  refine ⟨h8, h7, ?_⟩
  unfold sextic9
  rw [hw]
  linear_combination 6*b*h8 - 6*a*h7

end

theorem excludeCentered9 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {u : k} (hu : u ≠ 0) (a b c d e l : k[X]) (q : Polynomial k[X])
    (ha : a.natDegree ≤ 35) (hb : b.natDegree ≤ 53) (ha0 : X^26 ∣ a) (hb0 : X^39 ∣ b)
    (h : (q^2 - (sextic9 a b c d e)^3 - C l*sextic9 a b c d e).natDegree ≤ 5)
    (hw : (q^2 - (sextic9 a b c d e)^3 - C l*sextic9 a b c d e).coeff 5 = rightDefect9 u) :
    False := by
  obtain ⟨h8,h7,h5⟩ := centeredEquations9 a b c d e l q h
  exact exclude9 hu a b c d e ha hb ha0 hb0 h8 h7 (hw.symm.trans h5)

end
end DegreeWindow

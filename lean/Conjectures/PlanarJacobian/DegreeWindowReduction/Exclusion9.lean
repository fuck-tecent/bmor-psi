import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite elimination for the right face of the (9,27) chart.
The variables a,b,c,d,e parametrize the five lower terms of a centered
monic sextic. The indices 8, 7 and 5 refer to its cubic defect.
-/

namespace DegreeWindow

open Polynomial
noncomputable section

theorem eliminate9 {R : Type*} [CommRing R] (a b c d e w : R)
    (h8 : a*c^2 + 2*c*e + d^2 = 0)
    (h7 : b*c^2 - 2*d*e = 0)
    (h5 : w = -3*(4*a*d*e + 4*b*c*e + 2*b*d^2 - c^2*d)) :
    w^3 = -(9*a*c^6*w + 27*b*c^9) := by
  have hw : w = 3*c^2*d := by
    linear_combination h5 + 6*a*h7 - 6*b*h8
  have hd : d^3 + a*c^2*d + b*c^3 = 0 := by
    linear_combination d*h8 + c*h7
  rw [hw]
  linear_combination 27*c^6*hd

section

variable {k : Type*} [Field k]

private theorem ordPow9 (x : k) {p : k[X]} (hp : p ≠ 0) (n : ℕ) :
    (p^n).rootMultiplicity x = n * p.rootMultiplicity x := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero, IsRoot]
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

private theorem ordBound9 (x : k) {a b c w : k[X]} (hw : w ≠ 0)
    (h : w^3 = -(9*a*c^6*w + 27*b*c^9))
    {i j : ℕ} (ha : (X - C x)^i ∣ a) (hb : (X - C x)^j ∣ b) :
    min (i + c.rootMultiplicity x * 6 + w.rootMultiplicity x)
        (j + c.rootMultiplicity x * 9) ≤ 3 * w.rootMultiplicity x := by
  rw [← ordPow9 x hw 3, le_rootMultiplicity_iff (pow_ne_zero 3 hw), h, dvd_neg]
  apply dvd_add
  · refine (pow_dvd_pow _ (min_le_left _ _)).trans ?_
    rw [pow_add, pow_add, pow_mul]
    exact mul_dvd_mul
      (mul_dvd_mul (dvd_mul_of_dvd_right ha 9)
        (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd c x) 6))
      (pow_rootMultiplicity_dvd w x)
  · refine (pow_dvd_pow _ (min_le_right _ _)).trans ?_
    rw [pow_add, pow_mul]
    exact mul_dvd_mul (dvd_mul_of_dvd_right hb 27)
      (pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd c x) 9)

private theorem degBound9 [IsAlgClosed k] {a b c w : k[X]}
    (hw : w ≠ 0) (h : w^3 = -(9*a*c^6*w + 27*b*c^9))
    (ha : X^26 ∣ a) (hb : X^39 ∣ b)
    (h0 : w.rootMultiplicity 0 ≤ 169)
    (hm : w.rootMultiplicity (-1) ≤ 22)
    (hs : ∀ x : k, x ≠ 0 → x ≠ -1 → w.rootMultiplicity x ≤ 1) :
    c.natDegree ≤ 59 := by
  classical
  have hroots : c.roots ≤ Multiset.replicate 52 (0 : k) + Multiset.replicate 7 (-1 : k) := by
    apply Multiset.le_iff_count.mpr
    intro x
    rw [count_roots, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx : x = 0
    · subst x
      have hh := ordBound9 (0 : k) hw h (i := 26) (j := 39)
        (by simpa using ha) (by simpa using hb)
      rw [ite_eq_left (Eq.refl (0 : k))]
      omega
    have hh := ordBound9 x hw h (i := 0) (j := 0) (by simp) (by simp)
    by_cases hy : x = -1
    · subst x
      rw [ite_eq_left (Eq.refl (-1 : k))]
      omega
    have := hs x hx hy
    omega
  have hcard := Multiset.card_le_card hroots
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
      ← (IsAlgClosed.splits c).natDegree_eq_card_roots] at hcard
  exact hcard

private theorem degreeConflict9 {a b c w : k[X]}
    (ha : a.natDegree ≤ 35) (hb : b.natDegree ≤ 53)
    (hc : c.natDegree ≤ 59) (hw : w.natDegree = 195)
    (h : w^3 = -(9*a*c^6*w + 27*b*c^9)) : False := by
  have h9 : (9 : k[X]).natDegree ≤ 0 := by simp
  have h27 : (27 : k[X]).natDegree ≤ 0 := by simp
  have hfirst := natDegree_mul_le_of_le
    (natDegree_mul_le_of_le
      (natDegree_mul_le_of_le h9 ha) (natDegree_pow_le_of_le 6 hc)) hw.le
  have hsecond := natDegree_mul_le_of_le
    (natDegree_mul_le_of_le h27 hb) (natDegree_pow_le_of_le 9 hc)
  have hh := congrArg natDegree h
  rw [natDegree_pow, hw, natDegree_neg] at hh
  have := natDegree_add_le_of_le hfirst hsecond
  omega

def quartic9 (k : Type*) [Field k] : k[X] :=
  35 - 42*X + 54*X^2 - 81*X^3 + 243*X^4

theorem quarticBezout9 :
    (12*X + 13)*quartic9 k - 3*X*(X+1)*derivative (quartic9 k) = 455 := by
  unfold quartic9
  norm_num [derivative_mul, derivative_X_pow, map_ofNat]
  ring

variable [CharZero k]

private theorem quarticDegree9 : (quartic9 k).natDegree = 4 := by
  unfold quartic9
  compute_degree!

private theorem quarticNonzero9 : quartic9 k ≠ 0 :=
  ne_zero_of_natDegree_gt (n := 0) (by rw [quarticDegree9]; decide)

private theorem quarticSimple9 (x : k) : (quartic9 k).rootMultiplicity x ≤ 1 := by
  by_contra! h
  obtain ⟨h1,h2⟩ := (one_lt_rootMultiplicity_iff_isRoot quarticNonzero9).mp h
  change (quartic9 k).eval x = 0 at h1
  change (derivative (quartic9 k)).eval x = 0 at h2
  have hx := congrArg (Polynomial.eval x) (quarticBezout9 (k := k))
  norm_num [h1,h2] at hx

def rightDefect9 (u : k) : k[X] :=
  C u * (((X-C (0 : k))^169 * (X-C (-1 : k))^22) * quartic9 k)

private theorem rightDegree9 {u : k} (hu : u ≠ 0) : (rightDefect9 u).natDegree = 195 := by
  have ha := pow_ne_zero 169 (X_sub_C_ne_zero (0 : k))
  have hb := pow_ne_zero 22 (X_sub_C_ne_zero (-1 : k))
  rw [rightDefect9, natDegree_C_mul hu, natDegree_mul (mul_ne_zero ha hb) quarticNonzero9,
      natDegree_mul ha hb, natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C,
      quarticDegree9]

private theorem rightOrder9 [DecidableEq k] {u : k} (hu : u ≠ 0) (x : k) :
    (rightDefect9 u).rootMultiplicity x =
      169 * (if x = 0 then 1 else 0) + 22 * (if x = -1 then 1 else 0) +
      (quartic9 k).rootMultiplicity x := by
  have ha := pow_ne_zero 169 (X_sub_C_ne_zero (0 : k))
  have hb := pow_ne_zero 22 (X_sub_C_ne_zero (-1 : k))
  rw [rightDefect9, rootMultiplicity_C_mul hu,
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero ha hb) quarticNonzero9),
      rootMultiplicity_mul (mul_ne_zero ha hb), ordPow9 x (X_sub_C_ne_zero (0 : k)),
      ordPow9 x (X_sub_C_ne_zero (-1 : k)), rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]

/-- The centered (9,27) coefficient system has no solution. -/
theorem exclude9 [IsAlgClosed k] {u : k} (hu : u ≠ 0) (a b c d e : k[X])
    (ha : a.natDegree ≤ 35) (hb : b.natDegree ≤ 53)
    (ha0 : X^26 ∣ a) (hb0 : X^39 ∣ b)
    (h8 : a*c^2 + 2*c*e + d^2 = 0)
    (h7 : b*c^2 - 2*d*e = 0)
    (h5 : rightDefect9 u = -3*(4*a*d*e + 4*b*c*e + 2*b*d^2 - c^2*d)) : False := by
  classical
  have h := eliminate9 a b c d e _ h8 h7 h5
  have hw := rightDegree9 hu
  have hw0 : rightDefect9 u ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hw]; decide)
  refine degreeConflict9 ha hb (degBound9 hw0 h ha0 hb0 ?_ ?_ ?_) hw h
  · have hn : ¬(quartic9 k).IsRoot 0 := by norm_num [IsRoot, quartic9]
    rw [rightOrder9 hu, rootMultiplicity_eq_zero hn]
    norm_num
  · have hn : ¬(quartic9 k).IsRoot (-1) := by norm_num [IsRoot, quartic9]
    rw [rightOrder9 hu, rootMultiplicity_eq_zero hn]
    norm_num
  · intro x h0 hm
    rw [rightOrder9 hu, ite_eq_right h0, ite_eq_right hm, mul_zero, mul_zero, zero_add, zero_add]
    exact quarticSimple9 x

end

end

end DegreeWindow

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Twin prime polynomials over the binary field

For each odd r ≥ 3 the construction gives a pair of degree 2(2^r - 1).
Start from a primitive polynomial h of degree r. Reversal permits us
to require h'(1) = 1. Split h as a² + X b² + (X+1)a + (X+1)².

Write σ(z) = z⁴ and H(z) = a(σ)z + (b(σ)z)². For a root y of the
norm polynomial, z = y+1 is nonzero and H(z)/(z⁴+z) is a primitive
cube root of unity. Eliminating this scalar gives h(σ)z = 0. The
primitive order forces a full σ-orbit, and the scalar excludes every
odd degree over the binary field.

The norm has the special form F = D² + X D + X³. The final substitution
u = X²+X factors F(u) as (D(u)+Xu)(D(u)+Xu+u). Neither factor can
contain a nonconstant divisor of degree below the degree of F.
-/

section

open Polynomial IntermediateField
namespace Twin

private theorem derivative_reverse_eval_one (f : Polynomial (ZMod 2)) :
    f.reverse.derivative.eval 1 + f.derivative.eval 1 = (f.natDegree : (ZMod 2)) * f.eval 1 := by
  let N := f.natDegree
  refine induction_with_natDegree_le (fun p : Polynomial (ZMod 2) =>
    (reflect N p).derivative.eval 1 + p.derivative.eval 1 = (N : (ZMod 2)) * p.eval 1) N
    ?_ ?_ ?_ f le_rfl
  · simp
  · intro n c _ hn
    simp only [reflect_C_mul_X_pow, revAt_le hn, derivative_C_mul_X_pow, eval_mul, eval_C,
      eval_pow, eval_X, one_pow, mul_one, Nat.cast_sub hn]
    ring
  · intro p q _ _ hp hq
    simp only [reflect_add, map_add, eval_add, mul_add, ← hp, ← hq]
    ring

private theorem gen_deg {E : Type} [Field E] [Algebra (ZMod 2) E] [Finite E]
    [FiniteDimensional (ZMod 2) E] {a : Eˣ} (ha : ∀ b : Eˣ, b ∈ Subgroup.zpowers a) :
    (minpoly (ZMod 2) (a : E)).natDegree = Module.finrank (ZMod 2) E := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) (a : E)).mp
  rw [eq_top_iff]
  rintro y -
  by_cases hy : y = 0
  · rw [hy]
    exact zero_mem _
  obtain ⟨n, hn⟩ := Set.mem_range.mp (ha (Units.mk0 y hy))
  rw [show y = (a : E) ^ n by norm_cast; rw [hn, Units.val_mk0]]
  exact zpow_mem (mem_adjoin_simple_self (ZMod 2) (E := E) ↑a) n

private theorem binary_one {v : (ZMod 2)} (hv : v ≠ 0) : v = 1 :=
  (show ∀ t : (ZMod 2), t ≠ 0 → t = 1 by decide) v hv

theorem binary_eval {p : Polynomial (ZMod 2)} (hi : Irreducible p) (hr : 3 ≤ p.natDegree)
    (c : (ZMod 2)) : p.eval c = 1 :=
  binary_one (hi.not_isRoot_of_natDegree_ne_one (by omega) (x := c))

private theorem bound_order {E : Type} [Field E] [Algebra (ZMod 2) E] {a : Eˣ}
    {p : Polynomial (ZMod 2)} (hi : Irreducible p) (ha : aeval (a : E) p = 0)
    (ho : orderOf a = 2^p.natDegree-1) :
    ∀ m : ℕ, 0 < m → p ∣ X^m - 1 → 2^p.natDegree - 1 ≤ m := by
  intro m hm hd
  have hz := (hi.dvd_iff_aeval_eq_zero ha).mpr hd
  rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hz
  rw [← ho, ← orderOf_units]
  exact Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one hz)

/-- For odd dimension the two reciprocal primitive polynomials have
complementary derivatives at one. -/
theorem primitive (r : ℕ) (hr : 3 ≤ r) (ho : Odd r) :
    ∃ h : Polynomial (ZMod 2), Irreducible h ∧ h.natDegree = r ∧ h.eval 1 = 1 ∧
      h.derivative.eval 1 = 1 ∧ ∀ m : ℕ, 0 < m → h ∣ X^m - 1 → 2^h.natDegree - 1 ≤ m := by
  let E := GaloisField 2 r
  have hr0 : r ≠ 0 := by omega
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hcard : orderOf a = 2^r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha, Nat.card_units, GaloisField.card 2 r hr0]
  have hdim : Module.finrank (ZMod 2) E = r := GaloisField.finrank 2 hr0
  let p := minpoly (ZMod 2) (a : E)
  have hp : Irreducible p := minpoly.irreducible (IsIntegral.of_finite (ZMod 2) (a : E))
  have hd : p.natDegree = r := (gen_deg ha).trans hdim
  have h1 : p.eval 1 = 1 := binary_eval hp (by omega) 1
  have ha0 : aeval (a : E) p = 0 := minpoly.aeval (ZMod 2) _
  by_cases hder : p.derivative.eval 1 = 0
  · have hainv : ∀ b : Eˣ, b ∈ Subgroup.zpowers a⁻¹ := by
      intro b
      rw [Subgroup.zpowers_inv]
      exact ha b
    have hpair : aeval (↑(a⁻¹) : E) p.reverse = 0 := by
      let _ : Invertible (a : E) := invertibleOfNonzero (Units.ne_zero a)
      have h := (eval₂_reverse_eq_zero_iff (algebraMap (ZMod 2) E) (a : E) p).mpr ha0
      simpa only [aeval_def, invOf_eq_inv, Units.val_inv_eq_inv_val] using h
    have hdeg : (minpoly (ZMod 2) (↑(a⁻¹) : E)).natDegree = r := (gen_deg hainv).trans hdim
    have hdiv := minpoly.dvd (ZMod 2) (↑(a⁻¹) : E) hpair
    have hnz : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp.ne_zero
    have hd' : p.reverse.natDegree = r :=
      le_antisymm (p.reverse_natDegree_le.trans_eq hd)
        (hdeg ▸ natDegree_le_of_dvd hdiv hnz)
    have hrev : Irreducible p.reverse :=
      (associated_of_dvd_of_natDegree_le hdiv hnz (hd'.trans hdeg.symm).le).irreducible_iff.mp
        (minpoly.irreducible (IsIntegral.of_finite (ZMod 2) _))
    refine ⟨p.reverse, hrev, hd', binary_eval hrev (by omega) 1, ?_,
      bound_order hrev hpair (by rw [hd', orderOf_inv, hcard])⟩
    have hcast : (r : (ZMod 2)) = 1 := by
      obtain ⟨k, he⟩ := ho
      rw [he, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_two,
        show (2 : (ZMod 2)) = 0 from rfl, zero_mul, zero_add]
    simpa only [hder, add_zero, hd, h1, mul_one, hcast] using derivative_reverse_eval_one p
  · exact ⟨p, hp, hd, h1, binary_one hder, bound_order hp ha0 (hd.symm ▸ hcard)⟩

end Twin

end

section

open Polynomial

namespace Twin

private theorem split_char : (2 : (ZMod 2)[X]) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2 : ZMod 2) = 0 by decide)

private theorem split_sq (x : ZMod 2) : x ^ 2 = x := by
  exact (show ∀ t : ZMod 2, t ^ 2 = t by decide) x

private theorem split_monic {p : (ZMod 2)[X]} (hp : 0 < p.natDegree) : p.Monic := by
  exact (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) p.leadingCoeff
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))

private noncomputable def quad (a b : (ZMod 2)[X]) := a ^ 2 + X * b ^ 2 + (X+1) * a

private theorem quad_add (a b c d : (ZMod 2)[X]) :
    quad (a+c) (b+d) = quad a b + quad c d := by
  calc
    _ = quad a b + quad c d + 2 * (a*c + X * b*d) := by unfold quad; ring
    _ = _ := by rw [split_char, zero_mul, add_zero]

private theorem quad_deriv (a b : (ZMod 2)[X]) :
    (quad a b).eval 1 = (quad a b).derivative.eval 1 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [quad, derivative_pow, show (2 : ZMod 2) = 0 by decide, h2, add_comm]

private theorem quad_top {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b : (ZMod 2)[X], (quad a b).natDegree = n ∧ (quad a b).eval 0 = 0 ∧
      2*a.natDegree ≤ n ∧ 2*b.natDegree+1 ≤ n := by
  let m := n / 2
  have hm : m ≠ 0 := by omega
  by_cases he : n = 2*m
  · refine ⟨X^m, 0, ?_, ?_, ?_, ?_⟩
    · simp only [quad, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      have ht : ((X^m)^2 : (ZMod 2)[X]).natDegree = n := by
        rw [natDegree_pow, natDegree_X_pow]
        omega
      rw [natDegree_add_eq_left_of_natDegree_lt, ht]
      rw [ht]
      have := natDegree_mul_le (p := (X+1 : (ZMod 2)[X])) (q := X^m)
      simp only [natDegree_add_one, natDegree_X, natDegree_X_pow] at this
      omega
    · simp [quad, zero_pow hm]
    · rw [natDegree_X_pow]; omega
    · rw [natDegree_zero]; omega
  · refine ⟨0, X^m, ?_, ?_, ?_, ?_⟩
    · simp only [quad, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, add_zero]
      rw [natDegree_X_mul (by simp), natDegree_pow, natDegree_X_pow]
      omega
    · simp [quad]
    · rw [natDegree_zero]; omega
    · rw [natDegree_X_pow]; omega

private theorem split_aux (m : ℕ) (h : (ZMod 2)[X]) (hr : h.natDegree ≤ m+2)
    (h0 : h.eval 0 = 1) (hd : h.eval 1 = h.derivative.eval 1) :
    ∃ a b : (ZMod 2)[X], h = quad a b + (X+1)^2 ∧
      2*a.natDegree ≤ m+2 ∧ 2*b.natDegree+1 ≤ m+2 := by
  induction m generalizing h with
  | zero =>
    have hh : h = C (h.coeff 0) + C (h.coeff 1) * X + C (h.coeff 2) * X^2 := by
      simpa [Finset.sum_range_succ] using
        (h.as_sum_range_C_mul_X_pow' (show h.natDegree < 3 from by omega))
    rw [hh] at h0 hd
    simp at h0
    simp [h0, derivative_sq, show (2 : ZMod 2) = 0 by decide] at hd
    have hc : h.coeff 2 = 1 := by
      apply (show ∀ x y : ZMod 2, 1 + x + y = x → y = 1 by decide) (h.coeff 1)
      exact hd
    refine ⟨0, C (h.coeff 1), ?_, by simp, by simp⟩
    conv_lhs => rw [hh, hc, h0]
    have hs : C (h.coeff 1) ^ 2 = C (h.coeff 1) := by rw [← map_pow, split_sq]
    unfold quad
    rw [hs, add_sq X (1 : (ZMod 2)[X]), split_char, map_one]
    ring
  | succ m ih =>
    by_cases hlow : h.natDegree ≤ m+2
    · obtain ⟨a,b,hab,ha,hb⟩ := ih h hlow h0 hd
      exact ⟨a,b,hab,by omega,by omega⟩
    obtain ⟨c,d,hdeg,hev,hc,hd'⟩ := quad_top (n := m+3) (by omega)
    have ht : (h - quad c d).natDegree < m+3 := by
      apply IsMonicOfDegree.natDegree_sub_lt (by omega)
      · exact ⟨by omega, split_monic (by omega)⟩
      · exact ⟨hdeg, split_monic (by omega)⟩
    obtain ⟨a,b,hab,ha,hb⟩ := ih (h - quad c d) (by omega)
      (by rw [eval_sub, h0, hev, sub_zero])
      (by rw [map_sub, eval_sub, eval_sub, hd, quad_deriv])
    refine ⟨a+c, b+d, ?_, ?_, ?_⟩
    · rw [quad_add, add_right_comm, ← hab, sub_add_cancel]
    · have := natDegree_add_le a c
      omega
    · have := natDegree_add_le b d
      omega

theorem split_poly (h : Polynomial (ZMod 2)) (hr : 3 ≤ h.natDegree)
    (h0 : h.eval 0 = 1) (h1 : h.eval 1 = 1) (hd : h.derivative.eval 1 = 1) :
    ∃ a b : Polynomial (ZMod 2), h = a^2 + X*b^2 + (X+1)*a + (X+1)^2 ∧
      2*a.natDegree ≤ h.natDegree ∧ 2*b.natDegree + 1 ≤ h.natDegree := by
  have ht := split_aux (h.natDegree-2) h (by omega) h0 (h1.trans hd.symm)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ h.natDegree)] at ht
  exact ht

end Twin

end

section

namespace Twin
open Polynomial

noncomputable def lin2 (p : Polynomial (ZMod 2)) (z : (AlgebraicClosure (ZMod 2))) : (AlgebraicClosure (ZMod 2)) :=
  p.sum (fun i a => algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) a * z ^ (4 ^ i))

theorem lin2_monomial (i : ℕ) (a : (ZMod 2)) (z : (AlgebraicClosure (ZMod 2))) :
    lin2 (monomial i a) z = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) a * z ^ (4 ^ i) := by
  exact sum_monomial_index a _ (by simp)

theorem lin2_add (p q : Polynomial (ZMod 2)) (z : (AlgebraicClosure (ZMod 2))) :
    lin2 (p + q) z = lin2 p z + lin2 q z := by
  unfold lin2
  exact sum_add_index _ _ _ (by simp) (by simp [add_mul])

theorem lin2_sub (p q : Polynomial (ZMod 2)) (z : (AlgebraicClosure (ZMod 2))) :
    lin2 (p - q) z = lin2 p z - lin2 q z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← lin2_add, sub_add_cancel]

theorem lin2_X_pow (m : ℕ) (z : (AlgebraicClosure (ZMod 2))) : lin2 (X ^ m) z = z ^ (4 ^ m) := by
  rw [← monomial_one_right_eq_X_pow, lin2_monomial, map_one, one_mul]

theorem lin2_X (z : (AlgebraicClosure (ZMod 2))) : lin2 X z = z ^ 4 := by
  simpa using lin2_X_pow 1 z

theorem lin2_one (z : (AlgebraicClosure (ZMod 2))) : lin2 1 z = z := by
  simpa using lin2_X_pow 0 z

theorem lin2_zero (p : Polynomial (ZMod 2)) : lin2 p 0 = 0 := by
  unfold lin2
  rw [Polynomial.sum_def]
  apply Finset.sum_eq_zero
  intro i _
  rw [zero_pow (by positivity), mul_zero]

theorem lin2_add_right (p : Polynomial (ZMod 2)) (z w : (AlgebraicClosure (ZMod 2))) :
    lin2 p (z + w) = lin2 p z + lin2 p w := by
  have hp (i : ℕ) : (z + w) ^ (4 ^ i) = z ^ (4 ^ i) + w ^ (4 ^ i) := by
    rw [show 4 ^ i = (2 : ℕ) ^ (2 * i) by rw [pow_mul]; norm_num]
    exact add_pow_char_pow z w 2 (2 * i)
  simp only [lin2, Polynomial.sum_def, hp, mul_add, Finset.sum_add_distrib]

theorem lin2_smul (p : Polynomial (ZMod 2)) (w x : (AlgebraicClosure (ZMod 2))) (hw : w ^ 4 = w) :
    lin2 p (w * x) = w * lin2 p x := by
  have h (i : ℕ) : w ^ (4 ^ i) = w := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hw]
  simp only [lin2, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, h, mul_left_comm]

theorem lin2_mul (p q : Polynomial (ZMod 2)) (z : (AlgebraicClosure (ZMod 2))) :
    lin2 (p * q) z = lin2 p (lin2 q z) := by
  induction p using Polynomial.induction_on' with
  | add p p' ih ih' => rw [add_mul, lin2_add, ih, ih', lin2_add]
  | monomial i a =>
    induction q using Polynomial.induction_on' with
    | add q q' ih ih' => rw [mul_add, lin2_add, ih, ih', lin2_add, lin2_add_right]
    | monomial j b =>
      have hb : (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) b) ^ ((4 : ℕ) ^ i) = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) b := by
        have h01 : b = 0 ∨ b = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b
        rcases h01 with rfl | rfl
        · rw [map_zero, zero_pow (by positivity)]
        · rw [map_one, one_pow]
      rw [monomial_mul_monomial, lin2_monomial, lin2_monomial, lin2_monomial,
          map_mul, mul_pow, hb, ← pow_mul, pow_add, Nat.mul_comm (4 ^ i), mul_assoc]

theorem lin2_dvd_of_zero {h p : Polynomial (ZMod 2)} (hi : Irreducible h) {z : (AlgebraicClosure (ZMod 2))}
    (hz : z ≠ 0) (hh : lin2 h z = 0) (hp : lin2 p z = 0) : h ∣ p := by
  by_contra hnd
  obtain ⟨u, v, huv⟩ := hi.coprime_iff_not_dvd.mpr hnd
  have he := congrArg (fun q => lin2 q z) huv
  change lin2 (u * h + v * p) z = lin2 1 z at he
  rw [lin2_add, lin2_one, lin2_mul, lin2_mul, hh, hp, lin2_zero, lin2_zero, zero_add] at he
  exact hz he.symm

theorem degree_of_orbit {h : Polynomial (ZMod 2)} (hi : Irreducible h)
    (ho : ∀ m : ℕ, 0 < m → h ∣ X ^ m - 1 → 2 ^ h.natDegree - 1 ≤ m)
    {z : (AlgebraicClosure (ZMod 2))} (hz : z ≠ 0) (hz2 : lin2 h z = 0)
    (hd : ∀ m : ℕ, Odd m → z ^ (2 ^ m) ≠ z) :
    2 * (2 ^ h.natDegree - 1) ≤ (minpoly (ZMod 2) z).natDegree := by
  have hir := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := (ZMod 2)) z)
  have hp := hir.natDegree_pos
  have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hfix : z ^ (2 ^ (minpoly (ZMod 2) z).natDegree) = z := by
    obtain ⟨v, hv⟩ := hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    have he := congrArg (aeval z) hv
    rw [map_sub, map_pow, aeval_X, map_mul, minpoly.aeval, zero_mul, hcard] at he
    exact sub_eq_zero.mp he
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp
      (show ¬ Odd (minpoly (ZMod 2) z).natDegree from fun he => hd _ he hfix)
  have hm0 : 0 < m := by omega
  have hfixm : z ^ (4 ^ m) = z := by
    rw [hm, ← two_mul, pow_mul] at hfix
    exact hfix
  have hdvd : h ∣ X ^ m - 1 := by
    apply lin2_dvd_of_zero hi hz hz2
    rw [lin2_sub, lin2_X_pow, lin2_one, hfixm, sub_self]
  have := ho m hm0 hdvd
  omega

end Twin

end

section

namespace Twin
open Polynomial

noncomputable def H (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) : (AlgebraicClosure (ZMod 2)) :=
  lin2 a z + (lin2 b z)^2

private lemma fourth_stable {z : (AlgebraicClosure (ZMod 2))} (hz : z^4 = z) (n : ℕ) : z ^ (4 ^ n) = z := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, hz]

private lemma lin2_fourth {z : (AlgebraicClosure (ZMod 2))} (hz : z^4 = z) (p : (ZMod 2)[X]) :
    lin2 p z = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) (p.eval 1) * z := by
  induction p using Polynomial.induction_on' with
  | add f g ih jh => rw [lin2_add, ih, jh, eval_add, map_add, add_mul]
  | monomial i a => simp [lin2_monomial, fourth_stable hz]

theorem lin2_sqr (p : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) : lin2 p (z^2) = (lin2 p z)^2 := by
  induction p using Polynomial.induction_on' with
  | add a b ih jh => rw [lin2_add, lin2_add, ih, jh, add_pow_char _ _ 2]
  | monomial i a =>
    have ha : a ^ 2 = a := (by decide : ∀ c : ZMod 2, c ^ 2 = c) a
    rw [lin2_monomial, lin2_monomial, mul_pow, ← map_pow, ha, ← pow_mul, ← pow_mul,
      Nat.mul_comm 2]

private lemma lin2_frob (p : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) (m : ℕ) :
    lin2 p (z ^ (2 ^ m)) = (lin2 p z) ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, pow_mul, lin2_sqr, ih]

private lemma H_frob (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) (m : ℕ) :
    H a b (z ^ (2 ^ m)) = (H a b z) ^ (2 ^ m) := by
  rw [H, H, add_pow_char_pow _ _ 2, lin2_frob, lin2_frob,
      ← pow_mul, ← pow_mul, Nat.mul_comm 2]

private lemma H_fourth_ne (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) (hz : z ≠ 0)
    (hone : a.eval 1 + b.eval 1 = 1)
    (hc : H a b z ^ 2 + H a b z * (z^4 + z) + (z^4 + z)^2 = 0) : z^4 + z ≠ 0 := by
  intro he
  have hfix : z ^ 4 = z := by
    have h := eq_neg_of_add_eq_zero_left he
    simpa [CharTwo.neg_eq] using h
  rw [he, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, add_zero] at hc
  have h0 := sq_eq_zero_iff.mp hc
  rw [H, lin2_fourth hfix, lin2_fourth hfix] at h0
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (a.eval 1) with h|h
  · rw [h, zero_add] at hone
    simp [h, hone, hz] at h0
  · rw [h, add_eq_left] at hone
    simp [h, hone, hz] at h0

private lemma H_comp (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) :
    H a b (H a b z) = lin2 (a^2 + X * b^2) z := by
  simp only [H, lin2_add_right, lin2_sqr, add_pow_char _ _ 2,
    lin2_add, sq a, sq b, lin2_mul, lin2_X]
  have hc : lin2 a (lin2 b z) = lin2 b (lin2 a z) := by
    rw [← lin2_mul, ← lin2_mul, mul_comm]
  rw [hc]
  have hc' (x y u : (AlgebraicClosure (ZMod 2))) : x + y + (y + u) = x + u := by
    rw [← add_assoc, add_assoc x, CharTwo.add_self_eq_zero, add_zero]
  rw [hc']
  ring

private lemma H_comm (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) (d : (ZMod 2)[X]) :
    H a b (lin2 d z) = lin2 d (H a b z) := by
  rw [H, H, lin2_add_right, lin2_sqr, ← lin2_mul, ← lin2_mul,
    ← lin2_mul, ← lin2_mul, mul_comm d a, mul_comm d b]

private lemma ore_aux {c x y t : (AlgebraicClosure (ZMod 2))} (hw : c^2 = c + 1) (h : x+y = c*t) :
    c*x + c^2*y = x + t := by
  calc
    _ = x + (c + 1)*(x+y) := by
      rw [hw]
      have ha : x + (c + 1)*(x+y) = (c*x + (c+1)*y) + (x+x) := by ring
      rw [ha, CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by
      have h1 : (c + 1) * c = 1 := by
        rw [add_mul, one_mul, ← sq, hw, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      rw [h, ← mul_assoc, h1, one_mul]

theorem ore (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) (hz : z ≠ 0) (hone : a.eval 1 + b.eval 1 = 1)
    (hc : H a b z ^ 2 + H a b z * (z^4 + z) + (z^4 + z)^2 = 0) :
    lin2 (a^2 + X * b^2 + (X+1)*a + (X+1)^2) z = 0 ∧
      ∀ m : ℕ, Odd m → z^(2^m) ≠ z := by
  have hn := H_fourth_ne a b z hz hone hc
  let c := H a b z / (z^4 + z)
  have hroot : c^2 + c + 1 = 0 := by
    have aux (u v : (AlgebraicClosure (ZMod 2))) (hv : v ≠ 0) (huv : u^2 + u*v + v^2 = 0) :
        (u/v)^2 + u/v + 1 = 0 := by
      rw [show (u/v)^2 + u/v + 1 = (u^2 + u*v + v^2)/(v^2) by field_simp,
        huv, zero_div]
    exact aux _ _ hn hc
  have hw : c ^ 2 = c + 1 := by
    rw [add_assoc] at hroot
    simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hroot
  have hw4 : c^4 = c := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hw, add_pow_char _ _ 2,
      hw, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let d : (ZMod 2)[X] := X + 1
  have hf : lin2 d z ≠ 0 := by
    simpa [d, lin2_add, lin2_X, lin2_one] using hn
  have hh : H a b z = c * lin2 d z := by
    simp only [d, c, lin2_add, lin2_X, lin2_one, div_mul_cancel₀ _ hn]
  constructor
  · have hs : lin2 a (lin2 d z) + (lin2 b (lin2 d z)) ^ 2 = c * lin2 d (lin2 d z) := by
      change H a b (lin2 d z) = _
      rw [H_comm, hh, lin2_smul _ _ _ hw4]
    have hm := ore_aux hw hs
    rw [lin2_add, lin2_add, ← H_comp, hh, H, lin2_smul _ _ _ hw4, lin2_smul _ _ _ hw4,
      mul_pow, hm, mul_comm (X + 1) a, lin2_mul, sq (X + 1), lin2_mul]
    change lin2 a (lin2 d z) + lin2 d (lin2 d z) + lin2 a (lin2 d z) +
      lin2 d (lin2 d z) = 0
    rw [add_right_comm (lin2 a (lin2 d z)), CharTwo.add_self_eq_zero,
        zero_add, CharTwo.add_self_eq_zero]
  · rintro m ⟨k, hk⟩ hzfix
    have hfix := H_frob a b z m
    rw [hzfix, hh, mul_pow, ← lin2_frob, hzfix] at hfix
    have hcfix := mul_right_cancel₀ hf hfix
    rw [hk, pow_succ, pow_mul, pow_mul (2:ℕ) 2 k, show (2:ℕ)^2 = 4 by decide, fourth_stable hw4 k, hw] at hcfix
    exact one_ne_zero (add_eq_left.mp hcfix.symm)

end Twin

end

section

open Polynomial
namespace Twin

private noncomputable def linPoly (p : (ZMod 2)[X]) : (ZMod 2)[X] :=
  p.sum (fun i a => C a * X ^ (2 ^ i))

private lemma linPoly_add (p q : (ZMod 2)[X]) :
    linPoly (p + q) = linPoly p + linPoly q := by
  unfold linPoly
  exact sum_add_index _ _ _ (by simp) (by simp [add_mul])

private lemma linPoly_mono (i : ℕ) (a : (ZMod 2)) :
    linPoly (monomial i a) = C a * X ^ (2 ^ i) := by
  exact sum_monomial_index a _ (by simp)

private lemma linPoly_pow (i : ℕ) : linPoly (X^i) = X^(2^i) := by
  rw [← monomial_one_right_eq_X_pow, linPoly_mono, map_one, one_mul]

private lemma linPoly_one : linPoly 1 = X := by
  simpa using linPoly_pow 0

private lemma linPoly_X : linPoly X = X ^ 2 := by
  simpa using linPoly_pow 1

private lemma linPoly_X_mul (p : (ZMod 2)[X]) : linPoly (X * p) = (linPoly p)^2 := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [mul_add, linPoly_add, linPoly_add, ih, jh, add_pow_char _ _ 2]
  | monomial i a =>
    have ha : a ^ 2 = a := (show ∀ b : (ZMod 2), b ^ 2 = b by decide) a
    rw [← monomial_one_one_eq_X, monomial_mul_monomial, one_mul, linPoly_mono,
      linPoly_mono, mul_pow, ← map_pow, ha, pow_add, pow_one,
      Nat.mul_comm 2 (2 ^ i), pow_mul]

private lemma linPoly_natDegree_le (p : (ZMod 2)[X]) :
    (linPoly p).natDegree ≤ 2 ^ p.natDegree := by
  rw [linPoly, Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_C, natDegree_X_pow, zero_add]
  exact Nat.pow_le_pow_right (by decide) (le_natDegree_of_ne_zero (mem_support_iff.mp hi))

private lemma linPoly_eval_one (p : (ZMod 2)[X]) : (linPoly p).eval 1 = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [linPoly_add, eval_add, eval_add, ih, jh]
  | monomial i a => simp [linPoly_mono]

private lemma linPoly_aeval_add (p : (ZMod 2)[X]) (x y : (AlgebraicClosure (ZMod 2))) :
    aeval (x+y) (linPoly p) = aeval x (linPoly p) + aeval y (linPoly p) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    rw [linPoly_add, map_add, ih, jh, map_add, map_add]
    ac_rfl
  | monomial i a =>
    simp only [linPoly_mono, map_mul, aeval_C, map_pow, aeval_X, add_pow_char_pow _ _ 2, mul_add]

private lemma factor_at_one {p : (ZMod 2)[X]} (hp : p.eval 1 = 0) :
    ∃ q : (ZMod 2)[X], p = (X + 1) * q := by
  have h : X - C (1 : (ZMod 2)) ∣ p := dvd_iff_isRoot.mpr hp
  rw [map_one, sub_eq_add_neg, CharTwo.neg_eq] at h
  exact h

private lemma linPoly_norm_form (g : (ZMod 2)[X]) (hg : g.eval 1 = 1) :
    ∃ (w d : (ZMod 2)[X]), linPoly g + 1 = (X + 1) * w ∧
      d^2 + X * d + X^3 =
        w^2 + w * (X^3 + X^2 + X) + (X^3 + X^2 + X)^2 := by
  obtain ⟨w, hw⟩ := factor_at_one (p := linPoly g + 1) (by
    rw [eval_add, linPoly_eval_one, hg, eval_one, CharTwo.add_self_eq_zero])
  obtain ⟨e, he⟩ := factor_at_one (p := g + (X ^ 2 + X + 1)) (by
    rw [eval_add, hg]; simp [CharTwo.add_self_eq_zero])
  have ht := congrArg linPoly he
  rw [linPoly_add, linPoly_add, linPoly_add, linPoly_one, linPoly_X,
      linPoly_pow, add_mul, one_mul, linPoly_add, linPoly_X_mul] at ht
  norm_num at ht
  refine ⟨w, w + X * linPoly e, hw, ?_⟩
  have hz : (2:(ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2, add_pow_char _ _ 2]
  linear_combination X^2 * hw - X^2 * ht + (X^3 - X^2) * hz

private lemma norm_form_positive (d : (ZMod 2)[X]) :
    0 < (d^2 + X * d + X^3).natDegree := by
  have h := natDegree_mul_le (p := (X : (ZMod 2)[X])) (q := d)
  rw [natDegree_X] at h
  have hd := natDegree_pow d 2
  by_cases hl : d.natDegree ≤ 1
  · have h₁ := natDegree_add_le (d ^ 2) (X * d)
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X_pow]; omega)]
    simp
  · have he := natDegree_add_eq_left_of_natDegree_lt
      (show (X * d).natDegree < (d ^ 2).natDegree by omega)
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega)]
    omega

private lemma norm_form_bound (r : ℕ) (hr : 3 ≤ r) (g w : (ZMod 2)[X])
    (hg : g.natDegree ≤ r) (hw : linPoly g + 1 = (X + 1) * w) :
    (w^2 + w * (X^3 + X^2 + X) + (X^3 + X^2 + X)^2).natDegree ≤ 2 * (2^r - 1) := by
  have hl : 8 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hdeg : w.natDegree ≤ 2^r - 1 := by
    by_cases hw0 : w = 0
    · simp [hw0]
    have hm : (linPoly g + 1).natDegree ≤ 2 ^ r :=
      natDegree_add_le_of_degree_le ((linPoly_natDegree_le _).trans
        (Nat.pow_le_pow_right (by decide) hg)) (by simp)
    have hX : ((X+1) : (ZMod 2)[X]).natDegree = 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [hw, natDegree_mul (ne_zero_of_natDegree_gt (show 0 < ((X+1) : (ZMod 2)[X]).natDegree by omega)) hw0, hX] at hm
    omega
  have hv : ((X^3 + X^2 + X) : (ZMod 2)[X]).natDegree ≤ 3 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le <;> simp
    · simp
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_pow]; omega
    · exact natDegree_mul_le.trans (by omega)
  · rw [natDegree_pow]; omega

private lemma linPoly_square (a : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) :
    aeval z (linPoly (a^2)) = lin2 a z := by
  induction a using Polynomial.induction_on' with
  | add p q ih jh => rw [add_pow_char _ _ 2, linPoly_add, map_add, ih, jh, lin2_add]
  | monomial i a =>
    have ha := (show ∀ b : (ZMod 2), b*b=b by decide) a
    rw [pow_two, monomial_mul_monomial, ha, linPoly_mono, map_mul, aeval_C,
      map_pow, aeval_X, lin2_monomial, ← two_mul, pow_mul]
    rfl

private lemma linPoly_eval_H (a b : (ZMod 2)[X]) (z : (AlgebraicClosure (ZMod 2))) :
    aeval z (linPoly (a^2 + X*b^2)) = H a b z := by
  rw [linPoly_add, linPoly_X_mul, map_add, map_pow, linPoly_square, linPoly_square]
  rfl

private lemma poly_eval_algebraMap (p : (ZMod 2)[X]) (a : (ZMod 2)) :
    aeval (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) a) p = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [map_add, eval_add, map_add, ih, jh]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial]

private lemma aeval_at_one (p : (ZMod 2)[X]) :
    aeval (1:(AlgebraicClosure (ZMod 2))) p = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) (p.eval 1) := by
  simpa using poly_eval_algebraMap p 1

private lemma no_root_at_one (w : (ZMod 2)[X]) :
    aeval (1:(AlgebraicClosure (ZMod 2))) (w^2 + w * (X^3 + X^2 + X) + (X^3 + X^2 + X)^2) ≠ 0 := by
  simp only [map_pow, map_mul, map_add, aeval_X, one_pow, aeval_at_one w]
  rcases (show ∀ x : (ZMod 2), x = 0 ∨ x = 1 by decide) (w.eval 1) with h|h <;>
    simp [h, CharTwo.add_self_eq_zero]

private lemma shift_H (a b w : (ZMod 2)[X]) (hg : (a^2 + X*b^2).eval 1 = 1)
    (hw : linPoly (a^2 + X*b^2) + 1 = (X + 1) * w)
    (z : (AlgebraicClosure (ZMod 2))) : H a b (z+1) = (z+1) * aeval z w := by
  rw [← linPoly_eval_H, linPoly_aeval_add, aeval_at_one, linPoly_eval_one, hg, map_one]
  have he := congrArg (aeval z) hw
  rw [map_add, map_one, map_mul, map_add, aeval_X, map_one] at he
  exact he

private lemma shift_V (z : (AlgebraicClosure (ZMod 2))) :
    (z+1)^4 + (z+1) = (z+1) * (z^3+z^2+z) := by
  have hz : (2 : (AlgebraicClosure (ZMod 2))) = 0 := by simpa using CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
  rw [show 4 = 2 ^ 2 from rfl, add_pow_char_pow _ _ 2 2, one_pow]
  linear_combination (1 - z^3 - z^2) * hz

private lemma ore_equation (a b w : (ZMod 2)[X]) (hg : (a^2 + X*b^2).eval 1 = 1)
    (hw : linPoly (a^2 + X*b^2) + 1 = (X + 1) * w)
    (z : (AlgebraicClosure (ZMod 2))) (hf : aeval z (w^2 + w * (X^3 + X^2 + X) + (X^3 + X^2 + X)^2) = 0) :
    H a b (z+1) ^ 2 + H a b (z+1) * ((z+1)^4 + (z+1)) + ((z+1)^4 + (z+1))^2 = 0 := by
  rw [shift_H a b w hg hw, shift_V]
  simp only [map_add, map_mul, map_pow, aeval_X] at hf
  linear_combination (z+1)^2 * hf

/-- The norm of the shifted linearized polynomial is an Artin-Schreier
norm with a prescribed cubic remainder. Its roots recover the required
Frobenius relation after the inverse translation. -/
theorem construct {h : Polynomial (ZMod 2)} (_hi : Irreducible h) (hr : 3 ≤ h.natDegree)
    (h0 : h.eval 0 = 1) (h1 : h.eval 1 = 1) (hd : h.derivative.eval 1 = 1) :
    ∃ D : Polynomial (ZMod 2),
      let F := D^2 + X*D + X^3
      0 < F.natDegree ∧ F.natDegree ≤ 2 * (2^h.natDegree - 1) ∧
      ∀ z : (AlgebraicClosure (ZMod 2)), aeval z F = 0 →
        z+1 ≠ 0 ∧ lin2 h (z+1) = 0 ∧ ∀ m : ℕ, Odd m → (z+1)^(2^m) ≠ z+1 := by
  obtain ⟨a, b, hab, ha, hb⟩ := split_poly h hr h0 h1 hd
  have hsmall : (a ^ 2 + X * b ^ 2).natDegree ≤ h.natDegree := by
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_pow]
      omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, natDegree_X]
      omega
  have hsum : (a ^ 2 + X * b ^ 2).eval 1 = 1 := by
    rw [hab] at h1
    simpa [CharTwo.add_self_eq_zero] using h1
  have hone : a.eval 1 + b.eval 1 = 1 := by
    have hs : ∀ x : (ZMod 2), x ^ 2 = x := by decide
    simpa [hs] using hsum
  obtain ⟨w, d, hw, heq⟩ := linPoly_norm_form _ hsum
  refine ⟨d, norm_form_positive d, ?_, ?_⟩
  · rw [heq]
    exact norm_form_bound _ hr _ _ hsmall hw
  · intro z hf
    rw [heq] at hf
    have hz : z + 1 ≠ 0 := by
      intro hc
      have hze : z = 1 := CharTwo.add_eq_zero.mp hc
      subst z
      exact no_root_at_one w hf
    refine ⟨hz, ?_⟩
    rw [hab]
    exact ore a b (z + 1) hz hone (ore_equation a b w hsum hw z hf)

end Twin

end

section

open Polynomial
namespace Twin

private theorem irr_of_comp_dvd {K : Type} [Field K] {F u P : K[X]}
    (hi : Irreducible F) (hp : 0 < P.natDegree) (hd : P.natDegree ≤ F.natDegree)
    (hdv : P ∣ F.comp u) : Irreducible P := by
  obtain ⟨g,hg,hgP⟩ := Polynomial.exists_irreducible_of_natDegree_pos hp
  let : Fact (Irreducible g) := ⟨hg⟩
  let : Module.Finite K (AdjoinRoot g) := Module.Finite.of_basis
    (AdjoinRoot.powerBasis hg.ne_zero).basis
  have hroot : aeval (aeval (AdjoinRoot.root g) u) F = 0 := by
    rw [← Polynomial.aeval_comp, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hgP.trans hdv
  have hdeg := minpoly.natDegree_le (A := K) (aeval (AdjoinRoot.root g) u)
  rw [← minpoly.eq_of_irreducible hi hroot, natDegree_mul_C
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)),
    PowerBasis.finrank (AdjoinRoot.powerBasis hg.ne_zero),
    AdjoinRoot.powerBasis_dim] at hdeg
  exact (associated_of_dvd_of_natDegree_le hgP (ne_zero_of_natDegree_gt hp)
    (hd.trans hdeg)).irreducible hg

theorem lift_twin (D : Polynomial (ZMod 2))
    (hi : Irreducible (D ^ 2 + Polynomial.X * D + Polynomial.X ^ 3))
    (hd : 4 ≤ (D ^ 2 + Polynomial.X * D + Polynomial.X ^ 3).natDegree) :
    ∃ P : Polynomial (ZMod 2),
      (D ^ 2 + Polynomial.X * D + Polynomial.X ^ 3).natDegree ≤ P.natDegree ∧
      Irreducible P ∧ Irreducible (P + (Polynomial.X ^ 2 + Polynomial.X)) := by
  let F := D ^ 2 + X * D + X ^ 3
  let u : (ZMod 2)[X] := X^2 + X
  let P := D.comp u + X * u
  change 4 ≤ F.natDegree at hd
  have ht : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2 : ZMod 2) = 0 by decide)
  have hmul : P * (P + u) = F.comp u := by
    simp only [P, F, add_comp, mul_comp, pow_comp, X_comp]
    calc
      _ = (D.comp u)^2 + u * D.comp u + u^3 + 2 * (D.comp u * X * u) := by
          unfold u
          ring
      _ = _ := by rw [ht, zero_mul, add_zero]
  have hu : u.natDegree = 2 := by
    unfold u
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hc : (P * (P + u)).natDegree = F.natDegree * 2 := by
    rw [hmul, natDegree_comp, hu]
  have hne : P * (P + u) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hc
  have hgt : u.natDegree < P.natDegree := by
    have := natDegree_add_le P u
    omega
  have he := natDegree_add_eq_left_of_natDegree_lt hgt
  refine ⟨P,by change F.natDegree ≤ _; omega,?_,?_⟩
  · exact irr_of_comp_dvd (u := u) (F := F) hi (by omega) (by omega) ⟨P+u,hmul.symm⟩
  · change Irreducible (P + u)
    exact irr_of_comp_dvd (u := u) (F := F) hi (by omega) (by omega)
      ⟨P, hmul.symm.trans (mul_comm _ _)⟩
end Twin

end

section

open Polynomial

namespace Twin

/-- Translating a root by one preserves its degree. Its orbit thus
forces the entire norm polynomial to be irreducible. -/
theorem orbit_irreducible {h F : Polynomial (ZMod 2)} (hi : Irreducible h)
    (ho : ∀ m : ℕ, 0 < m → h ∣ X^m - 1 → 2^h.natDegree - 1 ≤ m)
    (hpos : 0 < F.natDegree) (hu : F.natDegree ≤ 2 * (2^h.natDegree - 1))
    (hroot : ∀ z : (AlgebraicClosure (ZMod 2)), aeval z F = 0 → z+1 ≠ 0 ∧ lin2 h (z+1) = 0 ∧
      ∀ m : ℕ, Odd m → (z+1)^(2^m) ≠ z+1) :
    Irreducible F ∧ F.natDegree = 2 * (2^h.natDegree - 1) := by
  have hne := ne_zero_of_natDegree_gt hpos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (ZMod 2)) F
    (by rw [degree_eq_natDegree hne]; exact_mod_cast hpos.ne')
  obtain ⟨hz1, he, hodd⟩ := hroot z hz
  have hl := degree_of_orbit hi ho hz1 he hodd
  have hshift : minpoly (ZMod 2) (z + 1) = (minpoly (ZMod 2) z).comp (X - C 1) := by
    simpa only [map_one] using minpoly.add_algebraMap z (1 : (ZMod 2))
  rw [hshift, natDegree_comp, natDegree_X_sub_C, mul_one] at hl
  have hdvd := minpoly.dvd (ZMod 2) z hz
  have ha := associated_of_dvd_of_natDegree_le hdvd hne (hu.trans hl)
  exact ⟨ha.irreducible_iff.mp (minpoly.irreducible (Algebra.IsIntegral.isIntegral z)),
    le_antisymm hu (hl.trans (natDegree_le_of_dvd hdvd hne))⟩

theorem twins :
    ∀ N : ℕ, ∃ P : Polynomial (ZMod 2), N ≤ P.natDegree ∧ Irreducible P ∧
      Irreducible (P + (X ^ 2 + X)) := by
  intro N
  let r := 2 * (N + 1) + 1
  have hr : 3 ≤ r := by unfold r; omega
  obtain ⟨h, hi, hdeg, h1, hd, ho⟩ := primitive r hr ⟨N+1, rfl⟩
  have h3 : 3 ≤ h.natDegree := hdeg.symm ▸ hr
  obtain ⟨D, hpos, hu, hz⟩ := construct hi h3 (binary_eval hi h3 0) h1 hd
  obtain ⟨hF, hdegF⟩ := orbit_irreducible hi ho hpos hu hz
  have hbig : N ≤ h.natDegree := by rw [hdeg]; unfold r; omega
  have hpow := Nat.lt_two_pow_self (n := h.natDegree)
  obtain ⟨P, hP, hPi, hQi⟩ := lift_twin D hF (by rw [hdegF]; omega)
  exact ⟨P, le_trans (by rw [hdegF]; omega) hP, hPi, hQi⟩

end Twin

end

theorem Conjectures.Goldbach.F2tChar2TwinPrimes : (∀ N : ℕ, ∃ P : Polynomial (ZMod 2), N ≤ P.natDegree ∧ Irreducible P ∧ Irreducible (P + (Polynomial.X ^ 2 + Polynomial.X))) := by
  exact Twin.twins

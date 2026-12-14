import Mathlib

open Polynomial
namespace TwinEisOrder

abbrev R := Zsqrtd (-4)

theorem dom : IsDomain R := by
  let : NoZeroDivisors R := ⟨by
    intro x y h
    have he := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide : (-4 : ℤ) < 0),
      Zsqrtd.norm_eq_zero_iff (by decide : (-4 : ℤ) < 0)] at he
    exact he⟩
  exact NoZeroDivisors.to_isDomain _

theorem inert (p : ℕ) (hp : p.Prime)
    (ht : ∀ a b : ZMod p, a * a - (-4) * b * b = 0 → a = 0 ∧ b = 0) :
    Prime (p : R) := by
  have hi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have back (x : R) (hx : (p : ℤ) ∣ x.norm) : (p : R) ∣ x := by
    rw [← Int.cast_natCast, Zsqrtd.intCast_dvd]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Zsqrtd.norm_def] at hx
    push_cast at hx
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd] using ht x.re x.im hx
  refine ⟨by exact_mod_cast hp.ne_zero, ?_, ?_⟩
  · intro hu
    have hh : ((p : ℤ) : R) ∣ ((1 : ℤ) : R) := by simpa using (hu.dvd : (p : R) ∣ 1)
    exact hi.not_isUnit (isUnit_iff_dvd_one.mpr ((Zsqrtd.intCast_dvd_intCast _ _).mp hh))
  · rintro x y ⟨z,hz⟩
    have hx : (p : ℤ) ∣ x.norm * y.norm := by
      rw [← Zsqrtd.norm_mul, hz, Zsqrtd.norm_mul, Zsqrtd.norm_natCast]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (hi.dvd_or_dvd hx).imp (back x) (back y)

theorem build (n : ℕ) (hn : 0 < n) (t : R[X]) (ht : ∀ i, n ≤ i → t.coeff i = 0)
    (p a b : R) (hp : Prime p) (ha : p^2 ∣ a) (hb : p ∣ b) (hc : ¬ p^2 ∣ b) :
    let g := X^n + (C a * t + C b)
    g.Monic ∧ g.natDegree = n ∧ Irreducible g := by
  let : IsDomain R := dom
  let u := C a * t + C b
  have hl : u.degree < (X^n : R[X]).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    intro i hi
    simp [u, coeff_C_mul, ht i hi, coeff_C, show i ≠ 0 by omega]
  let g := X^n + u
  have hm : g.Monic := by
    show g.leadingCoeff = 1
    rw [show g = X^n + u from rfl, leadingCoeff_add_of_degree_lt' hl, leadingCoeff_X_pow]
  have hd : g.degree = n := (degree_add_eq_left_of_degree_lt hl).trans (degree_X_pow n)
  refine ⟨hm, (degree_eq_iff_natDegree_eq hm.ne_zero).mp hd, ?_⟩
  change Irreducible g
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_iff_dvd_one.mpr h)
  · intro i hi
    rw [hd, Nat.cast_lt] at hi
    rw [Ideal.mem_span_singleton]
    simp only [g, u, coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add, coeff_C_mul, coeff_C]
    apply dvd_add (dvd_mul_of_dvd_left ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ha) _)
    split
    · exact hb
    · exact dvd_zero _
  · rw [hd]
    exact_mod_cast hn
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [g, u, coeff_add, coeff_X_pow, ite_eq_right hn.ne, zero_add, coeff_C_mul,
      coeff_C_zero, dvd_add_right (dvd_mul_of_dvd_left ha _)]
    exact hc
  · exact hm.isPrimitive
end TwinEisOrder
open TwinEisOrder

theorem Conjectures.Goldbach.AgfPolyConductorZtwoiLeadingTwoMonicConjecture : (by
  classical
  exact ∀ (n : ℕ), 2 ≤ n → ∀ f : Polynomial (Zsqrtd (-4)),
    f.natDegree = n → f.leadingCoeff = 2 →
    ∃ g h : Polynomial (Zsqrtd (-4)),
      g.Monic ∧ h.Monic ∧ g.natDegree = n ∧ h.natDegree = n ∧
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  intro n hn f hf hlead
  let t := f - C 2 * X^n
  have ht (i : ℕ) (hi : n ≤ i) : t.coeff i = 0 := by
    rw [show t = f - C 2 * X^n from rfl, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases hi.eq_or_lt with rfl|hl
    · simpa [leadingCoeff, hf, sub_eq_zero] using hlead
    · simp [hl.ne', coeff_eq_zero_of_natDegree_lt (hf.trans_lt hl)]
  have hp : Prime (3 : R) := by simpa using inert 3 (by decide) (by decide)
  have hq : Prime (7 : R) := by simpa using inert 7 (by decide) (by decide)
  have hg := build n (by omega) t ht 3 99 21 hp
    (by use 11; ring) (by use 7; ring)
    (by norm_num; simpa using (show ¬ ((9 : ℤ) : R) ∣ ((21 : ℤ) : R) by
          rw [Zsqrtd.intCast_dvd_intCast]; decide))
  have hh := build n (by omega) t ht 7 (-98) (-21) hq
    (by use -2; ring) (by use -3; ring)
    (by norm_num; simpa using (show ¬ ((49 : ℤ) : R) ∣ ((-21 : ℤ) : R) by
          rw [Zsqrtd.intCast_dvd_intCast]; decide))
  refine ⟨_, _, hg.1, hh.1, hg.2.1, hh.2.1, hg.2.2, hh.2.2, ?_⟩
  simp only [t, map_ofNat, map_neg]
  ring

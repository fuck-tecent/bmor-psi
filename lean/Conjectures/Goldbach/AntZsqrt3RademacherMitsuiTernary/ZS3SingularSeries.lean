import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Totient
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SingularLocal
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus

/-!
# ZS3SingularSeries: local evaluation and lower bound of the singular series of Z[sqrt 3]

Port of sections 5-6 of the template file QGold5SingularSeries. The definitions
(`localGaussSum`, `reducedCenters`, `singularTerm`, `singularSeries`) and sections 1-4 live in
ZS3SingularLocal. The character `e1` is the template object `QGold5Mitsui.e1` (module QGold5Torus),
`majorCenters` (inside `singularSeries`) is `QGold5Mitsui.majorCenters` (module QGold5Shared),
`qTotientNat` is `ZS3Mitsui.qTotientNat` (ZS3Totient). A consumer must use these same objects.

Local factors (norm form `x1 ^ 2 - 3 * x2 ^ 2`):
* p = 2 (ramified): `A(2, z) = 1` if `z.re + z.im` is odd, `-1` if even; totient 2.
* p = 3 (ramified): `A(3, z) = -1/4` if `3 ∣ z.re`, else `1/8`; totient 6.
* inert p (3 is not a square mod p): `-1/(p^2-1)^2` if `p ∣ z`, else `1/(p^2-1)^3`.
* split p (p ≠ 2, 3 and 3 = s^2 mod p; then 11 ≤ p): `1 + A = (1 + f w1) * (1 + f w2)`.

Declarations whose name / statement / constants differ from the template:
* `isCoprime_prime_iff_zmod`: the form is `(x.re : ZMod p) ^ 2 - 3 * (x.im : ZMod p) ^ 2 ≠ 0`.
* `kappa` (NEW): `kappa 2 = 3`, `kappa 3 = 4 / 3`, `kappa p = 1` otherwise; with `one_le_kappa`,
  `kappa_nonneg`, `prod_kappa_le : ∏ p ∈ s, kappa p ≤ 4` (NEW).
* `singularTerm_two`, `singularTerm_three` (NEW, public): exact values at the ramified primes.
  The template has instead a non-public evaluation at its ramified prime 5.
* `qTotientNat_two : qTotientNat 2 = 2`, `qTotientNat_three : qTotientNat 3 = 6` (NEW).
* `singularTerm_prime_bounds`: absolute bound `kappa p / (p * sqrt p)` (template: `1 / (p * sqrt p)`);
  clause for p = 2 is now `p = 2 → (z.re + z.im) % 2 ≠ 0 → (singularTerm p z).re = 1`
  (template: `8/9 ≤ 1 + re`); clause for p = 3 has `3/4` (template `63/64`); clause for p = 5 has
  `575/576` (template `15/16`); clauses for p = 7 and `11 ≤ p` are unchanged.
* `abs_singularTerm_re_le`: bound `4 / (q * sqrt q)` (template: `1 / (q * sqrt q)`, which is false
  here at q = 2, 3, 6).
* `euler_prod_lower_bound` (public here, non-public in the template): hypotheses `1600 ≤ Q` and
  `(z.re + z.im) % 2 ≠ 0`, constant `2 / 5` (template: `400 ≤ Q`, constant `1 / 5`, no parity).
* `singularSeries_lower_bound`: hypotheses `1600 ≤ Q` and `(z.re + z.im) % 2 ≠ 0`, conclusion
  `1 / 5 ≤ re ∧ im = 0` (template: `400 ≤ Q`, no parity hypothesis, `1 / 10 ≤ re ∧ im = 0`).
  Without the parity hypothesis the statement is false (the local factor at 2 vanishes).
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real
open QGold5Mitsui (e1 e1_zero e1_add e1_neg e1_int)

/-! ### Section 5: Exact evaluation at rational primes via `ZMod p` -/

lemma isCoprime_prime_iff_zmod {p : ℕ} (hp : Nat.Prime p) (x : ZS3) :
    IsCoprime x (p : ZS3) ↔
      ((x.re : ZMod p) ^ 2 - 3 * (x.im : ZMod p) ^ 2) ≠ 0 := by
  have hnorm_cast : (x.norm : ZMod p) =
      (x.re : ZMod p) ^ 2 - 3 * (x.im : ZMod p) ^ 2 := by
    rw [zs3_norm_def]; push_cast; ring
  rw [← hnorm_cast]
  constructor
  · rintro ⟨u, v, huv⟩ hzero
    have hdvd : (p : ℤ) ∣ x.norm := (ZMod.intCast_zmod_eq_zero_iff_dvd x.norm p).mp hzero
    have hux : u * x = 1 - v * (p : ZS3) := by linear_combination huv
    have hnorm_sub : (p : ℤ) ∣ (1 - v * (p : ZS3)).norm - 1 := by
      have hre : (1 - v * (p : ZS3)).re = 1 - v.re * (p : ℤ) := by simp
      have him : (1 - v * (p : ZS3)).im = -(v.im * (p : ℤ)) := by simp
      rw [zs3_norm_def, hre, him]
      refine ⟨-(2 * v.re) + (p : ℤ) * (v.re ^ 2 - 3 * v.im ^ 2), ?_⟩
      ring
    have hnorm_eq : (1 - v * (p : ZS3)).norm = u.norm * x.norm := by
      rw [← hux, Zsqrtd.norm_mul]
    rw [hnorm_eq] at hnorm_sub
    have hdvd1 : (p : ℤ) ∣ 1 := by
      have hsub := dvd_sub (dvd_mul_of_dvd_right hdvd u.norm) hnorm_sub
      simpa using hsub
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd1
    exact hp.not_dvd_one this
  · intro hne
    have hndvd : ¬ ((p : ℤ) ∣ x.norm) :=
      fun hd => hne ((ZMod.intCast_zmod_eq_zero_iff_dvd x.norm p).mpr hd)
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcopZ : IsCoprime x.norm (p : ℤ) :=
      (hpZ.coprime_iff_not_dvd.mpr hndvd).symm
    rcases hcopZ with ⟨a, b, hab⟩
    refine ⟨(a : ZS3) * star x, (b : ZS3), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → ZS3) hab
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at hcast
    have hmul : (a : ZS3) * star x * x = (a : ZS3) * (x.norm : ZS3) := by
      rw [mul_assoc, mul_comm (star x) x, zs3_mul_star]
    rw [hmul]
    exact hcast

private noncomputable def eZMod (p : ℕ) (x : ZMod p) : ℂ :=
  e1 ((x.val : ℝ) / (p : ℝ))

private lemma eZMod_zero (p : ℕ) [NeZero p] : eZMod p 0 = 1 := by
  simp [eZMod, e1_zero]

private lemma eZMod_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    eZMod p (x + y) = eZMod p x * eZMod p y := by
  unfold eZMod
  rw [← e1_add]
  have hp : p ≠ 0 := NeZero.ne p
  have hrew : (x.val : ℝ) / (p : ℝ) + (y.val : ℝ) / (p : ℝ) =
      (((x.val + y.val : ℕ) : ℤ) : ℝ) / (p : ℝ) := by
    push_cast; ring
  rw [hrew]
  have h1 : (((x + y).val : ℕ) : ℝ) / (p : ℝ) = ((((x + y).val : ℕ) : ℤ) : ℝ) / (p : ℝ) := by
    push_cast; rfl
  rw [h1]
  apply e1_div_eq_of_dvd_sub hp
  rw [ZMod.val_add]
  refine ⟨-((x.val + y.val) / p : ℕ), ?_⟩
  have h := Nat.div_add_mod (x.val + y.val) p
  have hZ : (p : ℤ) * (((x.val + y.val) / p : ℕ) : ℤ) + (((x.val + y.val) % p : ℕ) : ℤ) =
      ((x.val + y.val : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hZ ⊢
  linarith

private lemma eZMod_intCast (p : ℕ) [NeZero p] (n : ℤ) :
    eZMod p (n : ZMod p) = e1 ((n : ℝ) / (p : ℝ)) := by
  unfold eZMod
  have hp : p ≠ 0 := NeZero.ne p
  have h1 : ((((n : ZMod p).val : ℕ) : ℝ) / (p : ℝ)) =
      ((((n : ZMod p).val : ℕ) : ℤ) : ℝ) / (p : ℝ) := by push_cast; rfl
  rw [h1]
  apply e1_div_eq_of_dvd_sub hp
  have h0 : ((((((n : ZMod p).val : ℕ) : ℤ) - n : ℤ)) : ZMod p) = 0 := by
    push_cast; simp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0

private lemma sum_eZMod_mul {p : ℕ} [Fact (Nat.Prime p)] (a : ZMod p) :
    ∑ y : ZMod p, eZMod p (a * y) = if a = 0 then (p : ℂ) else 0 := by
  have hp : Nat.Prime p := Fact.out
  have h1 : ∑ y : ZMod p, eZMod p (a * y) =
      ∑ k ∈ Finset.range p, e1 ((((a.val : ℤ) * (k : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
    refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_range.mpr y.val_lt
    · intro y1 _ y2 _ h; exact ZMod.val_injective p h
    · intro k hk
      refine ⟨(k : ZMod p), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro y _
      have hcast : a * y = (((a.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod p) := by
        push_cast; simp
      rw [hcast, eZMod_intCast]
  rw [h1, sum_e1_range p hp.pos (a.val : ℤ)]
  have hiff : ((p : ℤ) ∣ (a.val : ℤ)) ↔ a = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  simp only [hiff]

private lemma sum_eZMod_mul_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (a : ZMod p) :
    ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0), eZMod p (a * y) =
      if a = 0 then ((p : ℂ) - 1) else -1 := by
  have hfe : Finset.univ.filter (fun y : ZMod p => y ≠ 0) = Finset.univ.erase 0 := by
    ext y; simp [ne_comm]
  have hsplit : ∑ y : ZMod p, eZMod p (a * y) =
      eZMod p (a * 0) + ∑ y ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0), eZMod p (a * y) := by
    rw [hfe]
    exact (Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod p)))
      (f := fun y => eZMod p (a * y)) (Finset.mem_univ 0)).symm
  rw [mul_zero, eZMod_zero] at hsplit
  have htot := sum_eZMod_mul a
  rw [hsplit] at htot
  split_ifs at htot ⊢
  · linear_combination htot
  · linear_combination htot


private def qform (p : ℕ) (x : ZMod p × ZMod p) : ZMod p :=
  x.1 ^ 2 - 3 * x.2 ^ 2

private lemma qTotientNat_prime_eq_card_zmod {p : ℕ} [Fact (Nat.Prime p)] :
    qTotientNat p = (Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0)).card := by
  have hp : Nat.Prime p := Fact.out
  unfold qTotientNat
  refine Finset.card_bij (fun x _ => ((x.1 : ZMod p), (x.2 : ZMod p))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      true_and] at hx ⊢
    have hcop := (isCoprime_prime_iff_zmod hp ⟨(x.1 : ℤ), (x.2 : ℤ)⟩).mp hx.2
    simpa [qform] using hcop
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx1 hx2
    simp only [Prod.mk.injEq] at heq
    have h1 : x1.1 = x2.1 := by
      have := congrArg ZMod.val heq.1
      rwa [ZMod.val_natCast_of_lt hx1.1.1, ZMod.val_natCast_of_lt hx2.1.1] at this
    have h2 : x1.2 = x2.2 := by
      have := congrArg ZMod.val heq.2
      rwa [ZMod.val_natCast_of_lt hx1.1.2, ZMod.val_natCast_of_lt hx2.1.2] at this
    exact Prod.ext h1 h2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(y.1.val, y.2.val), ?_, Prod.ext (ZMod.natCast_zmod_val y.1) (ZMod.natCast_zmod_val y.2)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨y.1.val_lt, y.2.val_lt⟩, (isCoprime_prime_iff_zmod hp _).mpr ?_⟩
    simpa [qform] using hy

private lemma localGaussSum_prime_eq_zmod {p a1 a2 : ℕ} [Fact (Nat.Prime p)] :
    localGaussSum p a1 a2 =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
        eZMod p ((a1 : ZMod p) * x.1 + (a2 : ZMod p) * x.2) := by
  have hp : Nat.Prime p := Fact.out
  unfold localGaussSum
  refine Finset.sum_bij (fun x _ => ((x.1 : ZMod p), (x.2 : ZMod p))) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      true_and] at hx ⊢
    have hcop := (isCoprime_prime_iff_zmod hp ⟨(x.1 : ℤ), (x.2 : ℤ)⟩).mp hx.2
    simpa [qform] using hcop
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx1 hx2
    simp only [Prod.mk.injEq] at heq
    have h1 : x1.1 = x2.1 := by
      have := congrArg ZMod.val heq.1
      rwa [ZMod.val_natCast_of_lt hx1.1.1, ZMod.val_natCast_of_lt hx2.1.1] at this
    have h2 : x1.2 = x2.2 := by
      have := congrArg ZMod.val heq.2
      rwa [ZMod.val_natCast_of_lt hx1.1.2, ZMod.val_natCast_of_lt hx2.1.2] at this
    exact Prod.ext h1 h2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(y.1.val, y.2.val), ?_, Prod.ext (ZMod.natCast_zmod_val y.1) (ZMod.natCast_zmod_val y.2)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨y.1.val_lt, y.2.val_lt⟩, (isCoprime_prime_iff_zmod hp _).mpr ?_⟩
    simpa [qform] using hy
  · intro x _
    have hcast : (a1 : ZMod p) * (x.1 : ZMod p) + (a2 : ZMod p) * (x.2 : ZMod p) =
        (((a1 * x.1 + a2 * x.2 : ℕ) : ℤ) : ZMod p) := by push_cast; rfl
    rw [hcast, eZMod_intCast]
    push_cast; rfl

private lemma singularTerm_prime_eq_zmod {p : ℕ} [Fact (Nat.Prime p)] (z : ZS3) :
    singularTerm p z =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod p × ZMod p => a ≠ (0, 0)),
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
            eZMod p (a.1 * x.1 + a.2 * x.2)) / (qTotientNat p : ℂ)) ^ 3 *
          eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) := by
  have hp : Nat.Prime p := Fact.out
  unfold singularTerm
  refine Finset.sum_bij (fun a _ => ((a.1 : ZMod p), (a.2 : ZMod p))) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, true_and] at ha ⊢
    intro h0
    simp only [Prod.mk.injEq] at h0
    have h1 : p ∣ a.1 := (ZMod.natCast_eq_zero_iff a.1 p).mp h0.1
    have h2 : p ∣ a.2 := (ZMod.natCast_eq_zero_iff a.2 p).mp h0.2
    have h3 : p ∣ Nat.gcd (Nat.gcd a.1 a.2) p := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) dvd_rfl
    rw [ha.2] at h3
    exact hp.not_dvd_one h3
  · intro a1 ha1 a2 ha2 heq
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha1 ha2
    simp only [Prod.mk.injEq] at heq
    have h1 : a1.1 = a2.1 := by
      have := congrArg ZMod.val heq.1
      rwa [ZMod.val_natCast_of_lt ha1.1.1, ZMod.val_natCast_of_lt ha2.1.1] at this
    have h2 : a1.2 = a2.2 := by
      have := congrArg ZMod.val heq.2
      rwa [ZMod.val_natCast_of_lt ha1.1.2, ZMod.val_natCast_of_lt ha2.1.2] at this
    exact Prod.ext h1 h2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(b.1.val, b.2.val), ?_, Prod.ext (ZMod.natCast_zmod_val b.1) (ZMod.natCast_zmod_val b.2)⟩
    simp only [reducedCenters, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨b.1.val_lt, b.2.val_lt⟩, ?_⟩
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (Nat.gcd b.1.val b.2.val) p) with h1 | hp_eq
    · exact h1
    · exfalso
      have hdg : p ∣ Nat.gcd b.1.val b.2.val := by
        have h := Nat.gcd_dvd_left (Nat.gcd b.1.val b.2.val) p
        rwa [hp_eq] at h
      have hd1 : p ∣ b.1.val := hdg.trans (Nat.gcd_dvd_left _ _)
      have hd2 : p ∣ b.2.val := hdg.trans (Nat.gcd_dvd_right _ _)
      have hb1 : b.1 = 0 := by
        rw [← ZMod.natCast_zmod_val b.1]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr hd1
      have hb2 : b.2 = 0 := by
        rw [← ZMod.natCast_zmod_val b.2]
        exact (ZMod.natCast_eq_zero_iff _ p).mpr hd2
      exact hb (Prod.ext hb1 hb2)
  · intro a _
    rw [localGaussSum_prime_eq_zmod]
    congr 1
    have hcast : -((a.1 : ZMod p) * (z.re : ZMod p) + (a.2 : ZMod p) * (z.im : ZMod p)) =
        (((-((a.1 : ℤ) * z.re + (a.2 : ℤ) * z.im) : ℤ)) : ZMod p) := by push_cast; ring
    rw [hcast, eZMod_intCast]
    congr 1

/-- Case 1 (Inert prime): `qform p x = 0 ↔ x = (0, 0)`. -/
private lemma singularTerm_prime_inert {p : ℕ} (hp : Nat.Prime p)
    (hinert : ∀ x : ZMod p × ZMod p, qform p x = 0 ↔ x = (0, 0)) (z : ZS3) :
    singularTerm p z =
      if (z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0 then
        -(1 : ℂ) / ((p : ℂ) ^ 2 - 1) ^ 2
      else
        (1 : ℂ) / ((p : ℂ) ^ 2 - 1) ^ 3 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hfilter : Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0) =
      Finset.univ.filter (fun x : ZMod p × ZMod p => x ≠ (0, 0)) := by
    ext x; simp [hinert]
  have htot : qTotientNat p = p ^ 2 - 1 := by
    rw [qTotientNat_prime_eq_card_zmod, hfilter]
    have h1 : (Finset.univ.filter (fun x : ZMod p × ZMod p => x ≠ (0, 0))) =
        Finset.univ.erase (0, 0) := by ext x; simp [ne_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have htotC : (qTotientNat p : ℂ) = (p : ℂ) ^ 2 - 1 := by
    rw [htot, Nat.cast_sub (by have := hp.two_le; nlinarith)]
    push_cast; rfl
  have hgauss : ∀ a : ZMod p × ZMod p, a ≠ (0, 0) →
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
        eZMod p (a.1 * x.1 + a.2 * x.2) = -1 := by
    intro a ha
    rw [hfilter]
    have hfull : ∑ x : ZMod p × ZMod p, eZMod p (a.1 * x.1 + a.2 * x.2) = 0 := by
      have hprod : ∑ x : ZMod p × ZMod p, eZMod p (a.1 * x.1 + a.2 * x.2) =
          (∑ x1 : ZMod p, eZMod p (a.1 * x1)) * (∑ x2 : ZMod p, eZMod p (a.2 * x2)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        rw [eZMod_add]
      rw [hprod, sum_eZMod_mul a.1, sum_eZMod_mul a.2]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) ha
      · simp
      · simp
      · simp
    have hfe : Finset.univ.filter (fun x : ZMod p × ZMod p => x ≠ (0, 0)) =
        Finset.univ.erase (0, 0) := by ext x; simp [ne_comm]
    have hsplit : ∑ x : ZMod p × ZMod p, eZMod p (a.1 * x.1 + a.2 * x.2) =
        eZMod p (a.1 * 0 + a.2 * 0) +
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => x ≠ (0, 0)),
          eZMod p (a.1 * x.1 + a.2 * x.2) := by
      rw [hfe]
      exact (Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod p × ZMod p)))
        (f := fun x => eZMod p (a.1 * x.1 + a.2 * x.2)) (Finset.mem_univ (0, 0))).symm
    rw [mul_zero, mul_zero, add_zero, eZMod_zero] at hsplit
    linear_combination hfull - hsplit
  rw [singularTerm_prime_eq_zmod]
  have hsum_eq :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod p × ZMod p => a ≠ (0, 0)),
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
            eZMod p (a.1 * x.1 + a.2 * x.2)) / (qTotientNat p : ℂ)) ^ 3 *
          eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) =
      ((-1 : ℂ) / ((p : ℂ) ^ 2 - 1)) ^ 3 *
        ∑ a ∈ Finset.univ.filter (fun a : ZMod p × ZMod p => a ≠ (0, 0)),
          eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hgauss a (Finset.mem_filter.mp ha).2, htotC]
  rw [hsum_eq]
  have hfull_z :
      ∑ a : ZMod p × ZMod p, eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) =
      if (z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0 then (p : ℂ) ^ 2 else 0 := by
    have hprod :
        ∑ a : ZMod p × ZMod p, eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) =
        (∑ a1 : ZMod p, eZMod p ((-(z.re : ZMod p)) * a1)) *
        (∑ a2 : ZMod p, eZMod p ((-(z.im : ZMod p)) * a2)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
      rw [← eZMod_add]; congr 1; ring
    rw [hprod, sum_eZMod_mul, sum_eZMod_mul]
    simp only [neg_eq_zero]
    by_cases h1 : (z.re : ZMod p) = 0 <;> by_cases h2 : (z.im : ZMod p) = 0 <;> simp [h1, h2, sq]
  have hsplit_z :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod p × ZMod p => a ≠ (0, 0)),
        eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) =
      (if (z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0 then (p : ℂ) ^ 2 else 0) - 1 := by
    have h := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (f := fun a => eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))))
      (Finset.mem_univ (0, 0))
    have hfe : Finset.univ.filter (fun a : ZMod p × ZMod p => a ≠ (0, 0)) =
        Finset.univ.erase (0, 0) := by ext a; simp
    rw [hfe]
    have h0 : eZMod p (-((0 : ZMod p) * (z.re : ZMod p) + (0 : ZMod p) * (z.im : ZMod p))) = 1 := by
      simp [eZMod_zero]
    rw [h0] at h
    rw [hfull_z] at h
    linear_combination h
  rw [hsplit_z]
  have hne : (p : ℂ) ^ 2 - 1 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    intro h
    have hre := congrArg Complex.re h
    simp only [sub_re, sq, mul_re, natCast_re, natCast_im, mul_zero, sub_zero, one_re, zero_re] at hre
    nlinarith
  split_ifs
  · field_simp [hne]
  · field_simp [hne]; ring

/-- Inert criterion: if `3` is not a square mod `p`, the form vanishes only at the origin. -/
private lemma inert_of_not_isSquare_three {p : ℕ} (hp : Nat.Prime p)
    (hnsq : ¬ IsSquare (3 : ZMod p)) :
    ∀ x : ZMod p × ZMod p, qform p x = 0 ↔ x = (0, 0) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  intro x
  constructor
  · intro hq
    by_cases hx2 : x.2 = 0
    · have hx1 : x.1 * x.1 = 0 := by simpa [qform, hx2, sq] using hq
      exact Prod.ext ((mul_eq_zero.mp hx1).elim id id) hx2
    · exfalso
      have hsq : (x.1 / x.2) ^ 2 = (3 : ZMod p) := by
        have hq' : x.1 ^ 2 - 3 * x.2 ^ 2 = 0 := hq
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hx2)]
        linear_combination hq'
      exact hnsq ⟨x.1 / x.2, by rw [← sq, hsq]⟩
  · rintro rfl; simp [qform]

private lemma zmod3_qform_iff :
    ∀ x : ZMod 3 × ZMod 3, x.1 ^ 2 - 3 * x.2 ^ 2 = 0 ↔ x.1 = 0 := by decide
private lemma zmod3_qform_card :
    (Finset.univ.filter (fun x : ZMod 3 × ZMod 3 => x.1 ^ 2 - 3 * x.2 ^ 2 ≠ 0)).card = 6 := by
  decide
private lemma zmod2_qform_iff :
    ∀ x : ZMod 2 × ZMod 2, x.1 ^ 2 - 3 * x.2 ^ 2 = 0 ↔ x.1 = x.2 := by decide
private lemma zmod2_qform_card :
    (Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => x.1 ^ 2 - 3 * x.2 ^ 2 ≠ 0)).card = 2 := by
  decide
private lemma zmod2_add_self : ∀ t : ZMod 2, t + t = 0 := by decide
private lemma zmod2_eq_of_add_eq_zero : ∀ u v : ZMod 2, u + v = 0 → v = u := by decide

lemma qTotientNat_three : qTotientNat 3 = 6 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [qTotientNat_prime_eq_card_zmod]
  exact zmod3_qform_card

lemma qTotientNat_two : qTotientNat 2 = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [qTotientNat_prime_eq_card_zmod]
  exact zmod2_qform_card

/-- Ramified prime `p = 3`. -/
lemma singularTerm_three (z : ZS3) :
    singularTerm 3 z = if (z.re : ZMod 3) = 0 then (-1 / 4 : ℂ) else (1 / 8 : ℂ) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq3 : ∀ x : ZMod 3 × ZMod 3, qform 3 x = 0 ↔ x.1 = 0 := zmod3_qform_iff
  have htot : qTotientNat 3 = 6 := qTotientNat_three
  have hgauss : ∀ a : ZMod 3 × ZMod 3, a ≠ (0, 0) →
      ∑ x ∈ Finset.univ.filter (fun x : ZMod 3 × ZMod 3 => qform 3 x ≠ 0),
        eZMod 3 (a.1 * x.1 + a.2 * x.2) =
      if a.2 = 0 then (-3 : ℂ) else 0 := by
    intro a ha
    have hfull : ∑ x : ZMod 3 × ZMod 3, eZMod 3 (a.1 * x.1 + a.2 * x.2) = 0 := by
      have hprod : ∑ x : ZMod 3 × ZMod 3, eZMod 3 (a.1 * x.1 + a.2 * x.2) =
          (∑ x1 : ZMod 3, eZMod 3 (a.1 * x1)) * (∑ x2 : ZMod 3, eZMod 3 (a.2 * x2)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        rw [eZMod_add]
      rw [hprod, sum_eZMod_mul a.1, sum_eZMod_mul a.2]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) ha
      · simp
      · simp
      · simp
    have hcompl :
        (∑ x ∈ Finset.univ.filter (fun x : ZMod 3 × ZMod 3 => qform 3 x ≠ 0),
          eZMod 3 (a.1 * x.1 + a.2 * x.2)) +
        (∑ x ∈ Finset.univ.filter (fun x : ZMod 3 × ZMod 3 => qform 3 x = 0),
          eZMod 3 (a.1 * x.1 + a.2 * x.2)) = 0 := by
      rw [← hfull]
      simpa using Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun x : ZMod 3 × ZMod 3 => qform 3 x ≠ 0)
        (f := fun x => eZMod 3 (a.1 * x.1 + a.2 * x.2))
    have hzero_sum :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 3 × ZMod 3 => qform 3 x = 0),
          eZMod 3 (a.1 * x.1 + a.2 * x.2) =
        ∑ t : ZMod 3, eZMod 3 (a.2 * t) := by
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 h
        have h1 := (hq3 x1).mp (Finset.mem_filter.mp hx1).2
        have h2 := (hq3 x2).mp (Finset.mem_filter.mp hx2).2
        exact Prod.ext (by rw [h1, h2]) h
      · intro t _
        refine ⟨(0, t), ?_, rfl⟩
        simp [hq3]
      · intro x hx
        have h1 := (hq3 x).mp (Finset.mem_filter.mp hx).2
        rw [h1]; congr 1; ring
    rw [hzero_sum, sum_eZMod_mul] at hcompl
    split_ifs at hcompl ⊢
    · linear_combination hcompl
    · linear_combination hcompl
  rw [singularTerm_prime_eq_zmod, htot]
  have hrew :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 3 × ZMod 3 => a ≠ (0, 0)),
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod 3 × ZMod 3 => qform 3 x ≠ 0),
            eZMod 3 (a.1 * x.1 + a.2 * x.2)) / ((6 : ℕ) : ℂ)) ^ 3 *
          eZMod 3 (-(a.1 * (z.re : ZMod 3) + a.2 * (z.im : ZMod 3))) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 3 × ZMod 3 => a ≠ (0, 0) ∧ a.2 = 0),
        ((-3 : ℂ) / 6) ^ 3 * eZMod 3 (-(a.1 * (z.re : ZMod 3) + a.2 * (z.im : ZMod 3))) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ≠ (0, 0)
    · rw [hgauss a ha]
      by_cases hline : a.2 = 0
      · simp [ha, hline]
      · simp [ha, hline]
    · simp [ha]
  rw [hrew, ← Finset.mul_sum]
  have hline_bij :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 3 × ZMod 3 => a ≠ (0, 0) ∧ a.2 = 0),
        eZMod 3 (-(a.1 * (z.re : ZMod 3) + a.2 * (z.im : ZMod 3))) =
      ∑ t ∈ Finset.univ.filter (fun t : ZMod 3 => t ≠ 0),
        eZMod 3 ((-(z.re : ZMod 3)) * t) := by
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro h0
      exact ha.1 (Prod.ext h0 ha.2)
    · intro a1 ha1 a2 ha2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      exact Prod.ext h (ha1.2.trans ha2.2.symm)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(t, 0), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ht (congrArg Prod.fst h), trivial⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [ha.2]; congr 1; ring
  rw [hline_bij, sum_eZMod_mul_ne_zero]
  simp only [neg_eq_zero]
  split_ifs <;> norm_num

/-- Ramified prime `p = 2`. -/
lemma singularTerm_two (z : ZS3) :
    singularTerm 2 z =
      if (z.re : ZMod 2) + (z.im : ZMod 2) = 0 then (-1 : ℂ) else (1 : ℂ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : ∀ x : ZMod 2 × ZMod 2, qform 2 x = 0 ↔ x.1 = x.2 := zmod2_qform_iff
  have htot : qTotientNat 2 = 2 := qTotientNat_two
  have hgauss : ∀ a : ZMod 2 × ZMod 2, a ≠ (0, 0) →
      ∑ x ∈ Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => qform 2 x ≠ 0),
        eZMod 2 (a.1 * x.1 + a.2 * x.2) =
      if a.1 + a.2 = 0 then (-2 : ℂ) else 0 := by
    intro a ha
    have hfull : ∑ x : ZMod 2 × ZMod 2, eZMod 2 (a.1 * x.1 + a.2 * x.2) = 0 := by
      have hprod : ∑ x : ZMod 2 × ZMod 2, eZMod 2 (a.1 * x.1 + a.2 * x.2) =
          (∑ x1 : ZMod 2, eZMod 2 (a.1 * x1)) * (∑ x2 : ZMod 2, eZMod 2 (a.2 * x2)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        rw [eZMod_add]
      rw [hprod, sum_eZMod_mul a.1, sum_eZMod_mul a.2]
      split_ifs with h1 h2
      · exact absurd (Prod.ext h1 h2) ha
      · simp
      · simp
      · simp
    have hcompl :
        (∑ x ∈ Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => qform 2 x ≠ 0),
          eZMod 2 (a.1 * x.1 + a.2 * x.2)) +
        (∑ x ∈ Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => qform 2 x = 0),
          eZMod 2 (a.1 * x.1 + a.2 * x.2)) = 0 := by
      rw [← hfull]
      simpa using Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun x : ZMod 2 × ZMod 2 => qform 2 x ≠ 0)
        (f := fun x => eZMod 2 (a.1 * x.1 + a.2 * x.2))
    have hzero_sum :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => qform 2 x = 0),
          eZMod 2 (a.1 * x.1 + a.2 * x.2) =
        ∑ t : ZMod 2, eZMod 2 ((a.1 + a.2) * t) := by
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 h
        have h1 := (hq2 x1).mp (Finset.mem_filter.mp hx1).2
        have h2 := (hq2 x2).mp (Finset.mem_filter.mp hx2).2
        exact Prod.ext (by rw [h1, h2, h]) h
      · intro t _
        refine ⟨(t, t), ?_, rfl⟩
        simp [hq2]
      · intro x hx
        have h1 := (hq2 x).mp (Finset.mem_filter.mp hx).2
        rw [h1]; congr 1; ring
    rw [hzero_sum, sum_eZMod_mul] at hcompl
    split_ifs at hcompl ⊢
    · linear_combination hcompl
    · linear_combination hcompl
  rw [singularTerm_prime_eq_zmod, htot]
  have hrew :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 2 × ZMod 2 => a ≠ (0, 0)),
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod 2 × ZMod 2 => qform 2 x ≠ 0),
            eZMod 2 (a.1 * x.1 + a.2 * x.2)) / ((2 : ℕ) : ℂ)) ^ 3 *
          eZMod 2 (-(a.1 * (z.re : ZMod 2) + a.2 * (z.im : ZMod 2))) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 2 × ZMod 2 => a ≠ (0, 0) ∧ a.1 + a.2 = 0),
        ((-2 : ℂ) / 2) ^ 3 * eZMod 2 (-(a.1 * (z.re : ZMod 2) + a.2 * (z.im : ZMod 2))) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ≠ (0, 0)
    · rw [hgauss a ha]
      by_cases hline : a.1 + a.2 = 0
      · simp [ha, hline]
      · simp [ha, hline]
    · simp [ha]
  rw [hrew, ← Finset.mul_sum]
  have hline_bij :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod 2 × ZMod 2 => a ≠ (0, 0) ∧ a.1 + a.2 = 0),
        eZMod 2 (-(a.1 * (z.re : ZMod 2) + a.2 * (z.im : ZMod 2))) =
      ∑ t ∈ Finset.univ.filter (fun t : ZMod 2 => t ≠ 0),
        eZMod 2 ((-((z.re : ZMod 2) + (z.im : ZMod 2))) * t) := by
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro h0
      have h2 : a.2 = 0 := by simpa [h0] using ha.2
      exact ha.1 (Prod.ext h0 h2)
    · intro a1 ha1 a2 ha2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
      have e1 : a1.2 = a1.1 := zmod2_eq_of_add_eq_zero _ _ ha1.2
      have e2 : a2.2 = a2.1 := zmod2_eq_of_add_eq_zero _ _ ha2.2
      exact Prod.ext h (by rw [e1, e2, h])
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(t, t), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ht (congrArg Prod.fst h), zmod2_add_self t⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have ha2 : a.2 = a.1 := zmod2_eq_of_add_eq_zero _ _ ha.2
      rw [ha2]; congr 1; ring
  rw [hline_bij, sum_eZMod_mul_ne_zero]
  simp only [neg_eq_zero]
  split_ifs <;> norm_num

/-- Split prime: `p ≠ 2`, `p ≠ 3`, `IsSquare (3 : ZMod p)`. -/
private lemma singularTerm_prime_split {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hsq : IsSquare (3 : ZMod p)) (z : ZS3) :
    11 ≤ p ∧
    ∃ w1 w2 : ZMod p,
      1 + singularTerm p z =
        (1 + (if w1 = 0 then -(1 : ℂ) / ((p : ℂ) - 1) ^ 2 else (1 : ℂ) / ((p : ℂ) - 1) ^ 3)) *
        (1 + (if w2 = 0 then -(1 : ℂ) / ((p : ℂ) - 1) ^ 2 else (1 : ℂ) / ((p : ℂ) - 1) ^ 3)) := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp11 : 11 ≤ p := by
    have hp5 : p ≠ 5 := by intro h; subst h; rcases hsq with ⟨s, hs⟩; revert s hs; decide
    have hp7 : p ≠ 7 := by intro h; subst h; rcases hsq with ⟨s, hs⟩; revert s hs; decide
    have hge2 := hp.two_le
    by_contra hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hp (by decide)
    · exact hp5 rfl
    · exact absurd hp (by decide)
    · exact hp7 rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  rcases hsq with ⟨s, hs⟩
  have hs2 : s ^ 2 = (3 : ZMod p) := by rw [sq, ← hs]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs2
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast hs2.symm
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0'
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨l1, l2, D, hl_sum, hl_mul, hl_diff, hDne⟩ :
      ∃ l1 l2 D : ZMod p, l1 + l2 = 0 ∧ l1 * l2 = -3 ∧ l2 - l1 = D ∧ D ≠ 0 :=
    ⟨s, -s, -(2 * s), by ring, by linear_combination -hs2, by ring,
      neg_ne_zero.mpr (mul_ne_zero h2ne hsne)⟩
  -- Linear bijection L(x1, x2) = (x1 + l1 * x2, x1 + l2 * x2)
  let L : ZMod p × ZMod p → ZMod p × ZMod p := fun x => (x.1 + l1 * x.2, x.1 + l2 * x.2)
  let Linv : ZMod p × ZMod p → ZMod p × ZMod p := fun y =>
    ((l2 * y.1 - l1 * y.2) / D, (y.2 - y.1) / D)
  have hLinv_L : ∀ x, Linv (L x) = x := by
    intro x; dsimp [L, Linv]; ext
    · field_simp [hDne]; linear_combination x.1 * hl_diff
    · field_simp [hDne]; linear_combination x.2 * hl_diff
  have hL_Linv : ∀ y, L (Linv y) = y := by
    intro y; dsimp [L, Linv]; ext
    · field_simp [hDne]; linear_combination y.1 * hl_diff
    · field_simp [hDne]; linear_combination y.2 * hl_diff
  have hq_L : ∀ x : ZMod p × ZMod p, qform p x = (L x).1 * (L x).2 := by
    intro x; dsimp [qform, L]
    linear_combination -(x.1 * x.2) * hl_sum - (x.2 ^ 2) * hl_mul
  -- Transpose bijection T(b1, b2) = (b1 + b2, l1 * b1 + l2 * b2)
  let T : ZMod p × ZMod p → ZMod p × ZMod p := fun b => (b.1 + b.2, l1 * b.1 + l2 * b.2)
  let Tinv : ZMod p × ZMod p → ZMod p × ZMod p := fun a =>
    ((l2 * a.1 - a.2) / D, (a.2 - l1 * a.1) / D)
  have hTinv_T : ∀ b, Tinv (T b) = b := by
    intro b; dsimp [T, Tinv]; ext
    · field_simp [hDne]; linear_combination b.1 * hl_diff
    · field_simp [hDne]; linear_combination b.2 * hl_diff
  have hT_Tinv : ∀ a, T (Tinv a) = a := by
    intro a; dsimp [T, Tinv]; ext
    · field_simp [hDne]; linear_combination a.1 * hl_diff
    · field_simp [hDne]; linear_combination a.2 * hl_diff
  have hpair : ∀ b x : ZMod p × ZMod p,
      (T b).1 * x.1 + (T b).2 * x.2 = b.1 * (L x).1 + b.2 * (L x).2 := by
    intro b x; dsimp [T, L]; ring
  have hT_zero : ∀ b : ZMod p × ZMod p, T b = (0, 0) ↔ b = (0, 0) := by
    intro b; constructor
    · intro h; have := congrArg Tinv h; rw [hTinv_T] at this; simpa [Tinv] using this
    · rintro rfl; simp [T]
  have htot : qTotientNat p = (p - 1) ^ 2 := by
    rw [qTotientNat_prime_eq_card_zmod]
    have hbij : (Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0)).card =
        ((Finset.univ.filter (fun y : ZMod p => y ≠ 0)) ×ˢ
          (Finset.univ.filter (fun y : ZMod p => y ≠ 0))).card := by
      refine Finset.card_bij (fun x _ => L x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
        rw [hq_L] at hx
        exact ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
      · intro x1 _ x2 _ h
        have := congrArg Linv h; rwa [hLinv_L, hLinv_L] at this
      · intro y hy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨Linv y, ?_, hL_Linv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hq_L, hL_Linv]
        exact mul_ne_zero hy.1 hy.2
    rw [hbij, Finset.card_product, sq]
    have hc : (Finset.univ.filter (fun y : ZMod p => y ≠ 0)).card = p - 1 := by
      have : Finset.univ.filter (fun y : ZMod p => y ≠ 0) = Finset.univ.erase 0 := by
        ext y; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hc]
  have htotC : (qTotientNat p : ℂ) = ((p : ℂ) - 1) ^ 2 := by
    rw [htot, Nat.cast_pow, Nat.cast_sub hp.one_lt.le]; simp
  let cp : ZMod p → ℂ := fun b => if b = 0 then (p : ℂ) - 1 else -1
  have hgauss_T : ∀ b : ZMod p × ZMod p,
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
        eZMod p ((T b).1 * x.1 + (T b).2 * x.2) = cp b.1 * cp b.2 := by
    intro b
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
          eZMod p ((T b).1 * x.1 + (T b).2 * x.2) =
        ∑ y ∈ (Finset.univ.filter (fun y : ZMod p => y ≠ 0)) ×ˢ
              (Finset.univ.filter (fun y : ZMod p => y ≠ 0)),
          eZMod p (b.1 * y.1 + b.2 * y.2) := by
      refine Finset.sum_bij (fun x _ => L x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
        rw [hq_L] at hx
        exact ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩
      · intro x1 _ x2 _ h
        have := congrArg Linv h; rwa [hLinv_L, hLinv_L] at this
      · intro y hy
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨Linv y, ?_, hL_Linv y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hq_L, hL_Linv]
        exact mul_ne_zero hy.1 hy.2
      · intro x _; rw [hpair]
    rw [hbij]
    have hprod :
        ∑ y ∈ (Finset.univ.filter (fun y : ZMod p => y ≠ 0)) ×ˢ
              (Finset.univ.filter (fun y : ZMod p => y ≠ 0)),
          eZMod p (b.1 * y.1 + b.2 * y.2) =
        (∑ y1 ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0), eZMod p (b.1 * y1)) *
        (∑ y2 ∈ Finset.univ.filter (fun y : ZMod p => y ≠ 0), eZMod p (b.2 * y2)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun y _ => eZMod_add p _ _
    rw [hprod, sum_eZMod_mul_ne_zero, sum_eZMod_mul_ne_zero]
  set w := L ((z.re : ZMod p), (z.im : ZMod p))
  refine ⟨hp11, w.1, w.2, ?_⟩
  rw [singularTerm_prime_eq_zmod]
  -- Reindex sum over a ≠ 0 via a = T b with b ≠ 0
  have hsum_b :
      ∑ a ∈ Finset.univ.filter (fun a : ZMod p × ZMod p => a ≠ (0, 0)),
        ((∑ x ∈ Finset.univ.filter (fun x : ZMod p × ZMod p => qform p x ≠ 0),
            eZMod p (a.1 * x.1 + a.2 * x.2)) / (qTotientNat p : ℂ)) ^ 3 *
          eZMod p (-(a.1 * (z.re : ZMod p) + a.2 * (z.im : ZMod p))) =
      ∑ b ∈ Finset.univ.filter (fun b : ZMod p × ZMod p => b ≠ (0, 0)),
        ((cp b.1 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.1 * w.1))) *
        ((cp b.2 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.2 * w.2))) := by
    refine Finset.sum_bij (fun a _ => Tinv a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro h0
      exact ha (by rw [← hT_Tinv a, h0]; simp [T])
    · intro a1 _ a2 _ h
      have := congrArg T h; rwa [hT_Tinv, hT_Tinv] at this
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨T b, ?_, hTinv_T b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hT_zero b).not.mpr hb
    · intro a _
      have haT : a = T (Tinv a) := (hT_Tinv a).symm
      conv_lhs => rw [haT]
      rw [hgauss_T (Tinv a), htotC, hpair (Tinv a) ((z.re : ZMod p), (z.im : ZMod p))]
      have hneg : -((Tinv a).1 * w.1 + (Tinv a).2 * w.2) =
          -((Tinv a).1 * w.1) + -((Tinv a).2 * w.2) := by ring
      rw [hneg, eZMod_add]
      have hdiv_eq : (cp (Tinv a).1 * cp (Tinv a).2 / ((p : ℂ) - 1) ^ 2) ^ 3 =
          (cp (Tinv a).1 / ((p : ℂ) - 1)) ^ 3 * (cp (Tinv a).2 / ((p : ℂ) - 1)) ^ 3 := by
        rw [sq, mul_div_mul_comm, mul_pow]
      rw [hdiv_eq]; ring
  rw [hsum_b]
  have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [sub_re, natCast_re, one_re, zero_re] at hre
    have : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
    linarith
  have hzero_term :
      ((cp 0 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-((0 : ZMod p) * w.1))) *
      ((cp 0 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-((0 : ZMod p) * w.2))) = 1 := by
    dsimp [cp]
    simp [div_self hp1_ne, eZMod_zero]
  have hadd1 :
      1 + ∑ b ∈ Finset.univ.filter (fun b : ZMod p × ZMod p => b ≠ (0, 0)),
        ((cp b.1 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.1 * w.1))) *
        ((cp b.2 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.2 * w.2))) =
      ∑ b : ZMod p × ZMod p,
        ((cp b.1 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.1 * w.1))) *
        ((cp b.2 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.2 * w.2))) := by
    have h := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (f := fun b => ((cp b.1 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.1 * w.1))) *
        ((cp b.2 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b.2 * w.2))))
      (Finset.mem_univ (0, 0))
    have hfe : Finset.univ.filter (fun b : ZMod p × ZMod p => b ≠ (0, 0)) =
        Finset.univ.erase (0, 0) := by ext b; simp
    rw [hfe, ← h, hzero_term]
  rw [hadd1, Fintype.sum_prod_type]
  have hprod_fact :
      ∑ x : ZMod p, ∑ y : ZMod p,
        ((cp x / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(x * w.1))) *
        ((cp y / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(y * w.2))) =
      (∑ x : ZMod p, (cp x / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(x * w.1))) *
      (∑ y : ZMod p, (cp y / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(y * w.2))) :=
    (Finset.sum_mul_sum Finset.univ Finset.univ _ _).symm
  rw [hprod_fact]
  have h1d : ∀ wi : ZMod p,
      ∑ b : ZMod p, (cp b / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b * wi)) =
        1 + (if wi = 0 then -(1 : ℂ) / ((p : ℂ) - 1) ^ 2 else (1 : ℂ) / ((p : ℂ) - 1) ^ 3) := by
    intro wi
    have h := Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod p)))
      (f := fun b => (cp b / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b * wi))) (Finset.mem_univ 0)
    rw [← h]
    have h0 : (cp 0 / ((p : ℂ) - 1)) ^ 3 * eZMod p (-((0 : ZMod p) * wi)) = 1 := by
      dsimp [cp]; simp [div_self hp1_ne, eZMod_zero]
    rw [h0]
    congr 1
    have hfe : Finset.univ.erase (0 : ZMod p) = Finset.univ.filter (fun b : ZMod p => b ≠ 0) := by
      ext b; simp [ne_comm]
    rw [hfe]
    have hsum :
        ∑ b ∈ Finset.univ.filter (fun b : ZMod p => b ≠ 0),
          (cp b / ((p : ℂ) - 1)) ^ 3 * eZMod p (-(b * wi)) =
        ((-1 : ℂ) / ((p : ℂ) - 1)) ^ 3 *
          ∑ b ∈ Finset.univ.filter (fun b : ZMod p => b ≠ 0), eZMod p ((-wi) * b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 : b ≠ 0 := (Finset.mem_filter.mp hb).2
      dsimp [cp]
      rw [if_neg hb0]
      congr 2; ring
    rw [hsum, sum_eZMod_mul_ne_zero]
    simp only [neg_eq_zero]
    split_ifs
    · field_simp [hp1_ne]
    · field_simp [hp1_ne]
  rw [h1d w.1, h1d w.2]

/-! ### Section 6: Universal bounds on `singularTerm` and Euler-product lower bound -/

/-- Correction factor in the absolute bound at the ramified primes 2 and 3. -/
noncomputable def kappa (p : ℕ) : ℝ := if p = 2 then 3 else if p = 3 then 4 / 3 else 1

lemma one_le_kappa (p : ℕ) : 1 ≤ kappa p := by
  unfold kappa; split_ifs <;> norm_num

lemma kappa_nonneg (p : ℕ) : 0 ≤ kappa p := le_trans zero_le_one (one_le_kappa p)

lemma prod_kappa_le (s : Finset ℕ) : ∏ p ∈ s, kappa p ≤ 4 := by
  have hk : ∀ p : ℕ, kappa p =
      (if p = 2 then (3 : ℝ) else 1) * (if p = 3 then (4 / 3 : ℝ) else 1) := by
    intro p; unfold kappa
    by_cases h2 : p = 2
    · subst h2; norm_num
    · by_cases h3 : p = 3
      · subst h3; norm_num
      · simp [h2, h3]
  simp_rw [hk]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  split_ifs <;> norm_num

lemma singularTerm_prime_bounds {p : ℕ} (hp : Nat.Prime p) (z : ZS3) :
    |(singularTerm p z).re| ≤ kappa p / ((p : ℝ) * Real.sqrt (p : ℝ)) ∧
    (p = 2 → (z.re + z.im) % 2 ≠ 0 → (singularTerm p z).re = 1) ∧
    (p = 3 → (3 / 4 : ℝ) ≤ 1 + (singularTerm p z).re) ∧
    (p = 5 → (575 / 576 : ℝ) ≤ 1 + (singularTerm p z).re) ∧
    (p = 7 → (2303 / 2304 : ℝ) ≤ 1 + (singularTerm p z).re) ∧
    (11 ≤ p → 1 - 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 1 + (singularTerm p z).re) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hp_sq_rt : ((p : ℝ) * Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hp_pos.le]; ring
  have hle_of_sq : ∀ c x : ℝ, 0 ≤ c → x ^ 2 ≤ c ^ 2 / (p : ℝ) ^ 3 →
      |x| ≤ c / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    intro c x hc hx
    have h1 : |x| ^ 2 ≤ (c / ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
      rw [sq_abs, div_pow, hp_sq_rt]; exact hx
    have h2 : 0 ≤ c / ((p : ℝ) * Real.sqrt (p : ℝ)) := by positivity
    nlinarith [abs_nonneg x]
  have habs_to_low : ∀ x : ℝ, |x| ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) →
      1 - 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 1 + x := by
    intro x hx; linarith [(abs_le.mp hx).1]
  by_cases hp2 : p = 2
  · subst hp2
    have h2 := singularTerm_two z
    have hre : (singularTerm 2 z).re =
        if (z.re : ZMod 2) + (z.im : ZMod 2) = 0 then (-1 : ℝ) else (1 : ℝ) := by
      rw [h2]; split_ifs <;> norm_num
    have hk : kappa 2 = 3 := by simp [kappa]
    have habs : |(singularTerm 2 z).re| ≤ kappa 2 / (((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) := by
      rw [hk]
      apply hle_of_sq 3 _ (by norm_num)
      rw [hre]; split_ifs <;> norm_num
    refine ⟨habs, fun _ hpar => ?_, by omega, by omega, by omega, by omega⟩
    rw [hre, if_neg]
    intro h0
    have hc : ((z.re + z.im : ℤ) : ZMod 2) = 0 := by push_cast; exact h0
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc
    have hd' : (2 : ℤ) ∣ z.re + z.im := by exact_mod_cast hd
    omega
  by_cases hp3 : p = 3
  · subst hp3
    have h3 := singularTerm_three z
    have hre : (singularTerm 3 z).re =
        if (z.re : ZMod 3) = 0 then (-1 / 4 : ℝ) else (1 / 8 : ℝ) := by
      rw [h3]; split_ifs <;> norm_num
    have hk : kappa 3 = 4 / 3 := by simp [kappa]
    have habs : |(singularTerm 3 z).re| ≤ kappa 3 / (((3 : ℕ) : ℝ) * Real.sqrt ((3 : ℕ) : ℝ)) := by
      rw [hk]
      apply hle_of_sq (4 / 3) _ (by norm_num)
      rw [hre]; split_ifs <;> norm_num
    refine ⟨habs, by omega, fun _ => ?_, by omega, by omega, by omega⟩
    rw [hre]; split_ifs <;> norm_num
  have hk : kappa p = 1 := by simp [kappa, hp2, hp3]
  rw [hk]
  by_cases hsq : IsSquare (3 : ZMod p)
  · rcases singularTerm_prime_split hp hp2 hp3 hsq z with ⟨hp11, w1, w2, hprod⟩
    set d1 : ℝ := if w1 = 0 then -(1 : ℝ) / ((p : ℝ) - 1) ^ 2 else (1 : ℝ) / ((p : ℝ) - 1) ^ 3
    set d2 : ℝ := if w2 = 0 then -(1 : ℝ) / ((p : ℝ) - 1) ^ 2 else (1 : ℝ) / ((p : ℝ) - 1) ^ 3
    have hre : 1 + (singularTerm p z).re = (1 + d1) * (1 + d2) := by
      have hc : 1 + singularTerm p z = (((1 + d1) * (1 + d2) : ℝ) : ℂ) := by
        rw [hprod]
        dsimp [d1, d2]
        split_ifs <;> push_cast <;> rfl
      have := congrArg Complex.re hc
      simpa using this
    have hsr : (singularTerm p z).re = d1 + d2 + d1 * d2 := by linarith
    have hp11r : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
    have hpm1 : (10 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hd1_abs : |d1| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
      dsimp [d1]
      split_ifs
      · rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      · rw [abs_div, abs_one, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hd2_abs : |d2| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
      dsimp [d2]
      split_ifs
      · rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      · rw [abs_div, abs_one, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum_abs : |(singularTerm p z).re| ≤ 21 / (10 * ((p : ℝ) - 1) ^ 2) := by
      rw [hsr]
      have htri : |d1 + d2 + d1 * d2| ≤ |d1| + |d2| + |d1| * |d2| := by
        calc |d1 + d2 + d1 * d2| ≤ |d1 + d2| + |d1 * d2| := abs_add_le _ _
          _ ≤ (|d1| + |d2|) + |d1| * |d2| := by rw [abs_mul]; linarith [abs_add_le d1 d2]
      have hmul : |d1| * |d2| ≤ (1 / ((p : ℝ) - 1) ^ 2) * (1 / ((p : ℝ) - 1) ^ 2) :=
        mul_le_mul hd1_abs hd2_abs (abs_nonneg _) (by positivity)
      have h100 : (10 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hsmall : (1 / ((p : ℝ) - 1) ^ 2) * (1 / ((p : ℝ) - 1) ^ 2) ≤
          (1 / 10) * (1 / ((p : ℝ) - 1) ^ 2) := by
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 10 :=
          one_div_le_one_div_of_le (by norm_num) h100
        nlinarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]
      calc |d1 + d2 + d1 * d2|
          ≤ 1 / ((p : ℝ) - 1) ^ 2 + 1 / ((p : ℝ) - 1) ^ 2 +
              (1 / 10) * (1 / ((p : ℝ) - 1) ^ 2) := by linarith
        _ = 21 / (10 * ((p : ℝ) - 1) ^ 2) := by
            have hne : ((p : ℝ) - 1) ^ 2 ≠ 0 := by positivity
            field_simp [hne]; ring
    have habs : |(singularTerm p z).re| ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      apply hle_of_sq 1 _ (by norm_num)
      rw [one_pow]
      have hsq1 : (singularTerm p z).re ^ 2 ≤ (21 / (10 * ((p : ℝ) - 1) ^ 2)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
      have hsq2 : (21 / (10 * ((p : ℝ) - 1) ^ 2)) ^ 2 ≤ 1 / (p : ℝ) ^ 3 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : 441 * (p : ℝ) ^ 3 ≤ 100 * ((p : ℝ) - 1) ^ 4 := by
          have h1 : (p : ℝ) ^ 4 - 4 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1 =
              ((p : ℝ) - 1) ^ 4 := by ring
          rw [← h1]
          nlinarith [sq_nonneg ((p : ℝ) - 11)]
        linarith
      exact hsq1.trans hsq2
    exact ⟨habs, fun h => absurd h hp2, fun h => absurd h hp3, by omega, by omega,
      fun _ => habs_to_low _ habs⟩
  · have hin := singularTerm_prime_inert hp (inert_of_not_isSquare_three hp hsq) z
    have hre : (singularTerm p z).re =
        if (z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0 then
          -(1 : ℝ) / ((p : ℝ) ^ 2 - 1) ^ 2
        else
          (1 : ℝ) / ((p : ℝ) ^ 2 - 1) ^ 3 := by
      rw [hin]
      split_ifs
      · have : (-(1 : ℂ) / ((p : ℂ) ^ 2 - 1) ^ 2) =
            ((-(1 : ℝ) / ((p : ℝ) ^ 2 - 1) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
      · have : ((1 : ℂ) / ((p : ℂ) ^ 2 - 1) ^ 3) =
            (((1 : ℝ) / ((p : ℝ) ^ 2 - 1) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
    have habs : |(singularTerm p z).re| ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      apply hle_of_sq 1 _ (by norm_num)
      rw [one_pow, hre]
      have hpoly : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2 - 1) ^ 4 := by
        have h1 : (3 : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
        have h2 : (p : ℝ) ≤ (p : ℝ) ^ 2 - 1 := by nlinarith
        have h3 : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2 - 1) ^ 3 :=
          pow_le_pow_left₀ (by linarith) h2 3
        nlinarith [pow_pos hden_pos 3]
      split_ifs
      · rw [neg_div, neg_sq, one_div_pow, ← pow_mul]
        exact one_div_le_one_div_of_le (pow_pos hp_pos 3) hpoly
      · rw [one_div_pow, ← pow_mul]
        have hpoly6 : (p : ℝ) ^ 3 ≤ ((p : ℝ) ^ 2 - 1) ^ 6 := by
          have h1 : (1 : ℝ) ≤ ((p : ℝ) ^ 2 - 1) ^ 2 := by nlinarith
          nlinarith [pow_pos hden_pos 4]
        exact one_div_le_one_div_of_le (pow_pos hp_pos 3) hpoly6
    refine ⟨habs, fun h => absurd h hp2, fun h => absurd h hp3, ?_, ?_,
      fun _ => habs_to_low _ habs⟩
    · intro h; subst h; rw [hre]; split_ifs <;> norm_num
    · intro h; subst h; rw [hre]; split_ifs <;> norm_num

lemma abs_singularTerm_re_le (q : ℕ) (hq : 1 ≤ q) (z : ZS3) :
    |(singularTerm q z).re| ≤ 4 / ((q : ℝ) * Real.sqrt (q : ℝ)) := by
  by_cases hsf : Squarefree q
  · -- Induction on the number of prime factors of squarefree q
    have hprod_eq : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
        singularTerm (∏ p ∈ s, p) z = ∏ p ∈ s, singularTerm p z := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [singularTerm_one]
      | insert p s hp_not ih =>
        intro hpr
        have hp : Nat.Prime p := hpr p (Finset.mem_insert_self p s)
        have hs : ∀ r ∈ s, Nat.Prime r := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
          refine Nat.Coprime.prod_right fun r hr => ?_
          have hrp := hs r hr
          exact (hp.coprime_iff_not_dvd).mpr fun hd =>
            hp_not (((Nat.prime_dvd_prime_iff_eq hp hrp).mp hd) ▸ hr)
        have hprod_pos : 1 ≤ ∏ r ∈ s, r :=
          Finset.one_le_prod' fun r hr => (hs r hr).one_lt.le
        rw [Finset.prod_insert hp_not, singularTerm_mul hcop hp.one_lt.le hprod_pos z,
          ih hs, Finset.prod_insert hp_not]
    have hq_eq : ∏ p ∈ q.primeFactors, p = q :=
      Nat.prod_primeFactors_of_squarefree hsf
    have hre_prod : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
        (∏ p ∈ s, singularTerm p z).re = ∏ p ∈ s, (singularTerm p z).re := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p s hp_not ih =>
        intro hpr
        have hp : Nat.Prime p := hpr p (Finset.mem_insert_self p s)
        have hs : ∀ r ∈ s, Nat.Prime r := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
        rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, Complex.mul_re,
          singularTerm_im_eq_zero p hp.one_lt.le z, zero_mul, sub_zero, ih hs]
    have hpr : ∀ p ∈ q.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hre : (singularTerm q z).re = ∏ p ∈ q.primeFactors, (singularTerm p z).re := by
      conv_lhs => rw [← hq_eq]
      rw [hprod_eq q.primeFactors hpr, hre_prod q.primeFactors hpr]
    rw [hre, Finset.abs_prod]
    have hle : ∏ p ∈ q.primeFactors, |(singularTerm p z).re| ≤
        ∏ p ∈ q.primeFactors, (kappa p / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
          ∏ p ∈ s, |(singularTerm p z).re| ≤
          ∏ p ∈ s, (kappa p / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hps ih =>
          intro hpr'
          rw [Finset.prod_insert hps, Finset.prod_insert hps]
          exact mul_le_mul (singularTerm_prime_bounds (hpr' p (Finset.mem_insert_self p s)) z).1
            (ih fun r hr => hpr' r (Finset.mem_insert_of_mem hr))
            (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (div_nonneg (kappa_nonneg p) (by positivity))
      exact hprod_le q.primeFactors hpr
    have hsplit_k : ∀ s : Finset ℕ,
        ∏ p ∈ s, (kappa p / ((p : ℝ) * Real.sqrt (p : ℝ))) =
          (∏ p ∈ s, kappa p) * ∏ p ∈ s, (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      intro s
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ => by ring
    have hprod_rhs : ∀ s : Finset ℕ,
        ∏ p ∈ s, (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) =
          1 / (((∏ p ∈ s, p : ℕ) : ℝ) * Real.sqrt (((∏ p ∈ s, p : ℕ) : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp_not ih =>
        rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, ih, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg _)]
        ring
    rw [hsplit_k, hprod_rhs, hq_eq] at hle
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnn : (0 : ℝ) ≤ 1 / ((q : ℝ) * Real.sqrt (q : ℝ)) := by positivity
    have hk4 := prod_kappa_le q.primeFactors
    calc ∏ p ∈ q.primeFactors, |(singularTerm p z).re|
        ≤ (∏ p ∈ q.primeFactors, kappa p) * (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) := hle
      _ ≤ 4 * (1 / ((q : ℝ) * Real.sqrt (q : ℝ))) := mul_le_mul_of_nonneg_right hk4 hnn
      _ = 4 / ((q : ℝ) * Real.sqrt (q : ℝ)) := by ring
  · rw [singularTerm_eq_zero_of_not_squarefree hq hsf z]
    simp only [zero_re, abs_zero]
    positivity

private lemma telescoping_inv_mul_sqrt (Q N : ℕ) (hQ : 1 ≤ Q) :
    ∑ n ∈ Finset.Icc (Q + 1) N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      2 / Real.sqrt (Q : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hs1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
    have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hle : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
    have hdiff_sq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
      have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      nlinarith [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
    have hrew : 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) =
        2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
      have hne1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := hs1.ne'
      have hne2 : Real.sqrt (n : ℝ) ≠ 0 := hs2.ne'
      have hne3 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2, hne3]
      linarith
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hle hs2.le
        rwa [Real.mul_self_sqrt hn_pos.le] at this
      have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        linarith
      nlinarith [mul_pos hs1 hs2]
    linarith
  have hsum_le :
      ∑ n ∈ Finset.Icc (Q + 1) N, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc (Q + 1) N, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) :=
    Finset.sum_le_sum fun n hn => hstep n (by have := (Finset.mem_Icc.mp hn).1; omega)
  have htel : ∀ M : ℕ,
      ∑ n ∈ Finset.Icc (Q + 1) M, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) ≤
        2 / Real.sqrt (Q : ℝ) := by
    intro M
    by_cases hQM : M ≤ Q
    · have hemp : Finset.Icc (Q + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
    · push_neg at hQM
      -- Exact telescoping by induction on M ≥ Q + 1
      have hexact : ∀ k : ℕ,
          ∑ n ∈ Finset.Icc (Q + 1) (Q + k),
            (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
            2 / Real.sqrt (Q : ℝ) - 2 / Real.sqrt ((Q + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero =>
          have hemp : Finset.Icc (Q + 1) (Q + 0) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; simp
        | succ k ih =>
          have hIcc : Finset.Icc (Q + 1) (Q + (k + 1)) =
              insert (Q + k + 1) (Finset.Icc (Q + 1) (Q + k)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih]
          have hsub : Q + k + 1 - 1 = Q + k := by omega
          rw [hsub]
          have hadd : Q + (k + 1) = Q + k + 1 := by omega
          rw [hadd]
          ring
      have hM : M = Q + (M - Q) := by omega
      rw [hM, hexact (M - Q)]
      have : 0 ≤ 2 / Real.sqrt ((Q + (M - Q) : ℕ) : ℝ) := by positivity
      linarith
  exact hsum_le.trans (htel N)

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 := ha0 x (Finset.mem_insert_self x s)
    have hx1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma squarefree_prod_primes (s : Finset ℕ) (hpr : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp_not ih =>
    have hp := hpr p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, Nat.Prime r := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (hp.coprime_iff_not_dvd).mpr fun hd =>
          hp_not (((Nat.prime_dvd_prime_iff_eq hp (hs' r hr)).mp hd) ▸ hr)
    rw [Finset.prod_insert hp_not]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩

lemma euler_prod_lower_bound (Q : ℕ) (hQ : 1600 ≤ Q) (z : ZS3)
    (hpar : (z.re + z.im) % 2 ≠ 0) :
    (2 / 5 : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 + (singularTerm p z).re) := by
  set P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  let small : Finset ℕ := {2, 3, 5, 7}
  have hsmall_sub : small ⊆ P := by
    intro p hp
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, by decide⟩
    · exact ⟨⟨by omega, by omega⟩, by decide⟩
    · exact ⟨⟨by omega, by omega⟩, by decide⟩
    · exact ⟨⟨by omega, by omega⟩, by decide⟩
  set large : Finset ℕ := P \ small
  have hdisj : Disjoint small large := disjoint_sdiff_self_right
  have hunion : small ∪ large = P := Finset.union_sdiff_of_subset hsmall_sub
  rw [← hunion, Finset.prod_union hdisj]
  have hsmall_ge : (6 / 5 : ℝ) ≤ ∏ p ∈ small, (1 + (singularTerm p z).re) := by
    have hprod4 : ∏ p ∈ small, (1 + (singularTerm p z).re) =
        (1 + (singularTerm 2 z).re) * ((1 + (singularTerm 3 z).re) *
        ((1 + (singularTerm 5 z).re) * (1 + (singularTerm 7 z).re))) := by
      simp [small]
    rw [hprod4]
    have h2 : (singularTerm 2 z).re = 1 :=
      (singularTerm_prime_bounds (by decide : Nat.Prime 2) z).2.1 rfl hpar
    have h3 := (singularTerm_prime_bounds (by decide : Nat.Prime 3) z).2.2.1 rfl
    have h5 := (singularTerm_prime_bounds (by decide : Nat.Prime 5) z).2.2.2.1 rfl
    have h7 := (singularTerm_prime_bounds (by decide : Nat.Prime 7) z).2.2.2.2.1 rfl
    have h57 : (575 / 576 : ℝ) * (2303 / 2304) ≤
        (1 + (singularTerm 5 z).re) * (1 + (singularTerm 7 z).re) :=
      mul_le_mul h5 h7 (by norm_num) (by linarith)
    have h357 : (3 / 4 : ℝ) * ((575 / 576) * (2303 / 2304)) ≤
        (1 + (singularTerm 3 z).re) * ((1 + (singularTerm 5 z).re) * (1 + (singularTerm 7 z).re)) :=
      mul_le_mul h3 h57 (by norm_num) (by linarith)
    rw [h2]
    linarith
  have hlarge_ge11 : ∀ p ∈ large, 11 ≤ p := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpns⟩
    have hpp := (Finset.mem_filter.mp hpP).2
    simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hpns
    have hge2 := hpp.two_le
    by_contra hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpns.1 rfl
    · exact hpns.2.1 rfl
    · exact absurd hpp (by decide)
    · exact hpns.2.2.1 rfl
    · exact absurd hpp (by decide)
    · exact hpns.2.2.2 rfl
    · exact absurd hpp (by decide)
    · exact absurd hpp (by decide)
    · exact absurd hpp (by decide)
  have hnn_p : ∀ r : ℕ, 11 ≤ r → 0 ≤ 1 - (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    intro r hr
    have hr11 : (11 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsr : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (r : ℝ) by linarith)
      simpa using this
    have : (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_mul_of_one_le_of_one_le (by linarith) hsr
    linarith
  have hlarge_ge : (1 / 3 : ℝ) ≤ ∏ p ∈ large, (1 + (singularTerm p z).re) := by
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 11 ≤ p) →
        ∏ p ∈ s, (1 - (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) ≤
        ∏ p ∈ s, (1 + (singularTerm p z).re) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert p s hps ih =>
        intro hs
        have ⟨hpp, h11⟩ := hs p (Finset.mem_insert_self p s)
        have hs' : ∀ r ∈ s, Nat.Prime r ∧ 11 ≤ r := fun r hr => hs r (Finset.mem_insert_of_mem hr)
        rw [Finset.prod_insert hps, Finset.prod_insert hps]
        have hle_p := (singularTerm_prime_bounds hpp z).2.2.2.2.2 h11
        have hprod_nn : 0 ≤ ∏ r ∈ s, (1 - (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
          Finset.prod_nonneg fun r hr => hnn_p r (hs' r hr).2
        have h1p_nn : 0 ≤ 1 + (singularTerm p z).re := (hnn_p p h11).trans hle_p
        exact mul_le_mul hle_p (ih hs') hprod_nn h1p_nn
    have hstep1 := hgen large fun p hp =>
      ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2, hlarge_ge11 p hp⟩
    have hstep2 : 1 - ∑ p ∈ large, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        ∏ p ∈ large, (1 - (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
      prod_one_sub_ge_one_sub_sum large _ (fun _ _ => by positivity) fun p hp => by
        linarith [hnn_p p (hlarge_ge11 p hp)]
    have hsub_icc : large ⊆ Finset.Icc 11 Q := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨hlarge_ge11 p hp, (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2⟩
    have hsum_le : ∑ p ∈ large, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 / 3 := by
      calc ∑ p ∈ large, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))
          ≤ ∑ n ∈ Finset.Icc 11 Q, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun _ _ _ => by positivity
        _ ≤ 2 / Real.sqrt (10 : ℝ) := telescoping_inv_mul_sqrt 10 Q (by omega)
        _ ≤ 2 / 3 := by
            have h3 : (3 : ℝ) ≤ Real.sqrt (10 : ℝ) := by
              have := Real.sqrt_le_sqrt (show (9 : ℝ) ≤ 10 by norm_num)
              rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
    linarith
  have hmul := mul_le_mul hsmall_ge hlarge_ge (by norm_num) (by linarith)
  linarith

theorem singularSeries_lower_bound (Q : ℕ) (hQ : 1600 ≤ Q) (z : ZS3)
    (hpar : (z.re + z.im) % 2 ≠ 0) :
    (1 / 5 : ℝ) ≤ (singularSeries Q z).re ∧ (singularSeries Q z).im = 0 := by
  refine ⟨?_, singularSeries_im_eq_zero Q z⟩
  set P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  have hprod_expand :
      ∏ p ∈ P, (1 + (singularTerm p z).re) =
      ∑ s ∈ P.powerset, (singularTerm (∏ p ∈ s, p) z).re := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
    have hmul_s : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
        (singularTerm (∏ p ∈ t, p) z).re = ∏ p ∈ t, (singularTerm p z).re := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp [singularTerm_one]
      | insert p t hpt ih =>
        intro ht
        have hp : Nat.Prime p := ht p (Finset.mem_insert_self p t)
        have ht' : ∀ r ∈ t, Nat.Prime r := fun r hr => ht r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime p (∏ r ∈ t, r) := by
          refine Nat.Coprime.prod_right fun r hr => ?_
          exact (hp.coprime_iff_not_dvd).mpr fun hd =>
            hpt (((Nat.prime_dvd_prime_iff_eq hp (ht' r hr)).mp hd) ▸ hr)
        have hpos : 1 ≤ ∏ r ∈ t, r := Finset.one_le_prod fun r hr => (ht' r hr).one_lt.le
        rw [Finset.prod_insert hpt, singularTerm_mul hcop hp.one_lt.le hpos z, Complex.mul_re,
          singularTerm_im_eq_zero p hp.one_lt.le z, zero_mul, sub_zero, ih ht',
          Finset.prod_insert hpt]
    exact (hmul_s s hpr).symm
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 h
    have hpr1 : ∀ p ∈ s1, Nat.Prime p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hs1 hp)).2
    have hpr2 : ∀ p ∈ s2, Nat.Prime p := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hs2 hp)).2
    ext p
    have hd1 : ∀ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r) → (p ∈ s ↔ Nat.Prime p ∧ p ∣ ∏ r ∈ s, r) := by
      intro s hs
      constructor
      · intro hps; exact ⟨hs p hps, Finset.dvd_prod_of_mem _ hps⟩
      · rintro ⟨hp, hdvd⟩
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hdvd
          exact absurd hdvd hp.not_dvd_one
        | insert r s hrs ih =>
          rw [Finset.prod_insert hrs] at hdvd
          rcases hp.dvd_mul.mp hdvd with hpr | hps
          · rw [(Nat.prime_dvd_prime_iff_eq hp (hs r (Finset.mem_insert_self r s))).mp hpr]
            exact Finset.mem_insert_self r s
          · exact Finset.mem_insert_of_mem (ih (fun t ht => hs t (Finset.mem_insert_of_mem ht)) hps)
    have hprod_eq_12 : ∏ r ∈ s1, r = ∏ r ∈ s2, r := h
    rw [hd1 s1 hpr1, hd1 s2 hpr2, hprod_eq_12]
  set S : Finset ℕ := P.powerset.image (fun s => ∏ p ∈ s, p)
  have hprod_S : ∏ p ∈ P, (1 + (singularTerm p z).re) = ∑ q ∈ S, (singularTerm q z).re := by
    rw [hprod_expand]
    exact (Finset.sum_image (f := fun q => (singularTerm q z).re) hinj).symm
  have hS_pos : ∀ q ∈ S, 1 ≤ q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    exact Finset.one_le_prod fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2.one_lt.le
  have hsq_mem_S : ∀ q ∈ Finset.Icc 1 Q, Squarefree q → q ∈ S := by
    intro q hq hsf
    rw [Finset.mem_image]
    refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsf⟩
    rw [Finset.mem_powerset]
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hq_le := (Finset.mem_Icc.mp hq).2
    have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
    exact ⟨⟨hpp.one_lt.le, (Nat.le_of_dvd hq_pos hdvd).trans hq_le⟩, hpp⟩
  have hser_re : (singularSeries Q z).re = ∑ q ∈ S.filter (fun q => q ≤ Q), (singularTerm q z).re := by
    rw [singularSeries_eq_sum_singularTerm, Complex.re_sum]
    have h1 : ∑ q ∈ Finset.Icc 1 Q, (singularTerm q z).re =
        ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (singularTerm q z).re := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hsf : Squarefree q
      · simp [hsf]
      · simp [hsf, singularTerm_eq_zero_of_not_squarefree (Finset.mem_Icc.mp hq).1 hsf z]
    rw [h1]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsf⟩
      exact ⟨hsq_mem_S q (Finset.mem_Icc.mpr ⟨h1, h2⟩) hsf, h2⟩
    · rintro ⟨hqS, hle⟩
      refine ⟨⟨hS_pos q hqS, hle⟩, ?_⟩
      rcases Finset.mem_image.mp hqS with ⟨s, hs, rfl⟩
      exact squarefree_prod_primes s fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
  have hdiff :
      ∏ p ∈ P, (1 + (singularTerm p z).re) - (singularSeries Q z).re =
        ∑ q ∈ S.filter (fun q => ¬ q ≤ Q), (singularTerm q z).re := by
    rw [hprod_S, hser_re]
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ Q)
      (fun q => (singularTerm q z).re)
    linarith
  set Nmax := S.sup id
  have htail_sub : S.filter (fun q => ¬ q ≤ Q) ⊆ Finset.Icc (Q + 1) Nmax := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hgt⟩
    rw [Finset.mem_Icc]
    exact ⟨by omega, Finset.le_sup (f := id) hqS⟩
  have htail_bound :
      |∏ p ∈ P, (1 + (singularTerm p z).re) - (singularSeries Q z).re| ≤ 1 / 5 := by
    rw [hdiff]
    calc |∑ q ∈ S.filter (fun q => ¬ q ≤ Q), (singularTerm q z).re|
        ≤ ∑ q ∈ S.filter (fun q => ¬ q ≤ Q), |(singularTerm q z).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S.filter (fun q => ¬ q ≤ Q), (4 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ)) :=
          Finset.sum_le_sum fun q hq =>
            abs_singularTerm_re_le q (hS_pos q (Finset.mem_filter.mp hq).1) z
      _ ≤ ∑ q ∈ Finset.Icc (Q + 1) Nmax, (4 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun _ _ _ => by positivity
      _ = 4 * ∑ q ∈ Finset.Icc (Q + 1) Nmax, (1 : ℝ) / ((q : ℝ) * Real.sqrt (q : ℝ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ ≤ 4 * (2 / Real.sqrt (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (telescoping_inv_mul_sqrt Q Nmax (by omega)) (by norm_num)
      _ ≤ 1 / 5 := by
          have h40 : (40 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
            have : Real.sqrt (1600 : ℝ) ≤ Real.sqrt (Q : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast hQ)
            rw [show (1600 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
            exact this
          have h20 : 2 / Real.sqrt (Q : ℝ) ≤ 1 / 20 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
  have hprod_low := euler_prod_lower_bound Q hQ z hpar
  linarith [(abs_le.mp htail_bound).2]

end ZS3Mitsui

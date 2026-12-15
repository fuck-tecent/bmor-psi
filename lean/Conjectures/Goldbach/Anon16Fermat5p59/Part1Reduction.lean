import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part022
import Conjectures.Goldbach.Anon16Fermat5p13.BGolden

/- Adapted from Anon16Fermat5p43.BArithmetic, reusing the
   quartic identities and rebalancing from bangbangcow, Part022. -/
namespace F559Arithmetic
open F511Arithmetic
variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^59) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz13 : (p : ℤ) ∣ z^59 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz13
  rw [← hprim]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem five_dvd_sum (he : x^5+y^5 = z^59) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
  have hp : (5 : ℤ) ∣ (x+y)*H x y := by
    rw [factor, he]
    exact dvd_pow hz (by decide)
  rcases prime_five.dvd_or_dvd hp with hs|hh
  · exact hs
  · apply prime_five.dvd_of_dvd_pow (n := 4)
    have h : (x+y)^4 = H x y + 5*(x^3*y + x^2*y^2 + x*y^3) := by
      unfold H
      ring
    rw [h]
    exact dvd_add hh (dvd_mul_right _ _)

private theorem coprime_of_common_five {u v : ℤ} (h : ¬ (5 : ℤ) ∣ u ∨ ¬ (5 : ℤ) ∣ v)
    (hd : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ 5) : IsCoprime u v := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hu := Int.gcd_dvd_left u v
  have hv := Int.gcd_dvd_right u v
  have hd5 : u.gcd v ∣ 5 := Int.natCast_dvd_ofNat.mp (hd _ hu hv)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5 with he|he
  · exact he
  · rw [he] at hu hv
    exact False.elim (h.elim (fun h' => h' hu) (fun h' => h' hv))

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^59)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 59)
  rw [← he, ← factor]
  exact dvd_mul_of_dvd_left hs _

theorem power59_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^59) : ∃ a : ℤ, u = a^59 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^59 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a^59) (b^59)) : IsCoprime a b :=
  (h.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 59 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self b (by decide : 59 ≠ 0))

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^59) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ x+y = a^59 ∧ H x y = b^59) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ 5*(x+y) = a^59 ∧ H x y = 5*b^59) := by
  have hxy := F559Arithmetic.coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (F559Arithmetic.five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^59 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := power59_of_product hc hp
    obtain ⟨b, hb⟩ := power59_of_product hc.symm ((mul_comm _ _).trans hp)
    rw [ha, hb] at hc
    exact Or.inr ⟨hz, a, b, F559Arithmetic.coprime_roots hc, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := F559Arithmetic.coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := power59_of_product hc hf
    obtain ⟨b, hb⟩ := power59_of_product hc.symm ((mul_comm _ _).trans hf)
    rw [ha, hb] at hc
    exact Or.inl ⟨hz, a, b, F559Arithmetic.coprime_roots hc, ha, hb⟩

end F559Arithmetic

namespace Fermat559

open Fermat511

theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 59) (hh : H5 x y = b ^ 59) :
    (5 * (x ^ 2 + y ^ 2) / a ^ 118) ^ 2 = 20 * (b / a ^ 4) ^ 59 + 5 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination 5 * h

theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 59) (hh : H5 x y = b ^ 59) :
    b / a ^ 4 ≠ 1 := by
  intro hb
  have hb' : b = a ^ 4 := by
    simpa using (div_eq_iff (pow_ne_zero 4 ha)).1 hb
  have hi := h5_id x y
  rw [hh, hb', hs] at hi
  have he : (x ^ 2 + y ^ 2) ^ 2 = ((x + y) ^ 2) ^ 2 := by
    rw [hs]
    linear_combination hi / 5
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have heq : x ^ 2 + y ^ 2 = (x + y) ^ 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h => by nlinarith [sq_nonneg (x + y)])
  exact hxy (by nlinarith [heq])

abbrev C59Affine : Prop :=
  ∀ u v : ℚ, v ^ 2 = 20 * u ^ 59 + 5 → u = 1

variable {x y z : ℤ}

theorem sum_ne_zero (hn : x*y*z ≠ 0) (he : x^5+y^5 = z^59) : x+y ≠ 0 := by
  have h : (x+y) * F511Arithmetic.H x y ≠ 0 := by
    rw [F511Arithmetic.factor, he]
    exact pow_ne_zero 59 (right_ne_zero_of_mul hn)
  exact left_ne_zero_of_mul h

/-- This variant can be used if the ramified branch is handled directly. -/
abbrev NoRamified : Prop :=
  ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → (5:ℤ) ∣ z → x^5+y^5 ≠ z^59

theorem from_C59_and_branch (hC : C59Affine) (hR : NoRamified) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^59) := by
  intro x y z hg hn he
  rcases F559Arithmetic.split hg he with ⟨_, a, b, _, ha, hb⟩ | hr
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      norm_num at ha
      exact Fermat559.sum_ne_zero hn he ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^59 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
    have hsQ : (x:ℚ)+(y:ℚ) = (a:ℚ)^59 := by exact_mod_cast ha
    exact Fermat559.unramified_one_impossible haQ hxy hsQ hbQ (hC _ _ (Fermat559.unramified_map haQ hsQ hbQ))
  · exact hR x y z hg hn hr.1 he

end Fermat559

namespace F559Arithmetic
open F511Arithmetic

theorem H_pos {x y : ℤ} (hn : x*y ≠ 0) : 0 < H x y := by
  have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hn)
  unfold H
  nlinarith [sq_pos_of_pos hx, sq_nonneg (y^2), sq_nonneg (x^2-x*y), sq_nonneg (y^2-x*y)]

theorem b_pos {b : ℤ} (h : 0 < b^59) : 0 < b := by
  apply (Odd.strictMono_pow (by decide : Odd 59)).lt_iff_lt.mp
  simpa using h

private theorem mod5 {b t c : ℤ} (ht : ¬ (5:ℤ) ∣ t) (hh : b^59 = t^4+5*c) :
    (5:ℤ) ∣ b-1 := by
  have nz : (t : ZMod 5) ≠ 0 := by
    intro h
    exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp h)
  have eq : (b : ZMod 5)^59 = (t : ZMod 5)^4 := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, add_zero]
      using congrArg (fun n : ℤ => (n : ZMod 5)) hh
  have finite : ∀ a d : ZMod 5, d ≠ 0 → a^59 = d^4 → a = 1 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b-1) 5).mp
  rw [Int.cast_sub, Int.cast_one, finite _ _ nz eq, sub_self]

theorem unramified_residue {x y b : ℤ} (hs : ¬ (5 : ℤ) ∣ x+y) (hh : H x y = b^59) :
    (5 : ℤ) ∣ b-1 := by
  apply mod5 (c := -(x^3*y + x^2*y^2 + x*y^3)) hs
  rw [← hh]
  unfold H
  ring

theorem ramified_residue {x y u b : ℤ} (hc : IsCoprime x y)
    (hs : x+y = 5^58*u^59) (hh : H x y = 5*b^59) : (5 : ℤ) ∣ b-1 := by
  have hs5 : (5 : ℤ) ∣ x+y := by
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 58 ≠ 0)) _
  have hy : ¬ (5:ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hc).isUnit_of_dvd' hs5 h)
  let q := x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3
  apply mod5 (c := 5^56*u^59*q) hy
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  rw [← hh]
  calc
    H x y = 5*y^4 + (x+y)*q := by unfold H q; ring
    _ = _ := by rw [hs]; ring

end F559Arithmetic

namespace Fermat559

open F559Arithmetic F511Arithmetic

structure DWitness (u b v w : ℤ) : Prop where
  nz : u ≠ 0
  coprime : IsCoprime u b
  bpos : 0 < b
  b5 : (5:ℤ) ∣ b-1
  vpos : 0 < v
  curve : v^2 = 4*b^59 + 5^231*u^236
  square : w^2 = 2*v - 5^116*u^118
  nontrivial : w^2 ≠ 5^116*u^118

theorem from_D_integral (hD : ∀ u b v w : ℤ, ¬ DWitness u b v w) : NoRamified := by
  intro x y z hg hn h5 he
  have hxy : x*y ≠ 0 := left_ne_zero_of_mul hn
  have hs := Fermat559.sum_ne_zero hn he
  have hv : 0 < x^2+y^2 := by
    have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hxy)
    exact add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  have hd : (x-y)^2 = 2*(x^2+y^2) - (x+y)^2 := by ring
  have hnt : (x-y)^2 ≠ (x+y)^2 := by
    intro eq
    exact hxy (by nlinarith)
  have hc := F511Arithmetic.curve x y
  have hpos := H_pos hxy
  rcases F559Arithmetic.split hg he with hs' | ⟨_,a,b,hab,ha,hb⟩
  · exact hs'.1 h5
  · have ha5 : (5 : ℤ) ∣ a := prime_five.dvd_of_dvd_pow (n := 59) (by rw [←ha]; exact dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := ha5
    have hu : x+y = 5^58*u^59 := by
      apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
      rw [ha]
      ring
    have huz : u ≠ 0 := fun h => hs (by rw [hu,h]; norm_num)
    have hub : IsCoprime u b := hab.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
    have hb5 := ramified_residue (F559Arithmetic.coprime_xy hg he) hu hb
    rw [hb] at hpos
    have hbp : 0 < b := b_pos (by linarith)
    rw [hu, hb] at hc
    rw [hu] at hd hnt
    apply hD u b (x^2+y^2) (x-y)
    refine ⟨huz,hub,hbp,hb5,hv,?_,?_,?_⟩
    · apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
      linear_combination hc
    · linear_combination hd
    · exact fun eq => hnt (by rw [eq]; ring)

end Fermat559

/- Adapted from Anon16Fermat5p37.Part2Golden, which follows kkkkkkyle, Anon16Fermat5p13.BGolden, BTests and BTwist,
   commit 01d27d29b050b3fcee363eeaadba7c791710b2ff. -/

namespace F559Golden
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 59) (z : G), x * p^a.val = z^59

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 58
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^59
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 58 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^59
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨58,z*p,?_⟩
    change x*p^58 = (z*p)^59
    rw [mul_pow, ← he, pow_succ' p 58, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^59
    rw [← he, show p^a.val = p*p^(a.val-1) by rw [←pow_succ', Nat.sub_add_cancel (by omega)]]
    rw [←mul_assoc, mul_assoc x (p-1) p, mul_comm (p-1) p, pinv, mul_one]

private theorem smaller {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1) :
    (a+b).natAbs < a.natAbs ∨ (b-a).natAbs < b.natAbs := by
  by_contra! hn
  have hlo : -1 ≤ a*a+a*b-b*b := by omega
  have hhi : a*a+a*b-b*b ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb
  · have h : a ≤ 2*b := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a-b ≤ 0 by omega) (show a+b ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show a+2 ≤ 0 by omega) (show b ≤ 0 by omega)]
  · have h : 2*(-a) ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ b+a by omega) (show 0 ≤ b-a by omega),
      mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) (show 0 ≤ b-2 by omega)]
  · have h : b ≤ -2*a := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show b+a ≤ 0 by omega) (show b-a ≤ 0 by omega),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) (show b+2 ≤ 0 by omega)]
  · have h : 2*b ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega),
      mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b by omega)]

private theorem good_unit (x : G) (hx : IsUnit x) : Good x := by
  have hp : IsUnit p := isUnit_iff_exists_inv.mpr ⟨_,pinv⟩
  have hi : IsUnit (p-1) := isUnit_iff_exists_inv.mpr ⟨p, mul_comm p _ ▸ pinv⟩
  induction x using WellFounded.induction
    (measure (fun y : G => y.re.natAbs + y.im.natAbs)).wf with
  | h x ih =>
    obtain ⟨a,b⟩ := x
    have h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 := by
      simpa only [norm_def, one_mul] using
        Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hx)
    by_cases hb : b = 0
    · subst b
      simp only [mul_zero, add_zero, sub_zero] at h
      have ha : IsUnit a := isUnit_of_mul_isUnit_left (Int.isUnit_iff.mpr h)
      rcases Int.isUnit_iff.mp ha with e|e
      · subst a
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^59; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^59; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨58, p, by change p*p^58 = p^59; ring⟩
      · subst b
        exact ⟨58, -p, by change (-p)*p^58 = (-p)^59; ring⟩
    rcases smaller ha hb h with hs|hs
    · apply down
      apply ih _ _ (hx.mul hp)
      change ((⟨a,b⟩:G)*p).re.natAbs + ((⟨a,b⟩:G)*p).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega
    · apply up
      apply ih _ _ (hx.mul hi)
      change ((⟨a,b⟩:G)*(p-1)).re.natAbs +
        ((⟨a,b⟩:G)*(p-1)).im.natAbs < a.natAbs+b.natAbs
      simp [p]
      omega

theorem unit59 (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 59) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^59 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^59)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^59*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^59 ∣ x := by
    have hp : IsCoprime (d^59) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 59
  have h2 : x ∣ d^59 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^59 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 59))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^59) :
    ∃ (a : Fin 59) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^59 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^59 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (F513Golden.bezout _ _)
  obtain ⟨a,z,hz⟩ := unit59 u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩

end F559Golden

namespace F559Twist

open Fermat559
abbrev Golden := QuadraticAlgebra ℤ 1 1
abbrev phi : Golden := QuadraticAlgebra.omega
def alpha (u v : ℤ) : Golden := ⟨(v - 5^115*u^118)/2, 5^115*u^118⟩

variable {q : ℕ} {a : Fin 59} {u b v w : ℤ} {β : Golden}

theorem parity (hd : DWitness u b v w) : (2:ℤ) ∣ v - 5^115*u^118 := by
  have hc : (v:ZMod 2)^2 = 4*(b:ZMod 2)^59 + 5^231*(u:ZMod 2)^236 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod 2)) hd.curve
  have hf : ∀ i j k : ZMod 2, i^2 = 4*j^59 + 5^231*k^236 → i - 5^115*k^118 = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hf _ _ _ hc

theorem alpha_trace (hd : DWitness u b v w) : (alpha u v).trace = v := by
  rw [QuadraticAlgebra.trace_def]
  change 2*((v-5^115*u^118)/2)+1*(5^115*u^118) = v
  rw [Int.mul_ediv_cancel' (parity hd)]
  ring

theorem alpha_norm (hd : DWitness u b v w) : (alpha u v).norm = b^59 := by
  have h : (alpha u v).trace^2 = 4*(alpha u v).norm + 5*(alpha u v).im^2 := by
    rw [QuadraticAlgebra.trace_def, QuadraticAlgebra.norm_def]
    ring
  rw [alpha_trace hd, show (alpha u v).im = 5^115*u^118 from rfl] at h
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination hd.curve - h

theorem twice (t : Golden) :
    2*t = algebraMap ℤ Golden t.trace + (2*phi-1)*algebraMap ℤ Golden t.im := by
  have h := QuadraticAlgebra.re_smul_add_im_smul t
  rw [Algebra.smul_def,Algebra.smul_def,mul_one] at h
  rw [QuadraticAlgebra.trace_def,map_add,map_mul,map_mul,map_one,map_ofNat]
  unfold phi
  linear_combination -2*h

theorem alpha_twice (hd : DWitness u b v w) :
    2*alpha u v = (v:Golden) + (2*phi-1)*5^115*(u:Golden)^118 := by
  rw [twice, alpha_trace hd, show (alpha u v).im = 5^115*u^118 from rfl]
  simp only [map_pow, map_mul, map_ofNat, algebraMap_int_eq, Int.coe_castRingHom, mul_assoc]

theorem coprime_bv (hd : DWitness u b v w) : IsCoprime (b^59) v := by
  have h5 : ¬ (5:ℤ) ∣ b := by
    intro h
    have h' := dvd_sub h hd.b5
    rw [sub_sub_cancel] at h'
    exact F511Arithmetic.prime_five.not_isUnit (isUnit_of_dvd_one h')
  have hcp : IsCoprime (b^59) (5^231*u^236) := by
    exact ((F511Arithmetic.prime_five.coprime_iff_not_dvd.mpr h5).symm.pow_right.mul_right
      hd.coprime.symm.pow_right).pow_left
  have hc : IsCoprime (b^59) (v^2) := by
    rw [hd.curve, add_comm]
    exact hcp.add_mul_right_right _
  exact hc.of_isCoprime_of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0))

theorem alpha_coprime (hd : DWitness u b v w) : IsCoprime (alpha u v) (star (alpha u v)) := by
  have h := (coprime_bv hd).map (algebraMap ℤ Golden)
  rw [← alpha_trace hd, ← alpha_norm hd, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    QuadraticAlgebra.algebraMap_trace_eq_add_star] at h
  obtain ⟨s,t,ht⟩ := h
  refine ⟨s*star (alpha u v)+t,t,?_⟩
  linear_combination ht

def LocalPower (p : ZMod q) (a : Fin 59) (u v : ℤ) : Prop :=
  ∃ t : ZMod q, 2*t^59 = ((v : ZMod q)+(2*p-1)*5^115*(u:ZMod q)^118) * p^a.val

theorem specialize (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^59)
    (p : ZMod q) (hp : p*p = 1+p) : LocalPower p a u v := by
  let f : Golden →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨p, by simpa using hp⟩
  have hf : f phi = p := by simp [f, phi, QuadraticAlgebra.lift_apply_apply]
  have e : 2*β^59 = ((v:Golden)+(2*phi-1)*5^115*(u:Golden)^118)*phi^a.val := by
    rw [← alpha_twice hd, mul_assoc, he]
  refine ⟨f β, ?_⟩
  simpa only [map_mul, map_add, map_sub, map_ofNat, map_pow, map_intCast, map_one, hf] using
    congrArg f e

variable {n : ℕ}

abbrev test (n : ℕ) (t : ZMod q) : Prop := t = 0 ∨ t^n = 4^n

def coord (r p : ZMod q) (a : Fin 59) : ZMod q :=
  (r^2 + 5^116 + 2*(2*p-1)*5^115) * p^a.val

def axis (v p : ZMod q) (a : Fin 59) : ZMod q :=
  2*v * p^a.val

private theorem inverse (h : IsCoprime (q : ℤ) u) :
    ∃ j : ZMod q, (u:ZMod q)*j = 1 := by
  obtain ⟨s,t,ht⟩ := h
  refine ⟨t, ?_⟩
  rw [mul_comm]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, zero_add, Int.cast_one] using congrArg (fun i : ℤ => (i: ZMod q)) ht

private theorem axis_nonzero [Fact q.Prime] (h4 : (4:ZMod q) ≠ 0)
    (hd : DWitness u b v w) (hu : (u : ZMod q) = 0) : (v : ZMod q) ≠ 0 := by
  have hb : (b:ZMod q) ≠ 0 := by
    intro hb
    obtain ⟨s,t,ht⟩ := hd.coprime
    have h := congrArg (fun i : ℤ => (i : ZMod q)) ht
    simp [hu,hb] at h
  intro hv
  apply mul_ne_zero h4 (pow_ne_zero 59 hb)
  simpa [hu,hv] using congrArg (fun i : ℤ => (i : ZMod q)) hd.curve.symm

private theorem axis_test {p : ZMod q} (hu : (u : ZMod q) = 0)
    (hp : LocalPower p a u v) (pass : ∀ t : ZMod q, test n (4*t^59)) :
    test n (axis (v:ZMod q) p a) := by
  obtain ⟨t,ht⟩ := hp
  simp only [hu, zero_pow (by decide : 118 ≠ 0), mul_zero, add_zero] at ht
  have h : axis (v:ZMod q) p a = 4*t^59 := by
    unfold axis
    linear_combination -2*ht
  rw [h]
  exact pass t

private theorem coord_test {p j : ZMod q} (hd : DWitness u b v w)
    (hj : (u : ZMod q)*j = 1) (hp : LocalPower p a u v)
    (pass : ∀ t : ZMod q, test n (4*t^59)) :
    test n (coord ((w:ZMod q)*j^59) p a) := by
  obtain ⟨t,ht⟩ := hp
  have he : (w:ZMod q)^2 = 2*(v:ZMod q) - 5^116*(u:ZMod q)^118 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      using congrArg (fun i : ℤ => (i:ZMod q)) hd.square
  have h : coord ((w:ZMod q)*j^59) p a = 4*(t*j^2)^59 := by
    calc
      _ = ((w:ZMod q)^2*j^118 + (5^116+2*(2*p-1)*5^115)*((u:ZMod q)*j)^118) * p^a.val := by
        unfold coord
        rw [hj]
        ring
      _ = 2*j^118 * (((v:ZMod q)+(2*p-1)*5^115*(u:ZMod q)^118) * p^a.val) := by
        rw [he]
        ring
      _ = _ := by rw [← ht]; ring
  rw [h]
  exact pass _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem pass709 : ∀ t : ZMod 709, test 12 (4*t^59) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem check709 : ∀ a : Fin 59, ∀ r : ZMod 709,
    test 12 (coord r 171 a) → test 12 (coord r 539 a) → a=5 ∨ a=16 ∨ a=21 ∨ a=35 ∨ a=38 ∨ a=41 ∨ a=54 ∨ a=55 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem check709zero : ∀ a : Fin 59, ∀ v : ZMod 709, v ≠ 0 →
    test 12 (axis v 171 a) → test 12 (axis v 539 a) → a=0 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem pass1181 : ∀ t : ZMod 1181, test 20 (4*t^59) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem check1181 : ∀ a : Fin 59, (a=5 ∨ a=16 ∨ a=21 ∨ a=35 ∨ a=38 ∨ a=41 ∨ a=54 ∨ a=55) → ∀ r : ZMod 1181,
    test 20 (coord r 534 a) → test 20 (coord r 648 a) → a=16 := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem check1181zero : ∀ a : Fin 59, (a=5 ∨ a=16 ∨ a=21 ∨ a=35 ∨ a=38 ∨ a=41 ∨ a=54 ∨ a=55) → ∀ v : ZMod 1181, v ≠ 0 →
    test 20 (axis v 534 a) → test 20 (axis v 648 a) → False := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem pass1889 : ∀ t : ZMod 1889, test 32 (4*t^59) := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem check1889 : ∀ a : Fin 59, (a=16) → ∀ r : ZMod 1889,
    test 32 (coord r 824 a) → test 32 (coord r 1066 a) → False := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem check1889zero : ∀ a : Fin 59, (a=16) → ∀ v : ZMod 1889, v ≠ 0 →
    test 32 (axis v 824 a) → test 32 (axis v 1066 a) → False := by decide +kernel

theorem sieve709 (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^59) :
    (a=0 ∧ (709:ℤ) ∣ u) ∨ a=5 ∨ a=16 ∨ a=21 ∨ a=35 ∨ a=38 ∨ a=41 ∨ a=54 ∨ a=55 := by
  have hl := specialize hd he (171:ZMod 709) (by decide)
  have hr := specialize hd he (539:ZMod 709) (by decide)
  have nz : (4 : ZMod 709) ≠ 0 := by decide
  have : Fact (Nat.Prime 709) := ⟨by norm_num⟩
  by_cases h : (709:ℤ) ∣ u
  · have hu : (u:ZMod 709) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 709).mpr h
    refine Or.inl ⟨?_,h⟩
    exact check709zero a _ (axis_nonzero nz hd hu)
      (axis_test hu hl pass709) (axis_test hu hr pass709)
  · have cp : IsCoprime ((709:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 709)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    right
    exact check709 a _ (coord_test hd hj hl pass709) (coord_test hd hj hr pass709)

theorem sieve1181 (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^59) (ha : a=5 ∨ a=16 ∨ a=21 ∨ a=35 ∨ a=38 ∨ a=41 ∨ a=54 ∨ a=55) :
    a=16 := by
  have hl := specialize hd he (534:ZMod 1181) (by decide)
  have hr := specialize hd he (648:ZMod 1181) (by decide)
  have nz : (4 : ZMod 1181) ≠ 0 := by decide
  have : Fact (Nat.Prime 1181) := ⟨by norm_num⟩
  by_cases h : (1181:ℤ) ∣ u
  · have hu : (u:ZMod 1181) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1181).mpr h
    exfalso
    exact check1181zero a ha _ (axis_nonzero nz hd hu)
      (axis_test hu hl pass1181) (axis_test hu hr pass1181)
  · have cp : IsCoprime ((1181:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1181)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1181 a ha _ (coord_test hd hj hl pass1181) (coord_test hd hj hr pass1181)

theorem sieve1889 (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^59) (ha : a=16) :
    False := by
  have hl := specialize hd he (824:ZMod 1889) (by decide)
  have hr := specialize hd he (1066:ZMod 1889) (by decide)
  have nz : (4 : ZMod 1889) ≠ 0 := by decide
  have : Fact (Nat.Prime 1889) := ⟨by norm_num⟩
  by_cases h : (1889:ℤ) ∣ u
  · have hu : (u:ZMod 1889) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd u 1889).mpr h
    exfalso
    exact check1889zero a ha _ (axis_nonzero nz hd hu)
      (axis_test hu hl pass1889) (axis_test hu hr pass1889)
  · have cp : IsCoprime ((1889:ℕ):ℤ) u :=
      (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1889)).coprime_iff_not_dvd.mpr h
    obtain ⟨j,hj⟩ := inverse cp
    exact check1889 a ha _ (coord_test hd hj hl pass1889) (coord_test hd hj hr pass1889)

theorem local_sieve (hd : DWitness u b v w) (he : alpha u v * phi^a.val = β^59) :
    a = 0 ∧ (709:ℤ) ∣ u := by
  exact (sieve709 hd he).resolve_right (fun h => sieve1889 hd he (sieve1181 hd he h))

theorem untwist (hd : DWitness u b v w) :
    (709:ℤ) ∣ u ∧ ∃ t : Golden, alpha u v = t^59 := by
  obtain ⟨i,t,ht⟩ := F559Golden.twist _ (alpha_coprime hd) b (alpha_norm hd)
  obtain ⟨rfl,hu⟩ := local_sieve hd ht
  exact ⟨hu,t,by simpa using ht⟩

end F559Twist

/- Adapted from Anon16Fermat5p37.Part3Lucas, based on kkkkkkyle,
   Anon16Fermat5p13.BLucas. Since 59 is a square modulo 5,
   use both golden embeddings modulo 59 squared instead. -/
namespace F559Real

def H {S : Type*} [CommSemiring S] (b d : S) : S :=
  59*b^29+8555*b^28*d+371287*b^27*d^2+7637904*b^26*d^3+91018356*b^25*d^4+703323660*b^24*d^5+3787127400*b^23*d^6+14932102320*b^22*d^7+44686512090*b^21*d^8+104268528210*b^20*d^9+193641552390*b^19*d^10+290845019400*b^18*d^11+357739373862*b^17*d^12+363854576834*b^16*d^13+308290577416*b^15*d^14+218786861392*b^14*d^15+130526252535*b^13*d^16+65592184047*b^12*d^17+27773267119*b^11*d^18+9894929176*b^10*d^19+2956411766*b^9*d^20+736647450*b^8*d^21+151794020*b^7*d^22+25556440*b^6*d^23+3455335*b^5*d^24+365859*b^4*d^25+29205*b^3*d^26+1652*b^2*d^27+59*b*d^28+d^29

set_option maxHeartbeats 15000000 in
theorem H_diff {S : Type*} [CommRing S] (x y : S) :
    (x-y) * H (x*y) ((x-y)^2) = x^59-y^59 := by unfold H; ring

end F559Real

namespace F559Twist
open Fermat559 F559Real

variable {u b v w : ℤ} {β : Golden}

theorem sqrt5 : (2*phi-1)^2 = 5 := by
  have h : phi^2 = 1 + phi := by
    unfold phi
    rw [QuadraticAlgebra.omega_pow_two_eq_add, one_smul, one_smul]
  linear_combination 4*h

theorem conjugate (t : Golden) : t - star t = (t.im : Golden) * (2*phi-1) := by
  have h := twice t
  rw [QuadraticAlgebra.algebraMap_trace_eq_add_star, algebraMap_int_eq, Int.coe_castRingHom] at h
  linear_combination h

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^59) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 59)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

set_option maxHeartbeats 2000000 in
theorem to_lucas (hd : DWitness u b v w) :
    (709:ℤ) ∣ u ∧ ∃ q : ℤ, q * H b (5*q^2) = 5^115*u^118 := by
  obtain ⟨hu,t,he⟩ := untwist hd
  refine ⟨hu,?_⟩
  have e := H_diff t (star t)
  rw [norm_root hd he, ← star_pow, ← he, conjugate, conjugate,
    show (alpha u v).im = 5^115*u^118 from rfl, mul_pow, sqrt5] at e
  have h0 : 2*phi-1 ≠ 0 := by
    intro h
    have hf := sqrt5
    rw [h] at hf
    norm_num at hf
  refine ⟨t.im,Int.cast_injective (α:=Golden) (mul_right_cancel₀ h0 ?_)⟩
  rw [mul_comm ((t.im : Golden)^2),mul_assoc,mul_comm (2*phi-1),←mul_assoc] at e
  simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using e

set_option maxHeartbeats 2000000 in
theorem Umod {q : ℤ} (hd : DWitness u b v w) : (5:ℤ) ∣ H b (5*q^2) - 4 := by
  obtain ⟨d,hd'⟩ := hd.b5
  have hb : b=5*d+1 := by omega
  have h : (H b (5*q^2) - 4 : ZMod 5) = 0 := by
    rw [hb]
    unfold H
    push_cast
    rw [show (5:ZMod 5)=0 by decide]
    norm_num
    decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  simpa only [H,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using h

theorem p59 : Prime (59:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 59)

set_option maxHeartbeats 3000000 in
theorem q59 {q : ℤ} (hd : DWitness u b v w) (hu59 : (59:ℤ) ∣ u)
    (he : q * H b (5*q^2) = 5^115*u^118) :
    IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (59:ℤ)^2 ∣ q := by
  let h := H b (5*q^2)
  have h5 := Umod (q:=q) hd
  have hh5 : IsCoprime 5 h :=
    F511Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by unfold h; omega)
  have h5b : IsCoprime 5 b :=
    F511Arithmetic.prime_five.coprime_iff_not_dvd.mpr (by have := hd.b5; omega)
  have hqb : IsCoprime q b := (h5b.pow_left.mul_left hd.coprime.pow_left).of_isCoprime_of_dvd_left
    (show q ∣ 5^115*u^118 by rw [←he]; exact dvd_mul_right _ _)
  have hq5 : (5:ℤ) ∣ q := hh5.dvd_of_dvd_mul_right (by
    rw [show q*h=5^115*u^118 from he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 115 ≠ 0)) _)
  refine ⟨hqb,hq5,?_⟩
  have hq59 : (59:ℤ) ∣ q := by
    have hm : (q:ZMod 59)*H (b:ZMod 59) (5*(q:ZMod 59)^2) = 0 := by
      have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 59).mpr hu59
      simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hu,
        zero_pow (by decide : 118 ≠ 0),mul_zero] using
        congrArg (fun z : ℤ => (z:ZMod 59)) he
    have hp (x y : ZMod 59) : H x y = y^29 := by
      simp only [H,show (59:ZMod 59) = 0 by decide,
        show (1652:ZMod 59) = 0 by decide,
        show (8555:ZMod 59) = 0 by decide,
        show (29205:ZMod 59) = 0 by decide,
        show (365859:ZMod 59) = 0 by decide,
        show (371287:ZMod 59) = 0 by decide,
        show (3455335:ZMod 59) = 0 by decide,
        show (7637904:ZMod 59) = 0 by decide,
        show (25556440:ZMod 59) = 0 by decide,
        show (91018356:ZMod 59) = 0 by decide,
        show (151794020:ZMod 59) = 0 by decide,
        show (703323660:ZMod 59) = 0 by decide,
        show (736647450:ZMod 59) = 0 by decide,
        show (2956411766:ZMod 59) = 0 by decide,
        show (3787127400:ZMod 59) = 0 by decide,
        show (9894929176:ZMod 59) = 0 by decide,
        show (14932102320:ZMod 59) = 0 by decide,
        show (27773267119:ZMod 59) = 0 by decide,
        show (44686512090:ZMod 59) = 0 by decide,
        show (65592184047:ZMod 59) = 0 by decide,
        show (104268528210:ZMod 59) = 0 by decide,
        show (130526252535:ZMod 59) = 0 by decide,
        show (193641552390:ZMod 59) = 0 by decide,
        show (218786861392:ZMod 59) = 0 by decide,
        show (290845019400:ZMod 59) = 0 by decide,
        show (308290577416:ZMod 59) = 0 by decide,
        show (357739373862:ZMod 59) = 0 by decide,
        show (363854576834:ZMod 59) = 0 by decide,zero_mul,zero_add]
    let : Fact (Nat.Prime 59) := ⟨by decide⟩
    rw [hp] at hm
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 59).mp
    by_contra hn
    exact mul_ne_zero hn (pow_ne_zero _ (mul_ne_zero (by decide : (5:ZMod 59) ≠ 0) (pow_ne_zero _ hn))) hm
  obtain ⟨k,hk⟩ := hq59
  let t := 5*q^2
  let r := 145*b^28+6293*b^27*t+129456*b^26*t^2+1542684*b^25*t^3+11920740*b^24*t^4+64188600*b^23*t^5+253086480*b^22*t^6+757398510*b^21*t^7+1767263190*b^20*t^8+3282060210*b^19*t^9+4929576600*b^18*t^10+6063379218*b^17*t^11+6167026726*b^16*t^12+5225264024*b^15*t^13+3708251888*b^14*t^14+2212309365*b^13*t^15+1111731933*b^12*t^16+470733341*b^11*t^17+167710664*b^10*t^18+50108674*b^9*t^19+12485550*b^8*t^20+2572780*b^7*t^21+433160*b^6*t^22+58565*b^5*t^23+6201*b^4*t^24+495*b^3*t^25+28*b^2*t^26+b*t^27+5^28*q^55*k
  have hh : h=59*(b^29+t*r) := by unfold h H r t; rw [hk]; ring
  have hb59 : IsCoprime 59 b := hqb.of_isCoprime_of_dvd_left ⟨k,hk⟩
  have hco : IsCoprime 59 (b^29+t*r) := by
    rw [show t*r=(5*q*k*r)*59 by unfold t; rw [hk]; ring]
    exact hb59.pow_right.add_mul_right_right _
  apply hco.pow_left.dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hu59
  change q*h=5^115*u^118 at he
  rw [hh,hm] at he
  refine ⟨5^115*59^115*m^118,mul_left_cancel₀ p59.ne_zero ?_⟩
  linear_combination he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem residue59 : ∀ x : ZMod 3481, x^59 = (x.val % 59 : ℕ)^59 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem gap59 : ∀ x y : Fin 59, (x.val:ZMod 3481)^59 - (y.val:ZMod 3481)^59 ≠ 3105 := by
  decide +kernel

theorem u59 (he : alpha u v = β^59) : (59:ℤ) ∣ u := by
  by_contra hn
  have hcu : IsCoprime (3481:ℤ) u := by
    rw [show (3481:ℤ) = 59^2 by decide]
    exact (p59.coprime_iff_not_dvd.mpr hn).pow_left
  obtain ⟨a,j,hj⟩ := hcu
  have hu : (u:ZMod 3481)*j = 1 := by
    rw [mul_comm]
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (3481:ZMod 3481)=0 by decide,
      mul_zero,zero_add,Int.cast_one] using congrArg (fun z : ℤ => (z:ZMod 3481)) hj
  let l : Golden →ₐ[ℤ] ZMod 3481 := QuadraticAlgebra.lift ⟨329,by decide⟩
  let r : Golden →ₐ[ℤ] ZMod 3481 := QuadraticAlgebra.lift ⟨3153,by decide⟩
  have ht : l β ^ 59 - r β ^ 59 = (3105:ZMod 3481)*u^118 := by
    rw [← map_pow,← map_pow,← he]
    simp only [l,r,alpha,QuadraticAlgebra.lift_apply_apply]
    rw [show (3105:ZMod 3481)=(329-3153)*5^115 by decide]
    ring
  let x := l β*(j:ZMod 3481)^2
  let y := r β*(j:ZMod 3481)^2
  have h : x^59-y^59=3105 := by
    unfold x y
    rw [mul_pow,mul_pow,← sub_mul,ht,← pow_mul,mul_assoc,show 2*59=118 by decide,
      ← mul_pow,hu,one_pow,mul_one]
  rw [residue59 x,residue59 y] at h
  exact gap59 ⟨_,Nat.mod_lt x.val (by decide : 0<59)⟩ ⟨_,Nat.mod_lt y.val (by decide : 0<59)⟩ h

theorem lucas59 (hd : DWitness u b v w) :
    ∃ q : ℤ, q ≠ 0 ∧ IsCoprime q b ∧ (5:ℤ) ∣ q ∧ (59:ℤ)^2 ∣ q ∧
      (709:ℤ) ∣ u ∧ q * H b (5*q^2) = 5^115*u^118 := by
  obtain ⟨hu,q,he⟩ := to_lucas hd
  obtain ⟨_,t,ht⟩ := untwist hd
  obtain ⟨hc,h5,h59⟩ := q59 hd (u59 ht) he
  have hq : q ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at he
    have := hd.nz
    exact (by positivity : (5:ℤ)^115*u^118 ≠ 0) he.symm
  exact ⟨q,hq,hc,h5,h59,hu,he⟩

end F559Twist

/- Real cyclotomic descent adapted from Anon16Fermat5p37 Parts 4 to 6,
   based on kkkkkkyle, Anon16Fermat5p13. At 59, the residue degree of
   5 is 29. Keep the possible factor over 5 separate at every step. -/
noncomputable section
namespace F559Real
open NumberField Polynomial Module
open scoped NumberField
local instance : Fact (Nat.Prime 709) := ⟨by norm_num⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def fZ : ℤ[X] := X^29-59*X^28+1652*X^27-29205*X^26+365859*X^25-3455335*X^24+25556440*X^23-151794020*X^22+736647450*X^21-2956411766*X^20+9894929176*X^19-27773267119*X^18+65592184047*X^17-130526252535*X^16+218786861392*X^15-308290577416*X^14+363854576834*X^13-357739373862*X^12+290845019400*X^11-193641552390*X^10+104268528210*X^9-44686512090*X^8+14932102320*X^7-3787127400*X^6+703323660*X^5-91018356*X^4+7637904*X^3-371287*X^2+8555*X-59
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def f : ℚ[X] := fZ.map (Int.castRingHom ℚ)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem fZ_mon : fZ.Monic := by unfold fZ; monicity!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem fZ_deg : fZ.natDegree = 29 := by unfold fZ; compute_degree!
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_mon : f.Monic := fZ_mon.map _
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_deg : f.natDegree = 29 := (fZ_mon.natDegree_map _).trans fZ_deg
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_rat : f = X^29-59*X^28+1652*X^27-29205*X^26+365859*X^25-3455335*X^24+25556440*X^23-151794020*X^22+736647450*X^21-2956411766*X^20+9894929176*X^19-27773267119*X^18+65592184047*X^17-130526252535*X^16+218786861392*X^15-308290577416*X^14+363854576834*X^13-357739373862*X^12+290845019400*X^11-193641552390*X^10+104268528210*X^9-44686512090*X^8+14932102320*X^7-3787127400*X^6+703323660*X^5-91018356*X^4+7637904*X^3-371287*X^2+8555*X-59 := by
  unfold f fZ
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem p59 : Prime (59:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 59)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem f_irred : Irreducible f := by
  unfold f
  rw [← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_mon.isPrimitive]
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime p59)
  · rw [fZ_mon.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    have hl := coe_lt_degree.mp hn
    rw [fZ_deg] at hl
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [fZ, coeff_add,coeff_sub,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_X]
  · rw [← natDegree_pos_iff_degree_pos,fZ_deg]
    decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [fZ]
  · exact fZ_mon.isPrimitive

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
instance hir : Fact (Irreducible f) := ⟨f_irred⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
abbrev K := AdjoinRoot f
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
abbrev R := 𝓞 K
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def L : K := AdjoinRoot.root f
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem degree : finrank ℚ K = 29 :=
  (AdjoinRoot.powerBasis f_mon.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim f_mon.ne_zero).trans f_deg)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem L_eq : L^29-59*L^28+1652*L^27-29205*L^26+365859*L^25-3455335*L^24+25556440*L^23-151794020*L^22+736647450*L^21-2956411766*L^20+9894929176*L^19-27773267119*L^18+65592184047*L^17-130526252535*L^16+218786861392*L^15-308290577416*L^14+363854576834*L^13-357739373862*L^12+290845019400*L^11-193641552390*L^10+104268528210*L^9-44686512090*L^8+14932102320*L^7-3787127400*L^6+703323660*L^5-91018356*L^4+7637904*L^3-371287*L^2+8555*L-59=0 := by
  have h := (congrArg (AdjoinRoot.mk f) f_rat.symm).trans AdjoinRoot.mk_self
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,AdjoinRoot.mk_X] at h
  exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem L_int : IsIntegral ℤ L := by
  refine ⟨fZ, fZ_mon, ?_⟩
  simpa only [fZ,eval₂_add,eval₂_sub,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X] using L_eq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def lam : R := ⟨L,L_int⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem lam_eq : lam^29-59*lam^28+1652*lam^27-29205*lam^26+365859*lam^25-3455335*lam^24+25556440*lam^23-151794020*lam^22+736647450*lam^21-2956411766*lam^20+9894929176*lam^19-27773267119*lam^18+65592184047*lam^17-130526252535*lam^16+218786861392*lam^15-308290577416*lam^14+363854576834*lam^13-357739373862*lam^12+290845019400*lam^11-193641552390*lam^10+104268528210*lam^9-44686512090*lam^8+14932102320*lam^7-3787127400*lam^6+703323660*lam^5-91018356*lam^4+7637904*lam^3-371287*lam^2+8555*lam-59=0 := by
  apply Subtype.ext
  exact L_eq

theorem lam_ramified : Associated (lam^29) (59:R) := by
  let u := lam^28-28*lam^27+495*lam^26-6201*lam^25+58565*lam^24-433160*lam^23+2572780*lam^22-12485550*lam^21+50108674*lam^20-167710664*lam^19+470733341*lam^18-1111731933*lam^17+2212309365*lam^16-3708251888*lam^15+5225264024*lam^14-6167026726*lam^13+6063379218*lam^12-4929576600*lam^11+3282060210*lam^10-1767263190*lam^9+757398510*lam^8-253086480*lam^7+64188600*lam^6-11920740*lam^5+1542684*lam^4-129456*lam^3+6293*lam^2-145*lam+1
  have e : lam^29=59*u := by unfold u; linear_combination lam_eq
  have hu : IsCoprime lam u := by
    refine ⟨-(lam^27-28*lam^26+495*lam^25-6201*lam^24+58565*lam^23-433160*lam^22+2572780*lam^21-12485550*lam^20+50108674*lam^19-167710664*lam^18+470733341*lam^17-1111731933*lam^16+2212309365*lam^15-3708251888*lam^14+5225264024*lam^13-6167026726*lam^12+6063379218*lam^11-4929576600*lam^10+3282060210*lam^9-1767263190*lam^8+757398510*lam^7-253086480*lam^6+64188600*lam^5-11920740*lam^4+1542684*lam^3-129456*lam^2+6293*lam-145),1,?_⟩
    unfold u
    ring
  have hud : u ∣ lam^29 := ⟨59,by rw [e,mul_comm]⟩
  have h : IsUnit u := hu.pow_left.isUnit_of_dvd' hud (dvd_refl u)
  exact (show Associated (59:R) (lam^29) from ⟨h.unit,e.symm⟩).symm

theorem lam_norm : Ideal.absNorm (Ideal.span {lam}) = 59 := by
  apply Nat.pow_left_injective (by decide : (29:ℕ) ≠ 0)
  dsimp only
  rw [← map_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr lam_ramified]
  simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
    Ideal.absNorm_span_natCast (S:=R) 59

theorem lam_prime : Prime lam := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [lam_norm]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 59)).irreducible

def v (s : ℕ) (i : Fin 29) : ZMod 709 :=
  (2-20^(s*(i.val+1))-(20^(s*(i.val+1)))⁻¹)⁻¹

structure Places where
  r : R →+* ZMod 709
  s : R →+* ZMod 709
  rL : r lam = 2-20-(20:ZMod 709)⁻¹
  sL : s lam = 2-20^2-((20:ZMod 709)^2)⁻¹

def Primary (e : R) : Prop := IsUnit e ∧ ∃ n : ℤ, (59:R) ∣ e-n

def Supported (m : R) : Prop := ∃ n : ℕ, m ∣ (5*lam)^n
def Almost (x : R) : Prop := ∃ m z : R, Supported m ∧ Associated (z^59) (x*m)

structure Datum (P : Places) (q b a : R) : Prop where
  nz : q ≠ 0
  c : a=1 ∨ a=5
  cp : IsCoprime q b
  five : a ∣ q
  ram : lam^30 ∣ q
  prod : Almost (q*H b (a*q^2))
  first : P.r (q*H b (a*q^2)) = 0
  second : P.s (q*H b (a*q^2)) = 0


/-- The bad index covers the only possible factor divisible by 5. -/
structure Factors (P : Places) (q b a : R) where
  d : R
  eqn : lam*d = a*q^2
  aq : Almost q
  F : Fin 29 → R
  bad : Fin 29
  X : Fin 29 → R
  E : Fin 29 → Rˣ
  extract : ∀ i, i ≠ bad → F i = X i ^ 59 * ↑(E i)
  primary : ∀ i j, i ≠ bad → j ≠ bad → Primary (↑(E i / E j) : R)
  diff : ∀ i j, i ≠ j → Associated d (F i - F j)
  cop : ∀ i j, i ≠ j → IsCoprime (F i) (F j)
  row1 : ∀ i, P.r (F i) = P.r b + P.r (a*q^2) * v 1 i
  row2 : ∀ i, P.s (F i) = P.s b + P.s (a*q^2) * v 2 i
  prod : H b (a*q^2) = 59 * ∏ i, F i

variable {P : Places} {q b a : R}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem split_pair (h : Datum P q b a) (t : Factors P q b a) (hr : P.r q = 0)
    (ht : ∀ e : R, Primary e → (P.r e)^12 = 1 → ∃ w : R, e = w^59) :
    ∃ x y : R, IsCoprime x y ∧ Associated t.d (x^59-y^59) := by

  obtain ⟨i,j,hi,hj,hij⟩ := (show ∀ k : Fin 29, ∃ i j : Fin 29, i ≠ k ∧ j ≠ k ∧ i ≠ j by
    decide +kernel) t.bad
  have hb : P.r b ≠ 0 := by
    have hc := h.cp.map P.r
    rw [hr,isCoprime_zero_left] at hc
    exact hc.ne_zero
  have eq (k : Fin 29) : P.r (t.F k) = P.r b := by simp [t.row1,hr]
  have eval (k : Fin 29) (hk : k ≠ t.bad) : (P.r (t.E k))^12 = (P.r b)^12 := by
    have hg := eq k
    rw [t.extract k hk,map_mul,map_pow] at hg
    have hn : P.r (t.X k) ≠ 0 := by
      intro he
      rw [he,zero_pow (by decide : 59 ≠ 0),zero_mul] at hg
      exact hb hg.symm
    rw [← hg,mul_pow,←pow_mul,show (59:ℕ)*12=709-1 by decide,
      ZMod.pow_card_sub_one_eq_one hn,one_mul]
  have he : P.r (↑(t.E i / t.E j) : R)^12 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 12 ((t.E j).isUnit.map P.r).ne_zero)
    rw [one_mul,←mul_pow,←map_mul,←Units.val_mul,div_mul_cancel,eval i hi,eval j hj]
  obtain ⟨u,hu⟩ := ht _ (t.primary i j hi hj) he
  let e : R := ↑((t.E j)⁻¹)
  have h0 : t.F i * e = (t.X i*u)^59 := by
    rw [t.extract i hi,mul_assoc,mul_pow,← hu,div_eq_mul_inv,Units.val_mul]
  have h1 : t.F j * e = t.X j^59 := by
    rw [t.extract j hj,mul_assoc,show (↑(t.E j) : R)*e=1 from (t.E j).mul_inv,mul_one]
  have hc := (isCoprime_mul_unit_right ((t.E j)⁻¹).isUnit _ _).mpr (t.cop _ _ hij)
  change IsCoprime (t.F i * e) (t.F j * e) at hc
  rw [h0,h1] at hc
  refine ⟨t.X i*u,t.X j,?_,(t.diff _ _ hij).trans ?_⟩
  · exact (hc.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 59 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 59 ≠ 0))
  · exact ⟨(t.E j)⁻¹,by rw [sub_mul]; exact congrArg₂ (· - ·) h0 h1⟩

theorem Supported.mul {m t : R} (hm : Supported m) (ht : Supported t) :
    Supported (m*t) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := ht
  exact ⟨i+j,by rw [pow_add];exact mul_dvd_mul hi hj⟩

theorem Supported.pow {m : R} (hm : Supported m) (n : ℕ) : Supported (m^n) := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i*n,by rw [pow_mul]; exact pow_dvd_pow_of_dvd hi _⟩

theorem support_lam : Supported lam := ⟨1,by rw [pow_one]; exact dvd_mul_left _ _⟩
theorem almost_next {q a d z : R} (ha : a=1 ∨ a=5)
    (he : lam*d=a*q^2) (hq : Almost q) (hz : Associated d z) : Almost z := by
  obtain ⟨m,w,hm,hw⟩ := hq
  have hs : Supported a := by
    rcases ha with rfl|rfl
    · exact ⟨0,one_dvd _⟩
    · exact ⟨1,by rw [pow_one]; exact dvd_mul_right _ _⟩
  refine ⟨lam*(a^58*m^2),a*w^2,support_lam.mul ((hs.pow _).mul (hm.pow _)),?_⟩
  apply Associated.trans _ (hz.mul_right _)
  rw [show d*(lam*(a^58*m^2))=a^59*(q*m)^2 by
    linear_combination (a^58*m^2)*he]
  rw [mul_pow,←pow_mul w,mul_comm (2:ℕ) 59,pow_mul]
  exact hw.pow_pow.mul_left _

theorem diff_coprime {x y : R} (hc : IsCoprime x y) : IsCoprime (x-y) (x*y) := by
  have h1 : IsCoprime (x-y) x := by simpa [sub_eq_add_neg] using hc.symm.neg_left.mul_add_right_left 1
  have h2 : IsCoprime (x-y) y := by simpa [sub_eq_add_neg] using hc.add_mul_right_left (-1)
  exact h1.mul_right h2



set_option maxHeartbeats 2500000 in
private theorem H_expand (b t : R) :
    ∃ r : R, H b t = t^29 + 59 * (b^29 + t*r) := by
  refine ⟨145*b^28+6293*b^27*t+129456*b^26*t^2+1542684*b^25*t^3+11920740*b^24*t^4+64188600*b^23*t^5+253086480*b^22*t^6+757398510*b^21*t^7+1767263190*b^20*t^8+3282060210*b^19*t^9+4929576600*b^18*t^10+6063379218*b^17*t^11+6167026726*b^16*t^12+5225264024*b^15*t^13+3708251888*b^14*t^14+2212309365*b^13*t^15+1111731933*b^12*t^16+470733341*b^11*t^17+167710664*b^10*t^18+50108674*b^9*t^19+12485550*b^8*t^20+2572780*b^7*t^21+433160*b^6*t^22+58565*b^5*t^23+6201*b^4*t^24+495*b^3*t^25+28*b^2*t^26+b*t^27,?_⟩
  unfold H
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- When λ divides x-y, the other factor has λ-order exactly 29. -/
theorem diff_lam {x y : R} (hc : IsCoprime x y) (hl : lam^59 ∣ x^59-y^59) :
    lam^30 ∣ x-y := by
  obtain ⟨r,he⟩ := H_expand (x*y) ((x-y)^2)
  rw [←H_diff, he] at hl
  have h1 : lam ∣ x-y := by
    rcases lam_prime.dvd_or_dvd ((dvd_pow_self lam (by decide : 59 ≠ 0)).trans hl) with h|h
    · exact h
    have h59 := (dvd_pow_self lam (by decide : 29 ≠ 0)).trans lam_ramified.dvd
    have h2 := (dvd_add_left (dvd_mul_of_dvd_left h59 _)).mp h
    exact lam_prime.dvd_of_dvd_pow (lam_prime.dvd_of_dvd_pow h2)
  have ht : (59:R)*lam ∣ ((x-y)^2)^29 := by
    rw [←pow_mul]
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl lam)).trans
      ((pow_dvd_pow lam (by decide : 30 ≤ 2*29)).trans (pow_dvd_pow_of_dvd h1 _))
  obtain ⟨z,hz⟩ := ht
  obtain ⟨e,hd⟩ := h1
  let c := (x*y)^29 + (z + e*(x-y)*r)*lam
  have hp : IsCoprime lam c :=
    ((diff_coprime hc).of_isCoprime_of_dvd_left ⟨e,hd⟩).pow_right.add_mul_right_right _
  have hh : (59:R)*lam^30 ∣ 59*((x-y)*c) := by
    rw [show 59*((x-y)*c) = (x-y)*((59*lam)*z + 59*((x*y)^29 + (x-y)^2*r)) by
      unfold c
      rw [hd]
      ring]
    rw [hz] at hl
    exact (mul_dvd_mul lam_ramified.symm.dvd (dvd_refl (lam^30))).trans
      (by rw [←pow_add]; exact hl)
  exact hp.pow_left.dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (by norm_num : (59:R) ≠ 0)).mp hh)

def ht (x : R) := (Algebra.norm ℤ x).natAbs

theorem ht_mul (x y : R) : ht (x*y)=ht x*ht y := by
  unfold ht
  rw [map_mul,Int.natAbs_mul]

theorem ht_pow (x : R) (n : ℕ) : ht (x^n)=ht x^n := by
  unfold ht
  rw [map_pow,Int.natAbs_pow]

theorem ht_assoc {x y : R} (h : Associated x y) : ht x=ht y := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton, ← Ideal.absNorm_span_singleton,
    Ideal.span_singleton_eq_span_singleton.mpr h]

theorem ht_dvd {x y : R} (h : x ∣ y) : ht x ∣ ht y :=
  Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ (S:=R)) h)

theorem ht_lam : ht lam=59 := by
  unfold ht
  rw [← Ideal.absNorm_span_singleton]
  exact lam_norm

open scoped ComplexConjugate

/- Keep u as a variable here to avoid expanding the quadratic formula. -/
set_option maxHeartbeats 2500000 in
private theorem H_lift (u t : ℂ)
    (ht : t^29-59*t^28+1652*t^27-29205*t^26+365859*t^25-3455335*t^24+25556440*t^23-151794020*t^22+736647450*t^21-2956411766*t^20+9894929176*t^19-27773267119*t^18+65592184047*t^17-130526252535*t^16+218786861392*t^15-308290577416*t^14+363854576834*t^13-357739373862*t^12+290845019400*t^11-193641552390*t^10+104268528210*t^9-44686512090*t^8+14932102320*t^7-3787127400*t^6+703323660*t^5-91018356*t^4+7637904*t^3-371287*t^2+8555*t-59=0) : H u (-u*t) = 0 := by
  unfold H
  linear_combination -u^29 * ht

/- The quadratic lift of a root of f is a 59th root of unity. -/
set_option maxHeartbeats 800000 in
private theorem real_root (t : ℂ)
    (ht : t^29-59*t^28+1652*t^27-29205*t^26+365859*t^25-3455335*t^24+25556440*t^23-151794020*t^22+736647450*t^21-2956411766*t^20+9894929176*t^19-27773267119*t^18+65592184047*t^17-130526252535*t^16+218786861392*t^15-308290577416*t^14+363854576834*t^13-357739373862*t^12+290845019400*t^11-193641552390*t^10+104268528210*t^9-44686512090*t^8+14932102320*t^7-3787127400*t^6+703323660*t^5-91018356*t^4+7637904*t^3-371287*t^2+8555*t-59=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^59=1 := by
    have hd : (u-1)^2 = -u*t := by linear_combination hu
    have hh := H_lift u t ht
    apply sub_eq_zero.mp
    simpa only [mul_one,hd,hh,mul_zero,one_pow] using (H_diff u 1).symm
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

private theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

local instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

open InfinitePlace

private theorem root_bound (x y : ℝ) (hxy : y ≤ x) :
    |x-y|^59 ≤ 2^58 * |x^59-y^59| := by
  have hd := sub_nonneg.mpr hxy
  rw [abs_of_nonneg hd]
  have ho : Odd 59 := by decide
  have same (h : (x-y)^59 ≤ x^59-y^59) :
      (x-y)^59 ≤ 2^58 * |x^59-y^59| :=
    (h.trans (le_abs_self _)).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
  rcases le_total 0 y with hy | hy
  · apply same
    have h := pow_add_pow_le hd hy (by decide : 59 ≠ 0)
    rw [sub_add_cancel] at h
    exact le_sub_iff_add_le.mpr h
  rcases le_total x 0 with hx | hx
  · apply same
    have h := pow_add_pow_le hd (neg_nonneg.mpr hx) (by decide : 59 ≠ 0)
    rw [show x-y + -x = -y by ring, ho.neg_pow, ho.neg_pow] at h
    simpa only [sub_eq_add_neg, neg_neg, add_comm] using (le_sub_iff_add_le.mpr h)
  · have h := add_pow_le hx (neg_nonneg.mpr hy) 59
    rw [ho.neg_pow, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

private theorem all_bound (x y : ℝ) :
    |x-y|^59 ≤ 2^58 * |x^59-y^59| := by
  rcases le_total y x with h|h
  · exact root_bound _ _ h
  · rw [abs_sub_comm,abs_sub_comm (x^59)]
    exact root_bound _ _ h

private theorem ht_prod (x : R) : (∏ w : InfinitePlace K, w (x:K)) = (ht x:ℝ) := by
  have he := InfinitePlace.prod_eq_abs_norm (x:K)
  simp only [IsTotallyReal.mult_eq,pow_one,← Algebra.coe_norm_int] at he
  rw [he]
  unfold ht
  norm_cast
  rw [← Int.natCast_natAbs,Int.cast_natCast]

/-- Apply |x-y|^59 ≤ 2^58 |x^59-y^59| at each of the 29 real embeddings. -/
theorem ht_bound (x y : R) : ht (x-y)^59 ≤ (2^58)^29 * ht (x^59-y^59) := by
  have hc : Fintype.card (InfinitePlace K) = 29 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,
      ← IsTotallyReal.finrank,degree]
  have hb (w : InfinitePlace K) :
      w ((↑(x-y):K)) ^ 59 ≤ (2:ℝ)^58 * w ((↑(x^59-y^59):K)) := by
    have hr := IsTotallyReal.isReal w
    rw [←norm_embedding_of_isReal hr, ←norm_embedding_of_isReal hr]
    change |embedding_of_isReal hr ((x:K)-(y:K))|^59 ≤
      2^58 * |embedding_of_isReal hr ((x:K)^59-(y:K)^59)|
    rw [map_sub,map_sub,map_pow,map_pow]
    exact all_bound _ _
  have h :
      (∏ w : InfinitePlace K, w ((↑(x-y):K)) ^ 59) ≤
      ∏ w : InfinitePlace K, ((2:ℝ)^58*w ((↑(x^59-y^59):K))) :=
    Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg _ _) _) (fun i _ => hb i)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc,
      ht_prod, ht_prod] at h
  exact_mod_cast h

theorem ht_descend {q d a x y : R} (hn : q ≠ 0)
    (hl : lam^30 ∣ q) (ha : a=1 ∨ a=5) (he : lam*d=a*q^2)
    (hd : Associated d (x^59-y^59)) : ht (x-y) < ht q := by
  have hp : 0 < ht q := Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hn)
  have hq : 59^30 ≤ ht q := by
    have htq := ht_dvd hl
    rw [ht_pow,ht_lam] at htq
    exact Nat.le_of_dvd hp htq
  have h1 : ht a ≤ 5^29 := by
    rcases ha with rfl|rfl
    · simp [ht]
    · have h5 := Ideal.absNorm_span_natCast (S:=R) 5
      rw [Ideal.absNorm_span_singleton,RingOfIntegers.rank,degree,Nat.cast_ofNat] at h5
      exact h5.le
  have h2 : ht (x^59-y^59) ≤ 5^29 * ht q^2 := by
    have h := congrArg ht he
    rw [ht_mul,ht_lam,ht_mul,ht_pow] at h
    rw [←ht_assoc hd]
    exact le_trans (show ht d ≤ ht a * ht q ^ 2 by omega) (Nat.mul_le_mul_right _ h1)
  by_contra! h
  have h3 := (Nat.pow_le_pow_left h 59).trans ((ht_bound x y).trans (Nat.mul_le_mul_left _ h2))
  have h4 : (2^58)^29*5^29 < ht q^57 :=
    lt_of_lt_of_le (by decide +kernel : (2^58)^29*5^29 < ((59:ℕ)^30)^57) (Nat.pow_le_pow_left hq _)
  rw [show ht q^59=ht q^57*ht q^2 by ring,←mul_assoc] at h3
  exact h4.not_ge (Nat.le_of_mul_le_mul_right h3 (by positivity))


structure Inputs : Prop where
  places : Nonempty Places
  class59 : ¬59 ∣ NumberField.classNumber K
  factorize : ¬59 ∣ NumberField.classNumber K →
    ∀ {P : Places} {q b a : R}, Datum P q b a → Nonempty (Factors P q b a)
  primary : ∀ (P : Places) (e : R), Primary e →
    (P.s e)^12 = (P.r e)^432 ∧ ((P.r e)^12 = 1 → ∃ t : R, e = t^59)
  rows : ∀ {P : Places} {q b a : R}, Datum P q b a → Factors P q b a →
    (∀ e : R, Primary e → (P.s e)^12 = (P.r e)^432) → P.r q = 0 ∧ P.s q = 0

theorem Datum.step (inp : Inputs) (h : Datum P q b a) :
    ∃ d x y : R, lam*d=a*q^2 ∧ Associated d (x^59-y^59) ∧ Datum P (x-y) (x*y) 1 := by
  obtain ⟨t⟩ := inp.factorize inp.class59 h
  obtain ⟨hr,hs⟩ := inp.rows h t (fun e he => (inp.primary P e he).1)
  obtain ⟨x,y,hc,hxy⟩ := split_pair h t hr (fun e he => (inp.primary P e he).2)
  have he := t.eqn
  obtain ⟨u,hu⟩ := h.ram
  have ed : t.d = a*lam^59*u^2 := by
    apply mul_left_cancel₀ lam_prime.ne_zero
    rw [he,hu]
    ring
  have hd : q ∣ t.d := ⟨a*lam^29*u,by rw [ed,hu];ring⟩
  have hd59 : lam^59 ∣ t.d := by rw [ed]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ha : a ∣ q := h.five
  have hd0 : t.d ≠ 0 := by
    intro h0
    have han := ne_zero_of_dvd_ne_zero h.nz ha
    exact (mul_ne_zero han (pow_ne_zero 2 h.nz)) (he.symm.trans (by rw [h0,mul_zero]))
  have hn : x-y ≠ 0 := by
    intro h1
    rw [sub_eq_zero.mp h1,sub_self] at hxy
    exact hd0 ((associated_zero_iff_eq_zero _).mp hxy)
  have hz (r : R →+* ZMod 709) (h0 : r q = 0) : r (x^59-y^59) = 0 := by
    obtain ⟨w,hw⟩ := hd.trans hxy.dvd
    rw [hw,map_mul,h0,zero_mul]
  refine ⟨t.d,x,y,he,hxy,hn,Or.inl rfl,diff_coprime hc,one_dvd _,diff_lam hc (hd59.trans hxy.dvd),?_,?_,?_⟩
  · rw [one_mul,H_diff]
    exact almost_next h.c he t.aq hxy
  · rw [one_mul,H_diff]; exact hz _ hr
  · rw [one_mul,H_diff]; exact hz _ hs

theorem descent (inp : Inputs) {q b a : R} (h : Datum P q b a) : False := by
  classical
  induction q using WellFounded.induction (measure ht).wf generalizing b a with
  | h q ih =>
    obtain ⟨d,x,y,hd,he,h'⟩ := h.step inp
    exact ih _ (ht_descend h.nz h.ram h.c hd he) h'

open Fermat559 F559Twist

set_option maxHeartbeats 2000000 in
theorem noWitness (inp : Inputs) : ∀ u b v w : ℤ, ¬ Fermat559.DWitness u b v w := by
  intro u b v w hd

  obtain ⟨P⟩ := inp.places
  obtain ⟨q,hqn,hc,h5,h59,h709,hq⟩ := lucas59 hd
  have he : (q:R)*H (b:R) (5*(q:R)^2) = (5:R)^115*(u:R)^118 := by
    simpa only [H,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun z : ℤ => (z:R)) hq
  have hc' : IsCoprime (q:R) (b:R) := hc.map (Int.castRingHom R)
  have h5' : (5:R) ∣ (q:R) := by simpa only [map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h5
  have h59' : (59:R)^2 ∣ (q:R) := by
    simpa only [map_pow,map_ofNat, Int.coe_castRingHom] using map_dvd (Int.castRingHom R) h59
  have hl : lam^30 ∣ (q:R) := by
    apply dvd_trans _ h59'
    apply dvd_trans _ (pow_dvd_pow_of_dvd lam_ramified.dvd 2)
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)

  have hz (r : R →+* ZMod 709) : r ((q:R)*H (b:R) (5*(q:R)^2)) = 0 := by
    have h0 : (u : ZMod 709) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 709).mpr h709
    rw [he,map_mul,map_pow,map_pow,map_intCast,h0,zero_pow (by decide : 118 ≠ 0),mul_zero]
  apply descent inp (P:=P) (q:=q) (b:=b) (a:=5)
  refine ⟨by exact_mod_cast hqn,Or.inr rfl,hc',h5',hl,?_,hz _,hz _⟩
  have hs : Supported 5 := ⟨1,by rw [pow_one];exact dvd_mul_right _ _⟩
  refine ⟨5^3,(5*u:R)^2,hs.pow _,?_⟩
  rw [he]
  apply Associated.of_eq
  ring

end F559Real
end

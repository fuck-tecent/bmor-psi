import Mathlib
/- Adapted from Anon16Fermat5p13.BArithmetic. -/

/- Adapted for exponent 43 from Anon16Fermat5p11, Parts 022 and 039. -/
namespace F543Arithmetic

def H (x y : ℤ) : ℤ := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4

theorem factor (x y : ℤ) : (x + y) * H x y = x^5 + y^5 := by
  unfold H
  ring

theorem curve (x y : ℤ) : 5*(x^2+y^2)^2 = 4*H x y + (x+y)^4 := by
  unfold H
  ring

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^43) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz13 : (p : ℤ) ∣ z^43 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz13
  rw [← hprim]
  exact Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) (Int.natCast_dvd.mp hpz)

theorem coprime_sum_y (hxy : IsCoprime x y) : IsCoprime (x+y) y := by
  simpa only [mul_one] using hxy.add_mul_left_left 1

theorem common_dvd_five (hxy : IsCoprime x y) {d : ℤ}
    (hs : d ∣ x+y) (hh : d ∣ H x y) : d ∣ 5 := by
  have hdy : IsCoprime d (y^4) :=
    ((coprime_sum_y hxy).of_isCoprime_of_dvd_left hs).pow_right
  apply hdy.dvd_of_dvd_mul_right
  have h : H x y - (x+y)*(x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3) = 5*y^4 := by
    unfold H
    ring
  rw [← h]
  exact dvd_sub hh (dvd_mul_of_dvd_left hs _)

theorem prime_five : Prime (5 : ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

theorem five_dvd_sum (he : x^5+y^5 = z^43) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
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

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^43)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 43)
  rw [← he, ← factor]
  exact dvd_mul_of_dvd_left hs _

theorem rebalance (hxy : IsCoprime x y) (hs : (5 : ℤ) ∣ x+y) :
    ∃ k : ℤ, H x y = 5*k ∧ IsCoprime (5*(x+y)) k := by
  have hy : ¬ (5 : ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hxy).isUnit_of_dvd' hs h)
  obtain ⟨t, ht⟩ := hs
  let w := t * (25*t^3 - 25*t^2*y + 10*t*y^2 - 2*y^3)
  let k := y^4 + 5*w
  have hk : H x y = 5*k := by
    have hx : x = 5*t-y := by omega
    dsimp only [H, k, w]
    rw [hx]
    ring
  have hk5 : ¬ (5 : ℤ) ∣ k := by
    intro h
    have hy4 : (5 : ℤ) ∣ y^4 := by
      have hi : k - 5*w = y^4 := by dsimp only [k]; ring
      rw [← hi]
      exact dvd_sub h (dvd_mul_right _ _)
    exact hy (prime_five.dvd_of_dvd_pow hy4)
  refine ⟨k, hk, (prime_five.coprime_iff_not_dvd.mpr hk5).mul_left ?_⟩
  apply coprime_of_common_five (Or.inr hk5)
  intro d hds hdk
  apply common_dvd_five hxy hds
  rw [hk]
  exact dvd_mul_of_dvd_right hdk _

theorem fortyThird_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^43) : ∃ a : ℤ, u = a^43 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^43 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a^43) (b^43)) : IsCoprime a b :=
  (h.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 43 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self b (by decide : 43 ≠ 0))

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^43) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ x+y = a^43 ∧ H x y = b^43) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ 5*(x+y) = a^43 ∧ H x y = 5*b^43) := by
  have hxy := coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^43 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := fortyThird_of_product hc hp
    obtain ⟨b, hb⟩ := fortyThird_of_product hc.symm ((mul_comm _ _).trans hp)
    rw [ha, hb] at hc
    exact Or.inr ⟨hz, a, b, coprime_roots hc, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := fortyThird_of_product hc hf
    obtain ⟨b, hb⟩ := fortyThird_of_product hc.symm ((mul_comm _ _).trans hf)
    rw [ha, hb] at hc
    exact Or.inl ⟨hz, a, b, coprime_roots hc, ha, hb⟩

end F543Arithmetic

namespace Fermat543

def H5 (x y : ℚ) : ℚ := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4

theorem h5_id (x y : ℚ) : 5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4 := by
  unfold H5
  ring

theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 43) (hh : H5 x y = b ^ 43) :
    (5 * (x ^ 2 + y ^ 2) / a ^ 86) ^ 2 = 20 * (b / a ^ 4) ^ 43 + 5 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination 5 * h

theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 43) (hh : H5 x y = b ^ 43) :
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

abbrev C43Affine : Prop :=
  ∀ u v : ℚ, v ^ 2 = 20 * u ^ 43 + 5 → u = 1

theorem H5_cast (x y : ℤ) :
    H5 (x : ℚ) (y : ℚ) = (F543Arithmetic.H x y : ℚ) := by
  simp [H5, F543Arithmetic.H]

variable {x y z : ℤ}

theorem sum_ne_zero (hn : x*y*z ≠ 0) (he : x^5+y^5 = z^43) : x+y ≠ 0 := by
  have h : (x+y) * F543Arithmetic.H x y ≠ 0 := by
    rw [F543Arithmetic.factor, he]
    exact pow_ne_zero 43 (right_ne_zero_of_mul hn)
  exact left_ne_zero_of_mul h

/-- This variant can be used if the ramified branch is handled directly. -/
abbrev NoRamified : Prop :=
  ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → (5:ℤ) ∣ z → x^5+y^5 ≠ z^43

theorem from_C43_and_branch (hC : C43Affine) (hR : NoRamified) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^43) := by
  intro x y z hg hn he
  rcases F543Arithmetic.split hg he with ⟨_, a, b, _, ha, hb⟩ | hr
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      norm_num at ha
      exact sum_ne_zero hn he ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^43 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
    have hsQ : (x:ℚ)+(y:ℚ) = (a:ℚ)^43 := by exact_mod_cast ha
    exact unramified_one_impossible haQ hxy hsQ hbQ (hC _ _ (unramified_map haQ hsQ hbQ))
  · exact hR x y z hg hn hr.1 he

end Fermat543

namespace F543Arithmetic

theorem H_pos {x y : ℤ} (hn : x*y ≠ 0) : 0 < H x y := by
  have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hn)
  unfold H
  nlinarith [sq_pos_of_pos hx, sq_nonneg (y^2), sq_nonneg (x^2-x*y), sq_nonneg (y^2-x*y)]

theorem b_pos {b : ℤ} (h : 0 < b^43) : 0 < b := by
  apply (Odd.strictMono_pow (by decide : Odd 43)).lt_iff_lt.mp
  simpa using h

private theorem mod5 {b t c : ℤ} (ht : ¬ (5:ℤ) ∣ t) (hh : b^43 = t^4+5*c) :
    (5:ℤ) ∣ b-1 := by
  have nz : (t : ZMod 5) ≠ 0 := by
    intro h
    exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp h)
  have eq : (b : ZMod 5)^43 = (t : ZMod 5)^4 := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, add_zero]
      using congrArg (fun n : ℤ => (n : ZMod 5)) hh
  have finite : ∀ a d : ZMod 5, d ≠ 0 → a^43 = d^4 → a = 1 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b-1) 5).mp
  rw [Int.cast_sub, Int.cast_one, finite _ _ nz eq, sub_self]

theorem unramified_residue {x y b : ℤ} (hs : ¬ (5 : ℤ) ∣ x+y) (hh : H x y = b^43) :
    (5 : ℤ) ∣ b-1 := by
  apply mod5 (c := -(x^3*y + x^2*y^2 + x*y^3)) hs
  rw [← hh]
  unfold H
  ring

theorem ramified_residue {x y u b : ℤ} (hc : IsCoprime x y)
    (hs : x+y = 5^42*u^43) (hh : H x y = 5*b^43) : (5 : ℤ) ∣ b-1 := by
  have hs5 : (5 : ℤ) ∣ x+y := by
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 42 ≠ 0)) _
  have hy : ¬ (5:ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hc).isUnit_of_dvd' hs5 h)
  let q := x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3
  apply mod5 (c := 5^40*u^43*q) hy
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  rw [← hh]
  calc
    H x y = 5*y^4 + (x+y)*q := by unfold H q; ring
    _ = _ := by rw [hs]; ring

end F543Arithmetic

namespace Fermat543

open F543Arithmetic

structure DWitness (u b v w : ℤ) : Prop where
  nz : u ≠ 0
  coprime : IsCoprime u b
  bpos : 0 < b
  b5 : (5:ℤ) ∣ b-1
  vpos : 0 < v
  curve : v^2 = 4*b^43 + 5^167*u^172
  square : w^2 = 2*v - 5^84*u^86
  nontrivial : w^2 ≠ 5^84*u^86

theorem from_D_integral (hD : ∀ u b v w : ℤ, ¬ DWitness u b v w) : NoRamified := by
  intro x y z hg hn h5 he
  have hxy : x*y ≠ 0 := left_ne_zero_of_mul hn
  have hs := sum_ne_zero hn he
  have hv : 0 < x^2+y^2 := by
    have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hxy)
    exact add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  have hd : (x-y)^2 = 2*(x^2+y^2) - (x+y)^2 := by ring
  have hnt : (x-y)^2 ≠ (x+y)^2 := by
    intro eq
    exact hxy (by nlinarith)
  have hc := F543Arithmetic.curve x y
  have hpos := H_pos hxy
  rcases F543Arithmetic.split hg he with hs' | ⟨_,a,b,hab,ha,hb⟩
  · exact hs'.1 h5
  · have ha5 : (5 : ℤ) ∣ a := prime_five.dvd_of_dvd_pow (n := 43) (by rw [←ha]; exact dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := ha5
    have hu : x+y = 5^42*u^43 := by
      apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
      rw [ha]
      ring
    have huz : u ≠ 0 := fun h => hs (by rw [hu,h]; norm_num)
    have hub : IsCoprime u b := hab.of_isCoprime_of_dvd_left (dvd_mul_left _ _)
    have hb5 := ramified_residue (coprime_xy hg he) hu hb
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

end Fermat543

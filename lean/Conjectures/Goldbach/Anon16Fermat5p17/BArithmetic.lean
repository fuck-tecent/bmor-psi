import Mathlib

section
/- Adapted for exponent 17 from Anon16Fermat5p11, Parts 022 and 039. -/
namespace F517Arithmetic

def H (x y : ℤ) : ℤ := x^4 - x^3*y + x^2*y^2 - x*y^3 + y^4

theorem factor (x y : ℤ) : (x + y) * H x y = x^5 + y^5 := by
  unfold H
  ring

theorem curve (x y : ℤ) : 5*(x^2+y^2)^2 = 4*H x y + (x+y)^4 := by
  unfold H
  ring

variable {x y z : ℤ}

theorem coprime_xy (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^17) : IsCoprime x y := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change Nat.Coprime x.natAbs y.natAbs
  apply Nat.coprime_of_dvd'
  intro p hp hpx hpy
  have hpz17 : (p : ℤ) ∣ z^17 := by
    rw [← he]
    exact dvd_add (dvd_pow (Int.natCast_dvd.mpr hpx) (by decide))
      (dvd_pow (Int.natCast_dvd.mpr hpy) (by decide))
  have hpz := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpz17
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

theorem five_dvd_sum (he : x^5+y^5 = z^17) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ x+y := by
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

theorem coprime_factors (hxy : IsCoprime x y) (he : x^5+y^5 = z^17)
    (hz : ¬ (5 : ℤ) ∣ z) : IsCoprime (x+y) (H x y) := by
  apply coprime_of_common_five _ (fun _ => common_dvd_five hxy)
  left
  intro hs
  apply hz
  apply prime_five.dvd_of_dvd_pow (n := 17)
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

theorem seventeenth_of_product {u v w : ℤ} (hc : IsCoprime u v)
    (he : u*v = w^17) : ∃ a : ℤ, u = a^17 := by
  have hc' : Nat.gcd u.natAbs v.natAbs = 1 := Int.isCoprime_iff_gcd_eq_one.mp hc
  have hg : IsUnit (gcd u.natAbs v.natAbs) := by
    change IsUnit (Nat.gcd u.natAbs v.natAbs)
    rw [hc']
    exact isUnit_one
  have he' : u.natAbs * v.natAbs = w.natAbs^17 := by
    rw [← Int.natAbs_mul, he, Int.natAbs_pow]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg he'
  rcases Int.natAbs_eq_iff.mp ha with hu|hu
  · exact ⟨a, by simpa only [Nat.cast_pow] using hu⟩
  · refine ⟨-(a : ℤ), ?_⟩
    rw [hu, Nat.cast_pow]
    ring

theorem coprime_roots {a b : ℤ} (h : IsCoprime (a^17) (b^17)) : IsCoprime a b :=
  (h.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide : 17 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self b (by decide : 17 ≠ 0))

theorem split (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (he : x^5 + y^5 = z^17) :
    (¬ (5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ x+y = a^17 ∧ H x y = b^17) ∨
    ((5 : ℤ) ∣ z ∧ ∃ a b : ℤ, IsCoprime a b ∧ 5*(x+y) = a^17 ∧ H x y = 5*b^17) := by
  have hxy := coprime_xy hprim he
  have hf := (factor x y).trans he
  by_cases hz : (5 : ℤ) ∣ z
  · obtain ⟨k, hk, hc⟩ := rebalance hxy (five_dvd_sum he hz)
    have hp : 5*(x+y)*k = z^17 := by
      rw [← hf, hk]
      ring
    obtain ⟨a, ha⟩ := seventeenth_of_product hc hp
    obtain ⟨b, hb⟩ := seventeenth_of_product hc.symm ((mul_comm _ _).trans hp)
    rw [ha, hb] at hc
    exact Or.inr ⟨hz, a, b, coprime_roots hc, ha, hk.trans (congrArg (5 * ·) hb)⟩
  · have hc := coprime_factors hxy he hz
    obtain ⟨a, ha⟩ := seventeenth_of_product hc hf
    obtain ⟨b, hb⟩ := seventeenth_of_product hc.symm ((mul_comm _ _).trans hf)
    rw [ha, hb] at hc
    exact Or.inl ⟨hz, a, b, coprime_roots hc, ha, hb⟩

end F517Arithmetic

namespace Fermat517

def H5 (x y : ℚ) : ℚ := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4

theorem h5_id (x y : ℚ) : 5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4 := by
  unfold H5
  ring

theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 17) (hh : H5 x y = b ^ 17) :
    (5 * (x ^ 2 + y ^ 2) / a ^ 34) ^ 2 = 20 * (b / a ^ 4) ^ 17 + 5 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination 5 * h

theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 17) (hh : H5 x y = b ^ 17) :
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

abbrev C17Affine : Prop :=
  ∀ u v : ℚ, v ^ 2 = 20 * u ^ 17 + 5 → u = 1

theorem H5_cast (x y : ℤ) :
    H5 (x : ℚ) (y : ℚ) = (F517Arithmetic.H x y : ℚ) := by
  simp [H5, F517Arithmetic.H]

variable {x y z : ℤ}

theorem sum_ne_zero (hn : x*y*z ≠ 0) (he : x^5+y^5 = z^17) : x+y ≠ 0 := by
  have h : (x+y) * F517Arithmetic.H x y ≠ 0 := by
    rw [F517Arithmetic.factor, he]
    exact pow_ne_zero 17 (right_ne_zero_of_mul hn)
  exact left_ne_zero_of_mul h

/-- This variant can be used if the ramified branch is handled directly. -/
abbrev NoRamified : Prop :=
  ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → (5:ℤ) ∣ z → x^5+y^5 ≠ z^17

theorem from_C17_and_branch (hC : C17Affine) (hR : NoRamified) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^17) := by
  intro x y z hg hn he
  rcases F517Arithmetic.split hg he with ⟨_, a, b, _, ha, hb⟩ | hr
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h] at ha
      norm_num at ha
      exact sum_ne_zero hn he ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^17 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    have haQ : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
    have hsQ : (x:ℚ)+(y:ℚ) = (a:ℚ)^17 := by exact_mod_cast ha
    exact unramified_one_impossible haQ hxy hsQ hbQ (hC _ _ (unramified_map haQ hsQ hbQ))
  · exact hR x y z hg hn hr.1 he

end Fermat517

namespace F517Arithmetic

theorem H_pos {x y : ℤ} (hn : x*y ≠ 0) : 0 < H x y := by
  have hx : 0 < x^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hn)
  unfold H
  nlinarith [sq_pos_of_pos hx, sq_nonneg (y^2), sq_nonneg (x^2-x*y), sq_nonneg (y^2-x*y)]

theorem b_pos {b : ℤ} (h : 0 < b^17) : 0 < b := by
  apply (Odd.strictMono_pow (by decide : Odd 17)).lt_iff_lt.mp
  simpa using h

private theorem mod5 {b t c : ℤ} (ht : ¬ (5:ℤ) ∣ t) (hh : b^17 = t^4+5*c) :
    (5:ℤ) ∣ b-1 := by
  have nz : (t : ZMod 5) ≠ 0 := by
    intro h
    exact ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp h)
  have eq : (b : ZMod 5)^17 = (t : ZMod 5)^4 := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    simpa only [Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, add_zero]
      using congrArg (fun n : ℤ => (n : ZMod 5)) hh
  have finite : ∀ a d : ZMod 5, d ≠ 0 → a^17 = d^4 → a = 1 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (b-1) 5).mp
  rw [Int.cast_sub, Int.cast_one, finite _ _ nz eq, sub_self]

theorem unramified_residue {x y b : ℤ} (hs : ¬ (5 : ℤ) ∣ x+y) (hh : H x y = b^17) :
    (5 : ℤ) ∣ b-1 := by
  apply mod5 (c := -(x^3*y + x^2*y^2 + x*y^3)) hs
  rw [← hh]
  unfold H
  ring

theorem ramified_residue {x y u b : ℤ} (hc : IsCoprime x y)
    (hs : x+y = 5^16*u^17) (hh : H x y = 5*b^17) : (5 : ℤ) ∣ b-1 := by
  have hs5 : (5 : ℤ) ∣ x+y := by
    rw [hs]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 16 ≠ 0)) _
  have hy : ¬ (5:ℤ) ∣ y := fun h =>
    prime_five.not_isUnit ((coprime_sum_y hc).isUnit_of_dvd' hs5 h)
  let q := x^3 - 2*x^2*y + 3*x*y^2 - 4*y^3
  apply mod5 (c := 5^14*u^17*q) hy
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  rw [← hh]
  calc
    H x y = 5*y^4 + (x+y)*q := by unfold H q; ring
    _ = _ := by rw [hs]; ring

end F517Arithmetic

namespace Fermat517

open F517Arithmetic

structure DWitness (u b v w : ℤ) : Prop where
  nz : u ≠ 0
  coprime : IsCoprime u b
  bpos : 0 < b
  b5 : (5:ℤ) ∣ b-1
  vpos : 0 < v
  curve : v^2 = 4*b^17 + 5^63*u^68
  square : w^2 = 2*v - 5^32*u^34
  nontrivial : w^2 ≠ 5^32*u^34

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
  have hc := F517Arithmetic.curve x y
  have hpos := H_pos hxy
  rcases F517Arithmetic.split hg he with hs' | ⟨_,a,b,hab,ha,hb⟩
  · exact hs'.1 h5
  · have ha5 : (5 : ℤ) ∣ a := prime_five.dvd_of_dvd_pow (n := 17) (by rw [←ha]; exact dvd_mul_right _ _)
    obtain ⟨u,rfl⟩ := ha5
    have hu : x+y = 5^16*u^17 := by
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

end Fermat517
end

section
/- Adapted for exponent 17 from Anon16Fermat5p11, Parts 019 and 038. -/
namespace F517Golden

abbrev R := QuadraticAlgebra ℤ 1 1

theorem norm_zero {x : R} (h : x.norm = 0) : x = 0 := by
  rw [QuadraticAlgebra.norm_def] at h
  by_cases hi : x.im = 0
  · rw [hi] at h
    have hr : x.re = 0 := by nlinarith
    exact QuadraticAlgebra.ext hr hi
  have hir : (x.im : ℚ) ≠ 0 := by exact_mod_cast hi
  have hr : (x.re : ℚ)*x.re + 1*x.re*x.im - 1*x.im*x.im = 0 := by exact_mod_cast h
  exfalso
  apply (show ¬ IsSquare (5:ℚ) by norm_num)
  refine ⟨(2*(x.re:ℚ)+x.im)/x.im, ?_⟩
  field_simp
  linear_combination -4 * hr

instance domain : IsDomain R := by
  have : NoZeroDivisors R := by
    constructor
    intro a b h
    have hab : a.norm*b.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp hab).imp norm_zero norm_zero
  exact NoZeroDivisors.to_isDomain R

private theorem rounded (a n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, -(n.natAbs : ℤ) ≤ 2*(a-n*q) ∧ 2*(a-n*q) ≤ n.natAbs := by
  have hp := Int.natAbs_pos.mpr hn
  have hl := Int.le_bmod (x:=a) hp
  have hu := Int.bmod_le (x:=a) hp
  have hr := Int.bmod_add_bdiv a n.natAbs
  have hh : -(n.natAbs : ℤ) ≤ 2*(a-(n.natAbs:ℤ)*a.bdiv n.natAbs) ∧
      2*(a-(n.natAbs:ℤ)*a.bdiv n.natAbs) ≤ n.natAbs := by omega
  rcases (Int.natAbs_eq_iff.mp (rfl : n.natAbs = n.natAbs)) with e|e
  · refine ⟨a.bdiv n.natAbs, ?_⟩
    rwa [← show n*(a.bdiv n.natAbs) = n.natAbs*(a.bdiv n.natAbs) by nth_rw 1 [e]] at hh
  · refine ⟨-a.bdiv n.natAbs, ?_⟩
    rw [show n*(-a.bdiv n.natAbs) = n.natAbs*(a.bdiv n.natAbs) by
      rw [mul_neg, ← neg_mul, neg_eq_iff_eq_neg.mpr e]]
    exact hh

private theorem bound {x y m : ℤ} (hm : 0 < m)
    (hx : -m ≤ 2*x ∧ 2*x ≤ m) (hy : -m ≤ 2*y ∧ 2*y ≤ m) :
    |x*x+1*x*y-1*y*y| < m*m := by
  have h1 : 4*x^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  have h2 : 4*y^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have h3 := mul_pos hm hm
  rw [abs_lt]
  constructor
  · nlinarith only [h2,h3,sq_nonneg (x+y),sq_nonneg x]
  · nlinarith only [h1,h3,sq_nonneg (x-y),sq_nonneg y]

theorem euclidean (x d : R) (hd : d ≠ 0) :
    ∃ q : R, (x-d*q).norm.natAbs < d.norm.natAbs := by
  have hn : d.norm ≠ 0 := fun h => hd (norm_zero h)
  have hp : 0 < (d.norm.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  obtain ⟨a,ha⟩ := rounded (x*star d).re d.norm hn
  obtain ⟨b,hb⟩ := rounded (x*star d).im d.norm hn
  let q : R := ⟨a,b⟩
  have eq : (x-d*q)*star d = x*star d - algebraMap ℤ R d.norm*q := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ring
  have h : |((x-d*q)*star d).norm| < (d.norm.natAbs:ℤ) * d.norm.natAbs := by
    rw [eq, QuadraticAlgebra.norm_def]
    apply bound hp
    · simpa [q] using ha
    · simpa [q] using hb
  rw [map_mul, QuadraticAlgebra.norm_star, Int.abs_eq_natAbs, Int.natAbs_mul] at h
  refine ⟨q, Nat.lt_of_mul_lt_mul_right (a:=d.norm.natAbs) ?_⟩
  exact_mod_cast h

theorem bezout (x y : R) :
    ∃ d : R, d ∣ x ∧ d ∣ y ∧ ∃ m n : R, d = m*x+n*y := by
  classical
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨0, by rw [hxy.1], by rw [hxy.2], 0, 0, by simp⟩
  let P : ℕ → Prop := fun k => ∃ d : R, d ≠ 0 ∧ d.norm.natAbs = k ∧
    ∃ m n : R, d = m*x+n*y
  have hp : ∃ k, P k := by
    by_cases hx : x = 0
    · exact ⟨_,y,fun h => hxy ⟨hx,h⟩,rfl,0,1,by simp⟩
    · exact ⟨_,x,hx,rfl,1,0,by simp⟩
  obtain ⟨d,hd,hdn,m,n,he⟩ := Nat.find_spec hp
  have all (a b : R) : d ∣ a*x+b*y := by
    obtain ⟨q,hq⟩ := euclidean (a*x+b*y) d hd
    have hz : a*x+b*y-d*q = 0 := by
      by_contra hn
      apply not_le_of_gt hq
      rw [hdn]
      apply Nat.find_min' hp
      exact ⟨_,hn,rfl,a-m*q,b-n*q,by rw [he]; ring⟩
    exact ⟨q,sub_eq_zero.mp hz⟩
  exact ⟨d, by simpa using all 1 0, by simpa using all 0 1, m,n,he⟩

end F517Golden

namespace F517Golden
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1
private abbrev p : G := QuadraticAlgebra.omega

private def Good (x : G) : Prop := ∃ (a : Fin 17) (z : G), x * p^a.val = z^17

private theorem pinv : p * (p-1) = 1 := by
  ext <;> simp [p]

private theorem down {x : G} (h : Good (x*p)) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases hlt : a.val < 16
  · refine ⟨⟨a.val+1,by omega⟩,z,?_⟩
    change x*p^(a.val+1) = z^17
    rw [pow_succ', ← mul_assoc, he]
  · have ha : a.val = 16 := by omega
    rw [ha,mul_assoc,←pow_succ'] at he
    refine ⟨0,z*(p-1),?_⟩
    change x*p^0 = (z*(p-1))^17
    rw [mul_pow, ← he, mul_assoc, ← mul_pow, pinv, one_pow, pow_zero]

private theorem up {x : G} (h : Good (x*(p-1))) : Good x := by
  obtain ⟨a,z,he⟩ := h
  by_cases ha : a.val = 0
  · rw [ha,pow_zero,mul_one] at he
    refine ⟨16,z*p,?_⟩
    change x*p^16 = (z*p)^17
    rw [mul_pow, ← he, pow_succ' p 16, ← mul_assoc, mul_assoc x (p-1) p,
        mul_comm (p-1) p, pinv, mul_one]
  · refine ⟨⟨a.val-1,by omega⟩,z,?_⟩
    change x*p^(a.val-1) = z^17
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
        exact ⟨0, 1, by change (1:G)*p^0 = (1:G)^17; simp⟩
      · subst a
        exact ⟨0, -1, by change (-1:G)*p^0 = (-1:G)^17; ring⟩
    by_cases ha : a = 0
    · subst a
      simp only [zero_mul, zero_add, zero_sub] at h
      have hu : IsUnit b := isUnit_of_mul_isUnit_left
        (Int.isUnit_iff.mpr (show b*b=1 ∨ b*b= -1 by omega))
      rcases Int.isUnit_iff.mp hu with e|e
      · subst b
        exact ⟨16, p, by change p*p^16 = p^17; ring⟩
      · subst b
        exact ⟨16, -p, by change (-p)*p^16 = (-p)^17; ring⟩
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

theorem seventeenth_unit (x : QuadraticAlgebra ℤ 1 1) (hx : IsUnit x) :
    ∃ (a : Fin 17) (z : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = z^17 :=
  good_unit x hx

theorem extract_bezout {R : Type*} [CommRing R] [IsDomain R] {x y b : R}
    (hc : IsCoprime x y) (he : x*y=b^17)
    (hb : ∃ d : R, d ∣ x ∧ d ∣ b ∧ ∃ m n : R, d = m*x+n*b) :
    ∃ d : R, ∃ u : R, IsUnit u ∧ d^17*u = x := by
  obtain ⟨d,hx,hb,m,n,hd⟩ := hb
  have h1 : d^17 ∣ x := by
    have hp : IsCoprime (d^17) y :=
      (hc.of_isCoprime_of_dvd_left hx).pow_left
    apply hp.dvd_of_dvd_mul_right
    rw [he]
    exact pow_dvd_pow_of_dvd hb 17
  have h2 : x ∣ d^17 := by
    have hm : x ∣ d - n*b := by rw [hd,add_sub_cancel_right]; exact dvd_mul_left _ _
    have hn : x ∣ (n*b)^17 := by rw [mul_pow, ← he]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hn).mp (hm.trans (sub_dvd_pow_sub_pow d (n*b) 17))
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨d,u,u.isUnit,hu⟩

theorem twist
    (x : QuadraticAlgebra ℤ 1 1) (hc : IsCoprime x (star x))
    (b : ℤ) (hb : x.norm = b^17) :
    ∃ (a : Fin 17) (β : QuadraticAlgebra ℤ 1 1), x * QuadraticAlgebra.omega^a.val = β^17 := by
  have he : x * star x = (algebraMap ℤ (QuadraticAlgebra ℤ 1 1) b)^17 := by
    rw [← algebraMap_norm_eq_mul_star, hb, map_pow]
  obtain ⟨d,u,hu,hdu⟩ := extract_bezout hc he (bezout _ _)
  obtain ⟨a,z,hz⟩ := seventeenth_unit u hu
  exact ⟨a,d*z,by rw [←hdu,mul_assoc,hz,mul_pow]⟩

end F517Golden
end

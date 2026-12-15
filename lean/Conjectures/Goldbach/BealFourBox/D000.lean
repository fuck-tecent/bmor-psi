import Mathlib
import Conjectures.Goldbach.BealFourBox.I000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Eisenstein.Basic
section
section
namespace OAI.NumberTheory.Beal
abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)
namespace Eisenstein
open QuadraticAlgebra
variable {z : Eisenstein}
def sqrtm3 : Eisenstein := ⟨1, 2⟩
theorem sqrtm3_sq : sqrtm3 ^ 2 = -3 := by decide
theorem sqrtm3_ne_zero : sqrtm3 ≠ 0 := by decide
theorem sqrtm3_norm : sqrtm3.norm = 3 := by decide
theorem sqrtm3_star : star sqrtm3 = - sqrtm3 := by decide
theorem omega_cube : (ω : Eisenstein) ^ 3 = 1 := by decide
theorem omega_sq : (ω : Eisenstein) ^ 2 = -1 - ω := by decide
theorem norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  rw [norm_def]
  nlinarith [sq_nonneg (z.re - z.im)]
theorem norm_pos (hz : z ≠ 0) : 0 < z.norm := by
  contrapose! hz
  rw [norm_def] at hz
  have h : z.re ^ 2 + z.im ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - z.im)]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at h
  exact QuadraticAlgebra.ext h.1 h.2
theorem cast_norm (z : Eisenstein) : (z.norm : Eisenstein) = z * star z :=
  z.algebraMap_norm_eq_mul_star
def quo (a b : Eisenstein) : Eisenstein :=
  ⟨(a * star b).re / b.norm, (a * star b).im / b.norm⟩
theorem rem_lt (a b : Eisenstein) (hb : b ≠ 0) :
    (a - b * quo a b).norm < b.norm := by
  have hp := norm_pos hb
  apply lt_of_mul_lt_mul_right _ hp.le
  conv_lhs => rhs; rw [← norm_star b]
  rw [← map_mul]
  have hre : (a - b * quo a b) * star b =
      ⟨(a * star b).re % b.norm, (a * star b).im % b.norm⟩ := by
    rw [sub_mul, mul_right_comm, ← cast_norm]
    ext <;> simp [quo, Int.emod_def]
  rw [hre, norm_def]
  generalize a * star b = u
  change u.re % b.norm * _ + -1 * _ * _ - -1 * _ * _ < _
  have hl := Int.emod_nonneg u.re hp.ne'
  have hr := Int.emod_nonneg u.im hp.ne'
  have hlo := Int.emod_lt_of_pos u.re hp
  have hro := Int.emod_lt_of_pos u.im hp
  rcases le_total (u.re % b.norm) (u.im % b.norm) with h|h <;> nlinarith
instance : EuclideanDomain Eisenstein where
  quotient := quo
  quotient_zero _ := by simp [quo]
  remainder a b := a - b * quo a b
  quotient_mul_add_remainder_eq _ _ := by abel
  r a b := a.norm.toNat < b.norm.toNat
  r_wellFounded := (measure _).wf
  remainder_lt a b hb := (Int.toNat_lt_toNat (norm_pos hb)).mpr (rem_lt a b hb)
  mul_left_not_lt a b hb := by
    rw [map_mul, not_lt]
    exact Int.toNat_le_toNat (by nlinarith [norm_nonneg a, norm_pos hb])
theorem isUnit_iff : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg z
  omega
theorem unit_cases (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2 := by
  rcases z with ⟨x,y⟩
  rw [isUnit_iff, norm_def] at hz
  change x*x + -1*x*y - -1*y*y = 1 at hz
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  interval_cases x <;> interval_cases y <;> revert hz <;> decide
theorem unit_cube (hz : IsUnit z) : z ^ 3 = 1 ∨ z ^ 3 = -1 := by
  rcases unit_cases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem omega_unit : IsUnit (ω : Eisenstein) := isUnit_iff.mpr (by decide)
end Eisenstein
end OAI.NumberTheory.Beal
end
end

-- OAI.NumberTheory.Beal.Eisenstein.TwoCube
section
namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra
theorem coprime_coord {α : Eisenstein} (h : IsCoprime α (star α)) :
    IsCoprime α.re α.im := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.re + b.re, -a.im - b.re + b.im, ?_⟩
  have h' := congrArg re h
  simp only [re_add, re_mul, re_star, im_star, re_one] at h'
  linear_combination h'
variable {x y z : ℤ} {n : ℕ}
private theorem p3 : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three
theorem pair (hc : IsCoprime x y) :
    ∃ e : ℕ, ∃ α : Eisenstein, e ≤ 1 ∧ (e = 1 ↔ 3 ∣ x+y) ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * α ∧
      IsCoprime α.norm (x+y) ∧ IsCoprime α.norm 3 := by
  have hx : IsCoprime x (x+y) := by simpa [add_comm] using hc.add_mul_left_right 1
  have hy : IsCoprime y (x+y) := by simpa using hc.symm.add_mul_left_right 1
  by_cases hd : 3 ∣ x+y
  · obtain ⟨k,hk⟩ := hd
    obtain rfl : x = 3*k-y := by omega
    let α : Eisenstein := ⟨2*k-y,k⟩
    have hα : IsCoprime α.norm (3*k-y+y) := by
      rw [show α.norm = -((3*k-y)*y) + (3*k-y+y)*k by simp only [α,norm_def]; ring]
      exact (hx.mul_left hy).neg_left.add_mul_left_left k
    refine ⟨1,α,le_rfl,by simp [hk], ?_, hα, hα.of_isCoprime_of_dvd_right ⟨k,hk⟩⟩
    ext <;> simp [sqrtm3, sq, α] <;> ring
  refine ⟨0,ω * (x : Eisenstein) + ω^2 * (y : Eisenstein),by decide, by simp [hd], by simp, ?_⟩
  have hc3 := p3.coprime_iff_not_dvd.mpr hd
  have he : (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm =
      -(3*(x*y)) + (x+y)*(x+y) := by simp [norm_def,sq]; ring
  rw [he]
  refine ⟨(hc3.mul_left (hx.mul_left hy)).neg_left.add_mul_left_left _, ?_⟩
  rw [add_comm, ← mul_neg]
  exact (hc3.symm.mul_left hc3.symm).add_mul_left_left _
private theorem unit_absorb (hn : ¬3 ∣ n) {u : Eisenstein} (hu : IsUnit u) :
    ∃ v : Eisenstein, u = v ^ n ∨ u = -(v ^ n) := by
  have hsq : (n*n) % 3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with h|h <;> rw [h]
  refine ⟨u^n, ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, n*n = 1 + 3*k := ⟨n*n/3, by omega⟩
  rw [← pow_mul, hk, pow_add, pow_one, pow_mul]
  rcases unit_cube hu with h|h
  · simp [h]
  rcases Nat.even_or_odd k with he|ho
  · simp [h, he.neg_one_pow]
  · simp [h, ho.neg_one_pow]
theorem absorb (hn : ¬3 ∣ n) {u α : Eisenstein}
    (h : Associated (u ^ n) α) :
    ∃ β : Eisenstein, α = β ^ n ∨ (¬Odd n ∧ α = -(β ^ n)) := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v,hv|hv⟩ := unit_absorb hn w.isUnit
  · exact ⟨u*v, Or.inl (by rw [mul_pow,hv])⟩
  rw [hv, mul_neg, ← mul_pow]
  by_cases ho : Odd n
  · exact ⟨-(u*v), Or.inl (by rw [ho.neg_pow])⟩
  · exact ⟨u*v, Or.inr ⟨ho,rfl⟩⟩
theorem pair_coprime {d α : Eisenstein}
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = d * α)
    (hc : IsCoprime α.norm (x+y)) : IsCoprime α (star α) := by
  have hc' : IsCoprime (α.norm : Eisenstein) ((x+y : ℤ) : Eisenstein) :=
    hc.map (Int.castRingHom Eisenstein)
  have ht : star d * star α + d * α = -((x+y : ℤ) : Eisenstein) := by
    rw [← star_mul', ← he]
    ext <;> simp [sq] <;> ring
  rw [cast_norm] at hc'
  have hn := hc'.of_mul_left_left.neg_right
  rw [← ht] at hn
  exact hn.of_add_mul_right_right.of_mul_right_right
private theorem splitElem {α : Eisenstein} {t : ℤ}
    (hc : IsCoprime α (star α)) (ht : IsCoprime α.norm t)
    (hn : ¬3 ∣ n) (he : α.norm * t = z ^ n) :
    ∃ β : Eisenstein,
      (α = β^n ∨ (¬Odd n ∧ α = -(β^n))) ∧
      IsCoprime β (star β) := by
  have he' := congrArg (Int.cast (R := Eisenstein)) he
  rw [Int.cast_mul, Int.cast_pow, cast_norm, mul_assoc] at he'
  have ht' : IsCoprime (α.norm : Eisenstein) (t : Eisenstein) :=
    ht.map (Int.castRingHom Eisenstein)
  rw [cast_norm] at ht'
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (hc.mul_right ht'.of_mul_left_left) he'
  obtain ⟨β,hβ⟩ := absorb hn hu
  obtain ⟨k,rfl⟩ : β ∣ α := by
    have hd : β ∣ β^n := dvd_pow_self _ (by omega)
    rcases hβ with rfl | ⟨_,rfl⟩
    · exact hd
    · exact dvd_neg.mpr hd
  rw [star_mul'] at hc
  exact ⟨β,hβ,hc.of_mul_left_left.of_mul_right_left⟩
structure SplitData (x y z : ℤ) (n e : ℕ)
    (s : ℤ) (β : Eisenstein) : Prop where
  e_le : e ≤ 1
  e_sum : e = 1 ↔ 3 ∣ x+y
  e_z : e = 1 ↔ 3 ∣ z
  sum_eq : x+y = 3^(e*(n-1))*s^n
  norm_eq : x^2 - x*y + y^2 = 3^e * β.norm^n
  z_eq : z = 3^e * s * β.norm
  s_pos : 0 < s
  norm_pos : 0 < β.norm
  coprime : IsCoprime β (star β)
  coprime_three : IsCoprime β.norm 3
  coprime_sum : IsCoprime β.norm (x+y)
private theorem splitRest {w : ℤ} {e : ℕ}
    (hn : n ≠ 0) (hz : 0 < z) (hw : 0 ≤ w)
    (he : e ≤ 1) (h : w ^ n * (3^e * (x+y)) = z ^ n) :
    0 < w ∧ ∃ s : ℤ, 0 < s ∧ z = 3^e * s * w ∧
      x+y = 3^(e*(n-1))*s^n := by
  obtain ⟨k,rfl⟩ : w ∣ z := (Int.pow_dvd_pow_iff hn).mp ⟨_,h.symm⟩
  have hk : 0 < k := pos_of_mul_pos_right hz hw
  have hw' : 0 < w := pos_of_mul_pos_left hz hk.le
  rw [mul_pow] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n hw'.ne') h
  obtain ⟨s,rfl⟩ : (3:ℤ)^e ∣ k := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · simp
    · rw [pow_one] at h' ⊢
      exact p3.dvd_of_dvd_pow ⟨_, h'.symm⟩
  have hp : 0 < (3:ℤ)^e := pow_pos (by decide) _
  refine ⟨hw',s,pos_of_mul_pos_right hk hp.le, mul_comm .., ?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [h',mul_pow,pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
private theorem three_z (hn : n ≠ 0) (he : x^3+y^3 = z^n) :
    3 ∣ x+y ↔ 3 ∣ z := by
  have h : (x+y)^3 = z^n + 3*(x*y*(x+y)) := by rw [← he]; ring
  rw [← p3.dvd_pow_iff_dvd hn (a := z),
    ← p3.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h, dvd_add_left (dvd_mul_right ..)]
theorem split_pm (hn : ¬3 ∣ n) (hc : IsCoprime x y) (hz : 0 < z)
    (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n ∨
        (¬Odd n ∧ ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(sqrtm3^e * β^n))) := by
  obtain ⟨e,α,he1,hes,hα,hs,h3⟩ := pair hc
  have hq : x^2 - x*y + y^2 = 3^e * α.norm := by
    calc
      _ = (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm := by
        simp [norm_def,sq]; ring
      _ = _ := by rw [hα,map_mul,map_pow,sqrtm3_norm]
  have hp : α.norm * (3^e * (x+y)) = z^n := by
    rw [← he, ← mul_assoc, mul_comm α.norm, ← hq]; ring
  obtain ⟨β,hβ,hcβ⟩ :=
    splitElem (pair_coprime hα hs) (h3.pow_right.mul_right hs) hn hp
  have hn0 : n ≠ 0 := by omega
  have ht : α.norm = β.norm ^ n := by
    rcases hβ with rfl | ⟨_,rfl⟩ <;> simp
  rw [ht] at hq hp hs h3
  obtain ⟨hw,s,hsp,hze,hse⟩ := splitRest hn0 hz (norm_nonneg _) he1 hp
  refine ⟨e,s,β,⟨he1,hes,hes.trans (three_z hn0 he),hse,hq,hze,hsp,hw,hcβ,
    h3.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0),
    hs.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0)⟩, ?_⟩
  rcases hβ with rfl | ⟨hno,rfl⟩
  · exact Or.inl hα
  · exact Or.inr ⟨hno, hα.trans (mul_neg ..)⟩
theorem split (hn : ¬3 ∣ n) (ho : Odd n) (hc : IsCoprime x y)
    (hz : 0 < z) (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n := by
  obtain ⟨e,s,β,hd,h|⟨hno,_⟩⟩ := split_pm hn hc hz he
  · exact ⟨e,s,β,hd,h⟩
  · exact (hno ho).elim
end OAI.NumberTheory.Beal.Eisenstein
end

-- OAI.NumberTheory.Beal.Eisenstein.Descent334
-- Copyright (c) 2015 Microsoft Corporation. All rights reserved.
-- Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
section
namespace OAI.NumberTheory.Beal.Eisenstein.Descent334
private theorem two : Prime (2:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_two
private theorem three : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three
variable {x y c : ℤ}
private theorem cop_other {p : ℤ} (hp : Prime p) (hc : IsCoprime x y)
    (hn : ¬IsCoprime p x) : IsCoprime p y := by
  rw [hp.coprime_iff_not_dvd, not_not] at hn
  exact hc.of_isCoprime_of_dvd_left hn
private def Shape (c x : ℤ) : Prop :=
  ∃ k : ℕ, ∃ t : ℤ, Associated x (4^k * (c * t^8))
private theorem Shape.dvd (h : Shape c x) : c ∣ x := by
  obtain ⟨_,_,h⟩ := h
  exact h.dvd_iff_dvd_right.mpr (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
private theorem Shape.neg (h : Shape c x) : Shape c (-x) := by
  obtain ⟨k,t,h⟩ := h
  exact ⟨k,t,(Int.associated_iff_natAbs.mpr (Int.natAbs_neg _)).trans h⟩
private theorem Shape.divFour (h : Shape 243 (4*x)) : Shape 243 x := by
  obtain ⟨_|k,t,h⟩ := h
  · rw [pow_zero, one_mul] at h
    have hd : (2:ℤ) ∣ 243 * t^8 := h.dvd_iff_dvd_right.mp (by omega)
    obtain ⟨b,rfl⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd hd).resolve_left (by decide))
    rw [show 243 * (2*b)^8 = 4*(4^3 * (243*b^8)) by ring] at h
    exact ⟨3,b,h.of_mul_left (Associated.refl _) (by decide)⟩
  · rw [pow_succ', mul_assoc] at h
    exact ⟨k,t,h.of_mul_left (Associated.refl _) (by decide)⟩
private theorem Shape.mul_const (h : Shape 1 y) : Shape c (c*y) := by
  obtain ⟨k,t,h⟩ := h
  refine ⟨k,t,?_⟩
  rw [mul_left_comm]
  rw [one_mul] at h
  exact h.mul_left _
private theorem Shape.splitRight (hc : IsCoprime x y) (ho : IsCoprime 2 x)
    {k : ℕ} {t : ℤ} (h : Associated (x*y) (4^k * t^8)) :
    Shape 1 x ∧ Shape 1 y := by
  have hc' : IsCoprime (4^k) x := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact ho.pow_left.pow_left
  obtain ⟨b,rfl⟩ := hc'.dvd_of_dvd_mul_left (h.dvd_iff_dvd_right.mpr (dvd_mul_right ..))
  rw [mul_left_comm] at h
  have hs := (h.of_mul_left (Associated.refl _) (pow_ne_zero _ (by decide))).symm
  have hc'' := hc.of_mul_right_right
  obtain ⟨s,hsx⟩ := exists_associated_pow_of_associated_pow_mul hc'' hs
  rw [mul_comm x] at hs
  obtain ⟨v,hvb⟩ := exists_associated_pow_of_associated_pow_mul hc''.symm hs
  exact ⟨⟨0,s,by simpa using hsx.symm⟩, ⟨k,v,by rw [one_mul]; exact hvb.symm.mul_left _⟩⟩
private theorem Shape.split (hc : IsCoprime x y) (hx : IsCoprime 3 x)
    (h : Shape 243 (x*y)) : Shape 1 x ∧ Shape 243 y := by
  have hx' : IsCoprime 243 x := by
    rw [show (243:ℤ) = 3^5 by decide]
    exact hx.pow_left
  obtain ⟨b,rfl⟩ := hx'.dvd_of_dvd_mul_left h.dvd
  obtain ⟨k,t,h⟩ := h
  rw [mul_left_comm, mul_left_comm (4^k)] at h
  have h' := h.of_mul_left (Associated.refl _) (by decide)
  have hc' := hc.of_mul_right_right
  obtain ⟨h1,h2⟩ : Shape 1 x ∧ Shape 1 b := by
    by_cases ho : IsCoprime 2 x
    · exact Shape.splitRight hc' ho h'
    rw [mul_comm x] at h'
    exact (Shape.splitRight hc'.symm (cop_other two hc' ho) h').symm
  exact ⟨h1,h2.mul_const⟩
private theorem Shape.small (h : Shape c x) (h8 : ¬8 ∣ x) :
    ∃ d t : ℤ, t % 2 = 1 ∧ (d=1 ∨ d=4) ∧ Associated x (d * (c * t^8)) := by
  obtain ⟨k,t,h⟩ := h
  rw [h.dvd_iff_dvd_right] at h8
  refine ⟨_,t,?_,?_,h⟩
  · by_contra hn
    obtain ⟨u,rfl⟩ : 2 ∣ t := by omega
    exact h8 ⟨4^k*(c*(32*u^8)), by ring⟩
  · match k with
    | 0 | 1 => decide
    | k+2 => exact (h8 ⟨2*4^k*(c*t^8), by ring⟩).elim
private theorem powMod (x m : ℤ) (n : ℕ) : x^n % m = (x % m)^n % m :=
  Int.ModEq.pow n (Int.emod_emod x m).symm
private theorem odd_eighth (ho : x % 2 = 1) : x^8 % 32 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg x (by decide : (32:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 32)
  have hh : x % 32 % 2 = 1 := by omega
  generalize x % 32 = r at h0 h1 hh ⊢
  interval_cases r <;> revert hh <;> decide
private theorem Shape.mod32 (h : Shape c x) (ho : x % 2 = 1) :
    x % 32 = c % 32 ∨ x % 32 = (-c) % 32 := by
  obtain ⟨_,t,ht,rfl|rfl,h⟩ := h.small (by omega)
  · rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at h
    rcases h with rfl|rfl
    · left; rw [Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
    · right; rw [← neg_mul,Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
  · have : 4 ∣ x := h.dvd_iff_dvd_right.mpr (dvd_mul_right ..)
    omega
variable {w : ℤ}
private theorem not_both_odd (hx : Shape 1 x) (hy : Shape 243 y) (hs : x+y = w^2)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) : False := by
  have h := congrArg (· % 32) hs
  rw [Int.add_emod, powMod] at h
  have check : ∀ r : Fin 32,
      let s := (r.val : ℤ)^2 % 32
      20 ≠ s ∧ 14 ≠ s ∧ 18 ≠ s ∧ 12 ≠ s := by decide
  let r : Fin 32 := ⟨(w % 32).toNat, by omega⟩
  specialize check r
  have hr : (r.val : ℤ) = w % 32 := Int.toNat_of_nonneg (by omega)
  rw [hr] at check
  rcases hx.mod32 hxo with h1 | h1 <;> rcases hy.mod32 hyo with h2|h2 <;>
    rw [h1,h2] at h
  · exact check.1 h
  · exact check.2.1 h
  · exact check.2.2.1 h
  · exact check.2.2.2 h
private theorem odd_or (hc : IsCoprime x y) : x % 2 = 1 ∨ y % 2 = 1 := by
  by_cases hd : IsCoprime 2 x
  · rw [two.coprime_iff_not_dvd] at hd; omega
  · have hd' := cop_other two hc hd
    rw [two.coprime_iff_not_dvd] at hd'; omega
theorem sq_three (w : ℤ) : w^2 % 3 = 0 ∨ w^2 % 3 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (3:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 3)
  generalize w % 3 = r at h0 h1 ⊢
  interval_cases r <;> decide
private theorem sq_eight (w : ℤ) : w^2 % 8 = 0 ∨ w^2 % 8 = 1 ∨ w^2 % 8 = 4 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 8)
  generalize w % 8 = r at h0 h1 ⊢
  interval_cases r <;> decide
private theorem classify (hc : IsCoprime x y) (hs : x+y = w^2)
    (hx3 : IsCoprime 3 x) (hx : Shape 1 x) (hy : Shape 243 y) :
    w % 2 = 1 ∧ ∃ t : ℤ, t % 2 = 1 ∧ (x = t^8 ∨ x = 4 * t^8) := by
  have ho := odd_or hc
  constructor
  · have hn := not_both_odd hx hy hs
    have hw : ¬ 2 ∣ w^2 := by
      intro hd
      exact hn (by omega) (by omega)
    rw [two.dvd_pow_iff_dvd (by decide)] at hw
    omega
  have h8 : ¬8 ∣ x := by
    intro hd
    have hy' := hy.mod32 (by omega)
    have hw := sq_eight w
    omega
  obtain ⟨d,t,ht,hd,ha⟩ := hx.small h8
  rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at ha
  refine ⟨t,ht,?_⟩
  have hx' : x % 3 = 1 := by
    rw [three.coprime_iff_not_dvd] at hx3
    have hd' : 3 ∣ y := dvd_trans (by decide) hy.dvd
    have hw := sq_three w
    omega
  have h4 := sq_three (t^4)
  rw [← pow_mul] at h4
  change t^8 % 3 = 0 ∨ t^8 % 3 = 1 at h4
  rcases hd with rfl|rfl <;> omega
private structure Pair (x y : ℤ) : Prop where
  ne : x*y ≠ 0
  cop : IsCoprime (x+y) (x*y)
  shape : Shape 243 (x*y)
  sum_sq : ∃ w : ℤ, x+y = w^2
private theorem Pair.swap (h : Pair x y) : Pair y x := by
  constructor
  · rw [mul_comm]; exact h.ne
  · rw [add_comm,mul_comm]; exact h.cop
  · rw [mul_comm]; exact h.shape
  · simpa [add_comm] using h.sum_sq
private theorem Pair.coprime (h : Pair x y) : IsCoprime x y := by
  have h' : IsCoprime x (y+x*1) := by simpa [add_comm] using h.cop.of_mul_right_left.symm
  exact h'.of_add_mul_left_right
private theorem smaller_oriented (h : Pair x y) (h3 : IsCoprime 3 x) :
    ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
  obtain ⟨w,hs⟩ := h.sum_sq
  have hc := h.coprime
  have hx0 := left_ne_zero_of_mul h.ne
  have hy0 := right_ne_zero_of_mul h.ne
  obtain ⟨hx,hy⟩ := Shape.split hc h3 h.shape
  obtain ⟨hw,t,ht,hx'|hx'⟩ := classify hc hs h3 hx hy
  · have ho : t^4 % 2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨a,ha⟩ : 2 ∣ t^4 + w := by omega
    obtain ⟨b,hb⟩ : 2 ∣ t^4 - w := by omega
    have hab : -y = 4*(a*b) := by
      calc
        _ = (t^4+w)*(t^4-w) := by rw [hx'] at hs; linear_combination -hs
        _ = _ := by rw [ha,hb]; ring
    have hs' : a+b = t^4 := by omega
    have hyabs : y.natAbs = 4*(a*b).natAbs := by rw [← Int.natAbs_neg y,hab,Int.natAbs_mul]; rfl
    refine ⟨a,b,lt_of_lt_of_le (b := y.natAbs) (by omega) ?_, ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have hd : a+b ∣ x := ⟨t^4, by rw [hs',hx']; ring⟩
      have hcp := (hc.of_isCoprime_of_dvd_left hd).neg_right
      rw [hab] at hcp
      exact hcp.of_mul_right_right
    · exact Shape.divFour (hab ▸ hy.neg)
    · exact ⟨t^2, by rw [hs']; ring⟩
  · let a := 2*t^4 + w
    let b := 2*t^4 - w
    have hab : a*b = -y := by
      dsimp [a,b]
      rw [hx'] at hs
      linear_combination hs
    have hd : a+b ∣ x := ⟨t^4, by rw [hx']; dsimp [a,b]; ring⟩
    refine ⟨a,b,?_,⟨?_, ?_, ?_, 2*t^2, by dsimp [a,b]; ring⟩⟩
    · rw [hab, Int.natAbs_neg, Int.natAbs_mul, lt_mul_iff_one_lt_left (by omega)]
      omega
    · rwa [hab, neg_ne_zero]
    · rw [hab]; exact (hc.of_isCoprime_of_dvd_left hd).neg_right
    · rw [hab]; exact hy.neg
private theorem impossible (h : Pair x y) : False := by
  induction hm : (x*y).natAbs using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    obtain ⟨a,b,lt,hab⟩ : ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
      by_cases h3 : IsCoprime 3 x
      · exact smaller_oriented h h3
      rw [mul_comm x]
      exact smaller_oriented h.swap (cop_other three h.coprime h3)
    rw [hm] at lt
    exact ih _ lt hab rfl
private theorem two_mod_four {d : ℤ} (h : d^2 % 8 = 4) : d % 4 = 2 := by
  rw [powMod] at h
  rw [show d % 4 = d % 8 % 4 by omega]
  have h0 := Int.emod_nonneg d (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos d (by decide : (0:ℤ) < 8)
  generalize d % 8 = r at h0 h1 h ⊢
  interval_cases r <;> revert h <;> decide
theorem no_second {t s d : ℤ} (hs : s ≠ 0)
    (hc : IsCoprime t (243*s^8)) (he : d^2 + 243*s^8 = 4*t^4) :
    False := by
  have hp : Shape 243 (243*s^8) := ⟨0,s,by rw [pow_zero,one_mul]⟩
  have hn : 243*s^8 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hs)
  have hf : (2*t^2+d)*(2*t^2-d) = 243*s^8 := by linear_combination -he
  by_cases ho : IsCoprime 2 (243*s^8)
  · apply impossible (x := 2*t^2+d) (y := 2*t^2-d)
    have ha : 2*t^2+d + (2*t^2-d) = (2*t)^2 := by ring
    exact ⟨hf.symm ▸ hn, by rw [ha,hf]; exact (ho.mul_left hc).pow_left,
      hf.symm ▸ hp, _, ha⟩
  have ht : t % 2 = 1 := by
    have ht' := two.coprime_iff_not_dvd.mp (cop_other two hc.symm ho)
    omega
  have h2 : t^2 % 2 = 1 := by rw [powMod,ht]; decide
  have hd : d % 4 = 2 := by
    rw [two.coprime_iff_not_dvd, not_not] at ho
    have h4 : t^4 % 2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨s',hs'⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd ho).resolve_left (by decide))
    have h8 : 8 ∣ s^8 := ⟨32*s'^8, by rw [hs']; ring⟩
    exact two_mod_four (by omega)
  obtain ⟨x,hx⟩ : 4 ∣ 2*t^2+d := by omega
  obtain ⟨y,hy⟩ : 4 ∣ 2*t^2-d := by omega
  have ha : x+y = t^2 := by omega
  rw [hx,hy] at hf
  have hm : 243*s^8 = 4*(4*(x*y)) := by rw [← hf]; ring
  rw [hm] at hp hn hc
  exact impossible (x := x) (y := y)
    ⟨by omega, by rw [ha]; exact hc.of_mul_right_right.of_mul_right_right.pow_left,
      hp.divFour.divFour, t, ha⟩
end OAI.NumberTheory.Beal.Eisenstein.Descent334
end

-- OAI.NumberTheory.Beal.Eisenstein.Case334
section
namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra Descent334
private theorem fermat_two {r s v : ℤ} (hs : s ≠ 0)
    (he : r^4 = s^4 + 2*v^2) : v = 0 := by
  by_contra hv
  have hr : r ≠ 0 := by
    intro h; rw [h] at he
    nlinarith [sq_nonneg (s^2), sq_pos_of_ne_zero hv]
  exact not_fermat_42 (mul_ne_zero hr hs) hv (c := s^4+v^2) (by rw [mul_pow,he]; ring)
private def tr (z : Eisenstein) : ℤ := 2*z.re - z.im
private theorem tr_pow (z : Eisenstein) :
    tr (z^4) = 2*((tr z)^2 - z.norm)^2 - (tr z)^4 := by
  simp [tr, pow_succ, norm_def]; ring
private theorem first {x y s : ℤ} {β : Eisenstein} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : ¬3 ∣ x+y)
    (hs : x+y = s^4) (ht : x^2-x*y+y^2 = β.norm^4)
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = β^4 ∨
          ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(β^4)) :
    False := by
  have htr : tr (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)) = -(s^4) := by
    rw [← hs]; simp [tr,sq]; ring
  rw [hs] at hd
  rcases he with he|he
  · rw [he,tr_pow] at htr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hd
    have hf : (tr β)^4 = s^4 + 2*((tr β)^2 - β.norm)^2 := by omega
    have hv := fermat_two hs0 hf
    have hb : β.norm^2 = x+y := by
      rw [hv] at hf
      rw [← sub_eq_zero.mp hv, ← pow_mul, hs]
      simpa using hf
    rw [show β.norm^4 = (x+y)^2 by rw [← hb]; ring] at ht
    exact mul_ne_zero hx hy (by linarith)
  · have hneg (z : Eisenstein) : tr (-z) = -tr z := by simp [tr]; ring
    rw [he,hneg,tr_pow] at htr
    have hv : 3 ∣ (tr β)^2 - β.norm :=
      ⟨β.re^2 - β.re*β.im, by simp only [tr,norm_def]; ring⟩
    have hv2 : 3 ∣ ((tr β)^2 - β.norm)^2 := dvd_pow hv (by decide)
    have hrs (r : ℤ) : r^4 % 3 = 0 ∨ r^4 % 3 = 1 := by
      rw [show r^4 = (r^2)^2 by ring]; exact sq_three _
    have hr := hrs (tr β)
    have hs' := hrs s
    omega
theorem no_334 {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (hz : 0 < z) :
    x^3+y^3 ≠ z^4 := by
  intro he
  obtain ⟨e,s,β,h,he'⟩ := split_pm (by decide) hc hz he
  have he1 := h.e_le
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · refine first hx hy (by rw [← h.e_sum]; decide)
      (s := s) (by simpa using h.sum_eq) (β := β) (by simpa using h.norm_eq) ?_
    simpa [show Even (4:ℕ) from ⟨2,rfl⟩] using he'
  · have hs : x+y = 27*s^4 := h.sum_eq
    have ht : x^2-x*y+y^2 = 3*β.norm^4 := by simpa using h.norm_eq
    have hr : (x+y)^2 = 243*s^8*3 := by rw [hs]; ring
    refine no_second h.s_pos.ne' (t := β.norm) ?_ (d := x-y) ?_
    · exact h.coprime_sum.pow_right.of_isCoprime_of_dvd_right ⟨_,hr⟩
    · linarith
end OAI.NumberTheory.Beal.Eisenstein
end

-- OAI.NumberTheory.Beal.QuarticCube.Gaussian
section
namespace OAI.NumberTheory.Beal.QuarticCube
open Zsqrtd
private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u ^ 4 = 1 := by
  rcases u with ⟨a, b⟩
  have h : a ^ 2 + b ^ 2 = 1 := by
    simpa [norm_def, sq] using (norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr hu
  have ha : |a| ≤ 1 := by
    apply (sq_le_sq.mp (show a ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg b])).trans
    decide
  have hb : |b| ≤ 1 := by
    apply (sq_le_sq.mp (show b ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg a])).trans
    decide
  rw [abs_le] at ha hb
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  revert h
  interval_cases a <;> interval_cases b <;> decide
private theorem unit_pow_pow {u : GaussianInt} (hu : IsUnit u) {n : ℕ} (hn : Odd n) :
    (u ^ n) ^ n = u := by
  rcases hn with ⟨k, rfl⟩
  rw [← pow_mul, show (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 by ring,
    pow_succ, pow_mul, unit_fourth hu, one_pow, one_mul]
private theorem conj_coprime {x y : ℤ} (hxy : IsCoprime x y) (hpar : Odd (x + y)) :
    IsCoprime (⟨x, y⟩ : GaussianInt) (star (⟨x, y⟩ : GaussianInt)) := by
  let u : GaussianInt := ⟨x, y⟩
  have h : IsCoprime u.norm (2 * x) := by
    rw [show u.norm = x ^ 2 + y ^ 2 by simp [u, norm_def, sq]]
    refine IsCoprime.mul_right (Int.isCoprime_two_right.mpr ?_) ?_
    · simpa [Int.odd_add, Int.odd_pow, Int.even_pow] using hpar
    · rw [sq x]
      exact hxy.symm.pow_left.mul_add_left_left _
  have h' : IsCoprime u (star u + u * 1) := by
    have : star u + u * 1 = ((2 * x : ℤ) : GaussianInt) := by
      rw [mul_one]
      ext <;> simp [u, star, two_mul]
    rw [this]
    apply h.intCast.of_isCoprime_of_dvd_left
    rw [norm_eq_mul_conj]
    exact dvd_mul_right ..
  exact h'.of_add_mul_left_right
theorem gaussian {x y z : ℤ} {n : ℕ}
    (hn : Odd n) (hxy : IsCoprime x y) (hpar : Odd (x + y))
    (hz : x ^ 2 + y ^ 2 = z ^ n) :
    ∃ a b : ℤ, (⟨a, b⟩ : GaussianInt) ^ n = ⟨x, y⟩ ∧ a ^ 2 + b ^ 2 = z ∧ IsCoprime a b := by
  let u : GaussianInt := ⟨x, y⟩
  have hu : u.norm = z ^ n := by simpa [u, norm_def, sq] using hz
  have hprod : u * star u = (z : GaussianInt) ^ n := by
    rw [← norm_eq_mul_conj, hu, Int.cast_pow]
  obtain ⟨d, v, hv⟩ := exists_associated_pow_of_mul_eq_pow' (conj_coprime hxy hpar) hprod
  let w : GaussianInt := d * (v : GaussianInt) ^ n
  have hw : w ^ n = u := by
    unfold w
    rw [mul_pow, unit_pow_pow v.isUnit hn]
    exact hv
  refine ⟨w.re, w.im, hw, ?_, ?_⟩
  · rw [show w.re ^ 2 + w.im ^ 2 = normMonoidHom w by
      change _ = w.norm
      simp [norm_def, sq]]
    apply hn.pow_injective
    change normMonoidHom w ^ n = z ^ n
    rw [← map_pow, hw]
    exact hu
  · exact isCoprime_of_dvd_isCoprime (a := u) hxy
      (hw ▸ dvd_pow_self w (show n ≠ 0 by obtain ⟨k, hk⟩ := hn; omega))
end OAI.NumberTheory.Beal.QuarticCube
end

-- OAI.NumberTheory.Beal.QuarticCube.Common
section
namespace OAI.NumberTheory.Beal.QuarticCube
section
lemma cop3 {a : ℤ} : IsCoprime a 3 ↔ ¬ 3 ∣ a :=
  isCoprime_comm.trans Int.prime_three.coprime_iff_not_dvd
lemma pow_rem (a m : ℤ) (n : ℕ) : a ^ n % m = (a % m) ^ n % m := by
  change a ^ n ≡ (a % m) ^ n [ZMOD m]
  apply Int.ModEq.pow
  simp [Int.ModEq]
lemma sq3 (a : ℤ) : (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 ≠ 0 ∧ a ^ 2 % 3 = 1) := by
  have h₁ : 0 ≤ a % 3 := by omega
  have h₂ : a % 3 ≤ 2 := by omega
  rw [pow_rem]
  interval_cases a % 3 <;> decide
lemma sq8 (a : ℤ) :
    (a % 2 = 0 ∧ (a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4)) ∨
    (a % 2 = 1 ∧ a ^ 2 % 8 = 1) := by
  have h₁ : 0 ≤ a % 8 := by omega
  have h₂ : a % 8 ≤ 7 := by omega
  rw [pow_rem, show a % 2 = a % 8 % 2 by omega]
  interval_cases a % 8 <;> decide
lemma fourth8 (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 4 % 8 = 0) ∨ (a % 2 = 1 ∧ a ^ 4 % 8 = 1) := by
  have h₁ : 0 ≤ a % 8 := by omega
  have h₂ : a % 8 ≤ 7 := by omega
  rw [pow_rem, show a % 2 = a % 8 % 2 by omega]
  interval_cases a % 8 <;> decide
lemma cube3 (a : ℤ) : a ^ 3 % 3 = a % 3 := by
  have h₁ : 0 ≤ a % 3 := by omega
  have h₂ : a % 3 ≤ 2 := by omega
  rw [pow_rem]
  interval_cases a % 3 <;> decide
lemma cube4 (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 3 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 3 % 4 = a % 4) := by
  have h₁ : 0 ≤ a % 4 := by omega
  have h₂ : a % 4 ≤ 3 := by omega
  rw [pow_rem, show a % 2 = a % 4 % 2 by omega]
  interval_cases a % 4 <;> decide
lemma odd_or_odd {x y : ℤ} (h : IsCoprime x y) : Odd x ∨ Odd y := by
  by_cases he : 2 ∣ y
  · exact .inl (Int.isCoprime_two_right.mp (h.of_isCoprime_of_dvd_right he))
  · right; rw [Int.odd_iff]; omega
end
end OAI.NumberTheory.Beal.QuarticCube
end

-- OAI.NumberTheory.Beal.QuarticCube.Descent
section
namespace OAI.NumberTheory.Beal.QuarticCube
theorem extract_pow {a b z : ℤ} {n : ℕ} (hn : n ≠ 0)
    (ha : 0 < a) (hc : IsCoprime a b) (h : a * b = z ^ n) :
    ∃ p : ℤ, 0 < p ∧ a = p ^ n := by
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hc h
  have he : a = |w| ^ n := by
    rw [pow_abs, ← Int.natCast_natAbs, Int.associated_iff_natAbs.mp hw,
      Int.natAbs_of_nonneg ha.le]
  refine ⟨|w|, lt_of_le_of_ne (abs_nonneg w) ?_, he⟩
  intro hz
  rw [he, ← hz, zero_pow hn] at ha
  exact lt_irrefl _ ha
private lemma extract_scaled {a b k l z : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ∣ a) (hl' : l ∣ b)
    (h : a * b = k * l * z ^ 4) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ a = k * p ^ 4 ∧ b = l * q ^ 4 := by
  obtain ⟨a, rfl⟩ := hk'
  obtain ⟨b, rfl⟩ := hl'
  rw [mul_mul_mul_comm, mul_right_inj' (mul_pos hk hl).ne'] at h
  replace hc := hc.of_mul_left_right.of_mul_right_right
  rw [mul_pos_iff_of_pos_left hk] at ha
  rw [mul_pos_iff_of_pos_left hl] at hb
  obtain ⟨p, hp, hp'⟩ := extract_pow (by decide) ha hc h
  rw [mul_comm] at h
  obtain ⟨q, hq, hq'⟩ := extract_pow (by decide) hb hc.symm h
  exact ⟨p, q, hp, hq, by rw [hp'], by rw [hq']⟩
private lemma halves {x y z p : ℤ} (hx : 0 < x) (hz : 0 < z) (hc : IsCoprime x z)
    (he : x ^ 2 - y ^ 2 = 4 * z) (hp : Prime p) (hd : p ∣ z) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ a * b = z ∧ p ∣ b ∧
      x = a + b ∧ (y = a - b ∨ -y = a - b) := by
  obtain ⟨a, ha⟩ : 2 ∣ x + y := by
    have := sq8 x
    have := sq8 y
    omega
  let b := x - a
  have hb : x - y = 2 * b := by unfold b; omega
  have prod : a * b = z := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    rw [← he, sq_sub_sq, ha, hb]
    ring
  have hpos : 0 < a ∧ 0 < b := by
    rw [← prod, mul_pos_iff] at hz
    omega
  have hc' : IsCoprime a b := by
    rw [← prod] at hc
    simpa [b, sub_eq_add_neg] using hc.of_mul_right_left.symm.add_mul_left_right (-1)
  rw [← prod] at hd
  rcases hp.dvd_or_dvd hd with hd | hd
  · exact ⟨b, a, hpos.2, hpos.1, hc'.symm, (mul_comm ..).trans prod, hd, by omega, .inr (by omega)⟩
  · exact ⟨a, b, hpos.1, hpos.2, hc', prod, hd, by omega, .inl (by omega)⟩
private lemma first_orientation {a b z u : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b) (h : a * b = 12 * z ^ 4) (hd : 2 ∣ b)
    (hu : u ^ 2 = a + b) : 12 ∣ b := by
  have ha2 := hc.of_isCoprime_of_dvd_right hd
  have ha4 : IsCoprime 4 a := ha2.symm.pow_left (m := 2)
  have hb4 : 4 ∣ b := ha4.dvd_of_dvd_mul_left (by rw [h]; omega)
  have : 3 ∣ a * b := by rw [h]; omega
  rcases Int.prime_three.dvd_or_dvd this with hd3 | hd3
  · obtain ⟨p, q, -, -, he, -⟩ :=
      extract_scaled ha hb hc (by decide) (by decide) hd3 hb4 h
    rw [Int.isCoprime_two_right, Int.odd_iff] at ha2
    have := fourth8 p
    have := sq8 u
    omega
  · omega
private def Bad (u : ℤ) : Prop :=
  0 < u ∧ IsCoprime u 3 ∧ ∃ v w : ℤ, 0 < v ∧ IsCoprime u v ∧ u ^ 4 - 3 * v ^ 4 = w ^ 2
private lemma first_step {u : ℤ} (h : Bad u) :
    ∃ p q : ℤ, 0 < q ∧ IsCoprime u (3 * q ^ 4) ∧ u ^ 2 = p ^ 4 + 12 * q ^ 4 := by
  rcases h with ⟨hu, hu3, v, w, hv, hc, he⟩
  obtain ⟨z, rfl⟩ : 2 ∣ v := by
    have := fourth8 u
    have := fourth8 v
    have := sq8 w
    omega
  have hz : 0 < z := by omega
  have he' : (u ^ 2)^2 - w ^ 2 = 4 * (12 * z ^ 4) := by linear_combination he
  have hu12 : IsCoprime u 12 := hu3.mul_right (hc.of_mul_right_left.pow_right (n := 2))
  obtain ⟨a, b, ha, hb, hc', hprod, hd, hu', -⟩ :=
    halves (by positivity) (by positivity)
      (hu12.mul_right hc.of_mul_right_right.pow_right).pow_left he' Int.prime_two (by omega)
  have hd12 := first_orientation ha hb hc' hprod hd hu'
  obtain ⟨p, q, -, hq, rfl, rfl⟩ :=
    extract_scaled ha hb hc' (by decide) (by decide) (one_dvd a) hd12 hprod
  rw [one_mul] at hu' hc'
  refine ⟨p, q, hq, ?_, hu'⟩
  have : IsCoprime (u ^ 2) (12 * q ^ 4) := by
    rw [hu']
    simpa using hc'.add_mul_left_left 1
  rw [IsCoprime.pow_left_iff (by decide)] at this
  exact hu3.mul_right this.of_mul_right_right
private lemma step {u : ℤ} (h : Bad u) :
    ∃ r : ℤ, r < u ∧ Bad r := by
  obtain ⟨p, q, hq, hc, he⟩ := first_step h
  have he' : u ^ 2 - (p ^ 2) ^ 2 = 4 * (3 * q ^ 4) := by linear_combination he
  obtain ⟨a, b, ha, hb, hc', hprod, hd, hu, hy⟩ :=
    halves h.1 (by positivity) hc he' Int.prime_three (dvd_mul_right ..)
  obtain ⟨r, s, hr, hs, rfl, rfl⟩ :=
    extract_scaled ha hb hc' (by decide) (by decide) (one_dvd a) hd hprod
  rw [one_mul] at hu hy hc'
  rw [IsCoprime.pow_left_iff (by decide), IsCoprime.mul_right_iff,
    IsCoprime.pow_right_iff (by decide)] at hc'
  refine ⟨r, ?_, hr, hc'.1, s, p, hs, hc'.2, ?_⟩
  · have : r ≤ r ^ 4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ r by omega) (show 1 ≤ 4 by decide)
    omega
  · rcases hy with hy | hy
    · exact hy.symm
    have := sq3 p
    have := sq3 (r ^ 2)
    have := sq3 r
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    have := cop3.mp hc'.1
    omega
theorem descent {u v w : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hu3 : IsCoprime u 3) (hc : IsCoprime u v) (he : u ^ 4 - 3 * v ^ 4 = w ^ 2) :
    False := by
  classical
  have hex : ∃ n : ℕ, Bad n :=
    ⟨u.toNat, by rw [Int.toNat_of_nonneg hu.le]; exact ⟨hu, hu3, v, w, hv, hc, he⟩⟩
  obtain ⟨r, hlt, hr⟩ := step (Nat.find_spec hex)
  have hpos := hr.1
  apply Nat.find_min hex (m := r.toNat) (by omega)
  simpa [Int.toNat_of_nonneg hpos.le] using hr
end OAI.NumberTheory.Beal.QuarticCube
end

-- OAI.NumberTheory.Beal.QuarticCube.Plus
section
namespace OAI.NumberTheory.Beal.QuarticCube
private lemma extract {a b x : ℤ} (hx : x ≠ 0)
    (hc : IsCoprime a b) (hb : b % 3 = 1) (he : a * b = x ^ 2) :
    0 < b ∧ ∃ u w : ℤ, 0 < u ∧ a = u ^ 2 ∧ b = w ^ 2 := by
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm ..).trans he)
  have hw' : b = w ^ 2 := by have := sq3 w; omega
  have hp : 0 < a ∧ 0 < b := by
    have := (mul_pos_iff.mp (he.symm ▸ sq_pos_of_ne_zero hx) :
      0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0)
    have := sq_nonneg w
    omega
  obtain ⟨u, hu, hu'⟩ := extract_pow (by decide) hp.1 hc he
  exact ⟨hp.2, u, w, hu, hu', hw'⟩
private lemma mod3 {a : ℤ} (ha : IsCoprime a 3) (b : ℤ) :
    (a ^ 2 - 3 * b ^ 2) % 3 = 1 := by
  rw [cop3] at ha
  have := sq3 a
  omega
private lemma first {a b x : ℤ} (hx : x ≠ 0)
    (hc : IsCoprime a b) (ha : IsCoprime a 3) (he : a * (a ^ 2 - 3 * b ^ 2) = x ^ 2) :
    0 < a ^ 2 - 3 * b ^ 2 ∧ ∃ u : ℤ, 0 < u ∧ a = u ^ 2 := by
  have hc' : IsCoprime a (a ^ 2 - 3 * b ^ 2) := by
    rw [sq a, IsCoprime.mul_sub_left_right_iff]
    exact ha.mul_right hc.pow_right
  obtain ⟨hp, u, _, hu, hu', -⟩ := extract hx hc' (mod3 ha b) he
  exact ⟨hp, u, hu, hu'⟩
private lemma finish {a b x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime a b) (ha : IsCoprime a 3)
    (he : a * (a ^ 2 - 3 * b ^ 2) = x ^ 2)
    (hf : b * (b ^ 2 - 3 * a ^ 2) = y ^ 2) : False := by
  obtain ⟨hp, u, hu, hu'⟩ := first hx hc ha he
  have hb : 3 ∣ b := by
    by_contra h
    have := (first hy hc.symm (cop3.mpr h) hf).1
    have := sq_nonneg a
    omega
  obtain ⟨c, rfl⟩ : -3 ∣ b := neg_dvd.mpr hb
  obtain ⟨t, rfl⟩ : 3 ∣ y :=
    Int.prime_three.dvd_of_dvd_pow (hf ▸ dvd_mul_of_dvd_left hb _ : 3 ∣ y ^ 2)
  have ht : t ≠ 0 := by omega
  have ht' : c * (a ^ 2 - 3 * c ^ 2) = t ^ 2 := by
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    calc
      _ = -3 * c * ((-3 * c) ^ 2 - 3 * a ^ 2) := by ring
      _ = (3 * t) ^ 2 := hf
      _ = _ := by ring
  replace hc := hc.of_mul_right_right
  have hc' : IsCoprime c (a ^ 2 - 3 * c ^ 2) := by
    rw [sq c, ← mul_assoc, IsCoprime.sub_mul_right_right_iff]
    exact hc.symm.pow_right
  obtain ⟨-, v, w, hv, rfl, hw⟩ := extract ht hc' (mod3 ha c) ht'
  rw [hu'] at ha hc hw
  rw [IsCoprime.pow_left_iff (by decide)] at ha
  rw [IsCoprime.pow_iff (by decide) (by decide)] at hc
  rw [← pow_mul, ← pow_mul] at hw
  exact descent hu hv ha hc hw
theorem plus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y)
    (he : x ^ 4 + y ^ 4 = z ^ 3) : False := by
  have hpar : Odd (x ^ 2 + y ^ 2) := by
    rw [Int.odd_add, Int.odd_pow, Int.even_pow, Int.odd_iff, Int.even_iff]
    have ho := odd_or_odd hc
    rw [Int.odd_iff, Int.odd_iff] at ho
    have := fourth8 x
    have := fourth8 y
    have := cube4 z
    omega
  have h : (x ^ 2) ^ 2 + (y ^ 2) ^ 2 = z ^ 3 := by rw [← pow_mul, ← pow_mul]; exact he
  obtain ⟨a, b, hab, -, hc'⟩ := gaussian (by decide) hc.pow hpar h
  have h₁ : a * (a ^ 2 - 3 * (-b) ^ 2) = x ^ 2 := by
    refine Eq.trans ?_ (congrArg Zsqrtd.re hab)
    simp [pow_succ]
    ring
  have h₂ : -b * ((-b) ^ 2 - 3 * a ^ 2) = y ^ 2 := by
    refine Eq.trans ?_ (congrArg Zsqrtd.im hab)
    simp [pow_succ]
    ring
  replace hc' := hc'.neg_right
  by_cases ha : 3 ∣ a
  · exact finish hy hx hc'.symm (hc'.symm.of_isCoprime_of_dvd_right ha) h₂ h₁
  · exact finish hx hy hc' (cop3.mpr ha) h₁ h₂
end OAI.NumberTheory.Beal.QuarticCube
end

-- OAI.NumberTheory.Beal.QuarticCube.Progression
section
namespace OAI.NumberTheory.Beal.QuarticCube.AP
open QuadraticAlgebra Eisenstein
private theorem rotate (a : Eisenstein) :
    ∃ b : Eisenstein, Even b.im ∧ b ^ 3 = a ^ 3 := by
  simp only [Int.even_iff]
  by_cases hi : a.im % 2 = 0
  · exact ⟨a, hi, rfl⟩
  by_cases hr : a.re % 2 = 0
  · refine ⟨ω * (ω * a), ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, mul_pow, omega_cube, one_mul, one_mul]
  · refine ⟨ω * a, ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, omega_cube, one_mul]
private lemma even_im_mul {a b : Eisenstein} (ha : Even a.im) (hb : Even b.im) :
    Even (a * b).im := by
  rw [im_mul]
  exact ((hb.mul_left _).add (ha.mul_right _)).add (hb.mul_left _)
private lemma absorb {α : Eisenstein} (hr : Odd α.re) (hi : Even α.im)
    {a : Eisenstein} (ha : Associated (a ^ 3) α) :
    ∃ b : Eisenstein, Even b.im ∧ α = b ^ 3 := by
  obtain ⟨b, hb, hb'⟩ := rotate a
  obtain ⟨u, hu⟩ := ha.symm
  rw [← hb'] at hu
  have h : (α * (u : Eisenstein)).im % 2 = 0 := by
    rw [hu, pow_succ, sq]
    exact Int.even_iff.mp (even_im_mul (even_im_mul hb hb) hb)
  rw [Int.odd_iff] at hr
  rw [Int.even_iff] at hi
  rcases unit_cases u.isUnit with he | he | he | he | he | he <;> rw [he] at h hu
  · rw [mul_one] at hu
    exact ⟨b, hb, hu⟩
  · refine ⟨-b, ?_, ?_⟩
    · rw [im_neg]; exact hb.neg
    · rw [(by decide : Odd 3).neg_pow, ← hu, mul_neg_one, neg_neg]
  all_goals simp [sq] at h
  all_goals omega
private def Bad (t : ℤ) : Prop :=
  Odd t ∧ IsCoprime t 3 ∧ ∃ x y z : ℤ, x ≠ y ∧ IsCoprime x y ∧
    x + y = -2 * t ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3
private lemma param {t : ℤ} (h : Bad t) :
    ∃ u v s : ℤ, v ≠ 0 ∧ IsCoprime u v ∧ t = s ^ 3 ∧
      t = u * ((u + 3 * v) * (u - 3 * v)) := by
  rcases h with ⟨-, ht, x, y, z, hne, hc, ht', he⟩
  obtain ⟨e, α, he1, he2, hα, hcα, -⟩ := pair hc
  have he0 : e = 0 := by rw [cop3] at ht; omega
  have hoc := pair_coprime hα hcα
  rw [he0, pow_zero, one_mul] at hα
  have hr : α.re = -y := by simp [← hα, sq]
  have hi : α.im = x - y := by simp [← hα, sq, sub_eq_add_neg]
  have hp : α.norm * t = (-z) ^ 3 := by
    have : α.norm * (x + y) = x ^ 3 + y ^ 3 := by rw [norm_def, hr, hi]; ring
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination -this - he + α.norm * ht'
  rw [ht'] at hcα
  obtain ⟨⟨n, hn⟩, s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hcα.of_mul_right_right (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by
    rw [← cast_norm, hn, Int.cast_pow]
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have ho := odd_or_odd hc
  rw [Int.odd_iff, Int.odd_iff] at ho
  obtain ⟨b, hb, hb'⟩ := absorb (by rw [Int.odd_iff]; omega) (by rw [Int.even_iff]; omega) ha
  rw [hb', star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hoc
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  refine ⟨b.re - v, v, s, ?_, ?_, hs, ?_⟩
  · intro hv0
    rw [hv0, mul_zero] at hv
    rw [hb'] at hi
    simp [pow_succ, hv] at hi
    omega
  · have := coprime_coord hoc
    rw [hv] at this
    simpa [sub_eq_add_neg] using this.of_mul_right_right.add_mul_left_left (-1)
  · have htr : 2 * α.re - α.im = 2 * t := by omega
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [← htr, hb']
    simp [pow_succ, hv]
    ring
private lemma step {t : ℤ} (h : Bad t) : ∃ t' : ℤ, t'.natAbs < t.natAbs ∧ Bad t' := by
  obtain ⟨u, v, s, hv, hc, hs, ht⟩ := param h
  have hu3 : IsCoprime u 3 := by
    have := h.2.1
    rw [ht] at this
    exact this.of_mul_left_left
  have ho := h.1
  rw [ht, Int.odd_mul, Int.odd_mul] at ho
  have hplus : IsCoprime u (u + 3 * v) := by
    simpa using (hu3.mul_right hc).mul_add_left_right 1
  have hminus : IsCoprime u (u - 3 * v) := by
    simpa [sub_eq_add_neg] using (hu3.mul_right hc).neg_right.mul_add_left_right 1
  have hboth : IsCoprime (u + 3 * v) (u - 3 * v) := by
    rw [show u - 3 * v = 2 * u - (u + 3 * v) * 1 by ring,
      IsCoprime.sub_mul_left_right_iff]
    exact (Int.isCoprime_two_right.mpr ho.2.1).mul_right hplus.symm
  obtain ⟨⟨z, hz⟩, n, hn⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (hplus.mul_right hminus) (by decide) (ht.symm.trans hs)
  obtain ⟨⟨x, hx⟩, y, hy⟩ := Int.eq_pow_of_mul_eq_pow_odd hboth (by decide) hn
  have hne : x ≠ y := by rintro rfl; omega
  have hpar : (x + y) % 4 = 2 := by
    rw [Int.odd_iff, Int.odd_iff, Int.odd_iff] at ho
    have := cube4 x
    have := cube4 y
    omega
  obtain ⟨t', ht'⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  rw [hx, hy, IsCoprime.pow_iff (by decide) (by decide)] at hboth
  refine ⟨t', ?_, by rw [Int.odd_iff]; omega, ?_, x, y, z, hne, hboth, ht', by omega⟩
  · have hb {a : ℤ} (ha : a ^ 3 ∣ t) : a.natAbs ≤ t.natAbs := by
      have hodd := Int.odd_iff.mp h.1
      exact Nat.le_of_dvd (by omega)
        (Int.natAbs_dvd_natAbs.mpr ((dvd_pow_self a (by decide : 3 ≠ 0)).trans ha))
    have bx := hb (a := x) (by rw [ht, hx]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have by' := hb (a := y) (by rw [ht, hy]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
    omega
  · rw [cop3] at hu3 ⊢
    have := cube3 x
    have := cube3 y
    omega
theorem descent {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (hpar : (x + y) % 4 = 2) (h3 : ¬ 3 ∣ x + y) (he : x ^ 3 + y ^ 3 = 2 * z ^ 3) : False := by
  obtain ⟨t, ht⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  have hbad : Bad t :=
    ⟨by rw [Int.odd_iff]; omega, by rw [cop3]; omega, x, y, z, hne, hc, ht, he⟩
  suffices h : ∀ u : ℤ, ¬Bad u from h t hbad
  intro u
  induction u using (measure Int.natAbs).wf.induction with
  | h u ih =>
    intro hu
    obtain ⟨u', hlt, hu'⟩ := step hu
    exact ih u' hlt hu'
end OAI.NumberTheory.Beal.QuarticCube.AP
end

-- OAI.NumberTheory.Beal.QuarticCube.Minus
section
namespace OAI.NumberTheory.Beal.QuarticCube
private lemma extractPlus {u v w k z : ℤ} (hc : IsCoprime u v)
    (he : u ^ 2 + v ^ 2 = k * w) (h : u * v * w = z ^ 3) :
    ∃ a b c : ℤ, u = a ^ 3 ∧ v = b ^ 3 ∧ w = c ^ 3 ∧ IsCoprime a b ∧
      (a ^ 2) ^ 3 + (b ^ 2) ^ 3 = k * c ^ 3 := by
  have hc' : IsCoprime (u * v) (k * w) := by
    rw [← he]
    apply IsCoprime.mul_left
    · rw [sq u]; exact hc.pow_right.mul_add_left_right _
    · rw [sq v]; exact hc.symm.pow_right.add_mul_left_right _
  obtain ⟨⟨m, hm⟩, c, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hc'.of_mul_right_right (by decide) h
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide) hm
  rw [IsCoprime.pow_iff (by decide) (by decide)] at hc
  exact ⟨a, b, c, rfl, rfl, rfl, hc, by rw [← he]; ring⟩
private lemma opposite {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (ho : Odd (x + y)) (he : x ^ 4 - y ^ 4 = z ^ 3) : False := by
  have hc' : IsCoprime (x + y) (x - y) := by
    rw [show x - y = 2 * x - (x + y) * 1 by ring, IsCoprime.sub_mul_left_right_iff]
    apply (Int.isCoprime_two_right.mpr ho).mul_right
    simpa using hc.symm.mul_add_left_left 1
  have hp : (x + y) * (x - y) * (x ^ 2 + y ^ 2) = z ^ 3 := by rw [← he]; ring
  obtain ⟨a, b, c, ha, hb, -, hab, he'⟩ := extractPlus (k := 2) hc' (by ring) hp
  refine AP.descent ?_ hab.pow ?_ ?_ he'
  · intro h
    have : 4 * (x * y) = 0 := by
      calc
        _ = (x + y)^2 - (x - y)^2 := by ring
        _ = (a ^ 2)^3 - (b ^ 2)^3 := by rw [ha, hb]; ring
        _ = 0 := by rw [h, sub_self]
    exact mul_ne_zero (by decide) (mul_ne_zero hx hy) this
  · rw [Int.odd_iff] at ho
    have := cube4 a
    have := cube4 b
    have := sq8 a
    have := sq8 b
    omega
  · intro h
    have := sq3 a
    have := sq3 b
    have hb3 : 3 ∣ b := by omega
    have := cop3.mp (hab.of_isCoprime_of_dvd_right hb3)
    omega
theorem minus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : IsCoprime x y) (he : x ^ 4 - y ^ 4 = z ^ 3) : False := by
  by_cases ho : Odd (x + y)
  · exact opposite hx hy hc ho he
  rw [Int.odd_iff] at ho
  obtain ⟨u, hu⟩ : 2 ∣ x + y := by omega
  obtain ⟨v, hv⟩ : 2 ∣ x - y := by omega
  obtain rfl : x = u + v := by omega
  obtain rfl : y = u - v := by omega
  have hc' : IsCoprime u v := by
    obtain ⟨p, q, hp⟩ := hc
    exact ⟨p + q, p - q, by rw [← hp]; ring⟩
  have hp : 8 * (u * v * (u ^ 2 + v ^ 2)) = z ^ 3 := by rw [← he]; ring
  obtain ⟨t, rfl⟩ : 2 ∣ z :=
    Int.prime_two.dvd_of_dvd_pow (show 2 ∣ z ^ 3 by omega)
  have hp' : u * v * (u ^ 2 + v ^ 2) = t ^ 3 := by
    apply mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0)
    rw [hp]
    ring
  obtain ⟨a, b, c, ha, hb, hw, -, he'⟩ := extractPlus (k := 1) hc' (by ring) hp'
  rw [one_mul] at he'
  rw [hw, ha, hb] at hp'
  have hn : a ^ 3 * b ^ 3 * c ^ 3 ≠ 0 := hp' ▸ pow_ne_zero 3 (by omega : t ≠ 0)
  simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff (by decide : 3 ≠ 0)] at hn
  exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree _ _ _
    (pow_ne_zero _ hn.1.1) (pow_ne_zero _ hn.1.2) hn.2 he'
end OAI.NumberTheory.Beal.QuarticCube
end

-- OAI.NumberTheory.Beal.SmallSignatures
section
namespace OAI.NumberTheory.Beal
private lemma nz {a n : ℕ} (h : 0 < a^n) (hn : n ≠ 0) : a ≠ 0 := by
  rintro rfl
  simp [hn] at h
theorem exclude333 : Exclude 3 3 3 := by
  intro a b c h
  have ha := nz h.a_pos (by decide)
  have hb := nz h.b_pos (by decide)
  have hc := nz h.c_pos (by decide)
  rcases h.eqn with e | e | e
  · exact fermatLastTheoremThree b c a hb hc ha e.symm
  · exact fermatLastTheoremThree a c b ha hc hb e.symm
  · exact fermatLastTheoremThree a b c ha hb hc e.symm
private lemma ipos {a n : ℕ} (h : 0 < a^n) (hn : n ≠ 0) : (0:ℤ) < a := by
  have := nz h hn
  omega
private lemma cop {a b n : ℕ} (h : (a^n).Coprime (b^n)) (hn : 0 < n) :
    IsCoprime (a:ℤ) (b:ℤ) := by
  rw [Nat.coprime_pow_left_iff hn, Nat.coprime_pow_right_iff hn] at h
  exact h.isCoprime
theorem exclude334 : Exclude 3 3 4 := by
  intro a b c h
  have ha := (ipos h.a_pos (by decide)).ne'
  have hb := (ipos h.b_pos (by decide)).ne'
  have hc := ipos h.c_pos (by decide)
  have hab := cop h.ab (by decide)
  rcases h.eqn with e | e | e
  · apply Eisenstein.no_334 ha (neg_ne_zero.mpr hb) hab.neg_right hc
    linear_combination (norm := (push_cast; ring)) congrArg (Nat.cast (R:=ℤ)) e
  · apply Eisenstein.no_334 hb (neg_ne_zero.mpr ha) hab.symm.neg_right hc
    linear_combination (norm := (push_cast; ring)) congrArg (Nat.cast (R:=ℤ)) e
  · exact Eisenstein.no_334 ha hb hab hc (by exact_mod_cast e.symm)
theorem exclude344 : Exclude 3 4 4 := by
  intro a b c h
  have ha := (ipos h.a_pos (by decide)).ne'
  have hb := (ipos h.b_pos (by decide)).ne'
  have hc := (ipos h.c_pos (by decide)).ne'
  have hbc := cop h.bc (by decide)
  rcases h.eqn with e | e | e
  · exact QuarticCube.plus (z:=a) hb hc hbc (by exact_mod_cast e.symm)
  · exact QuarticCube.minus hb hc ha hbc (sub_eq_iff_eq_add.mpr (by exact_mod_cast e))
  · exact QuarticCube.minus hc hb ha hbc.symm (sub_eq_iff_eq_add.mpr (by exact_mod_cast e))
end OAI.NumberTheory.Beal
end

-- OAI.NumberTheory.Beal.Signatures
section
namespace OAI.NumberTheory.Beal
private lemma shrink (a : ℕ) {x : ℕ} (hx : 3 ≤ x) :
    ∃ i b : ℕ, ReducedExponent i ∧ a^x = b^i := by
  have d : ∃ i, ReducedExponent i ∧ i ∣ x := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hx with h | ⟨p,hp,d,z,hz⟩
    · exact ⟨4, ⟨by decide, Or.inr rfl⟩, h⟩
    · exact ⟨p, ⟨by have := hp.two_le; omega, Or.inl hp⟩, d⟩
  obtain ⟨i,hi,q,e⟩ := d
  exact ⟨i,a^q,hi, by rw [← pow_mul, e, Nat.mul_comm]⟩
theorem conjecture_of_sorted_exclusions
    (H : ∀ i j k, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → Exclude i j k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  intro a b c x y z ha hb hc hx hy hz e
  by_contra fail
  have hab : (a^x).Coprime (b^y) := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have pc : p ∣ c^z := e ▸ dvd_add pa pb
    exact fail ⟨p,hp,hp.dvd_of_dvd_pow pa, hp.dvd_of_dvd_pow pb, hp.dvd_of_dvd_pow pc⟩
  have h : PrimitiveSum (a^x) (b^y) (c^z) :=
    ⟨pow_pos ha _, pow_pos hb _, pow_pos hc _, hab,
     by rw [← e]; exact Nat.coprime_add_self_right.mpr hab.symm,
     by rw [← e, Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hab,
     Or.inr (Or.inr e.symm)⟩
  obtain ⟨i, a', hi, ei⟩ := shrink a hx
  obtain ⟨j, b', hj, ej⟩ := shrink b hy
  obtain ⟨k, c', hk, ek⟩ := shrink c hz
  rw [ei, ej, ek] at h
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · exact H i j k hi hj hk ij jk h
    rcases le_total i k with ik | ki
    · exact H i k j hi hk hj ik kj h.acb
    · exact H k i j hk hi hj ki ij h.cab
  rcases le_total i k with ik | ki
  · exact H j i k hj hi hk ji ik h.bac
  rcases le_total j k with jk | kj
  · exact H j k i hj hk hi jk ki h.bca
  · exact H k j i hk hj hi kj ji h.cba
theorem conjecture_of_signature_families
    (hbulk : ∀ ⦃i j k⦄, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → (i ≥ 4 ∨ j ≥ 5) → Exclude i j k)
    (h33 : ∀ ⦃k : ℕ⦄, k.Prime → 5 ≤ k → Exclude 3 3 k)
    (h345 : Exclude 3 4 5)
    (h34 : ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  apply conjecture_of_sorted_exclusions
  intro i j k hi hj hk ij jk
  by_cases hb : i≥4 ∨ j≥5
  · exact hbulk hi hj hk ij jk hb
  have hi3 : i=3 := by have := hi.1; omega
  subst i
  rcases (show j=3 ∨ j=4 by omega) with rfl | rfl
  · rcases (show k=3 ∨ k=4 ∨ k≥5 by omega) with rfl | rfl | hk5
    · exact exclude333
    · exact exclude334
    · exact h33 (hk.2.resolve_right (by omega)) hk5
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k≥7 by omega) with rfl | rfl | rfl | hk7
  · exact exclude344
  · exact h345
  · exact ((by decide : ¬ Nat.Prime 6) (hk.2.resolve_right (by decide))).elim
  · exact h34 (hk.2.resolve_right (by omega)) hk7
end OAI.NumberTheory.Beal
end

-- OAI.NumberTheory.Beal.TwoCubes.Data
section
section
namespace OAI.NumberTheory.Beal.TwoCubes
open Eisenstein QuadraticAlgebra
structure Solution where
  n : ℕ
  e : ℕ
  α : Eisenstein
  s : ℤ
  prime : n.Prime
  five : 5 ≤ n
  case_e : e = 0 ∨ e = 1
  big : 7 ≤ α.norm
  coprime : IsCoprime α (star α)
  ne : s ≠ 0
  eqn : sqrtm3 ^ e * (α ^ n + (-1) ^ e * star (α ^ n)) =
    -(3 ^ (e * (n-1)) * (s : Eisenstein) ^ n)
namespace Solution
variable (S : Solution)
theorem odd : Odd S.n := S.prime.odd_of_ne_two (by have := S.five; omega)
def X : Eisenstein := S.α ^ S.n
def Z : Eisenstein := (-1) ^ S.e * star S.X
def Y : Eisenstein := S.X + S.Z
theorem equation : sqrtm3 ^ S.e * S.Y =
    -(3 ^ (S.e * (S.n-1)) * (S.s : Eisenstein) ^ S.n) := S.eqn
def A : ℤ := 2 * S.α.re - S.α.im
def B : ℤ := S.α.im
theorem polar : (S.A : Eisenstein) + S.B * sqrtm3 = 2 * S.α := by
  ext <;> simp [A, B, sqrtm3]; ring
theorem polar' : (S.A : Eisenstein) - S.B * sqrtm3 = 2 * star S.α := by
  ext <;> simp [A, B, sqrtm3] <;> ring
theorem circle : S.A ^ 2 + 3 * S.B ^ 2 = 4 * S.α.norm := by
  rw [A, B, norm_def]
  ring
theorem off_diag : S.A ≠ S.B := by
  intro h
  have eq : S.α.re = S.α.im := by unfold A B at h; omega
  have u := (coprime_coord S.coprime).isUnit_of_dvd (dvd_of_eq eq)
  have c := S.circle
  rw [h, B, ← eq] at c
  rcases Int.isUnit_iff.mp u with e|e <;>
    rw [e] at c <;> linarith only [S.big, c]
private theorem negated : ∃ T : Solution, T.A = -S.A := by
  refine ⟨{ S with
    α := -S.α
    s := -S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.neg_left.neg_right
    ne := neg_ne_zero.mpr S.ne
    eqn := ?_
  }, ?_⟩
  · rw [S.odd.neg_pow, Int.cast_neg, S.odd.neg_pow, star_neg, mul_neg,
      ← neg_add, mul_neg, mul_neg, S.eqn]
  · simp [A]; ring
private theorem conjugate : ∃ T : Solution, T.A = S.A ∧ T.B = -S.B := by
  refine ⟨{ S with
    α := star S.α
    s := (-1)^S.e * S.s
    big := by simpa using S.big
    coprime := by simpa using S.coprime.symm
    ne := mul_ne_zero (pow_ne_zero _ (by decide)) S.ne
    eqn := ?_
  }, ?_, ?_⟩
  · have h := S.eqn
    rw [← star_pow, star_star]
    rcases S.case_e with e|e
    · simp only [e, pow_zero, one_mul] at h ⊢
      rwa [add_comm]
    · simp only [e, pow_one, neg_one_mul] at h ⊢
      rw [Int.cast_neg, S.odd.neg_pow, mul_neg]
      rw [← sub_eq_add_neg, ← neg_sub, mul_neg, sub_eq_add_neg, h]
  · simp [A]; ring
  · simp [B]
include S in
theorem normalized : ∃ T : Solution, 0 ≤ T.A ∧ 0 ≤ T.B := by
  obtain ⟨U,hu⟩ : ∃ U : Solution, 0 ≤ U.A := by
    obtain ⟨T,ht⟩ := S.negated
    by_cases h : 0 ≤ S.A
    · exact ⟨S,h⟩
    · exact ⟨T,by omega⟩
  obtain ⟨T,a,b⟩ := U.conjugate
  by_cases h : 0 ≤ U.B
  · exact ⟨U,hu,h⟩
  · exact ⟨T,by omega⟩
end Solution
variable {x y z s : ℤ} {n e : ℕ} {α : Eisenstein}
private theorem not_isUnit (d : SplitData x y z n e s α)
    (hn : 5 ≤ n) (hx : x ≠ 0) (hy : y ≠ 0) : α.norm ≠ 1 := by
  intro h
  have norm := d.norm_eq
  rw [h, one_pow, mul_one] at norm
  have le : (x+y)^2 ≤ 4 * 3^e := by rw [← norm]; nlinarith [sq_nonneg (x-y)]
  have eq := d.sum_eq
  have sp : 1 ≤ s := d.s_pos
  rcases (show e = 0 ∨ e = 1 by have := d.e_le; omega) with rfl|rfl
  · simp only [zero_mul, pow_zero, one_mul] at norm le eq
    have small : x+y < 3 := by nlinarith only [le]
    have one : s = 1 := by
      by_contra ne
      have large : (2:ℤ)^5 ≤ s^n := by
        calc
          _ ≤ s^5 := by gcongr; omega
          _ ≤ _ := by gcongr
      linarith only [eq, small, large]
    rw [one, one_pow] at eq
    apply mul_ne_zero hx hy
    linarith only [congrArg (· ^ 2) eq, norm]
  · simp only [pow_one, one_mul] at le eq
    have small : x+y < 4 := by nlinarith only [le]
    have large : (3:ℤ)^4 * 1^n ≤ 3^(n-1) * s^n := by gcongr <;> omega
    rw [one_pow] at large
    linarith only [eq, small, large]
private theorem seven (coord : IsCoprime α.re α.im)
    (three : IsCoprime α.norm 3) (ne : α.norm ≠ 1) : 7 ≤ α.norm := by
  rw [Int.isCoprime_iff_gcd_eq_one] at coord three
  by_contra! h
  rcases α with ⟨a,b⟩
  obtain ⟨al,au,bl,bu⟩ : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by
    simp only [norm_def] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [h, sq_nonneg (2*a-b), sq_nonneg (2*b-a)]
  interval_cases a <;> interval_cases b <;> revert h coord three ne <;> decide
theorem exists_solution (hp : n.Prime) (hn : 5 ≤ n)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z)
    (hc : IsCoprime x y) (eq : x^3 + y^3 = z^n) : Nonempty Solution := by
  have nd : ¬3 ∣ n := fun h => by have := (Nat.dvd_prime hp).mp h; omega
  obtain ⟨e,s,α,d,spl⟩ :=
    Eisenstein.split nd (hp.odd_of_ne_two (by omega)) hc hz eq
  refine ⟨⟨n,e,α,s,hp,hn,by have := d.e_le; omega, ?_, d.coprime, d.s_pos.ne', ?_⟩⟩
  · exact seven (coprime_coord d.coprime) d.coprime_three (not_isUnit d hn hx hy)
  · have sum := congrArg (Int.cast (R := Eisenstein)) d.sum_eq
    push_cast at sum
    rw [← sum, mul_add, ← mul_assoc, ← mul_pow, mul_neg_one, ← sqrtm3_star,
      ← star_pow, ← star_mul', ← spl]
    ext <;> simp [sq]; ring
theorem lift_omega {R : Type*} [CommRing R] {w : R} (h : w^2 + w + 1 = 0) :
    ∃ f : Eisenstein →+* R, f ω = w := by
  have eq : w * w = (-1:ℤ) • (1:R) + (-1:ℤ) • w := by
    simp; linear_combination h
  exact ⟨(QuadraticAlgebra.lift ⟨w,eq⟩).toRingHom, by simp⟩
theorem expand {R : Type*} [CommRing R] (f : Eisenstein →+* R) (z : Eisenstein) :
    f z = z.re + z.im * f ω := by
  conv_lhs =>
    rw [show z = (z.re : Eisenstein) + (z.im : Eisenstein) * ω from by ext <;> simp]
  simp
namespace Solution
variable (S : Solution)
theorem prod : S.X * S.Z =
    (((-1) ^ S.e * S.α.norm ^ S.n : ℤ) : Eisenstein) := by
  rw [Z, mul_left_comm, ← cast_norm, X, map_pow]
  push_cast
  rfl
theorem q_pos : 0 < S.α.norm := by have := S.big; omega
theorem cop_XZ : IsCoprime S.X S.Z := by
  have : IsCoprime S.X (star S.X) := by
    rw [X, star_pow]
    exact S.coprime.pow
  rcases S.case_e with e|e
  · simpa [Z, e]
  · simpa [Z, e] using this.neg_right
end Solution
end OAI.NumberTheory.Beal.TwoCubes
end
end

-- OAI.NumberTheory.Beal.TwoCubes.Factor
section
namespace OAI.NumberTheory.Beal.TwoCubes
open Eisenstein QuadraticAlgebra
namespace Solution
private lemma factor {R : Type*} [CommRing R] {x y : R} (c : IsCoprime x y) (n : ℕ) :
    ∃ g a b : R, (x - y) * g = x^n - y^n ∧ a * (x - y) + b * g = n := by
  let g := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have z : (n : R) ∈ Ideal.span {x-y, g} := by
    let f := Ideal.Quotient.mk (Ideal.span {x-y, g})
    have e : f x = f y := Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
    have u := (c.map f).symm.isUnit_of_dvd (dvd_of_eq e.symm)
    have z : f g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    unfold g at z
    rw [RingHom.map_geom_sum₂, e, geom_sum₂_self, (u.pow _).mul_left_eq_zero] at z
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_natCast])
  obtain ⟨a,b,z⟩ := Ideal.mem_span_pair.mp z
  exact ⟨g,a,b,(Commute.all x y).mul_geom_sum₂ n,z⟩
private lemma shift {x f g a b n : ℤ} (c : IsCoprime x n)
    (id : a*f + b*g = n) (dvd : x ∣ f) : IsCoprime x g := by
  obtain ⟨r,h⟩ := dvd_mul_of_dvd_right dvd a
  rw [← id, h, add_comm] at c
  exact c.of_add_mul_left_right.of_mul_right_right
private lemma extractLast {D f g s a b : ℤ} {n : ℕ} (pn : Prime (n:ℤ)) (odd : Odd n)
    (dn : D ≠ 0) (c : IsCoprime D n) (ne : s ≠ 0) (dvd : D ∣ f)
    (eq : f*g = D^(n-1) * s^n) (id : a*f + b*g = n) :
    ∃ i : ℕ, ∃ d : ℤ, d ≠ 0 ∧ f = D^(n-1) * ((n:ℤ)^i * d^n) := by
  obtain ⟨k,rfl⟩ : D^(n-1) ∣ f :=
    (shift c id dvd).pow_left.dvd_of_dvd_mul_right ⟨_,eq⟩
  rw [mul_assoc] at eq
  have prod := mul_left_cancel₀ (pow_ne_zero _ dn) eq
  have nk : k ≠ 0 := left_ne_zero_of_mul (prod.symm ▸ pow_ne_zero _ ne)
  obtain ⟨i,l,nd,rfl⟩ := WfDvdMonoid.max_power_factor nk pn.irreducible
  have cp := (pn.coprime_iff_not_dvd.mpr nd).symm
  rw [mul_comm _ l, mul_assoc] at prod
  obtain ⟨d,rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
    (cp.pow_right.mul_right (shift cp id (dvd_mul_of_dvd_right (dvd_mul_left ..) _))) odd prod
  refine ⟨i,d,?_,rfl⟩
  rintro rfl
  exact nk (by rw [zero_pow odd.pos.ne', mul_zero])
private lemma project {r x y : Eisenstein} (c : IsCoprime x y) {n : ℕ}
    (hr : r.re = 1) {f z : ℤ} (ne : z ≠ 0)
    (hf : r * (x-y) = -(f : Eisenstein))
    (eq : r * (x^n - y^n) = -(z : Eisenstein)) :
    ∃ g a b : ℤ, f*g = z ∧ a*f + b*g = n := by
  obtain ⟨g,a,b,fact,id⟩ := factor c n
  rw [← fact, ← mul_assoc, hf, neg_mul, neg_inj] at eq
  have fg : f*g.re = z := by simpa using congrArg re eq
  have nf := left_ne_zero_of_mul (fg.symm ▸ ne)
  have im0 : f*g.im = 0 := by simpa using congrArg im eq
  have rat : g = (g.re : Eisenstein) := by
    ext <;> simp [(mul_eq_zero.mp im0).resolve_left nf]
  have up := congrArg (r * ·) id
  rw [mul_add, mul_left_comm, hf, mul_neg, ← mul_assoc r, rat] at up
  refine ⟨g.re, -a.re, (r*b).re, fg, ?_⟩
  rw [neg_mul]
  simpa [hr] using congrArg re up
theorem sparse (S : Solution) :
    ∃ i d : ℕ, 0 < d ∧
      (if S.e = 0 then S.A.natAbs else S.B.natAbs) =
        3^(S.e * (S.n-2)) * (S.n^i * d^S.n) := by
  let y := -((-1)^S.e * star S.α)
  have cxy : IsCoprime S.α y := by
    rcases S.case_e with e|e
    · simpa [y,e] using S.coprime.neg_right
    · simpa [y,e] using S.coprime
  let m := if S.e = 0 then -S.A else S.B
  have hf : sqrtm3^S.e * (S.α-y) = -((3^S.e * m : ℤ) : Eisenstein) := by
    rcases S.case_e with e|e <;>
      ext <;> simp [e, m, A, B, y, sqrtm3] <;> ring
  have eq : sqrtm3^S.e * (S.α^S.n - y^S.n) =
      -(((3^S.e)^(S.n-1) * S.s^S.n : ℤ) : Eisenstein) := by
    unfold y
    push_cast
    rw [S.odd.neg_pow, mul_pow, pow_right_comm, S.odd.neg_one_pow, ← star_pow, sub_neg_eq_add,
      ← pow_mul]
    exact S.eqn
  have hr : (sqrtm3^S.e).re = 1 := by
    rcases S.case_e with e|e <;> rw [e] <;> decide
  obtain ⟨g,a,b,fact,id⟩ := project cxy hr
    (mul_ne_zero (by positivity) (pow_ne_zero _ S.ne)) hf eq
  have pn : Prime (S.n : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using S.prime)
  have large := S.five
  have nd : ¬(S.n : ℤ) ∣ 3 := by
    exact_mod_cast show ¬ S.n ∣ 3 from fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have dn : (3:ℤ)^S.e ≠ 0 := by positivity
  obtain ⟨i,d,pos,out⟩ :=
    extractLast pn S.odd dn (pn.coprime_iff_not_dvd.mpr nd).symm.pow_left S.ne
      (dvd_mul_right ..) fact id
  rw [show S.n-1 = S.n-2+1 by omega, pow_succ', mul_assoc, ← pow_mul] at out
  refine ⟨i,d.natAbs,by omega,?_⟩
  have := congrArg Int.natAbs (mul_left_cancel₀ dn out)
  by_cases h : S.e = 0 <;> simpa [m,h,Int.natAbs_mul,Int.natAbs_pow] using this
end Solution
end OAI.NumberTheory.Beal.TwoCubes
end

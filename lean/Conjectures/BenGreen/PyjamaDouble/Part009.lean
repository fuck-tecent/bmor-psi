import Conjectures.BenGreen.PyjamaDouble.Part008

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)












namespace OMA.Port25

open Complex ComplexConjugate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gauss_add_star (z : GaussianInt) : z + star z = (((2 * z.re : ℤ)) : GaussianInt) := by
  ext <;> simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_star, Zsqrtd.im_star,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gauss_mul_star_re (z w : GaussianInt) : (z * star w).re = z.re * w.re + z.im * w.im := by
  simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gauss_mul_star_im (z w : GaussianInt) : (z * star w).im = z.im * w.re - z.re * w.im := by
  simp only [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star]; ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
structure DigitPrime (π : GaussianInt) (p : ℕ) : Prop where
  prime : p.Prime
  norm : π.norm = p
  not_dvd_star : ¬ π ∣ star π

namespace DigitPrime

variable {π : GaussianInt} {p : ℕ} (hπ : DigitPrime π p)
include hπ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma prime_π : Prime π :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [hπ.norm]; simpa using hπ.prime))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_pow (n : ℕ) : (π ^ n).norm = (p : ℤ) ^ n := by
  rw [← hπ.norm]; exact map_pow Zsqrtd.normMonoidHom π n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma natCast_pow_eq (n : ℕ) : ((p ^ n : ℕ) : GaussianInt) = π ^ n * star (π ^ n) := by
  rw [← Zsqrtd.norm_eq_mul_conj, hπ.norm_pow]; push_cast; rfl


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma not_dvd_re_pow (n : ℕ) : ¬ (p : ℤ) ∣ (π ^ n).re := by
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, Zsqrtd.re_one] at h
    exact hπ.prime.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  have hπp : π ∣ ((p : ℤ) : GaussianInt) := by
    refine ⟨star π, ?_⟩
    have := hπ.natCast_pow_eq 1
    simp only [pow_one] at this
    rw [← this]; push_cast; rfl
  have h2 : π ∣ (((2 * (π ^ n).re : ℤ)) : GaussianInt) := by
    obtain ⟨k, hk⟩ := h
    refine dvd_trans hπp ⟨2 * k, ?_⟩
    rw [hk]; push_cast; ring
  rw [← gauss_add_star] at h2
  have h3 : π ∣ star (π ^ n) := (dvd_add_right (dvd_pow_self π hn.ne')).mp h2
  rw [star_pow] at h3
  exact hπ.not_dvd_star (hπ.prime_π.dvd_of_dvd_pow h3)

end DigitPrime


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isUnit_intCast_of_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (h : ¬ (p : ℤ) ∣ a) (n : ℕ) :
    IsUnit ((a : ℤ) : ZMod (p ^ n)) := by
  have hc : IsCoprime ((p : ℤ) ^ n) a :=
    ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  refine IsUnit.of_mul_eq_one (v : ZMod (p ^ n)) ?_
  have h1 := congrArg (fun x : ℤ => (x : ZMod (p ^ n))) huv
  have hp0 : ((p : ZMod (p ^ n))) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one, hp0,
    mul_zero, zero_add] at h1
  simpa [mul_comm] using h1

section Psi

variable {π : GaussianInt} {p : ℕ}


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def rootψ (π : GaussianInt) (p n : ℕ) : ZMod (p ^ n) :=
  ((π ^ n).im : ZMod (p ^ n)) * ((π ^ n).re : ZMod (p ^ n))⁻¹

namespace DigitPrime

variable (hπ : DigitPrime π p)
include hπ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isUnit_re (n : ℕ) : IsUnit (((π ^ n).re : ℤ) : ZMod (p ^ n)) :=
  isUnit_intCast_of_not_dvd hπ.prime (hπ.not_dvd_re_pow n) n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma re_mul_inv (n : ℕ) :
    (((π ^ n).re : ℤ) : ZMod (p ^ n)) * (((π ^ n).re : ℤ) : ZMod (p ^ n))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (hπ.isUnit_re n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma re_sq_add_im_sq (n : ℕ) :
    (((π ^ n).re : ℤ) : ZMod (p ^ n)) * ((π ^ n).re : ℤ) +
      (((π ^ n).im : ℤ) : ZMod (p ^ n)) * ((π ^ n).im : ℤ) = 0 := by
  have h := hπ.norm_pow n
  rw [Zsqrtd.norm_def] at h
  have h2 : ((π ^ n).re * (π ^ n).re + (π ^ n).im * (π ^ n).im : ℤ) = (p : ℤ) ^ n := by
    linarith
  have h3 := congrArg (fun x : ℤ => (x : ZMod (p ^ n))) h2
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h3
  rw [h3, ← Nat.cast_pow, ZMod.natCast_self]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma rootψ_mul_self (n : ℕ) : rootψ π p n * rootψ π p n = -1 := by
  unfold rootψ
  set R : ZMod (p ^ n) := (((π ^ n).re : ℤ) : ZMod (p ^ n))
  set I : ZMod (p ^ n) := (((π ^ n).im : ℤ) : ZMod (p ^ n))
  have h1 : R * R⁻¹ = 1 := hπ.re_mul_inv n
  have h2 : R * R + I * I = 0 := hπ.re_sq_add_im_sq n
  have h3 : I * I = -(R * R) := by linear_combination h2
  calc I * R⁻¹ * (I * R⁻¹) = (I * I) * (R⁻¹ * R⁻¹) := by ring
    _ = -((R * R⁻¹) * (R * R⁻¹)) := by rw [h3]; ring
    _ = -1 := by rw [h1]; ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def ψ (n : ℕ) : GaussianInt →+* ZMod (p ^ n) :=
  Zsqrtd.lift ⟨rootψ π p n, by rw [hπ.rootψ_mul_self]; simp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψ_apply (n : ℕ) (z : GaussianInt) :
    hπ.ψ n z = (z.re : ZMod (p ^ n)) + (z.im : ZMod (p ^ n)) * rootψ π p n := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψ_pow_self (n : ℕ) : hπ.ψ n (π ^ n) = 0 := by
  rw [ψ_apply]
  unfold rootψ
  set R : ZMod (p ^ n) := (((π ^ n).re : ℤ) : ZMod (p ^ n))
  set I : ZMod (p ^ n) := (((π ^ n).im : ℤ) : ZMod (p ^ n))
  have h1 : R * R⁻¹ = 1 := hπ.re_mul_inv n
  have h2 : R * R + I * I = 0 := hπ.re_sq_add_im_sq n
  calc R + I * (I * R⁻¹) = (R * R + I * I) * R⁻¹ + R * (1 - R * R⁻¹) := by ring
    _ = 0 := by rw [h1, h2]; ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψ_eq_zero_iff (n : ℕ) (z : GaussianInt) : hπ.ψ n z = 0 ↔ π ^ n ∣ z := by
  constructor
  · intro hz
    rw [ψ_apply] at hz
    unfold rootψ at hz
    set R : ZMod (p ^ n) := (((π ^ n).re : ℤ) : ZMod (p ^ n)) with hR
    set I : ZMod (p ^ n) := (((π ^ n).im : ℤ) : ZMod (p ^ n)) with hI
    have h1 : R * R⁻¹ = 1 := hπ.re_mul_inv n
    have h2 : R * R + I * I = 0 := hπ.re_sq_add_im_sq n
    have ha : ((z.re * (π ^ n).re + z.im * (π ^ n).im : ℤ) : ZMod (p ^ n)) = 0 := by
      push_cast
      rw [← hR, ← hI]
      calc (z.re : ZMod (p ^ n)) * R + z.im * I
          = R * (z.re + z.im * (I * R⁻¹)) + z.im * I * (1 - R * R⁻¹) := by ring
        _ = 0 := by rw [hz, h1]; ring
    have hb : ((z.im * (π ^ n).re - z.re * (π ^ n).im : ℤ) : ZMod (p ^ n)) = 0 := by
      push_cast
      rw [← hR, ← hI]
      have hre : (z.re : ZMod (p ^ n)) = -(z.im * (I * R⁻¹)) := by linear_combination hz
      calc (z.im : ZMod (p ^ n)) * R - z.re * I
          = z.im * R - (-(z.im * (I * R⁻¹))) * I := by rw [hre]
        _ = z.im * R⁻¹ * (R * R + I * I) + z.im * R * (1 - R * R⁻¹) := by ring
        _ = 0 := by rw [h1, h2]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
    have hdiv : (((p ^ n : ℕ) : ℤ) : GaussianInt) ∣ z * star (π ^ n) := by
      rw [Zsqrtd.intCast_dvd]
      constructor
      · rw [gauss_mul_star_re]; simpa using ha
      · rw [gauss_mul_star_im]; simpa using hb
    have hcast : (((p ^ n : ℕ) : ℤ) : GaussianInt) = π ^ n * star (π ^ n) := by
      rw [Int.cast_natCast]; exact hπ.natCast_pow_eq n
    rw [hcast] at hdiv
    have hne : star (π ^ n) ≠ 0 := by
      rw [star_pow]
      exact pow_ne_zero _ (fun h0 => hπ.prime_π.ne_zero (by
        simpa using congrArg star h0))
    exact (mul_dvd_mul_iff_right hne).mp hdiv
  · rintro ⟨y, rfl⟩
    rw [map_mul, hπ.ψ_pow_self, zero_mul]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma stripe_formula (n : ℕ) (z : GaussianInt) :
    (((z * star (π ^ n)).re : ℤ) : ZMod (p ^ n)) = ((π ^ n).re : ℤ) * hπ.ψ n z := by
  rw [gauss_mul_star_re, ψ_apply]
  unfold rootψ
  have h1 := hπ.re_mul_inv n
  push_cast
  linear_combination (-(z.im : ZMod (p ^ n)) * ((π ^ n).im : ZMod (p ^ n))) * h1


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψ_mul_star (n : ℕ) : hπ.ψ n π * hπ.ψ n (star π) = p := by
  rw [← map_mul]
  have := hπ.natCast_pow_eq 1
  simp only [pow_one] at this
  rw [← this, map_natCast]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isUnit_ψ_iff {n : ℕ} (hn : 0 < n) (z : GaussianInt) : IsUnit (hπ.ψ n z) ↔ ¬ π ∣ z := by
  have hp := hπ.prime
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' hp.one_lt⟩
  constructor
  · rintro hu ⟨y, rfl⟩
    rw [map_mul] at hu
    have hπu : IsUnit (hπ.ψ n π) := isUnit_of_mul_isUnit_left hu
    have h0 : hπ.ψ n π ^ n = 0 := by rw [← map_pow, hπ.ψ_pow_self]
    have := (hπu.pow n)
    rw [h0] at this
    exact not_isUnit_zero this
  · intro hz
    by_contra hu
    set x := hπ.ψ n z with hx
    have hxv : ((x.val : ℕ) : ZMod (p ^ n)) = x := ZMod.natCast_zmod_val x
    have hnd : p ∣ x.val := by
      by_contra hnd
      exact hu (hxv ▸ (ZMod.isUnit_natCast_iff_not_dvd_pow hp hn).mpr hnd)
    obtain ⟨k, hk⟩ := hnd
    have hxn : x ^ n = 0 := by
      rw [← hxv, hk, Nat.cast_mul, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    have : π ^ n ∣ z ^ n := by
      rw [← hπ.ψ_eq_zero_iff, map_pow, ← hx, hxn]
    exact hz (hπ.prime_π.dvd_of_dvd_pow (dvd_trans (dvd_pow_self π hn.ne') this))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def ψbar (n : ℕ) : GaussianInt →+* ZMod (p ^ n) := (hπ.ψ n).comp (starRingEnd GaussianInt)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψbar_apply (n : ℕ) (z : GaussianInt) : hπ.ψbar n z = hπ.ψ n (star z) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ψbar_eq_zero_iff (n : ℕ) (z : GaussianInt) : hπ.ψbar n z = 0 ↔ star π ^ n ∣ z := by
  rw [ψbar_apply, ψ_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨star y, ?_⟩
    have := congrArg star hy
    rwa [star_star, star_mul, star_pow, mul_comm] at this
  · rintro ⟨y, rfl⟩
    exact ⟨star y, by rw [star_mul, star_pow, star_star, mul_comm]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isUnit_ψbar_iff {n : ℕ} (hn : 0 < n) (z : GaussianInt) :
    IsUnit (hπ.ψbar n z) ↔ ¬ star π ∣ z := by
  rw [ψbar_apply, hπ.isUnit_ψ_iff hn]
  constructor
  · rintro h ⟨y, rfl⟩
    exact h ⟨star y, by rw [star_mul, star_star, mul_comm]⟩
  · rintro h ⟨y, hy⟩
    exact h ⟨star y, by rw [← star_star z, hy, star_mul, mul_comm]⟩

end DigitPrime

end Psi

end OMA.Port25

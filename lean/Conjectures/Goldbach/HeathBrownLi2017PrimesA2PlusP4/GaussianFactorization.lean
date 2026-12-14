import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- A Gaussian integer w is primary if w.re is odd, w.im is even, and w.re + w.im = 1 (mod 4). -/
def IsPrimary (w : GaussianInt) : Prop :=
  w.re % 2 = 1 ∧ w.im % 2 = 0 ∧ (w.re + w.im) % 4 = 1

/-- A Gaussian integer w is primitive if gcd(w.re, w.im) = 1. -/
def IsPrimitive (w : GaussianInt) : Prop :=
  Int.gcd w.re w.im = 1

/-- Real part of a product of Gaussian integers. -/
lemma gmul_re (x y : GaussianInt) : (x * y).re = x.re * y.re - x.im * y.im := by
  change x.re * y.re + (-1) * x.im * y.im = x.re * y.re - x.im * y.im
  ring

/-- Imaginary part of a product of Gaussian integers. -/
lemma gmul_im (x y : GaussianInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Explicit formula for the norm of a Gaussian integer. -/
lemma gnorm_eq (w : GaussianInt) : w.norm = w.re ^ 2 + w.im ^ 2 := by
  change w.re * w.re - (-1) * w.im * w.im = w.re ^ 2 + w.im ^ 2
  ring

/-- The product of w and its conjugate star w equals the integer norm cast to GaussianInt. -/
lemma mul_star_eq_norm (w : GaussianInt) : w * star w = (w.norm : GaussianInt) := by
  ext
  · rw [gmul_re, gnorm_eq]
    change w.re * w.re - w.im * (-w.im) = w.re ^ 2 + w.im ^ 2
    ring
  · rw [gmul_im]
    change w.re * (-w.im) + w.im * w.re = 0
    ring

/-- The norm of star w equals the norm of w. -/
lemma norm_star_eq (w : GaussianInt) : (star w).norm = w.norm := by
  rw [gnorm_eq, gnorm_eq]
  change w.re ^ 2 + (-w.im) ^ 2 = w.re ^ 2 + w.im ^ 2
  ring

/-- The norm of an integer cast to GaussianInt is its square. -/
lemma norm_intCast (m : ℤ) : ((m : GaussianInt)).norm = m ^ 2 := by
  rw [gnorm_eq]
  change m ^ 2 + 0 ^ 2 = m ^ 2
  ring

/-- The norm of a natural number cast to GaussianInt is its square. -/
lemma norm_natCast (n : ℕ) : ((n : GaussianInt)).norm = (n : ℤ) ^ 2 := by
  rw [gnorm_eq]
  change (n : ℤ) ^ 2 + 0 ^ 2 = (n : ℤ) ^ 2
  ring

/-- Every Gaussian integer of norm 1 is one of the four units 1, -1, i, -i. -/
lemma eq_unit_of_norm_eq_one {u : GaussianInt} (hu : u.norm = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rw [gnorm_eq] at hu
  have hre : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by
    have hle : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.im]
    have h1 : -1 ≤ u.re := by nlinarith
    have h2 : u.re ≤ 1 := by nlinarith
    omega
  rcases hre with h0 | h1 | hm1
  · have him2 : u.im ^ 2 = 1 := by nlinarith
    have him : u.im = 1 ∨ u.im = -1 := by
      have h1' : -1 ≤ u.im := by nlinarith
      have h2' : u.im ≤ 1 := by nlinarith
      have hne : u.im ≠ 0 := by intro h; rw [h] at him2; norm_num at him2
      omega
    rcases him with hp | hm
    · right; right; left; ext <;> assumption
    · right; right; right; ext <;> assumption
  · have him : u.im = 0 := by nlinarith
    left; ext <;> assumption
  · have him : u.im = 0 := by nlinarith
    right; left; ext <;> assumption

/-- Characterization of units in GaussianInt by norm = 1. -/
lemma isUnit_iff_norm_eq_one (u : GaussianInt) : IsUnit u ↔ u.norm = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, _⟩, rfl⟩
    have hmul : a.norm * b.norm = 1 := by
      rw [← Zsqrtd.norm_mul, hab]
      exact Zsqrtd.norm_one
    have ha0 : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb0 : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hb1 : 1 ≤ b.norm := by
      by_contra h
      have hb_zero : b.norm = 0 := by omega
      rw [hb_zero, mul_zero] at hmul
      omega
    change a.norm = 1
    nlinarith
  · intro hu
    have hmul : u * star u = 1 := by
      rw [mul_star_eq_norm, hu]
      simp
    exact isUnit_iff_exists_inv.mpr ⟨star u, hmul⟩

/-- 1 is primary. -/
lemma isPrimary_one : IsPrimary (1 : GaussianInt) := by
  unfold IsPrimary
  change (1 : ℤ) % 2 = 1 ∧ (0 : ℤ) % 2 = 0 ∧ ((1 : ℤ) + 0) % 4 = 1
  omega

/-- Primary Gaussian integers are closed under multiplication. -/
lemma isPrimary_mul {w₁ w₂ : GaussianInt} (h1 : IsPrimary w₁) (h2 : IsPrimary w₂) :
    IsPrimary (w₁ * w₂) := by
  rcases h1 with ⟨ha1, hb1, h14⟩
  rcases h2 with ⟨ha2, hb2, h24⟩
  unfold IsPrimary
  rw [gmul_re, gmul_im]
  have hb1_eq : ∃ c₁ : ℤ, w₁.im = 2 * c₁ := ⟨w₁.im / 2, by omega⟩
  have hb2_eq : ∃ c₂ : ℤ, w₂.im = 2 * c₂ := ⟨w₂.im / 2, by omega⟩
  rcases hb1_eq with ⟨c₁, hc₁⟩
  rcases hb2_eq with ⟨c₂, hc₂⟩
  have hprod4 : (w₁.re + w₁.im) * (w₂.re + w₂.im) =
      (w₁.re * w₂.re - w₁.im * w₂.im + (w₁.re * w₂.im + w₁.im * w₂.re)) +
      8 * (c₁ * c₂) := by
    rw [hc₁, hc₂]; ring
  have h14' : ∃ k₁ : ℤ, w₁.re + w₁.im = 4 * k₁ + 1 := ⟨(w₁.re + w₁.im) / 4, by omega⟩
  have h24' : ∃ k₂ : ℤ, w₂.re + w₂.im = 4 * k₂ + 1 := ⟨(w₂.re + w₂.im) / 4, by omega⟩
  rcases h14' with ⟨k₁, hk₁⟩
  rcases h24' with ⟨k₂, hk₂⟩
  have hmul4 : (w₁.re + w₁.im) * (w₂.re + w₂.im) =
      4 * (4 * k₁ * k₂ + k₁ + k₂) + 1 := by
    rw [hk₁, hk₂]; ring
  have ha1' : ∃ r₁ : ℤ, w₁.re = 2 * r₁ + 1 := ⟨w₁.re / 2, by omega⟩
  have ha2' : ∃ r₂ : ℤ, w₂.re = 2 * r₂ + 1 := ⟨w₂.re / 2, by omega⟩
  rcases ha1' with ⟨r₁, hr₁⟩
  rcases ha2' with ⟨r₂, hr₂⟩
  refine ⟨?_, ?_, ?_⟩
  · have hre : w₁.re * w₂.re - w₁.im * w₂.im =
        2 * (2 * r₁ * r₂ + r₁ + r₂ - 2 * c₁ * c₂) + 1 := by
      rw [hr₁, hr₂, hc₁, hc₂]; ring
    omega
  · have him : w₁.re * w₂.im + w₁.im * w₂.re =
        2 * (w₁.re * c₂ + c₁ * w₂.re) := by
      rw [hc₁, hc₂]; ring
    omega
  · omega

/-- Primary Gaussian integers are closed under complex conjugation. -/
lemma isPrimary_star {w : GaussianInt} (hw : IsPrimary w) : IsPrimary (star w) := by
  rcases hw with ⟨ha, hb, h4⟩
  unfold IsPrimary
  change w.re % 2 = 1 ∧ (-w.im) % 2 = 0 ∧ (w.re + -w.im) % 4 = 1
  omega

/-- Every primary Gaussian integer has odd norm. -/
lemma odd_norm_of_isPrimary {w : GaussianInt} (hw : IsPrimary w) : Odd w.norm := by
  rcases hw with ⟨ha, hb, _⟩
  rw [gnorm_eq]
  have ha' : ∃ r : ℤ, w.re = 2 * r + 1 := ⟨w.re / 2, by omega⟩
  have hb' : ∃ c : ℤ, w.im = 2 * c := ⟨w.im / 2, by omega⟩
  rcases ha' with ⟨r, hr⟩
  rcases hb' with ⟨c, hc⟩
  refine ⟨2 * r ^ 2 + 2 * r + 2 * c ^ 2, ?_⟩
  rw [hr, hc]; ring

/-- If u is a unit and both w and u * w are primary, then u = 1. -/
lemma unit_eq_one_of_isPrimary_mul {u w : GaussianInt} (hu : u.norm = 1)
    (hw : IsPrimary w) (huw : IsPrimary (u * w)) : u = 1 := by
  rcases hw with ⟨ha, hb, h4⟩
  rcases eq_unit_of_norm_eq_one hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    rcases huw with ⟨_, _, h4'⟩
    rw [gmul_re, gmul_im] at h4'
    change (-1 * w.re - 0 * w.im + (-1 * w.im + 0 * w.re)) % 4 = 1 at h4'
    omega
  · exfalso
    rcases huw with ⟨ha', _, _⟩
    rw [gmul_re] at ha'
    change (0 * w.re - 1 * w.im) % 2 = 1 at ha'
    omega
  · exfalso
    rcases huw with ⟨ha', _, _⟩
    rw [gmul_re] at ha'
    change (0 * w.re - (-1) * w.im) % 2 = 1 at ha'
    omega

/-- Two associated primary Gaussian integers are equal. -/
theorem eq_of_associated_primary {w₁ w₂ : GaussianInt} (h1 : IsPrimary w₁) (h2 : IsPrimary w₂)
    (hass : Associated w₁ w₂) : w₁ = w₂ := by
  rcases hass with ⟨u, hu⟩
  have hu_norm : (u : GaussianInt).norm = 1 := (isUnit_iff_norm_eq_one (u : GaussianInt)).mp u.isUnit
  have hmul : (u : GaussianInt) * w₁ = w₂ := by rw [mul_comm]; exact hu
  have hu1 : (u : GaussianInt) = 1 := unit_eq_one_of_isPrimary_mul hu_norm h1 (hmul.symm ▸ h2)
  rw [hu1, one_mul] at hmul
  exact hmul

/-- Every Gaussian integer of odd norm has a unique unit multiple that is primary. -/
theorem exists_unique_primary_associate {w : GaussianInt} (hodd : Odd w.norm) :
    ∃! u : GaussianInt, u.norm = 1 ∧ IsPrimary (u * w) := by
  rw [gnorm_eq] at hodd
  have hparity : (w.re % 2 = 1 ∧ w.im % 2 = 0) ∨ (w.re % 2 = 0 ∧ w.im % 2 = 1) := by
    rcases hodd with ⟨k, hk⟩
    have hre2 : w.re % 2 = 0 ∨ w.re % 2 = 1 := by omega
    have him2 : w.im % 2 = 0 ∨ w.im % 2 = 1 := by omega
    rcases hre2 with hr0 | hr1 <;> rcases him2 with hi0 | hi1
    · exfalso
      have hr : ∃ a : ℤ, w.re = 2 * a := ⟨w.re / 2, by omega⟩
      have hi : ∃ b : ℤ, w.im = 2 * b := ⟨w.im / 2, by omega⟩
      rcases hr with ⟨a, ha⟩; rcases hi with ⟨b, hb⟩
      have hsq : w.re ^ 2 + w.im ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2) := by rw [ha, hb]; ring
      omega
    · right; exact ⟨hr0, hi1⟩
    · left; exact ⟨hr1, hi0⟩
    · exfalso
      have hr : ∃ a : ℤ, w.re = 2 * a + 1 := ⟨w.re / 2, by omega⟩
      have hi : ∃ b : ℤ, w.im = 2 * b + 1 := ⟨w.im / 2, by omega⟩
      rcases hr with ⟨a, ha⟩; rcases hi with ⟨b, hb⟩
      have hsq : w.re ^ 2 + w.im ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1) := by
        rw [ha, hb]; ring
      omega
  have hex : ∃ u : GaussianInt, u.norm = 1 ∧ IsPrimary (u * w) := by
    rcases hparity with ⟨hr1, hi0⟩ | ⟨hr0, hi1⟩
    · by_cases h4 : (w.re + w.im) % 4 = 1
      · refine ⟨⟨1, 0⟩, by rw [gnorm_eq]; norm_num, ?_⟩
        unfold IsPrimary; rw [gmul_re, gmul_im]
        change (1 * w.re - 0 * w.im) % 2 = 1 ∧ (1 * w.im + 0 * w.re) % 2 = 0 ∧
          (1 * w.re - 0 * w.im + (1 * w.im + 0 * w.re)) % 4 = 1
        omega
      · refine ⟨⟨-1, 0⟩, by rw [gnorm_eq]; norm_num, ?_⟩
        unfold IsPrimary; rw [gmul_re, gmul_im]
        change (-1 * w.re - 0 * w.im) % 2 = 1 ∧ (-1 * w.im + 0 * w.re) % 2 = 0 ∧
          (-1 * w.re - 0 * w.im + (-1 * w.im + 0 * w.re)) % 4 = 1
        omega
    · by_cases h4 : (-w.im + w.re) % 4 = 1
      · refine ⟨⟨0, 1⟩, by rw [gnorm_eq]; norm_num, ?_⟩
        unfold IsPrimary; rw [gmul_re, gmul_im]
        change (0 * w.re - 1 * w.im) % 2 = 1 ∧ (0 * w.im + 1 * w.re) % 2 = 0 ∧
          (0 * w.re - 1 * w.im + (0 * w.im + 1 * w.re)) % 4 = 1
        omega
      · refine ⟨⟨0, -1⟩, by rw [gnorm_eq]; norm_num, ?_⟩
        unfold IsPrimary; rw [gmul_re, gmul_im]
        change (0 * w.re - (-1) * w.im) % 2 = 1 ∧ (0 * w.im + (-1) * w.re) % 2 = 0 ∧
          (0 * w.re - (-1) * w.im + (0 * w.im + (-1) * w.re)) % 4 = 1
        omega
  rcases hex with ⟨u, hu_norm, hu_prim⟩
  refine ⟨u, ⟨hu_norm, hu_prim⟩, fun v ⟨hv_norm, hv_prim⟩ => ?_⟩
  have hu_unit : IsUnit u := (isUnit_iff_norm_eq_one u).mpr hu_norm
  have hv_unit : IsUnit v := (isUnit_iff_norm_eq_one v).mpr hv_norm
  rcases hu_unit with ⟨u', rfl⟩
  rcases hv_unit with ⟨v', rfl⟩
  have hass : Associated ((u' : GaussianInt) * w) ((v' : GaussianInt) * w) := by
    refine ⟨u'⁻¹ * v', ?_⟩
    push_cast
    calc (u' : GaussianInt) * w * ((u'⁻¹ : GaussianIntˣ) * (v' : GaussianInt))
        = ((u' : GaussianInt) * (u'⁻¹ : GaussianIntˣ)) * ((v' : GaussianInt) * w) := by ring
      _ = 1 * ((v' : GaussianInt) * w) := by
          have : (u' : GaussianInt) * (u'⁻¹ : GaussianIntˣ) = 1 := by exact_mod_cast Units.mul_inv u'
          rw [this]
      _ = (v' : GaussianInt) * w := one_mul _
  have heq := eq_of_associated_primary hu_prim hv_prim hass
  have hw0 : w ≠ 0 := by
    intro h0; subst h0
    simp at hodd
  exact mul_right_cancel₀ hw0 heq.symm

/-- If w₁ and w₁ * w₂ are primary, then w₂ is also primary. -/
lemma isPrimary_of_mul_left {w₁ w₂ : GaussianInt} (h1 : IsPrimary w₁)
    (h12 : IsPrimary (w₁ * w₂)) : IsPrimary w₂ := by
  have hodd12 : Odd (w₁ * w₂).norm := odd_norm_of_isPrimary h12
  rw [Zsqrtd.norm_mul] at hodd12
  have hodd2 : Odd w₂.norm := by
    rcases Int.even_or_odd w₂.norm with hev | hod
    · exfalso
      have : Even (w₁.norm * w₂.norm) := hev.mul_left w₁.norm
      exact (Int.not_even_iff_odd.mpr hodd12) this
    · exact hod
  obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate hodd2
  have hmul_prim : IsPrimary (u * (w₁ * w₂)) := by
    have : u * (w₁ * w₂) = w₁ * (u * w₂) := by ring
    rw [this]
    exact isPrimary_mul h1 hu_prim
  have hu1 : u = 1 := unit_eq_one_of_isPrimary_mul hu_norm h12 hmul_prim
  rw [hu1, one_mul] at hu_prim
  exact hu_prim

/-- Divisors of a primitive Gaussian integer are primitive. -/
lemma isPrimitive_of_dvd {w α : GaussianInt} (hdvd : w ∣ α) (hprim : IsPrimitive α) :
    IsPrimitive w := by
  rcases hdvd with ⟨z, rfl⟩
  unfold IsPrimitive at hprim ⊢
  set g := Int.gcd w.re w.im
  have hg_re : (g : ℤ) ∣ w.re := Int.gcd_dvd_left w.re w.im
  have hg_im : (g : ℤ) ∣ w.im := Int.gcd_dvd_right w.re w.im
  have hg_mul_re : (g : ℤ) ∣ (w * z).re := by
    rw [gmul_re]
    exact dvd_sub (dvd_mul_of_dvd_left hg_re z.re) (dvd_mul_of_dvd_left hg_im z.im)
  have hg_mul_im : (g : ℤ) ∣ (w * z).im := by
    rw [gmul_im]
    exact dvd_add (dvd_mul_of_dvd_left hg_re z.im) (dvd_mul_of_dvd_left hg_im z.re)
  have hg_dvd_one : g ∣ 1 := by
    rw [← hprim]
    exact Int.dvd_gcd_iff.mpr ⟨hg_mul_re, hg_mul_im⟩
  exact Nat.eq_one_of_dvd_one hg_dvd_one

/-- A rational integer m > 1 cannot divide a primitive Gaussian integer. -/
lemma not_natCast_dvd_of_isPrimitive {q : ℕ} {α : GaussianInt} (hq : 1 < q)
    (hprim : IsPrimitive α) : ¬ ((q : GaussianInt) ∣ α) := by
  rintro ⟨z, hz⟩
  have hre : (q : ℤ) ∣ α.re := ⟨z.re, by
    have := congrArg Zsqrtd.re hz
    rw [gmul_re] at this
    change α.re = (q : ℤ) * z.re - 0 * z.im at this
    linarith⟩
  have him : (q : ℤ) ∣ α.im := ⟨z.im, by
    have := congrArg Zsqrtd.im hz
    rw [gmul_im] at this
    change α.im = (q : ℤ) * z.im + 0 * z.re at this
    linarith⟩
  have hq1 : q ∣ 1 := by
    rw [← hprim]
    exact Int.dvd_gcd_iff.mpr ⟨hre, him⟩
  have := Nat.eq_one_of_dvd_one hq1
  omega

/-- A Gaussian integer whose norm is a rational prime is prime in GaussianInt. -/
lemma prime_of_norm_prime {π : GaussianInt} {q : ℕ} (hq : Nat.Prime q)
    (hnorm : π.norm = (q : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (isUnit_iff_norm_eq_one π).mp hu
    have hq2 : 2 ≤ q := hq.two_le
    omega
  · intro a b hab
    have hmul : a.norm * b.norm = (q : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hnorm]
    have ha0 : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb0 : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have hmul_nat : a.norm.natAbs * b.norm.natAbs = q := by
      have : (a.norm.natAbs * b.norm.natAbs : ℤ) = (q : ℤ) := by
        push_cast
        rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
        exact hmul
      exact_mod_cast this
    rcases hq.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul_nat.symm⟩ with h1 | hq'
    · left
      rw [isUnit_iff_norm_eq_one]
      have : a.norm = (a.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg ha0).symm
      rw [this, h1]; rfl
    · right
      rw [isUnit_iff_norm_eq_one]
      have hb1 : b.norm.natAbs = 1 := by
        rw [hq'] at hmul_nat
        exact Nat.eq_of_mul_eq_mul_left hq.pos (by simpa using hmul_nat)
      have : b.norm = (b.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hb0).symm
      rw [this, hb1]; rfl

/-- A Gaussian prime of odd rational prime norm is not associated to its conjugate. -/
lemma not_associated_star_of_odd_prime_norm {π : GaussianInt} {q : ℕ} (hq : Nat.Prime q)
    (hq2 : q ≠ 2) (hnorm : π.norm = (q : ℤ)) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hu_norm : (u : GaussianInt).norm = 1 := (isUnit_iff_norm_eq_one (u : GaussianInt)).mp u.isUnit
  rw [gnorm_eq] at hnorm
  rcases eq_unit_of_norm_eq_one hu_norm with h1 | hm1 | hi | hmi
  · have him : π.im = -π.im := by
      have := congrArg Zsqrtd.im hu
      rw [h1] at this
      change π.re * 0 + π.im * 1 = -π.im at this
      linarith
    have him0 : π.im = 0 := by omega
    rw [him0] at hnorm
    have hq_sq : q = π.re.natAbs ^ 2 := by
      have : (π.re.natAbs ^ 2 : ℤ) = (q : ℤ) := by
        have hsq : (π.re.natAbs : ℤ) ^ 2 = π.re ^ 2 := Int.natAbs_sq π.re
        linarith
      exact_mod_cast this.symm
    exact not_prime_sq π.re.natAbs (hq_sq ▸ hq)
  · have hre : -π.re = π.re := by
      have := congrArg Zsqrtd.re hu
      rw [hm1, gmul_re] at this
      change π.re * (-1) - π.im * 0 = π.re at this
      linarith
    have hre0 : π.re = 0 := by omega
    rw [hre0] at hnorm
    have hq_sq : q = π.im.natAbs ^ 2 := by
      have : (π.im.natAbs ^ 2 : ℤ) = (q : ℤ) := by
        have hsq : (π.im.natAbs : ℤ) ^ 2 = π.im ^ 2 := Int.natAbs_sq π.im
        linarith
      exact_mod_cast this.symm
    exact not_prime_sq π.im.natAbs (hq_sq ▸ hq)
  · have hre : -π.im = π.re := by
      have := congrArg Zsqrtd.re hu
      rw [hi, gmul_re] at this
      change π.re * 0 - π.im * 1 = π.re at this
      linarith
    have h2 : (q : ℤ) = 2 * π.im ^ 2 := by
      rw [← hnorm, ← hre]
      ring
    have hodd : Odd q := hq.odd_of_ne_two hq2
    rcases hodd with ⟨k, hk⟩
    omega
  · have hre : π.im = π.re := by
      have := congrArg Zsqrtd.re hu
      rw [hmi, gmul_re] at this
      change π.re * 0 - π.im * (-1) = π.re at this
      linarith
    have h2 : (q : ℤ) = 2 * π.im ^ 2 := by
      rw [← hnorm, ← hre]
      ring
    have hodd : Odd q := hq.odd_of_ne_two hq2
    rcases hodd with ⟨k, hk⟩
    omega

/-- A primitive Gaussian integer of odd norm cannot be divisible by both π and star π
for a Gaussian prime π of odd prime norm. -/
lemma not_dvd_both_star {π α : GaussianInt} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hnorm : π.norm = (q : ℤ)) (hprim : IsPrimitive α)
    (h1 : π ∣ α) (h2 : star π ∣ α) : False := by
  have hp1 : Prime π := prime_of_norm_prime hq hnorm
  have hp2 : Prime (star π) := prime_of_norm_prime hq (by rw [norm_star_eq]; exact hnorm)
  have hnot_ass : ¬ Associated π (star π) := not_associated_star_of_odd_prime_norm hq hq2 hnorm
  rcases h1 with ⟨z, hz⟩
  have h2' : star π ∣ π * z := hz ▸ h2
  rcases hp2.dvd_or_dvd h2' with hdiv_pi | hdiv_z
  · exact hnot_ass (hp2.associated_of_dvd hp1 hdiv_pi).symm
  · rcases hdiv_z with ⟨y, hy⟩
    have hq_dvd : (q : GaussianInt) ∣ α := by
      refine ⟨y, ?_⟩
      have hmul : π * star π = (q : GaussianInt) := by
        rw [mul_star_eq_norm, hnorm]
        simp
      calc α = π * z := hz
        _ = π * (star π * y) := by rw [hy]
        _ = (π * star π) * y := by ring
        _ = (q : GaussianInt) * y := by rw [hmul]
    exact not_natCast_dvd_of_isPrimitive hq.one_lt hprim hq_dvd

/-- For any odd prime q dividing the norm of a primitive Gaussian integer α,
there exists a primary Gaussian prime π of norm q dividing α. -/
lemma exists_primary_prime_dvd {α : GaussianInt} {q : ℕ} (hprim : IsPrimitive α)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hdvd : q ∣ α.norm.natAbs) :
    ∃ π : GaussianInt, IsPrimary π ∧ π.norm = (q : ℤ) ∧ π ∣ α := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hq_mod : q % 4 ≠ 3 := by
    have hcop : IsCoprime α.re α.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim
    have hnorm_eq : (α.norm.natAbs : ℤ) = α.re ^ 2 + α.im ^ 2 := by
      rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg α), gnorm_eq]
    have hsq : IsSquare (-1 : ZMod α.norm.natAbs) := by
      have hsqz := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime (gnorm_eq α) hcop
      exact hsqz
    have hsq_q : IsSquare (-1 : ZMod q) := ZMod.isSquare_neg_one_of_dvd hdvd hsq
    exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq_q
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq hq_mod
  set π₀ : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
  have hnorm0 : π₀.norm = (q : ℤ) := by
    rw [gnorm_eq]
    change (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (q : ℤ)
    exact_mod_cast hxy
  have hprime0 : Prime π₀ := prime_of_norm_prime hq hnorm0
  have hq_dvd_norm : (q : GaussianInt) ∣ α * star α := by
    rw [mul_star_eq_norm]
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : GaussianInt), ?_⟩
    have hα : α.norm = (α.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg α)).symm
    rw [hα, hk]
    push_cast
    rfl
  have hpi_dvd_prod : π₀ ∣ α * star α := by
    have hmul : π₀ * star π₀ = (q : GaussianInt) := by
      rw [mul_star_eq_norm, hnorm0]; simp
    exact dvd_trans ⟨star π₀, hmul.symm⟩ hq_dvd_norm
  have hpi_or : ∃ π₁ : GaussianInt, π₁.norm = (q : ℤ) ∧ π₁ ∣ α := by
    rcases hprime0.dvd_or_dvd hpi_dvd_prod with h1 | h2
    · exact ⟨π₀, hnorm0, h1⟩
    · refine ⟨star π₀, by rw [norm_star_eq]; exact hnorm0, ?_⟩
      rcases h2 with ⟨z, hz⟩
      refine ⟨star z, ?_⟩
      have hst := congrArg star hz
      simp only [star_star, star_mul] at hst
      rw [mul_comm] at hst
      exact hst
  rcases hpi_or with ⟨π₁, hnorm1, hdvd1⟩
  have hodd1 : Odd π₁.norm := by
    rw [hnorm1]
    exact_mod_cast hq.odd_of_ne_two hq2
  obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate hodd1
  refine ⟨u * π₁, hu_prim, ?_, ?_⟩
  · rw [Zsqrtd.norm_mul, hu_norm, one_mul, hnorm1]
  · have hu_unit : IsUnit u := (isUnit_iff_norm_eq_one u).mpr hu_norm
    rcases hu_unit with ⟨u', rfl⟩
    rcases hdvd1 with ⟨z, hz⟩
    refine ⟨(u'⁻¹ : GaussianIntˣ) * z, ?_⟩
    calc α = π₁ * z := hz
      _ = 1 * (π₁ * z) := (one_mul _).symm
      _ = ((u' : GaussianInt) * (u'⁻¹ : GaussianIntˣ)) * (π₁ * z) := by
          have : (u' : GaussianInt) * (u'⁻¹ : GaussianIntˣ) = 1 := by exact_mod_cast Units.mul_inv u'
          rw [this]
      _ = (u' : GaussianInt) * π₁ * ((u'⁻¹ : GaussianIntˣ) * z) := by ring

/-- Fundamental unique primary factorization theorem:
For any primitive Gaussian integer α of odd norm and any natural divisor d of α.norm.natAbs,
there exists a unique primary Gaussian integer w dividing α with w.norm = d. -/
theorem exists_unique_primary_dvd_of_dvd_norm {α : GaussianInt} (hprim : IsPrimitive α)
    (hodd : Odd α.norm) {d : ℕ} (hdvd : d ∣ α.norm.natAbs) :
    ∃! w : GaussianInt, IsPrimary w ∧ w ∣ α ∧ w.norm = (d : ℤ) := by
  induction d using Nat.strong_induction_on generalizing α with
  | ind d ih =>
    have hα_pos : 0 < α.norm.natAbs := by
      have hne : α.norm ≠ 0 := by intro h0; rw [h0] at hodd; exact Int.not_odd_zero hodd
      exact Int.natAbs_pos.mpr hne
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hα_pos
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨1, ⟨isPrimary_one, one_dvd α, Zsqrtd.norm_one⟩, ?_⟩
      rintro w ⟨hw_prim, _, hw_norm⟩
      have hu := unit_eq_one_of_isPrimary_mul hw_norm isPrimary_one (by simpa using hw_prim)
      exact hu
    · set q := d.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hd1
      have hqd : q ∣ d := Nat.minFac_dvd d
      have hq_norm : q ∣ α.norm.natAbs := dvd_trans hqd hdvd
      have hq2 : q ≠ 2 := by
        intro h2
        rw [h2] at hq_norm
        rcases hq_norm with ⟨k, hk⟩
        have hα : α.norm = (α.norm.natAbs : ℤ) :=
          (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg α)).symm
        rw [hα, hk] at hodd
        rcases hodd with ⟨m, hm⟩
        push_cast at hm
        omega
      obtain ⟨π, hπ_prim, hπ_norm, hπ_dvd⟩ := exists_primary_prime_dvd hprim hq hq2 hq_norm
      rcases hπ_dvd with ⟨α', hα'⟩
      have hprim' : IsPrimitive α' := isPrimitive_of_dvd ⟨π, by rw [mul_comm]; exact hα'⟩ hprim
      have hodd' : Odd α'.norm := by
        rw [hα', Zsqrtd.norm_mul] at hodd
        rcases Int.even_or_odd α'.norm with hev | hod
        · exfalso
          exact (Int.not_even_iff_odd.mpr hodd) (hev.mul_left π.norm)
        · exact hod
      have hnorm_α' : α.norm.natAbs = q * α'.norm.natAbs := by
        have h1 : α.norm = (q : ℤ) * α'.norm := by
          rw [hα', Zsqrtd.norm_mul, hπ_norm]
        have h2 : (α.norm.natAbs : ℤ) = (q : ℤ) * (α'.norm.natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg α),
            Int.natAbs_of_nonneg (GaussianInt.norm_nonneg α')]
          exact h1
        exact_mod_cast h2
      rcases hqd with ⟨d', hd'⟩
      have hd'_lt : d' < d := by
        have hq2' : 2 ≤ q := hq.two_le
        have hd'_pos : 1 ≤ d' := by
          by_contra h0
          have : d' = 0 := by omega
          subst this; simp at hd'; omega
        nlinarith
      have hd'_dvd : d' ∣ α'.norm.natAbs := by
        rw [hd', hnorm_α'] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
      obtain ⟨w', ⟨hw'_prim, hw'_dvd, hw'_norm⟩, hw'_uniq⟩ := ih d' hd'_lt hprim' hodd' hd'_dvd
      refine ⟨π * w', ⟨isPrimary_mul hπ_prim hw'_prim, ?_, ?_⟩, ?_⟩
      · rcases hw'_dvd with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [hα', hz]; ring
      · rw [Zsqrtd.norm_mul, hπ_norm, hw'_norm, hd']
        push_cast; rfl
      · rintro w ⟨hw_prim, hw_dvd, hw_norm⟩
        have hπ_prime : Prime π := prime_of_norm_prime hq hπ_norm
        have hq_dvd_w : (q : GaussianInt) ∣ w * star w := by
          rw [mul_star_eq_norm, hw_norm, hd']
          refine ⟨(d' : GaussianInt), ?_⟩
          push_cast; rfl
        have hπ_dvd_ww : π ∣ w * star w := by
          have hmul : π * star π = (q : GaussianInt) := by
            rw [mul_star_eq_norm, hπ_norm]; simp
          exact dvd_trans ⟨star π, hmul.symm⟩ hq_dvd_w
        have hπ_dvd_w : π ∣ w := by
          rcases hπ_prime.dvd_or_dvd hπ_dvd_ww with h1 | h2
          · exact h1
          · exfalso
            have hst_dvd_w : star π ∣ w := by
              rcases h2 with ⟨z, hz⟩
              refine ⟨star z, ?_⟩
              have hst := congrArg star hz
              simp only [star_star, star_mul] at hst
              rw [mul_comm] at hst
              exact hst
            exact not_dvd_both_star hq hq2 hπ_norm hprim ⟨α', hα'⟩ (dvd_trans hst_dvd_w hw_dvd)
        rcases hπ_dvd_w with ⟨w₂, hw₂⟩
        have hw₂_prim : IsPrimary w₂ := isPrimary_of_mul_left hπ_prim (hw₂ ▸ hw_prim)
        have hπ_ne0 : π ≠ 0 := by
          intro h0; subst h0
          have : (0 : ℤ) = (q : ℤ) := by simpa using hπ_norm
          exact hq.ne_zero (by exact_mod_cast this.symm)
        have hw₂_dvd : w₂ ∣ α' := by
          rcases hw_dvd with ⟨z, hz⟩
          refine ⟨z, ?_⟩
          have hmul : π * α' = π * (w₂ * z) := by rw [← hα', hz, hw₂]; ring
          exact mul_left_cancel₀ hπ_ne0 hmul
        have hw₂_norm : w₂.norm = (d' : ℤ) := by
          have h1 : (q : ℤ) * w₂.norm = (q : ℤ) * (d' : ℤ) := by
            calc (q : ℤ) * w₂.norm = π.norm * w₂.norm := by rw [hπ_norm]
              _ = (π * w₂).norm := (Zsqrtd.norm_mul π w₂).symm
              _ = w.norm := by rw [← hw₂]
              _ = (d : ℤ) := hw_norm
              _ = (q : ℤ) * (d' : ℤ) := by rw [hd']; push_cast; rfl
          exact mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) h1
        have hw₂_eq : w₂ = w' := hw'_uniq w₂ ⟨hw₂_prim, hw₂_dvd, hw₂_norm⟩
        rw [hw₂, hw₂_eq]

/-- Specialization to α = a + i * b^2 for even a, odd b, gcd(a, b) = 1:
every divisor d of a^2 + b^4 corresponds to a unique primary Gaussian factor w | (a + i * b^2)
of norm d. -/
theorem gaussian_factorization_of_a2_plus_b4 {a b d : ℕ} (ha : Even a) (hb : Odd b)
    (hcop : Nat.Coprime a b) (hdvd : d ∣ a ^ 2 + b ^ 4) :
    ∃! w : GaussianInt, IsPrimary w ∧
      w ∣ (⟨(a : ℤ), (b ^ 2 : ℤ)⟩ : GaussianInt) ∧ w.norm = (d : ℤ) := by
  set α : GaussianInt := ⟨(a : ℤ), (b ^ 2 : ℤ)⟩
  have hnorm : α.norm = ((a ^ 2 + b ^ 4 : ℕ) : ℤ) := by
    rw [gnorm_eq]
    change (a : ℤ) ^ 2 + ((b ^ 2 : ℕ) : ℤ) ^ 2 = ((a ^ 2 + b ^ 4 : ℕ) : ℤ)
    push_cast; ring
  have hnorm_nat : α.norm.natAbs = a ^ 2 + b ^ 4 := by
    rw [hnorm]
    exact Int.natAbs_natCast (a ^ 2 + b ^ 4)
  have hprim : IsPrimitive α := by
    unfold IsPrimitive
    change Int.gcd (a : ℤ) ((b ^ 2 : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact hcop.pow_right 2
  have hodd : Odd α.norm := by
    rw [hnorm]
    rcases ha with ⟨k, hk⟩
    rcases hb with ⟨m, hm⟩
    have hnat : Odd (a ^ 2 + b ^ 4) := by
      refine ⟨2 * k ^ 2 + 8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 4 * m, ?_⟩
      rw [hk, hm]; ring
    exact_mod_cast hnat
  exact exists_unique_primary_dvd_of_dvd_norm hprim hodd (hnorm_nat.symm ▸ hdvd)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

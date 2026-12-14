import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.BasicSetup

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Gaussian Integer Factorization for `a^2 + b^4`

Sets up primary and primitive Gaussian integers in `GaussianInt = Z[i]`,
proves uniqueness of primary associates for odd-norm elements, and establishes
canonical Gaussian factorization of divisors `d | (a^2 + b^4)` when `gcd(a, b) = 1`
and `a^2 + b^4` is odd.
-/

/-- A Gaussian integer `w` is primary if `w.re` is odd, `w.im` is even, and `w.re + w.im = 1 (mod 4)`. -/
def IsPrimary (w : GaussianInt) : Prop :=
  w.re % 2 = 1 ∧ w.im % 2 = 0 ∧ (w.re + w.im) % 4 = 1

/-- A Gaussian integer `w` is primitive if `gcd(w.re, w.im) = 1`. -/
def IsPrimitive (w : GaussianInt) : Prop :=
  Int.gcd w.re w.im = 1

lemma gmul_re (x y : GaussianInt) : (x * y).re = x.re * y.re - x.im * y.im := by
  change x.re * y.re + (-1) * x.im * y.im = x.re * y.re - x.im * y.im
  ring

lemma gmul_im (x y : GaussianInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl

lemma gnorm_eq (w : GaussianInt) : w.norm = w.re ^ 2 + w.im ^ 2 := by
  change w.re * w.re - (-1) * w.im * w.im = w.re ^ 2 + w.im ^ 2
  ring

lemma gnorm_nonneg (w : GaussianInt) : 0 ≤ w.norm := by
  rw [gnorm_eq]
  positivity

lemma mul_star_eq_norm (w : GaussianInt) : w * star w = (w.norm : GaussianInt) := by
  ext
  · rw [gmul_re, gnorm_eq]
    change w.re * w.re - w.im * (-w.im) = w.re ^ 2 + w.im ^ 2
    ring
  · rw [gmul_im]
    change w.re * (-w.im) + w.im * w.re = 0
    ring

lemma norm_star_eq (w : GaussianInt) : (star w).norm = w.norm := by
  rw [gnorm_eq, gnorm_eq]
  change w.re ^ 2 + (-w.im) ^ 2 = w.re ^ 2 + w.im ^ 2
  ring

lemma isPrimary_one : IsPrimary 1 := by
  unfold IsPrimary
  decide

lemma isPrimary_mul {x y : GaussianInt} (hx : IsPrimary x) (hy : IsPrimary y) :
    IsPrimary (x * y) := by
  rcases hx with ⟨hxr, hxi, hx4⟩
  rcases hy with ⟨hyr, hyi, hy4⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [gmul_re]
    have h1 : (x.re * y.re - x.im * y.im) % 2 =
        ((x.re % 2) * (y.re % 2) - (x.im % 2) * (y.im % 2)) % 2 := by
      simp [Int.sub_emod, Int.mul_emod]
    rw [h1, hxr, hxi, hyr, hyi]
    decide
  · rw [gmul_im]
    have h1 : (x.re * y.im + x.im * y.re) % 2 =
        ((x.re % 2) * (y.im % 2) + (x.im % 2) * (y.re % 2)) % 2 := by
      simp [Int.add_emod, Int.mul_emod]
    rw [h1, hxr, hxi, hyr, hyi]
    decide
  · rw [gmul_re, gmul_im]
    have hx_mod : x.re % 4 = 1 ∨ x.re % 4 = 3 := by omega
    have hy_mod : y.re % 4 = 1 ∨ y.re % 4 = 3 := by omega
    have hxi_mod : x.im % 4 = 0 ∨ x.im % 4 = 2 := by omega
    have hyi_mod : y.im % 4 = 0 ∨ y.im % 4 = 2 := by omega
    have h1 : (x.re * y.re - x.im * y.im + (x.re * y.im + x.im * y.re)) % 4 =
        ((x.re % 4) * (y.re % 4) - (x.im % 4) * (y.im % 4) +
          ((x.re % 4) * (y.im % 4) + (x.im % 4) * (y.re % 4))) % 4 := by
      simp [Int.add_emod, Int.sub_emod, Int.mul_emod]
    have hx4' : (x.re % 4 + x.im % 4) % 4 = 1 := by rwa [← Int.add_emod]
    have hy4' : (y.re % 4 + y.im % 4) % 4 = 1 := by rwa [← Int.add_emod]
    rw [h1]
    rcases hx_mod with h1 | h1 <;> rcases hxi_mod with h2 | h2 <;>
    rcases hy_mod with h3 | h3 <;> rcases hyi_mod with h4 | h4 <;>
    (rw [h1, h2] at hx4'; rw [h3, h4] at hy4'; rw [h1, h2, h3, h4]; omega)

lemma isPrimary_star {w : GaussianInt} (hw : IsPrimary w) : IsPrimary (star w) := by
  rcases hw with ⟨hr, hi, h4⟩
  refine ⟨hr, ?_, ?_⟩
  · change (-w.im) % 2 = 0
    omega
  · change (w.re + (-w.im)) % 4 = 1
    omega

/-- Conjugation preserves divisibility in `Z[i]`. -/
lemma gstar_dvd {x y : GaussianInt} (h : x ∣ y) : star x ∣ star y := by
  rcases h with ⟨q, rfl⟩
  exact ⟨star q, by rw [star_mul, mul_comm]⟩

/-- Units in `Z[i]` are exactly `1, -1, i, -i`. -/
lemma gaussian_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = 1 ∨ (u : GaussianInt) = -1 ∨
    (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hn : (u : GaussianInt).norm = 1 := by
    have hmul : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul]
      have : (u : GaussianInt) * ((u⁻¹ : GaussianIntˣ) : GaussianInt) = 1 := by
        exact_mod_cast Units.mul_inv u
      rw [this]
      decide
    have h0 : 0 ≤ (u : GaussianInt).norm := gnorm_nonneg _
    exact Int.eq_one_of_mul_eq_one_right h0 hmul
  rw [gnorm_eq] at hn
  set a := (u : GaussianInt).re
  set b := (u : GaussianInt).im
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
    have hsq : a ^ 2 ≤ 1 := by nlinarith
    have hlo : -1 ≤ a := by nlinarith
    have hhi : a ≤ 1 := by nlinarith
    omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have hsq : b ^ 2 ≤ 1 := by nlinarith
    have hlo : -1 ≤ b := by nlinarith
    have hhi : b ≤ 1 := by nlinarith
    omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exfalso; nlinarith
  · right; left; ext <;> simp [a, b, ha, hb]
  · exfalso; nlinarith
  · right; right; right; ext <;> simp [a, b, ha, hb]
  · exfalso; nlinarith
  · right; right; left; ext <;> simp [a, b, ha, hb]
  · exfalso; nlinarith
  · left; ext <;> simp [a, b, ha, hb]
  · exfalso; nlinarith

/-- Two associated primary Gaussian integers are equal. -/
theorem eq_of_associated_primary {w₁ w₂ : GaussianInt}
    (h1 : IsPrimary w₁) (h2 : IsPrimary w₂) (hass : Associated w₁ w₂) :
    w₁ = w₂ := by
  rcases hass with ⟨u, hu⟩
  rcases gaussian_unit_cases u with h | h | h | h
  · rw [h, mul_one] at hu; exact hu
  · exfalso
    rw [h, mul_neg_one] at hu
    rcases h1 with ⟨hr1, hi1, h41⟩
    rcases h2 with ⟨hr2, hi2, h42⟩
    have hre : w₂.re = -w₁.re := by rw [← hu]; rfl
    have him : w₂.im = -w₁.im := by rw [← hu]; rfl
    omega
  · exfalso
    rw [h] at hu
    rcases h1 with ⟨hr1, hi1, _⟩
    rcases h2 with ⟨hr2, hi2, _⟩
    have hre : w₂.re = -w₁.im := by
      rw [← hu, gmul_re]; ring
    omega
  · exfalso
    rw [h] at hu
    rcases h1 with ⟨hr1, hi1, _⟩
    rcases h2 with ⟨hr2, hi2, _⟩
    have hre : w₂.re = w₁.im := by
      rw [← hu, gmul_re]; ring
    omega

/-- Every Gaussian integer of odd norm has a unique primary associate. -/
theorem exists_unique_primary_associate {w : GaussianInt} (hodd : Odd w.norm) :
    ∃! w₀ : GaussianInt, Associated w w₀ ∧ IsPrimary w₀ := by
  have hnorm_mod : w.norm % 2 = 1 := Int.odd_iff.mp hodd
  rw [gnorm_eq] at hnorm_mod
  have hpar : (w.re % 2 = 1 ∧ w.im % 2 = 0) ∨ (w.re % 2 = 0 ∧ w.im % 2 = 1) := by
    have h1 : w.re % 2 = 0 ∨ w.re % 2 = 1 := by omega
    have h2 : w.im % 2 = 0 ∨ w.im % 2 = 1 := by omega
    have hsq : (w.re ^ 2 + w.im ^ 2) % 2 = ((w.re % 2) ^ 2 + (w.im % 2) ^ 2) % 2 := by
      rw [sq, sq, sq, sq, Int.add_emod, Int.mul_emod w.re, Int.mul_emod w.im, ← Int.add_emod]
    rw [hsq] at hnorm_mod
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (rw [h1, h2] at hnorm_mod; omega)
  have hex : ∃ w₀ : GaussianInt, Associated w w₀ ∧ IsPrimary w₀ := by
    rcases hpar with ⟨hr, hi⟩ | ⟨hr, hi⟩
    · by_cases h4 : (w.re + w.im) % 4 = 1
      · exact ⟨w, Associated.refl w, hr, hi, h4⟩
      · refine ⟨-w, ⟨-1, by simp⟩, ?_, ?_, ?_⟩
        · change (-w.re) % 2 = 1; omega
        · change (-w.im) % 2 = 0; omega
        · change (-w.re + -w.im) % 4 = 1; omega
    · let ui : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> decide, by ext <;> decide⟩
      let w1 : GaussianInt := w * (ui : GaussianInt)
      have hw1_re : w1.re = -w.im := by dsimp [w1, ui]; ring
      have hw1_im : w1.im = w.re := by dsimp [w1, ui]; ring
      by_cases h4 : (w1.re + w1.im) % 4 = 1
      · exact ⟨w1, ⟨ui, rfl⟩, by omega, by omega, h4⟩
      · refine ⟨-w1, ⟨-ui, by simp [w1]⟩, ?_, ?_, ?_⟩
        · change (-w1.re) % 2 = 1; omega
        · change (-w1.im) % 2 = 0; omega
        · change (-w1.re + -w1.im) % 4 = 1; omega
  rcases hex with ⟨w₀, hass, hprim⟩
  refine ⟨w₀, ⟨hass, hprim⟩, ?_⟩
  rintro w₁ ⟨hass₁, hprim₁⟩
  exact eq_of_associated_primary hprim₁ hprim (hass₁.symm.trans hass)

/-- A primitive Gaussian integer `α` is coprime to its conjugate `star α` when `α.norm` is odd. -/
lemma isRelPrime_star_of_primitive_odd {α : GaussianInt}
    (hprim : IsPrimitive α) (hodd : Odd α.norm) :
    IsRelPrime α (star α) := by
  intro d hd1 hd2
  -- d divides both α + star α = 2 * α.re and (α - star α) * (-i) = 2 * α.im
  have hsum : d ∣ (2 * α.re : GaussianInt) := by
    have h1 : d ∣ α + star α := dvd_add hd1 hd2
    have heq : α + star α = (2 * α.re : GaussianInt) := by
      ext
      · simp; ring
      · simp
    rwa [heq] at h1
  have hdiff : d ∣ (2 * α.im : GaussianInt) := by
    have h1 : d ∣ (α - star α) * ⟨0, -1⟩ := dvd_mul_of_dvd_left (dvd_sub hd1 hd2) ⟨0, -1⟩
    have heq : (α - star α) * ⟨0, -1⟩ = (2 * α.im : GaussianInt) := by
      ext
      · simp; ring
      · simp
    rwa [heq] at h1
  -- Since gcd(α.re, α.im) = 1, Bezout gives d | 2
  have h2 : d ∣ (2 : GaussianInt) := by
    have hbez := Int.gcd_eq_gcd_ab α.re α.im
    have h1 : (Int.gcd α.re α.im : ℤ) = 1 := by exact_mod_cast hprim
    rw [h1] at hbez
    have hcomb : (2 : GaussianInt) =
        (2 * α.re : GaussianInt) * (Int.gcdA α.re α.im : GaussianInt) +
        (2 * α.im : GaussianInt) * (Int.gcdB α.re α.im : GaussianInt) := by
      have hz : (2 : ℤ) = 2 * α.re * Int.gcdA α.re α.im + 2 * α.im * Int.gcdB α.re α.im := by
        linarith
      exact_mod_cast hz
    rw [hcomb]
    exact dvd_add (dvd_mul_of_dvd_left hsum _) (dvd_mul_of_dvd_left hdiff _)
  -- Norm of d divides both norm(2) = 4 and norm(α) (odd), hence norm(d) = 1
  have hnd_dvd4 : d.norm ∣ 4 := by
    rcases h2 with ⟨q, hq⟩
    have hn : (2 : GaussianInt).norm = d.norm * q.norm := by
      rw [hq, Zsqrtd.norm_mul]
    have h2n : (2 : GaussianInt).norm = 4 := by
      rw [gnorm_eq]; norm_num
    exact ⟨q.norm, by linarith⟩
  have hnd_dvd_a : d.norm ∣ α.norm := by
    rcases hd1 with ⟨q, hq⟩
    exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
  have hnd0 : 0 ≤ d.norm := gnorm_nonneg d
  have hnd1 : d.norm = 1 := by
    have hle4 : d.norm ≤ 4 := Int.le_of_dvd (by decide) hnd_dvd4
    have hpos : 0 < d.norm := by
      by_contra h
      have h0 : d.norm = 0 := by omega
      rw [h0] at hnd_dvd4
      rcases hnd_dvd4 with ⟨k, hk⟩
      omega
    have hodd_d : Odd d.norm := by
      rcases hnd_dvd_a with ⟨k, hk⟩
      by_contra hev
      rw [Int.not_odd_iff_even] at hev
      rcases hev with ⟨r, hr⟩
      have : Even α.norm := ⟨r * k, by rw [hk, hr]; ring⟩
      exact (Int.not_even_iff_odd.mpr hodd) this
    have hcases : d.norm = 1 ∨ d.norm = 3 := by
      rcases hodd_d with ⟨r, hr⟩
      omega
    rcases hcases with h1 | h3
    · exact h1
    · exfalso
      rw [h3] at hnd_dvd4
      rcases hnd_dvd4 with ⟨k, hk⟩
      omega
  exact isUnit_iff_dvd_one.mpr ⟨star d, by rw [mul_star_eq_norm, hnd1]; rfl⟩

/-- Canonical Gaussian factorization: if `α` is primitive of odd norm and `d | α.norm` with `d >= 1`,
there exists a unique primary `w` dividing `α` with `w.norm = d`. -/
theorem exists_unique_primary_dvd_of_dvd_norm {α : GaussianInt}
    (hprim : IsPrimitive α) (hodd : Odd α.norm) {d : ℕ} (hd : 1 ≤ d) (hdvd : (d : ℤ) ∣ α.norm) :
    ∃! w : GaussianInt, IsPrimary w ∧ w ∣ α ∧ w.norm = (d : ℤ) := by
  have hd_odd : Odd (d : ℤ) := by
    rcases hdvd with ⟨k, hk⟩
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    rcases hev with ⟨r, hr⟩
    have : Even α.norm := ⟨r * k, by rw [hk, hr]; ring⟩
    exact (Int.not_even_iff_odd.mpr hodd) this
  -- Let g = gcd(α, d) in Z[i]; then g | α and g | d
  set g : GaussianInt := EuclideanDomain.gcd α (d : GaussianInt)
  have hg_dvd_a : g ∣ α := EuclideanDomain.gcd_dvd_left α (d : GaussianInt)
  have hg_dvd_d : g ∣ (d : GaussianInt) := EuclideanDomain.gcd_dvd_right α (d : GaussianInt)
  -- Also d | α * star α, and since gcd(α, star α) = 1, d = (d / g) * g where (d / g) | star α
  have hd_dvd_prod : (d : GaussianInt) ∣ α * star α := by
    rw [mul_star_eq_norm]
    rcases hdvd with ⟨k, hk⟩
    exact ⟨(k : GaussianInt), by exact_mod_cast hk⟩
  -- Hence (d : GaussianInt) | g * star g, while g | d and star g | d
  have hstar_g_dvd_star_a : star g ∣ star α := gstar_dvd hg_dvd_a
  have hstar_g_dvd_d : star g ∣ (d : GaussianInt) := by
    have h1 : star g ∣ star (d : GaussianInt) := gstar_dvd hg_dvd_d
    have hsd : star (d : GaussianInt) = (d : GaussianInt) := by ext <;> simp
    rwa [hsd] at h1
  have hrel_g : IsRelPrime g (star g) := by
    intro u hu1 hu2
    exact isRelPrime_star_of_primitive_odd hprim hodd (dvd_trans hu1 hg_dvd_a)
      (dvd_trans hu2 hstar_g_dvd_star_a)
  have hgg_dvd_d : g * star g ∣ (d : GaussianInt) :=
    hrel_g.mul_dvd hg_dvd_d hstar_g_dvd_d
  have hd_dvd_gg : (d : GaussianInt) ∣ g * star g := by
    rcases hg_dvd_d with ⟨q, hq⟩
    have hq_dvd_star : q ∣ star α := by
      have hg0 : g ≠ 0 := by
        intro hg0
        rw [hg0, zero_mul] at hq
        have : (d : ℤ) = 0 := by
          have := congrArg Zsqrtd.re hq
          simpa using this
        omega
      have h1 : g * q ∣ α * star α := hq ▸ hd_dvd_prod
      rcases hg_dvd_a with ⟨r, hr⟩
      have h2 : q ∣ r * star α := by
        have h1' : g * q ∣ g * (r * star α) := by
          calc
            g * q ∣ α * star α := h1
            _ = (g * r) * star α := by rw [hr]
            _ = g * (r * star α) := mul_assoc g r (star α)
        exact (mul_dvd_mul_iff_left hg0).mp h1'
      have hrel_qr : IsRelPrime q r := by
        intro u hu1 hu2
        have hgu_dvd_a : g * u ∣ α := hr ▸ mul_dvd_mul_left g hu2
        have hgu_dvd_d : g * u ∣ (d : GaussianInt) := hq ▸ mul_dvd_mul_left g hu1
        have hgu_dvd_g : g * u ∣ g := EuclideanDomain.dvd_gcd hgu_dvd_a hgu_dvd_d
        rcases hgu_dvd_g with ⟨v, hv⟩
        have huv : u * v = 1 := by
          have : g * (u * v) = g * 1 := by
            calc
              g * (u * v) = (g * u) * v := (mul_assoc g u v).symm
              _ = g := hv.symm
              _ = g * 1 := (mul_one g).symm
          exact mul_left_cancel₀ hg0 this
        exact isUnit_iff_exists_inv.mpr ⟨v, huv⟩
      exact hrel_qr.dvd_of_dvd_mul_left h2
    have hq_dvd_star_g : q ∣ star g := by
      have hsq_dvd_a : star q ∣ α := by
        have h1 := gstar_dvd hq_dvd_star
        simpa using h1
      have hsq_dvd_d : star q ∣ (d : GaussianInt) := by
        have h1 : q ∣ (d : GaussianInt) := ⟨g, by rw [mul_comm]; exact hq⟩
        have h2 := gstar_dvd h1
        have hsd : star (d : GaussianInt) = (d : GaussianInt) := by ext <;> simp
        rwa [hsd] at h2
      have hsq_dvd_g : star q ∣ g := EuclideanDomain.dvd_gcd hsq_dvd_a hsq_dvd_d
      have h1 := gstar_dvd hsq_dvd_g
      simpa using h1
    rw [hq]
    exact mul_dvd_mul_left g hq_dvd_star_g
  have hgnorm : g.norm = (d : ℤ) := by
    rw [mul_star_eq_norm] at hgg_dvd_d hd_dvd_gg
    have h1 : g.norm ∣ (d : ℤ) := by
      rcases hgg_dvd_d with ⟨q, hq⟩
      have hre := congrArg Zsqrtd.re hq
      exact ⟨q.re, by simpa using hre⟩
    have h2 : (d : ℤ) ∣ g.norm := by
      rcases hd_dvd_gg with ⟨q, hq⟩
      have hre := congrArg Zsqrtd.re hq
      exact ⟨q.re, by simpa using hre⟩
    have hge0 : 0 ≤ g.norm := gnorm_nonneg g
    have hd0 : (0 : ℤ) ≤ (d : ℤ) := by omega
    exact Int.dvd_antisymm hge0 hd0 h1 h2
  rcases exists_unique_primary_associate (hgnorm.symm ▸ hd_odd) with ⟨w, ⟨hass, hprim_w⟩, _⟩
  have hw_dvd_a : w ∣ α := (hass.dvd_iff_dvd_left).mp hg_dvd_a
  have hw_norm : w.norm = (d : ℤ) := by
    rcases hass with ⟨u, hu⟩
    rw [← hu, Zsqrtd.norm_mul, hgnorm]
    have hun : (u : GaussianInt).norm = 1 := by
      rcases gaussian_unit_cases u with h | h | h | h <;> rw [h, gnorm_eq] <;> norm_num
    rw [hun, mul_one]
  refine ⟨w, ⟨hprim_w, hw_dvd_a, hw_norm⟩, ?_⟩
  rintro w' ⟨hprim_w', hw'_dvd_a, hw'_norm⟩
  -- Show w' is associated to g, hence equals w
  have hw'_dvd_d : w' ∣ (d : GaussianInt) := by
    refine ⟨star w', ?_⟩
    rw [mul_star_eq_norm, hw'_norm]
    rfl
  have hw'_dvd_g : w' ∣ g := EuclideanDomain.dvd_gcd hw'_dvd_a hw'_dvd_d
  rcases hw'_dvd_g with ⟨q, hq⟩
  have hqn : q.norm = 1 := by
    have h1 : g.norm = w'.norm * q.norm := by rw [hq, Zsqrtd.norm_mul]
    rw [hgnorm, hw'_norm] at h1
    have hdpos : (0 : ℤ) < (d : ℤ) := by omega
    nlinarith
  have hqu : IsUnit q := isUnit_iff_dvd_one.mpr ⟨star q, by rw [mul_star_eq_norm, hqn]; rfl⟩
  have hass' : Associated w' g := ⟨hqu.unit, by simpa using hq.symm⟩
  exact eq_of_associated_primary hprim_w' hprim_w (hass'.trans hass)

/-- Convenience corollary for `a^2 + b^4`: when `gcd(a, b) = 1`, `Odd (a^2 + b^4)`, and `d | (a^2 + b^4)`,
there is a unique primary `w` with `w.norm = d` and `w | (a + i b^2)`. -/
theorem gaussian_factorization_of_a2_plus_b4 {a b d : ℕ}
    (hcop : Nat.Coprime a b) (hodd : Odd (a ^ 2 + b ^ 4))
    (hd : 1 ≤ d) (hdvd : d ∣ a ^ 2 + b ^ 4) :
    ∃! w : GaussianInt, IsPrimary w ∧ w ∣ (⟨(a : ℤ), (b : ℤ) ^ 2⟩ : GaussianInt) ∧
      w.norm = (d : ℤ) := by
  let α : GaussianInt := ⟨(a : ℤ), (b : ℤ) ^ 2⟩
  have hprim : IsPrimitive α := by
    unfold IsPrimitive
    dsimp [α]
    have h1 : Nat.Coprime a (b ^ 2) := hcop.pow_right 2
    have h2 : Int.gcd (a : ℤ) ((b ^ 2 : ℕ) : ℤ) = Nat.gcd a (b ^ 2) := Int.gcd_natCast_natCast a (b ^ 2)
    simpa [Nat.coprime_iff_gcd_eq_one.mp h1] using h2
  have hnorm : α.norm = ((a ^ 2 + b ^ 4 : ℕ) : ℤ) := by
    rw [gnorm_eq]
    dsimp [α]
    norm_cast
    ring
  have hoddZ : Odd α.norm := by
    rw [hnorm]
    exact_mod_cast hodd
  have hdvdZ : (d : ℤ) ∣ α.norm := by
    rw [hnorm]
    exact_mod_cast hdvd
  exact exists_unique_primary_dvd_of_dvd_norm hprim hoddZ hd hdvdZ

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

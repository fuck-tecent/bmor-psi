import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SpinReciprocityHBLi
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIModelMain

/-!
# Gaussian Quadratic Symbol and FI Lemma 2 (Pod 4)
Provides `gQuad` (completely multiplicative, exact Gaussian QR, mod-8 values) and
`gSpin_mul_eq_spinSign` (Friedlander-Iwaniec 1998 Lemma 2).
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open GaussianChen (gnorm gnorm_dvd_of_dvd gnorm_natCast gnorm_pos_iff gnorm_prime_ge_two)

lemma gstar_dvd {x y : GaussianInt} (h : x ∣ y) : star x ∣ star y := by
  rcases h with ⟨k, rfl⟩
  exact ⟨star k, by rw [star_mul, mul_comm]⟩

private lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ z.norm :=
  GaussianChen.gnorm_nonneg_int z

private lemma gaussian_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = 1 ∨ (u : GaussianInt) = -1 ∨
    (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have h1 : (u : GaussianInt).norm = 1 := by
    have hmul : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv]; rfl
    have hnn1 := gnorm_nonneg (u : GaussianInt)
    have hnn2 := gnorm_nonneg ((u⁻¹ : GaussianIntˣ) : GaussianInt)
    have hpos2 : 1 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
      by_contra hlt; have h0 : ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 0 := by omega
      rw [h0, mul_zero] at hmul; norm_num at hmul
    nlinarith
  rw [gnorm_eq] at h1
  have hr_le : (u : GaussianInt).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u : GaussianInt).im]
  have hr_abs : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have hi_le : (u : GaussianInt).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u : GaussianInt).re]
  have hi_abs : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have hr : (u : GaussianInt).re = 1 ∨ (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 := by omega
  rcases hr with hr1 | hr2 | hr3
  · have hi0 : (u : GaussianInt).im = 0 := by nlinarith
    left; ext <;> simp [hr1, hi0]
  · have hi0 : (u : GaussianInt).im = 0 := by nlinarith
    right; left; ext <;> simp [hr2, hi0]
  · have hi : (u : GaussianInt).im = 1 ∨ (u : GaussianInt).im = -1 := by
      have : (u : GaussianInt).im ≠ 0 := by intro h0; rw [hr3, h0] at h1; norm_num at h1
      omega
    rcases hi with hi1 | hi2
    · right; right; left; ext <;> simp [hr3, hi1]
    · right; right; right; ext <;> simp [hr3, hi2]

lemma isRelPrime_star_of_primitive_odd {α : GaussianInt}
    (hprim : IsPrimitive α) (hodd : Odd α.norm) :
    IsRelPrime α (star α) := by
  intro d hd1 hd2
  have hsum : d ∣ (2 * α.re : GaussianInt) := by
    have h1 : d ∣ α + star α := dvd_add hd1 hd2
    have heq : α + star α = (2 * α.re : GaussianInt) := by ext; (simp; ring); simp
    rwa [heq] at h1
  have hdiff : d ∣ (2 * α.im : GaussianInt) := by
    have h1 : d ∣ (α - star α) * ⟨0, -1⟩ := dvd_mul_of_dvd_left (dvd_sub hd1 hd2) ⟨0, -1⟩
    have heq : (α - star α) * ⟨0, -1⟩ = (2 * α.im : GaussianInt) := by ext; (simp; ring); simp
    rwa [heq] at h1
  have h2 : d ∣ (2 : GaussianInt) := by
    have hbez := Int.gcd_eq_gcd_ab α.re α.im
    have h1 : (Int.gcd α.re α.im : ℤ) = 1 := by exact_mod_cast hprim
    rw [h1] at hbez
    have hlin : (2 : GaussianInt) =
        (2 * α.re : GaussianInt) * (Int.gcdA α.re α.im : GaussianInt) +
        (2 * α.im : GaussianInt) * (Int.gcdB α.re α.im : GaussianInt) := by
      ext
      · change (2 : ℤ) = _
        simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
          Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, mul_zero]
        norm_num
        linarith
      · simp
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_left hsum _) (dvd_mul_of_dvd_left hdiff _)
  have hd_norm_dvd : d.norm ∣ (2 : GaussianInt).norm := by
    rcases h2 with ⟨q, hq⟩; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
  have hd_norm_dvd_a : d.norm ∣ α.norm := by
    rcases hd1 with ⟨q, hq⟩; exact ⟨q.norm, by rw [hq, Zsqrtd.norm_mul]⟩
  have h2n : (2 : GaussianInt).norm = 4 := by rw [gnorm_eq]; norm_num
  rw [h2n] at hd_norm_dvd
  have hd_nn : 0 ≤ d.norm := gnorm_nonneg d
  have hd_odd : Odd d.norm := by
    rcases hd_norm_dvd_a with ⟨k, hk⟩
    rcases hodd with ⟨m, hm⟩
    by_contra he
    have hev : Even d.norm := Int.not_odd_iff_even.mp he
    rcases hev with ⟨t, ht⟩
    have : α.norm = 2 * (t * k) := by rw [hk, ht]; ring
    omega
  have hd_eq1 : d.norm = 1 := by
    rcases hd_norm_dvd with ⟨k, hk⟩
    rcases hd_odd with ⟨t, ht⟩
    have hle : d.norm ≤ 4 := Int.le_of_dvd (by norm_num) ⟨k, hk⟩
    have h13 : d.norm = 1 ∨ d.norm = 3 := by omega
    rcases h13 with h | h
    · exact h
    · rw [h] at hk; omega
  exact isUnit_iff_dvd_one.mpr ⟨star d, by rw [mul_star_eq_norm, hd_eq1]; rfl⟩

/-! ### Section 1: Gaussian Quadratic Residue Symbol `gQuad` -/

/-- Primitive part of a Gaussian integer `b`: divides both coordinates by `Int.gcd b.re b.im`. -/
def gPrimPart (b : GaussianInt) : GaussianInt :=
  let g : ℕ := Int.gcd b.re b.im
  ⟨b.re / (g : ℤ), b.im / (g : ℤ)⟩

/-- Exact Gaussian quadratic residue symbol `(a / b)_{ℤ[i]}` for odd-norm primary `b`:
factoring `b = g * gPrimPart b`, sets
`gQuad a b = jacobiSym a.norm g * jacobiSym (a * star (gPrimPart b)).re (gPrimPart b).norm.natAbs`. -/
def gQuad (a b : GaussianInt) : ℤ :=
  jacobiSym a.norm (Int.gcd b.re b.im) *
    jacobiSym (a * star (gPrimPart b)).re (gPrimPart b).norm.natAbs

private lemma gstar_re (z : GaussianInt) : (star z).re = z.re := rfl
private lemma gstar_im (z : GaussianInt) : (star z).im = -z.im := rfl

private lemma odd_natAbs_of_emod2 {z : ℤ} (hz : z % 2 = 1) : Odd z.natAbs := by
  have h1 : (z.natAbs : ℤ) % 2 = 1 := by
    rcases le_total 0 z with h | h
    · rw [Int.natAbs_of_nonneg h]; exact hz
    · have : (z.natAbs : ℤ) = -z := by linarith [Int.ofNat_natAbs_of_nonpos h]
      omega
  exact Nat.odd_iff.mpr (by exact_mod_cast h1)

private lemma odd_norm_natAbs_of_odd {b : GaussianInt} (hb : Odd b.norm) : Odd b.norm.natAbs := by
  have hnn : 0 ≤ b.norm := gnorm_nonneg b
  have hcast : (b.norm.natAbs : ℤ) = b.norm := Int.natAbs_of_nonneg hnn
  rcases hb with ⟨k, hk⟩
  exact ⟨b.norm.natAbs / 2, by omega⟩

private lemma jacobiSym_sq_left_eq_one {a : ℤ} {b : ℕ} (h : Int.gcd a b = 1) :
    jacobiSym (a ^ 2) b = 1 := by
  rw [sq, jacobiSym.mul_left, ← sq, jacobiSym.sq_one h]

private lemma neZero_of_odd {n : ℕ} (hn : Odd n) : NeZero n :=
  ⟨by rcases hn with ⟨t, ht⟩; omega⟩

lemma gPrimPart_spec (b : GaussianInt) :
    ((Int.gcd b.re b.im : ℕ) : GaussianInt) * gPrimPart b = b := by
  by_cases hg : Int.gcd b.re b.im = 0
  · have hre : b.re = 0 := (Int.gcd_eq_zero_iff.mp hg).1
    have him : b.im = 0 := (Int.gcd_eq_zero_iff.mp hg).2
    ext <;> simp [gPrimPart, hre, him]
  · have hd1 : (Int.gcd b.re b.im : ℤ) ∣ b.re := Int.gcd_dvd_left b.re b.im
    have hd2 : (Int.gcd b.re b.im : ℤ) ∣ b.im := Int.gcd_dvd_right b.re b.im
    ext
    · rw [gmul_re]; simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, sub_zero, gPrimPart]
      exact Int.mul_ediv_cancel' hd1
    · rw [gmul_im]; simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero, gPrimPart]
      exact Int.mul_ediv_cancel' hd2

lemma gPrimPart_isPrimitive {b : GaussianInt} (hb : b ≠ 0) : IsPrimitive (gPrimPart b) := by
  have hg_pos : 0 < Int.gcd b.re b.im := by
    by_contra h0
    have hge : Int.gcd b.re b.im = 0 := by omega
    have h1 := Int.gcd_eq_zero_iff.mp hge
    exact hb (Zsqrtd.ext h1.1 h1.2)
  set g := Int.gcd b.re b.im
  rcases Int.gcd_dvd_left b.re b.im with ⟨x, hx⟩
  rcases Int.gcd_dvd_right b.re b.im with ⟨y, hy⟩
  have hgx : b.re / (g : ℤ) = x := by
    rw [hx]; exact Int.mul_ediv_cancel_left x (by exact_mod_cast hg_pos.ne')
  have hgy : b.im / (g : ℤ) = y := by
    rw [hy]; exact Int.mul_ediv_cancel_left y (by exact_mod_cast hg_pos.ne')
  unfold IsPrimitive gPrimPart
  dsimp only
  rw [show Int.gcd b.re b.im = g from rfl, hgx, hgy]
  have hmul : g = g * Int.gcd x y := by
    have h1 : Int.gcd ((g : ℤ) * x) ((g : ℤ) * y) = g * Int.gcd x y := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rwa [← hx, ← hy] at h1
  exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)

lemma gnorm_eq_gcd_sq_mul_primPart (b : GaussianInt) :
    b.norm = ((Int.gcd b.re b.im : ℤ) ^ 2) * (gPrimPart b).norm := by
  have h := congrArg Zsqrtd.norm (gPrimPart_spec b)
  rw [Zsqrtd.norm_mul] at h
  have hgn : ((Int.gcd b.re b.im : ℕ) : GaussianInt).norm = (Int.gcd b.re b.im : ℤ) ^ 2 := by
    rw [gnorm_eq]; simp [sq]
  rw [hgn] at h
  exact h.symm

lemma ne_zero_of_odd_norm {b : GaussianInt} (hb : Odd b.norm) : b ≠ 0 := by
  intro h0; subst h0; simp [gnorm_eq] at hb

lemma odd_gcd_and_primPart_of_odd_norm {b : GaussianInt} (hb : Odd b.norm) :
    Odd (Int.gcd b.re b.im) ∧ Odd (gPrimPart b).norm ∧ Odd (gPrimPart b).norm.natAbs := by
  have hfac := gnorm_eq_gcd_sq_mul_primPart b
  have h1 : Odd ((Int.gcd b.re b.im : ℤ) ^ 2) ∧ Odd (gPrimPart b).norm := by
    rw [hfac] at hb; exact Int.odd_mul.mp hb
  have hg_odd : Odd (Int.gcd b.re b.im) := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨t, ht⟩
    have : Even ((Int.gcd b.re b.im : ℤ) ^ 2) := ⟨2 * (t : ℤ) ^ 2, by rw [ht]; push_cast; ring⟩
    exact (Int.not_even_iff_odd.mpr h1.1) this
  have hna_odd : Odd (gPrimPart b).norm.natAbs := by
    have hnn : 0 ≤ (gPrimPart b).norm := gnorm_nonneg _
    have hcast : ((gPrimPart b).norm.natAbs : ℤ) = (gPrimPart b).norm := Int.natAbs_of_nonneg hnn
    rcases h1.2 with ⟨k, hk⟩
    exact ⟨(gPrimPart b).norm.natAbs / 2, by omega⟩
  exact ⟨hg_odd, h1.2, hna_odd⟩

lemma odd_re_even_im_primPart_of_isPrimary {b : GaussianInt} (hb : IsPrimary b) :
    (gPrimPart b).re % 2 = 1 ∧ (gPrimPart b).im % 2 = 0 := by
  have hodd := odd_norm_of_isPrimary hb
  have hg_odd := (odd_gcd_and_primPart_of_odd_norm hodd).1
  have hspec := gPrimPart_spec b
  have hre : (Int.gcd b.re b.im : ℤ) * (gPrimPart b).re = b.re := by
    have h := congrArg Zsqrtd.re hspec
    simpa [gmul_re] using h
  have him : (Int.gcd b.re b.im : ℤ) * (gPrimPart b).im = b.im := by
    have h := congrArg Zsqrtd.im hspec
    simpa [gmul_im] using h
  have hg2 : (Int.gcd b.re b.im : ℤ) % 2 = 1 := by
    rcases hg_odd with ⟨t, ht⟩; omega
  have hr1 : ((Int.gcd b.re b.im : ℤ) * (gPrimPart b).re) % 2 = 1 := by rw [hre]; exact hb.1
  have hi1 : ((Int.gcd b.re b.im : ℤ) * (gPrimPart b).im) % 2 = 0 := by rw [him]; exact hb.2.1
  rw [Int.mul_emod, hg2, one_mul, Int.emod_emod] at hr1 hi1
  exact ⟨hr1, hi1⟩

lemma gnorm_mod_four_eq_one_of_odd {b : GaussianInt} (hb : Odd b.norm) :
    b.norm.natAbs % 4 = 1 := by
  have hnn : 0 ≤ b.norm := gnorm_nonneg b
  have hcast : (b.norm.natAbs : ℤ) = b.norm := Int.natAbs_of_nonneg hnn
  have hmod : (b.re ^ 2 + b.im ^ 2) % 4 = 1 := by
    have hodd_z : (b.re ^ 2 + b.im ^ 2) % 2 = 1 := by
      rw [← gnorm_eq]; exact Int.odd_iff.mp hb
    have hr : b.re % 4 = 0 ∨ b.re % 4 = 1 ∨ b.re % 4 = 2 ∨ b.re % 4 = 3 := by omega
    have hi : b.im % 4 = 0 ∨ b.im % 4 = 1 ∨ b.im % 4 = 2 ∨ b.im % 4 = 3 := by omega
    have hsq : ∀ t : ℤ, t ^ 2 % 4 = (t % 4) ^ 2 % 4 := fun t => by rw [sq, sq, Int.mul_emod]
    have hadd : (b.re ^ 2 + b.im ^ 2) % 4 = ((b.re % 4) ^ 2 + (b.im % 4) ^ 2) % 4 := by
      rw [Int.add_emod, hsq b.re, hsq b.im, ← Int.add_emod]
    have hadd2 : (b.re ^ 2 + b.im ^ 2) % 2 = ((b.re % 4) ^ 2 + (b.im % 4) ^ 2) % 2 := by
      have : ((b.re ^ 2 + b.im ^ 2) % 4) % 2 = (((b.re % 4) ^ 2 + (b.im % 4) ^ 2) % 4) % 2 :=
        congrArg (· % 2) hadd
      simpa [Int.emod_emod_of_dvd _ (by decide : (2 : ℤ) ∣ 4)] using this
    rw [hadd2] at hodd_z
    rw [hadd]
    rcases hr with hr | hr | hr | hr <;> rcases hi with hi | hi | hi | hi <;>
      (rw [hr, hi] at hodd_z ⊢; omega)
  rw [← gnorm_eq, ← hcast] at hmod
  exact_mod_cast hmod

lemma gQuad_abs_le_one (a b : GaussianInt) : |gQuad a b| ≤ 1 := by
  unfold gQuad
  rw [abs_mul]
  have h1 : |jacobiSym a.norm (Int.gcd b.re b.im)| ≤ 1 := by
    rcases jacobiSym.trichotomy a.norm (Int.gcd b.re b.im) with h | h | h <;> rw [h] <;> norm_num
  have h2 : |jacobiSym (a * star (gPrimPart b)).re (gPrimPart b).norm.natAbs| ≤ 1 := by
    rcases jacobiSym.trichotomy (a * star (gPrimPart b)).re (gPrimPart b).norm.natAbs with h | h | h <;> rw [h] <;> norm_num
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

lemma gQuad_of_primitive (a : GaussianInt) {b : GaussianInt} (hprim : IsPrimitive b) :
    gQuad a b = jacobiSym (a * star b).re b.norm.natAbs := by
  unfold gQuad gPrimPart
  have hg : Int.gcd b.re b.im = 1 := hprim
  simp only [hg, Nat.cast_one, Int.ediv_one, jacobiSym.one_right, one_mul]

lemma gQuad_of_natCast (a : GaussianInt) (m : ℕ) :
    gQuad a (m : GaussianInt) = jacobiSym a.norm m := by
  unfold gQuad gPrimPart
  have hg : Int.gcd (m : GaussianInt).re (m : GaussianInt).im = m := by
    change Int.gcd (m : ℤ) 0 = m; simp
  by_cases hm : m = 0
  · subst hm
    have h0 : (⟨(0 : ℤ) / 0, (0 : ℤ) / 0⟩ : GaussianInt) = 0 := by ext <;> simp
    simp only [Nat.cast_zero, Zsqrtd.re_zero, Zsqrtd.im_zero, Int.gcd_zero_left, Int.natAbs_zero, h0]
    have hn0 : (0 : GaussianInt).norm.natAbs = 0 := by rw [gnorm_eq]; norm_num
    rw [hn0, jacobiSym.zero_right, jacobiSym.zero_right, one_mul]
  · have hbp : (⟨(m : GaussianInt).re / (m : ℤ), (m : GaussianInt).im / (m : ℤ)⟩ : GaussianInt) = 1 := by
      ext
      · change (m : ℤ) / (m : ℤ) = 1; exact Int.ediv_self (by exact_mod_cast hm)
      · change (0 : ℤ) / (m : ℤ) = 0; simp
    simp only [hg]
    rw [hbp]
    have hn1 : (1 : GaussianInt).norm.natAbs = 1 := by rw [gnorm_eq]; norm_num
    rw [hn1, jacobiSym.one_right, mul_one]

lemma gQuad_one_right (a : GaussianInt) : gQuad a 1 = 1 := by
  simpa using gQuad_of_natCast a 1

lemma gQuad_zero_of_one_lt_norm {b : GaussianInt} (hb_odd : Odd b.norm) (hb1 : 1 < b.norm) :
    gQuad 0 b = 0 := by
  unfold gQuad
  have hfac := gnorm_eq_gcd_sq_mul_primPart b
  by_cases hg1 : Int.gcd b.re b.im = 1
  · have hbp_gt1 : 1 < (gPrimPart b).norm.natAbs := by
      rw [hg1] at hfac; have hnn := gnorm_nonneg (gPrimPart b); omega
    have hzero : jacobiSym ((0 : GaussianInt) * star (gPrimPart b)).re (gPrimPart b).norm.natAbs = 0 := by
      rw [zero_mul, Zsqrtd.re_zero]; exact jacobiSym.zero_left hbp_gt1
    rw [hzero, mul_zero]
  · have hg_odd := (odd_gcd_and_primPart_of_odd_norm hb_odd).1
    have hg_gt1 : 1 < Int.gcd b.re b.im := by rcases hg_odd with ⟨t, ht⟩; omega
    have hn0 : (0 : GaussianInt).norm = 0 := by rw [gnorm_eq]; norm_num
    rw [hn0, jacobiSym.zero_left hg_gt1, zero_mul]

/-- Key elementary lemma: for primitive odd-norm `b` with `b.re % 2 = 1`,
`jacobiSym b.re b.norm.natAbs = 1`. -/
lemma jacobiSym_re_norm_eq_one {b : GaussianInt} (hprim : IsPrimitive b)
    (hodd : Odd b.norm) (hre_odd : b.re % 2 = 1) :
    jacobiSym b.re b.norm.natAbs = 1 := by
  have hmod4 : b.norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hodd
  have hnn : 0 ≤ b.norm := gnorm_nonneg b
  have hcast : (b.norm.natAbs : ℤ) = b.norm := Int.natAbs_of_nonneg hnn
  have hna_odd : Odd b.norm.natAbs := ⟨b.norm.natAbs / 2, by omega⟩
  have hre_na_odd : Odd b.re.natAbs := odd_natAbs_of_emod2 hre_odd
  have hsgn : jacobiSym b.re b.norm.natAbs = jacobiSym (b.re.natAbs : ℤ) b.norm.natAbs := by
    rcases le_total 0 b.re with h | h
    · rw [Int.natAbs_of_nonneg h]
    · have heq : b.re = -1 * (b.re.natAbs : ℤ) := by linarith [Int.ofNat_natAbs_of_nonpos h]
      conv_lhs => rw [heq]
      rw [jacobiSym.mul_left, jacobiSym.at_neg_one hna_odd,
        ZMod.χ₄_nat_one_mod_four hmod4, one_mul]
  rw [hsgn, ← jacobiSym.quadratic_reciprocity_one_mod_four hmod4 hre_na_odd, hcast, gnorm_eq]
  have hmod : (b.re ^ 2 + b.im ^ 2) % (b.re.natAbs : ℤ) = (b.im ^ 2) % (b.re.natAbs : ℤ) := by
    rcases Int.natAbs_dvd_self (a := b.re) with ⟨q, hq⟩
    have : b.re ^ 2 + b.im ^ 2 = b.im ^ 2 + (b.re.natAbs : ℤ) * ((b.re.natAbs : ℤ) * q ^ 2) := by
      conv_lhs => rw [hq]
      ring
    rw [this, Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hmod]
  refine jacobiSym_sq_left_eq_one ?_
  have h1 : Int.gcd b.re b.im = 1 := hprim
  rw [Int.gcd_def] at h1 ⊢
  rw [Int.natAbs_natCast, Nat.gcd_comm]
  exact h1

lemma gQuad_one_left {b : GaussianInt} (hb : IsPrimary b) : gQuad 1 b = 1 := by
  have hodd := odd_norm_of_isPrimary hb
  have hne := ne_zero_of_odd_norm hodd
  have hbp_prim := gPrimPart_isPrimitive hne
  have hbp_odd := (odd_gcd_and_primPart_of_odd_norm hodd).2.1
  have hbp_re := (odd_re_even_im_primPart_of_isPrimary hb).1
  unfold gQuad
  have hn1 : (1 : GaussianInt).norm = 1 := by rw [gnorm_eq]; norm_num
  have hre : ((1 : GaussianInt) * star (gPrimPart b)).re = (gPrimPart b).re := by simp
  rw [hn1, jacobiSym.one_left, one_mul, hre]
  exact jacobiSym_re_norm_eq_one hbp_prim hbp_odd hbp_re

/-- Complete multiplicativity of `gQuad` in the first argument (for any odd-norm primary `b`). -/
lemma gQuad_mul_left (a₁ a₂ : GaussianInt) {b : GaussianInt} (hb : IsPrimary b) :
    gQuad (a₁ * a₂) b = gQuad a₁ b * gQuad a₂ b := by
  have hodd := odd_norm_of_isPrimary hb
  have hne := ne_zero_of_odd_norm hodd
  have hbp_prim := gPrimPart_isPrimitive hne
  have hbp_odd := (odd_gcd_and_primPart_of_odd_norm hodd).2.1
  have hbp_re := (odd_re_even_im_primPart_of_isPrimary hb).1
  set bp := gPrimPart b
  have hbp_nn : 0 ≤ bp.norm := gnorm_nonneg bp
  have hbp_cast : (bp.norm.natAbs : ℤ) = bp.norm := Int.natAbs_of_nonneg hbp_nn
  have hmod : (((a₁ * a₂) * star bp).re * bp.re) % (bp.norm.natAbs : ℤ) =
      ((a₁ * star bp).re * (a₂ * star bp).re) % (bp.norm.natAbs : ℤ) := by
    rw [hbp_cast]
    have hid : ((a₁ * a₂) * star bp).re * bp.re =
        (a₁ * star bp).re * (a₂ * star bp).re + bp.norm * (-(a₁.im * a₂.im)) := by
      rw [gnorm_eq, gmul_re, gmul_re, gmul_re, gmul_im, gmul_re]
      simp only [gstar_re, gstar_im]; ring
    rw [hid, Int.add_mul_emod_self_left]
  have hj := jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym_re_norm_eq_one hbp_prim hbp_odd hbp_re, mul_one] at hj
  unfold gQuad
  dsimp only [bp] at hj
  rw [Zsqrtd.norm_mul, jacobiSym.mul_left, hj]
  ring

/-- Periodicity of `gQuad a b` in `a` modulo `b`. -/
lemma gQuad_mod {a₁ a₂ b : GaussianInt} (_hb : Odd b.norm) (hdvd : b ∣ a₁ - a₂) :
    gQuad a₁ b = gQuad a₂ b := by
  rcases hdvd with ⟨q, hq⟩
  have ha1 : a₁ = a₂ + b * q := by linear_combination hq
  set g := Int.gcd b.re b.im
  set bp := gPrimPart b
  have hbp_spec : ((g : ℕ) : GaussianInt) * bp = b := gPrimPart_spec b
  have hmod_g : a₁.norm % (g : ℤ) = a₂.norm % (g : ℤ) := by
    have hgb_re : (g : ℤ) ∣ b.re := Int.gcd_dvd_left b.re b.im
    have hgb_im : (g : ℤ) ∣ b.im := Int.gcd_dvd_right b.re b.im
    rcases hgb_re with ⟨xr, hxr⟩
    rcases hgb_im with ⟨xi, hxi⟩
    have hdiff_re : a₁.re = a₂.re + (g : ℤ) * (xr * q.re - xi * q.im) := by
      rw [ha1, Zsqrtd.re_add, gmul_re, hxr, hxi]; ring
    have hdiff_im : a₁.im = a₂.im + (g : ℤ) * (xr * q.im + xi * q.re) := by
      rw [ha1, Zsqrtd.im_add, gmul_im, hxr, hxi]; ring
    rw [gnorm_eq, gnorm_eq, hdiff_re, hdiff_im]
    set dr := xr * q.re - xi * q.im
    set di := xr * q.im + xi * q.re
    have hexp : (a₂.re + (g : ℤ) * dr) ^ 2 + (a₂.im + (g : ℤ) * di) ^ 2 =
        (a₂.re ^ 2 + a₂.im ^ 2) + (g : ℤ) * (2 * a₂.re * dr + 2 * a₂.im * di + (g : ℤ) * (dr ^ 2 + di ^ 2)) := by ring
    rw [hexp, Int.add_mul_emod_self_left]
  have hmod_bp : (a₁ * star bp).re % (bp.norm.natAbs : ℤ) = (a₂ * star bp).re % (bp.norm.natAbs : ℤ) := by
    have hbp_nn : 0 ≤ bp.norm := gnorm_nonneg bp
    rw [Int.natAbs_of_nonneg hbp_nn, ha1, add_mul, Zsqrtd.re_add]
    have hbmul : b * q * star bp = (bp.norm : GaussianInt) * (((g : ℕ) : GaussianInt) * q) := by
      rw [← hbp_spec]
      calc ((g : ℕ) : GaussianInt) * bp * q * star bp
          = (bp * star bp) * (((g : ℕ) : GaussianInt) * q) := by ring
        _ = (bp.norm : GaussianInt) * (((g : ℕ) : GaussianInt) * q) := by rw [mul_star_eq_norm]
    rw [hbmul]
    have hre_mul : ((bp.norm : GaussianInt) * (((g : ℕ) : GaussianInt) * q)).re =
        bp.norm * (((g : ℕ) : GaussianInt) * q).re := by
      rw [gmul_re]; simp
    rw [hre_mul, Int.add_mul_emod_self_left]
  unfold gQuad
  dsimp only [g, bp] at hmod_g hmod_bp
  rw [jacobiSym.mod_left' hmod_g, jacobiSym.mod_left' hmod_bp]

/-- Helper: if `p` is an odd prime dividing both `c = (a * star b).re` and `b.norm`
where `a, b` are primitive, then `p ∣ a.norm`. -/
private lemma prime_dvd_norm_left_of_dvd_mul_star_re {a b : GaussianInt}
    (_ha : IsPrimitive a) (hb : IsPrimitive b) {p : ℕ} (hp : p.Prime)
    (hc : (p : ℤ) ∣ (a * star b).re) (hbn : (p : ℤ) ∣ b.norm) : (p : ℤ) ∣ a.norm := by
  have hnorm_prod : (a * star b).re ^ 2 + (a * star b).im ^ 2 = a.norm * b.norm := by
    rw [← gnorm_eq, Zsqrtd.norm_mul, norm_star_eq]
  have hd_sq : (p : ℤ) ∣ (a * star b).im ^ 2 := by
    rcases hc with ⟨x, hx⟩
    rcases hbn with ⟨y, hy⟩
    refine ⟨a.norm * y - (p : ℤ) * x ^ 2, ?_⟩
    linear_combination hnorm_prod - (a * star b).re * hx - (p : ℤ) * x * hx + a.norm * hy
  have hd : (p : ℤ) ∣ (a * star b).im := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hpZ.dvd_of_dvd_pow hd_sq
  have h1 : (p : ℤ) ∣ a.norm * b.re := by
    have hid : a.norm * b.re = a.re * (a * star b).re + a.im * (a * star b).im := by
      rw [gnorm_eq, gmul_re, gmul_im]; simp only [gstar_re, gstar_im]; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _)
  have h2 : (p : ℤ) ∣ a.norm * b.im := by
    have hid : a.norm * b.im = a.im * (a * star b).re - a.re * (a * star b).im := by
      rw [gnorm_eq, gmul_re, gmul_im]; simp only [gstar_re, gstar_im]; ring
    rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd h1 with ha_dvd | hbre
  · exact ha_dvd
  · rcases hpZ.dvd_or_dvd h2 with ha_dvd | hbim
    · exact ha_dvd
    · exfalso
      have hgcd : (p : ℤ) ∣ (Int.gcd b.re b.im : ℤ) := Int.dvd_coe_gcd hbre hbim
      have h1' : Int.gcd b.re b.im = 1 := hb
      rw [h1', Nat.cast_one] at hgcd
      have := Int.le_of_dvd zero_lt_one hgcd
      have := hp.two_le; omega

/-- **Exact Gaussian Quadratic Reciprocity** for ALL odd-norm primary `a, b : GaussianInt`
(no primitivity or coprimality hypothesis required!). -/
theorem gQuad_symm_primary {a b : GaussianInt} (ha : IsPrimary a) (hb : IsPrimary b) :
    gQuad a b = gQuad b a := by
  have ha_odd := odd_norm_of_isPrimary ha
  have hb_odd := odd_norm_of_isPrimary hb
  have ha_ne := ne_zero_of_odd_norm ha_odd
  have hb_ne := ne_zero_of_odd_norm hb_odd
  set ga := Int.gcd a.re a.im
  set gb := Int.gcd b.re b.im
  set ap := gPrimPart a
  set bp := gPrimPart b
  have hap_prim : IsPrimitive ap := gPrimPart_isPrimitive ha_ne
  have hbp_prim : IsPrimitive bp := gPrimPart_isPrimitive hb_ne
  have hga_odd : Odd ga := (odd_gcd_and_primPart_of_odd_norm ha_odd).1
  have hgb_odd : Odd gb := (odd_gcd_and_primPart_of_odd_norm hb_odd).1
  have hap_odd : Odd ap.norm := (odd_gcd_and_primPart_of_odd_norm ha_odd).2.1
  have hbp_odd : Odd bp.norm := (odd_gcd_and_primPart_of_odd_norm hb_odd).2.1
  have hap_re_odd : ap.re % 2 = 1 := (odd_re_even_im_primPart_of_isPrimary ha).1
  have hap_im_ev : ap.im % 2 = 0 := (odd_re_even_im_primPart_of_isPrimary ha).2
  have hbp_re_odd : bp.re % 2 = 1 := (odd_re_even_im_primPart_of_isPrimary hb).1
  have hbp_im_ev : bp.im % 2 = 0 := (odd_re_even_im_primPart_of_isPrimary hb).2
  have ha_spec : ((ga : ℕ) : GaussianInt) * ap = a := gPrimPart_spec a
  have hb_spec : ((gb : ℕ) : GaussianInt) * bp = b := gPrimPart_spec b
  have hna_mod4 : ap.norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hap_odd
  have hnb_mod4 : bp.norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hbp_odd
  have hna_cast : (ap.norm.natAbs : ℤ) = ap.norm := Int.natAbs_of_nonneg (gnorm_nonneg ap)
  have hnb_cast : (bp.norm.natAbs : ℤ) = bp.norm := Int.natAbs_of_nonneg (gnorm_nonneg bp)
  have hlhs : gQuad a b = jacobiSym ((ga : ℤ) ^ 2) gb * jacobiSym ap.norm gb *
      jacobiSym (ga : ℤ) bp.norm.natAbs * jacobiSym (ap * star bp).re bp.norm.natAbs := by
    unfold gQuad
    dsimp only [gb, bp]
    rw [gnorm_eq_gcd_sq_mul_primPart a, jacobiSym.mul_left]
    have hre : (a * star bp).re = (ga : ℤ) * (ap * star bp).re := by
      rw [← ha_spec, mul_assoc, gmul_re]; simp
    rw [hre, jacobiSym.mul_left]
    ring
  have hrhs : gQuad b a = jacobiSym ((gb : ℤ) ^ 2) ga * jacobiSym bp.norm ga *
      jacobiSym (gb : ℤ) ap.norm.natAbs * jacobiSym (bp * star ap).re ap.norm.natAbs := by
    unfold gQuad
    dsimp only [ga, ap]
    rw [gnorm_eq_gcd_sq_mul_primPart b, jacobiSym.mul_left]
    have hre : (b * star ap).re = (gb : ℤ) * (bp * star ap).re := by
      rw [← hb_spec, mul_assoc, gmul_re]; simp
    rw [hre, jacobiSym.mul_left]
    ring
  rw [hlhs, hrhs]
  have h1 : jacobiSym ((ga : ℤ) ^ 2) gb = jacobiSym ((gb : ℤ) ^ 2) ga := by
    by_cases hcop : Nat.Coprime ga gb
    · rw [jacobiSym_sq_left_eq_one (by simpa [Int.gcd_def] using hcop),
          jacobiSym_sq_left_eq_one (by simpa [Int.gcd_def] using hcop.symm)]
    · have hg_ne : Int.gcd ((ga : ℤ) ^ 2) gb ≠ 1 := by
        rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
        intro h; exact hcop ((Nat.coprime_pow_left_iff (by norm_num : 0 < 2) ga gb).mp h)
      have hg_ne' : Int.gcd ((gb : ℤ) ^ 2) ga ≠ 1 := by
        rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
        intro h; exact hcop ((Nat.coprime_pow_left_iff (by norm_num : 0 < 2) gb ga).mp h).symm
      have hgb_ne0 : gb ≠ 0 := by rcases hgb_odd with ⟨t, ht⟩; omega
      have hga_ne0 : ga ≠ 0 := by rcases hga_odd with ⟨t, ht⟩; omega
      rw [jacobiSym.eq_zero_iff.mpr ⟨hgb_ne0, hg_ne⟩, jacobiSym.eq_zero_iff.mpr ⟨hga_ne0, hg_ne'⟩]
  have h2 : jacobiSym ap.norm gb = jacobiSym (gb : ℤ) ap.norm.natAbs := by
    rw [← hna_cast]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hna_mod4 hgb_odd
  have h3 : jacobiSym (ga : ℤ) bp.norm.natAbs = jacobiSym bp.norm ga := by
    rw [← hnb_cast]
    exact (jacobiSym.quadratic_reciprocity_one_mod_four hnb_mod4 hga_odd).symm
  have h4 : jacobiSym (ap * star bp).re bp.norm.natAbs = jacobiSym (bp * star ap).re ap.norm.natAbs := by
    have hre_eq : (bp * star ap).re = (ap * star bp).re := by
      rw [gmul_re, gmul_re]; simp only [gstar_re, gstar_im]; ring
    rw [hre_eq]
    set w := ap * star bp
    have hw_odd : Odd w.norm := by
      rw [Zsqrtd.norm_mul, norm_star_eq]; exact hap_odd.mul hbp_odd
    have hw_re_odd : w.re % 2 = 1 := by
      have hwre : w.re = ap.re * bp.re + ap.im * bp.im := by
        dsimp only [w]; rw [gmul_re]; simp only [gstar_re, gstar_im]; ring
      rw [hwre]
      have h1' : (ap.re * bp.re + ap.im * bp.im) % 2 =
          ((ap.re % 2) * (bp.re % 2) + (ap.im % 2) * (bp.im % 2)) % 2 := by
        rw [Int.add_emod, Int.mul_emod ap.re, Int.mul_emod ap.im, ← Int.add_emod]
      rw [h1', hap_re_odd, hbp_re_odd, hap_im_ev, hbp_im_ev]; norm_num
    by_cases hprim_w : IsPrimitive w
    · have : NeZero ap.norm.natAbs := neZero_of_odd (odd_gcd_and_primPart_of_odd_norm ha_odd).2.2
      have : NeZero bp.norm.natAbs := neZero_of_odd (odd_gcd_and_primPart_of_odd_norm hb_odd).2.2
      have hprod : jacobiSym w.re ap.norm.natAbs * jacobiSym w.re bp.norm.natAbs = 1 := by
        rw [← jacobiSym.mul_right]
        have hmul_na : ap.norm.natAbs * bp.norm.natAbs = w.norm.natAbs := by
          rw [Zsqrtd.norm_mul, norm_star_eq, Int.natAbs_mul]
        rw [hmul_na]
        exact jacobiSym_re_norm_eq_one hprim_w hw_odd hw_re_odd
      rcases jacobiSym.trichotomy w.re ap.norm.natAbs with hA | hA | hA <;>
        rcases jacobiSym.trichotomy w.re bp.norm.natAbs with hB | hB | hB <;>
        simp_all
    · -- `¬ IsPrimitive w`, so some odd prime `p` divides `w.re` and `w.im`, hence `w.norm = ap.norm * bp.norm`!
      have hg_ne1 : Int.gcd w.re w.im ≠ 1 := hprim_w
      have hg_ne0 : Int.gcd w.re w.im ≠ 0 := by
        intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hp_re : (p : ℤ) ∣ w.re := (Int.ofNat_dvd.mpr hpg).trans (Int.gcd_dvd_left w.re w.im)
      have hp_im : (p : ℤ) ∣ w.im := (Int.ofNat_dvd.mpr hpg).trans (Int.gcd_dvd_right w.re w.im)
      have hp_wn : (p : ℤ) ∣ w.norm := by
        rw [gnorm_eq]; exact dvd_add (dvd_pow hp_re two_ne_zero) (dvd_pow hp_im two_ne_zero)
      rw [Zsqrtd.norm_mul, norm_star_eq] at hp_wn
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hboth : (p : ℤ) ∣ ap.norm ∧ (p : ℤ) ∣ bp.norm := by
        rcases hpZ.dvd_or_dvd hp_wn with hpa | hpb
        · refine ⟨hpa, prime_dvd_norm_left_of_dvd_mul_star_re hbp_prim hap_prim hp ?_ hpa⟩
          rwa [hre_eq]
        · exact ⟨prime_dvd_norm_left_of_dvd_mul_star_re hap_prim hbp_prim hp hp_re hpb, hpb⟩
      have hna_ne0 : ap.norm.natAbs ≠ 0 := by rcases (odd_gcd_and_primPart_of_odd_norm ha_odd).2.2 with ⟨t, ht⟩; omega
      have hnb_ne0 : bp.norm.natAbs ≠ 0 := by rcases (odd_gcd_and_primPart_of_odd_norm hb_odd).2.2 with ⟨t, ht⟩; omega
      have hga_p : p ∣ Int.gcd w.re ap.norm.natAbs := by
        have h1' : (p : ℤ) ∣ (Int.gcd w.re ap.norm.natAbs : ℤ) := Int.dvd_coe_gcd hp_re (by rw [hna_cast]; exact hboth.1)
        exact_mod_cast h1'
      have hgb_p : p ∣ Int.gcd w.re bp.norm.natAbs := by
        have h1' : (p : ℤ) ∣ (Int.gcd w.re bp.norm.natAbs : ℤ) := Int.dvd_coe_gcd hp_re (by rw [hnb_cast]; exact hboth.2)
        exact_mod_cast h1'
      have hg_a_ne1 : Int.gcd w.re ap.norm.natAbs ≠ 1 := fun h1' => by
        rw [h1'] at hga_p; exact hp.ne_one (Nat.dvd_one.mp hga_p)
      have hg_b_ne1 : Int.gcd w.re bp.norm.natAbs ≠ 1 := fun h1' => by
        rw [h1'] at hgb_p; exact hp.ne_one (Nat.dvd_one.mp hgb_p)
      rw [jacobiSym.eq_zero_iff.mpr ⟨hnb_ne0, hg_b_ne1⟩, jacobiSym.eq_zero_iff.mpr ⟨hna_ne0, hg_a_ne1⟩]
  rw [h1, h2, h3, h4]
  ring

/-- Exact mod-8 evaluation of `gQuad (-1) w`, `gQuad ⟨0, 1⟩ w`, `gQuad ⟨1, 1⟩ w` for primary `w`. -/
lemma gQuad_neg_one {w : GaussianInt} (hw : IsPrimary w) : gQuad (-1) w = 1 := by
  have hodd := odd_norm_of_isPrimary hw
  have hne := ne_zero_of_odd_norm hodd
  have hbp_prim := gPrimPart_isPrimitive hne
  have hbp_odd := (odd_gcd_and_primPart_of_odd_norm hodd).2.1
  have hbp_re := (odd_re_even_im_primPart_of_isPrimary hw).1
  have hbp_mod4 : (gPrimPart w).norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hbp_odd
  have hbp_na_odd : Odd (gPrimPart w).norm.natAbs := (odd_gcd_and_primPart_of_odd_norm hodd).2.2
  unfold gQuad
  have hn : (-1 : GaussianInt).norm = 1 := by rw [gnorm_eq]; norm_num
  have hre : ((-1 : GaussianInt) * star (gPrimPart w)).re = -1 * (gPrimPart w).re := by simp
  rw [hn, jacobiSym.one_left, one_mul, hre, jacobiSym.mul_left,
      jacobiSym.at_neg_one hbp_na_odd, ZMod.χ₄_nat_one_mod_four hbp_mod4, one_mul,
      jacobiSym_re_norm_eq_one hbp_prim hbp_odd hbp_re]

lemma gQuad_gi_eq_chi8 {w : GaussianInt} (hw : IsPrimary w) :
    gQuad ⟨0, 1⟩ w = if (w.norm.natAbs % 8) = 1 then 1 else -1 := by
  have hodd := odd_norm_of_isPrimary hw
  have hne := ne_zero_of_odd_norm hodd
  set g := Int.gcd w.re w.im
  set bp := gPrimPart w
  have hbp_prim : IsPrimitive bp := gPrimPart_isPrimitive hne
  have hg_odd : Odd g := (odd_gcd_and_primPart_of_odd_norm hodd).1
  have hbp_odd : Odd bp.norm := (odd_gcd_and_primPart_of_odd_norm hodd).2.1
  have hbp_na_odd : Odd bp.norm.natAbs := (odd_gcd_and_primPart_of_odd_norm hodd).2.2
  have hbp_mod4 : bp.norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hbp_odd
  have hbp_im_ev : bp.im % 2 = 0 := (odd_re_even_im_primPart_of_isPrimary hw).2
  have hmod8_eq : w.norm.natAbs % 8 = bp.norm.natAbs % 8 := by
    have hfac : w.norm.natAbs = g ^ 2 * bp.norm.natAbs := by
      have h1 := gnorm_eq_gcd_sq_mul_primPart w
      have h2 := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
    have hg2 : g ^ 2 % 8 = 1 := by
      rcases hg_odd with ⟨t, ht⟩
      have : g % 8 = 1 ∨ g % 8 = 3 ∨ g % 8 = 5 ∨ g % 8 = 7 := by omega
      rcases this with h | h | h | h <;> (rw [sq, Nat.mul_mod, h])
    rw [hfac, Nat.mul_mod, hg2, one_mul, Nat.mod_mod]
  have hgq : gQuad ⟨0, 1⟩ w = jacobiSym bp.im bp.norm.natAbs := by
    unfold gQuad
    have hn : (⟨0, 1⟩ : GaussianInt).norm = 1 := by rw [gnorm_eq]; norm_num
    have hre : ((⟨0, 1⟩ : GaussianInt) * star bp).re = bp.im := by
      rw [gmul_re]; simp only [gstar_re, gstar_im]; ring
    rw [hn, jacobiSym.one_left, one_mul, hre]
  rw [hgq, hmod8_eq]
  by_cases him0 : bp.im = 0
  · have hre_na : bp.re.natAbs = 1 := by
      have : Int.gcd bp.re 0 = 1 := by rwa [← him0]
      simpa using this
    have hn1 : bp.norm.natAbs = 1 := by
      have h1 : bp.norm = 1 := by
        rw [gnorm_eq, him0, zero_pow two_ne_zero, add_zero, ← Int.natAbs_sq, hre_na]; norm_num
      omega
    rw [hn1, jacobiSym.one_right]; norm_num
  · set e := bp.im.natAbs.factorization 2
    set m := bp.im.natAbs / 2 ^ e
    have h2e_dvd : 2 ^ e ∣ bp.im.natAbs := Nat.ordProj_dvd _ 2
    have him_fac : bp.im.natAbs = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
    have hne0 : bp.im.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr him0
    have hm_odd : Odd m := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp (fun h2 =>
      Nat.not_dvd_ordCompl Nat.prime_two hne0 (Nat.dvd_of_mod_eq_zero h2)))
    have he_ge1 : 1 ≤ e := by
      have h2dvd : 2 ∣ bp.im.natAbs := by
        have h1 : (bp.im.natAbs : ℤ) % 2 = 0 := by
          rcases le_total 0 bp.im with h | h
          · rw [Int.natAbs_of_nonneg h]; exact hbp_im_ev
          · have : (bp.im.natAbs : ℤ) = -bp.im := by linarith [Int.ofNat_natAbs_of_nonpos h]
            omega
        exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast h1)
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hne0).mp h2dvd
    have hsgn : jacobiSym bp.im bp.norm.natAbs = jacobiSym (bp.im.natAbs : ℤ) bp.norm.natAbs := by
      rcases le_total 0 bp.im with h | h
      · rw [Int.natAbs_of_nonneg h]
      · have heq : bp.im = -1 * (bp.im.natAbs : ℤ) := by linarith [Int.ofNat_natAbs_of_nonpos h]
        conv_lhs => rw [heq]
        rw [jacobiSym.mul_left, jacobiSym.at_neg_one hbp_na_odd,
          ZMod.χ₄_nat_one_mod_four hbp_mod4, one_mul]
    have hm_jac : jacobiSym (m : ℤ) bp.norm.natAbs = 1 := by
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four hbp_mod4 hm_odd,
          Int.natAbs_of_nonneg (gnorm_nonneg bp), gnorm_eq]
      have hm_dvd_im : (m : ℤ) ∣ bp.im :=
        (Int.ofNat_dvd.mpr ⟨2 ^ e, by rw [him_fac, mul_comm]⟩).trans Int.natAbs_dvd_self
      rcases hm_dvd_im with ⟨q, hq⟩
      have hmod : (bp.re ^ 2 + bp.im ^ 2) % (m : ℤ) = (bp.re ^ 2) % (m : ℤ) := by
        rw [hq]
        have : bp.re ^ 2 + ((m : ℤ) * q) ^ 2 = bp.re ^ 2 + (m : ℤ) * ((m : ℤ) * q ^ 2) := by ring
        rw [this, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left' hmod]
      refine jacobiSym_sq_left_eq_one ?_
      have hcop : Nat.Coprime bp.re.natAbs bp.im.natAbs := hbp_prim
      have hcop_m : Nat.Coprime bp.re.natAbs m := hcop.coprime_dvd_right ⟨2 ^ e, by rw [him_fac, mul_comm]⟩
      rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop_m
    rw [hsgn, him_fac, Nat.cast_mul, jacobiSym.mul_left, hm_jac, mul_one,
        Nat.cast_pow, jacobiSym.pow_left, Nat.cast_ofNat, jacobiSym.at_two hbp_na_odd]
    have hre2_mod8 : bp.re.natAbs ^ 2 % 8 = 1 := by
      have hre_odd : Odd bp.re.natAbs := odd_natAbs_of_emod2 (odd_re_even_im_primPart_of_isPrimary hw).1
      have : bp.re.natAbs % 8 = 1 ∨ bp.re.natAbs % 8 = 3 ∨ bp.re.natAbs % 8 = 5 ∨ bp.re.natAbs % 8 = 7 := by
        rcases hre_odd with ⟨t, ht⟩; omega
      rcases this with h | h | h | h <;> rw [sq, Nat.mul_mod, h]
    have hbp_na : bp.norm.natAbs = bp.re.natAbs ^ 2 + bp.im.natAbs ^ 2 := by
      have h1 : (bp.norm.natAbs : ℤ) = (bp.re.natAbs : ℤ) ^ 2 + (bp.im.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_of_nonneg (gnorm_nonneg bp), gnorm_eq, Int.natAbs_sq, Int.natAbs_sq]
      exact_mod_cast h1
    by_cases he1 : e = 1
    · have him2_mod8 : bp.im.natAbs ^ 2 % 8 = 4 := by
        rw [him_fac, he1, pow_one, mul_pow, show (2 : ℕ) ^ 2 = 4 by norm_num]
        have hm2 : m ^ 2 % 2 = 1 := by
          rcases hm_odd with ⟨t, ht⟩; rw [ht, sq]; ring_nf; omega
        omega
      have hnorm8 : bp.norm.natAbs % 8 = 5 := by rw [hbp_na, Nat.add_mod, hre2_mod8, him2_mod8]
      rw [he1, pow_one, hnorm8]; simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have h5 : ((bp.norm.natAbs : ZMod 8)) = (5 : ZMod 8) := by
        rw [← ZMod.natCast_mod, hnorm8]; norm_num
      rw [h5]; decide
    · have he2 : 2 ≤ e := by omega
      have him2_mod8 : bp.im.natAbs ^ 2 % 8 = 0 := by
        have h4 : 4 ∣ bp.im.natAbs := dvd_trans (show 4 ∣ 2 ^ e by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he2
          rw [hd, pow_add]; exact ⟨2 ^ d, by norm_num⟩) h2e_dvd
        rcases h4 with ⟨t, ht⟩
        rw [ht, sq]; ring_nf; omega
      have hnorm8 : bp.norm.natAbs % 8 = 1 := by rw [hbp_na, Nat.add_mod, hre2_mod8, him2_mod8]
      rw [hnorm8]; simp only [↓reduceIte]
      have h1 : ((bp.norm.natAbs : ZMod 8)) = (1 : ZMod 8) := by
        rw [← ZMod.natCast_mod, hnorm8]; norm_num
      rw [h1, show ZMod.χ₈ (1 : ZMod 8) = 1 by decide, one_pow]

/-- Exact mod-8 evaluation of `gQuad ⟨1, 1⟩ w` for primary `w`. -/
lemma gQuad_onePlusI_eq_chi8 {w : GaussianInt} (hw : IsPrimary w) :
    gQuad ⟨1, 1⟩ w = ZMod.χ₈ ((w.re + w.im : ℤ) : ZMod 8) := by
  have hodd := odd_norm_of_isPrimary hw
  have hne := ne_zero_of_odd_norm hodd
  set g := Int.gcd w.re w.im
  set bp := gPrimPart w
  have hbp_prim : IsPrimitive bp := gPrimPart_isPrimitive hne
  have hg_odd : Odd g := (odd_gcd_and_primPart_of_odd_norm hodd).1
  have hbp_odd : Odd bp.norm := (odd_gcd_and_primPart_of_odd_norm hodd).2.1
  have hbp_na_odd : Odd bp.norm.natAbs := (odd_gcd_and_primPart_of_odd_norm hodd).2.2
  have hbp_mod4 : bp.norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hbp_odd
  have hbp_re := (odd_re_even_im_primPart_of_isPrimary hw).1
  have hbp_im := (odd_re_even_im_primPart_of_isPrimary hw).2
  have hsum_odd_z : (bp.re + bp.im) % 2 = 1 := by
    rw [Int.add_emod, hbp_re, hbp_im]; norm_num
  have hsum_na_odd : Odd (bp.re + bp.im).natAbs := odd_natAbs_of_emod2 hsum_odd_z
  have hbp_jac : jacobiSym (bp.re + bp.im) bp.norm.natAbs = jacobiSym 2 (bp.re + bp.im).natAbs := by
    have hsgn : jacobiSym (bp.re + bp.im) bp.norm.natAbs =
        jacobiSym ((bp.re + bp.im).natAbs : ℤ) bp.norm.natAbs := by
      rcases le_total 0 (bp.re + bp.im) with h | h
      · rw [Int.natAbs_of_nonneg h]
      · have heq : bp.re + bp.im = -1 * ((bp.re + bp.im).natAbs : ℤ) := by
          linarith [Int.ofNat_natAbs_of_nonpos h]
        conv_lhs => rw [heq]
        rw [jacobiSym.mul_left, jacobiSym.at_neg_one hbp_na_odd,
          ZMod.χ₄_nat_one_mod_four hbp_mod4, one_mul]
    rw [hsgn, ← jacobiSym.quadratic_reciprocity_one_mod_four hbp_mod4 hsum_na_odd,
        Int.natAbs_of_nonneg (gnorm_nonneg bp)]
    have h2_sq : jacobiSym 2 (bp.re + bp.im).natAbs ^ 2 = 1 := by
      refine jacobiSym.sq_one ?_
      rw [Int.gcd_def, show (2 : ℤ).natAbs = 2 by rfl]
      exact Nat.coprime_two_left.mpr hsum_na_odd
    have hmod : (2 * bp.norm) % ((bp.re + bp.im).natAbs : ℤ) =
        ((bp.re - bp.im) ^ 2) % ((bp.re + bp.im).natAbs : ℤ) := by
      rcases Int.natAbs_dvd_self (a := bp.re + bp.im) with ⟨q, hq⟩
      have hid : 2 * bp.norm = (bp.re - bp.im) ^ 2 +
          ((bp.re + bp.im).natAbs : ℤ) * (((bp.re + bp.im).natAbs : ℤ) * q ^ 2) := by
        rw [gnorm_eq]
        have hsq : (bp.re + bp.im) ^ 2 = ((bp.re + bp.im).natAbs : ℤ) * (((bp.re + bp.im).natAbs : ℤ) * q ^ 2) := by
          conv_lhs => rw [hq]
          ring
        linarith [show 2 * (bp.re ^ 2 + bp.im ^ 2) = (bp.re - bp.im) ^ 2 + (bp.re + bp.im) ^ 2 by ring]
      rw [hid, Int.add_mul_emod_self_left]
    have hj2 : jacobiSym 2 (bp.re + bp.im).natAbs * jacobiSym bp.norm (bp.re + bp.im).natAbs = 1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' hmod]
      refine jacobiSym_sq_left_eq_one ?_
      have hcop : Nat.Coprime (bp.re - bp.im).natAbs (bp.re + bp.im).natAbs := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
        have hd1 : (p : ℤ) ∣ bp.re - bp.im := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))).trans Int.natAbs_dvd_self
        have hd2 : (p : ℤ) ∣ bp.re + bp.im := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_right _ _))).trans Int.natAbs_dvd_self
        have hp_ne2 : p ≠ 2 := by intro h2; subst h2; rcases hd2 with ⟨k, hk⟩; omega
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have h2re : (p : ℤ) ∣ 2 * bp.re := by
          have : 2 * bp.re = (bp.re - bp.im) + (bp.re + bp.im) := by ring
          rw [this]; exact dvd_add hd1 hd2
        have h2im : (p : ℤ) ∣ 2 * bp.im := by
          have : 2 * bp.im = (bp.re + bp.im) - (bp.re - bp.im) := by ring
          rw [this]; exact dvd_sub hd2 hd1
        have hnot2 : ¬ (p : ℤ) ∣ 2 := fun h => hp_ne2 (by
          have : p ∣ 2 := by exact_mod_cast h
          exact (Nat.prime_two.eq_one_or_self_of_dvd p this).resolve_left hp.ne_one)
        have hpre : (p : ℤ) ∣ bp.re := (hpZ.dvd_or_dvd h2re).resolve_left hnot2
        have hpim : (p : ℤ) ∣ bp.im := (hpZ.dvd_or_dvd h2im).resolve_left hnot2
        have hgcd : (p : ℤ) ∣ (Int.gcd bp.re bp.im : ℤ) := Int.dvd_coe_gcd hpre hpim
        have h1' : Int.gcd bp.re bp.im = 1 := hbp_prim
        rw [h1', Nat.cast_one] at hgcd
        have := Int.le_of_dvd zero_lt_one hgcd; have := hp.two_le; omega
      rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop
    calc jacobiSym bp.norm (bp.re + bp.im).natAbs
        = 1 * jacobiSym bp.norm (bp.re + bp.im).natAbs := (one_mul _).symm
      _ = jacobiSym 2 (bp.re + bp.im).natAbs ^ 2 * jacobiSym bp.norm (bp.re + bp.im).natAbs := by rw [h2_sq]
      _ = jacobiSym 2 (bp.re + bp.im).natAbs *
            (jacobiSym 2 (bp.re + bp.im).natAbs * jacobiSym bp.norm (bp.re + bp.im).natAbs) := by ring
      _ = jacobiSym 2 (bp.re + bp.im).natAbs := by rw [hj2, mul_one]
  have : NeZero g := neZero_of_odd hg_odd
  have : NeZero (bp.re + bp.im).natAbs := neZero_of_odd hsum_na_odd
  have hformula : gQuad ⟨1, 1⟩ w = jacobiSym 2 (w.re + w.im).natAbs := by
    unfold gQuad
    have hn : (⟨1, 1⟩ : GaussianInt).norm = 2 := by rw [gnorm_eq]; norm_num
    have hre : ((⟨1, 1⟩ : GaussianInt) * star bp).re = bp.re + bp.im := by
      rw [gmul_re]; simp only [gstar_re, gstar_im]; ring
    rw [hn, hre, hbp_jac, ← jacobiSym.mul_right]
    have hmul : g * (bp.re + bp.im).natAbs = (w.re + w.im).natAbs := by
      have hspec := gPrimPart_spec w
      have hw_sum : w.re + w.im = (g : ℤ) * (bp.re + bp.im) := by
        have hr := congrArg Zsqrtd.re hspec
        have hi := congrArg Zsqrtd.im hspec
        dsimp only [g, bp] at hr hi ⊢
        rw [gmul_re] at hr; rw [gmul_im] at hi
        simp only [Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, sub_zero, add_zero] at hr hi
        linarith
      rw [hw_sum, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hmul]
  have hw_sum_odd : Odd (w.re + w.im).natAbs :=
    odd_natAbs_of_emod2 (by have := hw.1; have := hw.2.1; omega)
  rw [hformula, jacobiSym.at_two hw_sum_odd]
  have hchi_neg : ∀ n : ZMod 8, ZMod.χ₈ (-n) = ZMod.χ₈ n := by decide
  rcases le_total 0 (w.re + w.im) with h | h
  · have : (((w.re + w.im).natAbs : ℕ) : ℤ) = w.re + w.im := Int.natAbs_of_nonneg h
    rw [← Int.cast_natCast (R := ZMod 8), this]
  · have : (((w.re + w.im).natAbs : ℕ) : ℤ) = -(w.re + w.im) := by linarith [Int.ofNat_natAbs_of_nonpos h]
    rw [← Int.cast_natCast (R := ZMod 8), this, Int.cast_neg, hchi_neg]

lemma gQuad_onePlusI_mod8 {w₁ w₂ : GaussianInt} (hw₁ : IsPrimary w₁) (hw₂ : IsPrimary w₂)
    (hre : w₁.re % 8 = w₂.re % 8) (him : w₁.im % 8 = w₂.im % 8) :
    gQuad ⟨1, 1⟩ w₁ = gQuad ⟨1, 1⟩ w₂ := by
  rw [gQuad_onePlusI_eq_chi8 hw₁, gQuad_onePlusI_eq_chi8 hw₂]
  have hzeq : ((w₁.re + w₁.im : ℤ) : ZMod 8) = ((w₂.re + w₂.im : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff]
    change (w₁.re + w₁.im) % 8 = (w₂.re + w₂.im) % 8
    omega
  rw [hzeq]

/-- Complete multiplicativity of `gQuad` in the second argument for odd-norm primary `b₁, b₂`
and ANY `a : GaussianInt`. -/
lemma gQuad_mul_right (a : GaussianInt) {b₁ b₂ : GaussianInt}
    (hb₁ : IsPrimary b₁) (hb₂ : IsPrimary b₂) :
    gQuad a (b₁ * b₂) = gQuad a b₁ * gQuad a b₂ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h12 := isPrimary_mul hb₁ hb₂
    have hodd1 := odd_norm_of_isPrimary hb₁
    have hodd2 := odd_norm_of_isPrimary hb₂
    have hodd12 := odd_norm_of_isPrimary h12
    by_cases h1 : b₁.norm = 1
    · have h1u : b₁ = 1 := eq_of_associated_primary hb₁ isPrimary_one
        (associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr ⟨star b₁, by rw [mul_star_eq_norm, h1]; rfl⟩))
      subst h1u; rw [one_mul, gQuad_one_right, one_mul]
    · by_cases h2 : b₂.norm = 1
      · have h2u : b₂ = 1 := eq_of_associated_primary hb₂ isPrimary_one
          (associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr ⟨star b₂, by rw [mul_star_eq_norm, h2]; rfl⟩))
        subst h2u; rw [mul_one, gQuad_one_right, mul_one]
      · have hb1_gt : 1 < b₁.norm := by have := gnorm_nonneg b₁; rcases hodd1 with ⟨k, hk⟩; omega
        have hb2_gt : 1 < b₂.norm := by have := gnorm_nonneg b₂; rcases hodd2 with ⟨k, hk⟩; omega
        have hb12_gt : 1 < (b₁ * b₂).norm := by rw [Zsqrtd.norm_mul]; nlinarith
        rw [gQuad_zero_of_one_lt_norm hodd12 hb12_gt, gQuad_zero_of_one_lt_norm hodd1 hb1_gt, zero_mul]
  · -- Write `a = ⟨1, 1⟩ ^ e * u * a_prim` where `u ∈ {1, -1, i, -i}` and `IsPrimary a_prim`!
    have h12 := isPrimary_mul hb₁ hb₂
    have hmul_1i : gQuad ⟨1, 1⟩ (b₁ * b₂) = gQuad ⟨1, 1⟩ b₁ * gQuad ⟨1, 1⟩ b₂ := by
      rw [gQuad_onePlusI_eq_chi8 h12, gQuad_onePlusI_eq_chi8 hb₁, gQuad_onePlusI_eq_chi8 hb₂]
      have hmod8 : (((b₁ * b₂).re + (b₁ * b₂).im : ℤ) : ZMod 8) =
          ((b₁.re + b₁.im : ℤ) : ZMod 8) * ((b₂.re + b₂.im : ℤ) : ZMod 8) := by
        rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
        have him1 : 2 ∣ b₁.im := Int.dvd_of_emod_eq_zero hb₁.2.1
        have him2 : 2 ∣ b₂.im := Int.dvd_of_emod_eq_zero hb₂.2.1
        rcases him1 with ⟨k1, hk1⟩; rcases him2 with ⟨k2, hk2⟩
        have hid : (b₁ * b₂).re + (b₁ * b₂).im = (b₁.re + b₁.im) * (b₂.re + b₂.im) + 8 * (-k1 * k2) := by
          rw [gmul_re, gmul_im, hk1, hk2]; ring
        change ((b₁ * b₂).re + (b₁ * b₂).im) % 8 = ((b₁.re + b₁.im) * (b₂.re + b₂.im)) % 8
        rw [hid, Int.add_mul_emod_self_left]
      rw [hmod8, map_mul]
    have hmul_gi : gQuad ⟨0, 1⟩ (b₁ * b₂) = gQuad ⟨0, 1⟩ b₁ * gQuad ⟨0, 1⟩ b₂ := by
      rw [gQuad_gi_eq_chi8 h12, gQuad_gi_eq_chi8 hb₁, gQuad_gi_eq_chi8 hb₂]
      have h1m := gnorm_mod_four_eq_one_of_odd (odd_norm_of_isPrimary hb₁)
      have h2m := gnorm_mod_four_eq_one_of_odd (odd_norm_of_isPrimary hb₂)
      have hna : (b₁ * b₂).norm.natAbs = b₁.norm.natAbs * b₂.norm.natAbs := by
        rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      rw [hna, Nat.mul_mod]
      have h18 : b₁.norm.natAbs % 8 = 1 ∨ b₁.norm.natAbs % 8 = 5 := by omega
      have h28 : b₂.norm.natAbs % 8 = 1 ∨ b₂.norm.natAbs % 8 = 5 := by omega
      rcases h18 with h18 | h18 <;> rcases h28 with h28 | h28 <;> (rw [h18, h28]; norm_num)
    suffices hall : ∀ n : ℕ, ∀ z : GaussianInt, z.norm.natAbs = n → z ≠ 0 →
        gQuad z (b₁ * b₂) = gQuad z b₁ * gQuad z b₂ from hall a.norm.natAbs a rfl ha0
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hzn hz0
      by_cases hodd : Odd z.norm
      · obtain ⟨u, ⟨hu_norm, hz₀_prim⟩, _⟩ := exists_unique_primary_associate hodd
        set z₀ : GaussianInt := u * z
        have hu_unit : IsUnit u :=
          isUnit_iff_dvd_one.mpr ⟨star u, by rw [mul_star_eq_norm, hu_norm]; rfl⟩
        obtain ⟨uU, huU⟩ := hu_unit
        have hz_eq : z = ((uU⁻¹ : GaussianIntˣ) : GaussianInt) * z₀ := by
          dsimp only [z₀]; rw [← huU]
          calc z = 1 * z := (one_mul z).symm
            _ = (((uU⁻¹ : GaussianIntˣ) : GaussianInt) * (uU : GaussianIntˣ)) * z := by rw [Units.inv_mul]
            _ = ((uU⁻¹ : GaussianIntˣ) : GaussianInt) * ((uU : GaussianIntˣ) * z) := by ring
        rw [hz_eq, gQuad_mul_left _ _ h12, gQuad_mul_left _ _ hb₁, gQuad_mul_left _ _ hb₂]
        have hprim_eq : gQuad z₀ (b₁ * b₂) = gQuad z₀ b₁ * gQuad z₀ b₂ := by
          rw [gQuad_symm_primary hz₀_prim h12, gQuad_mul_left b₁ b₂ hz₀_prim,
              gQuad_symm_primary hb₁ hz₀_prim, gQuad_symm_primary hb₂ hz₀_prim]
        have hu_eq : gQuad ((uU⁻¹ : GaussianIntˣ) : GaussianInt) (b₁ * b₂) =
            gQuad ((uU⁻¹ : GaussianIntˣ) : GaussianInt) b₁ *
            gQuad ((uU⁻¹ : GaussianIntˣ) : GaussianInt) b₂ := by
          rcases gaussian_unit_cases uU⁻¹ with h | h | h | h
          · rw [h, gQuad_one_left h12, gQuad_one_left hb₁, gQuad_one_left hb₂, mul_one]
          · rw [h, gQuad_neg_one h12, gQuad_neg_one hb₁, gQuad_neg_one hb₂, mul_one]
          · rw [h]; exact hmul_gi
          · have hni : (⟨0, -1⟩ : GaussianInt) = (-1 : GaussianInt) * ⟨0, 1⟩ := by ext <;> norm_num
            rw [h, hni, gQuad_mul_left _ _ h12, gQuad_mul_left _ _ hb₁, gQuad_mul_left _ _ hb₂,
                gQuad_neg_one h12, gQuad_neg_one hb₁, gQuad_neg_one hb₂, one_mul, one_mul, one_mul]
            exact hmul_gi
        rw [hprim_eq, hu_eq]; ring
      · -- `Even z.norm`, so `⟨1, 1⟩ ∣ z`!
        have hev : Even (GaussianChen.gnorm z) := by
          rw [Int.not_odd_iff_even] at hodd
          rcases hodd with ⟨k, hk⟩
          have hnn := gnorm_nonneg z
          have h1 : (GaussianChen.gnorm z : ℤ) = z.norm := Int.natAbs_of_nonneg hnn
          exact ⟨GaussianChen.gnorm z / 2, by omega⟩
        rcases (GaussianChen.even_gnorm_iff_gOnePlusI_dvd z).mp hev with ⟨z', hz'⟩
        have hz'_ne0 : z' ≠ 0 := fun h0 => hz0 (by rw [hz', h0, mul_zero])
        have hlt : z'.norm.natAbs < n := by
          have hn2 : (GaussianChen.gOnePlusI).norm = 2 := by
            show (⟨1, 1⟩ : GaussianInt).norm = 2; rw [gnorm_eq]; norm_num
          have hmul : z.norm.natAbs = 2 * z'.norm.natAbs := by
            rw [hz', Zsqrtd.norm_mul, hn2, Int.natAbs_mul]; norm_num
          have hpos : 0 < z'.norm.natAbs := by
            rw [← GaussianChen.gnorm, GaussianChen.gnorm_pos_iff]; exact hz'_ne0
          omega
        have h1i : GaussianChen.gOnePlusI = ⟨1, 1⟩ := rfl
        rw [hz', h1i, gQuad_mul_left _ _ h12, gQuad_mul_left _ _ hb₁, gQuad_mul_left _ _ hb₂,
            hmul_1i, ih z'.norm.natAbs hlt z' rfl hz'_ne0]
        ring

private lemma prime_star {π : GaussianInt} (hπ : Prime π) : Prime (star π) := by
  refine ⟨fun h0 => hπ.ne_zero (by simpa using congrArg star h0),
          fun hu => hπ.not_isUnit (by
            rcases hu with ⟨u, hu⟩
            exact isUnit_iff_dvd_one.mpr ⟨star (u.inv : GaussianInt), by
              have h1 := congrArg star u.val_inv
              rw [star_mul, star_one, hu, star_star] at h1
              exact h1.symm.trans (mul_comm _ _)⟩),
          fun x y hxy => ?_⟩
  have h' : π ∣ star x * star y := by simpa [mul_comm] using gstar_dvd hxy
  rcases hπ.dvd_or_dvd h' with hx | hy
  · exact Or.inl (by simpa using gstar_dvd hx)
  · exact Or.inr (by simpa using gstar_dvd hy)

private lemma isRelPrime_of_coprime_norm {a b : GaussianInt}
    (hcop : Nat.Coprime a.norm.natAbs b.norm.natAbs) : IsRelPrime a b := fun d hd1 hd2 => by
  have hn1 : d.norm.natAbs ∣ a.norm.natAbs := GaussianChen.gnorm_dvd_of_dvd hd1
  have hn2 : d.norm.natAbs ∣ b.norm.natAbs := GaussianChen.gnorm_dvd_of_dvd hd2
  exact (GaussianChen.isUnit_iff_gnorm_eq_one d).mpr (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hn1 hn2))

/-- For odd-norm primary `b`, `gQuad a b = 0 ↔ ¬ IsRelPrime a b`, and otherwise `(gQuad a b) ^ 2 = 1`. -/
lemma gQuad_sq_eq_one_of_isRelPrime {a b : GaussianInt} (hb : IsPrimary b) (hcop : IsRelPrime a b) :
    gQuad a b ^ 2 = 1 := by
  have hodd := odd_norm_of_isPrimary hb
  have hne := ne_zero_of_odd_norm hodd
  set g := Int.gcd b.re b.im
  set bp := gPrimPart b
  have hg_odd : Odd g := (odd_gcd_and_primPart_of_odd_norm hodd).1
  have hbp_odd : Odd bp.norm := (odd_gcd_and_primPart_of_odd_norm hodd).2.1
  have hbp_spec : ((g : ℕ) : GaussianInt) * bp = b := gPrimPart_spec b
  unfold gQuad
  rw [mul_pow]
  have h1 : jacobiSym a.norm g ^ 2 = 1 := by
    refine jacobiSym.sq_one ?_
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hpa : (p : ℤ) ∣ a.norm := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))).trans Int.natAbs_dvd_self
    have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpb : (p : GaussianInt) ∣ b := by
      rw [← hbp_spec]
      exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast hpg) bp
    have hp_not_unit : ¬ IsUnit (p : GaussianInt) := by
      rw [GaussianChen.isUnit_iff_gnorm_eq_one, GaussianChen.gnorm_natCast]
      have := hp.two_le; nlinarith
    obtain ⟨π, hπ_pr, hπ_p⟩ := GaussianChen.exists_prime_and_dvd_of_not_isUnit (by exact_mod_cast hp.ne_zero) hp_not_unit
    have hπ_b : π ∣ b := dvd_trans hπ_p hpb
    have hπ_norm : π ∣ a * star a := by
      rw [mul_star_eq_norm]; exact dvd_trans hπ_p (by exact_mod_cast hpa)
    rcases hπ_pr.dvd_or_dvd hπ_norm with hπ_a | hπ_sa
    · exact hπ_pr.not_isUnit (hcop hπ_a hπ_b)
    · have hsπ_a : star π ∣ a := by simpa using gstar_dvd hπ_sa
      have hsπ_p : star π ∣ (p : GaussianInt) := by
        have h := gstar_dvd hπ_p; simpa using h
      have hsπ_b : star π ∣ b := dvd_trans hsπ_p hpb
      have hsπ_pr : Prime (star π) := prime_star hπ_pr
      exact hsπ_pr.not_isUnit (hcop hsπ_a hsπ_b)
  have h2 : jacobiSym (a * star bp).re bp.norm.natAbs ^ 2 = 1 := by
    refine jacobiSym.sq_one ?_
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_re : (p : ℤ) ∣ (a * star bp).re := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))).trans Int.natAbs_dvd_self
    have hp_bn : (p : ℤ) ∣ bp.norm := by
      have : p ∣ bp.norm.natAbs := hpd.trans (Nat.gcd_dvd_right _ _)
      rw [← Int.natAbs_of_nonneg (gnorm_nonneg bp)]; exact_mod_cast this
    have hp_im : (p : ℤ) ∣ (a * star bp).im := by
      have hnorm : (a * star bp).re ^ 2 + (a * star bp).im ^ 2 = a.norm * bp.norm := by
        rw [← gnorm_eq, Zsqrtd.norm_mul, norm_star_eq]
      have hsq : (p : ℤ) ∣ (a * star bp).im ^ 2 := by
        rcases hp_re with ⟨x, hx⟩; rcases hp_bn with ⟨y, hy⟩
        refine ⟨a.norm * y - (p : ℤ) * x ^ 2, ?_⟩
        linear_combination hnorm - (a * star bp).re * hx - (p : ℤ) * x * hx + a.norm * hy
      exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hsq
    have hbp_prim : IsPrimitive bp := gPrimPart_isPrimitive hne
    have hrel_bp : IsRelPrime bp (star bp) := isRelPrime_star_of_primitive_odd hbp_prim hbp_odd
    have hp_bp_star : (p : GaussianInt) ∣ bp * star bp := by rw [mul_star_eq_norm]; exact_mod_cast hp_bn
    have hp_not_unit : ¬ IsUnit (p : GaussianInt) := by
      rw [GaussianChen.isUnit_iff_gnorm_eq_one, GaussianChen.gnorm_natCast]
      have := hp.two_le; nlinarith
    obtain ⟨π, hπ_pr, hπ_p⟩ := GaussianChen.exists_prime_and_dvd_of_not_isUnit (by exact_mod_cast hp.ne_zero) hp_not_unit
    have hπ_mul : π ∣ bp * star bp := dvd_trans hπ_p hp_bp_star
    have hπ_asb : π ∣ a * star bp := dvd_trans hπ_p (by
      rcases hp_re with ⟨xr, hxr⟩; rcases hp_im with ⟨xi, hxi⟩
      exact ⟨⟨xr, xi⟩, by ext <;> simp [hxr, hxi]⟩)
    rcases hπ_pr.dvd_or_dvd hπ_mul with hπ_bp | hπ_sbp
    · have hπ_not_sbp : ¬ π ∣ star bp := fun h => hπ_pr.not_isUnit (hrel_bp hπ_bp h)
      have hπ_a : π ∣ a := (hπ_pr.dvd_or_dvd hπ_asb).resolve_right hπ_not_sbp
      have hπ_b : π ∣ b := dvd_trans hπ_bp (by rw [← hbp_spec]; exact dvd_mul_left _ _)
      exact hπ_pr.not_isUnit (hcop hπ_a hπ_b)
    · have hsπ_bp : star π ∣ bp := by simpa using gstar_dvd hπ_sbp
      have hsπ_p : star π ∣ (p : GaussianInt) := by have h := gstar_dvd hπ_p; simpa using h
      have hsπ_pr : Prime (star π) := prime_star hπ_pr
      have hsπ_not_sbp : ¬ star π ∣ star bp := fun h => hsπ_pr.not_isUnit (hrel_bp hsπ_bp h)
      have hsπ_asb : star π ∣ a * star bp := dvd_trans hsπ_p (by
        rcases hp_re with ⟨xr, hxr⟩; rcases hp_im with ⟨xi, hxi⟩
        exact ⟨⟨xr, xi⟩, by ext <;> simp [hxr, hxi]⟩)
      have hsπ_a : star π ∣ a := (hsπ_pr.dvd_or_dvd hsπ_asb).resolve_right hsπ_not_sbp
      have hsπ_b : star π ∣ b := dvd_trans hsπ_bp (by rw [← hbp_spec]; exact dvd_mul_left _ _)
      exact hsπ_pr.not_isUnit (hcop hsπ_a hsπ_b)
  rw [h1, h2, mul_one]

lemma gQuad_eq_zero_of_not_isRelPrime {a b : GaussianInt} (hb : IsPrimary b) (hnot : ¬ IsRelPrime a b) :
    gQuad a b = 0 := by
  have hodd := odd_norm_of_isPrimary hb
  have hne := ne_zero_of_odd_norm hodd
  have hex : ∃ π : GaussianInt, Prime π ∧ π ∣ a ∧ π ∣ b := by
    by_contra hnone
    push Not at hnone
    apply hnot
    intro d hda hdb
    by_contra hdu
    have hd0 : d ≠ 0 := fun h0 => by subst h0; exact hne (zero_dvd_iff.mp hdb)
    obtain ⟨π, hπ, hπd⟩ := GaussianChen.exists_prime_and_dvd_of_not_isUnit hd0 hdu
    exact hnone π hπ (dvd_trans hπd hda) (dvd_trans hπd hdb)
  rcases hex with ⟨π, hπ, hπa, hπb⟩
  set g := Int.gcd b.re b.im
  set bp := gPrimPart b
  have hbp_spec : ((g : ℕ) : GaussianInt) * bp = b := gPrimPart_spec b
  rw [← hbp_spec] at hπb
  unfold gQuad
  rcases hπ.dvd_or_dvd hπb with hπg | hπbp
  · obtain ⟨p, hp, hπp⟩ := GaussianChen.exists_natPrime_dvd_of_prime hπ
    have hp_dvd_gnπ : p ∣ GaussianChen.gnorm π := by
      have hd1 : GaussianChen.gnorm π ∣ p ^ 2 := by
        have := GaussianChen.gnorm_dvd_of_dvd hπp; rwa [GaussianChen.gnorm_natCast] at this
      have hgt : 1 < GaussianChen.gnorm π := by have := GaussianChen.gnorm_prime_ge_two hπ; omega
      obtain ⟨r, hr, hrπ⟩ := Nat.exists_prime_and_dvd (by omega : GaussianChen.gnorm π ≠ 1)
      have hrp : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow (dvd_trans hrπ hd1))).resolve_left hr.ne_one
      rwa [← hrp]
    have hpg : p ∣ g := by
      have h1 : GaussianChen.gnorm π ∣ g ^ 2 := by
        have := GaussianChen.gnorm_dvd_of_dvd hπg
        rwa [GaussianChen.gnorm_natCast] at this
      exact hp.dvd_of_dvd_pow (dvd_trans hp_dvd_gnπ h1)
    have hpa : (p : ℤ) ∣ a.norm := by
      have h1 : GaussianChen.gnorm π ∣ GaussianChen.gnorm a := GaussianChen.gnorm_dvd_of_dvd hπa
      have h3 : p ∣ a.norm.natAbs := dvd_trans hp_dvd_gnπ h1
      rw [← Int.natAbs_of_nonneg (gnorm_nonneg a)]; exact_mod_cast h3
    have hg_ne0 : g ≠ 0 := by rcases (odd_gcd_and_primPart_of_odd_norm hodd).1 with ⟨t, ht⟩; omega
    have hgcd_ne1 : Int.gcd a.norm g ≠ 1 := fun h1 => by
      have hp1 : (p : ℤ) ∣ (Int.gcd a.norm g : ℤ) := Int.dvd_coe_gcd hpa (by exact_mod_cast hpg)
      rw [h1, Nat.cast_one] at hp1
      have := Int.le_of_dvd zero_lt_one hp1; have := hp.two_le; omega
    rw [jacobiSym.eq_zero_iff.mpr ⟨hg_ne0, hgcd_ne1⟩, zero_mul]
  · have hsπ_sbp : star π ∣ star bp := gstar_dvd hπbp
    have hmul_dvd : π * star π ∣ a * star bp := mul_dvd_mul hπa hsπ_sbp
    rw [mul_star_eq_norm] at hmul_dvd
    have hπn_dvd_re : π.norm ∣ (a * star bp).re := by
      rcases hmul_dvd with ⟨q, hq⟩
      exact ⟨q.re, by have := congrArg Zsqrtd.re hq; simpa [gmul_re] using this⟩
    have hπn_dvd_bn : π.norm.natAbs ∣ bp.norm.natAbs := GaussianChen.gnorm_dvd_of_dvd hπbp
    have hπn_gt1 : 1 < π.norm.natAbs := by
      have := GaussianChen.gnorm_prime_ge_two hπ; exact lt_of_lt_of_le one_lt_two this
    have hbn_ne0 : bp.norm.natAbs ≠ 0 := by
      have h1 : Odd bp.norm.natAbs := (odd_gcd_and_primPart_of_odd_norm hodd).2.2
      rcases h1 with ⟨t, ht⟩; omega
    have hgcd_ne1 : Int.gcd (a * star bp).re bp.norm.natAbs ≠ 1 := fun h1 => by
      have hd : (π.norm.natAbs : ℤ) ∣ (Int.gcd (a * star bp).re bp.norm.natAbs : ℤ) :=
        Int.dvd_coe_gcd (by rwa [Int.natAbs_of_nonneg (gnorm_nonneg π)]) (by exact_mod_cast hπn_dvd_bn)
      rw [h1, Nat.cast_one] at hd
      have := Int.le_of_dvd zero_lt_one hd
      have hgt_z : (1 : ℤ) < (π.norm.natAbs : ℤ) := by exact_mod_cast hπn_gt1
      omega
    rw [jacobiSym.eq_zero_iff.mpr ⟨hbn_ne0, hgcd_ne1⟩, mul_zero]

/-! ### Section 2: Friedlander-Iwaniec 1998 Lemma 2 (`gSpin_mul_eq_spinSign`) -/

/-- Exact quadrant sign factor `spinSign u v ∈ {±1}` in Friedlander-Iwaniec Lemma 2:
depends ONLY on the four booleans `(u.re < 0, u.im < 0, v.re < 0, (u * v).re < 0)`. -/
def spinSign (u v : GaussianInt) : ℤ :=
  match decide (u.re < 0), decide (v.re < 0), decide ((u * v).re < 0) with
  | false, false, false => 1
  | true, false, true => 1
  | false, true, true => 1
  | true, true, false => -1
  | false, true, false => if u.im < 0 then 1 else -1
  | _, _, _ => if u.im < 0 then -1 else 1

lemma spinSign_sq (u v : GaussianInt) : spinSign u v ^ 2 = 1 := by
  unfold spinSign
  cases decide (u.re < 0) <;> cases decide (v.re < 0) <;> cases decide ((u * v).re < 0) <;>
    simp only [one_pow, neg_one_sq] <;> split_ifs <;> rfl

lemma spinSign_eq_of_signs {u₁ u₂ v₁ v₂ : GaussianInt}
    (h1 : (u₁.re < 0) ↔ (u₂.re < 0)) (h2 : (u₁.im < 0) ↔ (u₂.im < 0))
    (h3 : (v₁.re < 0) ↔ (v₂.re < 0)) (h4 : ((u₁ * v₁).re < 0) ↔ ((u₂ * v₂).re < 0)) :
    spinSign u₁ v₁ = spinSign u₂ v₂ := by
  unfold spinSign
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h3, decide_eq_decide.mpr h4]
  cases decide (u₂.re < 0) <;> cases decide (v₂.re < 0) <;> cases decide ((u₂ * v₂).re < 0) <;>
    simp [h2]

private def spinSignBool (bu bv bw bu2 : Bool) : ℤ :=
  match bu, bv, bw with
  | false, false, false => 1
  | true, false, true => 1
  | false, true, true => 1
  | true, true, false => -1
  | false, true, false => if bu2 then 1 else -1
  | _, _, _ => if bu2 then -1 else 1

private lemma spinSign_eq_bool (u v : GaussianInt) :
    spinSign u v = spinSignBool (decide (u.re < 0)) (decide (v.re < 0))
      (decide ((u * v).re < 0)) (decide (u.im < 0)) := by
  unfold spinSign spinSignBool
  cases decide (u.re < 0) <;> cases decide (v.re < 0) <;> cases decide ((u * v).re < 0) <;>
    simp

private lemma hfinal_sign_bool :
    ∀ (bu bv bw bu2 bv2 ru3 rv3 rm3 : Bool),
      (((bu == bv) == bw) → ((bu2 == bv2) == bw)) →
      let rw3 := ru3 != rv3
      let au3 := bu != ru3
      let av3 := bv != rv3
      let aw3 := bw != rw3
      let auw3 := au3 != aw3
      (if bu && aw3 then (-1 : ℤ) else 1) *
      (if au3 && aw3 then -1 else 1) *
      (if bw && au3 then -1 else 1) *
      (if !au3 then 1 else -1) *
      (if bv2 && auw3 then -1 else 1) *
      (if rv3 && ru3 then -1 else 1) *
      (if rm3 && auw3 then -1 else 1) *
      (if (bu != bw) && rm3 then -1 else 1) *
      (if bv && rm3 then -1 else 1) *
      (if rm3 && av3 then -1 else 1) *
      (if bv2 && av3 then -1 else 1) = spinSignBool bu bv bw bu2 := by
  decide

private lemma spinSign_cocycle_bool :
    ∀ (bu bv bw bu2 bv2 bw2 : Bool),
      (((bu == bv) == bw) → ((bu2 == bv2) == bw)) →
      (((bu == bv2) == bw2) → ((bu2 != bv) == bw2)) →
      spinSignBool bu bv bw bu2 =
        spinSignBool bu (!bv2) (!bw2) bu2 *
        spinSignBool false bv (!bv2) false *
        spinSignBool false bw (!bw2) false := by
  decide

private lemma sub_mul_sign_cond {a b c d r : ℤ} (hr : r = a * b - c * d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr0 : r ≠ 0) (hd : d ≠ 0) :
    (((decide (a < 0) == decide (b < 0)) == decide (r < 0)) = true) →
    (((decide (c < 0) == decide (d < 0)) == decide (r < 0)) = true) := by
  intro hc
  have h1 : (a < 0 ↔ b < 0) ↔ r < 0 := by
    by_cases ha' : a < 0 <;> by_cases hb' : b < 0 <;> by_cases hr' : r < 0 <;>
      simp [ha', hb', hr'] at hc ⊢
  have hprod : (r < 0 → 0 < c * d) ∧ (0 < r → c * d < 0) := by
    constructor
    · intro hlt
      have hab : 0 < a * b := by
        have hiff : a < 0 ↔ b < 0 := h1.mpr hlt
        rcases lt_or_gt_of_ne ha with ha' | ha'
        · exact mul_pos_of_neg_of_neg ha' (hiff.mp ha')
        · have hb' : 0 < b := by have := mt hiff.mpr (not_lt.mpr ha'.le); omega
          exact mul_pos ha' hb'
      linarith
    · intro hgt
      have hab : a * b < 0 := by
        have hiff : ¬ (a < 0 ↔ b < 0) := fun h => by have := h1.mp h; omega
        rcases lt_or_gt_of_ne ha with ha' | ha'
        · have hb' : 0 < b := by by_contra h; exact hiff ⟨fun _ => by omega, fun _ => ha'⟩
          exact mul_neg_of_neg_of_pos ha' hb'
        · have hb' : b < 0 := by by_contra h; exact hiff ⟨fun _ => by omega, fun _ => by omega⟩
          exact mul_neg_of_pos_of_neg ha' hb'
      linarith
  have hgoal : (c < 0 ↔ d < 0) ↔ r < 0 := by
    rcases lt_or_gt_of_ne hr0 with hlt | hgt
    · have hcd : 0 < c * d := hprod.1 hlt
      have hcd_iff : c < 0 ↔ d < 0 := by
        rcases lt_or_gt_of_ne hd with hd' | hd'
        · constructor <;> intro <;> nlinarith
        · constructor <;> intro <;> nlinarith
      simp [hlt, hcd_iff]
    · have hcd : c * d < 0 := hprod.2 hgt
      have hcd_iff : ¬ (c < 0 ↔ d < 0) := by
        rcases lt_or_gt_of_ne hd with hd' | hd'
        · intro h; have : c < 0 := h.mpr hd'; nlinarith
        · intro h; have : ¬ (c < 0) := mt h.mp (not_lt.mpr hd'.le); nlinarith
      simp [not_lt.mpr hgt.le, hcd_iff]
  by_cases hc' : c < 0 <;> by_cases hd' : d < 0 <;> by_cases hr' : r < 0 <;>
    simp [hc', hd', hr'] at hgoal ⊢

private lemma plus_mul_sign_cond {a b c d r : ℤ} (hr : r = a * b + c * d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr0 : r ≠ 0) (hd : d ≠ 0) :
    (((decide (a < 0) == decide (b < 0)) == decide (r < 0)) = true) →
    (((decide (c < 0) != decide (d < 0)) == decide (r < 0)) = true) := by
  intro hc
  have h1 : (a < 0 ↔ b < 0) ↔ r < 0 := by
    by_cases ha' : a < 0 <;> by_cases hb' : b < 0 <;> by_cases hr' : r < 0 <;>
      simp [ha', hb', hr'] at hc ⊢
  have hsub := sub_mul_sign_cond (show r = a * b - (-c) * d by linarith) ha hb hr0 hd hc
  have hcd_ne0 : c ≠ 0 := by
    intro hc0; subst hc0
    have hrab : r = a * b := by linarith
    have hab : (a < 0 ↔ b < 0) ↔ 0 < a * b := by
      rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
      · simp [ha', hb', mul_pos_of_neg_of_neg ha' hb']
      · simp [ha', not_lt.mpr hb'.le, not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le]
      · simp [not_lt.mpr ha'.le, hb', not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le]
      · simp [not_lt.mpr ha'.le, not_lt.mpr hb'.le, mul_pos ha' hb']
    have := h1.symm.trans hab; omega
  have hneg : decide (-c < 0) = !decide (c < 0) := by
    rcases lt_or_gt_of_ne hcd_ne0 with h | h
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  rw [hneg] at hsub
  cases hC : decide (c < 0) <;> cases hD : decide (d < 0) <;> cases hR : decide (r < 0) <;>
    simp [hC, hD, hR] at hsub ⊢

private lemma odd_mul_mod4_eq_three_iff {a b : ℕ} {ba bb : Bool}
    (ha : Odd a) (hb : Odd b) (hba : a % 4 = 3 ↔ ba = true) (hbb : b % 4 = 3 ↔ bb = true) :
    (a * b) % 4 = 3 ↔ (ba != bb) = true := by
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by rcases ha with ⟨t, ht⟩; omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by rcases hb with ⟨t, ht⟩; omega
  rw [Nat.mul_mod]
  rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4 <;>
    (rw [ha4] at hba; rw [hb4] at hbb; rw [ha4, hb4]; cases ba <;> cases bb <;> simp_all)

/-- Helper: `jacobiSym (-1) n` for odd `n` equals `1` if `n % 4 = 1`, `-1` if `n % 4 = 3`. -/
private lemma jacobiSym_neg_one_ite {n : ℕ} (hn : Odd n) :
    jacobiSym (-1) n = if n % 4 = 1 then 1 else -1 := by
  rw [jacobiSym.at_neg_one hn]
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn with ⟨t, ht⟩; omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4]; simp [h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4]; simp [h4]

/-- Helper: `jacobiSym 2 n` for odd `n` equals `1` if `n % 8 = 1 ∨ n % 8 = 7`, else `-1`. -/
private lemma jacobiSym_two_ite {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n = if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1 := by
  rw [jacobiSym.at_two hn]
  have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by rcases hn with ⟨t, ht⟩; omega
  rcases h8 with h | h | h | h
  · have hZ : (n : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, h]; norm_num
    rw [hZ]; simp only [h, true_or, ↓reduceIte]; decide
  · have hZ : (n : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, h]; norm_num
    rw [hZ]; simp only [h, show ¬ ((3 : ℕ) = 1 ∨ (3 : ℕ) = 7) by decide, ↓reduceIte]; decide
  · have hZ : (n : ZMod 8) = 5 := by rw [← ZMod.natCast_mod, h]; norm_num
    rw [hZ]; simp only [h, show ¬ ((5 : ℕ) = 1 ∨ (5 : ℕ) = 7) by decide, ↓reduceIte]; decide
  · have hZ : (n : ZMod 8) = 7 := by rw [← ZMod.natCast_mod, h]; norm_num
    rw [hZ]; simp only [h, or_true, ↓reduceIte]; decide

/-- Helper: quadratic reciprocity between odd positive naturals `a, b` with explicit mod-4 sign. -/
private lemma jacobiSym_qr_ite {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    jacobiSym (a : ℤ) b = (if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1) * jacobiSym (b : ℤ) a := by
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by rcases ha with ⟨t, ht⟩; omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by rcases hb with ⟨t, ht⟩; omega
  rcases ha4 with ha4 | ha4 <;> rcases hb4 with hb4 | hb4
  · simp only [ha4, hb4, show ¬ ((1 : ℕ) = 3 ∧ (1 : ℕ) = 3) by decide, ↓reduceIte, one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four ha4 hb
  · rw [show (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) = 1 by simp [ha4], one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four ha4 hb
  · rw [show (if a % 4 = 3 ∧ b % 4 = 3 then (-1 : ℤ) else 1) = 1 by simp [hb4], one_mul]
    exact (jacobiSym.quadratic_reciprocity_one_mod_four hb4 ha).symm
  · simp only [ha4, hb4, and_self, ↓reduceIte]
    rw [jacobiSym.quadratic_reciprocity_three_mod_four ha4 hb4]; ring

/-- Helper: `jacobiSym z n = (if z < 0 ∧ n % 4 = 3 then -1 else 1) * jacobiSym z.natAbs n`. -/
private lemma jacobiSym_int_eq_sgn_natAbs (z : ℤ) {n : ℕ} (hn : Odd n) :
    jacobiSym z n = (if z < 0 ∧ n % 4 = 3 then -1 else 1) * jacobiSym (z.natAbs : ℤ) n := by
  by_cases hz : z < 0
  · have heq : z = -1 * (z.natAbs : ℤ) := by linarith [Int.ofNat_natAbs_of_nonpos hz.le]
    conv_lhs => rw [heq]
    rw [jacobiSym.mul_left, jacobiSym_neg_one_ite hn]
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn with ⟨t, ht⟩; omega
    rcases h4 with h4 | h4 <;> simp [hz, h4]
  · push Not at hz
    rw [Int.natAbs_of_nonneg hz]; simp [not_lt.mpr hz]

/-- Easy case of FI Lemma 2: when `IsPrimary u`, `IsPrimary v`, `IsPrimitive (u * v)`,
and `Int.gcd u.re v.im = 1`. -/
private lemma gSpin_mul_eq_spinSign_coprime {u v : GaussianInt}
    (hu : IsPrimary u) (hv : IsPrimary v) (hu_prim : IsPrimitive u) (hv_prim : IsPrimitive v)
    (hw_prim : IsPrimitive (u * v)) (hcop : Int.gcd u.re v.im = 1) :
    gSpin (u * v) = spinSign u v * gSpin u * gSpin v * gQuad u (star v) := by
  set w := u * v
  have hw : IsPrimary w := isPrimary_mul hu hv
  have hu_odd := odd_norm_of_isPrimary hu
  have hv_odd := odd_norm_of_isPrimary hv
  have hw_odd := odd_norm_of_isPrimary hw
  have hu1_odd : Odd u.re.natAbs := odd_natAbs_of_emod2 hu.1
  have hv1_odd : Odd v.re.natAbs := odd_natAbs_of_emod2 hv.1
  have hw1_odd : Odd w.re.natAbs := odd_natAbs_of_emod2 hw.1
  by_cases hv20 : v.im = 0
  · have hv_re_na : v.re.natAbs = 1 := by
      have : Int.gcd v.re 0 = 1 := by rwa [← hv20]
      simpa using this
    have hv_eq1 : v = 1 := by
      have hre1 : v.re = 1 := by
        have h4 := hv.2.2; rw [hv20, add_zero] at h4; omega
      exact Zsqrtd.ext hre1 hv20
    subst hv_eq1
    have hstar1 : star (1 : GaussianInt) = 1 := by ext <;> simp
    have hsp1 : gSpin 1 = 1 := by unfold gSpin; simp
    have hss : spinSign u 1 = 1 := by
      unfold spinSign; simp only [mul_one, show ¬ ((1 : GaussianInt).re < 0) by decide, decide_false]
      cases decide (u.re < 0) <;> norm_num
    dsimp only [w]; rw [mul_one, hss, hsp1, hstar1, gQuad_one_right]; ring
  · -- Now `v.im ≠ 0`! Notice `Int.gcd u.re w.re = 1`:
    have hcop_uw : Int.gcd u.re w.re.natAbs = 1 := by
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hpu : (p : ℤ) ∣ u.re := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))).trans Int.natAbs_dvd_self
      have hpw : (p : ℤ) ∣ w.re := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_right _ _))).trans Int.natAbs_dvd_self
      have hp_uv : (p : ℤ) ∣ u.im * v.im := by
        have : u.im * v.im = u.re * v.re - w.re := by dsimp only [w]; rw [gmul_re]; ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_left hpu _) hpw
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hp_uv with hpu2 | hpv2
      · have h1 : (p : ℤ) ∣ (Int.gcd u.re u.im : ℤ) := Int.dvd_coe_gcd hpu hpu2
        have h2 : Int.gcd u.re u.im = 1 := hu_prim
        rw [h2, Nat.cast_one] at h1; have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
      · have h1 : (p : ℤ) ∣ (Int.gcd u.re v.im : ℤ) := Int.dvd_coe_gcd hpu hpv2
        rw [hcop, Nat.cast_one] at h1; have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
    have hstep1 : jacobiSym u.re w.re.natAbs * gSpin w =
        jacobiSym u.norm w.re.natAbs * jacobiSym v.im w.re.natAbs := by
      have hmod : (u.re * w.im) % (w.re.natAbs : ℤ) = (u.norm * v.im) % (w.re.natAbs : ℤ) := by
        rcases Int.natAbs_dvd_self (a := w.re) with ⟨q, hq⟩
        have hid : u.re * w.im = u.norm * v.im + (w.re.natAbs : ℤ) * (q * u.im) := by
          dsimp only [w] at hq ⊢; rw [gnorm_eq, gmul_im]
          have hq' : u.re * v.re - u.im * v.im = (u * v).re.natAbs * q := by rw [← gmul_re]; exact hq
          linear_combination u.im * hq'
        rw [hid, Int.add_mul_emod_self_left]
      have hj := jacobiSym.mod_left' hmod
      rw [jacobiSym.mul_left, jacobiSym.mul_left] at hj
      exact hj
    have huw_sq : jacobiSym u.re w.re.natAbs ^ 2 = 1 := jacobiSym.sq_one hcop_uw
    have hstep1' : gSpin w = jacobiSym u.norm w.re.natAbs * jacobiSym u.re w.re.natAbs *
        jacobiSym v.im w.re.natAbs := by
      calc gSpin w = 1 * gSpin w := (one_mul _).symm
        _ = jacobiSym u.re w.re.natAbs ^ 2 * gSpin w := by rw [huw_sq]
        _ = jacobiSym u.re w.re.natAbs * (jacobiSym u.re w.re.natAbs * gSpin w) := by ring
        _ = jacobiSym u.re w.re.natAbs * (jacobiSym u.norm w.re.natAbs * jacobiSym v.im w.re.natAbs) := by rw [hstep1]
        _ = _ := by ring
    have hstep2 : jacobiSym u.norm w.re.natAbs = gQuad u (star v) := by
      have hun_mod4 : u.norm.natAbs % 4 = 1 := gnorm_mod_four_eq_one_of_odd hu_odd
      have hun_cast : (u.norm.natAbs : ℤ) = u.norm := Int.natAbs_of_nonneg (gnorm_nonneg u)
      have hun_na_odd : Odd u.norm.natAbs := odd_norm_natAbs_of_odd hu_odd
      have hvn_na_odd : Odd v.norm.natAbs := odd_norm_natAbs_of_odd hv_odd
      have : NeZero u.norm.natAbs := neZero_of_odd hun_na_odd
      have : NeZero v.norm.natAbs := neZero_of_odd hvn_na_odd
      have h1 : jacobiSym u.norm w.re.natAbs = jacobiSym w.re u.norm.natAbs := by
        rw [← hun_cast, jacobiSym.quadratic_reciprocity_one_mod_four hun_mod4 hw1_odd,
            Int.natAbs_natCast, jacobiSym_int_eq_sgn_natAbs w.re hun_na_odd]
        have hnot3 : ¬ (w.re < 0 ∧ u.norm.natAbs % 4 = 3) := by omega
        simp [hnot3]
      have h2 : gQuad u (star v) = jacobiSym w.re v.norm.natAbs := by
        have hsv_prim : IsPrimitive (star v) := by
          unfold IsPrimitive; rw [gstar_re, gstar_im, Int.gcd_neg]; exact hv_prim
        rw [gQuad_of_primitive u hsv_prim, star_star, norm_star_eq]
      have h3 : jacobiSym w.re u.norm.natAbs = jacobiSym w.re v.norm.natAbs := by
        have hprod : jacobiSym w.re u.norm.natAbs * jacobiSym w.re v.norm.natAbs = 1 := by
          rw [← jacobiSym.mul_right]
          have hna : u.norm.natAbs * v.norm.natAbs = w.norm.natAbs := by
            rw [Zsqrtd.norm_mul, Int.natAbs_mul]
          rw [hna]
          exact jacobiSym_re_norm_eq_one hw_prim hw_odd hw.1
        rcases jacobiSym.trichotomy w.re u.norm.natAbs with hA | hA | hA <;>
          rcases jacobiSym.trichotomy w.re v.norm.natAbs with hB | hB | hB <;> simp_all
      rw [h1, h2, h3]
    have hstep3 : jacobiSym u.re w.re.natAbs =
        (if u.re < 0 ∧ w.re.natAbs % 4 = 3 then -1 else 1) *
        (if u.re.natAbs % 4 = 3 ∧ w.re.natAbs % 4 = 3 then -1 else 1) *
        (if w.re < 0 ∧ u.re.natAbs % 4 = 3 then -1 else 1) *
        (if u.re.natAbs % 4 = 1 then 1 else -1) *
        gSpin u * jacobiSym v.im u.re.natAbs := by
      rw [jacobiSym_int_eq_sgn_natAbs u.re hw1_odd, jacobiSym_qr_ite hu1_odd hw1_odd]
      have hrew : jacobiSym (w.re.natAbs : ℤ) u.re.natAbs =
          (if w.re < 0 ∧ u.re.natAbs % 4 = 3 then -1 else 1) * jacobiSym w.re u.re.natAbs := by
        have h := jacobiSym_int_eq_sgn_natAbs w.re hu1_odd
        split_ifs at h ⊢ <;> linarith
      have hmod : w.re % (u.re.natAbs : ℤ) = (-1 * u.im * v.im) % (u.re.natAbs : ℤ) := by
        rcases Int.natAbs_dvd_self (a := u.re) with ⟨q, hq⟩
        have hid : w.re = -1 * u.im * v.im + (u.re.natAbs : ℤ) * (q * v.re) := by
          dsimp only [w]; rw [gmul_re]; conv_lhs => rw [hq]
          ring
        rw [hid, Int.add_mul_emod_self_left]
      rw [hrew, jacobiSym.mod_left' hmod, jacobiSym.mul_left, jacobiSym.mul_left,
          jacobiSym_neg_one_ite hu1_odd]
      unfold gSpin; ring
    set e := v.im.natAbs.factorization 2
    set m := v.im.natAbs / 2 ^ e
    have h2e_dvd : 2 ^ e ∣ v.im.natAbs := Nat.ordProj_dvd _ 2
    have hv2_fac : v.im.natAbs = 2 ^ e * m := (Nat.mul_div_cancel' h2e_dvd).symm
    have hv2_ne0 : v.im.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv20
    have hm_odd : Odd m := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp (fun h2 =>
      Nat.not_dvd_ordCompl Nat.prime_two hv2_ne0 (Nat.dvd_of_mod_eq_zero h2)))
    have he_ge1 : 1 ≤ e := by
      have h2dvd : 2 ∣ v.im.natAbs := by
        have h1 : (v.im.natAbs : ℤ) % 2 = 0 := by
          have hv21 : v.im % 2 = 0 := hv.2.1
          rcases le_total 0 v.im with h | h
          · rw [Int.natAbs_of_nonneg h]; exact hv21
          · have : (v.im.natAbs : ℤ) = -v.im := by linarith [Int.ofNat_natAbs_of_nonpos h]
            omega
        exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast h1)
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hv2_ne0).mp h2dvd
    have huw_odd : Odd (u.re.natAbs * w.re.natAbs) := hu1_odd.mul hw1_odd
    have hstep4_m : jacobiSym (m : ℤ) (u.re.natAbs * w.re.natAbs) =
        (if m % 4 = 3 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then -1 else 1) *
        (if (u.re * w.re < 0) ∧ m % 4 = 3 then -1 else 1) *
        (if v.re < 0 ∧ m % 4 = 3 then -1 else 1) *
        (if m % 4 = 3 ∧ v.re.natAbs % 4 = 3 then -1 else 1) *
        jacobiSym (m : ℤ) v.re.natAbs := by
      rw [jacobiSym_qr_ite hm_odd huw_odd]
      have hnat_mul : ((u.re.natAbs * w.re.natAbs : ℕ) : ℤ) = ((u.re * w.re).natAbs : ℤ) := by
        rw [Int.natAbs_mul, Nat.cast_mul]
      rw [hnat_mul]
      have hrew1 : jacobiSym ((u.re * w.re).natAbs : ℤ) m =
          (if u.re * w.re < 0 ∧ m % 4 = 3 then -1 else 1) * jacobiSym (u.re * w.re) m := by
        have h := jacobiSym_int_eq_sgn_natAbs (u.re * w.re) hm_odd
        split_ifs at h ⊢ <;> linarith
      have hm_dvd_v2 : (m : ℤ) ∣ v.im :=
        (Int.ofNat_dvd.mpr ⟨2 ^ e, by rw [hv2_fac, mul_comm]⟩).trans Int.natAbs_dvd_self
      have hmod_m : (u.re * w.re) % (m : ℤ) = (u.re ^ 2 * v.re) % (m : ℤ) := by
        rcases hm_dvd_v2 with ⟨q, hq⟩
        have hid : u.re * w.re = u.re ^ 2 * v.re + (m : ℤ) * (-(u.re * u.im * q)) := by
          dsimp only [w]; rw [gmul_re, hq]; ring
        rw [hid, Int.add_mul_emod_self_left]
      have hcop_um : Int.gcd u.re m = 1 := by
        have h1 : Nat.Coprime u.re.natAbs v.im.natAbs := hcop
        have h2 : Nat.Coprime u.re.natAbs m := h1.coprime_dvd_right ⟨2 ^ e, by rw [hv2_fac, mul_comm]⟩
        rw [Int.gcd_def, Int.natAbs_natCast]; exact h2
      rw [hrew1, jacobiSym.mod_left' hmod_m, jacobiSym.mul_left, jacobiSym_sq_left_eq_one hcop_um, one_mul,
          jacobiSym_int_eq_sgn_natAbs v.re hm_odd, jacobiSym_qr_ite hv1_odd hm_odd]
      have hsw : (v.re.natAbs % 4 = 3 ∧ m % 4 = 3) ↔ (m % 4 = 3 ∧ v.re.natAbs % 4 = 3) := and_comm
      simp only [hsw]; ring
    have hv_spin_exp : gSpin v =
        (if v.im < 0 ∧ v.re.natAbs % 4 = 3 then -1 else 1) *
        jacobiSym 2 v.re.natAbs ^ e * jacobiSym (m : ℤ) v.re.natAbs := by
      unfold gSpin
      rw [jacobiSym_int_eq_sgn_natAbs v.im hv1_odd, hv2_fac, Nat.cast_mul, jacobiSym.mul_left,
          Nat.cast_pow, jacobiSym.pow_left]
      ring
    have : NeZero u.re.natAbs := neZero_of_odd hu1_odd
    have : NeZero v.re.natAbs := neZero_of_odd hv1_odd
    have : NeZero w.re.natAbs := neZero_of_odd hw1_odd
    have : NeZero (u.re.natAbs * w.re.natAbs) := neZero_of_odd huw_odd
    have hv_uw_exp : jacobiSym v.im u.re.natAbs * jacobiSym v.im w.re.natAbs =
        (if v.im < 0 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then -1 else 1) *
        jacobiSym 2 (u.re.natAbs * w.re.natAbs) ^ e * jacobiSym (m : ℤ) (u.re.natAbs * w.re.natAbs) := by
      rw [← jacobiSym.mul_right, jacobiSym_int_eq_sgn_natAbs v.im huw_odd, hv2_fac, Nat.cast_mul,
          jacobiSym.mul_left, Nat.cast_pow, jacobiSym.pow_left]
      ring
    have h2_v_sq : jacobiSym 2 v.re.natAbs ^ 2 = 1 := by
      refine jacobiSym.sq_one ?_
      rw [Int.gcd_def, show (2 : ℤ).natAbs = 2 by rfl]
      exact Nat.coprime_two_left.mpr hv1_odd
    have h2_rel : jacobiSym 2 (u.re.natAbs * w.re.natAbs) ^ e =
        (if Odd e then jacobiSym 2 (u.re.natAbs * w.re.natAbs * v.re.natAbs) else 1) *
        jacobiSym 2 v.re.natAbs ^ e := by
      rw [jacobiSym.mul_right (2 : ℤ) (u.re.natAbs * w.re.natAbs) v.re.natAbs]
      have hpow : ∀ (a : ℤ), a ^ 2 = 1 → a ^ e = if Odd e then a else 1 := fun a ha => by
        rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
        · simp only [Nat.not_odd_iff_even.mpr ⟨k, hk⟩, ↓reduceIte]
          rw [hk, ← two_mul, pow_mul, ha, one_pow]
        · simp only [show Odd e from ⟨k, hk⟩, ↓reduceIte]
          rw [hk, pow_succ, pow_mul, ha, one_pow, one_mul]
      have h2_uw_sq : jacobiSym 2 (u.re.natAbs * w.re.natAbs) ^ 2 = 1 := by
        refine jacobiSym.sq_one ?_
        rw [Int.gcd_def, show (2 : ℤ).natAbs = 2 by rfl]
        exact Nat.coprime_two_left.mpr huw_odd
      rw [hpow _ h2_uw_sq, hpow _ h2_v_sq]
      split_ifs
      · calc jacobiSym 2 (u.re.natAbs * w.re.natAbs)
            = jacobiSym 2 (u.re.natAbs * w.re.natAbs) * 1 := (mul_one _).symm
          _ = jacobiSym 2 (u.re.natAbs * w.re.natAbs) * jacobiSym 2 v.re.natAbs ^ 2 := by rw [h2_v_sq]
          _ = _ := by ring
      · ring
    have h2_prod : (if Odd e then jacobiSym 2 (u.re.natAbs * w.re.natAbs * v.re.natAbs) else 1) =
        if e = 1 ∧ u.im % 4 = 2 then -1 else 1 := by
      have huvw_odd : Odd (u.re.natAbs * w.re.natAbs * v.re.natAbs) := huw_odd.mul hv1_odd
      rw [jacobiSym_two_ite huvw_odd]
      have hmod8_sgn : ∀ z : ℤ, Odd z.natAbs →
          ((z.natAbs % 8 = 1 ∨ z.natAbs % 8 = 7) ↔ (z % 8 = 1 ∨ z % 8 = 7)) := fun z _ => by
        rcases le_total 0 z with h | h
        · have : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg h; omega
        · have : (z.natAbs : ℤ) = -z := by linarith [Int.ofNat_natAbs_of_nonpos h]
          omega
      have hprod_na : u.re.natAbs * w.re.natAbs * v.re.natAbs = (u.re * v.re * w.re).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_mul]; ring
      have hsq_mod8 : (u.re * v.re) ^ 2 % 8 = 1 := by
        have h1 : (u.re * v.re) % 2 = 1 := by
          rw [Int.mul_emod, hu.1, hv.1]; norm_num
        have h8 : (u.re * v.re) % 8 = 1 ∨ (u.re * v.re) % 8 = 3 ∨
                  (u.re * v.re) % 8 = 5 ∨ (u.re * v.re) % 8 = 7 := by omega
        rcases h8 with h | h | h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)
      have hrew_uvw : u.re * v.re * w.re = (u.re * v.re) ^ 2 - (u.re * v.re) * (u.im * v.im) := by
        dsimp only [w]; rw [gmul_re]; ring
      have huvw_iff : ((u.re.natAbs * w.re.natAbs * v.re.natAbs) % 8 = 1 ∨
          (u.re.natAbs * w.re.natAbs * v.re.natAbs) % 8 = 7) ↔
          ((u.re * v.re * w.re) % 8 = 1 ∨ (u.re * v.re * w.re) % 8 = 7) := by
        rw [hprod_na]; exact hmod8_sgn _ (by rwa [← hprod_na])
      simp only [huvw_iff]
      by_cases he1 : e = 1
      · have hodd_e : Odd e := ⟨0, by omega⟩
        simp only [hodd_e, ↓reduceIte]
        have hv2_mod4 : v.im % 4 = 2 := by
          have : v.im.natAbs % 4 = 2 := by rw [hv2_fac, he1]; rcases hm_odd with ⟨t, ht⟩; omega
          rcases le_total 0 v.im with h | h
          · have : (v.im.natAbs : ℤ) = v.im := Int.natAbs_of_nonneg h; omega
          · have : (v.im.natAbs : ℤ) = -v.im := by linarith [Int.ofNat_natAbs_of_nonpos h]
            omega
        have hu2_4 : u.im % 4 = 0 ∨ u.im % 4 = 2 := by have := hu.2.1; omega
        rcases hu2_4 with hu2_4 | hu2_4
        · have h8dvd : (u.im * v.im) % 8 = 0 := by
            rcases Int.dvd_of_emod_eq_zero hu2_4 with ⟨k1, hk1⟩
            have h2d : 2 ∣ v.im := Int.dvd_of_emod_eq_zero hv.2.1
            rcases h2d with ⟨k2, hk2⟩
            rw [hk1, hk2]; ring_nf; omega
          have hmod1 : (u.re * v.re * w.re) % 8 = 1 := by
            rw [hrew_uvw, Int.sub_emod, hsq_mod8, Int.mul_emod (u.re * v.re), h8dvd]; norm_num
          simp [hmod1, hu2_4]
        · have h4mod8 : (u.im * v.im) % 8 = 4 := by
            have hk1 : ∃ k1, u.im = 4 * k1 + 2 := ⟨u.im / 4, by omega⟩
            have hk2 : ∃ k2, v.im = 4 * k2 + 2 := ⟨v.im / 4, by omega⟩
            rcases hk1 with ⟨k1, hk1⟩; rcases hk2 with ⟨k2, hk2⟩
            rw [hk1, hk2]
            have : (4 * k1 + 2) * (4 * k2 + 2) = 4 + 8 * (2 * k1 * k2 + k1 + k2) := by ring
            rw [this, Int.add_mul_emod_self_left]; norm_num
          have hprod4 : ((u.re * v.re) * (u.im * v.im)) % 8 = 4 := by
            have h1 : (u.re * v.re) % 2 = 1 := by rw [Int.mul_emod, hu.1, hv.1]; norm_num
            rw [Int.mul_emod, h4mod8]; omega
          have hmod5 : (u.re * v.re * w.re) % 8 = 5 := by
            rw [hrew_uvw, Int.sub_emod, hsq_mod8, hprod4]; norm_num
          simp [hmod5, he1, hu2_4]
      · have he2 : 2 ≤ e := by omega
        have hv2_4 : (4 : ℤ) ∣ v.im := by
          have h4n : 4 ∣ v.im.natAbs := dvd_trans (show 4 ∣ 2 ^ e by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he2
            rw [hd, pow_add]; exact ⟨2 ^ d, by norm_num⟩) h2e_dvd
          exact (Int.ofNat_dvd.mpr h4n).trans Int.natAbs_dvd_self
        have h8dvd : (u.im * v.im) % 8 = 0 := by
          rcases Int.dvd_of_emod_eq_zero hu.2.1 with ⟨k1, hk1⟩
          rcases hv2_4 with ⟨k2, hk2⟩
          rw [hk1, hk2]; ring_nf; omega
        have hmod1 : (u.re * v.re * w.re) % 8 = 1 := by
          rw [hrew_uvw, Int.sub_emod, hsq_mod8, Int.mul_emod (u.re * v.re), h8dvd]; norm_num
        simp [he1, hmod1]
    rw [hstep1', hstep2, hstep3]
    have hcomb : jacobiSym v.im u.re.natAbs * jacobiSym v.im w.re.natAbs =
        (if v.im < 0 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then -1 else 1) *
        (if e = 1 ∧ u.im % 4 = 2 then -1 else 1) *
        (if m % 4 = 3 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then -1 else 1) *
        (if (u.re * w.re < 0) ∧ m % 4 = 3 then -1 else 1) *
        (if v.re < 0 ∧ m % 4 = 3 then -1 else 1) *
        (if m % 4 = 3 ∧ v.re.natAbs % 4 = 3 then -1 else 1) *
        (if v.im < 0 ∧ v.re.natAbs % 4 = 3 then -1 else 1) * gSpin v := by
      rw [hv_uw_exp, h2_rel, h2_prod, hstep4_m, hv_spin_exp]
      have hsq1 : (if v.im < 0 ∧ v.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
      linear_combination -(jacobiSym (m : ℤ) v.re.natAbs * jacobiSym 2 v.re.natAbs ^ e *
        (if v.im < 0 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then (-1 : ℤ) else 1) *
        (if e = 1 ∧ u.im % 4 = 2 then (-1 : ℤ) else 1) *
        (if m % 4 = 3 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then (-1 : ℤ) else 1) *
        (if u.re * w.re < 0 ∧ m % 4 = 3 then (-1 : ℤ) else 1) *
        (if v.re < 0 ∧ m % 4 = 3 then (-1 : ℤ) else 1) *
        (if m % 4 = 3 ∧ v.re.natAbs % 4 = 3 then (-1 : ℤ) else 1)) * hsq1
    have hfinal_sign :
        (if u.re < 0 ∧ w.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) *
        (if u.re.natAbs % 4 = 3 ∧ w.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) *
        (if w.re < 0 ∧ u.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) *
        (if u.re.natAbs % 4 = 1 then (1 : ℤ) else -1) *
        (if v.im < 0 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then (-1 : ℤ) else 1) *
        (if e = 1 ∧ u.im % 4 = 2 then (-1 : ℤ) else 1) *
        (if m % 4 = 3 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3 then (-1 : ℤ) else 1) *
        (if (u.re * w.re < 0) ∧ m % 4 = 3 then (-1 : ℤ) else 1) *
        (if v.re < 0 ∧ m % 4 = 3 then (-1 : ℤ) else 1) *
        (if m % 4 = 3 ∧ v.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) *
        (if v.im < 0 ∧ v.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) = spinSign u v := by
      have hw_mod4 : w.re % 4 = (u.re * v.re) % 4 := by
        dsimp only [w]; rw [gmul_re]
        rcases Int.dvd_of_emod_eq_zero hu.2.1 with ⟨k1, hk1⟩
        rcases Int.dvd_of_emod_eq_zero hv.2.1 with ⟨k2, hk2⟩
        rw [hk1, hk2]
        have : u.re * v.re - 2 * k1 * (2 * k2) = u.re * v.re + 4 * (-k1 * k2) := by ring
        rw [this, Int.add_mul_emod_self_left]
      have hu2_iff : u.im % 4 = 2 ↔ u.re % 4 = 3 := by
        have := hu.1; have := hu.2.1; have := hu.2.2; omega
      have he1_iff : e = 1 ↔ v.re % 4 = 3 := by
        have h1 : v.im % 4 = 2 ↔ v.re % 4 = 3 := by
          have := hv.1; have := hv.2.1; have := hv.2.2; omega
        rw [← h1]
        constructor
        · intro he1
          have : v.im.natAbs % 4 = 2 := by rw [hv2_fac, he1]; rcases hm_odd with ⟨t, ht⟩; omega
          rcases le_total 0 v.im with h | h
          · have : (v.im.natAbs : ℤ) = v.im := Int.natAbs_of_nonneg h; omega
          · have : (v.im.natAbs : ℤ) = -v.im := by linarith [Int.ofNat_natAbs_of_nonpos h]
            omega
        · intro hv2_2
          by_contra hne1
          have he2 : 2 ≤ e := by omega
          have h4n : 4 ∣ v.im.natAbs := dvd_trans (show 4 ∣ 2 ^ e by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he2
            rw [hd, pow_add]; exact ⟨2 ^ d, by norm_num⟩) h2e_dvd
          have h4z : (4 : ℤ) ∣ v.im := (Int.ofNat_dvd.mpr h4n).trans Int.natAbs_dvd_self
          rcases h4z with ⟨k, hk⟩; omega
      have hw_def : w.re = u.re * v.re - u.im * v.im := gmul_re u v
      have hu1_nz : u.re ≠ 0 := by have := hu.1; omega
      have hv1_nz : v.re ≠ 0 := by have := hv.1; omega
      have hw1_nz : w.re ≠ 0 := by have := hw.1; omega
      have huw_sgn : (u.re * w.re < 0) ↔ ((u.re < 0) ≠ (w.re < 0)) := by
        constructor
        · intro h
          by_cases hu0 : u.re < 0 <;> by_cases hw0 : w.re < 0
          · exact absurd (mul_pos_of_neg_of_neg hu0 hw0) (not_lt.mpr h.le)
          · simp [hu0, hw0]
          · simp [hu0, hw0]
          · exact absurd (mul_nonneg (not_lt.mp hu0) (not_lt.mp hw0)) (not_le.mpr h)
        · intro h
          by_cases hu0 : u.re < 0 <;> by_cases hw0 : w.re < 0
          · simp [hu0, hw0] at h
          · exact mul_neg_of_neg_of_pos hu0 (by omega)
          · exact mul_neg_of_pos_of_neg (by omega) hw0
          · simp [hu0, hw0] at h
      have hna3 : ∀ z : ℤ, z % 2 = 1 →
          (z.natAbs % 4 = 3 ↔ (decide (z < 0) != decide (z % 4 = 3)) = true) := fun z hz => by
        rcases lt_or_ge z 0 with h | h
        · have : (z.natAbs : ℤ) = -z := by linarith [Int.ofNat_natAbs_of_nonpos h.le]
          have h4 : z % 4 = 1 ∨ z % 4 = 3 := by omega
          rcases h4 with h4 | h4 <;> simp [h, h4] <;> omega
        · have : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg h
          have h4 : z % 4 = 1 ∨ z % 4 = 3 := by omega
          rcases h4 with h4 | h4 <;> simp [not_lt.mpr h, h4] <;> omega
      have hna1 : (u.re.natAbs % 4 = 1) ↔ ((!(decide (u.re < 0) != decide (u.re % 4 = 3))) = true) := by
        have h3 := hna3 u.re hu.1
        have h14 : u.re.natAbs % 4 = 1 ∨ u.re.natAbs % 4 = 3 := by rcases hu1_odd with ⟨t, ht⟩; omega
        cases hb : (decide (u.re < 0) != decide (u.re % 4 = 3))
        · rw [hb] at h3; simp only [Bool.not_false, iff_true]; simp only [Bool.false_eq_true, iff_false] at h3; omega
        · rw [hb] at h3; simp only [Bool.not_true, Bool.false_eq_true, iff_false]; simp only [iff_true] at h3; omega
      have hrw3 : decide (w.re % 4 = 3) = (decide (u.re % 4 = 3) != decide (v.re % 4 = 3)) := by
        have hu4 : u.re % 4 = 1 ∨ u.re % 4 = 3 := by have := hu.1; omega
        have hv4 : v.re % 4 = 1 ∨ v.re % 4 = 3 := by have := hv.1; omega
        have hw4 : w.re % 4 = (u.re % 4 * (v.re % 4)) % 4 := by rw [hw_mod4, Int.mul_emod]
        rcases hu4 with hu4 | hu4 <;> rcases hv4 with hv4 | hv4 <;> (rw [hu4, hv4] at hw4; norm_num at hw4; simp [hu4, hv4, hw4])
      have hauw3 : ((u.re.natAbs * w.re.natAbs) % 4 = 3) ↔
          (((decide (u.re < 0) != decide (u.re % 4 = 3)) != (decide (w.re < 0) != decide (w.re % 4 = 3))) = true) :=
        odd_mul_mod4_eq_three_iff hu1_odd hw1_odd (hna3 u.re hu.1) (hna3 w.re hw.1)
      have hcond : (((decide (u.re < 0) == decide (v.re < 0)) == decide (w.re < 0)) = true) →
          (((decide (u.im < 0) == decide (v.im < 0)) == decide (w.re < 0)) = true) :=
        sub_mul_sign_cond hw_def hu1_nz hv1_nz hw1_nz hv20
      set bu := decide (u.re < 0); set bv := decide (v.re < 0); set bw := decide (w.re < 0)
      set bu2 := decide (u.im < 0); set bv2 := decide (v.im < 0)
      set ru3 := decide (u.re % 4 = 3); set rv3 := decide (v.re % 4 = 3); set rm3 := decide (m % 4 = 3)
      set rw3 := ru3 != rv3; set au3 := bu != ru3; set av3 := bv != rv3
      set aw3 := bw != rw3; set auw3 := au3 != aw3
      have hbool := hfinal_sign_bool bu bv bw bu2 bv2 ru3 rv3 rm3 hcond
      rw [spinSign_eq_bool, ← hbool]
      have hb : ∀ (P : Prop) [Decidable P] (q : Bool) (a b : ℤ), (P ↔ q = true) →
          (if P then a else b) = (if q then a else b) := fun P _ q a b h => by
        by_cases hP : P
        · simp only [hP, h.mp hP, ↓reduceIte]
        · have hq : q = false := by cases q; rfl; exact absurd (h.mpr rfl) hP
          simp only [hP, hq, Bool.false_eq_true, ↓reduceIte]
      rw [hb (u.re < 0 ∧ w.re.natAbs % 4 = 3) (bu && aw3) (-1) 1 (by simp [bu, aw3, rw3, ru3, rv3, bw, hna3 w.re hw.1, hrw3]),
          hb (u.re.natAbs % 4 = 3 ∧ w.re.natAbs % 4 = 3) (au3 && aw3) (-1) 1 (by simp [au3, aw3, rw3, bu, bw, ru3, rv3, hna3 u.re hu.1, hna3 w.re hw.1, hrw3]),
          hb (w.re < 0 ∧ u.re.natAbs % 4 = 3) (bw && au3) (-1) 1 (by simp [bw, au3, bu, ru3, hna3 u.re hu.1]),
          hb (u.re.natAbs % 4 = 1) (!au3) 1 (-1) hna1,
          hb (v.im < 0 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3) (bv2 && auw3) (-1) 1 (by simp [bv2, auw3, au3, aw3, rw3, bu, bw, ru3, rv3, hauw3, hrw3]),
          hb (e = 1 ∧ u.im % 4 = 2) (rv3 && ru3) (-1) 1 (by simp [rv3, ru3, he1_iff, hu2_iff]),
          hb (m % 4 = 3 ∧ (u.re.natAbs * w.re.natAbs) % 4 = 3) (rm3 && auw3) (-1) 1 (by simp [rm3, auw3, au3, aw3, rw3, bu, bw, ru3, rv3, hauw3, hrw3]),
          hb (u.re * w.re < 0 ∧ m % 4 = 3) ((bu != bw) && rm3) (-1) 1 (by simp [bu, bw, rm3, huw_sgn]),
          hb (v.re < 0 ∧ m % 4 = 3) (bv && rm3) (-1) 1 (by simp [bv, rm3]),
          hb (m % 4 = 3 ∧ v.re.natAbs % 4 = 3) (rm3 && av3) (-1) 1 (by simp [rm3, av3, bv, rv3, hna3 v.re hv.1]),
          hb (v.im < 0 ∧ v.re.natAbs % 4 = 3) (bv2 && av3) (-1) 1 (by simp [bv2, av3, bv, rv3, hna3 v.re hv.1])]
    linear_combination gQuad u (star v) * gSpin u * (
      (if u.re < 0 ∧ w.re.natAbs % 4 = 3 then (-1 : ℤ) else 1) *
      (if u.re.natAbs % 4 = 3 ∧ w.re.natAbs % 4 = 3 then -1 else 1) *
      (if w.re < 0 ∧ u.re.natAbs % 4 = 3 then -1 else 1) *
      (if u.re.natAbs % 4 = 1 then 1 else -1)) * hcomb +
      gQuad u (star v) * gSpin u * gSpin v * hfinal_sign

/-- Helper: cocycle identity for `spinSign` with a positive-real, large-positive-imaginary
witness `t = ⟨1, 4 * k⟩` (`k > 0` large). -/
private lemma spinSign_cocycle_of_large_k {u v : GaussianInt} {k : ℤ}
    (hu : IsPrimary u) (hv : IsPrimary v) (_hu_prim : IsPrimitive u) (_hv_prim : IsPrimitive v)
    (_hw_prim : IsPrimitive (u * v))
    (hk_pos : 0 < k) (hk_v : |v.re| < 4 * k) (hk_w : |(u * v).re| < 4 * k)
    (hv2_ne : v.im ≠ 0) (hw2_ne : (u * v).im ≠ 0) :
    spinSign u v = spinSign u (v * ⟨1, 4 * k⟩) * spinSign ⟨1, 4 * k⟩ v * spinSign ⟨1, 4 * k⟩ (u * v) := by
  set t : GaussianInt := ⟨1, 4 * k⟩
  set w := u * v
  have ht1 : ¬ (t.re < 0) := by change ¬ ((1 : ℤ) < 0); omega
  have ht2 : ¬ (t.im < 0) := by change ¬ (4 * k < 0); omega
  have hvt_re : (v * t).re = v.re - 4 * k * v.im := by rw [gmul_re]; dsimp only [t]; ring
  have hwt_re : (w * t).re = w.re - 4 * k * w.im := by rw [gmul_re]; dsimp only [t]; ring
  have htv_re : (t * v).re = v.re - 4 * k * v.im := by rw [gmul_re]; dsimp only [t]; ring
  have htw_re : (t * w).re = w.re - 4 * k * w.im := by rw [gmul_re]; dsimp only [t]; ring
  have hvt_sgn : ((v * t).re < 0) ↔ ¬ (v.im < 0) := by
    rw [hvt_re]
    rcases lt_or_gt_of_ne hv2_ne with h | h
    · have : 4 * k * v.im ≤ -4 * k := by nlinarith
      have h1 := (abs_lt.mp hk_v).1
      constructor <;> intro <;> linarith
    · have : 4 * k ≤ 4 * k * v.im := by nlinarith
      have h2 := (abs_lt.mp hk_v).2
      constructor <;> intro <;> linarith
  have hwt_sgn : ((u * (v * t)).re < 0) ↔ ¬ (w.im < 0) := by
    rw [← mul_assoc]; change ((w * t).re < 0) ↔ _
    rw [hwt_re]
    rcases lt_or_gt_of_ne hw2_ne with h | h
    · have : 4 * k * w.im ≤ -4 * k := by nlinarith
      have h1 := (abs_lt.mp hk_w).1
      constructor <;> intro <;> linarith
    · have : 4 * k ≤ 4 * k * w.im := by nlinarith
      have h2 := (abs_lt.mp hk_w).2
      constructor <;> intro <;> linarith
  have htv_sgn : ((t * v).re < 0) ↔ ¬ (v.im < 0) := by
    rw [htv_re, ← hvt_re]; exact hvt_sgn
  have htw_sgn : ((t * w).re < 0) ↔ ¬ (w.im < 0) := by
    rw [htw_re, ← hwt_re]; exact (by rwa [← mul_assoc] at hwt_sgn)
  have hw_re_eq : w.re = u.re * v.re - u.im * v.im := gmul_re u v
  have hw_im_eq : w.im = u.re * v.im + u.im * v.re := gmul_im u v
  have hu1_nz : u.re ≠ 0 := by have := hu.1; omega
  have hv1_nz : v.re ≠ 0 := by have := hv.1; omega
  have hw1_nz : w.re ≠ 0 := by have : w.re % 2 = 1 := (isPrimary_mul hu hv).1; omega
  have hc1 : (((decide (u.re < 0) == decide (v.re < 0)) == decide (w.re < 0)) = true) →
      (((decide (u.im < 0) == decide (v.im < 0)) == decide (w.re < 0)) = true) :=
    sub_mul_sign_cond hw_re_eq hu1_nz hv1_nz hw1_nz hv2_ne
  have hc2 : (((decide (u.re < 0) == decide (v.im < 0)) == decide (w.im < 0)) = true) →
      (((decide (u.im < 0) != decide (v.re < 0)) == decide (w.im < 0)) = true) :=
    plus_mul_sign_cond hw_im_eq hu1_nz hv2_ne hw2_ne hv1_nz
  rw [spinSign_eq_bool u v, spinSign_eq_bool u (v * t), spinSign_eq_bool t v, spinSign_eq_bool t w]
  have h1 : decide (t.re < 0) = false := decide_eq_false ht1
  have h2 : decide (t.im < 0) = false := decide_eq_false ht2
  have h3 : decide ((v * t).re < 0) = !decide (v.im < 0) := by
    rw [decide_eq_decide.mpr hvt_sgn, decide_not]
  have h4 : decide ((u * (v * t)).re < 0) = !decide (w.im < 0) := by
    rw [decide_eq_decide.mpr hwt_sgn, decide_not]
  have h5 : decide ((t * v).re < 0) = !decide (v.im < 0) := by
    rw [decide_eq_decide.mpr htv_sgn, decide_not]
  have h6 : decide ((t * w).re < 0) = !decide (w.im < 0) := by
    rw [decide_eq_decide.mpr htw_sgn, decide_not]
  rw [h1, h2, h3, h4, h5, h6]
  exact spinSign_cocycle_bool _ _ _ _ _ _ hc1 hc2

/-- **Friedlander–Iwaniec (1998) Lemma 2 (unconditional)**:
for ALL primary primitive Gaussian integers `u, v : GaussianInt`,
`gSpin (u * v) = spinSign u v * gSpin u * gSpin v * gQuad u (star v)`. -/
theorem gSpin_mul_eq_spinSign {u v : GaussianInt}
    (hu : IsPrimary u) (hv : IsPrimary v) (hu_prim : IsPrimitive u) (hv_prim : IsPrimitive v) :
    gSpin (u * v) = spinSign u v * gSpin u * gSpin v * gQuad u (star v) := by
  set w := u * v
  have hw : IsPrimary w := isPrimary_mul hu hv
  have hu_odd := odd_norm_of_isPrimary hu
  have hv_odd := odd_norm_of_isPrimary hv
  have hw_odd := odd_norm_of_isPrimary hw
  by_cases hw_prim : IsPrimitive w
  · -- Case 2: `v.im = 0` or `w.im = 0` → trivial (`v = 1` or `w = 1`)!
    by_cases hv20 : v.im = 0
    · have hv_re_na : v.re.natAbs = 1 := by
        have : Int.gcd v.re 0 = 1 := by rwa [← hv20]
        simpa using this
      have hv_eq1 : v = 1 := Zsqrtd.ext (by
        have h4 : v.re % 4 = 1 := by have := hv.2.2; rw [hv20, add_zero] at this; exact this
        show v.re = 1; omega) hv20
      subst hv_eq1
      have hstar1 : star (1 : GaussianInt) = 1 := by ext <;> simp
      have hsp1 : gSpin 1 = 1 := by unfold gSpin; simp
      have hss : spinSign u 1 = 1 := by
        unfold spinSign; simp only [mul_one, show ¬ ((1 : GaussianInt).re < 0) by decide, decide_false]
        cases decide (u.re < 0) <;> norm_num
      dsimp only [w]; rw [mul_one, hss, hsp1, hstar1, gQuad_one_right]; ring
    · by_cases hw20 : w.im = 0
      · have hw_re_na : w.re.natAbs = 1 := by
          have : Int.gcd w.re 0 = 1 := by rwa [← hw20]
          simpa using this
        have hw_n1 : w.norm = 1 := by
          rw [gnorm_eq, hw20, zero_pow two_ne_zero, add_zero, ← Int.natAbs_sq, hw_re_na]; norm_num
        have hv_n1 : v.norm = 1 := by
          dsimp only [w] at hw_n1; rw [Zsqrtd.norm_mul] at hw_n1
          have hu_nn := gnorm_nonneg u; have hv_nn := gnorm_nonneg v
          have hu_pos : 1 ≤ u.norm := by
            have := ne_zero_of_odd_norm hu_odd
            rcases hu_odd with ⟨k, hk⟩; omega
          have hv_pos : 1 ≤ v.norm := by rcases hv_odd with ⟨k, hk⟩; omega
          nlinarith
        have hv_eq1 : v = 1 := eq_of_associated_primary hv isPrimary_one
          (associated_one_iff_isUnit.mpr (isUnit_iff_dvd_one.mpr ⟨star v, by rw [mul_star_eq_norm, hv_n1]; rfl⟩))
        exact absurd (by rw [hv_eq1]; rfl : v.im = 0) hv20
      · set P : ℕ := ∏ p ∈ u.re.natAbs.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ v.im), p
        have hP_pos : 0 < P := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
        set B : ℕ := 1 + v.re.natAbs + w.re.natAbs
        have hB_pos : 0 < B := by omega
        set kN : ℕ := 2 ^ B * u.norm.natAbs * v.norm.natAbs * P
        have hun_pos : 0 < u.norm.natAbs := by rcases odd_norm_natAbs_of_odd hu_odd with ⟨_, _⟩; omega
        have hvn_pos : 0 < v.norm.natAbs := by rcases odd_norm_natAbs_of_odd hv_odd with ⟨_, _⟩; omega
        have hkN_pos : 0 < kN := by positivity
        set k : ℤ := (kN : ℤ)
        set t : GaussianInt := ⟨1, 4 * k⟩
        have ht : IsPrimary t := by
          refine ⟨by change (1 : ℤ) % 2 = 1; norm_num, ?_, ?_⟩
          · change (4 * k) % 2 = 0; omega
          · change (1 + 4 * k) % 4 = 1; omega
        have ht_prim : IsPrimitive t := by
          unfold IsPrimitive; change Int.gcd 1 (4 * k) = 1; simp
        have h2B_gt : B < 2 ^ B := Nat.lt_two_pow_self
        have hk_gt : (B : ℤ) < k := by
          have hltN : B < kN := by
            have h1 : 0 < u.norm.natAbs * v.norm.natAbs * P := by positivity
            calc B < 2 ^ B := h2B_gt
              _ ≤ 2 ^ B * (u.norm.natAbs * v.norm.natAbs * P) := Nat.le_mul_of_pos_right _ h1
              _ = kN := by dsimp only [kN]; ring
          dsimp only [k]; exact_mod_cast hltN
        have hk_v : |v.re| < 4 * k := by
          have h1 : |v.re| = (v.re.natAbs : ℤ) := Int.abs_eq_natAbs v.re
          have h2 : (v.re.natAbs : ℤ) ≤ (B : ℤ) := by dsimp only [B]; omega
          linarith
        have hk_w : |w.re| < 4 * k := by
          have h1 : |w.re| = (w.re.natAbs : ℤ) := Int.abs_eq_natAbs w.re
          have h2 : (w.re.natAbs : ℤ) ≤ (B : ℤ) := by dsimp only [B]; omega
          linarith
        have hcop_t_uv : Nat.Coprime t.norm.natAbs (u.norm.natAbs * v.norm.natAbs) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
          have hpt : p ∣ t.norm.natAbs := hpd.trans (Nat.gcd_dvd_left _ _)
          have hpuv : p ∣ u.norm.natAbs * v.norm.natAbs := hpd.trans (Nat.gcd_dvd_right _ _)
          have hpk : p ∣ kN := dvd_trans hpuv ⟨2 ^ B * P, by dsimp only [kN]; ring⟩
          have htn : t.norm.natAbs = 1 + 16 * kN ^ 2 := by
            have h1 : (t.norm.natAbs : ℤ) = 1 + 16 * (kN : ℤ) ^ 2 := by
              rw [Int.natAbs_of_nonneg (gnorm_nonneg t), gnorm_eq]; dsimp only [t, k]; ring
            exact_mod_cast h1
          have hp1 : p ∣ 1 := by
            rw [htn] at hpt
            have h16 : p ∣ 16 * kN ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpk two_ne_zero) 16
            exact (Nat.dvd_add_left h16).mp hpt
          exact hp.ne_one (Nat.dvd_one.mp hp1)
        have hprim_mul_cop : ∀ {a b : GaussianInt}, IsPrimitive a → IsPrimitive b →
            Nat.Coprime a.norm.natAbs b.norm.natAbs → IsPrimitive (a * b) := by
          intro a b ha_p hb_p hcop_ab
          by_contra hnot
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnot
          have hpre : (p : ℤ) ∣ (a * b).re := (Int.ofNat_dvd.mpr hpg).trans (Int.gcd_dvd_left _ _)
          have hpim : (p : ℤ) ∣ (a * b).im := (Int.ofNat_dvd.mpr hpg).trans (Int.gcd_dvd_right _ _)
          have hpa_sb : (p : ℤ) ∣ a.norm * b.re := by
            have : a.norm * b.re = a.re * (a * b).re + a.im * (a * b).im := by
              rw [gnorm_eq, gmul_re, gmul_im]; ring
            rw [this]; exact dvd_add (dvd_mul_of_dvd_right hpre _) (dvd_mul_of_dvd_right hpim _)
          have hpa_si : (p : ℤ) ∣ a.norm * b.im := by
            have : a.norm * b.im = a.re * (a * b).im - a.im * (a * b).re := by
              rw [gnorm_eq, gmul_re, gmul_im]; ring
            rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hpim _) (dvd_mul_of_dvd_right hpre _)
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have hpa : (p : ℤ) ∣ a.norm := by
            rcases hpZ.dvd_or_dvd hpa_sb with h | hbr
            · exact h
            · rcases hpZ.dvd_or_dvd hpa_si with h | hbi
              · exact h
              · exfalso
                have h1 : (p : ℤ) ∣ (Int.gcd b.re b.im : ℤ) := Int.dvd_coe_gcd hbr hbi
                have h2 : Int.gcd b.re b.im = 1 := hb_p
                rw [h2, Nat.cast_one] at h1; have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
          have hpb : (p : ℤ) ∣ b.norm := by
            have hpb_sr : (p : ℤ) ∣ b.norm * a.re := by
              have : b.norm * a.re = b.re * (a * b).re + b.im * (a * b).im := by
                rw [gnorm_eq, gmul_re, gmul_im]; ring
              rw [this]; exact dvd_add (dvd_mul_of_dvd_right hpre _) (dvd_mul_of_dvd_right hpim _)
            have hpb_si : (p : ℤ) ∣ b.norm * a.im := by
              have : b.norm * a.im = b.re * (a * b).im - b.im * (a * b).re := by
                rw [gnorm_eq, gmul_re, gmul_im]; ring
              rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hpim _) (dvd_mul_of_dvd_right hpre _)
            rcases hpZ.dvd_or_dvd hpb_sr with h | har
            · exact h
            · rcases hpZ.dvd_or_dvd hpb_si with h | hai
              · exact h
              · exfalso
                have h1 : (p : ℤ) ∣ (Int.gcd a.re a.im : ℤ) := Int.dvd_coe_gcd har hai
                have h2 : Int.gcd a.re a.im = 1 := ha_p
                rw [h2, Nat.cast_one] at h1; have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
          have hpaN : p ∣ a.norm.natAbs := by rw [← Int.natAbs_of_nonneg (gnorm_nonneg a)] at hpa; exact_mod_cast hpa
          have hpbN : p ∣ b.norm.natAbs := by rw [← Int.natAbs_of_nonneg (gnorm_nonneg b)] at hpb; exact_mod_cast hpb
          exact hp.ne_one (Nat.dvd_one.mp (hcop_ab ▸ Nat.dvd_gcd hpaN hpbN))
        have hvt_prim : IsPrimitive (v * t) :=
          hprim_mul_cop hv_prim ht_prim (hcop_t_uv.coprime_dvd_right (dvd_mul_left _ _)).symm
        have htv_prim : IsPrimitive (t * v) := by rwa [mul_comm]
        have hwt_prim : IsPrimitive (w * t) := by
          refine hprim_mul_cop hw_prim ht_prim ?_
          rw [Zsqrtd.norm_mul, Int.natAbs_mul]; exact hcop_t_uv.symm
        have htw_prim : IsPrimitive (t * w) := by rwa [mul_comm]
        have hcop_u_vt : Int.gcd u.re (v * t).im = 1 := by
          by_contra hne1
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
          have hpu : (p : ℤ) ∣ u.re := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))).trans Int.natAbs_dvd_self
          have hpvt : (p : ℤ) ∣ (v * t).im := (Int.ofNat_dvd.mpr (hpd.trans (Nat.gcd_dvd_right _ _))).trans Int.natAbs_dvd_self
          have hvtim : (v * t).im = v.im + 4 * k * v.re := by rw [gmul_im]; dsimp only [t]; ring
          rw [hvtim] at hpvt
          have hp_ne2 : p ≠ 2 := fun h2 => by subst h2; rcases hpu with ⟨r, hr⟩; have := hu.1; omega
          have hpu_na : p ∣ u.re.natAbs := Int.ofNat_dvd_left.mp hpu
          have hu1_ne0 : u.re.natAbs ≠ 0 := by have := hu.1; intro h0; have := Int.natAbs_eq_zero.mp h0; omega
          by_cases hpv2 : (p : ℤ) ∣ v.im
          · have hp4kvr : (p : ℤ) ∣ 4 * k * v.re := (dvd_add_right hpv2).mp hpvt
            have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
            have hnot4 : ¬ (p : ℤ) ∣ 4 := fun h => hp_ne2 (by
              have h4 : p ∣ 2 ^ 2 := by exact_mod_cast h
              exact (Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h4)).resolve_left hp.ne_one)
            have hnotvr : ¬ (p : ℤ) ∣ v.re := fun h => by
              have h1 : (p : ℤ) ∣ (Int.gcd v.re v.im : ℤ) := Int.dvd_coe_gcd h hpv2
              have h2 : Int.gcd v.re v.im = 1 := hv_prim
              rw [h2, Nat.cast_one] at h1; have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
            have hpk : (p : ℤ) ∣ k := by
              rcases hpZ.dvd_or_dvd hp4kvr with h1 | h2
              · exact (hpZ.dvd_or_dvd h1).resolve_left hnot4
              · exact absurd h2 hnotvr
            have hpkN : p ∣ kN := by dsimp only [k] at hpk; exact_mod_cast hpk
            have hnot2B : ¬ p ∣ 2 ^ B := fun h => hp_ne2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
            have hnotun : ¬ p ∣ u.norm.natAbs := fun h => by
              have hZ : (p : ℤ) ∣ u.norm := by rw [← Int.natAbs_of_nonneg (gnorm_nonneg u)]; exact_mod_cast h
              rw [gnorm_eq] at hZ
              have h2 : (p : ℤ) ∣ u.im ^ 2 := (dvd_add_right (dvd_pow hpu two_ne_zero)).mp hZ
              have hu2 : (p : ℤ) ∣ u.im := hpZ.dvd_of_dvd_pow h2
              have h1 : (p : ℤ) ∣ (Int.gcd u.re u.im : ℤ) := Int.dvd_coe_gcd hpu hu2
              have h3 : Int.gcd u.re u.im = 1 := hu_prim
              rw [h3, Nat.cast_one] at h1; have := Int.le_of_dvd zero_lt_one h1; have := hp.two_le; omega
            have hnotvn : ¬ p ∣ v.norm.natAbs := fun h => by
              have hZ : (p : ℤ) ∣ v.norm := by rw [← Int.natAbs_of_nonneg (gnorm_nonneg v)]; exact_mod_cast h
              rw [gnorm_eq] at hZ
              have h2 : (p : ℤ) ∣ v.re ^ 2 := (dvd_add_left (dvd_pow hpv2 two_ne_zero)).mp hZ
              exact hnotvr (hpZ.dvd_of_dvd_pow h2)
            have hnotP : ¬ p ∣ P := fun h => by
              obtain ⟨q, hq_mem, hpq⟩ := hp.prime.exists_mem_finset_dvd h
              have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
              have hq_notv := (Finset.mem_filter.mp hq_mem).2
              have hpeq : p = q := (hq_pr.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
              exact hq_notv (hpeq ▸ hpv2)
            dsimp only [kN] at hpkN
            rcases hp.dvd_mul.mp hpkN with h1 | hP
            · rcases hp.dvd_mul.mp h1 with h2 | hvn
              · rcases hp.dvd_mul.mp h2 with h2B | hun
                · exact hnot2B h2B
                · exact hnotun hun
              · exact hnotvn hvn
            · exact hnotP hP
          · -- `p ∣ u.re` and `¬ p ∣ v.im` ⇒ `p ∣ P ∣ k`, so `p ∣ (v.im + 4 k v.re) - 4 k v.re = v.im`, contradiction!
            have hpP : p ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpu_na, hu1_ne0⟩, hpv2⟩)
            have hpk : (p : ℤ) ∣ k := by
              dsimp only [k, kN]; exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hpP _)
            exact hpv2 ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk 4) v.re)).mp hpvt)
        have hcocycle : spinSign u v = spinSign u (v * t) * spinSign t v * spinSign t w :=
          spinSign_cocycle_of_large_k hu hv hu_prim hv_prim hw_prim (by dsimp only [k]; positivity) hk_v hk_w hv20 hw20
        have hcop_t : ∀ z : GaussianInt, Int.gcd t.re z.im = 1 := fun z => by
          change Int.gcd 1 z.im = 1; simp
        have hF1 := gSpin_mul_eq_spinSign_coprime hu (isPrimary_mul hv ht) hu_prim hvt_prim (by rwa [← mul_assoc]) hcop_u_vt
        have hF2 := gSpin_mul_eq_spinSign_coprime ht hv ht_prim hv_prim htv_prim (hcop_t v)
        have hF3 := gSpin_mul_eq_spinSign_coprime ht hw ht_prim hw_prim htw_prim (hcop_t w)
        have hsp_t2 : gSpin t ^ 2 = 1 := gSpin_sq_eq_one ht_prim
        have hsp_vt2 : gSpin (v * t) ^ 2 = 1 := gSpin_sq_eq_one hvt_prim
        have hsp_wt2 : gSpin (w * t) ^ 2 = 1 := gSpin_sq_eq_one hwt_prim
        have hq_rel : gQuad u (star (v * t)) * gQuad t (star v) * gQuad t (star w) = gQuad u (star v) := by
          have hsv := isPrimary_star hv
          have hst := isPrimary_star ht
          have hsu := isPrimary_star hu
          have h1 : gQuad u (star (v * t)) = gQuad u (star t) * gQuad u (star v) := by
            rw [star_mul, gQuad_mul_right u hst hsv]
          have h2 : gQuad t (star w) = gQuad t (star v) * gQuad t (star u) := by
            dsimp only [w]; rw [star_mul, gQuad_mul_right t hsv hsu]
          have h3 : gQuad u (star t) = gQuad t (star u) := by
            rw [gQuad_symm_primary hu hst]
            have hconj : ∀ {x y : GaussianInt}, IsPrimitive y → gQuad (star x) (star y) = gQuad x y := fun {x y} hyp => by
              have hsy : IsPrimitive (star y) := by
                unfold IsPrimitive; rw [gstar_re, gstar_im, Int.gcd_neg]; exact hyp
              rw [gQuad_of_primitive _ hsy, gQuad_of_primitive _ hyp, star_star, norm_star_eq]
              have : (star x * y).re = (x * star y).re := by
                rw [gmul_re, gmul_re]; simp only [gstar_re, gstar_im]; ring
              rw [this]
            rw [← hconj hu_prim, star_star]
          have h4 : gQuad t (star v) ^ 2 = 1 := gQuad_sq_eq_one_of_isRelPrime hsv
            (isRelPrime_of_coprime_norm (by rw [norm_star_eq]; exact hcop_t_uv.coprime_dvd_right (dvd_mul_left _ _)))
          have h5 : gQuad t (star u) ^ 2 = 1 := gQuad_sq_eq_one_of_isRelPrime hsu
            (isRelPrime_of_coprime_norm (by rw [norm_star_eq]; exact hcop_t_uv.coprime_dvd_right (dvd_mul_right _ _)))
          rw [h1, h2, h3]
          calc gQuad t (star u) * gQuad u (star v) * gQuad t (star v) *
                (gQuad t (star v) * gQuad t (star u))
              = (gQuad t (star u) ^ 2) * (gQuad t (star v) ^ 2) * gQuad u (star v) := by ring
            _ = gQuad u (star v) := by rw [h5, h4]; ring
        have hF1' : gSpin (w * t) = spinSign u (v * t) * gSpin u * gSpin (v * t) * gQuad u (star (v * t)) := by
          have : u * (v * t) = w * t := by dsimp only [w]; ring
          rwa [this] at hF1
        have hF2' : gSpin (v * t) = spinSign t v * gSpin t * gSpin v * gQuad t (star v) := by
          rwa [mul_comm t v] at hF2
        have hF3' : gSpin (w * t) = spinSign t w * gSpin t * gSpin w * gQuad t (star w) := by
          rwa [mul_comm t w] at hF3
        have hss_t_sq : spinSign t w ^ 2 = 1 := spinSign_sq t w
        have hq_tw_sq : gQuad t (star w) ^ 2 = 1 := gQuad_sq_eq_one_of_isRelPrime (isPrimary_star hw)
          (isRelPrime_of_coprime_norm (by rw [norm_star_eq]; dsimp only [w]; rw [Zsqrtd.norm_mul, Int.natAbs_mul]; exact hcop_t_uv))
        have hprod : gSpin w = spinSign t w * gSpin t * gQuad t (star w) * gSpin (w * t) := by
          rw [hF3']
          calc gSpin w = (spinSign t w ^ 2) * (gSpin t ^ 2) * (gQuad t (star w) ^ 2) * gSpin w := by
                rw [hss_t_sq, hsp_t2, hq_tw_sq]; ring
            _ = _ := by ring
        rw [hprod, hF1', hF2']
        calc spinSign t w * gSpin t * gQuad t (star w) *
              (spinSign u (v * t) * gSpin u *
                (spinSign t v * gSpin t * gSpin v * gQuad t (star v)) * gQuad u (star (v * t)))
            = (spinSign u (v * t) * spinSign t v * spinSign t w) * (gSpin t ^ 2) *
                gSpin u * gSpin v * (gQuad u (star (v * t)) * gQuad t (star v) * gQuad t (star w)) := by ring
          _ = spinSign u v * gSpin u * gSpin v * gQuad u (star v) := by
                rw [← hcocycle, hsp_t2, hq_rel]; ring
  · -- Case 1: `¬ IsPrimitive w`: BOTH `gSpin w = 0` AND `gQuad u (star v) = 0`!
    have hsp0 : gSpin w = 0 := by
      unfold gSpin
      have hw1_ne0 : w.re.natAbs ≠ 0 := by have := hw.1; intro h0; have := Int.natAbs_eq_zero.mp h0; omega
      have hgcd_ne1 : Int.gcd w.im w.re.natAbs ≠ 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]; exact hw_prim
      exact jacobiSym.eq_zero_iff.mpr ⟨hw1_ne0, hgcd_ne1⟩
    have hq0 : gQuad u (star v) = 0 := by
      have hsv_prim : IsPrimitive (star v) := by
        unfold IsPrimitive; rw [gstar_re, gstar_im, Int.gcd_neg]; exact hv_prim
      rw [gQuad_of_primitive u hsv_prim, star_star, norm_star_eq]
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hw_prim
      have hpre : (p : ℤ) ∣ w.re := (Int.ofNat_dvd.mpr hpg).trans (Int.gcd_dvd_left _ _)
      have hpim : (p : ℤ) ∣ w.im := (Int.ofNat_dvd.mpr hpg).trans (Int.gcd_dvd_right _ _)
      have hp_vn : (p : ℤ) ∣ v.norm := by
        have h1 : (p : ℤ) ∣ v.norm * u.re := by
          have : v.norm * u.re = v.re * w.re + v.im * w.im := by dsimp only [w]; rw [gnorm_eq, gmul_re, gmul_im]; ring
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hpre _) (dvd_mul_of_dvd_right hpim _)
        have h2 : (p : ℤ) ∣ v.norm * u.im := by
          have : v.norm * u.im = v.re * w.im - v.im * w.re := by dsimp only [w]; rw [gnorm_eq, gmul_re, gmul_im]; ring
          rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hpim _) (dvd_mul_of_dvd_right hpre _)
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpZ.dvd_or_dvd h1 with h | har
        · exact h
        · rcases hpZ.dvd_or_dvd h2 with h | hai
          · exact h
          · exfalso
            have h3 : (p : ℤ) ∣ (Int.gcd u.re u.im : ℤ) := Int.dvd_coe_gcd har hai
            have h4 : Int.gcd u.re u.im = 1 := hu_prim
            rw [h4, Nat.cast_one] at h3; have := Int.le_of_dvd zero_lt_one h3; have := hp.two_le; omega
      have hvn_ne0 : v.norm.natAbs ≠ 0 := by rcases odd_norm_natAbs_of_odd hv_odd with ⟨_, _⟩; omega
      have hgcd_ne1 : Int.gcd w.re v.norm.natAbs ≠ 1 := fun h1 => by
        have h2 : (p : ℤ) ∣ (Int.gcd w.re v.norm.natAbs : ℤ) :=
          Int.dvd_coe_gcd hpre (by rwa [Int.natAbs_of_nonneg (gnorm_nonneg v)])
        rw [h1, Nat.cast_one] at h2; have := Int.le_of_dvd zero_lt_one h2; have := hp.two_le; omega
      exact jacobiSym.eq_zero_iff.mpr ⟨hvn_ne0, hgcd_ne1⟩
    rw [hsp0, hq0, mul_zero]

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

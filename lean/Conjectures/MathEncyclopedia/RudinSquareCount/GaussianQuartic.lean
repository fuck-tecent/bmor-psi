import Mathlib

namespace RudinSquareCount

open GaussianInt Zsqrtd

/-! ### Part A: Gaussian integer valuations and norms -/

private lemma gint_mul_star (z : GaussianInt) : z * star z = (z.norm : GaussianInt) := by
  ext
  · simp [Zsqrtd.norm]
  · simp [Zsqrtd.norm]; ring

private lemma gint_norm_natCast (n : ℕ) : ((n : GaussianInt).norm) = (n : ℤ) * n := by
  simp [Zsqrtd.norm]

private lemma gint_norm_natAbs_mul (a b : GaussianInt) :
    (a * b).norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma gint_norm_natAbs_pow (a : GaussianInt) (k : ℕ) :
    (a ^ k).norm.natAbs = a.norm.natAbs ^ k := by
  induction k with
  | zero => simp [Zsqrtd.norm]
  | succ k ih => rw [pow_succ, gint_norm_natAbs_mul, ih, pow_succ]

private lemma gint_norm_natAbs_star (a : GaussianInt) :
    (star a).norm.natAbs = a.norm.natAbs := by
  simp [Zsqrtd.norm]

private lemma gint_norm_natAbs_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < z.norm.natAbs := by
  have h := GaussianInt.norm_pos.mpr hz
  omega

private lemma gint_norm_natAbs_eq_one_iff (z : GaussianInt) :
    z.norm.natAbs = 1 ↔ IsUnit z :=
  Zsqrtd.norm_eq_one_iff

private lemma gint_prime_of_norm_prime {z : GaussianInt} (hp : Nat.Prime z.norm.natAbs) :
    Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hp.ne_one ((gint_norm_natAbs_eq_one_iff z).mpr hu)
  · intro a b hab
    have hmul : a.norm.natAbs * b.norm.natAbs = z.norm.natAbs := by
      rw [← gint_norm_natAbs_mul, ← hab]
    have ha_dvd : a.norm.natAbs ∣ z.norm.natAbs := ⟨b.norm.natAbs, hmul.symm⟩
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ha_dvd with ha1 | hap
    · exact Or.inl ((gint_norm_natAbs_eq_one_iff a).mp ha1)
    · right
      rw [hap] at hmul
      have hb1 : b.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (hmul.trans (mul_one _).symm)
      exact (gint_norm_natAbs_eq_one_iff b).mp hb1

private lemma gint_finiteMultiplicity {π z : GaussianInt} (hπ : Prime π) (hz : z ≠ 0) :
    FiniteMultiplicity π z := by
  rw [FiniteMultiplicity.def]
  refine ⟨z.norm.natAbs, ?_⟩
  rintro ⟨w, hw⟩
  have hπ_gt : 2 ≤ π.norm.natAbs := by
    have hpos := gint_norm_natAbs_pos hπ.ne_zero
    have hne1 : π.norm.natAbs ≠ 1 := fun h =>
      hπ.not_isUnit ((gint_norm_natAbs_eq_one_iff π).mp h)
    omega
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    exact hz hw
  have hnorm : (π.norm.natAbs) ^ (z.norm.natAbs + 1) ≤ z.norm.natAbs := by
    have h1 := congr_arg (fun t : GaussianInt => t.norm.natAbs) hw
    rw [gint_norm_natAbs_mul, gint_norm_natAbs_pow] at h1
    have hwpos : 1 ≤ w.norm.natAbs := gint_norm_natAbs_pos hw0
    exact le_trans (Nat.le_mul_of_pos_right _ hwpos) h1.symm.le
  have h2 : 2 ^ (z.norm.natAbs + 1) ≤ (π.norm.natAbs) ^ (z.norm.natAbs + 1) :=
    Nat.pow_le_pow_left hπ_gt _
  have hlt : z.norm.natAbs < 2 ^ (z.norm.natAbs + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  omega

private lemma gint_prime_star {π : GaussianInt} (hπ : Prime π) : Prime (star π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hπ.ne_zero
    have := congr_arg star h0
    simpa using this
  · intro hu
    apply hπ.not_isUnit
    rcases hu with ⟨u, hu⟩
    let uinv : GaussianInt := ((u⁻¹ : GaussianIntˣ) : GaussianInt)
    refine ⟨⟨star (u : GaussianInt), star uinv, ?_, ?_⟩, ?_⟩
    · simp [uinv, ← star_mul]
    · simp [uinv, ← star_mul]
    · dsimp
      rw [hu, star_star]
  · intro a b hd
    rcases hd with ⟨c, hc⟩
    have hc' : star a * star b = π * star c := by
      have := congr_arg star hc
      simpa [star_mul, mul_comm] using this
    rcases hπ.dvd_or_dvd ⟨star c, hc'⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
    · left
      refine ⟨star d, ?_⟩
      have := congr_arg star hd
      simpa [star_mul, mul_comm] using this
    · right
      refine ⟨star d, ?_⟩
      have := congr_arg star hd
      simpa [star_mul, mul_comm] using this

private lemma gint_pow_dvd_star_iff (π z : GaussianInt) (k : ℕ) :
    (star π) ^ k ∣ star z ↔ π ^ k ∣ z := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨star c, ?_⟩
    have := congr_arg star hc
    simpa [star_mul, star_pow, mul_comm] using this
  · rintro ⟨c, hc⟩
    refine ⟨star c, ?_⟩
    have := congr_arg star hc
    simpa [star_mul, star_pow, mul_comm] using this

private lemma gint_multiplicity_star {π z : GaussianInt} (hπ : Prime π) (hz : z ≠ 0) :
    multiplicity (star π) (star z) = multiplicity π z := by
  have hz' : star z ≠ 0 := by
    intro h0
    apply hz
    have := congr_arg star h0
    simpa using this
  have hfin1 := gint_finiteMultiplicity (gint_prime_star hπ) hz'
  have hfin2 := gint_finiteMultiplicity hπ hz
  apply le_antisymm
  · exact (hfin2.pow_dvd_iff_le_multiplicity).mp
      ((gint_pow_dvd_star_iff π z _).mp (pow_multiplicity_dvd _ _))
  · exact (hfin1.pow_dvd_iff_le_multiplicity).mp
      ((gint_pow_dvd_star_iff π z _).mpr (pow_multiplicity_dvd _ _))

private lemma gint_multiplicity_associated {π₁ π₂ z : GaussianInt}
    (hπ₁ : Prime π₁) (hass : Associated π₁ π₂) (hz : z ≠ 0) :
    multiplicity π₁ z = multiplicity π₂ z := by
  have hπ₂ : Prime π₂ := (hass.prime_iff).mp hπ₁
  have hfin1 := gint_finiteMultiplicity hπ₁ hz
  have hfin2 := gint_finiteMultiplicity hπ₂ hz
  have hdvd : ∀ k : ℕ, π₁ ^ k ∣ z ↔ π₂ ^ k ∣ z := by
    intro k
    rcases hass with ⟨u, rfl⟩
    have hpow : Associated (π₁ ^ k) ((π₁ * (u : GaussianInt)) ^ k) :=
      ⟨u ^ k, by rw [mul_pow]; rfl⟩
    exact hpow.dvd_iff_dvd_left
  apply le_antisymm
  · exact (hfin2.pow_dvd_iff_le_multiplicity).mp ((hdvd _).mp (pow_multiplicity_dvd _ _))
  · exact (hfin1.pow_dvd_iff_le_multiplicity).mp ((hdvd _).mpr (pow_multiplicity_dvd _ _))

private lemma gint_multiplicity_gcd {π a b : GaussianInt}
    (hπ : Prime π) (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity π (EuclideanDomain.gcd a b) = min (multiplicity π a) (multiplicity π b) := by
  have hg : EuclideanDomain.gcd a b ≠ 0 := by
    intro h0
    have hd := EuclideanDomain.gcd_dvd_left a b
    rw [h0, zero_dvd_iff] at hd
    exact ha hd
  have hfg := gint_finiteMultiplicity hπ hg
  have hfa := gint_finiteMultiplicity hπ ha
  have hfb := gint_finiteMultiplicity hπ hb
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact hfa.pow_dvd_iff_le_multiplicity.mp
        (dvd_trans (pow_multiplicity_dvd π (EuclideanDomain.gcd a b))
          (EuclideanDomain.gcd_dvd_left a b))
    · exact hfb.pow_dvd_iff_le_multiplicity.mp
        (dvd_trans (pow_multiplicity_dvd π (EuclideanDomain.gcd a b))
          (EuclideanDomain.gcd_dvd_right a b))
  · refine hfg.pow_dvd_iff_le_multiplicity.mp ?_
    refine EuclideanDomain.dvd_gcd ?_ ?_
    · exact hfa.pow_dvd_iff_le_multiplicity.mpr (min_le_left _ _)
    · exact hfb.pow_dvd_iff_le_multiplicity.mpr (min_le_right _ _)

private lemma gint_natCast_dvd_iff (n : ℕ) (z : GaussianInt) :
    (n : GaussianInt) ∣ z ↔ (n : ℤ) ∣ z.re ∧ (n : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w.re, ?_⟩, ⟨w.im, ?_⟩⟩
    · have := congr_arg Zsqrtd.re hw; simpa using this
    · have := congr_arg Zsqrtd.im hw; simpa using this
  · rintro ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩
    refine ⟨⟨rx, ry⟩, ?_⟩
    ext <;> simp [hrx, hry]

private lemma gint_split_prime_exists {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ π : GaussianInt,
      Prime π ∧ Prime (star π) ∧ π * star π = (p : GaussianInt) ∧
      ¬ Associated π (star π) ∧ π.norm.natAbs = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, s, hrs⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  let π : GaussianInt := ⟨(r : ℤ), (s : ℤ)⟩
  have hnorm : π.norm = (p : ℤ) := by
    simp only [π, Zsqrtd.norm]
    have : (r : ℤ) ^ 2 + (s : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hrs
    linarith
  have hnormNat : π.norm.natAbs = p := by
    rw [hnorm]; exact Int.natAbs_natCast p
  have hπ : Prime π := gint_prime_of_norm_prime (by rw [hnormNat]; exact hp)
  have hπs : Prime (star π) := gint_prime_star hπ
  have hmul : π * star π = (p : GaussianInt) := by
    rw [gint_mul_star, hnorm]; rfl
  have hnotass : ¬ Associated π (star π) := by
    rintro ⟨u, hu⟩
    have hu_norm_abs : (u : GaussianInt).norm.natAbs = 1 :=
      Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    have hu_norm_nn : 0 ≤ (u : GaussianInt).norm := GaussianInt.norm_nonneg _
    have hu_norm : (u : GaussianInt).norm = 1 := by omega
    have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
      have : (u : GaussianInt).norm = (u : GaussianInt).re * (u : GaussianInt).re -
          (-1) * (u : GaussianInt).im * (u : GaussianInt).im := rfl
      nlinarith only [hu_norm, this]
    have hre_bound : (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 ∨
        (u : GaussianInt).re = -1 := by
      have h1 : -1 ≤ (u : GaussianInt).re := by nlinarith only [hsq]
      have h2 : (u : GaussianInt).re ≤ 1 := by nlinarith only [hsq]
      omega
    have him_bound : (u : GaussianInt).im = 0 ∨ (u : GaussianInt).im = 1 ∨
        (u : GaussianInt).im = -1 := by
      have h1 : -1 ≤ (u : GaussianInt).im := by nlinarith only [hsq]
      have h2 : (u : GaussianInt).im ≤ 1 := by nlinarith only [hsq]
      omega
    have hre_eq := congr_arg Zsqrtd.re hu
    have him_eq := congr_arg Zsqrtd.im hu
    simp only [π, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.star_mk] at hre_eq him_eq
    rcases hre_bound with hr0 | hr1 | hrn1 <;> rcases him_bound with hi0 | hi1 | hin1
    · nlinarith only [hsq, hr0, hi0]
    · rw [hr0, hi1] at hre_eq him_eq
      have hr0' : r = 0 := by omega
      have hs0' : s = 0 := by omega
      rw [hr0', hs0'] at hrs
      exact hp.ne_zero (by omega)
    · rw [hr0, hin1] at hre_eq him_eq
      have hrs_eq : r = s := by omega
      rw [hrs_eq] at hrs
      have h2 : 2 ∣ p := ⟨s ^ 2, by omega⟩
      have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      omega
    · rw [hr1, hi0] at hre_eq him_eq
      have hs0' : s = 0 := by omega
      rw [hs0'] at hrs
      have hr_dvd : r ∣ p := ⟨r, by nlinarith only [hrs]⟩
      rcases hp.eq_one_or_self_of_dvd r hr_dvd with h1 | hp' <;> nlinarith [hp.two_le]
    · nlinarith only [hsq, hr1, hi1]
    · nlinarith only [hsq, hr1, hin1]
    · rw [hrn1, hi0] at hre_eq him_eq
      have hr0' : r = 0 := by omega
      rw [hr0'] at hrs
      have hs_dvd : s ∣ p := ⟨s, by nlinarith only [hrs]⟩
      rcases hp.eq_one_or_self_of_dvd s hs_dvd with h1 | hp' <;> nlinarith [hp.two_le]
    · nlinarith only [hsq, hrn1, hi1]
    · nlinarith only [hsq, hrn1, hin1]
  exact ⟨π, hπ, hπs, hmul, hnotass, hnormNat⟩

private lemma gint_not_dvd_natCast_of_not_dvd {π : GaussianInt} {p n : ℕ}
    (hp : p.Prime) (hnorm : π.norm.natAbs = p) (hnd : ¬ p ∣ n) :
    ¬ π ∣ (n : GaussianInt) := by
  rintro ⟨w, hw⟩
  have h1 := congr_arg (fun t : GaussianInt => t.norm.natAbs) hw
  rw [gint_norm_natAbs_mul, hnorm] at h1
  have h2 : ((n : GaussianInt).norm).natAbs = n * n := by
    rw [gint_norm_natCast]; exact_mod_cast Int.natAbs_natCast (n * n)
  rw [h2] at h1
  have hd : p ∣ n * n := ⟨w.norm.natAbs, h1⟩
  exact hnd (hp.dvd_mul.mp hd |>.elim id id)

private lemma gint_multiplicity_natCast_split {π : GaussianInt} {p n : ℕ}
    (hp : p.Prime) (hπ : Prime π) (hπs : Prime (star π))
    (hmul : π * star π = (p : GaussianInt)) (hnotass : ¬ Associated π (star π))
    (hnorm : π.norm.natAbs = p) (hn : n ≠ 0) :
    multiplicity π (n : GaussianInt) = n.factorization p := by
  set k := n.factorization p
  have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
  obtain ⟨m, hm⟩ := hpk
  have hpm : ¬ p ∣ m := by
    intro hd
    have hpk1 : p ^ (k + 1) ∣ n := by
      rcases hd with ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      rw [hm, pow_succ]; ring
    have hle : k + 1 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).mp hpk1
    omega
  have hn_cast : (n : GaussianInt) = π ^ k * ((star π) ^ k * (m : GaussianInt)) := by
    have : (n : GaussianInt) = (p : GaussianInt) ^ k * (m : GaussianInt) := by
      rw [hm]; push_cast; rfl
    rw [this, ← hmul, mul_pow, mul_assoc]
  have hnot_dvd_s : ¬ π ∣ star π := by
    rintro ⟨w, hw⟩
    rcases hπs.irreducible.isUnit_or_isUnit hw with hu | hu
    · exact hπ.not_isUnit hu
    · exact hnotass ⟨hu.unit, by rw [hu.unit_spec, ← hw]⟩
  have hnot_dvd_m : ¬ π ∣ (m : GaussianInt) :=
    gint_not_dvd_natCast_of_not_dvd hp hnorm hpm
  have hnot_dvd_prod : ¬ π ∣ (star π) ^ k * (m : GaussianInt) := by
    intro hd
    rcases hπ.dvd_or_dvd hd with h1 | h2
    · exact hnot_dvd_s (hπ.dvd_of_dvd_pow h1)
    · exact hnot_dvd_m h2
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact ⟨(star π) ^ k * (m : GaussianInt), hn_cast⟩
  · intro hd
    rw [hn_cast, pow_succ] at hd
    rcases hd with ⟨w, hw⟩
    have hπk0 : π ^ k ≠ 0 := pow_ne_zero k hπ.ne_zero
    have hcancel : (star π) ^ k * (m : GaussianInt) = π * w :=
      mul_left_cancel₀ hπk0 (by rw [hw]; ring)
    exact hnot_dvd_prod ⟨w, hcancel⟩

private lemma gint_norm_factorization_split {π : GaussianInt} {p : ℕ} {z : GaussianInt}
    (hp : p.Prime) (hπ : Prime π) (hπs : Prime (star π))
    (hmul : π * star π = (p : GaussianInt)) (hnotass : ¬ Associated π (star π))
    (hnorm : π.norm.natAbs = p) (hz : z ≠ 0) :
    z.norm.natAbs.factorization p = multiplicity π z + multiplicity (star π) z := by
  have hzn0 : z.norm.natAbs ≠ 0 := (gint_norm_natAbs_pos hz).ne'
  have hcast : ((z.norm.natAbs : ℕ) : GaussianInt) = z * star z := by
    rw [gint_mul_star, ← GaussianInt.abs_natCast_norm z]
    rfl
  have h1 := gint_multiplicity_natCast_split hp hπ hπs hmul hnotass hnorm hzn0
  rw [hcast] at h1
  have hfin : FiniteMultiplicity π (z * star z) := by
    rw [← hcast]
    exact gint_finiteMultiplicity hπ (by exact_mod_cast hzn0)
  rw [multiplicity_mul hπ hfin] at h1
  have hstar : multiplicity π (star z) = multiplicity (star π) z := by
    have := gint_multiplicity_star (π := star π) (z := z) hπs hz
    simpa [star_star] using this
  rw [hstar] at h1
  exact h1.symm

lemma gint_gcd_norm_factorization_split {π : GaussianInt} {p S : ℕ} {z₁ z₂ : GaussianInt}
    (hp : p.Prime) (hπ : Prime π) (hπs : Prime (star π))
    (hmul : π * star π = (p : GaussianInt)) (hnotass : ¬ Associated π (star π))
    (hnorm : π.norm.natAbs = p)
    (hS : S ≠ 0) (hz₁ : z₁.norm.natAbs = S) (hz₂ : z₂.norm.natAbs = S) :
    (EuclideanDomain.gcd z₁ z₂).norm.natAbs.factorization p =
      S.factorization p - ((multiplicity π z₁ : ℤ) - (multiplicity π z₂ : ℤ)).natAbs := by
  have hz₁0 : z₁ ≠ 0 := by
    intro h0; rw [h0] at hz₁; simp [Zsqrtd.norm] at hz₁; exact hS hz₁.symm
  have hz₂0 : z₂ ≠ 0 := by
    intro h0; rw [h0] at hz₂; simp [Zsqrtd.norm] at hz₂; exact hS hz₂.symm
  have hg0 : EuclideanDomain.gcd z₁ z₂ ≠ 0 := by
    intro h0
    have hd := EuclideanDomain.gcd_dvd_left z₁ z₂
    rw [h0, zero_dvd_iff] at hd
    exact hz₁0 hd
  have h1 := gint_norm_factorization_split hp hπ hπs hmul hnotass hnorm hz₁0
  have h2 := gint_norm_factorization_split hp hπ hπs hmul hnotass hnorm hz₂0
  have hg := gint_norm_factorization_split hp hπ hπs hmul hnotass hnorm hg0
  rw [hz₁] at h1
  rw [hz₂] at h2
  rw [gint_multiplicity_gcd hπ hz₁0 hz₂0, gint_multiplicity_gcd hπs hz₁0 hz₂0] at hg
  omega

private lemma gint_gcd_norm_factorization_of_self_conj {ϖ : GaussianInt} {p c S : ℕ}
    {z₁ z₂ : GaussianInt}
    (hϖ : Prime ϖ) (hass : Associated ϖ (star ϖ)) (hc : c ≠ 0)
    (hnat : ∀ n : ℕ, n ≠ 0 → multiplicity ϖ (n : GaussianInt) = c * n.factorization p)
    (hS : S ≠ 0) (hz₁ : z₁.norm.natAbs = S) (hz₂ : z₂.norm.natAbs = S) :
    (EuclideanDomain.gcd z₁ z₂).norm.natAbs.factorization p = S.factorization p := by
  have hz₁0 : z₁ ≠ 0 := by
    intro h0; rw [h0] at hz₁; simp [Zsqrtd.norm] at hz₁; exact hS hz₁.symm
  have hz₂0 : z₂ ≠ 0 := by
    intro h0; rw [h0] at hz₂; simp [Zsqrtd.norm] at hz₂; exact hS hz₂.symm
  have hg0 : EuclideanDomain.gcd z₁ z₂ ≠ 0 := by
    intro h0
    have hd := EuclideanDomain.gcd_dvd_left z₁ z₂
    rw [h0, zero_dvd_iff] at hd
    exact hz₁0 hd
  have hval_norm : ∀ z : GaussianInt, z ≠ 0 →
      c * z.norm.natAbs.factorization p = 2 * multiplicity ϖ z := by
    intro z hz
    have hzn0 : z.norm.natAbs ≠ 0 := (gint_norm_natAbs_pos hz).ne'
    have hcast : ((z.norm.natAbs : ℕ) : GaussianInt) = z * star z := by
      rw [gint_mul_star, ← GaussianInt.abs_natCast_norm z]; rfl
    have h1 := hnat z.norm.natAbs hzn0
    rw [hcast] at h1
    have hfin : FiniteMultiplicity ϖ (z * star z) := by
      rw [← hcast]; exact gint_finiteMultiplicity hϖ (by exact_mod_cast hzn0)
    rw [multiplicity_mul hϖ hfin] at h1
    have hs : multiplicity ϖ (star z) = multiplicity ϖ z := by
      have hst : star z ≠ 0 := by
        intro h0; apply hz; have := congr_arg star h0; simpa using this
      rw [gint_multiplicity_associated hϖ hass hst, gint_multiplicity_star hϖ hz]
    omega
  have hv1 := hval_norm z₁ hz₁0
  have hv2 := hval_norm z₂ hz₂0
  have hvg := hval_norm (EuclideanDomain.gcd z₁ z₂) hg0
  rw [hz₁] at hv1
  rw [hz₂] at hv2
  rw [gint_multiplicity_gcd hϖ hz₁0 hz₂0] at hvg
  have hveq : multiplicity ϖ z₁ = multiplicity ϖ z₂ := by omega
  have hceq : c * (EuclideanDomain.gcd z₁ z₂).norm.natAbs.factorization p = c * S.factorization p := by
    rw [hveq, min_self] at hvg; omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) hceq

lemma gint_gcd_norm_factorization_non_split {p S : ℕ} {z₁ z₂ : GaussianInt}
    (hp : p.Prime) (hp4 : p % 4 ≠ 1)
    (hS : S ≠ 0) (hz₁ : z₁.norm.natAbs = S) (hz₂ : z₂.norm.natAbs = S) :
    (EuclideanDomain.gcd z₁ z₂).norm.natAbs.factorization p = S.factorization p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · let π₂ : GaussianInt := ⟨1, 1⟩
    have hnorm2 : π₂.norm.natAbs = 2 := by decide
    have hπ₂ : Prime π₂ := gint_prime_of_norm_prime (by rw [hnorm2]; exact Nat.prime_two)
    have hass : Associated π₂ (star π₂) :=
      ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, by decide⟩
    have h2eq : (2 : GaussianInt) = ⟨0, -1⟩ * π₂ ^ 2 := by decide
    have hnat : ∀ n : ℕ, n ≠ 0 → multiplicity π₂ (n : GaussianInt) = 2 * n.factorization 2 := by
      intro n hn
      set k := n.factorization 2
      obtain ⟨m, hm⟩ := Nat.ordProj_dvd n 2
      have h2m : ¬ 2 ∣ m := by
        intro hd
        have h2k1 : 2 ^ (k + 1) ∣ n := by
          rcases hd with ⟨r, rfl⟩
          exact ⟨r, by rw [hm, pow_succ]; ring⟩
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h2k1
        omega
      have hnd : ¬ π₂ ∣ (m : GaussianInt) :=
        gint_not_dvd_natCast_of_not_dvd Nat.prime_two hnorm2 h2m
      have hu : IsUnit (⟨0, -1⟩ : GaussianInt) :=
        ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, rfl⟩
      have hn_cast : (n : GaussianInt) =
          π₂ ^ (2 * k) * ((⟨0, -1⟩ : GaussianInt) ^ k * (m : GaussianInt)) := by
        have : (n : GaussianInt) = (2 : GaussianInt) ^ k * (m : GaussianInt) := by
          rw [hm]; push_cast; rfl
        rw [this, h2eq, mul_pow, ← pow_mul, mul_comm 2 k]
        ring
      apply multiplicity_eq_of_dvd_of_not_dvd
      · exact ⟨(⟨0, -1⟩ : GaussianInt) ^ k * (m : GaussianInt), hn_cast⟩
      · intro hd
        rw [hn_cast, pow_succ] at hd
        rcases hd with ⟨w, hw⟩
        have hcancel : (⟨0, -1⟩ : GaussianInt) ^ k * (m : GaussianInt) = π₂ * w :=
          mul_left_cancel₀ (pow_ne_zero _ hπ₂.ne_zero) (by rw [hw]; ring)
        have hdvd_prod : π₂ ∣ (⟨0, -1⟩ : GaussianInt) ^ k * (m : GaussianInt) := ⟨w, hcancel⟩
        rcases hπ₂.dvd_or_dvd hdvd_prod with h1 | h2
        · exact hπ₂.not_isUnit (isUnit_of_dvd_unit h1 (hu.pow k))
        · exact hnd h2
    exact gint_gcd_norm_factorization_of_self_conj hπ₂ hass (by norm_num) hnat hS hz₁ hz₂
  · have hp3 : p % 4 = 3 := by omega
    have _ : Fact p.Prime := ⟨hp⟩
    have hπ : Prime (p : GaussianInt) :=
      (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3
    have hass : Associated (p : GaussianInt) (star (p : GaussianInt)) := by
      simp
    have hnat : ∀ n : ℕ, n ≠ 0 →
        multiplicity (p : GaussianInt) (n : GaussianInt) = 1 * n.factorization p := by
      intro n hn
      rw [one_mul]
      set k := n.factorization p
      obtain ⟨m, hm⟩ := Nat.ordProj_dvd n p
      have hpm : ¬ p ∣ m := by
        intro hd
        have hpk1 : p ^ (k + 1) ∣ n := by
          rcases hd with ⟨r, rfl⟩
          exact ⟨r, by rw [hm, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization hn).mp hpk1
        omega
      have hnd : ¬ (p : GaussianInt) ∣ (m : GaussianInt) := by
        rw [gint_natCast_dvd_iff]
        rintro ⟨hre, _⟩
        have hmre : (m : GaussianInt).re = (m : ℤ) := by simp
        rw [hmre] at hre
        exact hpm (Int.natCast_dvd_natCast.mp hre)
      have hn_cast : (n : GaussianInt) = (p : GaussianInt) ^ k * (m : GaussianInt) := by
        rw [hm]; push_cast; rfl
      apply multiplicity_eq_of_dvd_of_not_dvd
      · exact ⟨(m : GaussianInt), hn_cast⟩
      · intro hd
        rw [hn_cast, pow_succ] at hd
        rcases hd with ⟨w, hw⟩
        have hcancel : (m : GaussianInt) = (p : GaussianInt) * w :=
          mul_left_cancel₀ (pow_ne_zero _ hπ.ne_zero) (by rw [hw]; ring)
        exact hnd ⟨w, hcancel⟩
    exact gint_gcd_norm_factorization_of_self_conj hπ hass (by norm_num) hnat hS hz₁ hz₂

/-! ### Part B: Gaussian factorization of the minors for two representations -/

structure CircleRep (q a t S N : ℕ) where
  x : ℕ
  y : ℕ
  d : ℕ
  hx_pos : 0 < x
  hy_pos : 0 < y
  hy_lt_x : y < x
  hsum : x ^ 2 + y ^ 2 = S
  hdiff : q * d = x ^ 2 - y ^ 2
  hd_pos : 1 ≤ d
  hd_lt : d < N
  hd_mod : d % 2 = t % 2

def CircleRep.z {q a t S N : ℕ} (r : CircleRep q a t S N) : GaussianInt :=
  ⟨(r.x : ℤ), (r.y : ℤ)⟩

private lemma CircleRep.z_norm {q a t S N : ℕ} (r : CircleRep q a t S N) :
    r.z.norm = (S : ℤ) := by
  simp only [CircleRep.z, Zsqrtd.norm]
  have h : (r.x : ℤ) ^ 2 + (r.y : ℤ) ^ 2 = (S : ℤ) := by exact_mod_cast r.hsum
  linarith

lemma CircleRep.z_norm_natAbs {q a t S N : ℕ} (r : CircleRep q a t S N) :
    r.z.norm.natAbs = S := by
  rw [r.z_norm]; exact Int.natAbs_natCast S

private lemma CircleRep.z_ne_zero {q a t S N : ℕ} (r : CircleRep q a t S N) :
    r.z ≠ 0 := by
  intro h0
  have := congr_arg Zsqrtd.re h0
  simp only [CircleRep.z, Zsqrtd.re_zero] at this
  have : r.x = 0 := by exact_mod_cast this
  have := r.hx_pos
  omega

lemma CircleRep.S_pos {q a t S N : ℕ} (r : CircleRep q a t S N) : 0 < S := by
  have := r.hsum
  have := r.hx_pos
  nlinarith

private lemma CircleRep.z_sq {q a t S N : ℕ} (r : CircleRep q a t S N) :
    r.z ^ 2 = ⟨(q * r.d : ℤ), (2 * r.x * r.y : ℤ)⟩ := by
  have hyx : r.y ^ 2 ≤ r.x ^ 2 := Nat.pow_le_pow_left r.hy_lt_x.le 2
  have hdiffZ : ((q * r.d : ℕ) : ℤ) = (r.x : ℤ) ^ 2 - (r.y : ℤ) ^ 2 := by
    rw [r.hdiff, Nat.cast_sub hyx]; push_cast; rfl
  ext
  · simp only [CircleRep.z, sq, Zsqrtd.re_mul]
    push_cast at hdiffZ ⊢
    linarith
  · simp only [CircleRep.z, sq, Zsqrtd.im_mul]
    ring

def minorK' {q a t S N : ℕ} (r₁ r₂ : CircleRep q a t S N) : ℕ :=
  (EuclideanDomain.gcd r₁.z r₂.z).norm.natAbs

def minorK {q a t S N : ℕ} (r₁ r₂ : CircleRep q a t S N) : ℕ :=
  S / minorK' r₁ r₂

lemma minorK'_mul_K {q a t S N : ℕ} (r₁ r₂ : CircleRep q a t S N) :
    minorK' r₁ r₂ * minorK r₁ r₂ = S := by
  have hdvd : EuclideanDomain.gcd r₁.z r₂.z ∣ r₁.z := EuclideanDomain.gcd_dvd_left r₁.z r₂.z
  rcases hdvd with ⟨u, hu⟩
  have hnorm : minorK' r₁ r₂ * u.norm.natAbs = S := by
    have h1 := congr_arg (fun z : GaussianInt => z.norm.natAbs) hu
    rw [r₁.z_norm_natAbs, gint_norm_natAbs_mul] at h1
    exact h1.symm
  have hd : minorK' r₁ r₂ ∣ S := ⟨u.norm.natAbs, hnorm.symm⟩
  exact Nat.mul_div_cancel' hd

lemma minorK'_pos {q a t S N : ℕ} (r₁ r₂ : CircleRep q a t S N) :
    0 < minorK' r₁ r₂ := by
  have hmul := minorK'_mul_K r₁ r₂
  have hS := r₁.S_pos
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hmul; omega)

lemma minorK_pos {q a t S N : ℕ} (r₁ r₂ : CircleRep q a t S N) :
    0 < minorK r₁ r₂ := by
  have hmul := minorK'_mul_K r₁ r₂
  have hS := r₁.S_pos
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)

private lemma minor_pos_and_sq_sum {q a t S N : ℕ} (hq : 1 ≤ q)
    (r₁ r₂ : CircleRep q a t S N) (hd_lt : r₂.d < r₁.d) :
    (q * r₁.d) ^ 2 + (2 * r₁.x * r₁.y) ^ 2 = S ^ 2 ∧
    (q * r₂.d) ^ 2 + (2 * r₂.x * r₂.y) ^ 2 = S ^ 2 ∧
    (2 * r₁.x * r₁.y) * (q * r₂.d) < (q * r₁.d) * (2 * r₂.x * r₂.y) := by
  have hsq : ∀ r : CircleRep q a t S N, (q * r.d) ^ 2 + (2 * r.x * r.y) ^ 2 = S ^ 2 := by
    intro r
    have hyx : r.y ^ 2 ≤ r.x ^ 2 := Nat.pow_le_pow_left r.hy_lt_x.le 2
    have h1 : ((q * r.d : ℕ) : ℤ) = (r.x : ℤ) ^ 2 - (r.y : ℤ) ^ 2 := by
      rw [r.hdiff, Nat.cast_sub hyx]; push_cast; rfl
    have h2 : (r.x : ℤ) ^ 2 + (r.y : ℤ) ^ 2 = (S : ℤ) := by exact_mod_cast r.hsum
    have h3 : ((q * r.d : ℕ) : ℤ) ^ 2 + ((2 * r.x * r.y : ℕ) : ℤ) ^ 2 = (S : ℤ) ^ 2 := by
      rw [h1, ← h2]; push_cast; ring
    exact_mod_cast h3
  have hab1 := hsq r₁
  have hab2 := hsq r₂
  have ha_lt : q * r₂.d < q * r₁.d := Nat.mul_lt_mul_of_pos_left hd_lt (by omega)
  have hb_lt : 2 * r₁.x * r₁.y < 2 * r₂.x * r₂.y := by
    have ha_sq : (q * r₂.d) ^ 2 < (q * r₁.d) ^ 2 := Nat.pow_lt_pow_left ha_lt (by norm_num)
    have hb_sq : (2 * r₁.x * r₁.y) ^ 2 < (2 * r₂.x * r₂.y) ^ 2 := by omega
    by_contra h
    exact absurd (Nat.pow_le_pow_left (not_lt.mp h) 2) (not_le_of_gt hb_sq)
  have ha₂_pos : 0 < q * r₂.d := Nat.mul_pos (by omega) r₂.hd_pos
  have hb₂_pos : 0 < 2 * r₂.x * r₂.y :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) r₂.hx_pos) r₂.hy_pos
  have hD_pos : (2 * r₁.x * r₁.y) * (q * r₂.d) < (q * r₁.d) * (2 * r₂.x * r₂.y) := by
    calc (2 * r₁.x * r₁.y) * (q * r₂.d)
        < (2 * r₂.x * r₂.y) * (q * r₂.d) := Nat.mul_lt_mul_of_pos_right hb_lt ha₂_pos
      _ < (2 * r₂.x * r₂.y) * (q * r₁.d) := Nat.mul_lt_mul_of_pos_left ha_lt hb₂_pos
      _ = (q * r₁.d) * (2 * r₂.x * r₂.y) := mul_comm _ _
  exact ⟨hab1, hab2, hD_pos⟩

private lemma minor_Ksq_dvd {q a t S N : ℕ}
    (r₁ r₂ : CircleRep q a t S N)
    (hD_pos : (2 * r₁.x * r₁.y) * (q * r₂.d) < (q * r₁.d) * (2 * r₂.x * r₂.y)) :
    (minorK' r₁ r₂) ^ 2 ∣ (q * r₁.d) * (2 * r₂.x * r₂.y) - (2 * r₁.x * r₁.y) * (q * r₂.d) ∧
    (minorK r₁ r₂) ^ 2 ∣ (q * r₁.d) * (2 * r₂.x * r₂.y) + (2 * r₁.x * r₁.y) * (q * r₂.d) := by
  set D : ℕ := (q * r₁.d) * (2 * r₂.x * r₂.y) - (2 * r₁.x * r₁.y) * (q * r₂.d)
  set E : ℕ := (q * r₁.d) * (2 * r₂.x * r₂.y) + (2 * r₁.x * r₁.y) * (q * r₂.d)
  set K' : ℕ := minorK' r₁ r₂
  set K : ℕ := minorK r₁ r₂
  have hK'K : K' * K = S := minorK'_mul_K r₁ r₂
  have hK'_pos : 0 < K' := minorK'_pos r₁ r₂
  have hK_pos : 0 < K := minorK_pos r₁ r₂
  set g : GaussianInt := EuclideanDomain.gcd r₁.z r₂.z
  obtain ⟨u, hu⟩ : g ∣ r₁.z := EuclideanDomain.gcd_dvd_left r₁.z r₂.z
  obtain ⟨v, hv⟩ : g ∣ r₂.z := EuclideanDomain.gcd_dvd_right r₁.z r₂.z
  have hg0 : g ≠ 0 := fun h0 => r₁.z_ne_zero (by rw [hu, h0, zero_mul])
  have hg_norm : g.norm.natAbs = K' := rfl
  have hu_norm : u.norm.natAbs = K := by
    have h1 := congr_arg (fun z : GaussianInt => z.norm.natAbs) hu
    rw [r₁.z_norm_natAbs, gint_norm_natAbs_mul, hg_norm] at h1
    exact Nat.eq_of_mul_eq_mul_left hK'_pos (h1.symm.trans hK'K.symm)
  have hv_norm : v.norm.natAbs = K := by
    have h1 := congr_arg (fun z : GaussianInt => z.norm.natAbs) hv
    rw [r₂.z_norm_natAbs, gint_norm_natAbs_mul, hg_norm] at h1
    exact Nat.eq_of_mul_eq_mul_left hK'_pos (h1.symm.trans hK'K.symm)
  have hgcd_uv : IsUnit (EuclideanDomain.gcd u v) := by
    set d := EuclideanDomain.gcd u v
    have hdu : g * d ∣ r₁.z := by
      rw [hu]; exact mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left u v)
    have hdv : g * d ∣ r₂.z := by
      rw [hv]; exact mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right u v)
    rcases EuclideanDomain.dvd_gcd hdu hdv with ⟨c, hc⟩
    have h1 : d * c = 1 := mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hc, mul_one])
    exact isUnit_iff_exists_inv.mpr ⟨c, h1⟩
  have huv_norm_eq : u * star u = v * star v := by
    rw [gint_mul_star, gint_mul_star, ← GaussianInt.abs_natCast_norm u,
      ← GaussianInt.abs_natCast_norm v, hu_norm, hv_norm]
  have hu_dvd_star_v : u ∣ star v := by
    -- Bezout: EuclideanDomain.gcd u v = u * gcdA u v + v * gcdB u v is a unit
    rcases hgcd_uv with ⟨w0, hw0⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab u v
    rw [← hw0] at hbez
    have hprod : (w0 : GaussianInt) * star v =
        u * (EuclideanDomain.gcdA u v * star v + star u * EuclideanDomain.gcdB u v) := by
      calc (w0 : GaussianInt) * star v
          = (u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v) * star v := by rw [hbez]
        _ = u * (EuclideanDomain.gcdA u v * star v) + (v * star v) * EuclideanDomain.gcdB u v := by ring
        _ = u * (EuclideanDomain.gcdA u v * star v) + (u * star u) * EuclideanDomain.gcdB u v := by rw [huv_norm_eq]
        _ = u * (EuclideanDomain.gcdA u v * star v + star u * EuclideanDomain.gcdB u v) := by ring
    let w0inv : GaussianInt := ((w0⁻¹ : GaussianIntˣ) : GaussianInt)
    refine ⟨(EuclideanDomain.gcdA u v * star v + star u * EuclideanDomain.gcdB u v) * w0inv, ?_⟩
    calc star v = w0inv * ((w0 : GaussianInt) * star v) := by
          rw [← mul_assoc]; simp [w0inv]
      _ = w0inv * (u * (EuclideanDomain.gcdA u v * star v + star u * EuclideanDomain.gcdB u v)) := by rw [hprod]
      _ = u * ((EuclideanDomain.gcdA u v * star v + star u * EuclideanDomain.gcdB u v) * w0inv) := by ring
  obtain ⟨w, hw⟩ := hu_dvd_star_v
  have hv_eq : v = star w * star u := by
    have := congr_arg star hw
    simpa [star_mul, star_star, mul_comm] using this
  have hK'sq_dvd_D : K' ^ 2 ∣ D := by
    have hprod : star (r₁.z ^ 2) * r₂.z ^ 2 = ((K' ^ 2 : ℕ) : GaussianInt) * (star u * v) ^ 2 := by
      have h1 : star r₁.z * r₂.z = (K' : GaussianInt) * (star u * v) := by
        calc star r₁.z * r₂.z = star (g * u) * (g * v) := by rw [hu, hv]
        _ = (g * star g) * (star u * v) := by rw [star_mul]; ring
        _ = (K' : GaussianInt) * (star u * v) := by
          rw [gint_mul_star, ← GaussianInt.abs_natCast_norm g, hg_norm]; rfl
      calc star (r₁.z ^ 2) * r₂.z ^ 2 = (star r₁.z * r₂.z) ^ 2 := by rw [star_pow]; ring
      _ = ((K' : GaussianInt) * (star u * v)) ^ 2 := by rw [h1]
      _ = ((K' ^ 2 : ℕ) : GaussianInt) * (star u * v) ^ 2 := by push_cast; ring
    have him : (star (r₁.z ^ 2) * r₂.z ^ 2).im = (D : ℤ) := by
      rw [r₁.z_sq, r₂.z_sq]
      simp only [Zsqrtd.star_mk, Zsqrtd.im_mul, D]
      rw [Nat.cast_sub hD_pos.le]
      push_cast; ring
    have him2 := congr_arg Zsqrtd.im hprod
    rw [him] at him2
    simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at him2
    exact Int.natCast_dvd_natCast.mp ⟨((star u * v) ^ 2).im, him2⟩
  have hKsq_dvd_E : K ^ 2 ∣ E := by
    have hprod : r₁.z ^ 2 * r₂.z ^ 2 = ((K ^ 2 : ℕ) : GaussianInt) * (g ^ 2 * star w) ^ 2 := by
      have h1 : r₁.z * r₂.z = (K : GaussianInt) * (g ^ 2 * star w) := by
        calc r₁.z * r₂.z = (g * u) * (g * (star w * star u)) := by rw [hu, hv, hv_eq]
        _ = (u * star u) * (g ^ 2 * star w) := by ring
        _ = (K : GaussianInt) * (g ^ 2 * star w) := by
          rw [gint_mul_star, ← GaussianInt.abs_natCast_norm u, hu_norm]; rfl
      calc r₁.z ^ 2 * r₂.z ^ 2 = (r₁.z * r₂.z) ^ 2 := by ring
      _ = ((K : GaussianInt) * (g ^ 2 * star w)) ^ 2 := by rw [h1]
      _ = ((K ^ 2 : ℕ) : GaussianInt) * (g ^ 2 * star w) ^ 2 := by push_cast; ring
    have him : (r₁.z ^ 2 * r₂.z ^ 2).im = (E : ℤ) := by
      rw [r₁.z_sq, r₂.z_sq]
      simp only [Zsqrtd.im_mul, E]
      push_cast; ring
    have him2 := congr_arg Zsqrtd.im hprod
    rw [him] at him2
    simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero] at him2
    exact Int.natCast_dvd_natCast.mp ⟨((g ^ 2 * star w) ^ 2).im, him2⟩
  exact ⟨hK'sq_dvd_D, hKsq_dvd_E⟩

private lemma minor_odd_xy_of_even_q {q a t S N : ℕ}
    (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t) (hq2 : 2 ∣ q)
    (r : CircleRep q a t S N) :
    r.x % 2 = 1 ∧ r.y % 2 = 1 ∧ S % 4 = 2 := by
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have h21 : 2 ∣ Nat.gcd q a := Nat.dvd_gcd hq2 (by omega)
    rw [hcop.gcd_eq_one] at h21; omega
  have htd : 2 ∣ t + r.d := by have := r.hd_mod; omega
  have h2x : 2 * r.x ^ 2 = 2 * a + q * (t + r.d) := by
    have hyx : r.y ^ 2 ≤ r.x ^ 2 := Nat.pow_le_pow_left r.hy_lt_x.le 2
    have hsub : r.x ^ 2 = r.y ^ 2 + q * r.d := by have := r.hdiff; omega
    have hsum := r.hsum
    calc 2 * r.x ^ 2 = (r.x ^ 2 + r.y ^ 2) + q * r.d := by omega
      _ = S + q * r.d := by rw [hsum]
      _ = (2 * a + q * t) + q * r.d := congr_arg (· + q * r.d) hS_eq
      _ = 2 * a + q * (t + r.d) := by ring
  have h4q : 4 ∣ q * (t + r.d) := by
    rcases hq2 with ⟨q', rfl⟩; rcases htd with ⟨s', hs'⟩
    exact ⟨q' * s', by rw [hs']; ring⟩
  rcases h4q with ⟨k, hk⟩
  have hx_sq : r.x ^ 2 % 2 = 1 := by omega
  have hx_odd : r.x % 2 = 1 := by
    have hpm : (r.x % 2) ^ 2 % 2 = 1 := by simpa [Nat.pow_mod] using hx_sq
    rcases Nat.mod_two_eq_zero_or_one r.x with h | h
    · rw [h] at hpm; norm_num at hpm
    · exact h
  have hy_odd : r.y % 2 = 1 := by
    have hS_even : S % 2 = 0 := by
      rcases hq2 with ⟨q', rfl⟩
      have : S = 2 * (a + q' * t) := by rw [hS_eq]; ring
      omega
    have hy_sq : r.y ^ 2 % 2 = 1 := by have := r.hsum; omega
    have hpm : (r.y % 2) ^ 2 % 2 = 1 := by simpa [Nat.pow_mod] using hy_sq
    rcases Nat.mod_two_eq_zero_or_one r.y with h | h
    · rw [h] at hpm; norm_num at hpm
    · exact h
  have hx4 : r.x ^ 2 % 4 = 1 := by
    have : r.x = 2 * (r.x / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hy4 : r.y ^ 2 % 4 = 1 := by
    have : r.y = 2 * (r.y / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  exact ⟨hx_odd, hy_odd, by have := r.hsum; omega⟩

private lemma minor_qKsq_dvd {q a t S N : ℕ}
    (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r₁ r₂ : CircleRep q a t S N)
    (hD_pos : (2 * r₁.x * r₁.y) * (q * r₂.d) < (q * r₁.d) * (2 * r₂.x * r₂.y)) :
    q * (minorK' r₁ r₂) ^ 2 ∣ (q * r₁.d) * (2 * r₂.x * r₂.y) - (2 * r₁.x * r₁.y) * (q * r₂.d) ∧
    q * (minorK r₁ r₂) ^ 2 ∣ (q * r₁.d) * (2 * r₂.x * r₂.y) + (2 * r₁.x * r₁.y) * (q * r₂.d) := by
  set D : ℕ := (q * r₁.d) * (2 * r₂.x * r₂.y) - (2 * r₁.x * r₁.y) * (q * r₂.d)
  set E : ℕ := (q * r₁.d) * (2 * r₂.x * r₂.y) + (2 * r₁.x * r₁.y) * (q * r₂.d)
  set K' : ℕ := minorK' r₁ r₂
  set K : ℕ := minorK r₁ r₂
  have hK'K : K' * K = S := minorK'_mul_K r₁ r₂
  have hK'_pos : 0 < K' := minorK'_pos r₁ r₂
  have hK_pos : 0 < K := minorK_pos r₁ r₂
  have hSpos : 0 < S := r₁.S_pos
  obtain ⟨hK'sq_dvd_D, hKsq_dvd_E⟩ := minor_Ksq_dvd r₁ r₂ hD_pos
  have hq_dvd_D : q ∣ D := by
    have h1 : (D : ℤ) = (q : ℤ) * ((r₁.d : ℤ) * (2 * r₂.x * r₂.y) - (2 * r₁.x * r₁.y) * r₂.d) := by
      simp only [D]; rw [Nat.cast_sub hD_pos.le]; push_cast; ring
    exact Int.natCast_dvd_natCast.mp ⟨_, h1⟩
  have hq_dvd_E : q ∣ E := ⟨r₁.d * (2 * r₂.x * r₂.y) + (2 * r₁.x * r₁.y) * r₂.d, by simp only [E]; ring⟩
  have hgcd_qS : Nat.gcd q S = Nat.gcd q 2 := by
    rw [hS_eq, mul_comm q t, Nat.gcd_add_mul_right_right, mul_comm 2 a,
      Nat.gcd_comm q (a * 2), Nat.gcd_comm q 2]
    exact hcop.symm.gcd_mul_left_cancel 2
  constructor
  · by_cases hq2 : 2 ∣ q
    · obtain ⟨hx1, hy1, hS4⟩ := minor_odd_xy_of_even_q hcop hS_eq hq2 r₁
      obtain ⟨hx2, hy2, _⟩ := minor_odd_xy_of_even_q hcop hS_eq hq2 r₂
      have hK'_v2 : K'.factorization 2 = 1 := by
        have h1 := gint_gcd_norm_factorization_non_split Nat.prime_two (by norm_num)
          hSpos.ne' r₁.z_norm_natAbs r₂.z_norm_natAbs
        have hSv2 : S.factorization 2 = 1 := by
          apply le_antisymm
          · by_contra h
            have h4 : 2 ^ 2 ∣ S :=
              (Nat.prime_two.pow_dvd_iff_le_factorization hSpos.ne').mpr (by omega)
            omega
          · have h2S : 2 ^ 1 ∣ S := by omega
            exact (Nat.prime_two.pow_dvd_iff_le_factorization hSpos.ne').mp h2S
        rw [← hSv2]; exact h1
      obtain ⟨K'', hK''⟩ : 2 ∣ K' := by
        have h21 : 2 ^ 1 ∣ K' :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hK'_pos.ne').mpr (by omega)
        simpa [pow_one] using h21
      have hK''_odd : ¬ 2 ∣ K'' := by
        intro hd
        have h4 : 2 ^ 2 ∣ K' := by rcases hd with ⟨r, rfl⟩; exact ⟨r, by rw [hK'']; ring⟩
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hK'_pos.ne').mp h4
        omega
      have hcop_qK'' : q.Coprime K'' := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd q K'' ∣ Nat.gcd q S :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans ⟨2, by rw [hK'']; ring⟩ ⟨K, hK'K.symm⟩))
        rw [hgcd_qS] at hd1
        have hd2 : Nat.gcd q K'' ∣ 2 := dvd_trans hd1 (Nat.gcd_dvd_right q 2)
        rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
        · exact h1
        · exfalso; exact hK''_odd (h2 ▸ Nat.gcd_dvd_right q K'')
      have hcop_4q_K''sq : (4 * q).Coprime (K'' ^ 2) := by
        refine (Nat.Coprime.mul_left ?_ hcop_qK'').pow_right 2
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hK''_odd).pow_left 2
      have h4q_dvd_D : 4 * q ∣ D := by
        have hd_mod_eq : r₁.d % 2 = r₂.d % 2 := by rw [r₁.hd_mod, r₂.hd_mod]
        have hpar : (2 : ℤ) ∣ ((r₁.d : ℤ) * r₂.x * r₂.y - (r₂.d : ℤ) * r₁.x * r₁.y) := by
          apply Int.dvd_of_emod_eq_zero
          have h1 : (r₁.x : ℤ) % 2 = 1 := by omega
          have h2 : (r₁.y : ℤ) % 2 = 1 := by omega
          have h3 : (r₂.x : ℤ) % 2 = 1 := by omega
          have h4 : (r₂.y : ℤ) % 2 = 1 := by omega
          have h5 : (r₁.d : ℤ) % 2 = (r₂.d : ℤ) % 2 := by omega
          rw [Int.sub_emod, Int.mul_emod ((r₁.d : ℤ) * r₂.x), Int.mul_emod (r₁.d : ℤ),
            Int.mul_emod ((r₂.d : ℤ) * r₁.x), Int.mul_emod (r₂.d : ℤ), h1, h2, h3, h4, h5]
          omega
        rcases hpar with ⟨m, hm⟩
        have hD_eq : (D : ℤ) = (4 * q : ℕ) * m := by
          have h1 : (D : ℤ) = 2 * (q : ℤ) * ((r₁.d : ℤ) * r₂.x * r₂.y - (r₂.d : ℤ) * r₁.x * r₁.y) := by
            simp only [D]; rw [Nat.cast_sub hD_pos.le]; push_cast; ring
          rw [h1, hm]; push_cast; ring
        exact Int.natCast_dvd_natCast.mp ⟨m, hD_eq⟩
      have hK''sq_dvd_D : K'' ^ 2 ∣ D :=
        dvd_trans (show K'' ^ 2 ∣ K' ^ 2 by rw [hK'']; exact ⟨4, by ring⟩) hK'sq_dvd_D
      have hrew : q * K' ^ 2 = 4 * q * K'' ^ 2 := by rw [hK'']; ring
      rw [hrew]
      exact hcop_4q_K''sq.mul_dvd_of_dvd_of_dvd h4q_dvd_D hK''sq_dvd_D
    · have hcop_qS : q.Coprime S := by
        rw [Nat.coprime_iff_gcd_eq_one, hgcd_qS]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr hq2).symm.gcd_eq_one
      exact ((hcop_qS.coprime_dvd_right ⟨K, hK'K.symm⟩).pow_right 2).mul_dvd_of_dvd_of_dvd
        hq_dvd_D hK'sq_dvd_D
  · have hcop_qK : q.Coprime K := by
      by_cases hq2 : 2 ∣ q
      · have hK'_v2 := gint_gcd_norm_factorization_non_split Nat.prime_two (by norm_num)
          hSpos.ne' r₁.z_norm_natAbs r₂.z_norm_natAbs
        have hKv2 : K.factorization 2 = 0 := by
          have hadd : (K' * K).factorization 2 = K'.factorization 2 + K.factorization 2 := by
            rw [Nat.factorization_mul hK'_pos.ne' hK_pos.ne']; rfl
          rw [hK'K] at hadd
          have h1 : K'.factorization 2 = S.factorization 2 := hK'_v2
          omega
        have hK_odd : ¬ 2 ∣ K := by
          intro hd
          have h2K : 2 ^ 1 ∣ K := by simpa [pow_one] using hd
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hK_pos.ne').mp h2K
          omega
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd q K ∣ Nat.gcd q S :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) ⟨K', by rw [mul_comm, hK'K]⟩)
        rw [hgcd_qS] at hd1
        have hd2 : Nat.gcd q K ∣ 2 := dvd_trans hd1 (Nat.gcd_dvd_right q 2)
        rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
        · exact h1
        · exfalso; exact hK_odd (h2 ▸ Nat.gcd_dvd_right q K)
      · have hcop_qS : q.Coprime S := by
          rw [Nat.coprime_iff_gcd_eq_one, hgcd_qS]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr hq2).symm.gcd_eq_one
        exact hcop_qS.coprime_dvd_right ⟨K', by rw [mul_comm, hK'K]⟩
    exact (hcop_qK.pow_right 2).mul_dvd_of_dvd_of_dvd hq_dvd_E hKsq_dvd_E

lemma minor_factorization {q a t S N : ℕ}
    (hq : 1 ≤ q) (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r₁ r₂ : CircleRep q a t S N) (hd_lt : r₂.d < r₁.d) :
    let a₁ : ℕ := q * r₁.d
    let b₁ : ℕ := 2 * r₁.x * r₁.y
    let a₂ : ℕ := q * r₂.d
    let b₂ : ℕ := 2 * r₂.x * r₂.y
    b₁ * a₂ < a₁ * b₂ ∧
    ∃ Jm Jp : ℕ,
      1 ≤ Jm ∧ Jm ≤ N ^ 2 ∧ 1 ≤ Jp ∧ Jp ≤ N ^ 2 ∧
      a₁ * b₂ - b₁ * a₂ = q * (minorK' r₁ r₂) ^ 2 * Jm ∧
      a₁ * b₂ + b₁ * a₂ = q * (minorK r₁ r₂) ^ 2 * Jp ∧
      Jm * Jp = r₁.d ^ 2 - r₂.d ^ 2 ∧
      (minorK' r₁ r₂) ^ 2 ≤ N * S ∧
      S ≤ N * (minorK r₁ r₂) ^ 2 := by
  intro a₁ b₁ a₂ b₂
  obtain ⟨hab1, hab2, hD_pos⟩ := minor_pos_and_sq_sum hq r₁ r₂ hd_lt
  refine ⟨hD_pos, ?_⟩
  obtain ⟨hqK'_dvd_D, hqK_dvd_E⟩ := minor_qKsq_dvd hcop hS_eq r₁ r₂ hD_pos
  set D : ℕ := a₁ * b₂ - b₁ * a₂
  set E : ℕ := a₁ * b₂ + b₁ * a₂
  set K' : ℕ := minorK' r₁ r₂
  set K : ℕ := minorK r₁ r₂
  have hK'K : K' * K = S := minorK'_mul_K r₁ r₂
  have hSpos : 0 < S := r₁.S_pos
  obtain ⟨Jm, hJm⟩ := hqK'_dvd_D
  obtain ⟨Jp, hJp⟩ := hqK_dvd_E
  have hJm_pos : 1 ≤ Jm := by
    by_contra h
    have h0 : Jm = 0 := by omega
    rw [h0, mul_zero] at hJm
    have hD_pos' : 0 < D := Nat.sub_pos_of_lt hD_pos
    omega
  have hJp_pos : 1 ≤ Jp := by
    by_contra h
    have h0 : Jp = 0 := by omega
    rw [h0, mul_zero] at hJp
    have hE_pos : 0 < E := by
      have : 0 < a₁ * b₂ := Nat.mul_pos (Nat.mul_pos (by omega) r₁.hd_pos)
        (Nat.mul_pos (Nat.mul_pos (by norm_num) r₂.hx_pos) r₂.hy_pos)
      omega
    omega
  have hDE : D * E = q ^ 2 * S ^ 2 * (r₁.d ^ 2 - r₂.d ^ 2) := by
    have hd_sq : r₂.d ^ 2 ≤ r₁.d ^ 2 := Nat.pow_le_pow_left hd_lt.le 2
    have hZ : (D : ℤ) * (E : ℤ) = (q : ℤ) ^ 2 * (S : ℤ) ^ 2 * ((r₁.d : ℤ) ^ 2 - (r₂.d : ℤ) ^ 2) := by
      have h1 : (D : ℤ) = (a₁ : ℤ) * b₂ - b₁ * a₂ := by
        simp only [D]; rw [Nat.cast_sub hD_pos.le]; push_cast; rfl
      have h2 : (E : ℤ) = (a₁ : ℤ) * b₂ + b₁ * a₂ := by simp only [E]; push_cast; rfl
      have hab1Z : (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 = (S : ℤ) ^ 2 := by exact_mod_cast hab1
      have hab2Z : (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 = (S : ℤ) ^ 2 := by exact_mod_cast hab2
      rw [h1, h2]
      have : ((a₁ : ℤ) * b₂ - b₁ * a₂) * ((a₁ : ℤ) * b₂ + b₁ * a₂) =
          (a₁ : ℤ) ^ 2 * ((S : ℤ) ^ 2 - a₂ ^ 2) - ((S : ℤ) ^ 2 - a₁ ^ 2) * a₂ ^ 2 := by
        nlinarith only [hab1Z, hab2Z]
      rw [this]
      simp only [a₁, a₂]; push_cast; ring
    have hZ2 : ((D * E : ℕ) : ℤ) = ((q ^ 2 * S ^ 2 * (r₁.d ^ 2 - r₂.d ^ 2) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd_sq]
      push_cast; exact hZ
    exact_mod_cast hZ2
  have hJmJp : Jm * Jp = r₁.d ^ 2 - r₂.d ^ 2 := by
    have h1 : q ^ 2 * S ^ 2 * (Jm * Jp) = q ^ 2 * S ^ 2 * (r₁.d ^ 2 - r₂.d ^ 2) := by
      calc q ^ 2 * S ^ 2 * (Jm * Jp)
          = q ^ 2 * (K' * K) ^ 2 * (Jm * Jp) := by rw [hK'K]
        _ = (q * K' ^ 2 * Jm) * (q * K ^ 2 * Jp) := by ring
        _ = D * E := by rw [← hJm, ← hJp]
        _ = q ^ 2 * S ^ 2 * (r₁.d ^ 2 - r₂.d ^ 2) := hDE
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hd1_sq : r₁.d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left r₁.hd_lt.le 2
  have hJm_le : Jm ≤ N ^ 2 := by
    have : Jm ≤ Jm * Jp := Nat.le_mul_of_pos_right Jm hJp_pos
    omega
  have hJp_le : Jp ≤ N ^ 2 := by
    have : Jp ≤ Jm * Jp := Nat.le_mul_of_pos_left Jp hJm_pos
    omega
  have hb2_le_S : b₂ ≤ S := by
    have h2 : (r₂.x : ℤ) ^ 2 + (r₂.y : ℤ) ^ 2 = (S : ℤ) := by exact_mod_cast r₂.hsum
    have h3 : (b₂ : ℤ) ≤ (S : ℤ) := by
      simp only [b₂]; push_cast; nlinarith only [h2, sq_nonneg ((r₂.x : ℤ) - (r₂.y : ℤ))]
    exact_mod_cast h3
  have hD_le : D ≤ q * N * S := by
    have h1 : D ≤ a₁ * b₂ := Nat.sub_le _ _
    have h2 : a₁ ≤ q * N := Nat.mul_le_mul_left q r₁.hd_lt.le
    exact le_trans h1 (Nat.mul_le_mul h2 hb2_le_S)
  have hK'sq_le : K' ^ 2 ≤ N * S := by
    have h1 : q * K' ^ 2 ≤ q * (N * S) := by
      calc q * K' ^ 2 ≤ q * K' ^ 2 * Jm := Nat.le_mul_of_pos_right _ hJm_pos
        _ = D := hJm.symm
        _ ≤ q * N * S := hD_le
        _ = q * (N * S) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hS_le_NKsq : S ≤ N * K ^ 2 := by
    have h1 : S * S ≤ S * (N * K ^ 2) := by
      calc S * S = (K' * K) * (K' * K) := by rw [hK'K]
        _ = K' ^ 2 * K ^ 2 := by ring
        _ ≤ (N * S) * K ^ 2 := Nat.mul_le_mul_right (K ^ 2) hK'sq_le
        _ = S * (N * K ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h1 hSpos
  exact ⟨Jm, Jp, hJm_pos, hJm_le, hJp_pos, hJp_le, hJm, hJp, hJmJp, hK'sq_le, hS_le_NKsq⟩

/-! ### Part C: Quartic equation from four representations and ABC bound -/

noncomputable def splitPrime (p : ℕ) : GaussianInt :=
  if h : p.Prime ∧ p % 4 = 1 then
    Classical.choose (gint_split_prime_exists h.1 h.2)
  else 1

lemma splitPrime_spec {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    let π := splitPrime p
    Prime π ∧ Prime (star π) ∧ π * star π = (p : GaussianInt) ∧
      ¬ Associated π (star π) ∧ π.norm.natAbs = p := by
  dsimp only [splitPrime]
  split_ifs with h
  · exact Classical.choose_spec (gint_split_prime_exists h.1 h.2)
  · exact absurd ⟨hp, hp4⟩ h

noncomputable def repAlpha {q a t S N : ℕ} (r : CircleRep q a t S N) (p : ℕ) : ℕ :=
  multiplicity (splitPrime p) r.z

noncomputable def repBeta {q a t S N : ℕ} (r : CircleRep q a t S N) (p : ℕ) : Bool :=
  decide (S.factorization p ≤ 2 * repAlpha r p)

noncomputable def repDelta {q a t S N : ℕ} (r : CircleRep q a t S N) (p : ℕ) : ℕ :=
  min (repAlpha r p) (S.factorization p - repAlpha r p)

def roundVal (e : ℕ) (b : Bool) : ℕ :=
  if b then e else 0

lemma repAlpha_le {q a t S N : ℕ} (r : CircleRep q a t S N) {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) :
    repAlpha r p ≤ S.factorization p := by
  obtain ⟨hπ, hπs, hmul, hnotass, hnorm⟩ := splitPrime_spec hp hp4
  have h := gint_norm_factorization_split hp hπ hπs hmul hnotass hnorm r.z_ne_zero
  rw [r.z_norm_natAbs] at h
  change multiplicity (splitPrime p) r.z ≤ S.factorization p
  omega

lemma repAlpha_sub_roundVal {e α : ℕ} (hα : α ≤ e) :
    ((α : ℤ) - (roundVal e (decide (e ≤ 2 * α)) : ℤ)).natAbs = min α (e - α) := by
  by_cases h : e ≤ 2 * α <;> simp [roundVal, h] <;> omega

lemma two_mul_repDelta_le {q a t S N : ℕ}
    (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r : CircleRep q a t S N) {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    2 * repDelta r p ≤ r.d.factorization p := by
  set k := repDelta r p
  by_cases hk0 : k = 0
  · omega
  obtain ⟨hπ, hπs, hmul, hnotass, hnorm⟩ := splitPrime_spec hp hp4
  have hsum_val := gint_norm_factorization_split hp hπ hπs hmul hnotass hnorm r.z_ne_zero
  rw [r.z_norm_natAbs] at hsum_val
  have hk_le_a : k ≤ multiplicity (splitPrime p) r.z := min_le_left _ _
  have hk_le_s : k ≤ multiplicity (star (splitPrime p)) r.z := by
    have : k ≤ S.factorization p - multiplicity (splitPrime p) r.z := min_le_right _ _
    omega
  have hSpos : 0 < S := r.S_pos
  have hp_dvd_S : p ∣ S := by
    have h1 : 1 ≤ S.factorization p := by omega
    have h2 : p ^ 1 ∣ S := (hp.pow_dvd_iff_le_factorization hSpos.ne').mpr h1
    simpa [pow_one] using h2
  have hp_not_dvd_q : ¬ p ∣ q := by
    intro hpq
    have hp_dvd_2a : p ∣ 2 * a := by
      have hqt : p ∣ q * t := dvd_mul_of_dvd_left hpq t
      have hsub : 2 * a = S - q * t := by omega
      rw [hsub]
      exact Nat.dvd_sub hp_dvd_S hqt
    have hp_not_dvd_2 : ¬ p ∣ 2 := by
      intro h2
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    have hp_dvd_a : p ∣ a := (hp.dvd_mul.mp hp_dvd_2a).resolve_left hp_not_dvd_2
    have hp_dvd_1 : p ∣ Nat.gcd q a := Nat.dvd_gcd hpq hp_dvd_a
    rw [hcop.gcd_eq_one] at hp_dvd_1
    exact hp.not_dvd_one hp_dvd_1
  -- Show (p : GaussianInt)^k | r.z
  have hπk_dvd : splitPrime p ^ k ∣ r.z :=
    (gint_finiteMultiplicity hπ r.z_ne_zero).pow_dvd_iff_le_multiplicity.mpr hk_le_a
  obtain ⟨w, hw⟩ := hπk_dvd
  have hw0 : w ≠ 0 := fun h0 => r.z_ne_zero (by rw [hw, h0, mul_zero])
  have hstar_not_dvd_π : ¬ star (splitPrime p) ∣ splitPrime p := by
    rintro ⟨u, hu⟩
    rcases hπ.irreducible.isUnit_or_isUnit hu with h1 | h2
    · exact hπs.not_isUnit h1
    · exact hnotass (Associated.symm ⟨h2.unit, by rw [h2.unit_spec, ← hu]⟩)
  have hval_π_zero : multiplicity (star (splitPrime p)) (splitPrime p ^ k) = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    intro hd
    exact hstar_not_dvd_π (hπs.dvd_of_dvd_pow hd)
  have hval_w : multiplicity (star (splitPrime p)) w = multiplicity (star (splitPrime p)) r.z := by
    have hfin : FiniteMultiplicity (star (splitPrime p)) (splitPrime p ^ k * w) := by
      rw [← hw]; exact gint_finiteMultiplicity hπs r.z_ne_zero
    have h1 := multiplicity_mul hπs hfin
    rw [← hw, hval_π_zero, zero_add] at h1
    exact h1.symm
  have hsk_dvd_w : star (splitPrime p) ^ k ∣ w :=
    (gint_finiteMultiplicity hπs hw0).pow_dvd_iff_le_multiplicity.mpr (by omega)
  obtain ⟨w', hw'⟩ := hsk_dvd_w
  have hpk_dvd_z : ((p ^ k : ℕ) : GaussianInt) ∣ r.z := by
    refine ⟨w', ?_⟩
    rw [hw, hw', ← mul_assoc, ← mul_pow, hmul]
    push_cast; rfl
  rw [gint_natCast_dvd_iff] at hpk_dvd_z
  have hpk_x : p ^ k ∣ r.x := Int.natCast_dvd_natCast.mp hpk_dvd_z.1
  have hpk_y : p ^ k ∣ r.y := Int.natCast_dvd_natCast.mp hpk_dvd_z.2
  have hp2k_x2 : p ^ (2 * k) ∣ r.x ^ 2 := by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd hpk_x 2
  have hp2k_y2 : p ^ (2 * k) ∣ r.y ^ 2 := by
    rw [pow_mul']; exact pow_dvd_pow_of_dvd hpk_y 2
  have hp2k_qd : p ^ (2 * k) ∣ q * r.d := by
    rw [r.hdiff]; exact Nat.dvd_sub hp2k_x2 hp2k_y2
  have hcop_pq : (p ^ (2 * k)).Coprime q :=
    (hp.coprime_iff_not_dvd.mpr hp_not_dvd_q).pow_left (2 * k)
  have hp2k_d : p ^ (2 * k) ∣ r.d := hcop_pq.dvd_of_dvd_mul_left hp2k_qd
  have hd0 : r.d ≠ 0 := by have := r.hd_pos; omega
  exact (hp.pow_dvd_iff_le_factorization hd0).mp hp2k_d

def isSplit22 (ν : Fin 3) (f : Fin 4 → Bool) : Bool :=
  match ν with
  | ⟨0, _⟩ => (f 0 == f 1) && (f 2 == f 3) && (f 0 != f 2)
  | ⟨1, _⟩ => (f 0 == f 3) && (f 1 == f 2) && (f 0 != f 1)
  | ⟨2, _⟩ => (f 0 == f 2) && (f 1 == f 3) && (f 0 != f 1)

private def roundedPairVal (e : ℕ) (ν : Fin 3) (f : Fin 4 → Bool) : ℕ :=
  match ν with
  | ⟨0, _⟩ => (if f 0 == f 1 then e else 0) + (if f 2 == f 3 then e else 0)
  | ⟨1, _⟩ => (if f 0 == f 3 then e else 0) + (if f 1 == f 2 then e else 0)
  | ⟨2, _⟩ => (if f 0 == f 2 then e else 0) + (if f 1 == f 3 then e else 0)

private lemma roundedPairVal_mul (e : ℕ) (ν : Fin 3) (f : Fin 4 → Bool) :
    roundedPairVal e ν f = e * roundedPairVal 1 ν f := by
  fin_cases ν <;> simp only [roundedPairVal] <;> split_ifs <;> ring

private lemma roundedPairVal_one_sub_min :
    ∀ (ν : Fin 3) (b0 b1 b2 b3 : Bool),
      roundedPairVal 1 ν ![b0, b1, b2, b3] -
        min (roundedPairVal 1 0 ![b0, b1, b2, b3])
          (min (roundedPairVal 1 1 ![b0, b1, b2, b3]) (roundedPairVal 1 2 ![b0, b1, b2, b3])) =
      if isSplit22 ν ![b0, b1, b2, b3] then 2 else 0 := by
  decide

private lemma roundedPairVal_sub_min (e : ℕ) (ν : Fin 3) (f : Fin 4 → Bool) :
    roundedPairVal e ν f -
      min (roundedPairVal e 0 f) (min (roundedPairVal e 1 f) (roundedPairVal e 2 f)) =
    if isSplit22 ν f then 2 * e else 0 := by
  have hfeq : f = ![f 0, f 1, f 2, f 3] := by
    ext i; fin_cases i <;> rfl
  have hmin_mul : ∀ a b : ℕ, min (e * a) (e * b) = e * min a b := fun a b => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left e h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left e h)]
  rw [roundedPairVal_mul e ν f, roundedPairVal_mul e 0 f, roundedPairVal_mul e 1 f,
    roundedPairVal_mul e 2 f, hmin_mul, hmin_mul, ← Nat.mul_sub_left_distrib, hfeq,
    roundedPairVal_one_sub_min]
  split_ifs <;> ring

private lemma isSplit22_unique_aux :
    ∀ (ν₁ ν₂ : Fin 3) (b0 b1 b2 b3 : Bool),
      isSplit22 ν₁ ![b0, b1, b2, b3] = true → isSplit22 ν₂ ![b0, b1, b2, b3] = true → ν₁ = ν₂ := by
  decide

private lemma isSplit22_unique {ν₁ ν₂ : Fin 3} {f : Fin 4 → Bool}
    (h1 : isSplit22 ν₁ f = true) (h2 : isSplit22 ν₂ f = true) : ν₁ = ν₂ := by
  have hfeq : f = ![f 0, f 1, f 2, f 3] := by
    ext i; fin_cases i <;> rfl
  rw [hfeq] at h1 h2
  exact isSplit22_unique_aux ν₁ ν₂ (f 0) (f 1) (f 2) (f 3) h1 h2

private lemma abs_sub_min3_le {x0 x1 x2 y0 y1 y2 Δ : ℤ}
    (h0 : |x0 - y0| ≤ Δ) (h1 : |x1 - y1| ≤ Δ) (h2 : |x2 - y2| ≤ Δ) :
    |min x0 (min x1 x2) - min y0 (min y1 y2)| ≤ Δ := by
  rw [abs_le] at h0 h1 h2 ⊢
  omega

lemma prod_prime_pow_pos {S : ℕ} (T : Finset ℕ) (hT : T ⊆ S.primeFactors) :
    0 < T.prod (fun r => r ^ S.factorization r) :=
  Finset.prod_pos fun _ hr => pow_pos (Nat.prime_of_mem_primeFactors (hT hr)).pos _

lemma factorization_prod_prime_pow {S : ℕ}
    (T : Finset ℕ) (hT : T ⊆ S.primeFactors) (p : ℕ) :
    (T.prod (fun r => r ^ S.factorization r)).factorization p =
      if p ∈ T then S.factorization p else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_self a s))
    have hs : s ⊆ S.primeFactors := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have ha_ne : a ^ S.factorization a ≠ 0 := pow_ne_zero _ ha.ne_zero
    have hs_ne : s.prod (fun r => r ^ S.factorization r) ≠ 0 := (prod_prime_pow_pos s hs).ne'
    rw [Finset.prod_insert has, Nat.factorization_mul ha_ne hs_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih hs]
    by_cases hpa : p = a
    · subst hpa
      simp only [Finset.mem_insert_self, ite_true, has, ite_false, add_zero,
        ha.factorization_self, mul_one]
    · have h0 : a.factorization p = 0 := by
        rw [ha.factorization, Finsupp.single_apply]
        split_ifs with heq
        · exact absurd heq.symm hpa
        · rfl
      rw [h0, mul_zero, zero_add]
      simp [Finset.mem_insert, hpa]

noncomputable def quadP {q a t S N : ℕ}
    (r : Fin 4 → CircleRep q a t S N) (ν : Fin 3) : ℕ :=
  (S.primeFactors.filter (fun p => p % 4 = 1 ∧ isSplit22 ν (fun i => repBeta (r i) p))).prod
    (fun p => p ^ S.factorization p)

lemma quadP_pos {q a t S N : ℕ} (r : Fin 4 → CircleRep q a t S N) (ν : Fin 3) :
    0 < quadP r ν :=
  prod_prime_pow_pos _ (Finset.filter_subset _ _)

private lemma quadP_coprime {q a t S N : ℕ} (r : Fin 4 → CircleRep q a t S N)
    {ν₁ ν₂ : Fin 3} (hne : ν₁ ≠ ν₂) :
    (quadP r ν₁).Coprime (quadP r ν₂) := by
  have h1 : quadP r ν₁ ≠ 0 := (quadP_pos r ν₁).ne'
  have h2 : quadP r ν₂ ≠ 0 := (quadP_pos r ν₂).ne'
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hd1 : p ∣ quadP r ν₁ := dvd_trans hpd (Nat.gcd_dvd_left _ _)
  have hd2 : p ∣ quadP r ν₂ := dvd_trans hpd (Nat.gcd_dvd_right _ _)
  have hv1 : 1 ≤ (quadP r ν₁).factorization p :=
    (hp.pow_dvd_iff_le_factorization h1).mp (by simpa [pow_one] using hd1)
  have hv2 : 1 ≤ (quadP r ν₂).factorization p :=
    (hp.pow_dvd_iff_le_factorization h2).mp (by simpa [pow_one] using hd2)
  rw [quadP, factorization_prod_prime_pow _ (Finset.filter_subset _ _)] at hv1 hv2
  split_ifs at hv1 with hm1
  · split_ifs at hv2 with hm2
    · simp only [Finset.mem_filter] at hm1 hm2
      exact hne (isSplit22_unique hm1.2.2 hm2.2.2)
    · omega
  · omega

private lemma abc_quartic_bound
    (K : ℝ) (hK : 1 ≤ K)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (5 / 4 : ℝ))
    {N P₀ P₁ P₂ c₀ c₁ c₂ : ℕ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hcop01 : P₀.Coprime P₁)
    (hc₀ : 0 < c₀ ∧ c₀ ≤ N ^ 20) (hc₁ : 0 < c₁ ∧ c₁ ≤ N ^ 20) (hc₂ : 0 < c₂ ∧ c₂ ≤ N ^ 20)
    (heq : c₀ * P₀ ^ 4 + c₁ * P₁ ^ 4 = c₂ * P₂ ^ 4) :
    ((max P₀ (max P₁ P₂) : ℕ) : ℝ) ≤ K ^ 4 * (N : ℝ) ^ 460 := by
  set T₀ := c₀ * P₀ ^ 4
  set T₁ := c₁ * P₁ ^ 4
  set T₂ := c₂ * P₂ ^ 4
  have hT₀ : 0 < T₀ := Nat.mul_pos hc₀.1 (pow_pos hP₀ 4)
  have hT₁ : 0 < T₁ := Nat.mul_pos hc₁.1 (pow_pos hP₁ 4)
  have hT₂ : 0 < T₂ := Nat.mul_pos hc₂.1 (pow_pos hP₂ 4)
  set G := Nat.gcd T₀ T₁
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_left T₁ hT₀
  have hG0 : G ∣ T₀ := Nat.gcd_dvd_left T₀ T₁
  have hG1 : G ∣ T₁ := Nat.gcd_dvd_right T₀ T₁
  have hG2 : G ∣ T₂ := by rw [← heq]; exact dvd_add hG0 hG1
  have hG_dvd_cc : G ∣ c₀ * c₁ := by
    rw [← Nat.factorization_le_iff_dvd hGpos.ne' (Nat.mul_pos hc₀.1 hc₁.1).ne']
    intro p
    by_cases hp : p.Prime
    · have hle0 : G.factorization p ≤ T₀.factorization p :=
        Nat.factorization_le_iff_dvd hGpos.ne' hT₀.ne' |>.mpr hG0 p
      have hle1 : G.factorization p ≤ T₁.factorization p :=
        Nat.factorization_le_iff_dvd hGpos.ne' hT₁.ne' |>.mpr hG1 p
      rw [Nat.factorization_mul hc₀.1.ne' (pow_ne_zero 4 hP₀.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle0
      rw [Nat.factorization_mul hc₁.1.ne' (pow_ne_zero 4 hP₁.ne'), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle1
      rw [Nat.factorization_mul hc₀.1.ne' hc₁.1.ne', Finsupp.add_apply]
      by_cases hp0 : P₀.factorization p = 0
      · omega
      · have hp1 : P₁.factorization p = 0 := by
          by_contra h1
          have hd0 : p ^ 1 ∣ P₀ := (hp.pow_dvd_iff_le_factorization hP₀.ne').mpr (by omega)
          have hd1 : p ^ 1 ∣ P₁ := (hp.pow_dvd_iff_le_factorization hP₁.ne').mpr (by omega)
          have hdg : p ∣ Nat.gcd P₀ P₁ := Nat.dvd_gcd (by simpa using hd0) (by simpa using hd1)
          rw [hcop01.gcd_eq_one] at hdg
          exact hp.not_dvd_one hdg
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hG_le : G ≤ N ^ 40 := by
    calc G ≤ c₀ * c₁ := Nat.le_of_dvd (Nat.mul_pos hc₀.1 hc₁.1) hG_dvd_cc
      _ ≤ N ^ 20 * N ^ 20 := Nat.mul_le_mul hc₀.2 hc₁.2
      _ = N ^ 40 := by rw [← pow_add]
  set U := T₀ / G
  set V := T₁ / G
  set W := T₂ / G
  have hGU : G * U = T₀ := Nat.mul_div_cancel' hG0
  have hGV : G * V = T₁ := Nat.mul_div_cancel' hG1
  have hGW : G * W = T₂ := Nat.mul_div_cancel' hG2
  have hUpos : 0 < U := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hGU; omega)
  have hVpos : 0 < V := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hGV; omega)
  have hWpos : 0 < W := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hGW; omega)
  have hUVW : U + V = W := by
    apply Nat.eq_of_mul_eq_mul_left hGpos
    rw [mul_add, hGU, hGV, hGW, heq]
  have hcopUV : U.Coprime V := Nat.coprime_div_gcd_div_gcd hGpos
  have hcopUW : U.Coprime W := by rw [← hUVW]; exact Nat.coprime_self_add_right.mpr hcopUV
  have hcopVW : V.Coprime W := by
    rw [← hUVW, add_comm U V]; exact Nat.coprime_self_add_right.mpr hcopUV.symm
  have hpair : ({U, V, W} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hcopUV
    · exact hcopUW
    · exact hcopUV.symm
    · exact absurd rfl hxy
    · exact hcopVW
    · exact hcopUW.symm
    · exact hcopVW.symm
    · exact absurd rfl hxy
  set M := max P₀ (max P₁ P₂)
  have hMpos : 0 < M := lt_of_lt_of_le hP₀ (le_max_left _ _)
  have hM4_le_T2 : M ^ 4 ≤ T₂ := by
    have h0 : P₀ ^ 4 ≤ T₂ := by
      calc P₀ ^ 4 ≤ c₀ * P₀ ^ 4 := Nat.le_mul_of_pos_left _ hc₀.1
        _ ≤ T₂ := by omega
    have h1 : P₁ ^ 4 ≤ T₂ := by
      calc P₁ ^ 4 ≤ c₁ * P₁ ^ 4 := Nat.le_mul_of_pos_left _ hc₁.1
        _ ≤ T₂ := by omega
    have h2 : P₂ ^ 4 ≤ T₂ := Nat.le_mul_of_pos_left _ hc₂.1
    dsimp only [M]
    rcases max_choice P₀ (max P₁ P₂) with hmax | hmax
    · rw [hmax]; exact h0
    · rw [hmax]
      rcases max_choice P₁ P₂ with hm | hm
      · rw [hm]; exact h1
      · rw [hm]; exact h2
  have hM4_le_NW : M ^ 4 ≤ N ^ 40 * W := by
    calc M ^ 4 ≤ T₂ := hM4_le_T2
      _ = G * W := hGW.symm
      _ ≤ N ^ 40 * W := Nat.mul_le_mul_right W hG_le
  set R := (U * V * W).primeFactors.prod id
  have hR_le : R ≤ N ^ 60 * M ^ 3 := by
    set B := c₀ * c₁ * c₂ * (P₀ * P₁ * P₂)
    have hBpos : 0 < B :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc₀.1 hc₁.1) hc₂.1) (Nat.mul_pos (Nat.mul_pos hP₀ hP₁) hP₂)
    have hsub : (U * V * W).primeFactors ⊆ B.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, hBpos.ne'⟩
      have hd_T : p ∣ T₀ * T₁ * T₂ := by
        refine dvd_trans hp.2.1 ?_
        exact mul_dvd_mul (mul_dvd_mul ⟨G, by rw [mul_comm, hGU]⟩ ⟨G, by rw [mul_comm, hGV]⟩)
          ⟨G, by rw [mul_comm, hGW]⟩
      have hT_eq : T₀ * T₁ * T₂ = (c₀ * c₁ * c₂) * (P₀ * P₁ * P₂) ^ 4 := by
        simp only [T₀, T₁, T₂]; ring
      rw [hT_eq] at hd_T
      rcases hp.1.dvd_mul.mp hd_T with hc | hP4
      · exact dvd_mul_of_dvd_left hc _
      · exact dvd_mul_of_dvd_right (hp.1.dvd_of_dvd_pow hP4) _
    have h1 : R ≤ B.primeFactors.prod id :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
        (Nat.prime_of_mem_primeFactors hp).one_le
    have h2 : B.primeFactors.prod id ≤ B :=
      Nat.le_of_dvd hBpos (Nat.prod_primeFactors_dvd B)
    have h3 : B ≤ N ^ 60 * M ^ 3 := by
      have hc : c₀ * c₁ * c₂ ≤ N ^ 60 := by
        calc c₀ * c₁ * c₂ ≤ N ^ 20 * N ^ 20 * N ^ 20 :=
              Nat.mul_le_mul (Nat.mul_le_mul hc₀.2 hc₁.2) hc₂.2
          _ = N ^ 60 := by rw [← pow_add, ← pow_add]
      have hP : P₀ * P₁ * P₂ ≤ M ^ 3 := by
        have h0 : P₀ ≤ M := le_max_left _ _
        have h1' : P₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        have h2' : P₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        calc P₀ * P₁ * P₂ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul h0 h1') h2'
          _ = M ^ 3 := by ring
      exact Nat.mul_le_mul hc hP
    exact le_trans (le_trans h1 h2) h3
  have hW_lt : (W : ℝ) < K * (R : ℝ) ^ (5 / 4 : ℝ) := habc U V W hUpos hVpos hWpos hpair hUVW
  have hW4_le : (W : ℝ) ^ 4 ≤ K ^ 4 * (R : ℝ) ^ 5 := by
    have hpow : (W : ℝ) ^ 4 ≤ (K * (R : ℝ) ^ (5 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg W) hW_lt.le 4
    have hR5 : ((R : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) = (R : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]
      norm_num
    rw [mul_pow, hR5] at hpow
    exact hpow
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hM16 : (M : ℝ) ^ 16 ≤ K ^ 4 * (N : ℝ) ^ 460 * (M : ℝ) ^ 15 := by
    have hM4R : (M : ℝ) ^ 4 ≤ (N : ℝ) ^ 40 * (W : ℝ) := by exact_mod_cast hM4_le_NW
    have hRR : (R : ℝ) ≤ (N : ℝ) ^ 60 * (M : ℝ) ^ 3 := by exact_mod_cast hR_le
    have h1 : (M : ℝ) ^ 16 ≤ (N : ℝ) ^ 160 * (W : ℝ) ^ 4 := by
      calc (M : ℝ) ^ 16 = ((M : ℝ) ^ 4) ^ 4 := by rw [← pow_mul]
        _ ≤ ((N : ℝ) ^ 40 * (W : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hM4R 4
        _ = (N : ℝ) ^ 160 * (W : ℝ) ^ 4 := by rw [mul_pow, ← pow_mul]
    have h2 : (R : ℝ) ^ 5 ≤ (N : ℝ) ^ 300 * (M : ℝ) ^ 15 := by
      calc (R : ℝ) ^ 5 ≤ ((N : ℝ) ^ 60 * (M : ℝ) ^ 3) ^ 5 :=
            pow_le_pow_left₀ (Nat.cast_nonneg R) hRR 5
        _ = (N : ℝ) ^ 300 * (M : ℝ) ^ 15 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have h3 : (N : ℝ) ^ 160 * (W : ℝ) ^ 4 ≤ (N : ℝ) ^ 160 * (K ^ 4 * (R : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_left hW4_le (by positivity)
    have h4 : (N : ℝ) ^ 160 * (K ^ 4 * (R : ℝ) ^ 5) ≤
        (N : ℝ) ^ 160 * (K ^ 4 * ((N : ℝ) ^ 300 * (M : ℝ) ^ 15)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    have h5 : (N : ℝ) ^ 160 * (K ^ 4 * ((N : ℝ) ^ 300 * (M : ℝ) ^ 15)) =
        K ^ 4 * (N : ℝ) ^ 460 * (M : ℝ) ^ 15 := by
      have hexp : (N : ℝ) ^ 160 * (N : ℝ) ^ 300 = (N : ℝ) ^ 460 := by
        rw [← pow_add]
      calc (N : ℝ) ^ 160 * (K ^ 4 * ((N : ℝ) ^ 300 * (M : ℝ) ^ 15))
          = K ^ 4 * ((N : ℝ) ^ 160 * (N : ℝ) ^ 300) * (M : ℝ) ^ 15 := by ring
        _ = K ^ 4 * (N : ℝ) ^ 460 * (M : ℝ) ^ 15 := by rw [hexp]
    exact h5 ▸ le_trans h1 (le_trans h3 h4)
  have hMposR : (0 : ℝ) < (M : ℝ) ^ 15 := by positivity
  have hM16' : (M : ℝ) * (M : ℝ) ^ 15 ≤ (K ^ 4 * (N : ℝ) ^ 460) * (M : ℝ) ^ 15 := by
    rw [← pow_succ']
    exact hM16
  exact le_of_mul_le_mul_right hM16' hMposR

private def quadX {q a t S N : ℕ} (r : Fin 4 → CircleRep q a t S N) (ν : Fin 3) : ℕ :=
  match ν with
  | ⟨0, _⟩ => minorK' (r 0) (r 1) * minorK' (r 2) (r 3)
  | ⟨1, _⟩ => minorK' (r 0) (r 3) * minorK' (r 1) (r 2)
  | ⟨2, _⟩ => minorK' (r 0) (r 2) * minorK' (r 1) (r 3)

private lemma quadX_pos {q a t S N : ℕ} (r : Fin 4 → CircleRep q a t S N) (ν : Fin 3) :
    0 < quadX r ν := by
  fin_cases ν <;> exact Nat.mul_pos (minorK'_pos _ _) (minorK'_pos _ _)

private lemma quadruple_plucker {q a t S N : ℕ}
    (hq : 1 ≤ q) (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r : Fin 4 → CircleRep q a t S N) (hanti : StrictAnti (fun i => (r i).d)) :
    ∃ A0 A1 A2 : ℕ,
      (0 < A0 ∧ A0 ≤ N ^ 4) ∧ (0 < A1 ∧ A1 ≤ N ^ 4) ∧ (0 < A2 ∧ A2 ≤ N ^ 4) ∧
      A0 * quadX r 0 ^ 2 + A1 * quadX r 1 ^ 2 = A2 * quadX r 2 ^ 2 := by
  obtain ⟨hD01_pos, J01, _, hJ01_pos, hJ01_le, _, _, hD01_eq, _, _, _, _⟩ :=
    minor_factorization hq hcop hS_eq (r 0) (r 1) (hanti (by decide : (0 : Fin 4) < 1))
  obtain ⟨hD23_pos, J23, _, hJ23_pos, hJ23_le, _, _, hD23_eq, _, _, _, _⟩ :=
    minor_factorization hq hcop hS_eq (r 2) (r 3) (hanti (by decide : (2 : Fin 4) < 3))
  obtain ⟨hD03_pos, J03, _, hJ03_pos, hJ03_le, _, _, hD03_eq, _, _, _, _⟩ :=
    minor_factorization hq hcop hS_eq (r 0) (r 3) (hanti (by decide : (0 : Fin 4) < 3))
  obtain ⟨hD12_pos, J12, _, hJ12_pos, hJ12_le, _, _, hD12_eq, _, _, _, _⟩ :=
    minor_factorization hq hcop hS_eq (r 1) (r 2) (hanti (by decide : (1 : Fin 4) < 2))
  obtain ⟨hD02_pos, J02, _, hJ02_pos, hJ02_le, _, _, hD02_eq, _, _, _, _⟩ :=
    minor_factorization hq hcop hS_eq (r 0) (r 2) (hanti (by decide : (0 : Fin 4) < 2))
  obtain ⟨hD13_pos, J13, _, hJ13_pos, hJ13_le, _, _, hD13_eq, _, _, _, _⟩ :=
    minor_factorization hq hcop hS_eq (r 1) (r 3) (hanti (by decide : (1 : Fin 4) < 3))
  let aa : Fin 4 → ℤ := fun i => (q * (r i).d : ℕ)
  let bb : Fin 4 → ℤ := fun i => (2 * (r i).x * (r i).y : ℕ)
  have hZ : (aa 0 * bb 1 - bb 0 * aa 1) * (aa 2 * bb 3 - bb 2 * aa 3) +
      (aa 0 * bb 3 - bb 0 * aa 3) * (aa 1 * bb 2 - bb 1 * aa 2) =
      (aa 0 * bb 2 - bb 0 * aa 2) * (aa 1 * bb 3 - bb 1 * aa 3) := by ring
  have hcast : ∀ (i j : Fin 4), (2 * (r i).x * (r i).y) * (q * (r j).d) <
      (q * (r i).d) * (2 * (r j).x * (r j).y) →
      (((q * (r i).d) * (2 * (r j).x * (r j).y) - (2 * (r i).x * (r i).y) * (q * (r j).d) : ℕ) : ℤ) =
        aa i * bb j - bb i * aa j := by
    intro i j hlt
    rw [Nat.cast_sub hlt.le]; simp only [aa, bb, Nat.cast_mul]
  have hN_plucker :
      ((q * (r 0).d) * (2 * (r 1).x * (r 1).y) - (2 * (r 0).x * (r 0).y) * (q * (r 1).d)) *
      ((q * (r 2).d) * (2 * (r 3).x * (r 3).y) - (2 * (r 2).x * (r 2).y) * (q * (r 3).d)) +
      ((q * (r 0).d) * (2 * (r 3).x * (r 3).y) - (2 * (r 0).x * (r 0).y) * (q * (r 3).d)) *
      ((q * (r 1).d) * (2 * (r 2).x * (r 2).y) - (2 * (r 1).x * (r 1).y) * (q * (r 2).d)) =
      ((q * (r 0).d) * (2 * (r 2).x * (r 2).y) - (2 * (r 0).x * (r 0).y) * (q * (r 2).d)) *
      ((q * (r 1).d) * (2 * (r 3).x * (r 3).y) - (2 * (r 1).x * (r 1).y) * (q * (r 3).d)) := by
    have hZ' : (((((q * (r 0).d) * (2 * (r 1).x * (r 1).y) - (2 * (r 0).x * (r 0).y) * (q * (r 1).d)) *
        ((q * (r 2).d) * (2 * (r 3).x * (r 3).y) - (2 * (r 2).x * (r 2).y) * (q * (r 3).d)) +
        ((q * (r 0).d) * (2 * (r 3).x * (r 3).y) - (2 * (r 0).x * (r 0).y) * (q * (r 3).d)) *
        ((q * (r 1).d) * (2 * (r 2).x * (r 2).y) - (2 * (r 1).x * (r 1).y) * (q * (r 2).d)) : ℕ) : ℤ)) =
        (((((q * (r 0).d) * (2 * (r 2).x * (r 2).y) - (2 * (r 0).x * (r 0).y) * (q * (r 2).d)) *
        ((q * (r 1).d) * (2 * (r 3).x * (r 3).y) - (2 * (r 1).x * (r 1).y) * (q * (r 3).d)) : ℕ) : ℤ)) := by
      simp only [Nat.cast_add, Nat.cast_mul,
        hcast 0 1 hD01_pos, hcast 2 3 hD23_pos, hcast 0 3 hD03_pos,
        hcast 1 2 hD12_pos, hcast 0 2 hD02_pos, hcast 1 3 hD13_pos]
      exact hZ
    exact_mod_cast hZ'
  rw [hD01_eq, hD23_eq, hD03_eq, hD12_eq, hD02_eq, hD13_eq] at hN_plucker
  have hq2 : q ^ 2 * ((J01 * J23) * quadX r 0 ^ 2 + (J03 * J12) * quadX r 1 ^ 2) =
      q ^ 2 * ((J02 * J13) * quadX r 2 ^ 2) := by
    dsimp only [quadX]
    calc q ^ 2 * (J01 * J23 * (minorK' (r 0) (r 1) * minorK' (r 2) (r 3)) ^ 2 +
            J03 * J12 * (minorK' (r 0) (r 3) * minorK' (r 1) (r 2)) ^ 2)
        = (q * minorK' (r 0) (r 1) ^ 2 * J01) * (q * minorK' (r 2) (r 3) ^ 2 * J23) +
          (q * minorK' (r 0) (r 3) ^ 2 * J03) * (q * minorK' (r 1) (r 2) ^ 2 * J12) := by ring
      _ = (q * minorK' (r 0) (r 2) ^ 2 * J02) * (q * minorK' (r 1) (r 3) ^ 2 * J13) := hN_plucker
      _ = q ^ 2 * (J02 * J13 * (minorK' (r 0) (r 2) * minorK' (r 1) (r 3)) ^ 2) := by ring
  refine ⟨J01 * J23, J03 * J12, J02 * J13, ?_, ?_, ?_, Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 2) hq2⟩
  · exact ⟨Nat.mul_pos hJ01_pos hJ23_pos,
      calc J01 * J23 ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul hJ01_le hJ23_le
        _ = N ^ 4 := by ring⟩
  · exact ⟨Nat.mul_pos hJ03_pos hJ12_pos,
      calc J03 * J12 ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul hJ03_le hJ12_le
        _ = N ^ 4 := by ring⟩
  · exact ⟨Nat.mul_pos hJ02_pos hJ13_pos,
      calc J02 * J13 ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul hJ02_le hJ13_le
        _ = N ^ 4 := by ring⟩

private lemma quadruple_val_diff {q a t S N : ℕ}
    (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r : Fin 4 → CircleRep q a t S N) (p : ℕ) (ν : Fin 3) :
    let H := Nat.gcd (quadX r 0) (Nat.gcd (quadX r 1) (quadX r 2))
    let D0 := (r 0).d * (r 1).d * (r 2).d * (r 3).d
    (((quadX r ν / H).factorization p : ℤ) - (((quadP r ν) ^ 2).factorization p : ℤ)).natAbs ≤
      D0.factorization p := by
  intro H D0
  have hSpos : 0 < S := (r 0).S_pos
  have hHpos : 0 < H := Nat.gcd_pos_of_pos_left _ (quadX_pos r 0)
  have hH_dvd : ∀ μ : Fin 3, H ∣ quadX r μ := by
    intro μ
    fin_cases μ
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  by_cases hp : p.Prime
  · have hH_val : H.factorization p =
        min ((quadX r 0).factorization p)
          (min ((quadX r 1).factorization p) ((quadX r 2).factorization p)) := by
      have hX0 := (quadX_pos r 0).ne'
      have hX1 := (quadX_pos r 1).ne'
      have hX2 := (quadX_pos r 2).ne'
      have hg12 : Nat.gcd (quadX r 1) (quadX r 2) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (quadX_pos r 1)).ne'
      change (Nat.gcd (quadX r 0) (Nat.gcd (quadX r 1) (quadX r 2))).factorization p = _
      rw [Nat.factorization_gcd hX0 hg12, Finsupp.inf_apply, Nat.factorization_gcd hX1 hX2, Finsupp.inf_apply]
    have hdiv_val : (quadX r ν / H).factorization p = (quadX r ν).factorization p - H.factorization p := by
      have hmul : H * (quadX r ν / H) = quadX r ν := Nat.mul_div_cancel' (hH_dvd ν)
      have hqpos : quadX r ν / H ≠ 0 := fun h0 => (quadX_pos r ν).ne' (by rw [← hmul, h0, mul_zero])
      have := congr_arg (fun n => n.factorization p) hmul
      rw [Nat.factorization_mul hHpos.ne' hqpos, Finsupp.add_apply] at this
      omega
    have hP2_val : ((quadP r ν) ^ 2).factorization p =
        if p ∈ S.primeFactors ∧ p % 4 = 1 ∧ isSplit22 ν (fun i => repBeta (r i) p) = true then
          2 * S.factorization p
        else 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        quadP, factorization_prod_prime_pow _ (Finset.filter_subset _ _)]
      simp only [Finset.mem_filter]
      split_ifs <;> ring
    by_cases hsplit : p ∈ S.primeFactors ∧ p % 4 = 1
    · obtain ⟨hpS, hp4⟩ := hsplit
      obtain ⟨hπ, hπs, hmul, hnotass, hnorm⟩ := splitPrime_spec hp hp4
      set e := S.factorization p
      let f : Fin 4 → Bool := fun i => repBeta (r i) p
      have hK'_err : ∀ (i j : Fin 4),
          (((minorK' (r i) (r j)).factorization p : ℤ) -
            (if f i == f j then (e : ℤ) else 0)).natAbs ≤
          repDelta (r i) p + repDelta (r j) p := by
        intro i j
        have hv := gint_gcd_norm_factorization_split hp hπ hπs hmul hnotass hnorm
          hSpos.ne' (r i).z_norm_natAbs (r j).z_norm_natAbs
        have hαi := repAlpha_le (r i) hp hp4
        have hαj := repAlpha_le (r j) hp hp4
        have hdi : ((repAlpha (r i) p : ℤ) - (roundVal e (f i) : ℤ)).natAbs = repDelta (r i) p :=
          repAlpha_sub_roundVal hαi
        have hdj : ((repAlpha (r j) p : ℤ) - (roundVal e (f j) : ℤ)).natAbs = repDelta (r j) p :=
          repAlpha_sub_roundVal hαj
        have hK'v : (minorK' (r i) (r j)).factorization p =
            e - ((repAlpha (r i) p : ℤ) - (repAlpha (r j) p : ℤ)).natAbs := hv
        have hcase : (if f i == f j then (e : ℤ) else 0) =
            (e : ℤ) - ((roundVal e (f i) : ℤ) - (roundVal e (f j) : ℤ)).natAbs := by
          cases hbi : f i <;> cases hbj : f j <;> simp [roundVal]
        rw [hK'v, hcase]
        have hle_e : ((repAlpha (r i) p : ℤ) - (repAlpha (r j) p : ℤ)).natAbs ≤ e := by omega
        rw [Nat.cast_sub hle_e]
        omega
      have hX_err : ∀ μ : Fin 3,
          (((quadX r μ).factorization p : ℤ) - (roundedPairVal e μ f : ℤ)).natAbs ≤
            repDelta (r 0) p + repDelta (r 1) p + repDelta (r 2) p + repDelta (r 3) p := by
        intro μ
        fin_cases μ <;> dsimp only
        · have hmul' : (quadX r 0).factorization p =
              (minorK' (r 0) (r 1)).factorization p + (minorK' (r 2) (r 3)).factorization p := by
            dsimp only [quadX]
            rw [Nat.factorization_mul (minorK'_pos _ _).ne' (minorK'_pos _ _).ne', Finsupp.add_apply]
          have h01' := hK'_err 0 1
          have h23' := hK'_err 2 3
          change ((quadX r 0).factorization p - (roundedPairVal e 0 f : ℤ)).natAbs ≤ _
          rw [hmul']; dsimp only [roundedPairVal]; push_cast
          split_ifs at h01' h23' ⊢ <;> omega
        · have hmul' : (quadX r 1).factorization p =
              (minorK' (r 0) (r 3)).factorization p + (minorK' (r 1) (r 2)).factorization p := by
            dsimp only [quadX]
            rw [Nat.factorization_mul (minorK'_pos _ _).ne' (minorK'_pos _ _).ne', Finsupp.add_apply]
          have h03' := hK'_err 0 3
          have h12' := hK'_err 1 2
          change ((quadX r 1).factorization p - (roundedPairVal e 1 f : ℤ)).natAbs ≤ _
          rw [hmul']; dsimp only [roundedPairVal]; push_cast
          split_ifs at h03' h12' ⊢ <;> omega
        · have hmul' : (quadX r 2).factorization p =
              (minorK' (r 0) (r 2)).factorization p + (minorK' (r 1) (r 3)).factorization p := by
            dsimp only [quadX]
            rw [Nat.factorization_mul (minorK'_pos _ _).ne' (minorK'_pos _ _).ne', Finsupp.add_apply]
          have h02' := hK'_err 0 2
          have h13' := hK'_err 1 3
          change ((quadX r 2).factorization p - (roundedPairVal e 2 f : ℤ)).natAbs ≤ _
          rw [hmul']; dsimp only [roundedPairVal]; push_cast
          split_ifs at h02' h13' ⊢ <;> omega
      set Δ : ℕ := repDelta (r 0) p + repDelta (r 1) p + repDelta (r 2) p + repDelta (r 3) p
      have h2Δ : 2 * Δ ≤ D0.factorization p := by
        have hd0 := two_mul_repDelta_le hcop hS_eq (r 0) hp hp4
        have hd1 := two_mul_repDelta_le hcop hS_eq (r 1) hp hp4
        have hd2 := two_mul_repDelta_le hcop hS_eq (r 2) hp hp4
        have hd3 := two_mul_repDelta_le hcop hS_eq (r 3) hp hp4
        have h0ne : (r 0).d ≠ 0 := by have := (r 0).hd_pos; omega
        have h1ne : (r 1).d ≠ 0 := by have := (r 1).hd_pos; omega
        have h2ne : (r 2).d ≠ 0 := by have := (r 2).hd_pos; omega
        have h3ne : (r 3).d ≠ 0 := by have := (r 3).hd_pos; omega
        have hD0f : D0.factorization p =
            (r 0).d.factorization p + (r 1).d.factorization p +
            (r 2).d.factorization p + (r 3).d.factorization p := by
          dsimp only [D0]
          rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero h0ne h1ne) h2ne) h3ne,
            Nat.factorization_mul (mul_ne_zero h0ne h1ne) h2ne,
            Nat.factorization_mul h0ne h1ne]
          simp only [Finsupp.add_apply]
        omega
      have habs_X : ∀ μ : Fin 3,
          |((quadX r μ).factorization p : ℤ) - (roundedPairVal e μ f : ℤ)| ≤ (Δ : ℤ) := fun μ => by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hX_err μ
      have hmin_err := abs_sub_min3_le (habs_X 0) (habs_X 1) (habs_X 2)
      have hsub_r := roundedPairVal_sub_min e ν f
      have hH_le : H.factorization p ≤ (quadX r ν).factorization p :=
        Nat.factorization_le_iff_dvd hHpos.ne' (quadX_pos r ν).ne' |>.mpr (hH_dvd ν) p
      have hr_le : min (roundedPairVal e 0 f) (min (roundedPairVal e 1 f) (roundedPairVal e 2 f)) ≤
          roundedPairVal e ν f := by
        fin_cases ν
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (min_le_left _ _)
        · exact le_trans (min_le_right _ _) (min_le_right _ _)
      rw [hdiv_val, hP2_val]
      simp only [hpS, hp4, true_and]
      rw [← hsub_r]
      have hH_cast : (H.factorization p : ℤ) =
          min ((quadX r 0).factorization p : ℤ)
            (min ((quadX r 1).factorization p : ℤ) ((quadX r 2).factorization p : ℤ)) := by
        rw [hH_val]; push_cast; rfl
      have hnu_err := habs_X ν
      have hcast_min : ((min (roundedPairVal e 0 f)
          (min (roundedPairVal e 1 f) (roundedPairVal e 2 f)) : ℕ) : ℤ) =
          min (roundedPairVal e 0 f : ℤ)
            (min (roundedPairVal e 1 f : ℤ) (roundedPairVal e 2 f : ℤ)) := by
        push_cast; rfl
      rw [Nat.cast_sub hH_le, Nat.cast_sub hr_le, hH_cast, hcast_min]
      have htri : |(((quadX r ν).factorization p : ℤ) -
          min ((quadX r 0).factorization p : ℤ)
            (min ((quadX r 1).factorization p : ℤ) ((quadX r 2).factorization p : ℤ))) -
          ((roundedPairVal e ν f : ℤ) -
          min (roundedPairVal e 0 f : ℤ)
            (min (roundedPairVal e 1 f : ℤ) (roundedPairVal e 2 f : ℤ)))| ≤
          2 * (Δ : ℤ) := by
        rw [abs_le] at hnu_err hmin_err ⊢
        constructor <;> linarith only [hnu_err.1, hnu_err.2, hmin_err.1, hmin_err.2]
      have hnatAbs : ((((quadX r ν).factorization p : ℤ) -
          min ((quadX r 0).factorization p : ℤ)
            (min ((quadX r 1).factorization p : ℤ) ((quadX r 2).factorization p : ℤ))) -
          ((roundedPairVal e ν f : ℤ) -
          min (roundedPairVal e 0 f : ℤ)
            (min (roundedPairVal e 1 f : ℤ) (roundedPairVal e 2 f : ℤ)))).natAbs ≤ 2 * Δ := by
        have hcast_abs : ((((((quadX r ν).factorization p : ℤ) -
            min ((quadX r 0).factorization p : ℤ)
              (min ((quadX r 1).factorization p : ℤ) ((quadX r 2).factorization p : ℤ))) -
            ((roundedPairVal e ν f : ℤ) -
            min (roundedPairVal e 0 f : ℤ)
              (min (roundedPairVal e 1 f : ℤ) (roundedPairVal e 2 f : ℤ)))).natAbs : ℕ) : ℤ) ≤
            ((2 * Δ : ℕ) : ℤ) := by
          rw [Int.natCast_natAbs]; exact_mod_cast htri
        exact_mod_cast hcast_abs
      exact le_trans hnatAbs h2Δ
    · have hK'_eq : ∀ i j : Fin 4, (minorK' (r i) (r j)).factorization p = S.factorization p := by
        intro i j
        by_cases hpS : p ∈ S.primeFactors
        · have hp4 : p % 4 ≠ 1 := fun h4 => hsplit ⟨hpS, h4⟩
          exact gint_gcd_norm_factorization_non_split hp hp4 hSpos.ne'
            (r i).z_norm_natAbs (r j).z_norm_natAbs
        · have hSv0 : S.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hpS (Nat.mem_primeFactors.mpr ⟨hp, hd, hSpos.ne'⟩))
          have hdvd : minorK' (r i) (r j) ∣ S := ⟨minorK (r i) (r j), (minorK'_mul_K _ _).symm⟩
          have hle := (Nat.factorization_le_iff_dvd (minorK'_pos _ _).ne' hSpos.ne').mpr hdvd p
          omega
      have hX_all : ∀ μ : Fin 3, (quadX r μ).factorization p = 2 * S.factorization p := by
        intro μ
        fin_cases μ <;> dsimp only [quadX] <;>
          rw [Nat.factorization_mul (minorK'_pos _ _).ne' (minorK'_pos _ _).ne', Finsupp.add_apply,
            hK'_eq, hK'_eq] <;> ring
      have hXdiv0 : (quadX r ν / H).factorization p = 0 := by
        rw [hdiv_val, hH_val, hX_all 0, hX_all 1, hX_all 2, hX_all ν, min_self, min_self, Nat.sub_self]
      have hP20 : ((quadP r ν) ^ 2).factorization p = 0 := by
        rw [hP2_val]
        have hcond : ¬ (p ∈ S.primeFactors ∧ p % 4 = 1 ∧ isSplit22 ν (fun i => repBeta (r i) p) = true) :=
          fun ⟨h1, h2, _⟩ => hsplit ⟨h1, h2⟩
        simp only [hcond, ite_false]
      rw [hXdiv0, hP20]
      simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma quadruple_P_bound
    (K : ℝ) (hK : 1 ≤ K)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (5 / 4 : ℝ))
    {q a t S N : ℕ}
    (hq : 1 ≤ q) (hcop : q.Coprime a) (hS_eq : S = 2 * a + q * t)
    (r : Fin 4 → CircleRep q a t S N)
    (hanti : StrictAnti (fun i => (r i).d)) :
    ∀ ν : Fin 3, (quadP r ν : ℝ) ≤ K ^ 4 * (N : ℝ) ^ 460 := by
  obtain ⟨A0, A1, A2, hA0, hA1, hA2, hPlucker⟩ := quadruple_plucker hq hcop hS_eq r hanti
  set H := Nat.gcd (quadX r 0) (Nat.gcd (quadX r 1) (quadX r 2))
  have hHpos : 0 < H := Nat.gcd_pos_of_pos_left _ (quadX_pos r 0)
  have hH_dvd : ∀ ν : Fin 3, H ∣ quadX r ν := by
    intro ν
    fin_cases ν
    · exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  set D0 := (r 0).d * (r 1).d * (r 2).d * (r 3).d
  have hD0_pos : 0 < D0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (r 0).hd_pos (r 1).hd_pos) (r 2).hd_pos) (r 3).hd_pos
  have hD0_le : D0 ≤ N ^ 4 := by
    calc D0 ≤ N * N * N * N :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (r 0).hd_lt.le (r 1).hd_lt.le)
            (r 2).hd_lt.le) (r 3).hd_lt.le
      _ = N ^ 4 := by ring
  have hu_exists : ∀ ν : Fin 3,
      ∃ u : ℕ, 0 < u ∧ u ≤ N ^ 8 ∧ D0 * (quadX r ν / H) = u * (quadP r ν) ^ 2 := by
    intro ν
    have hXH_pos : 0 < quadX r ν / H := by
      have hmul := Nat.mul_div_cancel' (hH_dvd ν)
      exact Nat.pos_of_ne_zero (fun h0 => (quadX_pos r ν).ne' (by rw [← hmul, h0, mul_zero]))
    have hP_pos : 0 < quadP r ν := quadP_pos r ν
    have hdvd : (quadP r ν) ^ 2 ∣ D0 * (quadX r ν / H) := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hP_pos.ne') (Nat.mul_pos hD0_pos hXH_pos).ne']
      intro p
      rw [Nat.factorization_mul hD0_pos.ne' hXH_pos.ne', Finsupp.add_apply]
      have hvd : (((quadX r ν / H).factorization p : ℤ) -
          (((quadP r ν) ^ 2).factorization p : ℤ)).natAbs ≤ D0.factorization p :=
        quadruple_val_diff hcop hS_eq r p ν
      omega
    obtain ⟨u, hu⟩ := hdvd
    have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, mul_zero] at hu; exact (Nat.mul_pos hD0_pos hXH_pos).ne' hu)
    have hu_dvd_D02 : u ∣ D0 ^ 2 := by
      rw [← Nat.factorization_le_iff_dvd hu_pos.ne' (pow_ne_zero 2 hD0_pos.ne')]
      intro p
      have h1 := congr_arg (fun n => n.factorization p) hu
      rw [Nat.factorization_mul hD0_pos.ne' hXH_pos.ne',
        Nat.factorization_mul (pow_ne_zero 2 hP_pos.ne') hu_pos.ne',
        Finsupp.add_apply, Finsupp.add_apply] at h1
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hvd : (((quadX r ν / H).factorization p : ℤ) -
          (((quadP r ν) ^ 2).factorization p : ℤ)).natAbs ≤ D0.factorization p :=
        quadruple_val_diff hcop hS_eq r p ν
      omega
    have hu_le : u ≤ N ^ 8 := by
      calc u ≤ D0 ^ 2 := Nat.le_of_dvd (pow_pos hD0_pos 2) hu_dvd_D02
        _ ≤ (N ^ 4) ^ 2 := Nat.pow_le_pow_left hD0_le 2
        _ = N ^ 8 := by ring
    exact ⟨u, hu_pos, hu_le, by rw [hu, mul_comm]⟩
  obtain ⟨u0, hu0_pos, hu0_le, hu0_eq⟩ := hu_exists 0
  obtain ⟨u1, hu1_pos, hu1_le, hu1_eq⟩ := hu_exists 1
  obtain ⟨u2, hu2_pos, hu2_le, hu2_eq⟩ := hu_exists 2
  set c0 := A0 * u0 ^ 2
  set c1 := A1 * u1 ^ 2
  set c2 := A2 * u2 ^ 2
  have hc0 : 0 < c0 ∧ c0 ≤ N ^ 20 := ⟨Nat.mul_pos hA0.1 (pow_pos hu0_pos 2),
    calc A0 * u0 ^ 2 ≤ N ^ 4 * (N ^ 8) ^ 2 := Nat.mul_le_mul hA0.2 (Nat.pow_le_pow_left hu0_le 2)
      _ = N ^ 20 := by rw [← pow_mul, ← pow_add]⟩
  have hc1 : 0 < c1 ∧ c1 ≤ N ^ 20 := ⟨Nat.mul_pos hA1.1 (pow_pos hu1_pos 2),
    calc A1 * u1 ^ 2 ≤ N ^ 4 * (N ^ 8) ^ 2 := Nat.mul_le_mul hA1.2 (Nat.pow_le_pow_left hu1_le 2)
      _ = N ^ 20 := by rw [← pow_mul, ← pow_add]⟩
  have hc2 : 0 < c2 ∧ c2 ≤ N ^ 20 := ⟨Nat.mul_pos hA2.1 (pow_pos hu2_pos 2),
    calc A2 * u2 ^ 2 ≤ N ^ 4 * (N ^ 8) ^ 2 := Nat.mul_le_mul hA2.2 (Nat.pow_le_pow_left hu2_le 2)
      _ = N ^ 20 := by rw [← pow_mul, ← pow_add]⟩
  have hquartic : c0 * quadP r 0 ^ 4 + c1 * quadP r 1 ^ 4 = c2 * quadP r 2 ^ 4 := by
    have hXH : A0 * (quadX r 0 / H) ^ 2 + A1 * (quadX r 1 / H) ^ 2 = A2 * (quadX r 2 / H) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hHpos 2)
      have h0 := Nat.mul_div_cancel' (hH_dvd 0)
      have h1 := Nat.mul_div_cancel' (hH_dvd 1)
      have h2 := Nat.mul_div_cancel' (hH_dvd 2)
      calc H ^ 2 * (A0 * (quadX r 0 / H) ^ 2 + A1 * (quadX r 1 / H) ^ 2)
          = A0 * (H * (quadX r 0 / H)) ^ 2 + A1 * (H * (quadX r 1 / H)) ^ 2 := by ring
        _ = A0 * quadX r 0 ^ 2 + A1 * quadX r 1 ^ 2 := by rw [h0, h1]
        _ = A2 * quadX r 2 ^ 2 := hPlucker
        _ = A2 * (H * (quadX r 2 / H)) ^ 2 := by rw [h2]
        _ = H ^ 2 * (A2 * (quadX r 2 / H) ^ 2) := by ring
    calc c0 * quadP r 0 ^ 4 + c1 * quadP r 1 ^ 4
        = A0 * (u0 * quadP r 0 ^ 2) ^ 2 + A1 * (u1 * quadP r 1 ^ 2) ^ 2 := by ring
      _ = A0 * (D0 * (quadX r 0 / H)) ^ 2 + A1 * (D0 * (quadX r 1 / H)) ^ 2 := by rw [← hu0_eq, ← hu1_eq]
      _ = D0 ^ 2 * (A0 * (quadX r 0 / H) ^ 2 + A1 * (quadX r 1 / H) ^ 2) := by ring
      _ = D0 ^ 2 * (A2 * (quadX r 2 / H) ^ 2) := by rw [hXH]
      _ = A2 * (D0 * (quadX r 2 / H)) ^ 2 := by ring
      _ = A2 * (u2 * quadP r 2 ^ 2) ^ 2 := by rw [hu2_eq]
      _ = c2 * quadP r 2 ^ 4 := by ring
  have hMbound := abc_quartic_bound K hK habc (quadP_pos r 0) (quadP_pos r 1) (quadP_pos r 2)
    (quadP_coprime r (by decide : (0 : Fin 3) ≠ 1)) hc0 hc1 hc2 hquartic
  intro ν
  have hle : quadP r ν ≤ max (quadP r 0) (max (quadP r 1) (quadP r 2)) := by
    fin_cases ν
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact le_trans (by exact_mod_cast hle) hMbound

end RudinSquareCount

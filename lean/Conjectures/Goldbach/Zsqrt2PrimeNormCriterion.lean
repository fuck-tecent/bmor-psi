import Mathlib

namespace Z2Helper

private abbrev Z2 := Zsqrtd 2

private lemma z2_norm (a b : ℤ) : (⟨a, b⟩ : Z2).norm = a ^ 2 - 2 * b ^ 2 := by
  simp [Zsqrtd.norm_def]
  ring

private lemma z2_norm_eq_zero (z : Z2) : z.norm = 0 ↔ z = 0 := by
  rcases z with ⟨a, b⟩
  constructor
  · intro h
    rw [z2_norm] at h
    have hsq : a ^ 2 = 2 * b ^ 2 := by linarith
    have hab : a = 0 ∧ b = 0 := by
      by_contra hne
      have hb0 : b ≠ 0 := by
        intro hb; subst hb; have : a = 0 := by nlinarith
        exact hne ⟨this, rfl⟩
      have ha_nat : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
        have := congr_arg Int.natAbs hsq
        rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at this
        simpa using this
      have hroot : Irrational (Real.sqrt 2) := irrational_sqrt_two
      apply hroot
      refine ⟨(a.natAbs : ℚ) / (b.natAbs : ℚ), ?_⟩
      have hb_pos : (0 : ℝ) < b.natAbs := by positivity
      have h1 : ((a.natAbs : ℝ) / (b.natAbs : ℝ)) ^ 2 = 2 := by
        rw [div_pow, div_eq_iff (by positivity)]
        have : (a.natAbs : ℝ) ^ 2 = 2 * (b.natAbs : ℝ) ^ 2 := by exact_mod_cast ha_nat
        linarith
      have hnonneg : 0 ≤ (a.natAbs : ℝ) / (b.natAbs : ℝ) := by positivity
      have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      push_cast
      nlinarith [Real.sqrt_nonneg 2]
    rcases hab with ⟨rfl, rfl⟩
    rfl
  · intro h; rw [h]; simp [Zsqrtd.norm_def]

private lemma z2_conj_mul (z : Z2) : z * (⟨z.re, -z.im⟩ : Z2) = ⟨z.norm, 0⟩ := by
  rcases z with ⟨a, b⟩
  ext <;> simp [Zsqrtd.norm_def] <;> ring

private lemma z2_isUnit_iff (z : Z2) : IsUnit z ↔ z.norm.natAbs = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, hzu⟩
    change u = z at hzu
    subst hzu
    have h := congr_arg Zsqrtd.norm huv
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at h
    have hnat := congr_arg Int.natAbs h
    rw [Int.natAbs_mul] at hnat
    exact Nat.eq_one_of_mul_eq_one_right (by simpa using hnat)
  · intro h
    rcases Int.natAbs_eq_iff.mp h with h1 | hm1
    · refine isUnit_iff_exists_inv.mpr ⟨⟨z.re, -z.im⟩, ?_⟩
      rw [z2_conj_mul, h1]; rfl
    · refine isUnit_iff_exists_inv.mpr ⟨⟨-z.re, z.im⟩, ?_⟩
      have : z * (⟨-z.re, z.im⟩ : Z2) = -(z * ⟨z.re, -z.im⟩) := by
        ext <;> simp <;> ring
      rw [this, z2_conj_mul, hm1]
      ext <;> simp

private lemma z2_euclid_div (x y : Z2) (hy : y ≠ 0) :
    ∃ q r : Z2, x = q * y + r ∧ r.norm.natAbs < y.norm.natAbs := by
  set n : ℤ := y.norm
  have hn0 : n ≠ 0 := mt (z2_norm_eq_zero y).mp hy
  set s : ℤ := if 0 < n then 1 else -1
  set m : ℤ := s * n
  have hm_pos : 0 < m := by
    dsimp [m, s]; split_ifs <;> omega
  have hm_abs : (y.norm.natAbs : ℤ) = m := by
    dsimp [m, s, n]; split_ifs <;> omega
  set cy : Z2 := ⟨s * y.re, -s * y.im⟩
  have hycy : y * cy = ⟨m, 0⟩ := by
    ext <;> simp [cy, m, n, Zsqrtd.norm_def] <;> ring
  have hcy_norm : cy.norm = n := by
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    simp only [cy, Zsqrtd.norm_def, n]
    calc s * y.re * (s * y.re) - 2 * (-s * y.im) * (-s * y.im)
        = s ^ 2 * (y.re * y.re - 2 * y.im * y.im) := by ring
      _ = 1 * (y.re * y.re - 2 * y.im * y.im) := by rw [hs2]
      _ = y.re * y.re - 2 * y.im * y.im := one_mul _
  set u : Z2 := x * cy
  set q0 : ℤ := (2 * u.re + m) / (2 * m)
  set q1 : ℤ := (2 * u.im + m) / (2 * m)
  set q : Z2 := ⟨q0, q1⟩
  set r : Z2 := x - q * y
  refine ⟨q, r, by ring, ?_⟩
  have hru : r * cy = ⟨u.re - q0 * m, u.im - q1 * m⟩ := by
    have h1 : r * cy = u - q * ⟨m, 0⟩ := by
      simp only [r, u, sub_mul, mul_assoc, hycy]
    rw [h1]
    ext <;> simp [q] <;> ring
  have hnorm_prod : r.norm * n = (u.re - q0 * m) ^ 2 - 2 * (u.im - q1 * m) ^ 2 := by
    have h := congr_arg Zsqrtd.norm hru
    rw [Zsqrtd.norm_mul, hcy_norm] at h
    rw [h, z2_norm]
  have hrem0 : -m ≤ 2 * (u.re - q0 * m) ∧ 2 * (u.re - q0 * m) ≤ m := by
    have hmod := Int.emod_add_mul_ediv (2 * u.re + m) (2 * m)
    have hlo : 0 ≤ (2 * u.re + m) % (2 * m) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * u.re + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
    have hmul : (2 * m) * q0 = 2 * (q0 * m) := by ring
    change (2 * u.re + m) % (2 * m) + (2 * m) * q0 = 2 * u.re + m at hmod
    omega
  have hrem1 : -m ≤ 2 * (u.im - q1 * m) ∧ 2 * (u.im - q1 * m) ≤ m := by
    have hmod := Int.emod_add_mul_ediv (2 * u.im + m) (2 * m)
    have hlo : 0 ≤ (2 * u.im + m) % (2 * m) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * u.im + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos _ (by omega)
    have hmul : (2 * m) * q1 = 2 * (q1 * m) := by ring
    change (2 * u.im + m) % (2 * m) + (2 * m) * q1 = 2 * u.im + m at hmod
    omega
  set d0 : ℤ := 2 * (u.re - q0 * m)
  set d1 : ℤ := 2 * (u.im - q1 * m)
  have hsq0 : d0 ^ 2 ≤ m ^ 2 := by nlinarith
  have hsq1 : d1 ^ 2 ≤ m ^ 2 := by nlinarith
  have h4 : 4 * r.norm * n = d0 ^ 2 - 2 * d1 ^ 2 := by
    have := congr_arg (fun t => 4 * t) hnorm_prod
    dsimp [d0, d1]; linarith
  have habs_lt : |4 * r.norm * n| < 4 * m ^ 2 := by
    rw [h4, abs_lt]
    constructor <;> nlinarith [sq_nonneg d0, sq_nonneg d1]
  have hr_lt : (r.norm.natAbs : ℤ) < m := by
    have h1 : |4 * r.norm * n| = 4 * (r.norm.natAbs : ℤ) * m := by
      rw [abs_mul, abs_mul, show |(4 : ℤ)| = 4 by norm_num, Int.abs_eq_natAbs, Int.abs_eq_natAbs, hm_abs]
    rw [h1] at habs_lt
    nlinarith
  omega

private lemma z2_irreducible_to_prime (z : Z2) (hz : Irreducible z) : Prime z := by
  have hz0 : z ≠ 0 := hz.ne_zero
  refine ⟨hz0, hz.not_isUnit, ?_⟩
  intro a b hzab
  by_cases hza : z ∣ a
  · exact Or.inl hza
  · right
    classical
    have hex : ∃ m : ℕ, 0 < m ∧ ∃ u v : Z2, (z * u + a * v).norm.natAbs = m := by
      refine ⟨z.norm.natAbs, ?_, 1, 0, by simp⟩
      have hne : z.norm ≠ 0 := mt (z2_norm_eq_zero z).mp hz0
      exact Int.natAbs_pos.mpr hne
    set m := Nat.find hex
    obtain ⟨hmpos, u, v, hduv⟩ := Nat.find_spec hex
    set d : Z2 := z * u + a * v
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0, Zsqrtd.norm_zero] at hduv; simp at hduv; omega
    have hd_dvd : ∀ w : Z2, (∃ u' v' : Z2, w = z * u' + a * v') → d ∣ w := by
      rintro w ⟨u', v', rfl⟩
      obtain ⟨q, r, hqr, hlt⟩ := z2_euclid_div (z * u' + a * v') d hd0
      by_cases hr0 : r = 0
      · exact ⟨q, by rw [hqr, hr0, add_zero, mul_comm]⟩
      · exfalso
        have hr_pos : 0 < r.norm.natAbs := Int.natAbs_pos.mpr (mt (z2_norm_eq_zero r).mp hr0)
        have hr_comb : r = z * (u' - q * u) + a * (v' - q * v) := by
          have : r = (z * u' + a * v') - q * d := by linear_combination -hqr
          rw [this]; dsimp [d]; ring
        have hr_lt : r.norm.natAbs < m := by omega
        exact Nat.find_min hex hr_lt ⟨hr_pos, u' - q * u, v' - q * v, by rw [← hr_comb]⟩
    have hdz : d ∣ z := hd_dvd z ⟨1, 0, by ring⟩
    have hda : d ∣ a := hd_dvd a ⟨0, 1, by ring⟩
    rcases hdz with ⟨c, hc⟩
    rcases hz.isUnit_or_isUnit hc with hdu | hcu
    · rcases hdu with ⟨ud, hud⟩
      have h1 : z * (u * ↑ud⁻¹) + a * (v * ↑ud⁻¹) = 1 := by
        calc z * (u * ↑ud⁻¹) + a * (v * ↑ud⁻¹)
            = d * ↑ud⁻¹ := by dsimp [d]; ring
          _ = ↑ud * ↑ud⁻¹ := by rw [hud]
          _ = 1 := Units.mul_inv ud
      rcases hzab with ⟨k, hk⟩
      refine ⟨u * ↑ud⁻¹ * b + k * (v * ↑ud⁻¹), ?_⟩
      calc b = 1 * b := (one_mul b).symm
        _ = (z * (u * ↑ud⁻¹) + a * (v * ↑ud⁻¹)) * b := by rw [h1]
        _ = z * (u * ↑ud⁻¹ * b) + (a * b) * (v * ↑ud⁻¹) := by ring
        _ = z * (u * ↑ud⁻¹ * b + k * (v * ↑ud⁻¹)) := by rw [hk]; ring
    · exfalso
      apply hza
      rcases hda with ⟨k, hk⟩
      rcases hcu with ⟨uc, huc⟩
      refine ⟨↑uc⁻¹ * k, ?_⟩
      calc a = d * k := hk
        _ = d * (↑uc * ↑uc⁻¹ * k) := by rw [Units.mul_inv, one_mul]
        _ = (d * c) * (↑uc⁻¹ * k) := by rw [huc]; ring
        _ = z * (↑uc⁻¹ * k) := by rw [hc]

private lemma z2_norm_prime_implies_prime (z : Z2) (hp : z.norm.natAbs.Prime) : Prime z := by
  apply z2_irreducible_to_prime
  refine ⟨?_, ?_⟩
  · rw [z2_isUnit_iff]; exact hp.ne_one
  · intro u v huv
    have hnat : z.norm.natAbs = u.norm.natAbs * v.norm.natAbs := by
      rw [huv, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hp.eq_one_or_self_of_dvd u.norm.natAbs ⟨v.norm.natAbs, hnat⟩ with h1 | hs
    · left; rw [z2_isUnit_iff]; exact h1
    · right; rw [z2_isUnit_iff]; have := hp.pos; nlinarith

private lemma z2_prime_isUnit_or_isUnit (z a b : Z2) (hz : Prime z) (hab : z = a * b) :
    IsUnit a ∨ IsUnit b := by
  have hz0 : z.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mt (z2_norm_eq_zero z).mp hz.ne_zero)
  have hzdvd : z ∣ a * b := ⟨1, by rw [hab, mul_one]⟩
  rcases hz.dvd_or_dvd hzdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · right
    have h1 : z.norm.natAbs = z.norm.natAbs * (c.norm.natAbs * b.norm.natAbs) := by
      have : z = z * (c * b) := by
        calc z = a * b := hab
          _ = (z * c) * b := by rw [hc]
          _ = z * (c * b) := by ring
      conv_lhs => rw [this]
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul]
    have hcb : c.norm.natAbs * b.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz0) (by linarith)
    rw [z2_isUnit_iff]
    exact Nat.eq_one_of_mul_eq_one_left hcb
  · left
    have h1 : z.norm.natAbs = z.norm.natAbs * (a.norm.natAbs * c.norm.natAbs) := by
      have : z = z * (a * c) := by
        calc z = a * b := hab
          _ = a * (z * c) := by rw [hc]
          _ = z * (a * c) := by ring
      conv_lhs => rw [this]
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul]
    have hac : a.norm.natAbs * c.norm.natAbs = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz0) (by linarith)
    rw [z2_isUnit_iff]
    exact Nat.eq_one_of_mul_eq_one_right hac

end Z2Helper

open Z2Helper


theorem Conjectures.Goldbach.Zsqrt2PrimeNormCriterion : (by
    classical
    exact ∀ z : Zsqrtd 2, Prime z ↔
      z.norm.natAbs.Prime ∨
        ∃ p : ℕ, p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5) ∧ z.norm.natAbs = p ^ 2) := by
  intro z
  have hmod8_no : ∀ (a b : ℤ) (p : ℕ), (p % 8 = 3 ∨ p % 8 = 5) →
      (a ^ 2 - 2 * b ^ 2).natAbs ≠ p := by
    intro a b p hmod hEq
    have hcases : a ^ 2 - 2 * b ^ 2 = (p : ℤ) ∨ a ^ 2 - 2 * b ^ 2 = -(p : ℤ) := Int.natAbs_eq_iff.mp hEq
    have hsq : ∀ t : ℤ, (t ^ 2) % 8 = 0 ∨ (t ^ 2) % 8 = 1 ∨ (t ^ 2) % 8 = 4 := by
      intro t
      have hm : (t ^ 2) % 8 = ((t % 8) * (t % 8)) % 8 := by rw [sq, Int.mul_emod]
      have h0 : 0 ≤ t % 8 := Int.emod_nonneg t (by decide)
      have h8 : t % 8 < 8 := Int.emod_lt_of_pos t (by decide)
      set r := t % 8
      interval_cases r <;> simp [hm]
    have ha := hsq a
    have hb := hsq b
    have hdiff : (a ^ 2 - 2 * b ^ 2) % 8 = ((a ^ 2) % 8 - 2 * ((b ^ 2) % 8)) % 8 := by
      omega
    have hp8 : (p : ℤ) % 8 = 3 ∨ (p : ℤ) % 8 = 5 := by omega
    have hrhs : (a ^ 2 - 2 * b ^ 2) % 8 = 3 ∨ (a ^ 2 - 2 * b ^ 2) % 8 = 5 := by
      rcases hcases with h | h <;> rw [h] <;> omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hdiff <;> omega
  constructor
  · intro hz
    have hz0 : z ≠ 0 := hz.ne_zero
    have hnu : z.norm.natAbs ≠ 1 := mt (z2_isUnit_iff z).mpr hz.not_isUnit
    have hn0 : z.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mt (z2_norm_eq_zero z).mp hz0)
    have hdvd_nat : ∀ n : ℕ, n ≠ 0 → z ∣ (n : Z2) → ∃ p : ℕ, p.Prime ∧ z ∣ (p : Z2) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn_ne hzn
        by_cases hn1 : n = 1
        · subst hn1; exfalso; exact hz.not_isUnit (isUnit_of_dvd_one (by simpa using hzn))
        · set p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn1
          set m := n / p
          have hpm : n = p * m := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
          have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hpm; exact hn_ne hpm
          have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn_ne) hp.one_lt
          have hcast : (n : Z2) = (p : Z2) * (m : Z2) := by rw [hpm, Nat.cast_mul]
          rw [hcast] at hzn
          rcases hz.dvd_or_dvd hzn with hzp | hzm
          · exact ⟨p, hp, hzp⟩
          · exact ih m hm_lt hm_ne hzm
    have hz_dvd_abs : z ∣ (z.norm.natAbs : Z2) := by
      rcases Int.natAbs_eq z.norm with hpos | hneg
      · refine ⟨⟨z.re, -z.im⟩, ?_⟩
        rw [z2_conj_mul]; ext
        · simp; omega
        · simp
      · refine ⟨⟨-z.re, z.im⟩, ?_⟩
        have h1 : z * (⟨-z.re, z.im⟩ : Z2) = -(z * ⟨z.re, -z.im⟩) := by ext <;> simp <;> ring
        rw [h1, z2_conj_mul]; ext
        · simp; omega
        · simp
    obtain ⟨p, hp, ⟨w, hw⟩⟩ := hdvd_nat z.norm.natAbs hn0 hz_dvd_abs
    have hcast : (p : Z2) = ⟨(p : ℤ), 0⟩ := by ext <;> simp
    have hnp_abs : (p : Z2).norm.natAbs = p ^ 2 := by
      rw [hcast, z2_norm]
      have : ((p : ℤ) ^ 2 - 2 * 0 ^ 2) = (p : ℤ) ^ 2 := by ring
      rw [this, Int.natAbs_pow, Int.natAbs_natCast]
    have hnat : p ^ 2 = z.norm.natAbs * w.norm.natAbs := by
      rw [← hnp_abs, hw, Zsqrtd.norm_mul, Int.natAbs_mul]
    have hdvd : z.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, hnat⟩
    rw [Nat.dvd_prime_pow hp] at hdvd
    rcases hdvd with ⟨k, hk2, hkz⟩
    interval_cases k
    · simp at hkz; exact absurd hkz hnu
    · left; rw [hkz, pow_one]; exact hp
    · right
      have hw1 : w.norm.natAbs = 1 := by rw [hkz] at hnat; have := hp.pos; nlinarith
      have hwu : IsUnit w := (z2_isUnit_iff w).mpr hw1
      have hpz : Prime (p : Z2) := by rw [hw]; exact (associated_mul_unit_right z w hwu).prime hz
      have hpne2 : p ≠ 2 := by
        intro h2; subst h2
        have h2eq : ((2 : ℕ) : Z2) = (⟨0, 1⟩ : Z2) * ⟨0, 1⟩ := by ext <;> simp
        rcases z2_prime_isUnit_or_isUnit _ _ _ hpz h2eq with hu | hu
        · have := (z2_isUnit_iff ⟨0, 1⟩).mp hu; simp [z2_norm] at this
        · have := (z2_isUnit_iff ⟨0, 1⟩).mp hu; simp [z2_norm] at this
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hpne2
        · exact hodd
      have hnot17 : p % 8 ≠ 1 ∧ p % 8 ≠ 7 := by
        have : Fact p.Prime := ⟨hp⟩
        have hsq2 : (∃ x : ZMod p, x ^ 2 = 2) → False := by
          rintro ⟨x, hx⟩
          set a : ℤ := (x.val : ℤ)
          have hdvd_int : (p : ℤ) ∣ a ^ 2 - 2 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast [a]
            simpa [ZMod.natCast_zmod_val, sub_eq_zero] using hx
          have hprod_dvd : (p : Z2) ∣ (⟨a, 1⟩ : Z2) * ⟨a, -1⟩ := by
            rcases hdvd_int with ⟨m, hm⟩
            refine ⟨⟨m, 0⟩, ?_⟩
            rw [hcast]; ext <;> simp <;> linarith
          rcases hpz.dvd_or_dvd hprod_dvd with ⟨u, hu⟩ | ⟨u, hu⟩
          · have him := congr_arg Zsqrtd.im hu
            rw [hcast] at him; simp at him
            have h1 : (p : ℤ) ∣ 1 := ⟨u.im, by linarith⟩
            have hle := Int.le_of_dvd (by decide) h1
            have := hp.two_le; omega
          · have him := congr_arg Zsqrtd.im hu
            rw [hcast] at him; simp at him
            have h1 : (p : ℤ) ∣ 1 := ⟨-u.im, by linarith⟩
            have hle := Int.le_of_dvd (by decide) h1
            have := hp.two_le; omega
        have hiff := ZMod.exists_sq_eq_two_iff (p := p) hpne2
        constructor <;> intro h17 <;> apply hsq2
        · obtain ⟨x, hx⟩ := hiff.mpr (Or.inl (by omega))
          exact ⟨x, by rw [sq]; exact hx.symm⟩
        · obtain ⟨x, hx⟩ := hiff.mpr (Or.inr (by omega))
          exact ⟨x, by rw [sq]; exact hx.symm⟩
      exact ⟨p, hp, by omega, hkz⟩
  · rintro (hpr | ⟨p, hp, hmod, hnorm⟩)
    · exact z2_norm_prime_implies_prime z hpr
    · apply z2_irreducible_to_prime
      refine ⟨?_, ?_⟩
      · rw [z2_isUnit_iff, hnorm]; nlinarith [hp.two_le]
      · intro u v huv
        have hnat : p ^ 2 = u.norm.natAbs * v.norm.natAbs := by
          rw [← hnorm, huv, Zsqrtd.norm_mul, Int.natAbs_mul]
        by_cases hu1 : u.norm.natAbs = 1
        · left; rw [z2_isUnit_iff]; exact hu1
        · by_cases hv1 : v.norm.natAbs = 1
          · right; rw [z2_isUnit_iff]; exact hv1
          · exfalso
            have hdvd : u.norm.natAbs ∣ p ^ 2 := ⟨v.norm.natAbs, hnat⟩
            rw [Nat.dvd_prime_pow hp] at hdvd
            rcases hdvd with ⟨k, hk2, hku⟩
            have hk1 : k = 1 := by
              interval_cases k
              · simp at hku; exact absurd hku hu1
              · rfl
              · rw [hku] at hnat; have := hp.pos; have : v.norm.natAbs = 1 := by nlinarith
                exact absurd this hv1
            rw [hk1, pow_one] at hku
            rcases u with ⟨a, b⟩
            rw [z2_norm] at hku
            exact hmod8_no a b p hmod hku

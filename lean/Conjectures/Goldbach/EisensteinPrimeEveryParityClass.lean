import Mathlib
private abbrev E_loc := QuadraticAlgebra ℤ (-1) 1

private lemma e_norm (a b : ℤ) : QuadraticAlgebra.norm (⟨a, b⟩ : E_loc) = a ^ 2 + a * b + b ^ 2 := by
  simp [QuadraticAlgebra.norm]
  ring

private lemma e_norm_nonneg (z : E_loc) : 0 ≤ QuadraticAlgebra.norm z := by
  rcases z with ⟨a, b⟩
  rw [e_norm]
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

private lemma e_norm_zero : QuadraticAlgebra.norm (0 : E_loc) = 0 := by
  change QuadraticAlgebra.norm (⟨0, 0⟩ : E_loc) = 0
  rw [e_norm]; norm_num

private lemma e_norm_eq_zero (z : E_loc) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  rcases z with ⟨a, b⟩
  constructor
  · intro h
    rw [e_norm] at h
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a + b)]
    subst ha hb; rfl
  · intro h
    rw [h, e_norm_zero]

private lemma e_conj_mul (z : E_loc) :
    z * (⟨z.re + z.im, -z.im⟩ : E_loc) = ⟨QuadraticAlgebra.norm z, 0⟩ := by
  rcases z with ⟨a, b⟩
  ext <;> simp [QuadraticAlgebra.norm] <;> ring

private lemma e_isUnit_iff (z : E_loc) : IsUnit z ↔ QuadraticAlgebra.norm z = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, hzu⟩
    change u = z at hzu
    subst hzu
    have h := congr_arg QuadraticAlgebra.norm huv
    rw [map_mul, map_one] at h
    have hu := e_norm_nonneg u
    have hv := e_norm_nonneg v
    have hv1 : 1 ≤ QuadraticAlgebra.norm v := by
      by_contra hlt
      have hv0 : QuadraticAlgebra.norm v = 0 := by omega
      rw [hv0, mul_zero] at h; omega
    nlinarith
  · intro h
    refine isUnit_iff_exists_inv.mpr ⟨⟨z.re + z.im, -z.im⟩, ?_⟩
    rw [e_conj_mul, h]
    rfl

private lemma e_euclid_div (x y : E_loc) (hy : y ≠ 0) :
    ∃ q r : E_loc, x = q * y + r ∧ QuadraticAlgebra.norm r < QuadraticAlgebra.norm y := by
  set n : ℤ := QuadraticAlgebra.norm y
  have hn : 0 < n := by
    have h0 := e_norm_nonneg y
    have hne : n ≠ 0 := mt (e_norm_eq_zero y).mp hy
    omega
  set u : E_loc := x * ⟨y.re + y.im, -y.im⟩
  set q0 : ℤ := (2 * u.re + n) / (2 * n)
  set q1 : ℤ := (2 * u.im + n) / (2 * n)
  set q : E_loc := ⟨q0, q1⟩
  set r : E_loc := x - q * y
  refine ⟨q, r, by ring, ?_⟩
  have hru : r * ⟨y.re + y.im, -y.im⟩ = ⟨u.re - q0 * n, u.im - q1 * n⟩ := by
    have h1 : r * ⟨y.re + y.im, -y.im⟩ = u - q * ⟨n, 0⟩ := by
      simp only [r, u, sub_mul, mul_assoc, e_conj_mul]
      rfl
    rw [h1]
    ext <;> simp [q]
  have hnorm_prod : QuadraticAlgebra.norm r * n =
      (u.re - q0 * n) ^ 2 + (u.re - q0 * n) * (u.im - q1 * n) + (u.im - q1 * n) ^ 2 := by
    have h := congr_arg QuadraticAlgebra.norm hru
    have hcn : QuadraticAlgebra.norm (⟨y.re + y.im, -y.im⟩ : E_loc) = n := by
      dsimp [n]
      rw [e_norm]
      simp [QuadraticAlgebra.norm]
      ring
    rw [map_mul, hcn] at h
    rw [h, e_norm]
  have hrem0 : -n ≤ 2 * (u.re - q0 * n) ∧ 2 * (u.re - q0 * n) ≤ n := by
    have hmod := Int.emod_add_mul_ediv (2 * u.re + n) (2 * n)
    have hlo : 0 ≤ (2 * u.re + n) % (2 * n) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * u.re + n) % (2 * n) < 2 * n := Int.emod_lt_of_pos _ (by omega)
    have hmul : (2 * n) * q0 = 2 * (q0 * n) := by ring
    change (2 * u.re + n) % (2 * n) + (2 * n) * q0 = 2 * u.re + n at hmod
    omega
  have hrem1 : -n ≤ 2 * (u.im - q1 * n) ∧ 2 * (u.im - q1 * n) ≤ n := by
    have hmod := Int.emod_add_mul_ediv (2 * u.im + n) (2 * n)
    have hlo : 0 ≤ (2 * u.im + n) % (2 * n) := Int.emod_nonneg _ (by omega)
    have hhi : (2 * u.im + n) % (2 * n) < 2 * n := Int.emod_lt_of_pos _ (by omega)
    have hmul : (2 * n) * q1 = 2 * (q1 * n) := by ring
    change (2 * u.im + n) % (2 * n) + (2 * n) * q1 = 2 * u.im + n at hmod
    omega
  set d0 : ℤ := 2 * (u.re - q0 * n)
  set d1 : ℤ := 2 * (u.im - q1 * n)
  have hsq0 : d0 ^ 2 ≤ n ^ 2 := by nlinarith
  have hsq1 : d1 ^ 2 ≤ n ^ 2 := by nlinarith
  have hprod : d0 * d1 ≤ n ^ 2 := by nlinarith
  have h4 : 4 * QuadraticAlgebra.norm r * n = d0 ^ 2 + d0 * d1 + d1 ^ 2 := by
    have := congr_arg (fun t => 4 * t) hnorm_prod
    dsimp [d0, d1]
    linarith
  nlinarith

private lemma e_irreducible_to_prime (z : E_loc) (hz : Irreducible z) : Prime z := by
  have hz0 : z ≠ 0 := hz.ne_zero
  refine ⟨hz0, hz.not_isUnit, ?_⟩
  intro a b hzab
  by_cases hza : z ∣ a
  · exact Or.inl hza
  · right
    classical
    have hex : ∃ m : ℕ, 0 < m ∧ ∃ u v : E_loc, (QuadraticAlgebra.norm (z * u + a * v)).natAbs = m := by
      refine ⟨(QuadraticAlgebra.norm z).natAbs, ?_, 1, 0, by simp⟩
      have hpos : 0 < QuadraticAlgebra.norm z := by
        have h0 := e_norm_nonneg z
        have hne : QuadraticAlgebra.norm z ≠ 0 := mt (e_norm_eq_zero z).mp hz0
        omega
      omega
    set m := Nat.find hex
    obtain ⟨hmpos, u, v, hduv⟩ := Nat.find_spec hex
    set d : E_loc := z * u + a * v
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, e_norm_zero] at hduv
      simp at hduv
      omega
    have hd_dvd : ∀ w : E_loc, (∃ u' v' : E_loc, w = z * u' + a * v') → d ∣ w := by
      rintro w ⟨u', v', rfl⟩
      obtain ⟨q, r, hqr, hlt⟩ := e_euclid_div (z * u' + a * v') d hd0
      by_cases hr0 : r = 0
      · exact ⟨q, by rw [hqr, hr0, add_zero, mul_comm]⟩
      · exfalso
        have hr_pos : 0 < QuadraticAlgebra.norm r := by
          have h0 := e_norm_nonneg r
          have hne : QuadraticAlgebra.norm r ≠ 0 := mt (e_norm_eq_zero r).mp hr0
          omega
        have hr_comb : r = z * (u' - q * u) + a * (v' - q * v) := by
          have : r = (z * u' + a * v') - q * d := by linear_combination -hqr
          rw [this]; dsimp [d]; ring
        have hdn : 0 ≤ QuadraticAlgebra.norm d := e_norm_nonneg d
        have hr_lt : (QuadraticAlgebra.norm r).natAbs < m := by omega
        exact Nat.find_min hex hr_lt ⟨by omega, u' - q * u, v' - q * v, by rw [← hr_comb]⟩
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

private lemma e_prime_isUnit_or_isUnit (z a b : E_loc) (hz : Prime z) (hab : z = a * b) :
    IsUnit a ∨ IsUnit b := by
  have hz0 : (QuadraticAlgebra.norm z).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (mt (e_norm_eq_zero z).mp hz.ne_zero)
  have hzdvd : z ∣ a * b := ⟨1, by rw [hab, mul_one]⟩
  rcases hz.dvd_or_dvd hzdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · right
    have h1 : (QuadraticAlgebra.norm z).natAbs =
        (QuadraticAlgebra.norm z).natAbs * ((QuadraticAlgebra.norm c).natAbs * (QuadraticAlgebra.norm b).natAbs) := by
      have : z = z * (c * b) := by
        calc z = a * b := hab
          _ = (z * c) * b := by rw [hc]
          _ = z * (c * b) := by ring
      conv_lhs => rw [this]
      rw [map_mul, map_mul, Int.natAbs_mul, Int.natAbs_mul]
    have hcb : (QuadraticAlgebra.norm c).natAbs * (QuadraticAlgebra.norm b).natAbs = 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz0) (by linarith)
    have hb1 := Nat.eq_one_of_mul_eq_one_left hcb
    rw [e_isUnit_iff]; have := e_norm_nonneg b; omega
  · left
    have h1 : (QuadraticAlgebra.norm z).natAbs =
        (QuadraticAlgebra.norm z).natAbs * ((QuadraticAlgebra.norm a).natAbs * (QuadraticAlgebra.norm c).natAbs) := by
      have : z = z * (a * c) := by
        calc z = a * b := hab
          _ = a * (z * c) := by rw [hc]
          _ = z * (a * c) := by ring
      conv_lhs => rw [this]
      rw [map_mul, map_mul, Int.natAbs_mul, Int.natAbs_mul]
    have hac : (QuadraticAlgebra.norm a).natAbs * (QuadraticAlgebra.norm c).natAbs = 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz0) (by linarith)
    have ha1 := Nat.eq_one_of_mul_eq_one_right hac
    rw [e_isUnit_iff]; have := e_norm_nonneg a; omega


private lemma e_norm_prime_loc (z : E_loc) (hpr : (QuadraticAlgebra.norm z).natAbs.Prime) : Prime z := by
  revert hpr; revert z
  intro z hpr
  apply e_irreducible_to_prime
  have hnn := e_norm_nonneg z
  have hge2 : 2 ≤ (QuadraticAlgebra.norm z).natAbs := hpr.two_le
  refine ⟨?_, ?_⟩
  · rw [e_isUnit_iff]; omega
  · intro u v huv
    have hmul : QuadraticAlgebra.norm z = QuadraticAlgebra.norm u * QuadraticAlgebra.norm v := by
      rw [huv, map_mul]
    have hu := e_norm_nonneg u
    have hv := e_norm_nonneg v
    have hnat : (QuadraticAlgebra.norm z).natAbs =
        (QuadraticAlgebra.norm u).natAbs * (QuadraticAlgebra.norm v).natAbs := by
      rw [hmul, Int.natAbs_mul]
    rcases hpr.eq_one_or_self_of_dvd (QuadraticAlgebra.norm u).natAbs ⟨(QuadraticAlgebra.norm v).natAbs, hnat⟩ with h1 | hself
    · left; rw [e_isUnit_iff]; omega
    · right
      have hv1 : (QuadraticAlgebra.norm v).natAbs = 1 := by
        have hpos : 0 < (QuadraticAlgebra.norm z).natAbs := hpr.pos
        nlinarith
      rw [e_isUnit_iff]; omega

private lemma e_inert_loc (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) : Prime (p : E_loc) := by
  revert hmod; revert hp; revert p
  intro p hp hmod
  apply e_irreducible_to_prime
  have hcast : (p : E_loc) = ⟨(p : ℤ), 0⟩ := by ext <;> simp
  have hnp : QuadraticAlgebra.norm (p : E_loc) = (p : ℤ) ^ 2 := by
    rw [hcast, e_norm]; ring
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_⟩
  · rw [e_isUnit_iff, hnp]; nlinarith
  · intro u v huv
    have hmul : (p : ℤ) ^ 2 = QuadraticAlgebra.norm u * QuadraticAlgebra.norm v := by
      rw [← hnp, huv, map_mul]
    have hu := e_norm_nonneg u
    have hv := e_norm_nonneg v
    have hnat : p ^ 2 = (QuadraticAlgebra.norm u).natAbs * (QuadraticAlgebra.norm v).natAbs := by
      have := congr_arg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact this
    by_cases hu1 : (QuadraticAlgebra.norm u).natAbs = 1
    · left; rw [e_isUnit_iff]; omega
    · by_cases hv1 : (QuadraticAlgebra.norm v).natAbs = 1
      · right; rw [e_isUnit_iff]; omega
      · exfalso
        have hdvd : (QuadraticAlgebra.norm u).natAbs ∣ p ^ 2 := ⟨(QuadraticAlgebra.norm v).natAbs, hnat⟩
        rw [Nat.dvd_prime_pow hp] at hdvd
        rcases hdvd with ⟨k, hk2, hku⟩
        have hk1 : k = 1 := by
          interval_cases k
          · simp at hku; exact absurd hku hu1
          · rfl
          · rw [hku] at hnat
            have : (QuadraticAlgebra.norm v).natAbs = 1 := by nlinarith [hp.pos]
            exact absurd this hv1
        rw [hk1, pow_one] at hku
        have hnu : QuadraticAlgebra.norm u = (p : ℤ) := by omega
        rcases u with ⟨a, b⟩
        rw [e_norm] at hnu
        have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * (p : ℤ) := by linarith
        set t : ℤ := 2 * a + b
        have htmod : (t * t) % 3 = 2 := by
          have h1 : (t * t + 3 * b ^ 2) % 3 = (4 * (p : ℤ)) % 3 := by
            have : t * t + 3 * b ^ 2 = 4 * (p : ℤ) := by dsimp [t]; linarith
            rw [this]
          have h2 : (t * t + 3 * b ^ 2) % 3 = (t * t) % 3 := by omega
          have h3 : (4 * (p : ℤ)) % 3 = 2 := by omega
          omega
        have hsqmod : (t * t) % 3 = ((t % 3) * (t % 3)) % 3 := Int.mul_emod t t 3
        have hm012 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hm012 with h | h | h <;> rw [h] at hsqmod <;> omega

private lemma e_two_inert_loc : Prime (⟨2, 0⟩ : E_loc) ∧ QuadraticAlgebra.norm (⟨2, 0⟩ : E_loc) = 4 := by
  constructor
  · have h2 : (⟨2, 0⟩ : E_loc) = ((2 : ℕ) : E_loc) := by
      change (⟨2, 0⟩ : E_loc) = (⟨(2 : ℤ), 0⟩ : E_loc)
      rfl
    rw [h2]
    exact e_inert_loc 2 Nat.prime_two (by decide)
  · rw [e_norm]; norm_num


theorem Conjectures.Goldbach.EisensteinPrimeEveryParityClass : (by
    classical
    exact ∀ x : QuadraticAlgebra ℤ (-1) 1,
      ∃ p : QuadraticAlgebra ℤ (-1) 1, Prime p ∧
        ∃ w : QuadraticAlgebra ℤ (-1) 1, x - p = 2 * w) := by
  rintro ⟨a, b⟩
  have hdiv2 : ∀ u v : ℤ, u % 2 = 0 → v % 2 = 0 →
      ∃ w : E_loc, (⟨u, v⟩ : E_loc) = 2 * w := by
    intro u v hu hv
    have h2 : (2 : E_loc) = ⟨2, 0⟩ := by
      change (1 + 1 : E_loc) = ⟨2, 0⟩
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    refine ⟨⟨u / 2, v / 2⟩, ?_⟩
    rw [h2]
    ext
    · simp only [QuadraticAlgebra.re_mul]; omega
    · simp only [QuadraticAlgebra.im_mul]; omega
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
  · refine ⟨⟨2, 0⟩, e_two_inert_loc.1, ?_⟩
    exact hdiv2 (a - 2) (b - 0) (by omega) (by omega)
  · refine ⟨⟨2, 1⟩, e_norm_prime_loc ⟨2, 1⟩ (by rw [e_norm]; norm_num), ?_⟩
    exact hdiv2 (a - 2) (b - 1) (by omega) (by omega)
  · refine ⟨⟨1, 2⟩, e_norm_prime_loc ⟨1, 2⟩ (by rw [e_norm]; norm_num), ?_⟩
    exact hdiv2 (a - 1) (b - 2) (by omega) (by omega)
  · refine ⟨⟨1, 1⟩, e_norm_prime_loc ⟨1, 1⟩ (by rw [e_norm]; norm_num), ?_⟩
    exact hdiv2 (a - 1) (b - 1) (by omega) (by omega)


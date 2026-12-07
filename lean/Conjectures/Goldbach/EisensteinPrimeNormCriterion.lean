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

private lemma e_split_loc (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) : ∃ z : E_loc, QuadraticAlgebra.norm z = (p : ℤ) := by
  revert hmod; revert hp; revert p
  intro p hp hmod
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 h3dvd
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    have hpow : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    simpa using congr_arg Units.val hpow
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro h1
    have : u = 1 := Units.ext h1
    rw [this, orderOf_one] at hu
    omega
  have hpoly : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hu3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1)
  set a : ℤ := ((u : ZMod p).val : ℤ)
  have hdvd_int : (p : ℤ) ∣ a ^ 2 + a + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [a]
    simpa [ZMod.natCast_zmod_val] using hpoly
  have hnot_prime : ¬ Prime (p : E_loc) := by
    intro hpe
    have hcast : (p : E_loc) = ⟨(p : ℤ), 0⟩ := by ext <;> simp
    have hprod_dvd : (p : E_loc) ∣ (⟨a, (1 : ℤ)⟩ : E_loc) * (⟨a + 1, (-1 : ℤ)⟩ : E_loc) := by
      rcases hdvd_int with ⟨k, hk⟩
      refine ⟨⟨k, 0⟩, ?_⟩
      rw [hcast]
      ext
      · change a * (a + 1) + -1 * (1 * -1) = (p : ℤ) * k + -1 * (0 * 0)
        linarith
      · change a * -1 + 1 * (a + 1) + 1 * (1 * -1) = (p : ℤ) * 0 + 0 * k + 1 * (0 * 0)
        ring
    rcases hpe.dvd_or_dvd hprod_dvd with ⟨w, hw⟩ | ⟨w, hw⟩
    · have him := congr_arg QuadraticAlgebra.im hw
      rw [hcast] at him
      simp only [QuadraticAlgebra.im_mul] at him
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : (p : ℤ) ∣ 1 := ⟨w.im, by linarith⟩
      have hle := Int.le_of_dvd (by decide) h1
      omega
    · have him := congr_arg QuadraticAlgebra.im hw
      rw [hcast] at him
      simp only [QuadraticAlgebra.im_mul] at him
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : (p : ℤ) ∣ 1 := ⟨-w.im, by linarith⟩
      have hle := Int.le_of_dvd (by decide) h1
      omega
  have hnot_irr : ¬ Irreducible (p : E_loc) := fun hi => hnot_prime (e_irreducible_to_prime _ hi)
  have hcast : (p : E_loc) = ⟨(p : ℤ), 0⟩ := by ext <;> simp
  have hnp : QuadraticAlgebra.norm (p : E_loc) = (p : ℤ) ^ 2 := by
    rw [hcast, e_norm]; ring
  have hp2 : 2 ≤ p := hp.two_le
  have hnu : ¬ IsUnit (p : E_loc) := by rw [e_isUnit_iff, hnp]; nlinarith
  rw [irreducible_iff] at hnot_irr
  push Not at hnot_irr
  obtain ⟨z, w, hzw, hnz, hnw⟩ := hnot_irr hnu
  have hmul : (p : ℤ) ^ 2 = QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
    rw [← hnp, hzw, map_mul]
  have hz0 := e_norm_nonneg z
  have hw0 := e_norm_nonneg w
  have hz1 : (QuadraticAlgebra.norm z).natAbs ≠ 1 := by
    intro h1; exact hnz ((e_isUnit_iff z).mpr (by omega))
  have hw1 : (QuadraticAlgebra.norm w).natAbs ≠ 1 := by
    intro h1; exact hnw ((e_isUnit_iff w).mpr (by omega))
  have hnat : p ^ 2 = (QuadraticAlgebra.norm z).natAbs * (QuadraticAlgebra.norm w).natAbs := by
    have := congr_arg Int.natAbs hmul
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
    exact this
  have hdvd : (QuadraticAlgebra.norm z).natAbs ∣ p ^ 2 := ⟨(QuadraticAlgebra.norm w).natAbs, hnat⟩
  rw [Nat.dvd_prime_pow hp] at hdvd
  rcases hdvd with ⟨k, hk2, hkz⟩
  have hk1 : k = 1 := by
    interval_cases k
    · simp at hkz; exact absurd hkz hz1
    · rfl
    · rw [hkz] at hnat
      have : (QuadraticAlgebra.norm w).natAbs = 1 := by nlinarith [hp.pos]
      exact absurd this hw1
  rw [hk1, pow_one] at hkz
  exact ⟨z, by omega⟩

private lemma e_ram3_loc : Prime (⟨1, 1⟩ : E_loc) ∧ QuadraticAlgebra.norm (⟨1, 1⟩ : E_loc) = 3 ∧ ((3 : E_loc) = (⟨1, 1⟩ : E_loc) ^ 2 * ⟨1, -1⟩) := by
  refine ⟨e_norm_prime_loc ⟨1, 1⟩ (by rw [e_norm]; norm_num), by rw [e_norm]; norm_num, ?_⟩
  have hrhs : (⟨1, 1⟩ : E_loc) ^ 2 * ⟨1, -1⟩ = (3 : E_loc) := by
    have h1 : (⟨1, 1⟩ : E_loc) ^ 2 * ⟨1, -1⟩ = ⟨3, 0⟩ := by
      rw [sq]; ext
      · simp only [QuadraticAlgebra.re_mul]; norm_num
      · simp only [QuadraticAlgebra.im_mul]; norm_num
    have h3 : (3 : E_loc) = ⟨3, 0⟩ := by
      change (1 + 1 + 1 : E_loc) = ⟨3, 0⟩
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    exact h1.trans h3.symm
  exact hrhs.symm


theorem Conjectures.Goldbach.EisensteinPrimeNormCriterion : (by
    classical
    exact ∀ z : QuadraticAlgebra ℤ (-1) 1, Prime z ↔
      (QuadraticAlgebra.norm z).natAbs.Prime ∨
        ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ QuadraticAlgebra.norm z = (p : ℤ) ^ 2) := by
  intro z
  constructor
  · intro hz
    have hz0 : z ≠ 0 := hz.ne_zero
    have hnn := e_norm_nonneg z
    have hnu : (QuadraticAlgebra.norm z).natAbs ≠ 1 := by
      intro h1; exact hz.not_isUnit ((e_isUnit_iff z).mpr (by omega))
    have hn0 : (QuadraticAlgebra.norm z).natAbs ≠ 0 := by
      intro h0; exact hz0 ((e_norm_eq_zero z).mp (by omega))
    have hdvd_nat : ∀ n : ℕ, n ≠ 0 → z ∣ (n : E_loc) → ∃ p : ℕ, p.Prime ∧ z ∣ (p : E_loc) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn_ne hzn
        by_cases hn1 : n = 1
        · subst hn1; exfalso; exact hz.not_isUnit (isUnit_of_dvd_one (by simpa using hzn))
        · set p := n.minFac
          have hp : p.Prime := Nat.minFac_prime hn1
          have hpdvd : p ∣ n := Nat.minFac_dvd n
          set m := n / p
          have hpm : n = p * m := (Nat.mul_div_cancel' hpdvd).symm
          have hm_ne : m ≠ 0 := by intro hm0; rw [hm0, mul_zero] at hpm; exact hn_ne hpm
          have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn_ne) hp.one_lt
          have hcast : (n : E_loc) = (p : E_loc) * (m : E_loc) := by rw [hpm, Nat.cast_mul]
          rw [hcast] at hzn
          rcases hz.dvd_or_dvd hzn with hzp | hzm
          · exact ⟨p, hp, hzp⟩
          · exact ih m hm_lt hm_ne hzm
    have hz_dvd_abs : z ∣ ((QuadraticAlgebra.norm z).natAbs : E_loc) := by
      refine ⟨⟨z.re + z.im, -z.im⟩, ?_⟩
      rw [e_conj_mul]
      ext
      · change ((QuadraticAlgebra.norm z).natAbs : ℤ) = QuadraticAlgebra.norm z
        omega
      · change (0 : ℤ) = 0; rfl
    obtain ⟨p, hp, ⟨w, hw⟩⟩ := hdvd_nat (QuadraticAlgebra.norm z).natAbs hn0 hz_dvd_abs
    have hcast : (p : E_loc) = ⟨(p : ℤ), 0⟩ := by ext <;> simp
    have hnp : QuadraticAlgebra.norm (p : E_loc) = (p : ℤ) ^ 2 := by rw [hcast, e_norm]; ring
    have hnat : p ^ 2 = (QuadraticAlgebra.norm z).natAbs * (QuadraticAlgebra.norm w).natAbs := by
      have hmul : (p : ℤ) ^ 2 = QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
        rw [← hnp, hw, map_mul]
      have := congr_arg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact this
    have hdvd : (QuadraticAlgebra.norm z).natAbs ∣ p ^ 2 := ⟨(QuadraticAlgebra.norm w).natAbs, hnat⟩
    rw [Nat.dvd_prime_pow hp] at hdvd
    rcases hdvd with ⟨k, hk2, hkz⟩
    interval_cases k
    · simp at hkz; exact absurd hkz hnu
    · left; rw [hkz, pow_one]; exact hp
    · right
      have hw1 : (QuadraticAlgebra.norm w).natAbs = 1 := by
        rw [hkz] at hnat; have := hp.pos; nlinarith
      have hwu : IsUnit w := (e_isUnit_iff w).mpr (by have := e_norm_nonneg w; omega)
      have hpe : Prime (p : E_loc) := by
        rw [hw]; exact (associated_mul_unit_right z w hwu).prime hz
      have hmod2 : p % 3 = 2 := by
        have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exfalso
          have hp3 : p = 3 := by
            have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
          subst hp3
          have h3eq : ((3 : ℕ) : E_loc) = (⟨1, 1⟩ : E_loc) * ((⟨1, 1⟩ : E_loc) * ⟨1, -1⟩) := by
            have h := e_ram3_loc.2.2
            calc ((3 : ℕ) : E_loc) = (3 : E_loc) := by norm_num
              _ = (⟨1, 1⟩ : E_loc) ^ 2 * ⟨1, -1⟩ := h
              _ = _ := by ring
          rcases e_prime_isUnit_or_isUnit _ _ _ hpe h3eq with hu1 | hu2
          · have := (e_isUnit_iff ⟨1, 1⟩).mp hu1; rw [e_norm] at this; norm_num at this
          · have := (e_isUnit_iff _).mp hu2
            rw [map_mul, e_norm, e_norm] at this; norm_num at this
        · exfalso
          obtain ⟨u, hu⟩ := e_split_loc p hp h1
          have hpeq : (p : E_loc) = u * ⟨u.re + u.im, -u.im⟩ := by
            rw [e_conj_mul, hu]; exact hcast
          rcases e_prime_isUnit_or_isUnit _ _ _ hpe hpeq with hu1 | hu2
          · have := (e_isUnit_iff u).mp hu1; have := hp.two_le; omega
          · have := (e_isUnit_iff _).mp hu2
            have hcn : QuadraticAlgebra.norm (⟨u.re + u.im, -u.im⟩ : E_loc) = QuadraticAlgebra.norm u := by
              rw [e_norm]; simp [QuadraticAlgebra.norm]; ring
            have := hp.two_le; omega
        · exact h2
      refine ⟨p, hp, hmod2, ?_⟩
      have hcast_eq : QuadraticAlgebra.norm z = ((QuadraticAlgebra.norm z).natAbs : ℤ) := by omega
      rw [hcast_eq, hkz]
      push_cast; rfl
  · rintro (hpr | ⟨p, hp, hmod, hnorm⟩)
    · exact e_norm_prime_loc z hpr
    · apply e_irreducible_to_prime
      have hp2 : 2 ≤ p := hp.two_le
      refine ⟨?_, ?_⟩
      · rw [e_isUnit_iff, hnorm]; nlinarith
      · intro u v huv
        have hmul : (p : ℤ) ^ 2 = QuadraticAlgebra.norm u * QuadraticAlgebra.norm v := by
          rw [← hnorm, huv, map_mul]
        have hu := e_norm_nonneg u; have hv := e_norm_nonneg v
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
              · rw [hku] at hnat; have := hp.pos; have : (QuadraticAlgebra.norm v).natAbs = 1 := by nlinarith
                exact absurd this hv1
            rw [hk1, pow_one] at hku
            have hnu : QuadraticAlgebra.norm u = (p : ℤ) := by omega
            rcases u with ⟨a, b⟩
            rw [e_norm] at hnu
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


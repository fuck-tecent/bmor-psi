import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def phi1 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
  toFun z := (z.re : ZMod 2)
  map_one' := by change ((1 : ℤ) : ZMod 2) = 1; simp
  map_mul' a b := by
    rw [QuadraticAlgebra.re_mul]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  map_zero' := by change ((0 : ℤ) : ZMod 2) = 0; simp
  map_add' a b := by
    rw [QuadraticAlgebra.re_add]
    simp

private def phi2 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
  toFun z := ((z.re + z.im : ℤ) : ZMod 2)
  map_one' := by change ((1 + 0 : ℤ) : ZMod 2) = 1; simp
  map_mul' a b := by
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    have hEq : a.re * b.re + -2 * a.im * b.im + (a.re * b.im + a.im * b.re + 1 * a.im * b.im) =
        (a.re + a.im) * (b.re + b.im) + 2 * -(a.im * b.im) := by ring
    rw [hEq]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  map_zero' := by change ((0 + 0 : ℤ) : ZMod 2) = 0; simp
  map_add' a b := by
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

private lemma zmod2_mul_eq_zero {x y : ZMod 2} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  revert x y h
  decide

private lemma dvd_pi1_iff (z : QuadraticAlgebra ℤ (-2) 1) :
    (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ phi1 z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul]
    have h : phi1 ⟨0, 1⟩ = 0 := by simp [phi1]
    rw [h, zero_mul]
  · intro hz
    have hdvd2 : (2 : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp hz
    rcases hdvd2 with ⟨k, hk⟩
    refine ⟨⟨z.im + k, -k⟩, ?_⟩
    ext
    · rw [QuadraticAlgebra.re_mul]; simp; linarith
    · rw [QuadraticAlgebra.im_mul]; simp

private lemma dvd_pi2_iff (z : QuadraticAlgebra ℤ (-2) 1) :
    (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ phi2 z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul]
    have h : phi2 ⟨1, -1⟩ = 0 := by
      change ((1 + (-1) : ℤ) : ZMod 2) = 0
      simp
    rw [h, zero_mul]
  · intro hz
    have hdvd2 : (2 : ℤ) ∣ z.re + z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re + z.im) 2).mp hz
    rcases hdvd2 with ⟨k, hk⟩
    refine ⟨⟨-z.im, k⟩, ?_⟩
    ext
    · rw [QuadraticAlgebra.re_mul]; simp; linarith
    · rw [QuadraticAlgebra.im_mul]; simp

private lemma norm_pi1 : QuadraticAlgebra.norm (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) = 2 := by
  rw [QuadraticAlgebra.norm_def]; norm_num

private lemma norm_pi2 : QuadraticAlgebra.norm (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) = 2 := by
  rw [QuadraticAlgebra.norm_def]; norm_num

private lemma prime_pi1 : Prime (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  refine ⟨by intro h; have := congrArg QuadraticAlgebra.im h; simp at this, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (u : QuadraticAlgebra ℤ (-2) 1) *
        ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) = 1 :=
      Units.mul_inv u
    have hnorm := congrArg QuadraticAlgebra.norm hmul
    rw [map_mul, map_one, hu, norm_pi1] at hnorm
    omega
  · intro a b hab
    rw [dvd_pi1_iff, map_mul] at hab
    rw [dvd_pi1_iff, dvd_pi1_iff]
    exact zmod2_mul_eq_zero hab

private lemma prime_pi2 : Prime (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  refine ⟨by intro h; have := congrArg QuadraticAlgebra.re h; simp at this, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (u : QuadraticAlgebra ℤ (-2) 1) *
        ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) = 1 :=
      Units.mul_inv u
    have hnorm := congrArg QuadraticAlgebra.norm hmul
    rw [map_mul, map_one, hu, norm_pi2] at hnorm
    omega
  · intro a b hab
    rw [dvd_pi2_iff, map_mul] at hab
    rw [dvd_pi2_iff, dvd_pi2_iff]
    exact zmod2_mul_eq_zero hab

private lemma prime_neg {x : QuadraticAlgebra ℤ (-2) 1} (hx : Prime x) : Prime (-x) := by
  refine ⟨neg_ne_zero.mpr hx.ne_zero, fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · have : IsUnit (-(-x)) := hu.neg
    simpa using this
  · have hdvd : x ∣ a * b := by
      rcases hab with ⟨c, hc⟩
      exact ⟨-c, by rw [hc]; ring⟩
    rcases hx.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · left; exact ⟨-c, by rw [hc]; ring⟩
    · right; exact ⟨-c, by rw [hc]; ring⟩

private lemma prime_neg_pi1 : Prime (⟨0, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have heq : (⟨0, -1⟩ : QuadraticAlgebra ℤ (-2) 1) = -(⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
    ext <;> simp
  rw [heq]
  exact prime_neg prime_pi1

private lemma prime_neg_pi2 : Prime (⟨-1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have heq : (⟨-1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) = -(⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
    ext <;> simp
  rw [heq]
  exact prime_neg prime_pi2

private lemma norm_eq_two_cases (z : QuadraticAlgebra ℤ (-2) 1)
    (hz : QuadraticAlgebra.norm z = 2) :
    z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, -1⟩ ∨ z = ⟨-1, 1⟩ := by
  have hnorm : z.re * z.re + z.re * z.im + 2 * (z.im * z.im) = 2 := by
    rw [QuadraticAlgebra.norm_def] at hz
    linarith
  have hsq : (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 = 8 := by nlinarith
  have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
    by_contra h
    have : z.im ≥ 2 ∨ z.im ≤ -2 := by omega
    rcases this with h1 | h1 <;> nlinarith
  rcases him_cases with h | h | h
  · have hre_cases : z.re = 0 ∨ z.re = 1 := by
      by_contra hr
      have : z.re ≥ 2 ∨ z.re ≤ -1 := by omega
      rcases this with h1 | h1 <;> nlinarith
    rcases hre_cases with hr | hr
    · right; left; ext <;> simp [h, hr]
    · right; right; left; ext <;> simp [h, hr]
  · exfalso
    have hre2 : z.re * z.re = 2 := by nlinarith
    have : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 ∨ z.re ≥ 2 ∨ z.re ≤ -2 := by omega
    rcases this with h1 | h1 | h1 | h1 | h1 <;> nlinarith
  · have hre_cases : z.re = 0 ∨ z.re = -1 := by
      by_contra hr
      have : z.re ≥ 1 ∨ z.re ≤ -2 := by omega
      rcases this with h1 | h1 <;> nlinarith
    rcases hre_cases with hr | hr
    · left; ext <;> simp [h, hr]
    · right; right; right; ext <;> simp [h, hr]

private lemma two_le_norm_of_prime {p : QuadraticAlgebra ℤ (-2) 1} (hp : Prime p) :
    2 ≤ QuadraticAlgebra.norm p := by
  have hdef : QuadraticAlgebra.norm p = p.re * p.re + p.re * p.im + 2 * (p.im * p.im) := by
    rw [QuadraticAlgebra.norm_def]
    ring
  have h4 : 4 * QuadraticAlgebra.norm p = (2 * p.re + p.im) ^ 2 + 7 * p.im ^ 2 := by
    linarith [hdef]
  have hnonneg : 0 ≤ QuadraticAlgebra.norm p := by nlinarith
  by_contra hlt
  have hcases : QuadraticAlgebra.norm p = 0 ∨ QuadraticAlgebra.norm p = 1 := by omega
  rcases hcases with h0 | h1
  · have him : p.im = 0 := by nlinarith
    have hre : p.re = 0 := by nlinarith
    apply hp.ne_zero
    ext <;> simp [hre, him]
  · have him : p.im = 0 := by
      by_contra hne
      have : p.im ≥ 1 ∨ p.im ≤ -1 := by omega
      rcases this with h | h <;> nlinarith
    have hre : p.re = 1 ∨ p.re = -1 := by
      have hre2 : p.re * p.re = 1 := by nlinarith
      by_contra hne
      have : p.re = 0 ∨ p.re ≥ 2 ∨ p.re ≤ -2 := by omega
      rcases this with h | h | h <;> nlinarith
    apply hp.not_isUnit
    rcases hre with hre | hre
    · have hp1 : p = 1 := by
        ext
        · rw [QuadraticAlgebra.re_one]; exact hre
        · rw [QuadraticAlgebra.im_one]; exact him
      rw [hp1]
      exact isUnit_one
    · have hp1 : p = -1 := by
        ext
        · rw [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]; exact hre
        · rw [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one]; simp [him]
      rw [hp1]
      exact isUnit_one.neg

private lemma not_dvd_prime_of_norm_two {p π : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p)
    (hπ : QuadraticAlgebra.norm π = 2) (hdvd : π ∣ p) : False := by
  rcases hdvd with ⟨w, hw⟩
  have hpdvd : p ∣ π * w := ⟨1, by rw [mul_one, hw]⟩
  rcases hp.dvd_or_dvd hpdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hn : QuadraticAlgebra.norm π = QuadraticAlgebra.norm p * QuadraticAlgebra.norm t := by
      rw [ht, map_mul]
    rw [hπ] at hn
    have hcases : QuadraticAlgebra.norm t ≤ -1 ∨ QuadraticAlgebra.norm t = 0 ∨
        QuadraticAlgebra.norm t ≥ 1 := by omega
    rcases hcases with h1 | h1 | h1 <;> nlinarith
  · have hn := congrArg QuadraticAlgebra.norm hw
    rw [ht, map_mul, map_mul, hπ] at hn
    have hmul : 2 * QuadraticAlgebra.norm t = 1 := by nlinarith
    omega

private lemma norm_gt_two_mod_two {p : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p) :
    p.re % 2 = 1 ∧ p.im % 2 = 0 := by
  have hphi1 : phi1 p ≠ 0 := by
    intro h0
    exact not_dvd_prime_of_norm_two hp hnorm norm_pi1 ((dvd_pi1_iff p).mpr h0)
  have hphi2 : phi2 p ≠ 0 := by
    intro h0
    exact not_dvd_prime_of_norm_two hp hnorm norm_pi2 ((dvd_pi2_iff p).mpr h0)
  have hre : p.re % 2 = 1 := by
    have hndvd : ¬ ((2 : ℤ) ∣ p.re) := fun h =>
      hphi1 ((ZMod.intCast_zmod_eq_zero_iff_dvd p.re 2).mpr h)
    omega
  have hsum : (p.re + p.im) % 2 = 1 := by
    have hndvd : ¬ ((2 : ℤ) ∣ p.re + p.im) := fun h =>
      hphi2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (p.re + p.im) 2).mpr h)
    omega
  exact ⟨hre, by omega⟩

private lemma shift_of_norm_two_add {p q : QuadraticAlgebra ℤ (-2) 1} {k m : ℤ}
    (hnp : QuadraticAlgebra.norm p = 2) (hq : Prime q)
    (hsum : p + q = ⟨2 * k, 2 * m + 1⟩) :
    Prime (⟨2 * k, 2 * m⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
    Prime (⟨2 * k, 2 * m + 2⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
    Prime (⟨2 * k - 1, 2 * m + 2⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
    Prime (⟨2 * k + 1, 2 * m⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have hre := congrArg QuadraticAlgebra.re hsum
  have him := congrArg QuadraticAlgebra.im hsum
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] at hre him
  rcases norm_eq_two_cases p hnp with rfl | rfl | rfl | rfl
  · left
    have hqeq : q = ⟨2 * k, 2 * m⟩ := by ext <;> simp at hre him ⊢ <;> omega
    rwa [← hqeq]
  · right; left
    have hqeq : q = ⟨2 * k, 2 * m + 2⟩ := by ext <;> simp at hre him ⊢ <;> omega
    rwa [← hqeq]
  · right; right; left
    have hqeq : q = ⟨2 * k - 1, 2 * m + 2⟩ := by ext <;> simp at hre him ⊢ <;> omega
    rwa [← hqeq]
  · right; right; right
    have hqeq : q = ⟨2 * k + 1, 2 * m⟩ := by ext <;> simp at hre him ⊢ <;> omega
    rwa [← hqeq]

theorem Conjectures.Goldbach.AntQneg7MixedParityFourShiftReduction : (by
  classical
  exact ∀ k m : ℤ,
    QuadraticAlgebra.norm (⟨2 * k, 2 * m + 1⟩ : QuadraticAlgebra ℤ (-2) 1) % 2 = 0 ∧
    ((∃ p q : QuadraticAlgebra ℤ (-2) 1,
        Prime p ∧ Prime q ∧ p + q = ⟨2 * k, 2 * m + 1⟩) ↔
      (Prime (⟨2 * k, 2 * m⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
       Prime (⟨2 * k, 2 * m + 2⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
       Prime (⟨2 * k - 1, 2 * m + 2⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
       Prime (⟨2 * k + 1, 2 * m⟩ : QuadraticAlgebra ℤ (-2) 1)))) := by
  intro k m
  constructor
  · rw [QuadraticAlgebra.norm_def]
    simp only
    have hEq : (2 * k) * (2 * k) - (-2) * (2 * m + 1) * (2 * m + 1) + 1 * (2 * k) * (2 * m + 1) =
        2 * (2 * k * k + (2 * m + 1) * (2 * m + 1) + k * (2 * m + 1)) := by ring
    omega
  · constructor
    · rintro ⟨p, q, hp, hq, hsum⟩
      have hnp2 : 2 ≤ QuadraticAlgebra.norm p := two_le_norm_of_prime hp
      have hnq2 : 2 ≤ QuadraticAlgebra.norm q := two_le_norm_of_prime hq
      by_cases hp2 : QuadraticAlgebra.norm p = 2
      · exact shift_of_norm_two_add hp2 hq hsum
      · by_cases hq2 : QuadraticAlgebra.norm q = 2
        · rw [add_comm] at hsum
          exact shift_of_norm_two_add hq2 hp hsum
        · have hpgt : 2 < QuadraticAlgebra.norm p := by omega
          have hqgt : 2 < QuadraticAlgebra.norm q := by omega
          obtain ⟨_, hpim⟩ := norm_gt_two_mod_two hp hpgt
          obtain ⟨_, hqim⟩ := norm_gt_two_mod_two hq hqgt
          have him := congrArg QuadraticAlgebra.im hsum
          simp only [QuadraticAlgebra.im_add] at him
          omega
    · rintro (h1 | h2 | h3 | h4)
      · refine ⟨⟨0, 1⟩, ⟨2 * k, 2 * m⟩, prime_pi1, h1, ?_⟩
        ext <;> (simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)
      · refine ⟨⟨0, -1⟩, ⟨2 * k, 2 * m + 2⟩, prime_neg_pi1, h2, ?_⟩
        ext <;> (simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)
      · refine ⟨⟨1, -1⟩, ⟨2 * k - 1, 2 * m + 2⟩, prime_pi2, h3, ?_⟩
        ext <;> (simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)
      · refine ⟨⟨-1, 1⟩, ⟨2 * k + 1, 2 * m⟩, prime_neg_pi2, h4, ?_⟩
        ext <;> (simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring)

import Mathlib

namespace Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux

theorem hnd (t : QuadraticAlgebra ℤ (-2) 1) :
    QuadraticAlgebra.norm t = t.re * t.re + t.re * t.im + 2 * (t.im * t.im) := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem dvd_w (z : QuadraticAlgebra ℤ (-2) 1) :
    (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ z.re % 2 = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) * w).re = 0 * w.re + (-2) * 1 * w.im := rfl
    rw [h1]
    omega
  · intro h
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨⟨z.im + a, -a⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · show z.re = 0 * (z.im + a) + (-2) * 1 * (-a)
      rw [ha]
      ring
    · show z.im = 0 * (-a) + 1 * (z.im + a) + 1 * 1 * (-a)
      ring

theorem dvd_wbar (z : QuadraticAlgebra ℤ (-2) 1) :
    (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ (z.re + z.im) % 2 = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) * w).re =
        1 * w.re + (-2) * (-1) * w.im := rfl
    have h2 : ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) * w).im =
        1 * w.im + (-1) * w.re + 1 * (-1) * w.im := rfl
    rw [h1, h2]
    omega
  · intro h
    obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨⟨-z.im, a⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · show z.re = 1 * (-z.im) + (-2) * (-1) * a
      linarith
    · show z.im = 1 * a + (-1) * (-z.im) + 1 * (-1) * a
      ring

theorem prime_w : Prime (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 : (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1).im = (0 : QuadraticAlgebra ℤ (-2) 1).im := by
      rw [h]
    exact absurd h1 (by decide)
  · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]
    decide
  · intro u v h
    rw [dvd_w] at h
    rw [dvd_w, dvd_w]
    have h1 : (u * v).re = u.re * v.re + (-2) * u.im * v.im := rfl
    rw [h1] at h
    have e : u.re * v.re + (-2) * u.im * v.im = u.re * v.re + 2 * (-(u.im * v.im)) := by ring
    rw [e] at h
    have h4 := Int.mul_emod u.re v.re 2
    rcases Int.emod_two_eq_zero_or_one u.re with hu | hu
    · left
      exact hu
    · rcases Int.emod_two_eq_zero_or_one v.re with hv | hv
      · right
        exact hv
      · rw [hu, hv] at h4
        omega

theorem prime_wbar : Prime (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 : (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1).re = (0 : QuadraticAlgebra ℤ (-2) 1).re := by
      rw [h]
    exact absurd h1 (by decide)
  · rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq]
    decide
  · intro u v h
    rw [dvd_wbar] at h
    rw [dvd_wbar, dvd_wbar]
    have h1 : (u * v).re = u.re * v.re + (-2) * u.im * v.im := rfl
    have h2 : (u * v).im = u.re * v.im + u.im * v.re + 1 * u.im * v.im := rfl
    rw [h1, h2] at h
    have e : u.re * v.re + (-2) * u.im * v.im + (u.re * v.im + u.im * v.re + 1 * u.im * v.im) =
        (u.re + u.im) * (v.re + v.im) + 2 * (-(u.im * v.im)) := by ring
    rw [e] at h
    have h4 := Int.mul_emod (u.re + u.im) (v.re + v.im) 2
    rcases Int.emod_two_eq_zero_or_one (u.re + u.im) with hu | hu
    · left
      exact hu
    · rcases Int.emod_two_eq_zero_or_one (v.re + v.im) with hv | hv
      · right
        exact hv
      · rw [hu, hv] at h4
        omega

theorem norm2 (x y : ℤ) (h : x * x + x * y + 2 * (y * y) = 2) :
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg (y - 2)]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg (y + 2)]
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x + 4 * y), sq_nonneg (x - 2)]
  have hx2 : -1 ≤ x := by nlinarith [sq_nonneg (x + 4 * y), sq_nonneg (x + 2)]
  have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases hy with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
    first
      | (exfalso; revert h; decide)
      | decide

theorem nassoc : ¬ Associated (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ⟨1, -1⟩ := by
  intro h
  have h1 := (dvd_w _).mp h.dvd
  exact absurd h1 (by decide)

theorem not_big (p s : QuadraticAlgebra ℤ (-2) 1) (hp : Prime p)
    (hs : QuadraticAlgebra.norm s = 2) (hd : s ∣ p) : ¬ 2 < QuadraticAlgebra.norm p := by
  intro hbig
  obtain ⟨w, hw⟩ := hd
  have hNp : QuadraticAlgebra.norm p = 2 * QuadraticAlgebra.norm w := by
    rw [hw, map_mul, hs]
  have hd' : p ∣ s * w := ⟨1, by rw [mul_one, hw]⟩
  rcases hp.dvd_or_dvd hd' with ⟨v, hv⟩ | ⟨v, hv⟩
  · have h1 : QuadraticAlgebra.norm s = QuadraticAlgebra.norm (p * v) := by rw [← hv]
    rw [map_mul, hs] at h1
    by_cases h : QuadraticAlgebra.norm v ≤ 0
    · have h2 := mul_nonpos_of_nonneg_of_nonpos
        (by omega : 0 ≤ QuadraticAlgebra.norm p) h
      omega
    · have h2 := Int.mul_le_mul_of_nonneg_left
        (by omega : 1 ≤ QuadraticAlgebra.norm v) (by omega : 0 ≤ QuadraticAlgebra.norm p)
      omega
  · have h1 : QuadraticAlgebra.norm w = QuadraticAlgebra.norm (p * v) := by rw [← hv]
    rw [map_mul, hNp] at h1
    by_cases h : QuadraticAlgebra.norm v ≤ 0
    · have h2 := mul_nonpos_of_nonneg_of_nonpos
        (by omega : 0 ≤ 2 * QuadraticAlgebra.norm w) h
      omega
    · have h2 := Int.mul_le_mul_of_nonneg_left
        (by omega : 1 ≤ QuadraticAlgebra.norm v) (by omega : 0 ≤ 2 * QuadraticAlgebra.norm w)
      omega

theorem odd_shape (p : QuadraticAlgebra ℤ (-2) 1) (hp : Prime p)
    (hbig : 2 < QuadraticAlgebra.norm p) : p.re % 2 = 1 ∧ p.im % 2 = 0 := by
  have h1 : ¬ p.re % 2 = 0 := fun h =>
    not_big p ⟨0, 1⟩ hp (by decide) ((dvd_w p).mpr h) hbig
  have h2 : ¬ (p.re + p.im) % 2 = 0 := fun h =>
    not_big p ⟨1, -1⟩ hp (by decide) ((dvd_wbar p).mpr h) hbig
  omega

theorem norm_nonneg7 (x y : ℤ) : 0 ≤ x * x + x * y + 2 * (y * y) := by
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

theorem small_prime (p : QuadraticAlgebra ℤ (-2) 1) (hp : Prime p)
    (hs : ¬ 2 < QuadraticAlgebra.norm p) :
    p = ⟨0, 1⟩ ∨ p = ⟨0, -1⟩ ∨ p = ⟨1, -1⟩ ∨ p = ⟨-1, 1⟩ := by
  have hN := hnd p
  have h0 := norm_nonneg7 p.re p.im
  have hc : QuadraticAlgebra.norm p = 0 ∨ QuadraticAlgebra.norm p = 1 ∨
      QuadraticAlgebra.norm p = 2 := by omega
  rcases hc with h | h | h
  · exfalso
    rw [hN] at h
    have hy : p.im * p.im = 0 := by
      nlinarith [sq_nonneg (2 * p.re + p.im), mul_self_nonneg p.im]
    have hy0 : p.im = 0 := mul_self_eq_zero.mp hy
    rw [hy0] at h
    have hx : p.re * p.re = 0 := by linarith
    have hx0 : p.re = 0 := mul_self_eq_zero.mp hx
    exact hp.ne_zero (QuadraticAlgebra.ext hx0 hy0)
  · exfalso
    have hu : IsUnit p := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, h]
      exact isUnit_one
    exact hp.not_unit hu
  · rw [hN] at h
    rcases norm2 p.re p.im h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact QuadraticAlgebra.ext h1 h2
    · right
      left
      exact QuadraticAlgebra.ext h1 h2
    · right
      right
      left
      exact QuadraticAlgebra.ext h1 h2
    · right
      right
      right
      exact QuadraticAlgebra.ext h1 h2

theorem prime_nw : Prime (⟨0, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have h : (⟨0, -1⟩ : QuadraticAlgebra ℤ (-2) 1) = -⟨0, 1⟩ :=
    QuadraticAlgebra.ext (by show (0 : ℤ) = -0; norm_num) (by show (-1 : ℤ) = -1; rfl)
  rw [h]
  exact prime_w.neg

theorem prime_nwbar : Prime (⟨-1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have h : (⟨-1, 1⟩ : QuadraticAlgebra ℤ (-2) 1) = -⟨1, -1⟩ :=
    QuadraticAlgebra.ext (by show (-1 : ℤ) = -1; rfl) (by show (1 : ℤ) = -(-1); norm_num)
  rw [h]
  exact prime_wbar.neg

theorem core (X Y : ℤ) (p q : QuadraticAlgebra ℤ (-2) 1) (hp : Prime p) (hq : Prime q)
    (hre : p.re + q.re = X) (him : p.im + q.im = Y) (hX : X % 2 = 0) (hY : Y % 2 = 1)
    (A B C D E F G H : ℤ) (hA : A = X) (hB : B = Y - 1) (hC : C = X) (hD : D = Y + 1)
    (hE : E = X - 1) (hF : F = Y + 1) (hG : G = X + 1) (hH : H = Y - 1) :
    Prime (⟨A, B⟩ : QuadraticAlgebra ℤ (-2) 1) ∨ Prime (⟨C, D⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
      Prime (⟨E, F⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
      Prime (⟨G, H⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  have side : ∀ (p q : QuadraticAlgebra ℤ (-2) 1), Prime p → Prime q → p.re + q.re = X →
      p.im + q.im = Y → ¬ 2 < QuadraticAlgebra.norm q →
      (Prime (⟨A, B⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
        Prime (⟨C, D⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
        Prime (⟨E, F⟩ : QuadraticAlgebra ℤ (-2) 1) ∨
        Prime (⟨G, H⟩ : QuadraticAlgebra ℤ (-2) 1)) := by
    intro p q hp hq hre him hs
    rcases small_prime q hq hs with h | h | h | h
    · have r1 : q.re = 0 := congrArg QuadraticAlgebra.re h
      have r2 : q.im = 1 := congrArg QuadraticAlgebra.im h
      left
      have e : p = ⟨A, B⟩ :=
        QuadraticAlgebra.ext (by show p.re = A; omega) (by show p.im = B; omega)
      rw [← e]
      exact hp
    · have r1 : q.re = 0 := congrArg QuadraticAlgebra.re h
      have r2 : q.im = -1 := congrArg QuadraticAlgebra.im h
      right
      left
      have e : p = ⟨C, D⟩ :=
        QuadraticAlgebra.ext (by show p.re = C; omega) (by show p.im = D; omega)
      rw [← e]
      exact hp
    · have r1 : q.re = 1 := congrArg QuadraticAlgebra.re h
      have r2 : q.im = -1 := congrArg QuadraticAlgebra.im h
      right
      right
      left
      have e : p = ⟨E, F⟩ :=
        QuadraticAlgebra.ext (by show p.re = E; omega) (by show p.im = F; omega)
      rw [← e]
      exact hp
    · have r1 : q.re = -1 := congrArg QuadraticAlgebra.re h
      have r2 : q.im = 1 := congrArg QuadraticAlgebra.im h
      right
      right
      right
      have e : p = ⟨G, H⟩ :=
        QuadraticAlgebra.ext (by show p.re = G; omega) (by show p.im = H; omega)
      rw [← e]
      exact hp
  by_cases hbq : 2 < QuadraticAlgebra.norm q
  · by_cases hbp : 2 < QuadraticAlgebra.norm p
    · exfalso
      obtain ⟨_, h2⟩ := odd_shape p hp hbp
      obtain ⟨_, h4⟩ := odd_shape q hq hbq
      omega
    · exact side q p hq hp (by omega) (by omega) hbp
  · exact side p q hp hq hre him hbq

theorem not_prime_mul (z a b : QuadraticAlgebra ℤ (-2) 1) (hz : z = a * b)
    (ha : 1 < QuadraticAlgebra.norm a) (hb : 1 < QuadraticAlgebra.norm b) : ¬ Prime z := by
  intro hp
  have hNz : QuadraticAlgebra.norm z = QuadraticAlgebra.norm a * QuadraticAlgebra.norm b := by
    rw [hz, map_mul]
  have hab0 : 0 ≤ QuadraticAlgebra.norm a * QuadraticAlgebra.norm b :=
    mul_nonneg (by omega) (by omega)
  have hd : z ∣ a * b := ⟨1, by rw [mul_one, hz]⟩
  rcases hp.dvd_or_dvd hd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have h1 : QuadraticAlgebra.norm a = QuadraticAlgebra.norm (z * c) := by rw [← hc]
    rw [map_mul, hNz] at h1
    have h3 := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ QuadraticAlgebra.norm b)
      (by omega : 0 ≤ QuadraticAlgebra.norm a)
    by_cases h : QuadraticAlgebra.norm c ≤ 0
    · have h2 := mul_nonpos_of_nonneg_of_nonpos hab0 h
      omega
    · have h2 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ QuadraticAlgebra.norm c) hab0
      omega
  · have h1 : QuadraticAlgebra.norm b = QuadraticAlgebra.norm (z * c) := by rw [← hc]
    rw [map_mul, hNz] at h1
    have h3 := Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ QuadraticAlgebra.norm a)
      (by omega : 0 ≤ QuadraticAlgebra.norm b)
    by_cases h : QuadraticAlgebra.norm c ≤ 0
    · have h2 := mul_nonpos_of_nonneg_of_nonpos hab0 h
      omega
    · have h2 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ QuadraticAlgebra.norm c) hab0
      omega

theorem sq_shape (p : QuadraticAlgebra ℤ (-2) 1) (hp : Prime p)
    (hbig : 2 < QuadraticAlgebra.norm p) : (p ^ 2).re % 8 = 1 ∧ (p ^ 2).im % 8 = 0 := by
  obtain ⟨h1, h2⟩ := odd_shape p hp hbig
  obtain ⟨a, ha⟩ : ∃ a, p.re = 2 * a + 1 := ⟨p.re / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p.im = 2 * m := ⟨p.im / 2, by omega⟩
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self a
  obtain ⟨r', hr'⟩ := Int.even_mul_succ_self m
  have e1 : (p ^ 2).re = p.re * p.re + (-2) * p.im * p.im :=
    congrArg QuadraticAlgebra.re (pow_two p)
  have e2 : (p ^ 2).im = p.re * p.im + p.im * p.re + 1 * p.im * p.im :=
    congrArg QuadraticAlgebra.im (pow_two p)
  have f1 : p.re * p.re + (-2) * p.im * p.im = 8 * (r - m * m) + 1 := by
    rw [ha, hm]
    linear_combination 4 * hr
  have f2 : p.re * p.im + p.im * p.re + 1 * p.im * p.im = 8 * (r' + a * m) := by
    rw [ha, hm]
    linear_combination 4 * hr'
  rw [e1, e2, f1, f2]
  constructor <;> omega

end Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux

theorem Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentable : (by
  classical
  exact ∀ t : ℤ, 1 ≤ t →
    QuadraticAlgebra.norm (⟨66 * t + 2, 1⟩ : QuadraticAlgebra ℤ (-2) 1) % 2 = 0 ∧
    ¬ ∃ p q : QuadraticAlgebra ℤ (-2) 1,
      Prime p ∧ Prime q ∧ p + q = ⟨66 * t + 2, 1⟩) := by
  intro t ht
  constructor
  · rw [Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.hnd]
    show ((66 * t + 2) * (66 * t + 2) + (66 * t + 2) * 1 + 2 * (1 * 1)) % 2 = 0
    have e : (66 * t + 2) * (66 * t + 2) + (66 * t + 2) * 1 + 2 * (1 * 1) =
        2 * ((33 * t + 1) * (66 * t + 2) + (33 * t + 1) + 1) := by ring
    rw [e]
    omega
  · rintro ⟨p, q, hp, hq, hsum⟩
    have hre : p.re + q.re = 66 * t + 2 := congrArg QuadraticAlgebra.re hsum
    have him : p.im + q.im = 1 := congrArg QuadraticAlgebra.im hsum
    have hc := Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.core (66 * t + 2) 1 p q hp hq hre him (by omega) (by omega)
      (66 * t + 2) 0 (66 * t + 2) 2 (66 * t + 1) 2 (66 * t + 3) 0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have tt := mul_self_nonneg t
    rcases hc with h | h | h | h
    · refine Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.not_prime_mul _ ⟨2, 0⟩ ⟨33 * t + 1, 0⟩ ?_ (by decide) ?_ h
      · exact QuadraticAlgebra.ext
          (by show 66 * t + 2 = 2 * (33 * t + 1) + (-2) * 0 * 0; ring)
          (by show (0 : ℤ) = 2 * 0 + 0 * (33 * t + 1) + 1 * 0 * 0; ring)
      · rw [Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.hnd]
        show 1 < (33 * t + 1) * (33 * t + 1) + (33 * t + 1) * 0 + 2 * (0 * 0)
        nlinarith
    · refine Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.not_prime_mul _ ⟨2, 0⟩ ⟨33 * t + 1, 1⟩ ?_ (by decide) ?_ h
      · exact QuadraticAlgebra.ext
          (by show 66 * t + 2 = 2 * (33 * t + 1) + (-2) * 0 * 1; ring)
          (by show (2 : ℤ) = 2 * 1 + 0 * (33 * t + 1) + 1 * 0 * 1; ring)
      · rw [Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.hnd]
        show 1 < (33 * t + 1) * (33 * t + 1) + (33 * t + 1) * 1 + 2 * (1 * 1)
        nlinarith
    · refine Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.not_prime_mul _ ⟨1, 2⟩ ⟨18 * t + 1, -(12 * t)⟩ ?_ (by decide) ?_ h
      · exact QuadraticAlgebra.ext
          (by show 66 * t + 1 = 1 * (18 * t + 1) + (-2) * 2 * (-(12 * t)); ring)
          (by show (2 : ℤ) = 1 * (-(12 * t)) + 2 * (18 * t + 1) + 1 * 2 * (-(12 * t)); ring)
      · rw [Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.hnd]
        show 1 < (18 * t + 1) * (18 * t + 1) + (18 * t + 1) * (-(12 * t)) +
          2 * ((-(12 * t)) * (-(12 * t)))
        nlinarith
    · refine Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.not_prime_mul _ ⟨3, 0⟩ ⟨22 * t + 1, 0⟩ ?_ (by decide) ?_ h
      · exact QuadraticAlgebra.ext
          (by show 66 * t + 3 = 3 * (22 * t + 1) + (-2) * 0 * 0; ring)
          (by show (0 : ℤ) = 3 * 0 + 0 * (22 * t + 1) + 1 * 0 * 0; ring)
      · rw [Conjectures.Goldbach.AntQneg7EvenNormInfiniteNonrepresentableAux.hnd]
        show 1 < (22 * t + 1) * (22 * t + 1) + (22 * t + 1) * 0 + 2 * (0 * 0)
        nlinarith

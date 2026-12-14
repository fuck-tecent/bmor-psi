import Mathlib

namespace Real21Parity

open QuadraticAlgebra

abbrev Q := QuadraticAlgebra ℤ 5 1

theorem even_iff (z : Q) : (2 : Q) ∣ z ↔ (2 : ℤ) ∣ z.norm := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul]
    apply dvd_mul_of_dvd_left
    norm_num [norm_def, re_ofNat, im_ofNat]
  · intro h
    have hz : (z.norm : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
    rw [norm_def] at hz
    push_cast at hz
    have fact : ∀ a b : ZMod 2, a*a + 1*a*b - 5*b*b = 0 → a = 0 ∧ b = 0 := by decide
    obtain ⟨ha, hb⟩ := fact _ _ hz
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ha
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb
    refine ⟨⟨x,y⟩, ?_⟩
    ext <;> simp [re_ofNat, im_ofNat, hx, hy]

theorem prime_two : Prime (2 : Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrArg QuadraticAlgebra.re h
    norm_num [re_ofNat] at hh
  · intro h
    have hh := (even_iff 1).mp h.dvd
    norm_num at hh
  · intro z w
    rw [even_iff, even_iff, even_iff, map_mul]
    exact (show Prime (2 : ℤ) by norm_num).dvd_or_dvd

theorem seven_iff (z : Q) : (⟨3,1⟩ : Q) ∣ z ↔ (7 : ℤ) ∣ z.re - 3*z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨-w.im, ?_⟩
    simp only [re_mul, im_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im + 4*k, -k⟩, ?_⟩
    ext <;> simp only [re_mul, im_mul] <;> omega

theorem prime_seven : Prime (⟨3,1⟩ : Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hh := congrArg QuadraticAlgebra.re h
    norm_num at hh
  · intro h
    have hh := (seven_iff 1).mp h.dvd
    norm_num at hh
  · intro z w h
    rw [seven_iff, seven_iff]
    apply (show Prime (7 : ℤ) by norm_num).dvd_or_dvd
    obtain ⟨k, hk⟩ := (seven_iff _).mp h
    refine ⟨k + z.im*w.im, ?_⟩
    simp only [re_mul, im_mul] at hk
    linear_combination hk

theorem lock (z : Q) :
    (2*z.re + z.im)^2 = 4*z.norm + 21*z.im^2 := by
  rw [norm_def]
  ring

end Real21Parity

open Real21Parity QuadraticAlgebra

theorem Conjectures.Goldbach.AgfRealQrealTwentyoneInertTwoAllParities : (by
  classical
  exact (Prime (2 : QuadraticAlgebra ℤ 5 1) ∧ (2 : QuadraticAlgebra ℤ 5 1).norm = 4) ∧
    (¬ ∃ z : QuadraticAlgebra ℤ 5 1, z.norm = -1) ∧
    (¬ ∃ z : QuadraticAlgebra ℤ 5 1, z.norm = 3) ∧
    (∀ r s : ZMod 2, ∃ π : QuadraticAlgebra ℤ 5 1,
      Prime π ∧ 0 < 2 * π.re + π.im ∧ 0 < π.norm ∧ (π.re : ZMod 2) = r ∧ (π.im : ZMod 2) = s)) := by
  refine ⟨⟨prime_two, by norm_num [norm_def, re_ofNat, im_ofNat]⟩, ?_, ?_, ?_⟩
  · rintro ⟨z,h⟩
    have he := lock z
    rw [h] at he
    have hm := congrArg (fun t : ℤ => (t : ZMod 3)) he
    push_cast at hm
    exact (show ∀ x y : ZMod 3, x^2 ≠ 4*(-1) + 21*y^2 by decide) _ _ hm
  · rintro ⟨z,h⟩
    have he := lock z
    rw [h] at he
    have hm := congrArg (fun t : ℤ => (t : ZMod 7)) he
    push_cast at hm
    exact (show ∀ x y : ZMod 7, x^2 ≠ 4*3 + 21*y^2 by decide) _ _ hm
  · have hu : IsUnit (⟨2,1⟩ : Q) := by
      apply IsUnit.of_mul_eq_one (⟨3,-1⟩ : Q)
      ext <;> norm_num
    have hp : Prime (⟨11,6⟩ : Q) := by
      have he : (⟨11,6⟩ : Q) = ⟨3,1⟩ * (⟨2,1⟩ : Q) := by ext <;> norm_num
      rw [he]
      exact (prime_mul_isUnit hu).mpr prime_seven
    have hq : Prime (⟨52,29⟩ : Q) := by
      have he : (⟨52,29⟩ : Q) = ⟨11,6⟩ * (⟨2,1⟩ : Q) := by ext <;> norm_num
      rw [he]
      exact (prime_mul_isUnit hu).mpr hp
    intro r s
    have cases2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases cases2 r with rfl | rfl <;> rcases cases2 s with rfl | rfl
    · refine ⟨2, prime_two, ?_⟩
      norm_num [norm_def, re_ofNat, im_ofNat] <;> decide
    · refine ⟨⟨52,29⟩, hq, ?_⟩
      norm_num [norm_def, re_ofNat, im_ofNat] <;> decide
    · refine ⟨⟨11,6⟩, hp, ?_⟩
      norm_num [norm_def, re_ofNat, im_ofNat] <;> decide
    · refine ⟨⟨3,1⟩, prime_seven, ?_⟩
      norm_num [norm_def, re_ofNat, im_ofNat] <;> decide

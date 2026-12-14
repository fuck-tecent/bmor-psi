import Mathlib

namespace Disc23

open QuadraticAlgebra
abbrev R := QuadraticAlgebra ℤ (-6) 1

lemma lower (z : R) (hz : z ≠ 0) (hu : ¬ IsUnit z) : 4 ≤ z.norm := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff, norm_def] at hu
  rw [norm_def]
  by_cases hy : z.im = 0
  · have hx : z.re ≠ 0 := fun h => hz (QuadraticAlgebra.ext h hy)
    simp only [hy, mul_zero, add_zero, sub_zero] at hu ⊢
    have h : z.re ≤ -2 ∨ 2 ≤ z.re := by
      by_contra hf
      have ho : z.re = 1 ∨ z.re = -1 := by omega
      rcases ho with h | h <;> simp [h] at hu
    rcases h with h | h <;> nlinarith
  · have h : 1 ≤ z.im * z.im := by
      rcases show z.im ≤ -1 ∨ 1 ≤ z.im by omega with h | h <;> nlinarith
    nlinarith [sq_nonneg (2 * z.re + z.im)]

lemma irr (z : R) (hn : z.norm = 8) : Irreducible z := by
  refine ⟨by rw [isUnit_iff_norm_isUnit, hn, Int.isUnit_iff]; omega, ?_⟩
  intro x y he
  rw [he, map_mul] at hn
  by_contra! h
  have hx := lower x (by intro e; simp [e] at hn) h.1
  have hy := lower y (by intro e; simp [e] at hn) h.2
  nlinarith

lemma exclude {p : R} (hp : Prime p) (u v t : R)
    (hu : u.norm = 6) (hv : v.norm = 6)
    (he : u * v = (⟨2,0⟩ : R) * ⟨3,0⟩)
    (ht : p * u = (⟨2,0⟩ : R) * t) : False := by
  have hn := lower p hp.ne_zero hp.not_isUnit
  have h2 : QuadraticAlgebra.norm (⟨2,0⟩ : R) = 4 := by decide
  rcases hp.dvd_or_dvd (show p ∣ (⟨2,0⟩ : R) * t from ⟨u, ht.symm⟩) with h | h
  · have hd : p.norm ∣ 4 := h2 ▸ map_dvd QuadraticAlgebra.norm h
    have hd' : p.norm ∣ 6 := by
      rcases hp.dvd_or_dvd (show p ∣ u * v by rw [he]; exact dvd_mul_of_dvd_left h _) with h' | h'
      · simpa only [hu] using map_dvd QuadraticAlgebra.norm h'
      · simpa only [hv] using map_dvd QuadraticAlgebra.norm h'
    have := Int.le_of_dvd (by decide : (0:ℤ) < 6 - 4) (dvd_sub hd' hd)
    omega
  · obtain ⟨c,rfl⟩ := h
    have e := congrArg QuadraticAlgebra.norm ht
    rw [map_mul, map_mul, map_mul, hu, h2, mul_left_comm] at e
    have hc := mul_left_cancel₀ (show p.norm ≠ 0 by omega) e
    omega

lemma parity (p : R) (hp : Prime p) : Odd p.re ∧ Even p.im := by
  have hx : ¬ 2 ∣ p.re := by
    rintro ⟨k,hk⟩
    apply exclude hp ⟨1,-1⟩ ⟨0,1⟩ ⟨k + 3 * p.im,-k⟩ (by decide) (by decide) (by decide)
    apply QuadraticAlgebra.ext <;> simp only [re_mul, im_mul, hk] <;> ring
  have hs : ¬ 2 ∣ p.re + p.im := by
    rintro ⟨k,hk⟩
    apply exclude hp ⟨0,1⟩ ⟨1,-1⟩ ⟨-3 * p.im,k⟩ (by decide) (by decide) (by decide)
    apply QuadraticAlgebra.ext <;> simp only [re_mul, im_mul] <;> linarith
  rw [Int.odd_iff, Int.even_iff]
  omega

end Disc23

theorem Conjectures.Goldbach.AgfImagQnegTwentythreeClassThreeDuality : (by
  classical
  exact (∀ π : QuadraticAlgebra ℤ (-6) 1, Prime π → Odd π.re ∧ Even π.im) ∧
    (Irreducible (⟨1, 1⟩ : QuadraticAlgebra ℤ (-6) 1) ∧ ¬ Prime (⟨1, 1⟩ : QuadraticAlgebra ℤ (-6) 1)) ∧
    (Irreducible (⟨2, -1⟩ : QuadraticAlgebra ℤ (-6) 1) ∧ ¬ Prime (⟨2, -1⟩ : QuadraticAlgebra ℤ (-6) 1))) := by
  refine ⟨Disc23.parity, ⟨Disc23.irr _ (by decide), ?_⟩, Disc23.irr _ (by decide), ?_⟩
  · intro hp
    have h := (Disc23.parity _ hp).2
    rw [Int.even_iff] at h
    exact absurd h (by decide)
  · intro hp
    have h := (Disc23.parity _ hp).1
    rw [Int.odd_iff] at h
    exact absurd h (by decide)

import Mathlib

namespace ThirtyThreeLock

theorem noTwo (z : QuadraticAlgebra ℤ 8 1) : z.norm ≠ 2 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have e : (z.re - z.im) * (z.re - z.im) =
      2 - 3 * (z.re * z.im - 3 * z.im * z.im) := by linarith
  have s : (z.re - z.im) * (z.re - z.im) % 3 = 2 := by rw [e]; omega
  rw [Int.mul_emod] at s
  have h₁ := Int.emod_nonneg (z.re - z.im) (by decide : (3 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos (z.re - z.im) (by decide : (0 : ℤ) < 3)
  interval_cases (z.re - z.im) % 3 <;> norm_num at s

theorem lock (p : QuadraticAlgebra ℤ 8 1) (hp : Prime p) (hn : 0 < p.norm) :
    Odd p.re ∧ Even p.im := by
  have avoid (a w : QuadraticAlgebra ℤ 8 1) (ha : a.norm = -2) (hw : p = a * w) : False := by
    rcases hp.dvd_or_dvd (show p ∣ a * w from hw ▸ dvd_refl p) with ⟨v,hv⟩ | ⟨v,hv⟩
    · have hd : p.norm ∣ (2 : ℤ) := by
        refine ⟨-v.norm, ?_⟩
        rw [hv, map_mul] at ha
        linarith
      have hu : p.norm ≠ 1 := fun e => hp.not_isUnit (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        (Int.isUnit_iff.mpr (.inl e)))
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
      exact noTwo p (by omega)
    · have e := congrArg QuadraticAlgebra.norm hw
      rw [map_mul, ha, hv, map_mul] at e
      have : 1 = -2 * v.norm := mul_left_cancel₀ hn.ne' (by linear_combination e)
      omega
  have hx : p.re % 2 = 1 := by
    by_contra h
    obtain ⟨k,hk⟩ : Even p.re := Int.even_iff.mpr (by omega)
    apply avoid ⟨2,1⟩ ⟨-3*k+4*p.im,k-p.im⟩ (by decide)
    apply QuadraticAlgebra.ext <;> simp [hk] <;> ring
  have hy : (p.re + p.im) % 2 = 1 := by
    by_contra h
    obtain ⟨k,hk⟩ : Even (p.re + p.im) := Int.even_iff.mpr (by omega)
    apply avoid ⟨3,-1⟩ ⟨-p.re-4*p.im,-k-p.im⟩ (by decide)
    apply QuadraticAlgebra.ext <;> simp <;> linarith
  exact ⟨Int.odd_iff.mpr hx, Int.even_iff.mpr (by omega)⟩

end ThirtyThreeLock

open ThirtyThreeLock

theorem Conjectures.Goldbach.AgfRealQrealThirtythreePidSplitTwoIndexFourLock : (by
  classical
  exact ((⟨2, 1⟩ : QuadraticAlgebra ℤ 8 1).norm = -2 ∧ (⟨3, -1⟩ : QuadraticAlgebra ℤ 8 1).norm = -2 ∧
      (⟨2, 1⟩ : QuadraticAlgebra ℤ 8 1) * ⟨3, -1⟩ = -2) ∧
    (¬ ∃ z : QuadraticAlgebra ℤ 8 1, z.norm = 2) ∧
    (∀ π : QuadraticAlgebra ℤ 8 1, Prime π → 0 < 2 * π.re + π.im → 0 < π.norm →
      Odd π.re ∧ Even π.im) ∧
    (∀ z : QuadraticAlgebra ℤ 8 1,
      (∃ p q : QuadraticAlgebra ℤ 8 1,
        Prime p ∧ Prime q ∧ 0 < 2 * p.re + p.im ∧ 0 < p.norm ∧ 0 < 2 * q.re + q.im ∧ 0 < q.norm ∧ p + q = z) →
      Even z.re ∧ Even z.im)) := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_, fun p hp _ hn => lock p hp hn, ?_⟩
  · apply QuadraticAlgebra.ext <;> norm_num
  · rintro ⟨z,hz⟩
    exact noTwo z hz
  · rintro _ ⟨p,q,hp,hq,_,hn,_,hm,rfl⟩
    exact ⟨(lock p hp hn).1.add_odd (lock q hq hm).1, (lock p hp hn).2.add (lock q hq hm).2⟩

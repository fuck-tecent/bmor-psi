import Mathlib

namespace FifteenOrbit

theorem test (z : Zsqrtd 15) :
    (⟨2,1⟩ : Zsqrtd 15) ∣ z ↔ (11 : ℤ) ∣ z.re - 2 * z.im := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.im, by simp; ring⟩
  · rintro ⟨k,hk⟩
    refine ⟨⟨z.im - 2*k,k⟩, ?_⟩
    apply Zsqrtd.ext <;> simp
    linarith

theorem primeElt : Prime (⟨2,1⟩ : Zsqrtd 15) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
    decide
  · intro a b h
    rw [test] at h
    obtain ⟨k,hk⟩ := h
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hk
    have d : (11 : ℤ) ∣ (a.re - 2*a.im)*(b.re - 2*b.im) :=
      ⟨k-a.im*b.im, by linear_combination hk⟩
    have pr : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rw [test, test]
    exact pr.dvd_or_dvd d

theorem modThree (z : Zsqrtd 15) :
    z.norm % 3 = 1 ∨ (z.re % 3 = 0 ∧ z.norm % 3 = 0) := by
  have e : z.norm % 3 = z.re % 3 * (z.re % 3) % 3 := by
    rw [← Int.mul_emod, Zsqrtd.norm_def, mul_assoc 15]
    omega
  rw [e]
  have h₁ := Int.emod_nonneg z.re (by decide : (3 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 3)
  interval_cases z.re % 3 <;> decide

theorem modFive (z : Zsqrtd 15) :
    (z.norm % 5 = 1 ∨ z.norm % 5 = 4) ∨ (z.re % 5 = 0 ∧ z.norm % 5 = 0) := by
  have e : z.norm % 5 = z.re % 5 * (z.re % 5) % 5 := by
    rw [← Int.mul_emod, Zsqrtd.norm_def, mul_assoc 15]
    omega
  rw [e]
  have h₁ := Int.emod_nonneg z.re (by decide : (5 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 5)
  interval_cases z.re % 5 <;> decide

theorem force (p c t w : Zsqrtd 15) (hp : Prime p) (hn : 0 < p.norm)
    (e : p*t = c*w) (hs : c ∣ t^2) (nd : ¬ c.norm ∣ t.norm) :
    p.norm ∣ c.norm ∧ p.norm ∣ t.norm := by
  have pc : p ∣ c := by
    rcases hp.dvd_or_dvd (show p ∣ c*w from ⟨t,e.symm⟩) with d | ⟨v,hv⟩
    · exact d
    · exfalso
      apply nd
      refine ⟨v.norm, mul_left_cancel₀ hn.ne' ?_⟩
      have h := congrArg Zsqrtd.norm e
      rw [hv, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at h
      linear_combination h
  have pt : p ∣ t := hp.dvd_of_dvd_pow (pc.trans hs)
  exact ⟨map_dvd Zsqrtd.normMonoidHom pc, map_dvd Zsqrtd.normMonoidHom pt⟩

end FifteenOrbit

open FifteenOrbit

theorem Conjectures.Goldbach.AgfRealZsqrtFifteenNarrowFourOrbitObstruction : (by
  classical
  exact (Prime (⟨2, 1⟩ : Zsqrtd 15) ∧ (⟨2, 1⟩ : Zsqrtd 15).norm = -11) ∧
    (¬ ∃ u : (Zsqrtd 15)ˣ, 0 < ((u : Zsqrtd 15) * ⟨2, 1⟩).norm) ∧
    (∀ π : Zsqrtd 15, Prime π → 0 < π.re → 0 < π.norm →
      Odd (π.re + π.im) ∧ π.norm % 3 = 1 ∧ (π.norm % 5 = 1 ∨ π.norm % 5 = 4))) := by
  refine ⟨⟨primeElt, by decide⟩, ?_, ?_⟩
  · rintro ⟨u,h⟩
    have hu := Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit)
    have hm := modThree (u : Zsqrtd 15)
    rw [Zsqrtd.norm_mul, show (⟨2,1⟩ : Zsqrtd 15).norm = -11 by decide] at h
    omega
  · intro p hp _ hn
    have hu : p.norm ≠ 1 := fun e => hp.not_isUnit
      ((Zsqrtd.isUnit_iff_norm_isUnit _).mpr (Int.isUnit_iff.mpr (.inl e)))
    have hm := modThree p
    have hf := modFive p
    have h2 : p.norm ≠ 2 := by omega
    have h3 : p.norm ≠ 3 := by omega
    have h5 : p.norm ≠ 5 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.odd_iff]
      by_contra h
      obtain ⟨k,hk⟩ : Even (p.re+p.im) := Int.even_iff.mpr (by omega)
      obtain ⟨d,f⟩ := force p ⟨2,0⟩ ⟨1,1⟩ ⟨k+7*p.im,k⟩ hp hn
        (by apply Zsqrtd.ext <;> simp <;> linarith) ⟨⟨8,1⟩, by decide⟩ (by decide)
      change p.norm ∣ (4 : ℤ) at d
      change p.norm ∣ (-14 : ℤ) at f
      have hd : p.norm ∣ (2 : ℤ) := by
        obtain ⟨x,hx⟩ := d
        obtain ⟨y,hy⟩ := f
        exact ⟨4*x+y, by linear_combination 4*hx + hy⟩
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
      omega
    · rcases hm with h | ⟨h,_⟩
      · exact h
      obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr h
      obtain ⟨d,f⟩ := force p ⟨3,0⟩ ⟨0,1⟩ ⟨5*p.im,k⟩ hp hn
        (by apply Zsqrtd.ext <;> simp <;> linarith) ⟨⟨5,0⟩, by decide⟩ (by decide)
      change p.norm ∣ (9 : ℤ) at d
      change p.norm ∣ (-15 : ℤ) at f
      have hd : p.norm ∣ (3 : ℤ) := by
        obtain ⟨x,hx⟩ := d
        obtain ⟨y,hy⟩ := f
        exact ⟨2*x+y, by linear_combination 2*hx + hy⟩
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) hd
      omega
    · rcases hf with h | ⟨h,_⟩
      · exact h
      obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr h
      obtain ⟨d,f⟩ := force p ⟨5,0⟩ ⟨0,1⟩ ⟨3*p.im,k⟩ hp hn
        (by apply Zsqrtd.ext <;> simp <;> linarith) ⟨⟨3,0⟩, by decide⟩ (by decide)
      change p.norm ∣ (25 : ℤ) at d
      change p.norm ∣ (-15 : ℤ) at f
      have hd : p.norm ∣ (5 : ℤ) := by
        obtain ⟨x,hx⟩ := d
        obtain ⟨y,hy⟩ := f
        exact ⟨-x-2*y, by linear_combination -hx - 2*hy⟩
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 5) hd
      have h4 : p.norm ≠ 4 := by intro he; rw [he] at hd; revert hd; decide
      omega

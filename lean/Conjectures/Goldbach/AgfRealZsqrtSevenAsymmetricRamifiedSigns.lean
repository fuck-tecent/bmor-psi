import Mathlib

private theorem parityDivSeven (z : Zsqrtd 7) :
    (⟨3,1⟩ : Zsqrtd 7) ∣ z ↔ (2:ℤ) ∣ z.re + z.im := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨2*w.re+5*w.im, ?_⟩
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul]
    ring
  · rintro ⟨n,hn⟩
    refine ⟨⟨3*n-5*z.im,-n+2*z.im⟩, Zsqrtd.ext ?_ ?_⟩
    · simp only [Zsqrtd.re_mul]
      linear_combination hn
    · simp only [Zsqrtd.im_mul]
      ring

theorem Conjectures.Goldbach.AgfRealZsqrtSevenAsymmetricRamifiedSigns : (by
  classical
  exact (Prime (⟨3, 1⟩ : Zsqrtd 7) ∧ 0 < (⟨3, 1⟩ : Zsqrtd 7).re ∧ (⟨3, 1⟩ : Zsqrtd 7).norm = 2) ∧
    (¬ ∃ z : Zsqrtd 7, z.norm = -1) ∧
    (¬ ∃ z : Zsqrtd 7, z.norm = 7)) := by
  have hmod : ∀ a b : ZMod 8, a*a-7*b*b ≠ 7 ∧ a*a-7*b*b ≠ -1 := by decide
  refine ⟨⟨?_, by decide, by decide⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro he
      have h := congrArg Zsqrtd.re he
      exact (by decide : (3:ℤ) ≠ 0) h
    · intro hu
      have h1 := (parityDivSeven 1).mp hu.dvd
      exact (by decide : ¬(2:ℤ) ∣ 1 + 0) h1
    · intro x y hxy
      rw [parityDivSeven,Zsqrtd.re_mul,Zsqrtd.im_mul] at hxy
      rw [parityDivSeven,parityDivSeven]
      have hp : Prime (2:ℤ) := by exact_mod_cast (Nat.prime_iff_prime_int.mp Nat.prime_two)
      apply hp.dvd_or_dvd
      obtain ⟨u,hu⟩ := hxy
      exact ⟨u-3*x.im*y.im, by linear_combination hu⟩
  · rintro ⟨z,hz⟩
    rw [Zsqrtd.norm_def] at hz
    have h := congrArg (fun t : ℤ => (t:ZMod 8)) hz
    push_cast at h
    exact (hmod z.re z.im).2 h
  · rintro ⟨z,hz⟩
    rw [Zsqrtd.norm_def] at hz
    have h := congrArg (fun t : ℤ => (t:ZMod 8)) hz
    push_cast at h
    exact (hmod z.re z.im).1 h
